// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Partial evaluation: concrete evaluation that keeps a shadow of which
//! registers depend on unknown paths.
//!
//! The shadow covers the registers of one frame: the bodies of the queried
//! rule, or the entry code when the query is not a single rule reference.
//! Indexing, `Move`, comparisons with known values and guards understand
//! tainted registers. Any other read of
//! a tainted register, or a read of an unknown root outside the frame, makes
//! the result `Unsupported`, so constructs not handled here fail closed.
//! Chained indexing may inspect skipped keys to distinguish known siblings
//! from unknown paths, but falls back to ordinary dispatch if a skipped
//! register cannot be inspected, preserving undefined-path short-circuiting.
//! Errors the VM treats as fatal, such as resource limits, numeric overflow
//! and builtin limits, are always returned as errors, even when an unknown
//! being undefined led to them, so limits are enforced. Any other
//! evaluation error after a flagged read may come from the unknowns
//! being undefined, so it is reported as `Unsupported` too, to fail closed.
//! Rule bodies already absorb such errors, so this mainly applies to errors
//! outside rules.
//!
//! See [`RegoVM::partial_eval`] for the limitation on input-dependent defaults.

use super::dispatch::InstructionOutcome;
use super::errors::{Result, VmError};
use super::execution_model::ExecutionMode;
use super::machine::RegoVM;
use crate::explain::{
    ExplainError, Operator, PartialEvalResult, PartialEvalSettings, PathSegment,
    ResidualAlternativeStatus, ResidualCondition, ResidualKind, ResidualQuery, ResidualStatus,
    RuleKind, SourceLocation, UnknownRoot,
};
use crate::number::Number;
use crate::rvm::instructions::{GuardMode, Instruction, LiteralOrRegister};
use crate::rvm::program::{Program, RuleType};
use crate::value::Value;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString as _};
use alloc::vec::Vec;
use core::fmt::Write as _;
use core::sync::atomic::{AtomicUsize, Ordering};

type Path = (UnknownRoot, Vec<PathSegment>);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Class {
    Clean,
    Prefix,
    Unknown,
}

#[derive(Debug, Clone)]
struct Cond {
    kind: ResidualKind,
    op: Option<Operator>,
    path: Path,
    value: Option<Value>,
    pc: usize,
}

#[derive(Debug, Clone)]
enum Taint {
    /// A strict prefix of an unknown path: the register holds the supplied
    /// part, which is incomplete.
    Prefix(Path),
    /// At or under an unknown path. `used` is set when a site consumes it.
    Unknown { path: Path, used: bool },
    /// The outcome of a supported comparison; the register holds `true`.
    Cond { cond: Box<Cond>, used: bool },
}

#[derive(Debug, Clone, Copy)]
enum Reason {
    OutsideFrame,
    Unconstrained,
    NotJson,
    StrictCompare,
    ContextResidual,
    NotRuleQuery,
    RuleShape,
    RuleValue,
    BodyError,
    Budget,
}

/// Partial evaluation state for one evaluation.
#[derive(Debug)]
pub(super) struct PeState {
    input_has_unknowns: bool,
    context_has_unknowns: bool,
    unknowns: Vec<Path>,
    max_conditions: usize,
    /// Register stack depth of the shadowed frame.
    frame_depth: usize,
    shadow: BTreeMap<u8, Taint>,
    attempt: Vec<Cond>,
    committed: Vec<(Vec<Cond>, Value)>,
    unsupported: Option<(Reason, usize)>,
    /// `pc + 1` of the first other read of a tainted register, or 0.
    read_pc: AtomicUsize,
}

impl PeState {
    const fn has_unknowns(&self, root: UnknownRoot) -> bool {
        match root {
            UnknownRoot::Input => self.input_has_unknowns,
            UnknownRoot::Context => self.context_has_unknowns,
        }
    }

    const fn in_frame(&self, depth: usize) -> bool {
        depth == self.frame_depth
    }

    pub(super) fn note_read(&self, reg: u8, pc: usize, depth: usize) {
        if self.in_frame(depth) && self.shadow.contains_key(&reg) {
            let _ = self.read_pc.compare_exchange(
                0,
                pc.saturating_add(1),
                Ordering::Relaxed,
                Ordering::Relaxed,
            );
        }
    }

    pub(super) fn note_write(&mut self, reg: u8, pc: usize, depth: usize) {
        if self.in_frame(depth) {
            if let Some(taint) = self.shadow.remove(&reg) {
                if is_unused(&taint) {
                    self.flag(Reason::Unconstrained, pc);
                }
            }
        }
    }

    fn flag(&mut self, reason: Reason, pc: usize) {
        self.unsupported.get_or_insert((reason, pc));
    }

    fn classify(&self, root: UnknownRoot, segments: &[PathSegment]) -> Class {
        let mut class = Class::Clean;
        for &(unknown_root, ref unknown) in &self.unknowns {
            if unknown_root != root {
                continue;
            }
            if segments.starts_with(unknown) {
                return Class::Unknown;
            }
            if unknown.starts_with(segments) {
                class = Class::Prefix;
            }
        }
        class
    }

    fn mark_used(&mut self, reg: u8) {
        if let Some(taint) = self.shadow.get_mut(&reg) {
            match *taint {
                Taint::Unknown { ref mut used, .. } | Taint::Cond { ref mut used, .. } => {
                    *used = true;
                }
                Taint::Prefix(_) => {}
            }
        }
    }

    fn record(&mut self, cond: Cond) {
        if self.frame_depth == 0 {
            self.flag(Reason::NotRuleQuery, cond.pc);
        } else if cond.path.0 != UnknownRoot::Input {
            self.flag(Reason::ContextResidual, cond.pc);
        }
        if self.attempt.len() >= self.max_conditions {
            self.flag(Reason::Budget, cond.pc);
        } else {
            self.attempt.push(cond);
        }
    }

    fn flag_unused(&mut self, pc: usize) {
        if self.shadow.values().any(is_unused) {
            self.flag(Reason::Unconstrained, pc);
        }
    }
}

impl Taint {
    fn path(&self) -> Option<(Class, Path)> {
        match *self {
            Self::Prefix(ref path) => Some((Class::Prefix, path.clone())),
            Self::Unknown { ref path, .. } => Some((Class::Unknown, path.clone())),
            Self::Cond { .. } => None,
        }
    }
}

const fn is_unused(taint: &Taint) -> bool {
    matches!(
        *taint,
        Taint::Unknown { used: false, .. } | Taint::Cond { used: false, .. }
    )
}

fn segment(key: &Value) -> Option<PathSegment> {
    match *key {
        Value::String(ref s) => Some(PathSegment::Key(s.to_string())),
        Value::Number(ref n) => n
            .as_u64()
            .filter(|index| *n == crate::number::Number::from(*index))
            .map(PathSegment::Index),
        _ => None,
    }
}

const fn root_name(root: UnknownRoot) -> &'static str {
    match root {
        UnknownRoot::Input => "input",
        UnknownRoot::Context => "context",
    }
}

/// Reject values whose JSON encoding changes their Rego type.
fn is_lossless(root: &Value, checkpoint: &mut impl FnMut() -> Result<()>) -> Result<bool> {
    let mut pending = alloc::vec![root];
    checkpoint()?;
    while let Some(node) = pending.pop() {
        match *node {
            Value::Undefined | Value::Set(_) | Value::Number(Number::BigInt(_)) => {
                return Ok(false)
            }
            Value::Number(Number::Float(number)) if !number.is_finite() => return Ok(false),
            Value::Number(_) => {
                let json = node.json_string_with_checkpoint(false, checkpoint)?;
                let roundtrip = Value::from_json_str(&json)?;
                checkpoint()?;
                if *node != roundtrip {
                    return Ok(false);
                }
            }
            Value::Array(ref items) => {
                for child in items.iter() {
                    checkpoint()?;
                    pending.push(child);
                }
            }
            Value::Object(ref fields) => {
                for (key, child) in fields.iter() {
                    checkpoint()?;
                    if !matches!(*key, Value::String(_)) {
                        checkpoint()?;
                        return Ok(false);
                    }
                    pending.push(child);
                }
            }
            _ => {}
        }
        checkpoint()?;
    }
    Ok(true)
}

const fn mirror(op: Operator) -> Operator {
    match op {
        Operator::Lt => Operator::Gt,
        Operator::Le => Operator::Ge,
        Operator::Gt => Operator::Lt,
        Operator::Ge => Operator::Le,
        other => other,
    }
}

const fn op_text(op: Operator) -> &'static str {
    match op {
        Operator::Eq => "==",
        Operator::Ne => "!=",
        Operator::Lt => "<",
        Operator::Le => "<=",
        Operator::Gt => ">",
        Operator::Ge => ">=",
        _ => "in",
    }
}

const KEYWORDS: &[&str] = &[
    "as", "contains", "default", "else", "every", "false", "if", "import", "in", "not", "null",
    "package", "some", "true", "with",
];

/// Renders a path as Rego, such as `input.user.role` or `input["a.b"][0]`.
/// Long identifiers use quoted encoding to keep scans and copies checkpointed.
fn render_path(
    root: UnknownRoot,
    segments: &[PathSegment],
    checkpoint: &mut impl FnMut() -> Result<()>,
) -> core::result::Result<String, ExplainError> {
    checkpoint()?;
    let mut text = String::from(root_name(root));
    for segment in segments {
        match *segment {
            PathSegment::Key(ref key) => {
                let ident = key.len() <= 4096
                    && key
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                    && key.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    && !KEYWORDS.contains(&key.as_str());
                if ident {
                    text.push('.');
                    text.push_str(key);
                } else {
                    let key_value = Value::from(key.as_str());
                    checkpoint()?;
                    let quoted = key_value.json_string_with_checkpoint(false, checkpoint)?;
                    checkpoint()?;
                    drop(key_value);
                    let _ = write!(text, "[{quoted}]");
                    checkpoint()?;
                }
            }
            PathSegment::Index(i) => {
                let _ = write!(text, "[{i}]");
            }
        }
        checkpoint()?;
    }
    Ok(text)
}

struct PartialEvaluation<'a>(&'a mut RegoVM);

impl Drop for PartialEvaluation<'_> {
    fn drop(&mut self) {
        self.0.pe = None;
        #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
        self.0.finish_active_memory_budget_execution();
    }
}

/// The kind of rule whose result the entry point at `pc` returns, or `None`
/// if it can't be told. An entry point that does more than call a rule and
/// return its result, such as Azure Policy's, is only classified if every
/// rule is complete. A malformed entry point is classified as complete, as
/// running it fails.
fn entry_rule_kind(program: &Program, pc: usize) -> Option<RuleKind> {
    let kind = |info: &crate::rvm::program::RuleInfo| {
        if info.function_info.is_some() {
            RuleKind::Function
        } else {
            RuleKind::from(info.rule_type.clone())
        }
    };
    match (
        program.instructions.get(pc),
        program.instructions.get(pc.saturating_add(1)),
    ) {
        (None, _) => Some(RuleKind::Complete),
        (
            Some(&Instruction::CallRule { rule_index, dest }),
            Some(&Instruction::Return { value }),
        ) if dest == value => Some(
            program
                .rule_infos
                .get(usize::from(rule_index))
                .map_or(RuleKind::Complete, kind),
        ),
        _ => program
            .rule_infos
            .iter()
            .all(|info| kind(info) == RuleKind::Complete)
            .then_some(RuleKind::Complete),
    }
}

impl RegoVM {
    /// Sets the unknown paths and budget for [`partial_eval`](Self::partial_eval).
    pub fn set_partial_eval_settings(&mut self, settings: PartialEvalSettings) {
        self.pe_settings = settings;
    }

    /// Evaluates the entry point with the configured unknown paths and
    /// returns what the result depends on. The VM's input and context are
    /// the known values; none may be supplied at or under an unknown path.
    ///
    /// Returns [`ExplainError::PartialEvalWithRecorder`] if an explanation
    /// recorder is installed: explanations and partial evaluation are
    /// separate runs. Returns [`ExplainError::PartialEvalUnknownRuleKind`] if the
    /// kind of rule whose result the entry point returns can't be told,
    /// which only happens for programs not produced by the built-in
    /// compilers.
    ///
    /// Residuals currently cover input-path guards and comparisons against
    /// JSON-safe known values in one complete-rule body without a default.
    /// Unknown-dependent helpers, loops, negation, context conditions and
    /// other rule shapes fail closed as [`ResidualStatus::Unsupported`].
    /// Conditions are bounded by [`PartialEvalSettings::max_conditions`].
    /// Residual text is for display, not executable Rego; interpret the
    /// structured condition fields instead.
    ///
    /// Rule defaults are evaluated at compile time with undefined `input`.
    /// Dependencies read by a default are not recorded, so an input-dependent
    /// default can produce an `Exact` result even when it depends on an unknown.
    /// Memory limits cover validation, execution and report construction.
    /// Memory failures release execution values and leave the VM in its error state.
    pub fn partial_eval(
        &mut self,
        entry: &str,
    ) -> core::result::Result<PartialEvalResult, ExplainError> {
        if matches!(self.next_execution_mode, ExecutionMode::Suspendable) {
            return Err(ExplainError::PartialEvalSuspendable);
        }
        if self.explain_enabled() {
            return Err(ExplainError::PartialEvalWithRecorder);
        }
        crate::utils::limits::without_memory_budget_scope(|| {
            self.release_previous_execution_state();
            #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
            {
                self.reset_memory_budget_state();
                self.memory_budget_lifecycle =
                    super::machine::MemoryBudgetLifecycle::PartialEvaluation;
            }
            let evaluation = PartialEvaluation(self);
            let result = (|| {
                evaluation.0.check_initial_memory_limit()?;
                let result = evaluation.0.partial_eval_inner(entry);
                evaluation.0.check_initial_memory_limit()?;
                result
            })();
            result.map_err(|error| match error {
                ExplainError::Vm(
                    error @ (VmError::MemoryLimitExceeded { .. }
                    | VmError::MemoryBudgetExceeded { .. }),
                ) => evaluation.0.fail_run_to_completion(error).into(),
                error => error,
            })
        })
    }

    fn partial_eval_inner(
        &mut self,
        entry: &str,
    ) -> core::result::Result<PartialEvalResult, ExplainError> {
        let mut pe_state = self.validate_unknowns()?;
        let program = self.program.clone();
        let kind = match program.get_entry_point(entry) {
            Some(pc) => entry_rule_kind(&program, pc).ok_or_else(|| {
                ExplainError::PartialEvalUnknownRuleKind {
                    entry: String::from(entry),
                }
            })?,
            // Running an unknown entry point fails, so the kind is unused.
            None => RuleKind::Complete,
        };
        let rule = program.get_entry_point(entry).and_then(|pc| {
            match (
                program.instructions.get(pc),
                program.instructions.get(pc.saturating_add(1)),
            ) {
                (
                    Some(&Instruction::CallRule { rule_index, dest }),
                    Some(&Instruction::Return { value }),
                ) if dest == value => Some(rule_index),
                _ => None,
            }
        });
        let rule_info = rule.and_then(|index| program.rule_infos.get(usize::from(index)));
        pe_state.frame_depth = usize::from(rule.is_some());
        self.pe = Some(Box::new(pe_state));
        let run = self.execute_entry_point_by_name(entry);
        if let Err(ref error) = run {
            if self.is_fatal_vm_error(error) {
                return Err(error.clone().into());
            }
        }
        let state = self.pe.as_deref_mut().ok_or(ExplainError::NotEnabled)?;
        // Only the entry result consumes an implicit register-zero return;
        // nested rule/destructuring jump results are discarded by the caller.
        if run.is_ok()
            && matches!(
                program.instructions.get(self.pc),
                None | Some(Instruction::DestructuringSuccess {} | Instruction::RuleReturn {})
            )
        {
            state.note_read(0, self.pc, self.register_stack.len());
        }
        if state.frame_depth == 0 {
            state.flag_unused(self.pc);
        }
        let read_pc = state.read_pc.load(Ordering::Relaxed);
        let unsupported = |warning: String| PartialEvalResult {
            kind,
            status: ResidualStatus::Unsupported,
            result: Value::Undefined,
            residual_queries: Vec::new(),
            warnings: alloc::vec![warning],
        };
        if let Some((reason, pc)) = state.unsupported {
            return Ok(unsupported(warning(&program, Some(reason), pc)));
        }
        if let Some(pc) = read_pc.checked_sub(1) {
            return Ok(unsupported(warning(&program, None, pc)));
        }
        let result = run?;
        let Some((conds, value)) = state.committed.pop() else {
            return Ok(PartialEvalResult {
                kind,
                status: ResidualStatus::Exact,
                result,
                residual_queries: Vec::new(),
                warnings: Vec::new(),
            });
        };
        let anchor = conds.first().map_or(usize::MAX, |c| c.pc);
        let single = rule_info.is_some_and(|info| {
            matches!(info.rule_type, RuleType::Complete)
                && info.function_info.is_none()
                && info.default_literal_index.is_none()
                && info.definitions.len() == 1
                && info.definitions.iter().all(|bodies| bodies.len() == 1)
                && info.destructuring_blocks.iter().all(Option::is_none)
        });
        if !single || !state.committed.is_empty() {
            return Ok(unsupported(warning(
                &program,
                Some(Reason::RuleShape),
                anchor,
            )));
        }
        if !is_lossless(&value, &mut || self.pe_checkpoint())? {
            return Ok(unsupported(warning(
                &program,
                Some(Reason::NotJson),
                anchor,
            )));
        }
        let mut conditions = Vec::with_capacity(conds.len());
        for cond in conds {
            match condition(
                &program,
                rule_info.map(|i| i.name.clone()),
                cond,
                &mut || self.pe_checkpoint(),
            )? {
                Some(c) => conditions.push(c),
                None => {
                    return Ok(unsupported(warning(
                        &program,
                        Some(Reason::NotJson),
                        anchor,
                    )))
                }
            }
        }
        Ok(PartialEvalResult {
            kind,
            status: ResidualStatus::Exact,
            result: Value::Undefined,
            residual_queries: alloc::vec![ResidualQuery {
                key: None,
                value,
                conditions,
                status: ResidualAlternativeStatus::Exact,
                unresolved: None,
            }],
            warnings: Vec::new(),
        })
    }

    fn validate_unknowns(&mut self) -> core::result::Result<PeState, ExplainError> {
        let mut paths: Vec<Path> = Vec::new();
        for i in 0..self.pe_settings.unknowns.len() {
            #[allow(clippy::indexing_slicing)]
            let unknown = self.pe_settings.unknowns[i].clone();
            self.check_initial_memory_limit()?;
            let (root, segments) = (unknown.root, &unknown.segments);
            if let Some(other) = paths
                .iter()
                .find(|p| p.0 == root && (p.1.starts_with(segments) || segments.starts_with(&p.1)))
            {
                return Err(ExplainError::InvalidUnknownPath {
                    path: render_path(root, segments, &mut || self.check_initial_memory_limit())?,
                    reason: format!(
                        "overlaps `{}`",
                        render_path(other.0, &other.1, &mut || self.check_initial_memory_limit())?
                    ),
                });
            }
            let mut value = match root {
                UnknownRoot::Input => self.input.clone(),
                UnknownRoot::Context => self.context.clone(),
            };
            for segment in segments {
                // Rego keys also select set members, and indices select numeric object keys.
                let key = match *segment {
                    PathSegment::Key(ref key) => Value::from(key.as_str()),
                    PathSegment::Index(index) => Value::from(index),
                };
                self.check_initial_memory_limit()?;
                value = value[&key].clone();
                self.check_initial_memory_limit()?;
            }
            // The VM's input is null until it is set; its context is undefined.
            let absent = matches!(value, Value::Undefined)
                || (root == UnknownRoot::Input
                    && segments.is_empty()
                    && matches!(value, Value::Null));
            if !absent {
                return Err(ExplainError::UnknownValueSupplied {
                    path: render_path(root, segments, &mut || self.check_initial_memory_limit())?,
                });
            }
            paths.push((root, unknown.segments));
            self.check_initial_memory_limit()?;
        }
        Ok(PeState {
            input_has_unknowns: paths.iter().any(|p| p.0 == UnknownRoot::Input),
            context_has_unknowns: paths.iter().any(|p| p.0 == UnknownRoot::Context),
            unknowns: paths,
            max_conditions: self.pe_settings.max_conditions,
            frame_depth: 0,
            shadow: BTreeMap::new(),
            attempt: Vec::new(),
            committed: Vec::new(),
            unsupported: None,
            read_pc: AtomicUsize::new(0),
        })
    }

    const fn pe_depth(&self) -> usize {
        self.register_stack.len()
    }

    fn pe_checkpoint(&mut self) -> Result<()> {
        self.execution_timer_tick(1)?;
        self.check_initial_memory_limit()
    }

    const fn pe_sites_allowed(&self) -> bool {
        self.loop_stack.is_empty() && self.comprehension_stack.is_empty()
    }

    fn pe_taint(&self, reg: u8) -> Option<&Taint> {
        self.pe.as_deref().and_then(|pe| pe.shadow.get(&reg))
    }

    fn pe_raw(&self, reg: u8) -> Result<Value> {
        self.registers.get(usize::from(reg)).cloned().ok_or(
            super::VmError::RegisterIndexOutOfBounds {
                index: reg,
                pc: self.pc,
                register_count: self.registers.len(),
            },
        )
    }

    fn pe_mut(&mut self) -> Option<&mut PeState> {
        self.pe.as_deref_mut()
    }

    fn pe_set(&mut self, dest: u8, value: Value, taint: Option<Taint>) -> Result<()> {
        self.set_register(dest, value)?;
        if let (Some(taint), Some(pe)) = (taint, self.pe.as_deref_mut()) {
            pe.shadow.insert(dest, taint);
        }
        Ok(())
    }

    /// Handles an instruction that involves the shadow. Returns `None` to
    /// run it normally, in which case any read of a tainted register makes
    /// the result unsupported.
    #[cold]
    #[inline(never)]
    pub(super) fn pe_execute(
        &mut self,
        program: &Program,
        instruction: &Instruction,
    ) -> Result<Option<InstructionOutcome>> {
        let in_frame = self
            .pe
            .as_deref()
            .is_some_and(|pe| pe.in_frame(self.pe_depth()) && !pe.shadow.is_empty());
        match *instruction {
            Instruction::LoadInput { dest } => self.pe_load_root(dest, UnknownRoot::Input),
            Instruction::LoadContext { dest } => self.pe_load_root(dest, UnknownRoot::Context),
            _ if !in_frame => Ok(None),
            Instruction::Move { dest, src } => match self.pe_taint(src).cloned() {
                Some(taint) => {
                    self.check_initial_memory_limit()?;
                    if let Some(pe) = self.pe_mut() {
                        pe.mark_used(src);
                    }
                    let taint = match taint {
                        Taint::Unknown { path, .. } => Taint::Unknown { path, used: false },
                        Taint::Cond { cond, .. } => Taint::Cond { cond, used: false },
                        prefix @ Taint::Prefix(_) => prefix,
                    };
                    let value = self.pe_raw(src)?;
                    self.pe_set(dest, value, Some(taint))?;
                    Ok(Some(InstructionOutcome::Continue))
                }
                None => Ok(None),
            },
            Instruction::Index {
                dest,
                container,
                key,
            } => self.pe_index(
                program,
                dest,
                container,
                &[LiteralOrRegister::Register(key)],
            ),
            Instruction::IndexLiteral {
                dest,
                container,
                literal_idx,
            } => self.pe_index(
                program,
                dest,
                container,
                &[LiteralOrRegister::Literal(literal_idx)],
            ),
            Instruction::ChainedIndex { params_index } => {
                let Some(params) = program
                    .instruction_data
                    .get_chained_index_params(params_index)
                else {
                    return Ok(None);
                };
                self.pe_index(program, params.dest, params.root, &params.path_components)
            }
            Instruction::Eq { dest, left, right } => {
                self.pe_compare(Some(dest), left, right, Operator::Eq)
            }
            Instruction::Ne { dest, left, right } => {
                self.pe_compare(Some(dest), left, right, Operator::Ne)
            }
            Instruction::Lt { dest, left, right } => {
                self.pe_compare(Some(dest), left, right, Operator::Lt)
            }
            Instruction::Le { dest, left, right } => {
                self.pe_compare(Some(dest), left, right, Operator::Le)
            }
            Instruction::Gt { dest, left, right } => {
                self.pe_compare(Some(dest), left, right, Operator::Gt)
            }
            Instruction::Ge { dest, left, right } => {
                self.pe_compare(Some(dest), left, right, Operator::Ge)
            }
            Instruction::AssertEq { left, right } => {
                self.pe_compare(None, left, right, Operator::Eq)
            }
            Instruction::Guard { register, mode } => self.pe_guard(register, mode),
            _ => Ok(None),
        }
    }

    fn pe_load_root(&mut self, dest: u8, root: UnknownRoot) -> Result<Option<InstructionOutcome>> {
        let (pc, depth) = (self.pc, self.pe_depth());
        let Some(pe) = self.pe.as_deref_mut() else {
            return Ok(None);
        };
        if !pe.has_unknowns(root) {
            return Ok(None);
        }
        let taint = match pe.classify(root, &[]) {
            Class::Clean => return Ok(None),
            Class::Prefix => Taint::Prefix((root, Vec::new())),
            Class::Unknown => Taint::Unknown {
                path: (root, Vec::new()),
                used: false,
            },
        };
        let in_frame = pe.in_frame(depth);
        if !in_frame {
            pe.flag(Reason::OutsideFrame, pc);
        }
        let value = match root {
            UnknownRoot::Context => self.context.clone(),
            _ => self.input.clone(),
        };
        self.pe_set(dest, value, in_frame.then_some(taint))?;
        Ok(Some(InstructionOutcome::Continue))
    }

    fn pe_index(
        &mut self,
        program: &Program,
        dest: u8,
        container: u8,
        keys: &[LiteralOrRegister],
    ) -> Result<Option<InstructionOutcome>> {
        let Some((mut class, (root, mut segments))) =
            self.pe_taint(container).and_then(Taint::path)
        else {
            return Ok(None);
        };
        self.check_initial_memory_limit()?;
        let mut value = self.pe_raw(container)?;
        for (index, component) in keys.iter().enumerate() {
            let key = match *component {
                LiteralOrRegister::Literal(idx) => match program.literals.get(usize::from(idx)) {
                    Some(literal) => literal.clone(),
                    None => return Ok(None),
                },
                LiteralOrRegister::Register(reg) if self.pe_taint(reg).is_none() => {
                    // Ordinary dispatch skips this key after an undefined lookup.
                    if index != 0
                        && value == Value::Undefined
                        && usize::from(reg) >= self.registers.len()
                    {
                        return Ok(None);
                    }
                    self.pe_raw(reg)?
                }
                LiteralOrRegister::Register(_) => return Ok(None),
            };
            if class != Class::Clean {
                match segment(&key) {
                    Some(seg) => {
                        segments.push(seg);
                        self.check_initial_memory_limit()?;
                        class = self
                            .pe
                            .as_deref()
                            .map_or(Class::Unknown, |pe| pe.classify(root, &segments));
                    }
                    None if class == Class::Prefix => class = Class::Clean,
                    None => return Ok(None),
                }
            }
            value = value[&key].clone();
            if value == Value::Undefined && class == Class::Clean {
                break;
            }
        }
        if let Some(pe) = self.pe_mut() {
            pe.mark_used(container);
        }
        let taint = match class {
            Class::Clean => None,
            Class::Prefix => Some(Taint::Prefix((root, segments))),
            Class::Unknown => Some(Taint::Unknown {
                path: (root, segments),
                used: false,
            }),
        };
        self.pe_set(dest, value, taint)?;
        Ok(Some(InstructionOutcome::Continue))
    }

    /// A comparison (`dest` set) or unification (`AssertEq`) between one
    /// unknown path and a known value.
    fn pe_compare(
        &mut self,
        dest: Option<u8>,
        left: u8,
        right: u8,
        op: Operator,
    ) -> Result<Option<InstructionOutcome>> {
        let left_taint = self.pe_taint(left).map(Taint::path);
        let right_taint = self.pe_taint(right).map(Taint::path);
        self.check_initial_memory_limit()?;
        let (unknown, known, op, path) = match (left_taint, right_taint) {
            (Some(Some((Class::Unknown, path))), None) => (left, right, op, path),
            (None, Some(Some((Class::Unknown, path)))) => (right, left, mirror(op), path),
            _ => return Ok(None),
        };
        if !self.pe_sites_allowed() {
            return Ok(None);
        }
        let value = self.pe_raw(known)?;
        let pc = self.pc;
        let strict = self.strict_builtin_errors && !matches!(op, Operator::Eq | Operator::Ne);
        let json =
            matches!(value, Value::Undefined) || is_lossless(&value, &mut || self.pe_checkpoint())?;
        if let Some(pe) = self.pe_mut() {
            pe.mark_used(unknown);
            if !json {
                pe.flag(Reason::NotJson, pc);
            }
            if strict {
                pe.flag(Reason::StrictCompare, pc);
            }
        }
        let defined = !matches!(value, Value::Undefined);
        let cond = Cond {
            kind: ResidualKind::ConditionHolds,
            op: Some(op),
            path,
            value: Some(value),
            pc,
        };
        match dest {
            Some(dest) if defined => {
                let taint = Taint::Cond {
                    cond: Box::new(cond),
                    used: false,
                };
                self.pe_set(dest, Value::Bool(true), Some(taint))?;
            }
            Some(dest) => self.set_register(dest, Value::Undefined)?,
            None => {
                if defined {
                    if let Some(pe) = self.pe_mut() {
                        pe.record(cond);
                    }
                }
                self.handle_condition(defined)?;
            }
        }
        Ok(Some(InstructionOutcome::Continue))
    }

    fn pe_guard(&mut self, register: u8, mode: GuardMode) -> Result<Option<InstructionOutcome>> {
        let pc = self.pc;
        let kind = match mode {
            GuardMode::Condition => ResidualKind::Truthy,
            GuardMode::NotUndefined => ResidualKind::Exists,
            GuardMode::Not => return Ok(None),
        };
        let cond = match self.pe_taint(register) {
            Some(taint) => match *taint {
                Taint::Unknown { ref path, .. } => Cond {
                    kind,
                    op: None,
                    path: path.clone(),
                    value: None,
                    pc,
                },
                Taint::Cond { ref cond, .. } if matches!(kind, ResidualKind::Truthy) => {
                    (**cond).clone()
                }
                _ => return Ok(None),
            },
            None => return Ok(None),
        };
        self.check_initial_memory_limit()?;
        if !self.pe_sites_allowed() {
            return Ok(None);
        }
        if let Some(pe) = self.pe_mut() {
            pe.mark_used(register);
            pe.record(cond);
        }
        self.handle_condition(true)?;
        Ok(Some(InstructionOutcome::Continue))
    }

    /// Starts a body of the shadowed frame.
    #[cold]
    #[inline(never)]
    pub(super) fn pe_body_start(&mut self) {
        let depth = self.pe_depth();
        if let Some(pe) = self.pe_mut().filter(|pe| pe.in_frame(depth)) {
            pe.shadow.clear();
            pe.attempt.clear();
        }
    }

    /// Keep a successful body's conditions; a failed body may retain loop output.
    #[cold]
    #[inline(never)]
    pub(super) fn pe_body_finished(&mut self, result_reg: u8, succeeded: bool) -> Result<()> {
        let (depth, pc) = (self.pe_depth(), self.pc);
        let value = self.pe_raw(result_reg)?;
        let Some(pe) = self.pe.as_deref_mut().filter(|pe| pe.in_frame(depth)) else {
            return Ok(());
        };
        if !succeeded {
            if !pe.attempt.is_empty() && value != Value::Undefined {
                pe.flag(Reason::BodyError, pc);
            }
            return Ok(());
        }
        if pe.shadow.remove(&result_reg).is_some() {
            pe.flag(Reason::RuleValue, pc);
        }
        pe.flag_unused(pc);
        let attempt = core::mem::take(&mut pe.attempt);
        if !attempt.is_empty() && !matches!(value, Value::Undefined) {
            pe.committed.push((attempt, value));
        }
        Ok(())
    }
}

fn location(program: &Program, pc: usize) -> Option<SourceLocation> {
    let span = program.get_instruction_span(pc)?;
    Some(SourceLocation {
        file: program.sources.get(span.source_index)?.name.clone(),
        line: span.line,
        column: span.column,
    })
}

fn condition(
    program: &Program,
    rule: Option<String>,
    cond: Cond,
    checkpoint: &mut impl FnMut() -> Result<()>,
) -> core::result::Result<Option<ResidualCondition>, ExplainError> {
    let path = render_path(cond.path.0, &cond.path.1, checkpoint)?;
    let text = match (cond.op, cond.value.as_ref()) {
        (Some(op), Some(value)) => {
            if !is_lossless(value, checkpoint)? {
                return Ok(None);
            }
            let value = value.json_string_with_checkpoint(false, checkpoint)?;
            let rendered = format!("{path} {} {}", op_text(op), value);
            checkpoint()?;
            rendered
        }
        _ => path.clone(),
    };
    checkpoint()?;
    Ok(Some(ResidualCondition {
        text,
        kind: cond.kind,
        operator: cond.op,
        input_path: Some(path),
        value: cond.value,
        negated: Vec::new(),
        call: None,
        rule,
        location: location(program, cond.pc),
    }))
}

fn warning(program: &Program, reason: Option<Reason>, pc: usize) -> String {
    let text = match reason {
        None => {
            let kind = program
                .instructions
                .get(pc)
                .map(|i| {
                    let debug = format!("{i:?}");
                    debug
                        .split([' ', '{', '('])
                        .next()
                        .unwrap_or_default()
                        .to_string()
                })
                .unwrap_or_default();
            format!("`{kind}` reads a value that depends on unknown input")
        }
        Some(Reason::Budget) => return String::from("residual budget exceeded"),
        Some(Reason::OutsideFrame) => {
            String::from("unknown input is read outside the queried rule's body")
        }
        Some(Reason::Unconstrained) => {
            String::from("a value that depends on unknown input is not checked")
        }
        Some(Reason::NotJson) => {
            String::from("a residual value cannot be represented losslessly as JSON")
        }
        Some(Reason::StrictCompare) => {
            String::from("an ordering comparison of unknown input may raise a type error")
        }
        Some(Reason::BodyError) => {
            String::from("a failed rule body retains output that depends on unknown input")
        }
        Some(Reason::ContextResidual) => {
            String::from("conditions on the `context` root can't be reported yet")
        }
        Some(Reason::NotRuleQuery) => {
            String::from("conditions are reported only for a query that names one rule")
        }
        Some(Reason::RuleShape) => String::from(
            "conditions are reported only for a complete rule with one body and no default",
        ),
        Some(Reason::RuleValue) => String::from("the rule value depends on unknown input"),
    };
    let mut text = format!("partial evaluation unsupported: {text}");
    if let Some(span) = program.get_instruction_span(pc) {
        if let Some(source) = program.sources.get(span.source_index) {
            let _ = write!(text, " at {}:{}:{}", source.name, span.line, span.column);
        }
    }
    text
}

#[cfg(test)]
#[allow(
    clippy::panic_in_result_fn,
    clippy::indexing_slicing,
    clippy::field_reassign_with_default,
    clippy::shadow_unrelated
)]
mod tests;
