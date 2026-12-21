// ==============================================================================
// Inference Orchestration — SCC groups, generalization, extrude
// ==============================================================================
//
// This module drives the overall inference process: iterating over SCC groups,
// inferring each definition, resolving pending constraints, and generalizing
// type variables via SimpleSub's level-based approach (extrude).

use std::sync::Arc;
use std::time::Instant;

/// Execute `$body`, measure wall-clock time, and run `$log` if elapsed exceeds
/// `$threshold_ms`. `$log` receives `$elapsed` as a `Duration` binding.
macro_rules! log_if_slow {
    ($threshold_ms:expr, $body:expr, |$elapsed:ident| $log:expr) => {{
        let __t = Instant::now();
        let __result = $body;
        let $elapsed = __t.elapsed();
        if $elapsed.as_millis() > $threshold_ms {
            $log;
        }
        __result
    }};
}

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    CheckCtx, InferOutcome, InferenceError, InferenceMode, InferenceResult, Located, LocatedError,
    Polarity, PolyTy, TyId, Warning,
};
use crate::collect::{canonicalize_standalone_shared, Collector};
use crate::diagnostic;
use crate::diagnostic::TixDiagnostic;
use crate::infer_expr::{
    BinConstraint, DeferredOp, PendingHasField, PendingMerge, PendingOverload, PendingWithFallback,
};
use crate::storage::{InstanceVars, TypeEntry};
use lang_ast::nameres::{DependentGroup, GroupedDefs};
use lang_ast::Expr;
use lang_ty::simplify::simplify;
use lang_ty::{Frozen, OpKind, PrimitiveTy, SArena, SNode, SRef, Ty};

/// What an extrusion does with the variables it copies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExtrudeMode {
    /// An instance: copies take both bound sets and are linked to their
    /// originals (see `freshen_var`).
    Instance,
    /// A probe of what a type requires: copies take upper bounds only,
    /// unlinked (see `check_defaults`).
    Requirements,
}

/// One running extrusion: which variables it copies, and the copies so far.
struct Extrusion {
    /// Variables at or above this level are copied.
    floor: u32,
    /// Upper bounds allocated at or after this slot are links, not copied.
    end: usize,
    mode: ExtrudeMode,
    /// Original → copy, for variables and concrete types (identity when
    /// unchanged).
    cache: FxHashMap<TyId, TyId>,
    /// Frozen import instances: original → copy.
    insts: FxHashMap<u32, u32>,
}

/// Whether an overload copy that still shares a variable operand with the
/// original is kept.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SharedOperand {
    Keep,
    /// Resolving it against a default alone would pin the shared variable.
    Skip,
}

/// The primitive an operator reads `ty` as: a record with `outPath` or
/// `__toString` is a string to `+`.
fn operator_prim(op: lang_ast::OverloadBinOp, ty: &Ty<TyId>) -> Option<PrimitiveTy> {
    match ty {
        Ty::Primitive(prim) => Some(*prim),
        Ty::AttrSet(attr) if op == lang_ast::OverloadBinOp::Add && attr.is_coercible() => {
            Some(PrimitiveTy::String)
        }
        _ => None,
    }
}

/// The upper bounds of `bounded`'s operator results (pairs of result and
/// bound) that a use can change, one pair per member of a bound. Left out:
/// - an operator none of whose operands reaches a quantified var of the
///   type: it is the same at every use, checked where it was written;
/// - `number` on `- * /`, which the operator implies;
/// - a var found nowhere else in `canon` (the slot a result flows into).
fn required_op_bounds(
    canon: &crate::collect::LocalCanon,
    compared: &[SRef],
    bounded: &[SRef],
) -> Vec<(SRef, SRef)> {
    let arena = &canon.arena;
    let outer = |var: u32| canon.outer.iter().any(|&(n, _)| n == var);

    let mut typed = vars_under(arena, &[&[canon.root], compared].concat());
    typed.retain(|&var| !outer(var));
    let varies = |result: SRef| {
        let SNode::Op(op) = &arena[result] else {
            return false;
        };
        let is_typed =
            |node: &SNode| lang_ty::TyNode::var(node).is_some_and(|v| typed.contains(&v));
        op.args
            .iter()
            .any(|&arg| arena.any_node_matches(arg, &is_typed))
    };

    let pairs: Vec<(SRef, Vec<SRef>)> = bounded
        .chunks(2)
        .filter(|refs| varies(refs[0]))
        .map(|refs| {
            let members = match &arena[refs[1]] {
                SNode::Intersection(members) => members.to_vec(),
                SNode::Top => Vec::new(),
                _ => vec![refs[1]],
            };
            (refs[0], members)
        })
        .collect();

    // Vars outside the bare var members of bounds.
    let is_var = |node: SRef| lang_ty::TyNode::var(&arena[node]).is_some();
    let mut roots = vec![canon.root];
    roots.extend(compared);
    roots.extend(pairs.iter().map(|(result, _)| *result));
    let in_bounds = pairs
        .iter()
        .flat_map(|(_, members)| members.iter().copied());
    roots.extend(in_bounds.filter(|&member| !is_var(member)));
    let used = vars_under(arena, &roots);

    let mut required = Vec::new();
    for (result, members) in pairs {
        let SNode::Op(op) = &arena[result] else {
            continue;
        };
        let numeric = matches!(op.kind, OpKind::Sub | OpKind::Mul | OpKind::Div);
        for member in members {
            let implied = numeric && arena[member] == SNode::Primitive(PrimitiveTy::Number);
            let filler = lang_ty::TyNode::var(&arena[member])
                .is_some_and(|var| !used.contains(&var) && !outer(var));
            if !implied && !filler {
                required.push((result, member));
            }
        }
    }
    required
}

/// The var numbers reachable from `roots`.
fn vars_under(arena: &SArena, roots: &[SRef]) -> FxHashSet<u32> {
    let mut vars = FxHashSet::default();
    let mut seen = FxHashSet::default();
    let mut stack = roots.to_vec();
    while let Some(node) = stack.pop() {
        if !seen.insert(node) {
            continue;
        }
        if let Some(var) = lang_ty::TyNode::var(&arena[node]) {
            vars.insert(var);
        }
        lang_ty::TyNode::for_each_child(&arena[node], &mut |child| stack.push(child));
    }
    vars
}

/// What a value compared with `member` must be: a number, string or path.
fn compare_kind(member: &Ty<TyId>) -> Option<PrimitiveTy> {
    match member {
        Ty::Primitive(prim) if prim.is_number() => Some(PrimitiveTy::Number),
        Ty::Primitive(prim @ (PrimitiveTy::String | PrimitiveTy::Path)) => Some(*prim),
        _ => None,
    }
}

/// Whether `<` orders the two: numbers, or two strings or two paths.
fn comparable(l: PrimitiveTy, r: PrimitiveTy) -> bool {
    match (l, r) {
        _ if l.is_number() && r.is_number() => true,
        (PrimitiveTy::String, PrimitiveTy::String) | (PrimitiveTy::Path, PrimitiveTy::Path) => true,
        _ => false,
    }
}

/// Read current process RSS from /proc/self/statm (Linux). Returns MB, or 0
/// on non-Linux platforms.
pub fn rss_mb() -> f64 {
    std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|s| s.split_whitespace().nth(1)?.parse::<u64>().ok())
        .map(|pages| (pages * 4096) as f64 / (1024.0 * 1024.0))
        .unwrap_or(0.0)
}

/// Result of attempting to resolve a single overloaded binary operation.
enum OverloadProgress {
    /// Both operands were concrete; the return type has been fully constrained.
    FullyResolved,
    /// Some constraints were added (e.g. Number upper bound) but the overload
    /// still needs another iteration to fully resolve.
    PartialProgress,
    /// No new constraints could be added — operands are still unknown.
    NoProgress,
}

/// Walk a function type to extract the AttrSet field types from
/// the parameter position. Returns a map of field name → SRef within
/// the same arena, or None if the type isn't a function with an AttrSet param.
fn extract_lambda_param_fields(arena: &SArena, func_ty: SRef) -> Option<lang_ty::FieldMap<SRef>> {
    let mut ty = &arena[func_ty];
    // Unwrap Named wrappers
    while let SNode::Named(_, inner) = ty {
        ty = &arena[*inner];
    }
    let param_ref = match ty {
        SNode::Lambda { param, .. } => *param,
        _ => return None,
    };
    // Unwrap Named on param
    let mut param_ty = &arena[param_ref];
    while let SNode::Named(_, inner) = param_ty {
        param_ty = &arena[*inner];
    }
    match param_ty {
        SNode::AttrSet(attr) => Some(attr.fields.clone()),
        _ => None,
    }
}

impl CheckCtx<'_> {
    pub fn infer_prog(self, groups: GroupedDefs) -> Result<InferenceResult, Box<TixDiagnostic>> {
        let (result, diagnostics, _outcome) = self.infer_prog_partial(groups);
        // Return the first error diagnostic (skip warnings like UnresolvedName).
        for diag in diagnostics {
            if !diag.kind.is_warning() {
                return Err(Box::new(diag));
            }
        }
        Ok(result)
    }

    /// Inference entry point that always produces an InferenceResult, even when
    /// errors occur. Errors are collected rather than short-circuiting — SCC
    /// groups after a failed one still get inferred, so the LSP can show types
    /// for successfully-inferred bindings alongside error diagnostics.
    ///
    /// Returns `(result, diagnostics, outcome)`. On `Cancelled` the result is
    /// incomplete and should be discarded.
    pub fn infer_prog_partial(
        self,
        groups: GroupedDefs,
    ) -> (InferenceResult, Vec<TixDiagnostic>, InferOutcome) {
        self.infer_prog_impl(groups, None, InferenceMode::Full)
    }

    /// [`infer_prog_partial`] with a choice of how much to canonicalize.
    pub fn infer_prog_with_mode(
        self,
        groups: GroupedDefs,
        mode: InferenceMode,
    ) -> (InferenceResult, Vec<TixDiagnostic>, InferOutcome) {
        self.infer_prog_impl(groups, None, mode)
    }

    /// Like [`infer_prog_partial`], but stops after the given SCC group and
    /// skips infer_root/interpolation checks and expr-level canonicalization —
    /// only name-level types are needed by the partial-inference consumers.
    pub fn infer_prog_up_to_group(
        self,
        groups: GroupedDefs,
        stop_after_group: usize,
    ) -> (InferenceResult, Vec<TixDiagnostic>, InferOutcome) {
        self.infer_prog_impl(groups, Some(stop_after_group), InferenceMode::Full)
    }

    fn infer_prog_impl(
        mut self,
        groups: GroupedDefs,
        stop_after_group: Option<usize>,
        mode: InferenceMode,
    ) -> (InferenceResult, Vec<TixDiagnostic>, InferOutcome) {
        self.mode = mode;

        // Pre-allocate TyIds for all names and expressions so they can be
        // referenced before they are inferred (needed for recursive definitions).
        let len = self.syntax.module.names().len() + self.syntax.module.exprs().len();
        for _ in 0..len {
            self.new_var();
        }

        let mut errors = Vec::new();

        // Pre-apply type annotations and context args on the entry Lambda's
        // pattern fields BEFORE SCC groups run. Without this, parameter types
        // (e.g. `lib :: Lib` from stubs) only flow in during infer_root()
        // which runs AFTER the SCC groups. That's too late: bindings like
        // `warnIf = lib.trivial.warnIf` would see an unconstrained `lib`
        // variable, and the stub's polymorphic types would only propagate
        // via plain constrain (not extrude), sharing type variables across
        // all call sites.
        if let Some(err) = self.pre_apply_entry_lambda_annotations() {
            errors.push(err);
        }

        self.record_param_levels(&groups);

        let n_groups = groups.len();
        for (i, group) in groups.into_iter().enumerate() {
            if stop_after_group.is_some_and(|stop| i > stop) {
                break;
            }
            // Check memory pressure / cancellation before each SCC group.
            // Partial results (types inferred so far) are still returned.
            if self.budget.should_bail() {
                log::warn!("inference bailed out after {i}/{n_groups} SCC groups");
                break;
            }
            let group_names: Vec<_> = group
                .iter()
                .map(|d| self.syntax.module[d.name()].text.as_str().to_owned())
                .collect();
            let group_errors =
                log_if_slow!(50, self.infer_scc_group(group), |elapsed| log::debug!(
                    "SCC group {i}/{n_groups} ({}) took {:.1}ms (slots: {}, RSS: {:.0}MB)",
                    group_names.join(", "),
                    elapsed.as_secs_f64() * 1000.0,
                    self.types.storage.len(),
                    rss_mb(),
                ));
            errors.extend(group_errors);
        }

        let interpolation_diagnostics = if stop_after_group.is_some() {
            // Partial inference: only name-level types up to the stop group
            // are needed — no root inference or interpolation validation.
            Vec::new()
        } else if !self.budget.should_bail() {
            let root_err = log_if_slow!(10, self.infer_root(), |elapsed| log::debug!(
                "infer_root took {:.1}ms (cache: {}, slots: {}, RSS: {:.0}MB)",
                elapsed.as_secs_f64() * 1000.0,
                self.types.constrain_cache.len(),
                self.types.storage.len(),
                rss_mb(),
            ));
            if let Err(err) = root_err {
                errors.push(err);
            }

            // Validate string interpolation sub-expressions now that all types
            // are as resolved as they'll get. Emit diagnostics for types that
            // Nix cannot interpolate (int, bool, float, null, list, lambda).
            self.check_interpolation_types()
        } else {
            log::warn!("skipping infer_root due to memory pressure");
            self.check_interpolation_types()
        };

        // Convert internal errors and warnings to display-ready diagnostics
        // while we still have access to the TypeStorage for canonicalization.
        // Include deferred errors from lambda error recovery.
        errors.extend(std::mem::take(&mut self.diags.deferred_errors));
        let warnings = std::mem::take(&mut self.diags.warnings);
        let mut diagnostics =
            diagnostic::errors_to_diagnostics(&errors, &self.types.storage, self.syntax.module);
        diagnostics.extend(diagnostic::warnings_to_diagnostics(&warnings));
        diagnostics.extend(interpolation_diagnostics);

        // Over the memory budget, the bailed-out path skips expr-level
        // canonicalization and degrades name-level types to cheap fallbacks.
        self.budget.check_rss_before_canonicalization();

        if stop_after_group.is_some() {
            // Force bailed_out so finalize_inference skips expr
            // canonicalization and the signature.
            self.budget.force_bail();
        }

        // Capture before self is moved into Collector.
        let bailed_out = self.budget.should_bail();

        // Cancelled results are discarded; skip canonicalization.
        if self.budget.cancelled() {
            return (
                InferenceResult::empty(),
                diagnostics,
                InferOutcome::Cancelled,
            );
        }

        let mut collector = Collector::new(self);
        let result = log_if_slow!(
            50,
            collector.finalize_inference(mode),
            |elapsed| log::info!(
                "canonicalization took {:.1}ms (RSS: {:.0}MB)",
                elapsed.as_secs_f64() * 1000.0,
                rss_mb(),
            )
        );

        let outcome = match (collector.cancelled(), bailed_out) {
            (true, _) => InferOutcome::Cancelled,
            (false, true) => InferOutcome::BailedOut,
            (false, false) => InferOutcome::Complete,
        };
        (result, diagnostics, outcome)
    }

    /// Infer SCC groups 0..=`stop_after_group` only. Skips `infer_root` and
    /// expr-level canonicalization. Used by the coordinator to get binding
    /// types for `typeof` references in type exports without running full
    /// file inference.
    fn infer_root(&mut self) -> Result<(), LocatedError> {
        let expr_result = log_if_slow!(
            50,
            self.infer_expr(self.syntax.module.entry_expr),
            |elapsed| {
                log::info!(
                    "infer_root: infer_expr {:.1}ms (cache: {}, slots: {})",
                    elapsed.as_secs_f64() * 1000.0,
                    self.types.constrain_cache.len(),
                    self.types.storage.len(),
                );
            }
        );
        expr_result?;
        log_if_slow!(50, self.resolve_pending()?, |elapsed| log::info!(
            "infer_root: resolve_pending {:.1}ms (cache: {}, slots: {})",
            elapsed.as_secs_f64() * 1000.0,
            self.types.constrain_cache.len(),
            self.types.storage.len(),
        ));
        self.keep_unresolved_merges();
        Ok(())
    }

    /// Keep the merges still unresolved as `Merge(a, b)` results, resolved
    /// at each use of their scheme (a local binding's, or the file's).
    fn keep_unresolved_merges(&mut self) {
        for constraint in &self.deferred.active {
            if let super::PendingConstraint::Merge(mg) = constraint {
                self.types
                    .storage
                    .set_merge_result(mg.ret, (mg.lhs, mg.rhs));
            }
        }
    }

    /// Record the results of `remaining`'s operators under each of `names`,
    /// for their local schemes.
    fn keep_op_results(
        &mut self,
        names: &[lang_ast::NameId],
        remaining: &[super::PendingConstraint],
    ) {
        let results: Vec<TyId> = remaining
            .iter()
            .filter_map(|constraint| match constraint {
                super::PendingConstraint::Overload(ov) if matches!(ov.op, DeferredOp::Arith(_)) => {
                    Some(ov.constraint.ret)
                }
                super::PendingConstraint::Merge(mg) => Some(mg.ret),
                _ => None,
            })
            .collect();
        if results.is_empty() {
            return;
        }

        for &name in names {
            self.deferred
                .op_results
                .entry(name)
                .or_default()
                .extend(&results);
        }
    }

    /// Check each pending pattern default against how the body uses its
    /// field, on a copy of the field: the default must not become a lower
    /// bound of the field itself, or every call would see it mixed with the
    /// passed value. Calls omitting the field get it from the param record.
    ///
    /// Runs when the lambda's body is inferred, before any call constrains
    /// it. The copy takes the field's upper bounds only, unlinked: what the
    /// body requires. Overloads pending on the field get their own instance
    /// on the copy, resolved here and then dropped.
    /// Checks the defaults pushed from `start` on: the current lambda's.
    pub(crate) fn check_defaults(&mut self, start: usize) {
        let pending: Vec<_> = self.defaults.pending.drain(start..).collect();
        if pending.is_empty() {
            return;
        }

        let overloads: Vec<PendingOverload> = self
            .deferred
            .active
            .iter()
            .filter_map(|c| match c {
                super::PendingConstraint::Overload(ov) => Some(ov.clone()),
                _ => None,
            })
            .collect();
        let mut overload_copies = Vec::new();

        for pending in pending {
            let Some(level) = self.types.storage.get_var(pending.field).map(|v| v.level) else {
                continue;
            };

            let mut ex = self.begin_extrusion(level, usize::MAX, ExtrudeMode::Requirements);
            let copy = self.extrude_inner(pending.field, &mut ex);
            overload_copies.extend(self.copy_overloads(&overloads, &mut ex, SharedOperand::Skip));
            self.end_extrusion(ex);

            let saved = std::mem::replace(&mut self.current_expr, pending.at);
            if let Err(err) = self.constrain_at(pending.default, copy) {
                self.diags.deferred_errors.push(err);
                self.defaults.failed.insert(pending.default);
            }
            self.current_expr = saved;
        }

        if overload_copies.is_empty() {
            return;
        }
        let copies = overload_copies
            .into_iter()
            .map(super::PendingConstraint::Overload)
            .collect();
        let saved = std::mem::replace(&mut self.deferred.active, copies);
        if let Err(err) = self.resolve_pending() {
            self.diags.deferred_errors.push(err);
        }
        self.deferred.active = saved;
    }

    /// Instances of `overloads` on the copies made by `ex`: one per overload
    /// with an operand copied, its other operands copied too. A fixed point,
    /// since copying one overload's operands can bring in another's (chains
    /// sharing intermediate results, like `(a + b) + (c + d)`).
    fn copy_overloads(
        &mut self,
        overloads: &[PendingOverload],
        ex: &mut Extrusion,
        on_shared: SharedOperand,
    ) -> Vec<PendingOverload> {
        let mut copies = Vec::new();
        let mut done = vec![false; overloads.len()];
        loop {
            let mut progress = false;
            for (ov, done) in overloads.iter().zip(done.iter_mut()) {
                let BinConstraint {
                    lhs,
                    rhs,
                    ret,
                    at_expr,
                } = ov.constraint;
                if *done || ![lhs, rhs, ret].iter().any(|id| ex.cache.contains_key(id)) {
                    continue;
                }

                let constraint = BinConstraint {
                    lhs: self.extrude_inner(lhs, ex),
                    rhs: self.extrude_inner(rhs, ex),
                    ret: self.extrude_inner(ret, ex),
                    at_expr,
                };
                *done = true;
                progress = true;

                let shared = [
                    (lhs, constraint.lhs),
                    (rhs, constraint.rhs),
                    (ret, constraint.ret),
                ]
                .iter()
                .any(|&(original, copied)| original == copied && self.types.is_var(original));
                if shared && on_shared == SharedOperand::Skip {
                    continue;
                }
                if let DeferredOp::Arith(op) = ov.op {
                    let op_result = (op, constraint.lhs, constraint.rhs);
                    self.types.storage.set_op_result(constraint.ret, op_result);
                }
                copies.push(PendingOverload {
                    op: ov.op,
                    constraint,
                });
            }
            if !progress {
                return copies;
            }
        }
    }

    /// Pre-apply type annotations and context args on the entry expression's
    /// Lambda pattern fields. This runs before SCC groups so that parameter
    /// types (e.g. `lib :: Lib` from stubs) are available when bindings like
    /// `warnIf = lib.trivial.warnIf` are inferred.
    ///
    /// Without this, the annotations only flow in during `infer_root()` (after
    /// all SCC groups), and the stub's polymorphic type variables propagate
    /// via plain `constrain` rather than `extrude`, causing all call sites to
    /// share the same type variables.
    fn pre_apply_entry_lambda_annotations(&mut self) -> Option<LocatedError> {
        let module = self.syntax.module;
        let Expr::Lambda { pat: Some(pat), .. } = &module[module.entry_expr] else {
            return None;
        };

        // Determine effective context args: file-level context (tix.toml) or
        // doc comment context (/** context: nixos */) on the entry Lambda.
        let effective_context = if !self.inputs.context_args.is_empty() {
            Some(Arc::clone(&self.inputs.context_args))
        } else {
            self.resolve_doc_comment_context(self.syntax.module.entry_expr)
        };

        for &(name, _default_expr) in pat.fields.iter() {
            let Some(name) = name else { continue };
            let name_ty = self.ty_for_name_direct(name);

            if let Err(err) =
                self.apply_param_annotations(name, name_ty, effective_context.as_ref())
            {
                return Some(err);
            }

            // Record this name so Lambda inference in infer_root() skips it.
            self.pre_annotated_params.insert(name);
        }

        None
    }

    /// Apply a pattern-field's doc comment type annotation
    /// (e.g. `/** type: lib :: Lib */`) and any context arg type
    /// (from tix.toml or `/** context: <name> */`) to its param slot.
    /// Shared by `pre_apply_entry_lambda_annotations` and the Lambda arm of
    /// `infer_expr_inner` (which skips names already pre-annotated).
    pub(crate) fn apply_param_annotations(
        &mut self,
        name: lang_ast::NameId,
        name_ty: TyId,
        effective_context: Option<
            &Arc<rustc_hash::FxHashMap<smol_str::SmolStr, comment_parser::ParsedTy>>,
        >,
    ) -> Result<(), LocatedError> {
        self.apply_param_annotation(name, name_ty)?;

        let Some(ctx_args) = effective_context else {
            return Ok(());
        };
        let field_text = self.syntax.module[name].text.clone();
        let Some(ctx_ty) = ctx_args.get(&field_text).cloned() else {
            return Ok(());
        };

        // Frozen, like an import: each use materializes only the fields it
        // reaches, with fresh variables, so generics are instantiated per use
        // and the (large) type is never copied whole. Uses go through the
        // scheme rather than the name slot, so the slot (and the module's
        // signature) shows just the context type.
        // The slot gets an instance of its own: linking the scheme's would
        // lower it to the slot's level, sharing it between uses.
        let level = self.types.storage.current_level;
        let scheme = self.frozen_context_ty(&ctx_ty, level + 1);
        self.poly_type_env.insert(
            name,
            PolyTy {
                ty: scheme,
                level: level + 1,
                end: self.types.storage.len(),
            },
        );
        let slot = self.frozen_context_ty(&ctx_ty, level);
        self.constrain_equal(slot, name_ty)?;
        Ok(())
    }

    /// A context arg's type as a frozen import whose variables live at
    /// `level`. The canonical form is built once per alias registry and
    /// shared by every file.
    fn frozen_context_ty(&mut self, ty: &comment_parser::ParsedTy, level: u32) -> TyId {
        let registry = Arc::clone(&self.type_aliases);
        let owned = registry.frozen_context(ty, || {
            let interned = self.intern_fresh_ty(ty.clone());
            let storage = &self.types.storage;
            let (mut arena, root) =
                crate::collect::canonicalize_declared(storage, interned, Polarity::Positive);
            // Name vars from `a`, not by this file's storage ids: the frozen
            // type is cached and shown to every file using the context.
            // Renaming copies the nodes on the way to each var: drop the
            // originals, the frozen type stays resident.
            let root = arena.normalize_vars(root);
            let (arena, root) = arena.compact(root);
            lang_ty::Owned::new(Arc::new(arena), root).into()
        });
        self.new_frozen(&owned, level)
    }

    /// Canonicalize generalized `name`'s type `ty` to a scheme whose
    /// variables below `floor` stay shared.
    fn build_local_scheme(
        &mut self,
        name: lang_ast::NameId,
        ty: TyId,
        floor: u32,
    ) -> Option<crate::LocalScheme> {
        // Comparisons have no result in the type to carry them: the scheme
        // keeps them as constraints on its operands.
        let compares: Vec<(TyId, TyId, lang_ast::ExprId)> = self
            .deferred
            .carried
            .get(&name)
            .into_iter()
            .flatten()
            .filter(|ov| ov.op == DeferredOp::Compare)
            .map(|ov| (ov.constraint.lhs, ov.constraint.rhs, ov.constraint.at_expr))
            .collect();
        let op_results = self
            .deferred
            .op_results
            .get(&name)
            .cloned()
            .unwrap_or_default();

        let compared: Vec<(TyId, Polarity)> = compares
            .iter()
            .flat_map(|&(l, r, _)| [(l, Polarity::Positive), (r, Polarity::Positive)])
            .collect();
        let bounded: Vec<(TyId, Polarity)> = op_results
            .iter()
            .flat_map(|&ret| [(ret, Polarity::Positive), (ret, Polarity::Negative)])
            .collect();

        let canon = crate::collect::canonicalize_local_scheme(
            &self.types.storage,
            ty,
            floor,
            &self.defaults.failed,
            &compared,
            &bounded,
            &mut self.scheme_equiv,
        );
        let (compared, bounded) = canon.operands.split_at(compares.len() * 2);
        let compares = compares
            .iter()
            .zip(compared.chunks(2))
            .map(|(&(_, _, at), refs)| (refs[0], refs[1], at))
            .collect();
        let op_bounds = required_op_bounds(&canon, compared, bounded).into();
        let open = |node: &lang_ty::SNode| {
            lang_ty::TyNode::var(node).is_some() || matches!(node, lang_ty::SNode::Import(..))
        };
        if !canon.arena.any_node_matches(canon.root, &open) {
            self.local_schemes.insert(name, None);
            return None;
        }
        let scheme = lang_ty::Scheme::local(lang_ty::Owned::new(Arc::new(canon.arena), canon.root));
        let scheme = lang_ty::SchemeRef::new(scheme, canon.root);
        let outer = canon.outer.into();
        let scheme = crate::LocalScheme {
            ty: scheme,
            outer,
            compares,
            op_bounds,
        };
        self.local_schemes.insert(name, Some(scheme.clone()));
        Some(scheme)
    }

    /// `name`'s local scheme, built on its first use: by then the enclosing
    /// lambdas' params have their final levels, and what escaped into them
    /// is no longer quantified (`lower_escapes_into`).
    fn local_scheme(&mut self, name: lang_ast::NameId, poly: PolyTy) -> Option<crate::LocalScheme> {
        if let Some(scheme) = self.local_schemes.get(&name) {
            return scheme.clone();
        }
        // Already lazy: a context arg.
        if matches!(
            self.types.storage.get(poly.ty),
            TypeEntry::Concrete(Ty::Frozen(_))
        ) {
            return None;
        }
        self.build_local_scheme(name, poly.ty, poly.level)
    }

    /// A lazy instance of node `ty` of a local scheme at the current level.
    fn instantiate_local(&mut self, scheme: &crate::LocalScheme, ty: &lang_ty::SchemeRef) -> TyId {
        let level = self.types.storage.current_level;
        let id = self.new_frozen(ty, level);
        let TypeEntry::Concrete(Ty::Frozen(frozen)) = self.types.storage.get(id) else {
            unreachable!("new_frozen allocates a Frozen");
        };
        let inst = frozen.inst;

        // A scheme that is an import instantiates the imported type: its
        // vars are numbered apart from the outer vars and constraints here.
        if matches!(scheme.ty.get(), SNode::Import(..)) {
            return id;
        }
        let iv = self
            .types
            .storage
            .instance_mut(inst)
            .vars
            .get_or_insert_default();
        for &(n, var) in scheme.outer.iter() {
            iv.vars.insert(n, var);
        }
        for &(lhs, rhs, at) in scheme.compares.iter() {
            let lhs = self.materialize(&Frozen {
                ty: scheme.ty.at(lhs),
                inst,
            });
            let rhs = self.materialize(&Frozen {
                ty: scheme.ty.at(rhs),
                inst,
            });
            self.defer_compare_at(lhs, rhs, at);
        }
        for &(result, bound) in scheme.op_bounds.iter() {
            let result = self.materialize(&Frozen {
                ty: scheme.ty.at(result),
                inst,
            });
            let bound = self.materialize(&Frozen {
                ty: scheme.ty.at(bound),
                inst,
            });
            if let Err(err) = self.constrain_at(result, bound) {
                self.diags.deferred_errors.push(err);
            }
        }
        id
    }

    /// A fresh instance of `scheme`.
    pub(crate) fn instantiate_scheme(&mut self, scheme: PolyTy) -> TyId {
        self.extrude_above(scheme.ty, scheme.level, scheme.end, None)
    }

    /// Bind `name` to its inferred value: link the name slot and apply its
    /// doc comment annotation. Errors are returned alongside the type, not
    /// propagated, so one bad binding never aborts its siblings. On a failed
    /// `value`, the binding gets a fresh var so downstream refs stay valid.
    pub(crate) fn bind_name(
        &mut self,
        name: lang_ast::NameId,
        value: Result<TyId, LocatedError>,
    ) -> (TyId, Option<LocatedError>) {
        let name_slot = self.ty_for_name_direct(name);

        let ty = match value {
            Ok(ty) => ty,
            Err(err) => {
                let fresh = self.new_var();
                // Best-effort: we're already in error recovery.
                let _ = self.constrain_equal(fresh, name_slot);
                return (fresh, Some(err));
            }
        };

        if let Some(known_ty) = self.usable_annotation(name) {
            return self.bind_annotated(name, known_ty, ty, name_slot);
        }

        // Named types flow through constrain_equal automatically.
        let err = self.constrain_equal(ty, name_slot).err();
        (ty, err)
    }

    /// Infer an SCC group, returning any errors that occurred. Cleanup (level
    /// exit, deferred overload bookkeeping, poly_type_env updates) always runs
    /// regardless of whether inference succeeded — this prevents level counter
    /// imbalance and ensures successfully-inferred names within the group are
    /// still recorded.
    fn infer_scc_group(&mut self, group: DependentGroup) -> Vec<LocatedError> {
        let scc_start = std::time::Instant::now();
        let scc_size = group.len();
        let cache_before = self.types.constrain_cache.len();
        let slots_before = self.types.storage.len();

        // Groups run hoisted, before the bindings that enclose them, so a
        // group nested in another binding's value gets a deeper level: the
        // enclosing lambda's params, raised to that binding's level later,
        // then stay below this group's schemes and are not quantified.
        let depth = group.iter().map(|d| d.depth()).min().unwrap_or_default();
        let outer_level = self.types.storage.current_level;
        let group_level = outer_level + depth + 1;
        self.types.storage.set_level(group_level);

        // Lift pre-allocated name vars to the current (inner) level so that
        // type variables created during inference of this group are at the
        // right level for generalization.
        for def in &group {
            let name_ty = self.ty_for_name_direct(def.name());
            self.set_slot_level(name_ty, self.types.storage.current_level);
        }

        // Also lift pre-allocated expression slots for all sub-expressions
        // within this group's definitions. Without this, expression slots
        // remain at level 0 and aren't extruded during instantiation,
        // creating a back-channel through which use-site constraints leak
        // back to the original polymorphic type variables.
        for def in &group {
            self.lift_expr_slots(def.expr());
        }

        self.budget.begin_group(self.types.work());
        let (inferred, errors) = self.infer_scc_group_inner(&group);
        if self.budget.end_group() {
            self.abandon_group(&group, outer_level);
            return errors;
        }

        // --- Cleanup always runs, even on error ---

        // Move unresolved overloads to the per-name carried map — they'll be
        // re-instantiated per call-site during extrusion of that name.
        self.keep_unresolved_merges();
        let remaining = std::mem::take(&mut self.deferred.active);
        let group_names: Vec<lang_ast::NameId> = group.iter().map(|d| d.name()).collect();
        self.keep_op_results(&group_names, &remaining);
        for constraint in remaining {
            if let super::PendingConstraint::Overload(ov) = constraint {
                if group_names.len() == 1 {
                    self.deferred
                        .carried
                        .entry(group_names[0])
                        .or_default()
                        .push(ov);
                } else {
                    // Mutual recursion: clone overloads to each name in the group
                    for &name_id in &group_names {
                        self.deferred
                            .carried
                            .entry(name_id)
                            .or_default()
                            .push(ov.clone());
                    }
                }
            }
            // Merges and HasField constraints are discarded here — they're
            // only relevant within their SCC group. (Constraints that couldn't
            // resolve within the group remain unresolved, matching the
            // previous behavior.)
        }

        // Snapshot canonical types before use-site extrusions add bounds.
        if self.mode == InferenceMode::Full {
            self.snapshot_early_canonical(&group, &inferred);
        }

        // Lift any sub-level variables in the type graph to the current SCC
        // level. Stub-interned variables (created at level 0 during annotation
        // processing) would otherwise be treated as non-polymorphic by extrusion,
        // causing all call sites to share the same type variables.
        for &(_, ty) in &inferred {
            self.lift_reachable_vars(ty);
        }

        self.compact_scc_graph(slots_before, &group_names);

        self.types.storage.set_level(outer_level);
        let group_end = self.types.storage.len();

        // Record the inferred type in poly_type_env for successfully-inferred
        // names. Keep the variable: no single lower bound stands for it, as
        // several are a union and a subtype variable is recorded only on its
        // own upper bounds.
        let inferred_names: FxHashSet<_> = inferred.iter().map(|&(n, _)| n).collect();
        for (name_id, ty) in inferred {
            if self.poly_type_env.contains_idx(name_id) {
                continue;
            }

            // If the name slot has a Named lower bound (from type annotation),
            // wrap poly_ty in Named so that extrusion at usage sites preserves
            // the alias name (e.g. `Pkgs` instead of the structural attrset).
            let name_slot = self.ty_for_name_direct(name_id);
            let poly_ty = self.wrap_named_if_annotated(name_slot, ty);

            self.poly_type_env.insert(
                name_id,
                PolyTy {
                    ty: poly_ty,
                    level: group_level,
                    end: group_end,
                },
            );
        }

        // Also record defs that FAILED inference, using their pre-allocated
        // name slot. Without this, `infer_bindings_to_attrset` (for `rec {}`)
        // would re-infer the failed def's body from scratch at root level,
        // triggering a massive cascade of extrusions and constraint propagation
        // (e.g. gvariant.nix's `mkValue` creates 580K+ type slots when
        // re-inferred because it extrudes every other poly function).
        if !errors.is_empty() {
            for def in &group {
                let name_id = def.name();
                if !inferred_names.contains(&name_id) && !self.poly_type_env.contains_idx(name_id) {
                    let name_slot = self.ty_for_name_direct(name_id);
                    self.poly_type_env.insert(
                        name_id,
                        PolyTy {
                            ty: name_slot,
                            level: group_level,
                            end: group_end,
                        },
                    );
                }
            }
        }

        let scc_elapsed = scc_start.elapsed();
        log::trace!(
            "SCC group: {} defs, {:.1}ms, cache {} → {}, slots {} → {}, carried overloads: {}",
            scc_size,
            scc_elapsed.as_secs_f64() * 1000.0,
            cache_before,
            self.types.constrain_cache.len(),
            slots_before,
            self.types.storage.len(),
            self.deferred
                .carried
                .values()
                .map(|v| v.len())
                .sum::<usize>(),
        );

        errors
    }

    /// Give up on a group whose work passed the budget: its names become
    /// `any`, a fresh quantified variable, for every later reference. The
    /// bounds recorded so far each hold, so nothing they imply is wrong;
    /// they are only incomplete. Pending constraints are dropped, and the
    /// group's errors so far kept.
    fn abandon_group(&mut self, group: &DependentGroup, outer_level: u32) {
        self.deferred.active.clear();

        let group_level = self.types.storage.current_level;
        let names: Vec<_> = group.iter().map(|d| d.name()).collect();
        let anys: Vec<_> = names.iter().map(|_| self.new_var()).collect();
        let end = self.types.storage.len();
        for (&name, &ty) in names.iter().zip(&anys) {
            let poly = PolyTy {
                ty,
                level: group_level,
                end,
            };
            self.poly_type_env.insert(name, poly);
            self.display.early_canonical.remove(name);
            self.display.abandoned.insert(name);
        }
        self.types.storage.set_level(outer_level);

        let texts: Vec<_> = names
            .iter()
            .map(|&n| self.syntax.module[n].text.clone())
            .collect();
        log::info!("inference budget exceeded for {}", texts.join(", "));
        let at_expr = group.iter().next().map(|d| d.expr());
        self.diags.warnings.push(Located {
            payload: Warning::BudgetExceeded { names: texts },
            at_expr: at_expr.unwrap_or(self.syntax.module.entry_expr),
        });
    }

    /// Snapshot each successfully-inferred name's canonical type NOW, before
    /// exit_level and before use-site extrusions add concrete bounds.
    ///
    /// Canonicalize via name_slot (the pre-allocated variable for this name)
    /// rather than poly_ty (the concrete inferred type), because name_slot
    /// may have Named lower bounds from apply_type_annotation that aren't
    /// visible on the concrete type itself.
    fn snapshot_early_canonical(
        &mut self,
        group: &DependentGroup,
        inferred: &[(lang_ast::NameId, TyId)],
    ) {
        let canon_start = std::time::Instant::now();
        for &(name_id, bound_ty) in inferred {
            // A predicate is shown as bound: the name slot also holds the
            // same lambda with the `Pred` read as `bool`, and their union
            // would print as `(a -> bool) | (a -> a is T)`.
            let root = match self.is_predicate(bound_ty) {
                true => bound_ty,
                false => self.ty_for_name_direct(name_id),
            };
            let (mut arena, ty) = canonicalize_standalone_shared(
                &self.types.storage,
                root,
                Polarity::Positive,
                &mut self.display.early_equiv,
            );
            let simplified = simplify(&mut arena, ty);
            self.display
                .early_canonical
                .insert(name_id, (Arc::new(arena), simplified));
        }

        // Also capture early canonical for lambda parameter names by extracting
        // their field types from the enclosing function's early canonical.
        // Without this, PatField names only get late-canonicalized in positive
        // polarity, which shows only lower bounds (e.g. just `null` for `? null`
        // defaults instead of `null | { ... }`). The function's early canonical
        // has the correct type because the parameter variable appears in both
        // polarities within the function type, triggering co-occurring variable
        // detection.
        for def in group {
            let module = self.syntax.module;
            let Expr::Lambda { pat: Some(pat), .. } = &module[def.expr()] else {
                continue;
            };
            let Some((func_arena, func_ty)) = self.display.early_canonical.get(def.name()) else {
                continue;
            };
            let func_arena = Arc::clone(func_arena);
            let func_ty = *func_ty;

            let Some(field_types) = extract_lambda_param_fields(&func_arena, func_ty) else {
                continue;
            };
            for &(opt_name, _default) in pat.fields.iter() {
                let Some(name_id) = opt_name else { continue };
                let field_text = &self.syntax.module[name_id].text;
                if let Some(&field_tyref) = field_types.get(field_text) {
                    self.display
                        .early_canonical
                        .insert(name_id, (Arc::clone(&func_arena), field_tyref));
                }
            }
        }

        log::trace!(
            "  early canonicalization: {:.1}ms for {} names",
            canon_start.elapsed().as_secs_f64() * 1000.0,
            inferred.len(),
        );
    }

    /// Inner logic for SCC group inference. Returns the inferred (name, ty)
    /// pairs and any errors that occurred. Inference continues past errors —
    /// a failed binding gets a fresh unconstrained tyvar so that downstream
    /// references don't cascade into further phantom errors.
    fn infer_scc_group_inner(
        &mut self,
        group: &DependentGroup,
    ) -> (Vec<(lang_ast::NameId, TyId)>, Vec<LocatedError>) {
        let mut inferred: Vec<(lang_ast::NameId, TyId)> = Vec::new();
        let mut errors: Vec<LocatedError> = Vec::new();
        let infer_start = std::time::Instant::now();

        for def in group {
            if self.budget.halted() {
                break;
            }

            // If this binding sits inside a narrowing scope (detected during
            // SCC grouping in lang_ast), install the narrowing overrides so
            // that references to narrowed names (e.g. `pasta` after
            // `pasta != null`) get the narrowed type instead of the original.
            let saved = self.install_narrow_overrides(def.narrow_scope());

            let def_start = std::time::Instant::now();
            let value = self.infer_expr(def.expr());
            self.restore_narrow_overrides(saved);

            let name_id = def.name();
            log::trace!(
                "  def '{}': infer_expr {:.1}ms",
                self.syntax.module[name_id].text,
                def_start.elapsed().as_secs_f64() * 1000.0,
            );

            let (ty, err) = self.bind_name(name_id, value);
            errors.extend(err);
            inferred.push((name_id, ty));
        }

        let infer_elapsed = infer_start.elapsed();
        log::trace!(
            "  all defs inferred in {:.1}ms, pending: {} active",
            infer_elapsed.as_secs_f64() * 1000.0,
            self.deferred.active.len(),
        );

        // Resolve pending overload and merge constraints now that we have
        // type information from the entire SCC group.
        let resolve_start = std::time::Instant::now();
        if let Err(err) = self.resolve_pending() {
            errors.push(err);
        }
        log::trace!(
            "  resolve_pending: {:.1}ms",
            resolve_start.elapsed().as_secs_f64() * 1000.0,
        );

        (inferred, errors)
    }

    // ==========================================================================
    // Extrude — SimpleSub's replacement for instantiation
    // ==========================================================================
    //
    // When referencing a polymorphic name, we "extrude" its type to the current
    // level. Variables at a deeper level get fresh copies at the current level,
    // with appropriate subtyping constraints linking them to the original.

    pub fn extrude(&mut self, ty_id: TyId) -> TyId {
        let floor = self.types.storage.current_level;
        self.extrude_above(ty_id, floor, usize::MAX, None)
    }

    /// Instantiate a generalized name: a copy of its scheme's quantified
    /// variables. `None` if the name is not generalized yet.
    pub(crate) fn instantiate_name(&mut self, name: lang_ast::NameId) -> Option<TyId> {
        let poly = *self.poly_type_env.get(name)?;
        if let Some(scheme) = self.local_scheme(name, poly) {
            return Some(self.instantiate_local(&scheme, &scheme.ty));
        }
        Some(self.extrude_above(poly.ty, poly.level, poly.end, Some(name)))
    }

    /// A copy of the field at `keys` in `name`'s scheme, and how many keys it
    /// went through. It equals that field of a full instance, without copying
    /// the rest of the record or the carried overloads it doesn't reach.
    /// `None` if no key resolves statically.
    pub(crate) fn instantiate_field(
        &mut self,
        name: lang_ast::NameId,
        keys: &[smol_str::SmolStr],
    ) -> Option<(TyId, usize)> {
        let poly = *self.poly_type_env.get(name)?;

        if let Some(scheme) = self.local_scheme(name, poly) {
            let mut node = scheme.ty.clone();
            let mut depth = 0;
            for key in keys {
                let field = match node.get() {
                    SNode::AttrSet(set) if !set.is_optional(key) => set.fields.get(key).copied(),
                    _ => None,
                };
                let Some(field) = field else { break };
                node = node.at(field);
                depth += 1;
            }
            if depth == 0 {
                return None;
            }
            return Some((self.instantiate_local(&scheme, &node), depth));
        }

        let mut field = poly.ty;
        let mut depth = 0;
        for key in keys {
            let Some(inner) = self.scheme_field(field, key) else {
                break;
            };
            field = inner;
            depth += 1;
        }
        if depth == 0 {
            return None;
        }

        let copy = self.extrude_above(field, poly.level, poly.end, Some(name));
        Some((copy, depth))
    }

    /// The type of required field `key` of a scheme's record, through aliases.
    fn scheme_field(&self, ty: TyId, key: &str) -> Option<TyId> {
        match self.types.storage.get(ty) {
            TypeEntry::Concrete(Ty::Named(_, inner)) => self.scheme_field(*inner, key),
            TypeEntry::Concrete(Ty::AttrSet(set)) if !set.is_optional(key) => {
                set.fields.get(key).copied()
            }
            _ => None,
        }
    }

    /// Extrude copying the variables at or above `floor`, and of their upper
    /// bounds those allocated before `end`. Instantiating `name` also copies
    /// the overloads carried under it that the copy reaches: only those, so
    /// growth stays O(N) instead of O(3^N) when many groups carry overloads.
    fn extrude_above(
        &mut self,
        ty_id: TyId,
        floor: u32,
        end: usize,
        name: Option<lang_ast::NameId>,
    ) -> TyId {
        let mut ex = self.begin_extrusion(floor, end, ExtrudeMode::Instance);
        let result = self.extrude_inner(ty_id, &mut ex);

        // Taken out while copying, which needs `&mut self`.
        let carried = name.and_then(|name| {
            let overloads = std::mem::take(self.deferred.carried.get_mut(&name)?);
            Some((name, overloads))
        });
        if let Some((name, overloads)) = carried {
            let copies = self.copy_overloads(&overloads, &mut ex, SharedOperand::Keep);
            self.deferred.carried.insert(name, overloads);
            let copies = copies.into_iter().map(super::PendingConstraint::Overload);
            self.deferred.active.extend(copies);
        }

        self.end_extrusion(ex);
        result
    }

    fn begin_extrusion(&mut self, floor: u32, end: usize, mode: ExtrudeMode) -> Extrusion {
        // Reuse one scratch map across calls — extrude runs per reference,
        // and a fresh 64-slot map each time showed up in profiles.
        let mut cache = std::mem::take(&mut self.scratch.extrude);
        cache.clear();
        Extrusion {
            floor,
            end,
            mode,
            cache,
            insts: FxHashMap::default(),
        }
    }

    fn end_extrusion(&mut self, ex: Extrusion) {
        self.scratch.extrude = ex.cache;
    }

    fn extrude_inner(&mut self, ty_id: TyId, ex: &mut Extrusion) -> TyId {
        if let Some(&cached) = ex.cache.get(&ty_id) {
            return cached;
        }

        // Bail out early if memory pressure was detected or the group is
        // abandoned. Return the original type as-is — extrusion results will
        // be incomplete but we avoid spending unbounded time in the
        // bounds-copying loop.
        if self.budget.stopped() {
            return ty_id;
        }

        // Fast path: if the entire subtree is variable-free (only concrete
        // types / primitives, no type variables), it can never change during
        // extrusion regardless of level. Skip it in O(1).
        if self.types.variable_free.contains(&ty_id) {
            ex.cache.insert(ty_id, ty_id);
            return ty_id;
        }

        // Fast path: non-polymorphic variables (at or below current level) and
        // primitive/TyVar concrete types are returned as-is without cloning.
        match self.types.storage.get(ty_id) {
            TypeEntry::Concrete(Ty::Frozen(frozen)) => {
                let frozen = frozen.clone();
                let copy = self.extrude_frozen(ty_id, frozen, ex);
                ex.cache.insert(ty_id, copy);
                return copy;
            }
            TypeEntry::Variable(v) if v.level < ex.floor => {
                return ty_id;
            }
            TypeEntry::Concrete(
                Ty::Primitive(_) | Ty::Top | Ty::Bottom | Ty::StrLit(_) | Ty::TyVar(_),
            ) => {
                // Leaf concrete types are trivially variable-free.
                self.types.variable_free.insert(ty_id);
                return ty_id;
            }
            _ => {}
        }

        // Guard against stack overflow on deeply nested type graphs.
        lang_ast::stack::with_stack(|| {
            // Polymorphic variables: the fast path above returned the rest.
            if self.types.storage.get_var(ty_id).is_some() {
                return self.extrude_var(ty_id, ex);
            }

            // Clone to release the borrow on storage before calling &mut
            // self methods.
            let entry = self.types.storage.get(ty_id).clone();

            match entry {
                TypeEntry::Variable(_) => unreachable!("handled above"),
                TypeEntry::Concrete(mut ty) => {
                    // Lambda, AttrSet and Named can close a cycle (compaction
                    // pins variables of recursive types, e.g. `let self = {
                    // pkgs = self // { ... }; }` or a recursive alias's
                    // placeholder): a placeholder in the cache breaks it.
                    let placeholder =
                        matches!(ty, Ty::Lambda { .. } | Ty::AttrSet(_) | Ty::Named(..)).then(
                            || {
                                let placeholder = self.new_var();
                                ex.cache.insert(ty_id, placeholder);
                                placeholder
                            },
                        );

                    // A default that failed its definition check is dropped
                    // (see `failed_defaults`).
                    let mut changed = false;
                    if let Ty::AttrSet(attr) = &mut ty {
                        if attr
                            .defaults()
                            .any(|(_, d)| self.defaults.failed.contains(d))
                        {
                            attr.extras = attr
                                .extras
                                .filter_map(|&d| d, |d| !self.defaults.failed.contains(d));
                            changed = true;
                        }
                    }

                    // Children are copied in place. Copying through Inter
                    // is what makes narrowing survive generalization:
                    // Inter(α, ¬T) extrudes to Inter(α', ¬T').
                    ty.for_each_child_mut(|child| {
                        let copy = self.extrude_inner(*child, ex);
                        changed |= copy != *child;
                        *child = copy;
                    });

                    // Short-circuit: with every child unchanged, reuse the
                    // original node. Concrete types are immutable in
                    // TypeStorage, so sharing is safe; only type *variables*
                    // need fresh copies for polymorphism.
                    if !changed {
                        return self.extrude_reuse(ty_id, &mut ex.cache);
                    }
                    let result = self.alloc_concrete(ty);

                    // Link the placeholder to the result, so recursive
                    // references through it resolve to the copy. Cannot fail:
                    // both are fresh in this extrusion pass.
                    if let Some(placeholder) = placeholder {
                        self.constrain(result, placeholder).expect(
                            "extrude placeholder link: fresh copy and placeholder cannot conflict",
                        );
                        self.constrain(placeholder, result).expect(
                            "extrude placeholder link: fresh copy and placeholder cannot conflict",
                        );
                    }

                    // A copy of a default value is still a default value.
                    if self.types.storage.is_default_value(ty_id) {
                        self.types.storage.mark_default_value(result);
                    }

                    // Cache changed concrete types so repeated visits to the
                    // same TyId (from structural sharing) don't re-traverse
                    // the whole subtree. Safe because extrude_inner is
                    // deterministic for a given (ty_id, cache) pair.
                    ex.cache.insert(ty_id, result);
                    result
                }
            }
        })
    }

    /// Extrude a polymorphic variable: a fresh copy of it, or the type it
    /// is pinned to.
    fn extrude_var(&mut self, ty_id: TyId, ex: &mut Extrusion) -> TyId {
        let TypeEntry::Variable(v) = self.types.storage.get(ty_id) else {
            unreachable!("extrude_var called on a concrete type")
        };
        // Links to this scheme's earlier copies don't count (see
        // `freshen_var`).
        let upper = self.types.storage.upper_bounds_below(ty_id, ex.end);

        // If it has been pinned to a concrete type (has the same concrete
        // type as both a direct lower and upper bound), it was fully resolved
        // by e.g. overload resolution. Extrude the concrete type instead of
        // creating a fresh variable, to avoid losing the resolved type.
        if let Some(pinned) = self.types.pinned_prim(&v.lower_bounds, upper) {
            // Insert into cache so deferred overload re-instantiation
            // can find this var was extruded.
            let concrete_id = self.alloc_concrete(pinned);
            let result = self.extrude_inner(concrete_id, ex);
            ex.cache.insert(ty_id, result);
            return result;
        }

        // Truly polymorphic — create a fresh variable at the current level.
        let lower = v.lower_bounds.clone();
        let upper = upper.into();
        let fresh = self.new_var();
        ex.cache.insert(ty_id, fresh);
        self.freshen_var(ty_id, fresh, lower, upper, ex);
        fresh
    }

    /// `frozen` in its instance's copy.
    fn extrude_frozen(&mut self, ty_id: TyId, frozen: Frozen, ex: &mut Extrusion) -> TyId {
        let inst = self.extrude_instance(frozen.inst, ex);
        if inst == frozen.inst {
            return ty_id;
        }
        self.alloc_concrete(Ty::Frozen(Frozen { inst, ..frozen }))
    }

    /// `inst`'s copy. Instances below the floor are not quantified: shared,
    /// like variables.
    fn extrude_instance(&mut self, inst: u32, ex: &mut Extrusion) -> u32 {
        if self.types.storage.instance(inst).level < ex.floor {
            return inst;
        }
        match ex.insts.get(&inst) {
            Some(&copy) => copy,
            None => self.copy_instance(inst, ex),
        }
    }

    /// A new instance at the current level, with copies of the variables
    /// and imports `inst` has materialized.
    fn copy_instance(&mut self, inst: u32, ex: &mut Extrusion) -> u32 {
        let storage = &mut self.types.storage;
        let root = storage.instance(inst).root;
        let copy = storage.new_instance(storage.current_level, root);
        ex.insts.insert(inst, copy);

        let Some(iv) = &storage.instance(inst).vars else {
            return copy;
        };
        let vars: Vec<(u32, TyId)> = iv.vars.iter().map(|(&n, &var)| (n, var)).collect();
        let nested: Vec<_> = iv.nested.iter().map(|(&key, &n)| (key, n)).collect();
        let mut copied = InstanceVars::default();
        for (n, var) in vars {
            let var = self.extrude_inner(var, ex);
            copied.vars.insert(n, var);
        }
        for (key, nested) in nested {
            let inst = self.extrude_instance(nested, ex);
            copied.nested.insert(key, inst);
        }
        self.types.storage.instance_mut(copy).vars = Some(Box::new(copied));
        copy
    }

    /// Mark a concrete type as unchanged during extrusion: cache it as
    /// identity-mapped and mark variable-free. Returns the original TyId
    /// for use in early-return.
    #[inline(always)]
    fn extrude_reuse(&mut self, ty_id: TyId, cache: &mut FxHashMap<TyId, TyId>) -> TyId {
        cache.insert(ty_id, ty_id);
        self.types.try_mark_variable_free(ty_id);
        ty_id
    }

    /// Make `fresh` a copy of the polymorphic variable `original`: copies of
    /// both of its bound sets (SimpleSub's `freshenAbove`), plus the link
    /// `original <: fresh`.
    ///
    /// The cache maps one variable to one copy whatever the polarity it is
    /// reached at, so the copy needs both sets: a variable reached first as
    /// an input (`v` in `v: [v true]`) and then as an output must keep its
    /// output's lower bounds (`bool`).
    ///
    /// The link carries types that reach `original` later to every copy:
    /// in `x: let y = f0 x; in y.a`, `x` is not quantified in `y`, and
    /// `x <: original` is recorded only on `x`'s side. Links are not copied
    /// into later copies, which would make each use site feed the others.
    /// Once a scheme's group is done, constraints only add lower bounds to
    /// its variables, so the upper bounds allocated after it are links. The
    /// caller leaves those out up front (`upper_bounds_below`), so n uses
    /// don't each rescan the links of all earlier ones.
    fn freshen_var(
        &mut self,
        original: TyId,
        fresh: TyId,
        lower: smallvec::SmallVec<[TyId; 4]>,
        upper: smallvec::SmallVec<[TyId; 4]>,
        ex: &mut Extrusion,
    ) {
        if ex.mode == ExtrudeMode::Instance {
            for bound in lower {
                let extruded = self.extrude_inner(bound, ex);
                self.types.storage.add_lower_bound(fresh, extruded);
            }
        }

        for bound in upper {
            if usize::from(bound) >= ex.end {
                continue;
            }
            let extruded = self.extrude_inner(bound, ex);
            self.types.storage.add_upper_bound(fresh, extruded);
        }

        if ex.mode == ExtrudeMode::Instance {
            self.types.storage.add_link(original, fresh);
        }
    }

    // ==========================================================================
    // Pending constraint resolution
    // ==========================================================================
    //
    // After inferring an SCC group or the root, we resolve pending overload
    // and merge constraints. These are deferred because they need both operand
    // types to be at least partially known.

    /// Maximum number of fixed-point iterations for pending constraint
    /// resolution. Prevents infinite loops from constraints that alternate
    /// between `PartialProgress` and `NoProgress`.
    const MAX_RESOLVE_ITERATIONS: usize = 256;

    fn resolve_pending(&mut self) -> Result<(), LocatedError> {
        // Fixed-point loop: keep trying until no more progress.
        let mut iterations = 0;
        loop {
            if self.budget.halted() {
                break;
            }

            iterations += 1;
            if iterations > Self::MAX_RESOLVE_ITERATIONS {
                log::warn!(
                    "resolve_pending hit iteration limit ({}) with {} constraints remaining",
                    Self::MAX_RESOLVE_ITERATIONS,
                    self.deferred.active.len(),
                );
                break;
            }

            let mut made_progress = false;

            let pending = std::mem::take(&mut self.deferred.active);
            let mut remaining = Vec::new();

            for constraint in pending {
                match constraint {
                    super::PendingConstraint::Overload(ov) => {
                        self.current_expr = ov.constraint.at_expr;
                        match self
                            .try_resolve_overload(&ov)
                            .map_err(|err| self.locate_err(err))?
                        {
                            OverloadProgress::FullyResolved => made_progress = true,
                            OverloadProgress::PartialProgress => {
                                made_progress = true;
                                remaining.push(super::PendingConstraint::Overload(ov));
                            }
                            OverloadProgress::NoProgress => {
                                remaining.push(super::PendingConstraint::Overload(ov));
                            }
                        }
                    }
                    super::PendingConstraint::Merge(mg) => {
                        self.current_expr = mg.at_expr;
                        match self
                            .try_resolve_merge(&mg)
                            .map_err(|err| self.locate_err(err))?
                        {
                            true => made_progress = true,
                            false => remaining.push(super::PendingConstraint::Merge(mg)),
                        }
                    }
                    super::PendingConstraint::HasField(hf) => {
                        self.current_expr = hf.at_expr;
                        match self
                            .try_resolve_has_field(&hf)
                            .map_err(|err| self.locate_err(err))?
                        {
                            true => made_progress = true,
                            false => remaining.push(super::PendingConstraint::HasField(hf)),
                        }
                    }
                    super::PendingConstraint::WithFallback(wf) => {
                        self.current_expr = wf.at_expr;
                        match self
                            .try_resolve_with_fallback(&wf)
                            .map_err(|err| self.locate_err(err))?
                        {
                            true => made_progress = true,
                            false => remaining.push(super::PendingConstraint::WithFallback(wf)),
                        }
                    }
                }
            }

            // Resolving can defer more (list elements compared).
            remaining.append(&mut self.deferred.active);
            self.deferred.active = remaining;

            if !made_progress {
                break;
            }
        }

        Ok(())
    }

    fn try_resolve_overload(
        &mut self,
        ov: &PendingOverload,
    ) -> Result<OverloadProgress, InferenceError> {
        let c = &ov.constraint;
        let DeferredOp::Arith(op) = ov.op else {
            return self.try_resolve_compare(c);
        };
        let spec = crate::operators::overload_spec(op);
        let lhs = self.operand_members(c.lhs, Self::resolve_operand_concrete);
        let rhs = self.operand_members(c.rhs, Self::resolve_operand_concrete);

        // ---- Phase 1: Full Resolution — both operands known ----
        //
        // Every pair of members has a result: an `if` of an `int` and a
        // `float` gives both.
        if !lhs.is_empty() && !rhs.is_empty() {
            // Resolved either way: a failure is reported here, not again
            // wherever a scheme would carry the operator.
            self.types.storage.op_results.remove(&c.ret);
            let mut results = Vec::new();
            for l in &lhs {
                for r in &rhs {
                    let invalid =
                        || InferenceError::InvalidBinOp(Box::new((op, l.clone(), r.clone())));
                    let (Some(lp), Some(rp)) = (operator_prim(op, l), operator_prim(op, r)) else {
                        return Err(invalid());
                    };
                    let result = (spec.full_resolve)(&lp, &rp).ok_or_else(invalid)?;
                    if !results.contains(&result) {
                        results.push(result);
                    }
                }
            }
            let results: Vec<TyId> = results.into_iter().map(|p| self.alloc_prim(p)).collect();
            self.constrain_results(&results, c.ret)?;
            return Ok(OverloadProgress::FullyResolved);
        }
        // ---- Phase 2: Partial Resolution — at least one operand unknown ----
        //
        // Track the constrain_cache size so we can detect whether partial
        // resolution actually added new constraints. If the cache didn't grow,
        // the constraints were all redundant and re-iterating would produce an
        // infinite loop.
        let cache_size_before = self.types.constrain_cache.len();

        // --- 2a: Numeric operand → constrain unknown side to Number ---
        //
        // When one operand is a known numeric type, bound the unknown side and
        // result by Number. This gives e.g. `add 1` → `number -> number`
        // instead of `a -> b`.
        let numeric = |members: &[Ty<TyId>]| {
            !members.is_empty()
                && members
                    .iter()
                    .all(|t| matches!(t, Ty::Primitive(p) if p.is_number()))
        };
        let (lhs_numeric, rhs_numeric) = (numeric(&lhs), numeric(&rhs));

        if lhs_numeric || rhs_numeric {
            let number = self.alloc_prim(PrimitiveTy::Number);
            // Only constrain the unknown side — the known side is already concrete.
            if lhs_numeric {
                self.constrain(c.rhs, number)?;
            }
            if rhs_numeric {
                self.constrain(c.lhs, number)?;
            }
            // Result bounded above by Number. We only add upper bound (not lower)
            // so that later full resolution can pin to a more specific type like Int.
            self.constrain(c.ret, number)?;
        }

        // --- 2b: Known lhs type → pin return type early ---
        //
        // Use the spec's early_ret_from_lhs to check if the lhs type alone
        // determines the return type (e.g. string + _ → string, path + _ → path).
        let early: Vec<Option<PrimitiveTy>> = lhs
            .iter()
            .map(|l| operator_prim(op, l).and_then(|p| (spec.early_ret_from_lhs)(&p)))
            .collect();
        if let Some(&Some(ret_prim)) = early.first() {
            if early.iter().all(|&ret| ret == Some(ret_prim)) {
                let ret_id = self.alloc_prim(ret_prim);
                self.constrain(ret_id, c.ret)?;
                self.constrain(c.ret, ret_id)?;
            }
        }

        // ---- Progress detection ----
        //
        // If no new constraints were added, report NoProgress to prevent
        // infinite re-iteration of the deferred overload loop.
        if self.types.constrain_cache.len() > cache_size_before {
            Ok(OverloadProgress::PartialProgress)
        } else {
            Ok(OverloadProgress::NoProgress)
        }
    }

    /// Check `lhs < rhs`: every pair of members of one kind (lists
    /// elementwise). With one side known, the other is of its kind.
    fn try_resolve_compare(
        &mut self,
        c: &BinConstraint,
    ) -> Result<OverloadProgress, InferenceError> {
        let lhs = self.operand_members(c.lhs, Self::resolve_operand_concrete);
        let rhs = self.operand_members(c.rhs, Self::resolve_operand_concrete);
        if !lhs.is_empty() && !rhs.is_empty() {
            for l in &lhs {
                for r in &rhs {
                    self.compare_pair(l, r, c.at_expr)?;
                }
            }
            return Ok(OverloadProgress::FullyResolved);
        }

        let cache_size_before = self.types.constrain_cache.len();
        for (known, other) in [(&lhs, c.rhs), (&rhs, c.lhs)] {
            let mut kinds: Vec<PrimitiveTy> = known.iter().filter_map(compare_kind).collect();
            kinds.dedup();
            if let [kind] = kinds[..] {
                let kind = self.alloc_prim(kind);
                self.constrain(other, kind)?;
            }
        }
        match self.types.constrain_cache.len() > cache_size_before {
            true => Ok(OverloadProgress::PartialProgress),
            false => Ok(OverloadProgress::NoProgress),
        }
    }

    /// Check one pair of compared members. Lists compare elementwise.
    fn compare_pair(
        &mut self,
        l: &Ty<TyId>,
        r: &Ty<TyId>,
        at_expr: lang_ast::ExprId,
    ) -> Result<(), InferenceError> {
        if let (Ty::List(l_elem), Ty::List(r_elem)) = (l, r) {
            let (l_elem, r_elem) = (*l_elem, *r_elem);
            self.defer_compare_at(l_elem, r_elem, at_expr);
            return Ok(());
        }
        match (l, r) {
            (Ty::Primitive(lp), Ty::Primitive(rp)) if comparable(*lp, *rp) => Ok(()),
            _ => Err(InferenceError::TypeMismatch(Box::new((
                l.clone(),
                r.clone(),
            )))),
        }
    }

    /// Try to resolve a deferred has-field constraint.
    ///
    /// Returns Ok(true) if resolved (field found, or type is non-attrset meaning
    /// a TypeMismatch was already reported by the original constrain call).
    /// Returns Ok(false) if still pending (set type not yet concrete, or still open).
    /// Returns Err if the set resolved to a closed attrset without the field.
    fn try_resolve_has_field(&mut self, hf: &PendingHasField) -> Result<bool, InferenceError> {
        // Use find_concrete_through_inter so narrowed types like
        // Inter(α, {field: β}) expose the attrset for field lookup.
        let Some(concrete) = self.types.find_concrete_through_inter(hf.set_ty) else {
            return Ok(false); // not yet concrete
        };

        match concrete {
            Ty::AttrSet(attr) => {
                if let Some(&actual_field_ty) = attr.fields.get(&hf.field) {
                    // `x ? f` narrows to `{ f: ⊤, ... }`: present, of any type.
                    if self.types.is_top(actual_field_ty) {
                        return Ok(true);
                    }
                    // Field found — link the types. This is likely redundant with
                    // the existing constrain() from Select, but harmless (the
                    // constrain_cache deduplicates).
                    self.constrain(actual_field_ty, hf.field_ty)?;
                    Ok(true)
                } else if attr.dyn_ty.is_some() {
                    // Has a dynamic field type — the field might be satisfied
                    // by the dynamic portion. Keep pending.
                    // TODO: could constrain dyn_ty <: field_ty here.
                    Ok(false)
                } else if !attr.open {
                    // Closed attrset without the field, unless reported as
                    // the set flowed into the select.
                    if self
                        .diags
                        .missing_fields
                        .contains(&(hf.demand, hf.field.clone()))
                    {
                        return Ok(true);
                    }
                    Err(InferenceError::MissingField {
                        field: hf.field.clone(),
                        available: attr.fields.keys().cloned().collect(),
                    })
                } else {
                    // Still open — field might appear via future constraints.
                    Ok(false)
                }
            }
            // Non-attrset concrete type: the TypeMismatch (e.g. int vs attrset)
            // is already caught by the original constrain() in Select. Mark as
            // resolved to avoid double-reporting.
            _ => Ok(true),
        }
    }

    /// Try to resolve a deferred multi-`with` fallback constraint.
    ///
    /// Nix tries `with` environments inner-to-outer at runtime. We walk the
    /// env list (inner first) and pick the first env that definitely has the
    /// field. That env's value_ty is connected to the result variable. If an
    /// env is not yet concrete, we must wait (can't determine field presence).
    /// If all envs are concrete/closed and none has the field, it's an error.
    fn try_resolve_with_fallback(
        &mut self,
        wf: &PendingWithFallback,
    ) -> Result<bool, InferenceError> {
        let mut all_concrete_or_closed = true;

        for &(env_ty, value_ty) in &wf.envs {
            // Not yet concrete — can't determine field presence. We must stop
            // here and wait, because an inner env that's still unknown might
            // have the field, and we must respect shadowing order.
            let Some(env) = self.with_env_keys(env_ty) else {
                all_concrete_or_closed = false;
                break;
            };

            if env.fields.contains(&wf.field) {
                // This env has the field — it's the winner. Connect its value
                // variable to the result and stop.
                self.constrain(value_ty, wf.result)?;
                self.constrain(wf.result, value_ty)?;
                return Ok(true);
            }
            if !env.closed {
                // Dynamic or open: the field may still be present.
                all_concrete_or_closed = false;
                break;
            }
            // Closed without the field (or not an attrset: the constrain in
            // infer_reference reports that): try the next outer env.
        }

        if all_concrete_or_closed {
            // Every env is known-concrete and none has the field.
            // Collect available fields from all envs for the error message.
            let mut available: Vec<smol_str::SmolStr> = Vec::new();
            for &(env_ty, _) in &wf.envs {
                let Some(env) = self.with_env_keys(env_ty) else {
                    continue;
                };
                for key in env.fields {
                    if !available.contains(&key) {
                        available.push(key);
                    }
                }
            }
            return Err(InferenceError::MissingField {
                field: wf.field.clone(),
                available,
            });
        }

        // Still pending: at least one env is not concrete/closed, and no inner
        // env with the field has been found yet.
        Ok(false)
    }

    /// The field names of a `with` env, through aliases and frozen imports;
    /// `None` while it is not concrete. A non-attrset has no fields and is
    /// closed.
    fn with_env_keys(&mut self, env_ty: TyId) -> Option<WithEnvKeys> {
        let mut concrete = self.types.find_concrete_through_inter(env_ty)?;
        while let Ty::Named(_, inner) = concrete {
            concrete = self.types.find_concrete_through_inter(inner)?;
        }

        let keys = match concrete {
            Ty::AttrSet(attr) => WithEnvKeys {
                fields: attr.fields.into_keys().collect(),
                closed: !attr.open && attr.dyn_ty.is_none(),
            },
            Ty::Frozen(frozen) => {
                let owned = frozen.ty.through_imports();
                let root = owned.arena().unwrap_named(owned.node);
                match owned.arena().get(root) {
                    lang_ty::SNode::AttrSet(attr) => WithEnvKeys {
                        fields: attr.fields.keys().cloned().collect(),
                        closed: !attr.open && attr.dyn_ty.is_none(),
                    },
                    // A var (of the instance, or of the enclosing scope for a
                    // local scheme) or other wrapper: what it stands for.
                    _ => {
                        let materialized = self.materialize(&frozen);
                        return self.with_env_keys(materialized);
                    }
                }
            }
            _ => WithEnvKeys::NONE,
        };
        Some(keys)
    }

    /// Resolve an operand for overload/merge resolution: look through Inter
    /// wrappers for a concrete type, unwrap transparent Named layers, and
    /// intern Frozen imports so the caller's match sees the real constructor.
    pub(crate) fn resolve_operand_concrete(&mut self, id: TyId) -> Option<Ty<TyId>> {
        if let Some(prim) = self.types.narrowed_prim(id) {
            return Some(Ty::Primitive(prim));
        }
        let mut current = self.types.find_concrete_through_inter(id)?;
        while let Ty::Named(_, inner) = current {
            current = self.types.find_concrete_through_inter(inner)?;
        }
        if let Ty::Frozen(frozen) = &current {
            // The materialized root may itself be an alias (`OptionType`).
            let frozen = frozen.clone();
            let materialized = self.materialize(&frozen);
            return self.resolve_operand_concrete(materialized);
        }
        // A negation is a fact, not a type to resolve on: one reached
        // through a frozen narrowing (`α ∧ ¬path`) leaves the operand unknown.
        if matches!(current, Ty::Neg(_)) {
            return None;
        }
        if let Ty::Map { src, mapper, mods } = current {
            // The mapped record once `src` is one concrete record.
            let src = self.types.resolve_to_single_concrete_id(src)?;
            let record = self.map_src_record(src)?;
            let mapped = self.map_record(&record, mapper, mods).ok()?;
            return self.types.find_concrete(mapped);
        }
        if let Ty::KeyOp(op) = &current {
            // The rewritten type once the record argument is concrete. Keys
            // are strings regardless.
            let op = op.map(|&arg| self.types.resolve_to_concrete_id(arg).unwrap_or(arg));
            return match self.reduce_key_op(&op) {
                Some(reduced) => self.resolve_operand_concrete(reduced),
                None if !op.is_record() => Some(Ty::Primitive(PrimitiveTy::String)),
                None => None,
            };
        }
        if matches!(current, Ty::Union(..)) && self.is_literal_union(&current) {
            return Some(Ty::Primitive(PrimitiveTy::String));
        }
        Some(current.demote_lit())
    }

    /// Whether `ty` is a union of literal strings (`"a" | "b"`): a `string`
    /// for operators.
    fn is_literal_union(&self, ty: &Ty<TyId>) -> bool {
        lang_ast::stack::with_stack(|| match ty {
            Ty::StrLit(_) => true,
            Ty::Union(a, b) => {
                [*a, *b]
                    .iter()
                    .all(|&member| match self.types.storage.get(member) {
                        crate::storage::TypeEntry::Concrete(member) => {
                            self.is_literal_union(member)
                        }
                        crate::storage::TypeEntry::Variable(_) => false,
                    })
            }
            _ => false,
        })
    }

    /// A `//` operand. A narrowing `α ∧ T` is `α`'s one record: `T` only
    /// says what `α` has (`x ? f` → `{ f: ⊤, ... }`), not its fields' types,
    /// and excludes `α`'s other members. Without one, `T` with its `⊤`
    /// fields unknown.
    fn merge_operand(&mut self, id: TyId) -> Option<Ty<TyId>> {
        let Some(Ty::Inter(base, _)) = self.types.find_concrete(id) else {
            return self.resolve_operand_concrete(id);
        };
        if !self.types.is_var(base) {
            return self.resolve_operand_concrete(id);
        }
        if let Some(record) = self.single_record(base) {
            return Some(record);
        }

        let Ty::AttrSet(mut guard) = self.resolve_operand_concrete(id)? else {
            return self.resolve_operand_concrete(id);
        };
        for field in guard.fields.values_mut() {
            if self.types.is_top(*field) {
                *field = self.new_var();
            }
        }
        Some(Ty::AttrSet(guard))
    }

    /// The record among `ty`'s lower bounds, if exactly one.
    fn single_record(&self, ty: TyId) -> Option<Ty<TyId>> {
        let members = self.types.concrete_lower_bounds(ty)?;
        let mut records = members.into_iter().filter(|m| matches!(m, Ty::AttrSet(_)));
        let record = records.next()?;
        records.next().is_none().then_some(record)
    }

    fn try_resolve_merge(&mut self, mg: &PendingMerge) -> Result<bool, InferenceError> {
        // See resolve_operand_concrete: Inter, Named, and Frozen wrappers
        // are all looked through before the AttrSet match below.
        let lhs = self.operand_members(mg.lhs, Self::merge_operand);
        let rhs = self.operand_members(mg.rhs, Self::merge_operand);
        if lhs.is_empty() || rhs.is_empty() {
            return Ok(false);
        }

        // Every pair of members merges: an `if` of two records gives both.
        let mut results = Vec::new();
        for l in &lhs {
            for r in &rhs {
                let (Ty::AttrSet(l_attr), Ty::AttrSet(r_attr)) = (l, r) else {
                    return Err(InferenceError::InvalidAttrMerge(Box::new((
                        l.clone(),
                        r.clone(),
                    ))));
                };
                let merged = l_attr.clone().merge(r_attr.clone());
                results.push(self.alloc_concrete(Ty::AttrSet(merged)));
            }
        }
        self.constrain_results(&results, mg.ret)?;
        Ok(true)
    }

    /// An operator's `results` flow into `ret`; one result is `ret` exactly.
    fn constrain_results(&mut self, results: &[TyId], ret: TyId) -> Result<(), InferenceError> {
        if let [result] = results {
            self.constrain(*result, ret)?;
            return self.constrain(ret, *result);
        }
        for &result in results {
            self.constrain(result, ret)?;
        }
        Ok(())
    }

    /// The concrete types an operand may be: its lower bounds through
    /// variables, unions, aliases, imports and mapped records' sources,
    /// without duplicates. Other wrappers (narrowings, key operations) are
    /// read whole by `whole`.
    pub(crate) fn operand_members(
        &mut self,
        id: TyId,
        whole: fn(&mut Self, TyId) -> Option<Ty<TyId>>,
    ) -> Vec<Ty<TyId>> {
        let mut members = Vec::new();
        let mut stack = vec![id];
        let mut visited = FxHashSet::default();
        while let Some(ty) = stack.pop() {
            if !visited.insert(ty) {
                continue;
            }
            let member = match self.types.storage.get(ty) {
                crate::storage::TypeEntry::Variable(var) => {
                    stack.extend(var.lower_bounds.iter().rev());
                    continue;
                }
                crate::storage::TypeEntry::Concrete(entry) => match entry {
                    Ty::Union(a, b) => {
                        stack.extend([*b, *a]);
                        continue;
                    }
                    Ty::Named(_, inner) => {
                        stack.push(*inner);
                        continue;
                    }
                    Ty::Frozen(frozen) => {
                        let frozen = frozen.clone();
                        stack.push(self.materialize(&frozen));
                        continue;
                    }
                    &Ty::Map { src, mapper, mods } => match self.map_members(src, mapper, mods) {
                        Some(mapped) => {
                            stack.extend(mapped.into_iter().rev());
                            continue;
                        }
                        None => whole(self, ty),
                    },
                    Ty::Inter(..) | Ty::KeyOp(_) => whole(self, ty),
                    // A mapper's local, known only per field: unknown here.
                    Ty::TyVar(_) => continue,
                    entry => Some(entry.clone().demote_lit()),
                },
            };
            // `never` has no values: no pair to check (a branch narrowed
            // away).
            if let Some(member) = member.filter(|m| *m != Ty::Bottom) {
                if !members.contains(&member) {
                    members.push(member);
                }
            }
        }
        members
    }

    /// Compact the bounds graph for an SCC group's type slots.
    ///
    /// Runs three passes over `[slots_before..len)`, then prunes the carried
    /// overloads of the group's `names`:
    /// 1. **Pin**: Replace fully-determined variables with their concrete type.
    /// 2. **Dedup**: Remove duplicate bounds on remaining variables.
    /// 3. **Variable-free propagation**: Newly-concrete entries may make parents
    ///    variable-free, enabling O(1) extrusion short-circuits.
    fn compact_scc_graph(&mut self, slots_before: usize, names: &[lang_ast::NameId]) {
        let t_compact = Instant::now();
        let vf_before = self.types.variable_free.len();

        // Pass 1 + 2: pin and dedup in a single scan.
        let (pinned, deduped) = self.types.compact_pinned_variables(slots_before);

        // Pass 3: propagate variable-free status for all entries in the range.
        // Newly-compacted entries are now concrete and may enable their parents
        // to become variable-free too.
        let len = self.types.storage.len();
        for idx in slots_before..len {
            self.types.try_mark_variable_free(TyId(idx as u32));
        }

        // Pass 4: prune the group's carried overloads whose operands are both
        // concrete. These are fully resolved and would never contribute new
        // constraints during future extrusions. Earlier groups' were pruned
        // in theirs: rescanning them every group is quadratic.
        let mut pruned = 0;
        for name in names {
            let Some(overloads) = self.deferred.carried.get_mut(name) else {
                continue;
            };
            let types = &self.types;
            let before = overloads.len();
            overloads.retain(|ov| {
                let lhs_concrete = types
                    .find_concrete_through_inter(ov.constraint.lhs)
                    .is_some();
                let rhs_concrete = types
                    .find_concrete_through_inter(ov.constraint.rhs)
                    .is_some();
                !(lhs_concrete && rhs_concrete)
            });
            pruned += before - overloads.len();
            if overloads.is_empty() {
                self.deferred.carried.remove(name);
            }
        }

        let vf_after = self.types.variable_free.len();
        let elapsed = t_compact.elapsed();
        if pinned > 0 || pruned > 0 || elapsed.as_millis() > 5 {
            log::debug!(
                "  compact_scc_graph: {:.1}ms, pinned {}, deduped {}, variable_free {} → {}, carried pruned {}",
                elapsed.as_secs_f64() * 1000.0,
                pinned,
                deduped,
                vf_before,
                vf_after,
                pruned,
            );
        }
    }

    /// The level each lambda param slot gets once its binding's group runs:
    /// that of the innermost binding whose value holds the lambda (0 for
    /// one in no binding). Groups run at `depth + 1`.
    fn record_param_levels(&mut self, groups: &lang_ast::nameres::GroupedDefs) {
        let mut defs: Vec<(u32, lang_ast::ExprId)> = Vec::new();
        for group in groups {
            let level = group.iter().map(|d| d.depth()).min().unwrap_or_default() + 1;
            defs.extend(group.iter().map(|d| (level, d.expr())));
        }
        // Deeper bindings last: their level wins.
        defs.sort_by_key(|&(level, _)| level);

        let module = self.syntax.module;
        for (level, root) in defs {
            let mut stack = vec![root];
            while let Some(expr) = stack.pop() {
                if let Expr::Lambda { param, pat, .. } = &module[expr] {
                    let fields = pat.iter().flat_map(|p| p.fields.iter());
                    let names = param
                        .iter()
                        .copied()
                        .chain(fields.filter_map(|&(name, _)| name));
                    for name in names {
                        let slot = self.ty_for_name_direct(name);
                        self.param_levels.insert(slot, level);
                    }
                }
                module[expr].walk_child_exprs(|child| stack.push(child));
            }
        }
    }

    /// Recursively lift the pre-allocated slots of every expression under
    /// `expr`, and of every name it defines, to the current level. This
    /// ensures that during extrusion, these slots are treated as polymorphic
    /// and get fresh copies — preventing use-site constraints from leaking
    /// back through shared slots.
    fn lift_expr_slots(&mut self, expr: lang_ast::ExprId) {
        lang_ast::stack::with_stack(|| {
            self.raise_slot(self.ty_for_expr(expr));

            let mut names = Vec::new();
            match &self.syntax.module[expr] {
                Expr::Lambda { param, pat, .. } => {
                    names.extend(*param);
                    let fields = pat.iter().flat_map(|p| p.fields.iter());
                    names.extend(fields.filter_map(|&(name, _)| name));
                }
                Expr::LetIn { bindings, .. } | Expr::AttrSet { bindings, .. } => {
                    names.extend(bindings.statics.iter().map(|&(name, _)| name));
                }
                _ => {}
            }
            for name in names {
                self.raise_slot(self.ty_for_name_direct(name));
            }

            // Collect child ExprIds (all Copy) to avoid cloning the full Expr.
            let mut children = Vec::new();
            self.syntax.module[expr].walk_child_exprs(|child| children.push(child));
            for child in children {
                self.lift_expr_slots(child);
            }
        })
    }

    /// Raise a slot variable to the current level. Only raise: slots of a
    /// nested group's bindings already sit at that group's deeper level, and
    /// lowering them would share them between its instances.
    fn raise_slot(&mut self, slot: TyId) {
        let level = self.types.storage.current_level;
        let Some(v) = self.types.storage.get_var(slot) else {
            return;
        };
        if v.level < level {
            self.set_slot_level(slot, level);
        }
    }

    /// Set a pre-allocated slot's level, lowering what escaped into its
    /// bounds while it sat below its final level (see `lower_escapes_into`).
    pub(crate) fn set_slot_level(&mut self, slot: TyId, level: u32) {
        self.types.storage.set_var_level(slot, level);
        let Some(v) = self.types.storage.get_var(slot) else {
            return;
        };
        let bounds: smallvec::SmallVec<[TyId; 8]> = v
            .lower_bounds
            .iter()
            .chain(&v.upper_bounds)
            .copied()
            .collect();
        self.lower_escaped(bounds, level);
    }

    /// Lower the variables `bound` reaches above `owner`'s level, after
    /// `bound` became a bound of `owner`.
    ///
    /// Those variables escaped their scheme: in
    /// `g: let f = m: g (if c then 1 else m); in f`, `g <: arg -> res` makes
    /// `arg` part of `g`'s type, and copying it per use of `f` would cut `m`
    /// off from `g`. SimpleSub extrudes such types to the owner's level;
    /// lowering is the conservative version: they are not quantified.
    ///
    /// A lambda param's slot sits below its final level while the groups
    /// nested in its lambda run before its own: its final level counts
    /// (`param_levels`).
    pub(crate) fn lower_escapes_into(&mut self, owner: TyId, bound: TyId) {
        let Some(v) = self.types.storage.get_var(owner) else {
            return;
        };
        let level = v.level;
        let current = self.types.storage.current_level;
        if level >= current {
            return;
        }
        let level = self.param_levels.get(&owner).copied().unwrap_or(level);
        if level < current {
            self.lower_escaped([bound], level);
        }
    }

    /// Lower to `level` the variables above it reachable from `roots`
    /// through bounds and type structure.
    fn lower_escaped(&mut self, roots: impl IntoIterator<Item = TyId>, level: u32) {
        let (stack, seen) = &mut self.scratch.escape;
        stack.extend(roots);

        while let Some(ty) = stack.pop() {
            if let Some(v) = self.types.storage.get_var(ty) {
                if v.level <= level {
                    continue;
                }
                stack.extend(v.lower_bounds.iter().chain(&v.upper_bounds).copied());
                self.types.storage.set_var_level(ty, level);
                continue;
            }

            if self.types.variable_free.contains(&ty) || !seen.insert(ty) {
                continue;
            }
            let TypeEntry::Concrete(concrete) = self.types.storage.get(ty) else {
                continue;
            };
            if let Ty::Frozen(Frozen { inst, .. }) = concrete {
                let above = |current, level| current > level;
                self.types
                    .storage
                    .relevel_instance(*inst, level, above, stack);
                continue;
            }
            concrete.for_each_child(|child| stack.push(child));
        }

        seen.clear();
    }

    /// Walk the type graph reachable from `ty_id` and lift any variables
    /// below the current level to the current level. This ensures that
    /// variables from stub types (interned at level 0 during annotation
    /// processing) are treated as polymorphic during extrusion at consumer
    /// call sites.
    fn lift_reachable_vars(&mut self, ty_id: TyId) {
        let mut visited = FxHashSet::default();
        self.lift_reachable_vars_inner(ty_id, &mut visited);
    }

    fn lift_reachable_vars_inner(&mut self, ty_id: TyId, visited: &mut FxHashSet<TyId>) {
        if !visited.insert(ty_id) {
            return;
        }
        lang_ast::stack::with_stack(|| self.lift_reachable_vars_guarded(ty_id, visited))
    }

    fn lift_reachable_vars_guarded(&mut self, ty_id: TyId, visited: &mut FxHashSet<TyId>) {
        // Variable-free subtrees contain no type variables to lift.
        if self.types.variable_free.contains(&ty_id) {
            return;
        }

        if let Some(v) = self.types.storage.get_var(ty_id) {
            // A module slot below the group's level belongs to an enclosing
            // lambda still being inferred (`x` in `x: let r = x; in r`):
            // lifting it would quantify it in the group's schemes.
            let needs_lift =
                v.level < self.types.storage.current_level && !self.is_module_slot(ty_id);
            // Clone just the bounds (SmallVec<[TyId; 4]>, cheap) to release borrow.
            let lower = v.lower_bounds.clone();
            let upper = v.upper_bounds.clone();

            if needs_lift {
                self.types
                    .storage
                    .set_var_level(ty_id, self.types.storage.current_level);
            }
            // Recurse into bounds to lift any stub variables reachable
            // through the bounds graph.
            for bound in lower {
                self.lift_reachable_vars_inner(bound, visited);
            }
            for bound in upper {
                self.lift_reachable_vars_inner(bound, visited);
            }
            return;
        }

        // Concrete type — clone and recurse into children.
        let entry = self.types.storage.get(ty_id).clone();
        if let TypeEntry::Concrete(Ty::Frozen(frozen)) = &entry {
            self.lift_instance(frozen.inst, visited);
            return;
        }
        if let TypeEntry::Concrete(ty) = entry {
            ty.for_each_child(|child| self.lift_reachable_vars_inner(child, visited));
        }
    }

    /// Raise `inst` to the current level, with the variables it has
    /// materialized.
    fn lift_instance(&mut self, inst: u32, visited: &mut FxHashSet<TyId>) {
        let level = self.types.storage.current_level;
        let mut vars = Vec::new();
        let not_above = |current, level| current <= level;
        self.types
            .storage
            .relevel_instance(inst, level, not_above, &mut vars);
        for var in vars {
            self.lift_reachable_vars_inner(var, visited);
        }
    }

    // ==========================================================================
    // Post-inference string interpolation validation
    // ==========================================================================
    //
    // Nix's `"${expr}"` only works for strings, paths, and derivations (attrsets
    // with `outPath`). Types like int, bool, float, null, lists, and lambdas
    // cause a runtime error. This pass checks all interpolated sub-expressions
    // after inference when types are maximally resolved.

    fn check_interpolation_types(&self) -> Vec<diagnostic::TixDiagnostic> {
        use lang_ast::{Expr, InterpolPart};

        let mut diagnostics = Vec::new();

        for (_, expr) in self.syntax.module.exprs() {
            let parts = match expr {
                Expr::StringInterpolation(parts) | Expr::PathInterpolation(parts) => parts,
                _ => continue,
            };

            for part in parts.iter() {
                let expr_id = match part {
                    InterpolPart::Interpol(id) => *id,
                    InterpolPart::Literal(_) => continue,
                };

                let ty_id = self.ty_for_expr(expr_id);
                // A union is rejected only if no member can be interpolated:
                // `string | null` is usually guarded in a way narrowing does
                // not see (`assert isValid x; "${reason x}"`).
                // TODO: a strict mode rejecting any non-interpolable member.
                // An unknown member (type variable) may be a string — skip.
                let Some(members) = self.types.concrete_lower_bounds(ty_id) else {
                    continue;
                };
                if members.is_empty() {
                    continue;
                }

                let is_interpolable = members
                    .iter()
                    .any(|member| is_type_interpolable(&self.types, member));

                if !is_interpolable {
                    // Canonicalize the type for the diagnostic message.
                    let (arena, ty_ref) = crate::collect::canonicalize_standalone(
                        &self.types.storage,
                        ty_id,
                        crate::Polarity::Positive,
                    );
                    diagnostics.push(diagnostic::TixDiagnostic {
                        at_expr: expr_id,
                        kind: diagnostic::TixDiagnosticKind::InvalidInterpolation {
                            actual: diagnostic::DiagTy(lang_ty::render(&arena, ty_ref)),
                        },
                    });
                }
            }
        }

        diagnostics
    }

    /// If `name_slot` (a variable) has a Named lower bound from a type
    /// annotation, wrap `poly_ty` in the same Named. This ensures extrusion
    /// preserves the alias name at usage sites.
    ///
    pub(crate) fn wrap_named_if_annotated(&mut self, name_slot: TyId, poly_ty: TyId) -> TyId {
        if matches!(
            self.types.storage.get(poly_ty),
            TypeEntry::Concrete(Ty::Named(..))
        ) {
            return poly_ty;
        }
        if let Some(v) = self.types.storage.get_var(name_slot) {
            for &lb in &v.lower_bounds.clone() {
                if let TypeEntry::Concrete(Ty::Named(name, _)) = self.types.storage.get(lb) {
                    let name = name.clone();
                    return self.alloc_concrete(Ty::Named(name, poly_ty));
                }
            }
        }
        poly_ty
    }
}

/// Whether a concrete type can be used in Nix string interpolation.
///
/// In Nix, `"${expr}"` works for strings, paths, and attrsets with `outPath`
/// or `__toString` (derivations). It does NOT work for int, bool, float,
/// null, lists, or lambdas.
fn is_type_interpolable(types: &crate::type_table::TypeTable, ty: &lang_ty::Ty<TyId>) -> bool {
    use lang_ty::{PrimitiveTy, Ty};

    const COERCION_FIELDS: [&str; 2] = ["outPath", "__toString"];

    match ty {
        Ty::Primitive(PrimitiveTy::String) | Ty::Primitive(PrimitiveTy::Path) | Ty::StrLit(_) => {
            true
        }
        // Only a closed set is known to lack the coercion fields.
        Ty::AttrSet(attr) => {
            attr.open
                || attr.dyn_ty.is_some()
                || COERCION_FIELDS
                    .iter()
                    .any(|name| attr.fields.contains_key(*name))
        }
        Ty::Named(_, inner) => match types.find_concrete_through_inter(*inner) {
            Some(ref inner_ty) => is_type_interpolable(types, inner_ty),
            None => true, // Unresolved inner type — give benefit of the doubt.
        },
        Ty::Frozen(frozen) => is_scheme_interpolable(&frozen.ty),
        // A field `x ? f` only knows is present: unknown, like a variable.
        Ty::Top => true,
        // A mapped record, like an attrset; keys are strings.
        Ty::Map { .. } | Ty::KeyOp(_) => true,
        // Union/Inter: could be partially interpolable, skip to avoid
        // false positives.
        Ty::Union(..) | Ty::Inter(..) => true,
        // Everything else (int, bool, float, null, list, lambda, neg, tyvar)
        // is not interpolable.
        _ => false,
    }
}

/// `is_type_interpolable` for a scheme node: only a node known not to be
/// interpolable (by its head, or every member of a union) is rejected.
fn is_scheme_interpolable(ty: &lang_ty::SchemeRef) -> bool {
    use lang_ty::{PrimitiveTy, SNode};

    let ty = ty.through_imports();
    match ty.get() {
        SNode::Primitive(PrimitiveTy::String | PrimitiveTy::Path) => true,
        SNode::Primitive(_) | SNode::List(_) | SNode::Lambda { .. } => false,
        SNode::Union(members) => members.iter().any(|&m| is_scheme_interpolable(&ty.at(m))),
        SNode::Named(_, inner) => is_scheme_interpolable(&ty.at(*inner)),
        _ => true,
    }
}

/// The fields a `with` env is known to have; see `with_env_keys`.
struct WithEnvKeys {
    fields: Vec<smol_str::SmolStr>,
    /// No other field can appear.
    closed: bool,
}

impl WithEnvKeys {
    /// A non-attrset env.
    const NONE: Self = Self {
        fields: Vec::new(),
        closed: true,
    };
}
