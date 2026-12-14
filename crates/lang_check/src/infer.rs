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
    CheckCtx, InferOutcome, InferenceError, InferenceMode, InferenceResult, LocatedError, Polarity,
    PolyTy, TyId,
};
use crate::collect::{canonicalize_standalone_shared, Collector};
use crate::diagnostic;
use crate::diagnostic::TixDiagnostic;
use crate::infer_expr::{
    BinConstraint, PendingHasField, PendingMerge, PendingOverload, PendingWithFallback,
};
use crate::storage::TypeEntry;
use lang_ast::nameres::{DependentGroup, GroupedDefs};
use lang_ast::Expr;
use lang_ty::simplify::simplify;
use lang_ty::{AttrSetTy, OutputTy, PrimitiveTy, Ty, TyRef, TypeArena};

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

/// Walk an OutputTy function type to extract the AttrSet field types from
/// the parameter position. Returns a map of field name → TyRef within
/// the same arena, or None if the type isn't a function with an AttrSet param.
fn extract_lambda_param_fields(
    arena: &TypeArena,
    func_ty: TyRef,
) -> Option<std::collections::BTreeMap<smol_str::SmolStr, TyRef>> {
    let mut ty = &arena[func_ty];
    // Unwrap Named wrappers
    while let OutputTy::Named(_, inner) = ty {
        ty = &arena[*inner];
    }
    let param_ref = match ty {
        OutputTy::Lambda { param, .. } => *param,
        _ => return None,
    };
    // Unwrap Named on param
    let mut param_ty = &arena[param_ref];
    while let OutputTy::Named(_, inner) = param_ty {
        param_ty = &arena[*inner];
    }
    match param_ty {
        OutputTy::AttrSet(attr) => Some(attr.fields.clone()),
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
        let len = self.module.names().len() + self.module.exprs().len();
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

        let n_groups = groups.len();
        for (i, group) in groups.into_iter().enumerate() {
            if stop_after_group.is_some_and(|stop| i > stop) {
                break;
            }
            // Check memory pressure / cancellation before each SCC group.
            // Partial results (types inferred so far) are still returned.
            if self.should_bail() {
                log::warn!("inference bailed out after {i}/{n_groups} SCC groups");
                break;
            }
            let group_names: Vec<_> = group
                .iter()
                .map(|d| self.module[d.name()].text.as_str().to_owned())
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
        } else if !self.should_bail() {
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
        errors.extend(std::mem::take(&mut self.deferred_errors));
        let warnings = std::mem::take(&mut self.warnings);
        let mut diagnostics =
            diagnostic::errors_to_diagnostics(&errors, &self.types.storage, self.module);
        diagnostics.extend(diagnostic::warnings_to_diagnostics(&warnings));
        diagnostics.extend(interpolation_diagnostics);

        // Check memory pressure before canonicalization. Canonicalization can
        // easily double RSS (it creates OutputTy for every expression), so if
        // we're already using a large fraction of the memory budget, force the
        // bailed_out path which skips expr-level canonicalization and degrades
        // name-level types to cheap fallbacks.
        if !self.bailed_out {
            if let Some(limit) = self.rss_limit_mb {
                let rss = rss_mb();
                if rss > limit {
                    log::warn!(
                        "memory pressure before canonicalization: {:.0}MB RSS > {:.0}MB limit, \
                         skipping expr canonicalization",
                        rss,
                        limit,
                    );
                    self.bailed_out = true;
                }
            }
        }

        if stop_after_group.is_some() {
            // Force bailed_out so finalize_inference skips expr
            // canonicalization and file_sig_ty computation.
            self.bailed_out = true;
        }

        // Capture before self is moved into Collector.
        let bailed_out = self.should_bail();

        // Cancelled results are discarded; skip canonicalization.
        if self.cancelled {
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
        let expr_result = log_if_slow!(50, self.infer_expr(self.module.entry_expr), |elapsed| {
            log::info!(
                "infer_root: infer_expr {:.1}ms (cache: {}, slots: {})",
                elapsed.as_secs_f64() * 1000.0,
                self.types.constrain_cache.len(),
                self.types.storage.len(),
            );
        });
        expr_result?;
        log_if_slow!(50, self.resolve_pending()?, |elapsed| log::info!(
            "infer_root: resolve_pending {:.1}ms (cache: {}, slots: {})",
            elapsed.as_secs_f64() * 1000.0,
            self.types.constrain_cache.len(),
            self.types.storage.len(),
        ));
        Ok(())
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
        let pending: Vec<_> = self.pending_defaults.drain(start..).collect();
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

            let mut cache = std::mem::take(&mut self.extrude_scratch);
            cache.clear();
            let saved_floor = std::mem::replace(&mut self.extrude_floor, level);
            let saved_end = std::mem::replace(&mut self.extrude_end, usize::MAX);
            self.extrude_upper_only = true;

            let copy = self.extrude_inner(pending.field, Polarity::Negative, &mut cache);
            overload_copies.extend(self.copy_overloads(&overloads, &mut cache));

            self.extrude_upper_only = false;
            self.extrude_floor = saved_floor;
            self.extrude_end = saved_end;
            self.extrude_scratch = cache;

            let saved = std::mem::replace(&mut self.current_expr, pending.at);
            if let Err(err) = self.constrain_at(pending.default, copy) {
                self.deferred_errors.push(err);
                self.failed_defaults.insert(pending.default);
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
            self.deferred_errors.push(err);
        }
        self.deferred.active = saved;
    }

    /// Instances of `overloads` on the copies in `cache`: one per overload
    /// with an operand copied, its other operands copied too. A fixed point,
    /// since copying one overload's operands can bring in another's.
    fn copy_overloads(
        &mut self,
        overloads: &[PendingOverload],
        cache: &mut FxHashMap<TyId, TyId>,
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
                if *done || ![lhs, rhs, ret].iter().any(|id| cache.contains_key(id)) {
                    continue;
                }

                let mut copy = |id: TyId, this: &mut Self| match cache.get(&id) {
                    Some(&fresh) => fresh,
                    None => this.extrude_inner(id, Polarity::Positive, cache),
                };
                let constraint = BinConstraint {
                    lhs: copy(lhs, self),
                    rhs: copy(rhs, self),
                    ret: copy(ret, self),
                    at_expr,
                };
                *done = true;
                progress = true;

                // An operand left shared (an enclosing scope's var) would
                // be pinned by resolving against the default alone.
                let shared = [
                    (lhs, constraint.lhs),
                    (rhs, constraint.rhs),
                    (ret, constraint.ret),
                ]
                .iter()
                .any(|&(original, copied)| original == copied && self.types.is_var(original));
                if !shared {
                    copies.push(PendingOverload {
                        op: ov.op,
                        constraint,
                    });
                }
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
        let Expr::Lambda { pat: Some(pat), .. } = self.module[self.module.entry_expr].clone()
        else {
            return None;
        };

        // Determine effective context args: file-level context (tix.toml) or
        // doc comment context (/** context: nixos */) on the entry Lambda.
        let effective_context = if !self.context_args.is_empty() {
            Some(Arc::clone(&self.context_args))
        } else {
            self.resolve_doc_comment_context(self.module.entry_expr)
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
        self.apply_type_annotation(name, name_ty)?;

        let Some(ctx_args) = effective_context else {
            return Ok(());
        };
        let field_text = self.module[name].text.clone();
        let Some(ctx_ty) = ctx_args.get(&field_text).cloned() else {
            return Ok(());
        };

        // Frozen, like an import: each use materializes only the fields it
        // reaches, with fresh variables, so generics are instantiated per use
        // and the (large) type is never copied whole. Uses go through the
        // scheme rather than the name slot, so the slot (and the module's
        // signature) shows just the context type.
        let frozen = self.frozen_context_ty(&ctx_ty);
        self.poly_type_env.insert(
            name,
            PolyTy {
                ty: frozen,
                level: self.types.storage.current_level + 1,
                end: self.types.storage.len(),
            },
        );
        self.constrain_equal(frozen, name_ty)?;
        Ok(())
    }

    /// A context arg's type as a frozen import. The canonical form is built
    /// once per alias registry and shared by every file.
    fn frozen_context_ty(&mut self, ty: &comment_parser::ParsedTy) -> TyId {
        let registry = Arc::clone(&self.type_aliases);
        let owned = registry.frozen_context(ty, || {
            let interned = self.intern_fresh_ty(ty.clone());
            let storage = &self.types.storage;
            let (arena, root) =
                crate::collect::canonicalize_standalone(storage, interned, Polarity::Positive);
            lang_ty::OwnedTy::new(Arc::new(arena), root)
        });
        self.intern_frozen_owned_ty(&owned)
    }

    /// A fresh instance of `scheme`.
    pub(crate) fn instantiate_scheme(&mut self, scheme: PolyTy) -> TyId {
        self.extrude_above(
            scheme.ty,
            scheme.level,
            scheme.end,
            Polarity::Positive,
            None,
        )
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

        // Named types flow through constrain_equal automatically.
        if let Err(err) = self.constrain_equal(ty, name_slot) {
            return (ty, Some(err));
        }

        match self.apply_type_annotation(name, ty) {
            Ok(Some(declared_pred)) => (declared_pred, None),
            Ok(None) => (ty, None),
            Err(err) => (ty, Some(err)),
        }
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

        let (inferred, errors) = self.infer_scc_group_inner(&group);

        // --- Cleanup always runs, even on error ---

        // Move unresolved overloads to the per-name carried map — they'll be
        // re-instantiated per call-site during extrusion of that name.
        let remaining = std::mem::take(&mut self.deferred.active);
        let group_names: Vec<lang_ast::NameId> = group.iter().map(|d| d.name()).collect();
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

        self.compact_scc_graph(slots_before);

        self.types.storage.set_level(outer_level);
        let group_end = self.types.storage.len();

        // Record the inferred type in poly_type_env for successfully-inferred
        // names, resolving Variables to their concrete type where possible.
        //
        // Only resolve to a concrete type when the variable has a SINGLE
        // concrete lower bound. A variable with multiple concrete lower bounds
        // represents a union type (e.g. `null | int`), and resolving to just
        // one member would lose the union semantics. This matters for type
        // narrowing: `if x == null then ... else x + 1` needs the variable
        // to contain both null and int so that narrowing can exclude null.
        let inferred_names: FxHashSet<_> = inferred.iter().map(|&(n, _)| n).collect();
        for (name_id, ty) in inferred {
            if self.poly_type_env.contains_idx(name_id) {
                continue;
            }
            let poly_ty = self.types.resolve_to_single_concrete_id(ty).unwrap_or(ty);

            // If the name slot has a Named lower bound (from type annotation),
            // wrap poly_ty in Named so that extrusion at usage sites preserves
            // the alias name (e.g. `Pkgs` instead of the structural attrset).
            let name_slot = self.ty_for_name_direct(name_id);
            let poly_ty = self.wrap_named_if_annotated(name_slot, poly_ty);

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
                &mut self.early_equiv,
            );
            let simplified = simplify(&mut arena, ty);
            self.early_canonical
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
            let expr = self.module[def.expr()].clone();
            let Expr::Lambda { pat: Some(pat), .. } = &expr else {
                continue;
            };
            let Some((func_arena, func_ty)) = self.early_canonical.get(def.name()) else {
                continue;
            };
            let func_arena = Arc::clone(func_arena);
            let func_ty = *func_ty;

            let Some(field_types) = extract_lambda_param_fields(&func_arena, func_ty) else {
                continue;
            };
            for &(opt_name, _default) in pat.fields.iter() {
                let Some(name_id) = opt_name else { continue };
                let field_text = &self.module[name_id].text;
                if let Some(&field_tyref) = field_types.get(field_text) {
                    self.early_canonical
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
            if self.should_bail() {
                break;
            }

            // If this binding sits inside a narrowing scope (detected during
            // SCC grouping in lang_ast), install the narrowing overrides so
            // that references to narrowed names (e.g. `pasta` after
            // `pasta != null`) get the narrowed type instead of the original.
            let narrow_scope = def.narrow_scope();
            let saved = if !narrow_scope.is_empty() {
                self.install_narrow_overrides(narrow_scope)
            } else {
                Vec::new()
            };

            let def_start = std::time::Instant::now();
            let value = self.infer_expr(def.expr());
            self.restore_narrow_overrides(saved);

            let name_id = def.name();
            log::trace!(
                "  def '{}': infer_expr {:.1}ms",
                self.module[name_id].text,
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
    // The `polarity` parameter tracks variance: positive = output/covariant,
    // negative = input/contravariant.

    pub fn extrude(
        &mut self,
        ty_id: TyId,
        polarity: Polarity,
        name: Option<lang_ast::NameId>,
    ) -> TyId {
        let floor = self.types.storage.current_level;
        self.extrude_above(ty_id, floor, usize::MAX, polarity, name)
    }

    /// Instantiate a generalized name: a copy of its scheme's quantified
    /// variables. `None` if the name is not generalized yet.
    pub(crate) fn instantiate_name(&mut self, name: lang_ast::NameId) -> Option<TyId> {
        let poly = *self.poly_type_env.get(name)?;
        Some(self.extrude_above(
            poly.ty,
            poly.level,
            poly.end,
            Polarity::Positive,
            Some(name),
        ))
    }

    /// A copy of the field at `keys` in `name`'s scheme, and how many keys it
    /// went through. It equals that field of a full instance, without copying
    /// the rest of the record. `None` if no key resolves statically.
    pub(crate) fn instantiate_field(
        &mut self,
        name: lang_ast::NameId,
        keys: &[smol_str::SmolStr],
    ) -> Option<(TyId, usize)> {
        // Only a full instance re-creates the name's deferred overloads.
        if self.deferred.carried.contains_key(&name) {
            return None;
        }
        let poly = *self.poly_type_env.get(name)?;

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

        let copy = self.extrude_above(field, poly.level, poly.end, Polarity::Positive, None);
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
    /// bounds those allocated before `end`.
    fn extrude_above(
        &mut self,
        ty_id: TyId,
        floor: u32,
        end: usize,
        polarity: Polarity,
        name: Option<lang_ast::NameId>,
    ) -> TyId {
        // Reuse one scratch map across calls — extrude runs per reference,
        // and a fresh 64-slot map each time showed up in profiles.
        let mut cache = std::mem::take(&mut self.extrude_scratch);
        cache.clear();
        let saved_floor = std::mem::replace(&mut self.extrude_floor, floor);
        let saved_end = std::mem::replace(&mut self.extrude_end, end);
        let result = self.extrude_with_cache(ty_id, polarity, name, &mut cache);
        self.extrude_floor = saved_floor;
        self.extrude_end = saved_end;
        self.extrude_scratch = cache;
        result
    }

    fn extrude_with_cache(
        &mut self,
        ty_id: TyId,
        polarity: Polarity,
        name: Option<lang_ast::NameId>,
        cache: &mut FxHashMap<TyId, TyId>,
    ) -> TyId {
        let result = self.extrude_inner(ty_id, polarity, cache);

        // Re-instantiate deferred overloads for the name being instantiated.
        // Only overloads carried under this name are scanned — this keeps
        // growth O(N) instead of O(3^N) when many SCC groups carry overloads.
        //
        // When at least one operand of a deferred overload was extruded, we need
        // a fresh copy of the entire overload for this call site. For operand
        // vars already in the extrude cache (at either polarity), we use the
        // cached fresh copy. For operand vars NOT in the cache (e.g. Select
        // result vars connected only via bounds, not via structural type), we
        // extrude them explicitly to create per-call-site copies.
        //
        // We use a fixed-point loop because extruding one overload's operands
        // may add new entries to the cache, which then makes other overloads
        // eligible for re-instantiation (e.g. when overload chains share
        // intermediate result vars like `(a + b) + (c + d)`).
        let Some(name_id) = name else {
            return result;
        };
        let Some(carried) = self.deferred.carried.get(&name_id) else {
            return result;
        };
        let num_carried = carried.len();
        let mut processed = vec![false; num_carried];
        loop {
            let mut made_progress = false;

            for (i, done) in processed.iter_mut().enumerate() {
                if *done {
                    continue;
                }

                // Extract fields by index to avoid holding a borrow on self.deferred
                // while calling &mut self methods below.
                let carried = &self.deferred.carried[&name_id];
                let ov_lhs = carried[i].constraint.lhs;
                let ov_rhs = carried[i].constraint.rhs;
                let ov_ret = carried[i].constraint.ret;
                let ov_op = carried[i].op;
                let ov_at = carried[i].constraint.at_expr;

                let any_extruded = cache.contains_key(&ov_lhs)
                    || cache.contains_key(&ov_rhs)
                    || cache.contains_key(&ov_ret);

                if any_extruded {
                    // For each operand, use the cached fresh var if available,
                    // otherwise extrude it now in positive polarity.
                    let get_or_extrude =
                        |id: TyId, this: &mut Self, cache: &mut FxHashMap<TyId, TyId>| -> TyId {
                            if let Some(&fresh) = cache.get(&id) {
                                fresh
                            } else {
                                this.extrude_inner(id, Polarity::Positive, cache)
                            }
                        };

                    let new_lhs = get_or_extrude(ov_lhs, self, cache);
                    let new_rhs = get_or_extrude(ov_rhs, self, cache);
                    let new_ret = get_or_extrude(ov_ret, self, cache);

                    self.deferred
                        .active
                        .push(super::PendingConstraint::Overload(PendingOverload {
                            op: ov_op,
                            constraint: BinConstraint {
                                lhs: new_lhs,
                                rhs: new_rhs,
                                ret: new_ret,
                                at_expr: ov_at,
                            },
                        }));

                    *done = true;
                    made_progress = true;
                }
            }

            if !made_progress {
                break;
            }
        }

        result
    }

    fn extrude_inner(
        &mut self,
        ty_id: TyId,
        polarity: Polarity,
        cache: &mut FxHashMap<TyId, TyId>,
    ) -> TyId {
        if let Some(&cached) = cache.get(&ty_id) {
            return cached;
        }

        // Bail out early if memory pressure was detected. Return the original
        // type as-is — extrusion results will be incomplete but we avoid
        // spending unbounded time in the bounds-copying loop.
        if self.bailed_out {
            return ty_id;
        }

        // Fast path: if the entire subtree is variable-free (only concrete
        // types / primitives, no type variables), it can never change during
        // extrusion regardless of level. Skip it in O(1).
        if self.types.variable_free.contains(&ty_id) {
            cache.insert(ty_id, ty_id);
            return ty_id;
        }

        // Fast path: non-polymorphic variables (at or below current level) and
        // primitive/TyVar concrete types are returned as-is without cloning.
        match self.types.storage.get(ty_id) {
            TypeEntry::Variable(v) if v.level < self.extrude_floor => {
                return ty_id;
            }
            TypeEntry::Concrete(
                Ty::Primitive(_) | Ty::StrLit(_) | Ty::TyVar(_) | Ty::Frozen(_),
            ) => {
                // Leaf concrete types (and frozen imports) are trivially variable-free.
                self.types.variable_free.insert(ty_id);
                return ty_id;
            }
            _ => {}
        }

        // Guard against stack overflow on deeply nested type graphs.
        lang_ast::stack::with_stack(|| {
            // For polymorphic variables and structural concrete types, clone to
            // release the borrow on storage before calling &mut self methods.
            let entry = self.types.storage.get(ty_id).clone();

            match entry {
                TypeEntry::Variable(ref v) if v.level >= self.extrude_floor => {
                    // This variable was bound at a deeper level — it's polymorphic.
                    // However, if it has been pinned to a concrete type (has the same
                    // concrete type as both a direct lower and upper bound), it was
                    // fully resolved by e.g. overload resolution. Extrude the concrete
                    // type instead of creating a fresh variable, to avoid losing the
                    // resolved type information.
                    if let Some(pinned) = self.types.find_pinned_concrete(v) {
                        // Insert into cache so deferred overload re-instantiation
                        // can find this var was extruded.
                        let concrete_id = self.alloc_concrete(pinned);
                        let result = self.extrude_inner(concrete_id, polarity, cache);
                        cache.insert(ty_id, result);
                        return result;
                    }

                    // Truly polymorphic — create a fresh variable at the current level.
                    let lower = v.lower_bounds.clone();
                    let upper = v.upper_bounds.clone();
                    let fresh = self.new_var();
                    cache.insert(ty_id, fresh);
                    self.freshen_var(ty_id, fresh, lower, upper, cache);

                    fresh
                }
                TypeEntry::Variable(_) => {
                    // Non-polymorphic variables are handled by the fast path above.
                    unreachable!()
                }
                TypeEntry::Concrete(ty) => {
                    // Short-circuit optimisation: after recursing into children,
                    // if every child TyId is unchanged we reuse the original
                    // node instead of allocating a copy. Concrete types are
                    // immutable in TypeStorage so sharing is safe — only type
                    // *variables* need fresh copies for polymorphism.
                    //
                    // Macros for the two mechanical patterns that repeat across
                    // most Ty variant arms:
                    //
                    //   extrude_single!(child, polarity, rebuild) — List, Neg, Named
                    //   extrude_binary!(a, b, rebuild)            — Inter, Union

                    /// Extrude a single-child type. If the child is unchanged,
                    /// reuse the original node; otherwise rebuild with the new child.
                    macro_rules! extrude_single {
                        ($child:expr, $pol:expr, |$e:ident| $rebuild:expr) => {{
                            let $e = self.extrude_inner($child, $pol, cache);
                            if $e == $child {
                                return self.extrude_reuse(ty_id, cache);
                            }
                            self.alloc_concrete($rebuild)
                        }};
                    }

                    /// Extrude a two-child type (both covariant). If both children
                    /// are unchanged, reuse the original; otherwise rebuild.
                    macro_rules! extrude_binary {
                        ($a:expr, $b:expr, |$ea:ident, $eb:ident| $rebuild:expr) => {{
                            let $ea = self.extrude_inner($a, polarity, cache);
                            let $eb = self.extrude_inner($b, polarity, cache);
                            if $ea == $a && $eb == $b {
                                return self.extrude_reuse(ty_id, cache);
                            }
                            self.alloc_concrete($rebuild)
                        }};
                    }

                    let result = match ty {
                        Ty::Lambda { param, body } => {
                            // Insert a placeholder to handle recursive types.
                            let placeholder = self.new_var();
                            cache.insert(ty_id, placeholder);

                            let p = self.extrude_inner(param, polarity.flip(), cache);
                            let b = self.extrude_inner(body, polarity, cache);

                            if p == param && b == body {
                                // Nothing changed — reuse original. Overwrite
                                // the placeholder so later cache hits return
                                // the original, and remove the orphaned var.
                                return self.extrude_reuse(ty_id, cache);
                            }

                            let result = self.alloc_concrete(Ty::Lambda { param: p, body: b });

                            // Link placeholder to result. Cannot fail:
                            // both sides are freshly allocated in the same
                            // extrusion pass, so no type mismatch is possible.
                            // Propagating Result would require changing
                            // extrude_inner's signature (and all callers) from
                            // TyId to Result<TyId, _>.
                            self.constrain(result, placeholder).expect(
                                "extrude placeholder link: fresh lambda and placeholder cannot conflict",
                            );
                            self.constrain(placeholder, result).expect(
                                "extrude placeholder link: fresh lambda and placeholder cannot conflict",
                            );

                            result
                        }
                        Ty::List(elem) => {
                            extrude_single!(elem, polarity, |e| Ty::List(e))
                        }
                        Ty::AttrSet(attr) => {
                            // Insert a placeholder to handle self-referential
                            // attrsets. After compact_scc_graph pins a variable
                            // that appeared in a recursive `let self = { pkgs =
                            // self // { ... }; }` pattern, the concrete type
                            // references itself. Without a placeholder, extrusion
                            // would infinite-loop. Same approach as Lambda above.
                            let placeholder = self.new_var();
                            cache.insert(ty_id, placeholder);

                            let mut changed = false;
                            let new_fields: std::collections::BTreeMap<smol_str::SmolStr, TyId> =
                                attr.fields
                                    .iter()
                                    .map(|(k, &v)| {
                                        let e = self.extrude_inner(v, polarity, cache);
                                        if e != v {
                                            changed = true;
                                        }
                                        (k.clone(), e)
                                    })
                                    .collect();
                            let new_dyn = attr.dyn_ty.map(|d| {
                                let e = self.extrude_inner(d, polarity, cache);
                                if e != d {
                                    changed = true;
                                }
                                e
                            });
                            // A default flows into its field: opposite polarity
                            // to the record, like a lambda param. One that
                            // failed its definition check is dropped (see
                            // `failed_defaults`).
                            let kept: Vec<_> = attr
                                .defaults()
                                .filter(|(_, v)| !self.failed_defaults.contains(v))
                                .map(|(k, &v)| (k.clone(), v))
                                .collect();
                            changed |= kept.len() != attr.defaults().count();
                            let new_defaults: std::collections::BTreeMap<smol_str::SmolStr, TyId> =
                                kept.into_iter()
                                    .map(|(k, v)| {
                                        let e = self.extrude_inner(v, polarity.flip(), cache);
                                        if e != v {
                                            changed = true;
                                        }
                                        (k, e)
                                    })
                                    .collect();
                            if !changed {
                                return self.extrude_reuse(ty_id, cache);
                            }
                            let result = self.alloc_concrete(Ty::AttrSet(AttrSetTy {
                                fields: new_fields,
                                dyn_ty: new_dyn,
                                open: attr.open,
                                extras: lang_ty::Extras::new(
                                    attr.optional_fields().clone(),
                                    new_defaults,
                                ),
                            }));

                            // Link placeholder to result so any recursive
                            // references through the placeholder resolve to
                            // the actual extruded attrset. Cannot fail: both
                            // sides are freshly allocated in the same extrusion
                            // pass, so no type mismatch is possible. Propagating
                            // Result would require changing extrude_inner's
                            // signature (and all callers) from TyId to
                            // Result<TyId, _>.
                            self.constrain(result, placeholder).expect(
                                "extrude placeholder link: fresh attrset and placeholder cannot conflict",
                            );
                            self.constrain(placeholder, result).expect(
                                "extrude placeholder link: fresh attrset and placeholder cannot conflict",
                            );

                            result
                        }
                        // Primitives and TyVar are handled by the fast path above.
                        Ty::Primitive(_) | Ty::StrLit(_) | Ty::TyVar(_) => unreachable!(),
                        // Negation flips polarity, same as Lambda param.
                        Ty::Neg(inner) => {
                            extrude_single!(inner, polarity.flip(), |e| Ty::Neg(e))
                        }
                        // The asserted type is copied at the predicate's own
                        // polarity; each instantiation gets its own field vars.
                        Ty::Pred(asserted) => {
                            extrude_single!(asserted, polarity, |e| Ty::Pred(e))
                        }
                        // Intersection and Union: covariant — polarity preserved.
                        // This is what makes narrowing survive generalization:
                        // Inter(α, ¬T) extrudes to Inter(α', ¬T') where α' is
                        // the fresh call-site copy.
                        Ty::Inter(a, b) => {
                            extrude_binary!(a, b, |ea, eb| Ty::Inter(ea, eb))
                        }
                        Ty::Union(a, b) => {
                            extrude_binary!(a, b, |ea, eb| Ty::Union(ea, eb))
                        }
                        // `src` is covariant; the mapper is applied like a
                        // function at the Map's own polarity.
                        Ty::Map { src, mapper, mods } => {
                            extrude_binary!(src, mapper, |es, em| Ty::Map {
                                src: es,
                                mapper: em,
                                mods
                            })
                        }
                        // Arguments at the operator's polarity, like Map.
                        Ty::KeyOp(op) => {
                            let extruded = op.map(|&arg| self.extrude_inner(arg, polarity, cache));
                            if extruded == op {
                                return self.extrude_reuse(ty_id, cache);
                            }
                            self.alloc_concrete(Ty::KeyOp(extruded))
                        }
                        Ty::Named(name, inner) => {
                            // Every recursive-alias cycle passes through a
                            // Named node (see `intern_alias_ref`). Once
                            // compaction pins the knot-tying placeholder, a
                            // cycle like `[ IntTree | int ]` has no lambda or
                            // attrset to break it, so Named needs its own
                            // placeholder.
                            let placeholder = self.new_var();
                            cache.insert(ty_id, placeholder);

                            let e = self.extrude_inner(inner, polarity, cache);
                            if e == inner {
                                return self.extrude_reuse(ty_id, cache);
                            }

                            let result = self.alloc_concrete(Ty::Named(name, e));
                            self.constrain(result, placeholder).expect(
                                "extrude placeholder link: fresh named and placeholder cannot conflict",
                            );
                            self.constrain(placeholder, result).expect(
                                "extrude placeholder link: fresh named and placeholder cannot conflict",
                            );
                            result
                        }
                        // Frozen types are ground (no variables) — handled by the
                        // fast path above.
                        Ty::Frozen(_) => {
                            unreachable!("Frozen should be caught by variable_free fast path")
                        }
                    };

                    // A copy of a default value is still a default value.
                    if self.types.storage.is_default_value(ty_id) {
                        self.types.storage.mark_default_value(result);
                    }

                    // Cache changed concrete types so repeated visits to the
                    // same TyId (from structural sharing) don't re-traverse
                    // the whole subtree. Safe because extrude_inner is
                    // deterministic for a given (ty_id, polarity, cache) triple.
                    cache.insert(ty_id, result);
                    result
                }
            }
        })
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
    /// its variables, so the upper bounds allocated after it are links.
    fn freshen_var(
        &mut self,
        original: TyId,
        fresh: TyId,
        lower: smallvec::SmallVec<[TyId; 4]>,
        upper: smallvec::SmallVec<[TyId; 4]>,
        cache: &mut FxHashMap<TyId, TyId>,
    ) {
        if !self.extrude_upper_only {
            for bound in lower {
                let extruded = self.extrude_inner(bound, Polarity::Positive, cache);
                self.types.storage.add_lower_bound(fresh, extruded);
            }
        }

        for bound in upper {
            if usize::from(bound) >= self.extrude_end {
                continue;
            }
            let extruded = self.extrude_inner(bound, Polarity::Negative, cache);
            self.types.storage.add_upper_bound(fresh, extruded);
        }

        if !self.extrude_upper_only {
            self.types.storage.add_upper_bound(original, fresh);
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
            if self.should_bail() {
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
        let spec = crate::operators::overload_spec(ov.op);
        // resolve_operand_concrete looks through Inter wrappers (so narrowed
        // types like Inter(α, Int) are visible as Int), transparent Named
        // layers, and Frozen imports.
        let lhs_concrete = self.resolve_operand_concrete(c.lhs);
        let rhs_concrete = self.resolve_operand_concrete(c.rhs);

        // ---- Phase 1: Full Resolution — both operands concrete ----

        if let (Some(lhs_ty), Some(rhs_ty)) = (&lhs_concrete, &rhs_concrete) {
            let (Ty::Primitive(l), Ty::Primitive(r)) = (lhs_ty, rhs_ty) else {
                return Err(InferenceError::InvalidBinOp(Box::new((
                    ov.op,
                    lhs_ty.clone(),
                    rhs_ty.clone(),
                ))));
            };
            let ret_prim = (spec.full_resolve)(l, r).ok_or_else(|| {
                InferenceError::InvalidBinOp(Box::new((ov.op, lhs_ty.clone(), rhs_ty.clone())))
            })?;

            let ret_id = self.alloc_prim(ret_prim);
            self.constrain(ret_id, c.ret)?;
            self.constrain(c.ret, ret_id)?;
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
        let lhs_numeric = lhs_concrete
            .as_ref()
            .is_some_and(|t| matches!(t, Ty::Primitive(p) if p.is_number()));
        let rhs_numeric = rhs_concrete
            .as_ref()
            .is_some_and(|t| matches!(t, Ty::Primitive(p) if p.is_number()));

        if lhs_numeric || rhs_numeric {
            let number = self.alloc_prim(PrimitiveTy::Number);
            // Only constrain the unknown side — the known side is already concrete.
            if lhs_numeric && rhs_concrete.is_none() {
                self.constrain(c.rhs, number)?;
            }
            if rhs_numeric && lhs_concrete.is_none() {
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
        if let Some(Ty::Primitive(lhs_prim)) = &lhs_concrete {
            if let Some(ret_prim) = (spec.early_ret_from_lhs)(lhs_prim) {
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
                    // Closed attrset without the field.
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
    fn with_env_keys(&self, env_ty: TyId) -> Option<WithEnvKeys> {
        let mut concrete = self.types.find_concrete_through_inter(env_ty)?;
        while let Ty::Named(_, inner) = concrete {
            concrete = self.types.find_concrete_through_inter(inner)?;
        }

        let keys = match concrete {
            Ty::AttrSet(attr) => WithEnvKeys {
                fields: attr.fields.into_keys().collect(),
                closed: !attr.open && attr.dyn_ty.is_none(),
            },
            Ty::Frozen(owned) => {
                let owned = owned.through_externs();
                let root = owned.arena.unwrap_named(owned.root);
                match owned.arena.get(root) {
                    lang_ty::OutputTy::AttrSet(attr) => WithEnvKeys {
                        fields: attr.fields.keys().cloned().collect(),
                        closed: !attr.open && attr.dyn_ty.is_none(),
                    },
                    _ => WithEnvKeys::NONE,
                }
            }
            _ => WithEnvKeys::NONE,
        };
        Some(keys)
    }

    /// Resolve an operand for overload/merge resolution: look through Inter
    /// wrappers for a concrete type, unwrap transparent Named layers, and
    /// intern Frozen imports so the caller's match sees the real constructor.
    fn resolve_operand_concrete(&mut self, id: TyId) -> Option<Ty<TyId>> {
        let mut current = self.types.find_concrete_through_inter(id)?;
        while let Ty::Named(_, inner) = &current {
            match self.types.storage.get(*inner) {
                crate::storage::TypeEntry::Concrete(c) => current = c.clone(),
                _ => break,
            }
        }
        if let Ty::Frozen(owned) = &current {
            // The interned root may itself be an alias (`OptionType`).
            let owned = owned.clone();
            let interned = self.intern_output_ty(&owned);
            return self.resolve_operand_concrete(interned);
        }
        if let Ty::Map { src, mapper, mods } = current {
            // The mapped record once `src` has a concrete record.
            let src = self.types.resolve_to_concrete_id(src)?;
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

    fn try_resolve_merge(&mut self, mg: &PendingMerge) -> Result<bool, InferenceError> {
        // See resolve_operand_concrete: Inter, Named, and Frozen wrappers
        // are all looked through before the AttrSet match below.
        let lhs_unwrapped = self.resolve_operand_concrete(mg.lhs);
        let rhs_unwrapped = self.resolve_operand_concrete(mg.rhs);

        match (lhs_unwrapped, rhs_unwrapped) {
            (Some(Ty::AttrSet(lhs_attr)), Some(Ty::AttrSet(rhs_attr))) => {
                let merged = lhs_attr.merge(rhs_attr);
                let merged_id = self.alloc_concrete(Ty::AttrSet(merged));
                self.constrain(merged_id, mg.ret)?;
                self.constrain(mg.ret, merged_id)?;
                Ok(true)
            }
            (Some(lhs), Some(rhs)) => Err(InferenceError::InvalidAttrMerge(Box::new((
                lhs.clone(),
                rhs.clone(),
            )))),
            _ => Ok(false),
        }
    }

    /// Compact the bounds graph for an SCC group's type slots.
    ///
    /// Runs three passes over `[slots_before..len)`:
    /// 1. **Pin**: Replace fully-determined variables with their concrete type.
    /// 2. **Dedup**: Remove duplicate bounds on remaining variables.
    /// 3. **Variable-free propagation**: Newly-concrete entries may make parents
    ///    variable-free, enabling O(1) extrusion short-circuits.
    fn compact_scc_graph(&mut self, slots_before: usize) {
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

        // Pass 4: prune carried overloads whose operands are both concrete.
        // These are fully resolved and would never contribute new constraints
        // during future extrusions — keeping them would cause stale entries
        // to accumulate.
        let carried_before: usize = self.deferred.carried.values().map(|v| v.len()).sum();
        let types = &self.types;
        for overloads in self.deferred.carried.values_mut() {
            overloads.retain(|ov| {
                let lhs_concrete = types
                    .find_concrete_through_inter(ov.constraint.lhs)
                    .is_some();
                let rhs_concrete = types
                    .find_concrete_through_inter(ov.constraint.rhs)
                    .is_some();
                !(lhs_concrete && rhs_concrete)
            });
        }
        self.deferred.carried.retain(|_, v| !v.is_empty());
        let carried_after: usize = self.deferred.carried.values().map(|v| v.len()).sum();
        let pruned = carried_before - carried_after;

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

    /// Recursively lift the pre-allocated slots of every expression under
    /// `expr`, and of every name it defines, to the current level. This
    /// ensures that during extrusion, these slots are treated as polymorphic
    /// and get fresh copies — preventing use-site constraints from leaking
    /// back through shared slots.
    fn lift_expr_slots(&mut self, expr: lang_ast::ExprId) {
        lang_ast::stack::with_stack(|| {
            self.raise_slot(self.ty_for_expr(expr));

            let mut names = Vec::new();
            match &self.module[expr] {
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
            self.module[expr].walk_child_exprs(|child| children.push(child));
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
    /// A module slot below the current level is skipped: it belongs to an
    /// enclosing lambda not inferred yet, whose final level is set later by
    /// `set_slot_level`.
    pub(crate) fn lower_escapes_into(&mut self, owner: TyId, bound: TyId) {
        let Some(v) = self.types.storage.get_var(owner) else {
            return;
        };
        let level = v.level;
        if level >= self.types.storage.current_level || self.is_module_slot(owner) {
            return;
        }
        self.lower_escaped([bound], level);
    }

    /// Lower to `level` the variables above it reachable from `roots`
    /// through bounds and type structure.
    fn lower_escaped(&mut self, roots: impl IntoIterator<Item = TyId>, level: u32) {
        let (mut stack, mut seen) = std::mem::take(&mut self.escape_scratch);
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
            match concrete {
                Ty::Lambda { param, body } => stack.extend([*param, *body]),
                Ty::List(inner) | Ty::Neg(inner) | Ty::Pred(inner) | Ty::Named(_, inner) => {
                    stack.push(*inner)
                }
                Ty::AttrSet(attr) => {
                    stack.extend(attr.fields.values().copied());
                    stack.extend(attr.dyn_ty);
                    stack.extend(attr.defaults().map(|(_, v)| v).copied());
                }
                Ty::Union(a, b)
                | Ty::Inter(a, b)
                | Ty::Map {
                    src: a, mapper: b, ..
                } => stack.extend([*a, *b]),
                Ty::KeyOp(op) => stack.extend(op.args().copied()),
                Ty::Primitive(_) | Ty::StrLit(_) | Ty::TyVar(_) | Ty::Frozen(_) => {}
            }
        }

        seen.clear();
        self.escape_scratch = (stack, seen);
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
        if let TypeEntry::Concrete(ty) = entry {
            match ty {
                Ty::Lambda { param, body } => {
                    self.lift_reachable_vars_inner(param, visited);
                    self.lift_reachable_vars_inner(body, visited);
                }
                Ty::List(elem) => {
                    self.lift_reachable_vars_inner(elem, visited);
                }
                Ty::AttrSet(ref attr) => {
                    for &field_ty in attr.fields.values() {
                        self.lift_reachable_vars_inner(field_ty, visited);
                    }
                    if let Some(dyn_ty) = attr.dyn_ty {
                        self.lift_reachable_vars_inner(dyn_ty, visited);
                    }
                    for &default in attr.defaults().map(|(_, v)| v) {
                        self.lift_reachable_vars_inner(default, visited);
                    }
                }
                Ty::Union(a, b)
                | Ty::Inter(a, b)
                | Ty::Map {
                    src: a, mapper: b, ..
                } => {
                    self.lift_reachable_vars_inner(a, visited);
                    self.lift_reachable_vars_inner(b, visited);
                }
                Ty::Neg(inner) | Ty::Pred(inner) => {
                    self.lift_reachable_vars_inner(inner, visited);
                }
                Ty::KeyOp(ref op) => {
                    for &arg in op.args() {
                        self.lift_reachable_vars_inner(arg, visited);
                    }
                }
                Ty::Named(_, inner) => {
                    self.lift_reachable_vars_inner(inner, visited);
                }
                Ty::Primitive(_) | Ty::StrLit(_) | Ty::TyVar(_) | Ty::Frozen(_) => {}
            }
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

        for (_, expr) in self.module.exprs() {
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
                    let arena = Arc::new(arena);
                    diagnostics.push(diagnostic::TixDiagnostic {
                        at_expr: expr_id,
                        kind: diagnostic::TixDiagnosticKind::InvalidInterpolation {
                            actual: diagnostic::DiagTy(lang_ty::OwnedTy::new(arena, ty_ref)),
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
/// In Nix, `"${expr}"` works for strings, paths, and attrsets (derivations).
/// It does NOT work for int, bool, float, null, lists, or lambdas.
fn is_type_interpolable(types: &crate::type_table::TypeTable, ty: &lang_ty::Ty<TyId>) -> bool {
    use lang_ty::{PrimitiveTy, Ty};

    match ty {
        Ty::Primitive(PrimitiveTy::String)
        | Ty::Primitive(PrimitiveTy::Path)
        | Ty::StrLit(_)
        | Ty::AttrSet(_) => true,
        Ty::Named(_, inner) => match types.find_concrete_through_inter(*inner) {
            Some(ref inner_ty) => is_type_interpolable(types, inner_ty),
            None => true, // Unresolved inner type — give benefit of the doubt.
        },
        // Frozen types come from imports/stubs — can't inspect cheaply,
        // assume interpolable (derivations are common).
        Ty::Frozen(_) => true,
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
