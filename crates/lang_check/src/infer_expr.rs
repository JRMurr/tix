// ==============================================================================
// Single-Pass AST Inference
// ==============================================================================
//
// Replaces the two-phase generate+solve approach. Each expression is inferred
// in a single walk, calling constrain() inline. This is the SimpleSub approach
// where constraints are immediately propagated through the bounds graph.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::{CheckCtx, LocatedError, TyId};
use crate::storage::TypeEntry;
use lang_ast::{
    nameres::ResolveResult, BinOP, BindingValue, Bindings, BoolBinOp, Expr, ExprBinOp, ExprId,
    InterpolPart, Literal, NameId, NormalBinOp, OverloadBinOp,
};
use lang_ty::{AttrSetTy, PrimitiveTy, Ty};
use smol_str::SmolStr;

use crate::narrow::{PathFact, SavedNarrowing};
use crate::type_table::LitOrigin;

/// Primitive type of a literal expression. (Was a `From<Literal>` impl in
/// lang_ty, removed when the lang_ty → lang_ast dependency was flipped.)
fn literal_prim(lit: &Literal) -> PrimitiveTy {
    match lit {
        Literal::Float(_) => PrimitiveTy::Float,
        Literal::Integer(_) => PrimitiveTy::Int,
        Literal::String(_) => PrimitiveTy::String,
        Literal::Path(_) => PrimitiveTy::Path,
        Literal::Uri => PrimitiveTy::Uri,
    }
}

/// A deferred `with`-fallback constraint: the name must be found in at least
/// one of the `with` environments (tried inner-to-outer at runtime).
///
/// Each entry in `envs` is `(env_ty, value_ty)` where `env_ty` is the
/// environment's attrset type and `value_ty` is the fresh variable for the
/// field in that env. The field constraint was already added as optional, so
/// no immediate error occurs if an env doesn't have the field. During
/// `resolve_pending`, the innermost env that has the field has its value_ty
/// connected to `result`, preserving Nix's shadowing semantics.
#[derive(Debug, Clone)]
pub struct PendingWithFallback {
    /// The field name being looked up.
    pub field: SmolStr,
    /// Per-env type pairs `(env_ty, value_ty)`, ordered inner-to-outer.
    pub envs: Vec<(TyId, TyId)>,
    /// The result type variable. Connected to the winning env's value_ty
    /// during resolution.
    pub result: TyId,
    /// Location for error reporting.
    pub at_expr: ExprId,
}

impl CheckCtx<'_> {
    /// Allocate an empty open attrset type `{ ... }`.
    pub(crate) fn alloc_empty_open_attrset(&mut self) -> TyId {
        self.alloc_concrete(Ty::AttrSet(AttrSetTy {
            fields: Default::default(),
            dyn_ty: None,
            open: true,
            extras: Default::default(),
        }))
    }

    /// What a select through `attr` demands of the set. With `or`, a
    /// non-attrset set is fine too (`null.a or 1` is `1`): `attr | ~{ ... }`.
    fn selectable(&mut self, attr: TyId, has_default: bool) -> TyId {
        if !has_default {
            return attr;
        }

        let any_attr = self.alloc_empty_open_attrset();
        let non_attr = self.alloc_concrete(Ty::Neg(any_attr));
        self.alloc_concrete(Ty::Union(attr, non_attr))
    }

    /// The key `ty` is known to be: one string literal (`let k = "a"`, or
    /// `k` under `k == "a"`).
    fn literal_key(&self, ty: TyId) -> Option<SmolStr> {
        let members = self.types.concrete_lower_bounds(ty)?;
        let [Ty::StrLit(key)] = &members[..] else {
            return None;
        };
        Some(key.clone())
    }

    /// Allocate an open attrset type with a single field `{ field: field_ty, ... }`.
    pub(crate) fn alloc_single_field_open_attrset(
        &mut self,
        field: SmolStr,
        field_ty: TyId,
    ) -> TyId {
        self.alloc_concrete(Ty::AttrSet(AttrSetTy {
            fields: [(field, field_ty)].into_iter().collect(),
            dyn_ty: None,
            open: true,
            extras: Default::default(),
        }))
    }

    /// Infer the type of an expression and record it in the expr→type map.
    pub(super) fn infer_expr(&mut self, e: ExprId) -> Result<TyId, LocatedError> {
        // Bail out if memory pressure was detected or the group is abandoned
        // (flags set by constrain()). Return a fresh variable so callers
        // still get a valid TyId.
        if self.budget.stopped() {
            return Ok(self.new_var());
        }

        // Fast path: if this expression was already inferred, return its
        // pre-allocated slot (which was constrained equal to the result).
        // This prevents O(N²) re-evaluation of shared sub-expressions —
        // e.g. `inherit (from) f1..fN` where `from` is referenced by N
        // Select expressions that each call infer_expr(from).
        if !self.inferred_exprs.insert(e) {
            return Ok(self.ty_for_expr(e));
        }

        // Guard against stack overflow: infer_expr recurses through the AST
        // via infer_expr_inner, which can be very deep on large generated files
        // (e.g. hackage-packages.nix with 769k lines).
        lang_ast::stack::with_stack(|| {
            // Track the current expression so errors from constrain() and
            // sub-calls are attributed to the correct source location.
            self.current_expr = e;

            let ty = self.infer_expr_inner(e)?;

            // Restore current_expr — infer_expr_inner may have moved it to a
            // sub-expression. The slot-linking constraints below belong to `e`.
            self.current_expr = e;

            // Record the inferred type for this expression.
            let expr_slot = self.ty_for_expr(e);
            self.constrain_equal(ty, expr_slot)?;
            // Named types flow through constrain_equal automatically —
            // no manual provenance propagation needed.

            Ok(ty)
        })
    }

    fn infer_expr_inner(&mut self, e: ExprId) -> Result<TyId, LocatedError> {
        // Borrows `'db`, not `self`, so arms can call `&mut self` methods
        // without cloning the expression.
        let module = self.syntax.module;
        match module[e] {
            Expr::Missing => Ok(self.new_var()),

            Expr::Literal(Literal::String(ref text)) => {
                Ok(self.types.alloc_str_lit(text.clone(), LitOrigin::Value))
            }
            Expr::Literal(ref lit) => {
                let prim = literal_prim(lit);
                Ok(self.alloc_prim(prim))
            }

            Expr::Reference(ref var_name) => self.infer_reference(e, var_name),

            Expr::Apply { fun, arg } => {
                // If this Apply is a resolved import, use the pre-computed type
                // from the imported file instead of the generic `import :: a -> b`.
                if let Some(import_ty) = self.inputs.import_types.get(&e).cloned() {
                    // Still infer fun and arg so their expr→type slots are populated
                    // (needed for LSP hover/goto-def on the `import` keyword and path).
                    self.infer_expr(fun)?;
                    self.infer_expr(arg)?;
                    return Ok(self.intern_frozen(&import_ty));
                }

                // ── Conditional library function narrowing ────────────────
                //
                // Detect `Apply(Apply(conditional_fn, cond), body)` where
                // conditional_fn is a known guard-like function (optionalString,
                // optionalAttrs, optional, mkIf). The second argument (body)
                // is only evaluated when the guard is true, so we infer it
                // under then-branch narrowing from the condition.
                let narrow_info = self.detect_conditional_apply_narrowing(fun);

                let fun_ty = self.infer_expr(fun)?;
                let arg_ty = if let Some(ref info) = narrow_info {
                    self.infer_with_narrowing(arg, info, true)?
                } else {
                    self.infer_expr(arg)?
                };
                let ret_ty = self.new_var();

                // fun_ty <: (arg_ty -> ret_ty)
                let lambda_ty = self.alloc_concrete(Ty::Lambda {
                    param: arg_ty,
                    body: ret_ty,
                });
                self.constrain_at(fun_ty, lambda_ty)?;

                Ok(ret_ty)
            }

            Expr::Lambda {
                param,
                ref pat,
                body,
            } => {
                // Use the pre-allocated name slot directly as the Lambda's param type,
                // and lift it to the current level. This ensures:
                // 1. The Lambda param is the same TyId the body references via name resolution
                // 2. The param is at the right level for extrusion to detect it as generalizable
                // 3. Deferred overloads that reference the param TyId are found in the extrude cache
                let param_ty = if let Some(name) = param {
                    let name_ty = self.ty_for_name_direct(name);
                    self.set_slot_level(name_ty, self.types.storage.current_level);
                    name_ty
                } else {
                    self.new_var()
                };

                // Track pattern/body errors for deferred reporting. If errors
                // occur during pattern or body inference, we still produce a
                // Lambda type (with a fresh return type if the body failed) so
                // that callers see a function type instead of `a`.
                let mut lambda_error: Option<LocatedError> = None;
                let defaults_start = self.defaults.pending.len();

                if let Some(pat) = pat {
                    // Determine context args for this lambda. Two sources:
                    // - File-level context (from tix.toml) applies only to the root lambda
                    // - Doc comment context (/** context: nixos */) applies to any lambda
                    let effective_context = if e == self.syntax.module.entry_expr
                        && !self.inputs.context_args.is_empty()
                    {
                        Some(Arc::clone(&self.inputs.context_args))
                    } else {
                        self.resolve_doc_comment_context(e)
                    };

                    let mut fields = lang_ty::FieldMap::new();
                    let mut optional = BTreeSet::new();
                    let mut defaults = BTreeMap::new();

                    for &(name, default_expr) in pat.fields.iter() {
                        let default_ty =
                            match default_expr.map(|e| self.infer_default(e)).transpose() {
                                Ok(ty) => ty,
                                Err(err) => {
                                    lambda_error.get_or_insert(err);
                                    None
                                }
                            };
                        let Some(name) = name else { continue };
                        let name_ty = self.ty_for_name_direct(name);
                        // Lift pattern field names to current level for generalization.
                        self.set_slot_level(name_ty, self.types.storage.current_level);
                        // The default is kept on the param record, not added
                        // to the field: it applies only where a call omits
                        // the field. Checked against the body once the group
                        // is inferred, unless a context passes the field: then
                        // it never applies, and the field's type is the context's.
                        let field_text = self.syntax.module[name].text.clone();
                        let from_context = effective_context
                            .as_ref()
                            .is_some_and(|ctx| ctx.contains_key(&field_text));
                        if let (Some(default_ty), Some(at)) = (default_ty, default_expr) {
                            defaults.insert(field_text.clone(), default_ty);
                            if !from_context {
                                self.defaults.pending.push(crate::PendingDefault {
                                    field: name_ty,
                                    default: default_ty,
                                    at,
                                });
                            }
                        }
                        // Apply doc comment type annotations and context args, unless
                        // this name was already pre-annotated before SCC groups
                        // (to avoid double-applying and creating redundant constraint paths).
                        if !self.pre_annotated_params.contains(&name) {
                            if let Err(err) = self.apply_param_annotations(
                                name,
                                name_ty,
                                effective_context.as_ref(),
                            ) {
                                lambda_error.get_or_insert(err);
                            }
                        }

                        // Track fields with defaults as optional — callers may omit them.
                        if default_expr.is_some() {
                            optional.insert(field_text.clone());
                        }

                        fields.insert(field_text, name_ty);
                    }

                    // Through `@args`, a defaulted field reads as passed (Nix
                    // throws if it wasn't): `args.name` is the field, and
                    // callers must pass it.
                    let passed = (param.is_some() && !optional.is_empty()).then(|| AttrSetTy {
                        fields: fields.clone(),
                        dyn_ty: None,
                        open: pat.ellipsis,
                        extras: Default::default(),
                    });
                    let attr = self.alloc_concrete(Ty::AttrSet(AttrSetTy {
                        fields,
                        dyn_ty: None,
                        open: pat.ellipsis,
                        extras: lang_ty::Extras::new(optional, defaults),
                    }));

                    let bound = match passed {
                        Some(passed) => {
                            let passed = self.alloc_concrete(Ty::AttrSet(passed));
                            self.types.storage.record_equiv(param_ty, attr);
                            self.constrain_at(passed, param_ty)
                                .and_then(|()| self.constrain_at(param_ty, attr))
                        }
                        None => self.constrain_equal(param_ty, attr),
                    };
                    if let Err(err) = bound {
                        lambda_error.get_or_insert(err);
                    }
                }

                let body_ty = match self.infer_expr(body) {
                    Ok(ty) => ty,
                    Err(err) => {
                        lambda_error.get_or_insert(err);
                        // Use a fresh unconstrained tyvar for the return type
                        // so the lambda still has a function type.
                        self.new_var()
                    }
                };
                self.check_defaults(defaults_start);

                // `v: isAttrs v && v ? f` — a body that is exactly a test on
                // the param makes the lambda a predicate: `a -> a is T`.
                let body_ty = match (param, pat) {
                    (Some(param), None) => self.synthesize_pred(body, param).unwrap_or(body_ty),
                    _ => body_ty,
                };

                let lambda_ty = self.alloc_concrete(Ty::Lambda {
                    param: param_ty,
                    body: body_ty,
                });

                // If any errors were deferred, store them for later reporting
                // but return the lambda type so callers see a function type
                // rather than a collapsed `a`.
                if let Some(err) = lambda_error {
                    self.diags.deferred_errors.push(err);
                }

                Ok(lambda_ty)
            }

            Expr::BinOp { lhs, rhs, ref op } => {
                // Short-circuit narrowing for `&&` and `||`:
                //
                // `a && b` — b only evaluates when a is true, so b gets
                // then-branch narrowing from a.
                //
                // `a || b` — b only evaluates when a is false, so b gets
                // else-branch narrowing from a.
                match op {
                    BinOP::Normal(NormalBinOp::Bool(BoolBinOp::And)) => {
                        self.infer_bool_short_circuit(lhs, rhs, true)
                    }
                    BinOP::Normal(NormalBinOp::Bool(BoolBinOp::Or)) => {
                        self.infer_bool_short_circuit(lhs, rhs, false)
                    }
                    // `a -> b`: b only evaluates when a is true.
                    BinOP::Normal(NormalBinOp::Bool(BoolBinOp::Implication)) => {
                        self.infer_bool_short_circuit(lhs, rhs, true)
                    }
                    _ => self.infer_bin_op(lhs, rhs, op),
                }
            }

            Expr::IfThenElse {
                cond,
                then_body,
                else_body,
            } => {
                let cond_ty = self.infer_expr(cond)?;
                let bool_ty = self.alloc_prim(PrimitiveTy::Bool);
                self.constrain_at(cond_ty, bool_ty)?;

                // Analyze the condition for type narrowing opportunities.
                let narrow_info = lang_ast::narrow::analyze_condition(
                    self.syntax.module,
                    self.syntax.name_res,
                    self.syntax.binding_exprs,
                    cond,
                );

                let then_ty = self.infer_with_narrowing(then_body, &narrow_info, true)?;
                let else_ty = self.infer_with_narrowing(else_body, &narrow_info, false)?;

                // Both branches flow into a result variable — this is where
                // union types naturally arise when branches have different types.
                let result = self.new_var();
                self.constrain_at(then_ty, result)?;
                self.constrain_at(else_ty, result)?;

                Ok(result)
            }

            Expr::LetIn { ref bindings, body } => {
                self.infer_bindings(bindings)?;
                self.infer_expr(body)
            }

            Expr::AttrSet {
                is_rec: _,
                ref bindings,
            } => {
                let attr_ty = self.infer_bindings_to_attrset(bindings)?;
                Ok(self.alloc_concrete(Ty::AttrSet(attr_ty)))
            }

            Expr::Select {
                set,
                ref attrpath,
                default_expr,
            } => {
                let attrpath_all = &attrpath[..];
                // The path read so far, while branch facts may be about it.
                let mut path = match self.narrow_paths.is_empty() {
                    true => None,
                    false => {
                        lang_ast::narrow::path_of(self.syntax.module, self.syntax.name_res, set)
                    }
                };
                let scheme_keys = match &path {
                    Some((name, base)) => &attrpath[..self.unnarrowed_keys(*name, base, attrpath)],
                    None => &attrpath[..],
                };

                let field = match self.select_scheme_field(set, scheme_keys)? {
                    Some(field) => Some(field),
                    None => self.select_builtins_field(set, attrpath)?,
                };
                let (set_ty, attrpath) = match field {
                    Some((field, depth)) => {
                        let field = match &mut path {
                            Some((name, path)) => {
                                path.extend(attrpath[..depth].iter().map(|&k| self.key_text(k)));
                                self.narrow_path(field, *name, path)
                            }
                            None => field,
                        };
                        (field, &attrpath[depth..])
                    }
                    None => (self.infer_expr(set)?, &attrpath[..]),
                };

                // When a default expression is present (`x.field or default`),
                // mark each field access as optional so that missing fields
                // don't produce errors — the `or` fallback handles them.
                let has_default = default_expr.is_some();

                let ret_ty = attrpath.iter().try_fold(set_ty, |set_ty, &attr| {
                    let attr_ty = self.infer_expr(attr)?;
                    let str_ty = self.alloc_prim(PrimitiveTy::String);
                    self.constrain_at(attr_ty, str_ty)?;

                    let static_key = match &self.syntax.module[attr] {
                        Expr::Literal(Literal::String(key)) => Some(key.clone()),
                        _ => self.literal_key(attr_ty),
                    };
                    let opt_key = match static_key {
                        Some(key) => key,
                        None => {
                            path = None;
                            // Dynamic select key (e.g. `s.${k}`): constrain set_ty to
                            // have a dynamic field type and return that as the result.
                            let dyn_ty = self.new_var();
                            let dyn_attr = self.alloc_concrete(Ty::AttrSet(AttrSetTy {
                                fields: Default::default(),
                                dyn_ty: Some(dyn_ty),
                                open: true,
                                extras: Default::default(),
                            }));
                            let dyn_attr = self.selectable(dyn_attr, has_default);
                            self.constrain_at(set_ty, dyn_attr)?;
                            return Ok(dyn_ty);
                        }
                    };

                    let value_ty = self.new_var();
                    let mut optional_fields = BTreeSet::new();
                    if has_default {
                        optional_fields.insert(opt_key.clone());
                    }
                    // Constrain set_ty to have the field we're selecting.
                    let field_attr = self.alloc_concrete(Ty::AttrSet(AttrSetTy {
                        fields: [(opt_key.clone(), value_ty)].into_iter().collect(),
                        dyn_ty: None,
                        open: true, // there may be more fields
                        extras: lang_ty::Extras::new(optional_fields, Default::default()),
                    }));
                    let field_attr = self.selectable(field_attr, has_default);
                    self.constrain_at(set_ty, field_attr)?;

                    // Register a has-field obligation so that resolve_pending can
                    // re-check field presence after merges/overloads resolve.
                    // Only emit when there's no default (`or`) — defaulted field
                    // accesses are optional by design.
                    if !has_default {
                        self.deferred
                            .active
                            .push(super::PendingConstraint::HasField(PendingHasField {
                                set_ty,
                                demand: field_attr,
                                field: opt_key.clone(),
                                field_ty: value_ty,
                                at_expr: self.current_expr,
                            }));
                    }

                    let value_ty = match &mut path {
                        Some((name, path)) => {
                            path.push(opt_key);
                            self.narrow_path(value_ty, *name, path)
                        }
                        None => value_ty,
                    };

                    Ok::<TyId, LocatedError>(value_ty)
                })?;

                if let Some(default_expr) = default_expr {
                    // `x.a or d`: `d` runs only where `x` lacks `a`.
                    let facts = lang_ast::narrow::select_default_facts(
                        self.syntax.module,
                        self.syntax.name_res,
                        set,
                        attrpath_all,
                    );
                    let saved = self.install_narrow_overrides(&facts);
                    let default_ty = self.infer_default(default_expr);
                    self.restore_narrow_overrides(saved);
                    let default_ty = default_ty?;
                    // The result is the union of the field type and the default type.
                    let union_var = self.new_var();
                    self.constrain_at(ret_ty, union_var)?;
                    self.constrain_at(default_ty, union_var)?;
                    Ok(union_var)
                } else {
                    Ok(ret_ty)
                }
            }

            Expr::List(ref inner) => {
                // All elements flow into a single element variable.
                // Heterogeneous lists naturally produce union types.
                let elem_ty = self.new_var();
                for elem_expr in inner.iter() {
                    let et = self.infer_expr(*elem_expr)?;
                    self.constrain_at(et, elem_ty)?;
                }
                Ok(self.alloc_concrete(Ty::List(elem_ty)))
            }

            Expr::UnaryOp { op, expr } => {
                let ty = self.infer_expr(expr)?;
                match op {
                    // Only flows into `bool`: as an equality, a narrowed
                    // operand `α ∧ bool` would make `bool` a lower bound of `α`.
                    rnix::ast::UnaryOpKind::Invert => {
                        let bool_ty = self.alloc_prim(PrimitiveTy::Bool);
                        self.constrain_at(ty, bool_ty)?;
                        Ok(bool_ty)
                    }
                    rnix::ast::UnaryOpKind::Negate => {
                        // Negation: constrain the operand to Number immediately.
                        // This catches errors like `-"hello"` at inference time and
                        // gives `a: -a` the type `number -> number`.
                        let number = self.alloc_prim(PrimitiveTy::Number);
                        self.constrain_at(ty, number)?;
                        Ok(ty)
                    }
                }
            }

            Expr::HasAttr { set, ref attrpath } => {
                self.infer_expr(set)?;

                // Infer attrpath elements so their expr→type slots are
                // populated (needed for LSP hover/completions on the key).
                for &attr in attrpath.iter() {
                    let attr_ty = self.infer_expr(attr)?;
                    let str_ty = self.alloc_prim(PrimitiveTy::String);
                    self.constrain_at(attr_ty, str_ty)?;
                }

                // No constraint on `set`: `null ? a` is `false`.
                Ok(self.alloc_prim(PrimitiveTy::Bool))
            }

            Expr::Assert { cond, body } => {
                let cond_ty = self.infer_expr(cond)?;
                let bool_ty = self.alloc_prim(PrimitiveTy::Bool);
                self.constrain_at(cond_ty, bool_ty)?;

                // Assert body only executes when the condition is true,
                // so apply then-branch narrowings (e.g. `assert x != null;`
                // narrows x to non-null in the body).
                let narrow_info = lang_ast::narrow::analyze_condition(
                    self.syntax.module,
                    self.syntax.name_res,
                    self.syntax.binding_exprs,
                    cond,
                );
                let body_ty = self.infer_with_narrowing(body, &narrow_info, true)?;

                // `assert false; e` never returns, like `throw`.
                if lang_ast::narrow::is_false(self.syntax.module, self.syntax.name_res, cond) {
                    return Ok(self.new_var());
                }
                Ok(body_ty)
            }

            Expr::With { env, body } => {
                self.infer_expr(env)?;
                self.infer_expr(body)
            }
            Expr::StringInterpolation(ref parts) | Expr::PathInterpolation(ref parts) => {
                // Nix implicitly coerces interpolated sub-expressions via toString,
                // so we infer each sub-expression (to populate ty_for_expr) but don't
                // constrain its type. The overall expression is string or path.
                for part in parts.iter() {
                    if let InterpolPart::Interpol(expr_id) = part {
                        self.infer_expr(*expr_id)?;
                    }
                }
                let prim = match module[e] {
                    Expr::PathInterpolation(_) => PrimitiveTy::Path,
                    _ => PrimitiveTy::String,
                };
                Ok(self.alloc_prim(prim))
            }
        }
    }

    /// The type of a `with` env for one lookup of `name` through it. An env
    /// that names a generalized binding (`with lib;`) or `builtins` is
    /// instantiated per lookup, so two lookups don't share its type variables.
    fn with_env_ty(&mut self, env: ExprId, name: &SmolStr) -> TyId {
        if self.is_builtins_ref(env) {
            return self.builtins_env(name);
        }
        self.poly_reference(env)
            .and_then(|name| self.instantiate_name(name))
            .unwrap_or_else(|| self.ty_for_expr(env))
    }

    /// `builtins` as seen by one lookup of `name`: just that field, or an
    /// open record that may have it if it is not modeled.
    fn builtins_env(&mut self, name: &SmolStr) -> TyId {
        let Some(field) = self.builtins_field(name) else {
            let dyn_ty = Some(self.new_var());
            return self.alloc_concrete(Ty::AttrSet(AttrSetTy {
                dyn_ty,
                open: true,
                ..AttrSetTy::new()
            }));
        };
        self.alloc_single_field_open_attrset(name.clone(), field)
    }

    /// The type `name`'s skipped references display: a copy of its scheme
    /// made once and never constrained.
    fn scheme_shown(&mut self, name: NameId) -> TyId {
        if let Some(&shown) = self.display.scheme_shown.get(&name) {
            return shown;
        }
        let scheme = self.poly_type_env[name];
        let shown = self.instantiate_scheme(scheme);
        self.display.scheme_shown.insert(name, shown);
        shown
    }

    /// The generalized name `e` references, unless narrowed here.
    fn poly_reference(&self, e: ExprId) -> Option<NameId> {
        let Expr::Reference(_) = &self.syntax.module[e] else {
            return None;
        };
        let &ResolveResult::Definition(name) = self.syntax.name_res.get(e)? else {
            return None;
        };
        if self.narrow_overrides.contains_key(&name) {
            return None;
        }
        self.poly_type_env.contains_idx(name).then_some(name)
    }

    /// `x.a.b` with `x` generalized: a copy of the field the static keys
    /// reach, and how many keys that took. `x` itself is left uncopied and
    /// shows the scheme.
    fn select_scheme_field(
        &mut self,
        set: ExprId,
        attrpath: &[ExprId],
    ) -> Result<Option<(TyId, usize)>, LocatedError> {
        let Some(name) = self.poly_reference(set) else {
            return Ok(None);
        };
        let keys: Vec<SmolStr> = attrpath
            .iter()
            .map_while(|&attr| match &self.syntax.module[attr] {
                Expr::Literal(Literal::String(key)) => Some(key.clone()),
                _ => None,
            })
            .collect();
        let Some((field, depth)) = self.instantiate_field(name, &keys) else {
            return Ok(None);
        };

        if self.inferred_exprs.insert(set) {
            let shown = self.scheme_shown(name);
            self.display.scheme_refs.insert(set, shown);
        }
        for &attr in &attrpath[..depth] {
            self.infer_expr(attr)?;
        }
        Ok(Some((field, depth)))
    }

    /// `builtins.f`: just `f`'s type, and one key consumed. Synthesizing the
    /// whole `builtins` record per reference costs ~250 slots; `builtins`
    /// itself is left uncopied.
    fn select_builtins_field(
        &mut self,
        set: ExprId,
        attrpath: &[ExprId],
    ) -> Result<Option<(TyId, usize)>, LocatedError> {
        if !self.is_builtins_ref(set) {
            return Ok(None);
        }
        let Some(&attr) = attrpath.first() else {
            return Ok(None);
        };
        let Expr::Literal(Literal::String(key)) = &self.syntax.module[attr] else {
            return Ok(None);
        };
        let key = key.clone();
        let Some(field) = self.builtins_field(&key) else {
            return Ok(None);
        };

        if self.inferred_exprs.insert(set) {
            let shown = self.builtins_shown(key, field);
            self.display.scheme_refs.insert(set, shown);
        }
        self.infer_expr(attr)?;
        Ok(Some((field, 1)))
    }

    /// Whether `e` references the global `builtins`, not a shadowing binding.
    fn is_builtins_ref(&self, e: ExprId) -> bool {
        let Expr::Reference(name) = &self.syntax.module[e] else {
            return false;
        };
        match self.syntax.name_res.get(e) {
            Some(ResolveResult::Builtin(builtin)) => *builtin == "builtins",
            None => name == "builtins",
            Some(_) => false,
        }
    }

    /// The type a skipped `builtins` reference shows: one shared record of
    /// unconstrained builtins, with the selected `key` swapped for `field`.
    fn builtins_shown(&mut self, key: SmolStr, field: TyId) -> TyId {
        let mut record = match &self.display.builtins_shown {
            Some(record) => record.clone(),
            None => {
                let record = self.synth_builtins_record();
                self.display.builtins_shown = Some(record.clone());
                record
            }
        };
        record.fields.insert(key, field);
        self.alloc_concrete(Ty::AttrSet(record))
    }

    fn infer_reference(&mut self, e: ExprId, var_name: &SmolStr) -> Result<TyId, LocatedError> {
        match self.syntax.name_res.get(e) {
            None => {
                // true, false, and null can be shadowed...
                match var_name.as_str() {
                    "true" | "false" => Ok(self.alloc_prim(PrimitiveTy::Bool)),
                    "null" => Ok(self.alloc_prim(PrimitiveTy::Null)),
                    "builtins" => Ok(self.synth_builtins_attrset()),
                    #[cfg(test)]
                    name if name.starts_with("__pbt_assert_") => {
                        self.infer_pbt_assert_builtin(name)
                    }
                    _ => {
                        // Check .tix global val declarations for this name.
                        if let Some(parsed_ty) =
                            self.type_aliases.global_vals().get(var_name).cloned()
                        {
                            Ok(self.intern_fresh_ty(parsed_ty))
                        } else {
                            self.emit_warning(super::Warning::UnresolvedName(var_name.clone()));
                            Ok(self.new_var())
                        }
                    }
                }
            }
            Some(res) => match res {
                &ResolveResult::Definition(name) => {
                    // Type narrowing: if we're inside a branch that narrows
                    // this name, return the branch-local override instead.
                    if let Some(&narrowed_ty) = self.narrow_overrides.get(&name) {
                        return Ok(narrowed_ty);
                    }

                    // If the name is in poly_type_env, instantiate via extrude.
                    if let Some(result) = self.instantiate_name(name) {
                        Ok(result)
                    } else {
                        // Not yet generalized — return the pre-allocated TyId directly.
                        Ok(self.ty_for_name_direct(name))
                    }
                }
                ResolveResult::WithExprs(innermost, rest) => {
                    // Nix evaluates nested `with` scopes inner-to-outer at
                    // runtime: the innermost scope that has the field wins.
                    //
                    // For a single `with`, we eagerly constrain as before.
                    // For multiple nested `with` scopes, we constrain each env
                    // with the field marked as optional (preventing immediate
                    // MissingField errors), and defer the selection of which
                    // env actually provides the value to `resolve_pending`.
                    // This preserves Nix's shadowing semantics: the innermost
                    // env that has the field wins.

                    let all_with_exprs: Vec<ExprId> = std::iter::once(*innermost)
                        .chain(rest.iter().copied())
                        .collect();

                    // Single `with`: fast path — no fallback needed.
                    if all_with_exprs.len() == 1 {
                        let env_id = match &self.syntax.module[all_with_exprs[0]] {
                            Expr::With { env, .. } => *env,
                            _ => unreachable!("WithExprs should reference With nodes"),
                        };
                        let value_ty = self.infer_with_field(env_id, var_name)?;
                        // Facts about the field it reads (`env.name`).
                        let path = match self.narrow_paths.is_empty() {
                            true => None,
                            false => lang_ast::narrow::path_of(
                                self.syntax.module,
                                self.syntax.name_res,
                                e,
                            ),
                        };
                        return Ok(match path {
                            Some((name, path)) => self.narrow_path(value_ty, name, &path),
                            None => value_ty,
                        });
                    }

                    // Multi-`with`: constrain each env with the field as
                    // optional, and collect per-env value variables. The
                    // value variables are NOT connected to the result yet —
                    // that happens in resolve_pending when we know which env
                    // actually has the field.
                    let result_ty = self.new_var();
                    let mut env_pairs: Vec<(TyId, TyId)> = Vec::new();

                    for with_expr_id in &all_with_exprs {
                        let env_id = match &self.syntax.module[*with_expr_id] {
                            Expr::With { env, .. } => *env,
                            _ => unreachable!("WithExprs should reference With nodes"),
                        };
                        let env_ty = self.with_env_ty(env_id, var_name);
                        let value_ty = self.new_var();

                        // Mark the field as optional so a closed attrset without
                        // the field doesn't produce an immediate MissingField error.
                        let mut optional_fields = BTreeSet::new();
                        optional_fields.insert(var_name.clone());
                        let field_attr = self.alloc_concrete(Ty::AttrSet(AttrSetTy {
                            fields: [(var_name.clone(), value_ty)].into_iter().collect(),
                            dyn_ty: None,
                            open: true,
                            extras: lang_ty::Extras::new(optional_fields, Default::default()),
                        }));
                        self.constrain_at(env_ty, field_attr)?;

                        env_pairs.push((env_ty, value_ty));
                    }

                    // Deferred: find the innermost env that has the field and
                    // connect its value variable to the result.
                    self.deferred
                        .active
                        .push(super::PendingConstraint::WithFallback(
                            PendingWithFallback {
                                field: var_name.clone(),
                                envs: env_pairs,
                                result: result_ty,
                                at_expr: self.current_expr,
                            },
                        ));

                    Ok(result_ty)
                }
                ResolveResult::Builtin(name) => Ok(self.synthesize_builtin(name)),
            },
        }
    }

    /// Check if `fun_expr` is `Apply(conditional_fn, cond)` where
    /// `conditional_fn` is a known conditional library function. If so,
    /// analyze `cond` for narrowing and return the NarrowInfo to apply
    /// to the body argument.
    fn detect_conditional_apply_narrowing(
        &self,
        fun_expr: ExprId,
    ) -> Option<crate::narrow::NarrowInfo> {
        lang_ast::narrow::detect_conditional_apply_narrowing(
            self.syntax.module,
            self.syntax.name_res,
            self.syntax.binding_exprs,
            fun_expr,
        )
    }

    /// Compute the override TyId for a single NarrowBinding.
    ///
    /// Given a predicate and the name it narrows, returns a TyId representing
    /// the narrowed type as `Inter(original, constraint)`. This is the
    /// MLstruct-style approach: narrowing produces first-class intersection
    /// types that survive extrusion/generalization, instead of the old
    /// side-channel fresh variables with one-way bounds.
    ///
    /// Shared by `infer_with_narrowing` (inline branch narrowing) and
    /// `install_binding_narrowing` (SCC-group narrowing for let-bindings
    /// under guard scopes).
    ///
    /// ## Design note: always using `ty_for_name_direct`
    ///
    /// All predicates use the pre-allocated name slot (`ty_for_name_direct`)
    /// as the base type in the intersection, checking existing overrides
    /// first for nested narrowing support.
    ///
    /// We intentionally bypass `poly_type_env` here because we want the raw
    /// variable with all its lower bounds.
    ///
    /// `None` when the predicate turns out to narrow nothing: a `ByCallee`
    /// whose callee is not a predicate.
    pub(crate) fn compute_narrow_override(
        &mut self,
        binding: &crate::narrow::NarrowBinding,
    ) -> Option<TyId> {
        let facts = self.binding_facts(binding);

        // A predicate type can assert several facts (`isAttrs v && v ? f`).
        // Each is applied as its own narrowing, exactly as the equivalent
        // inline condition would be.
        let mut narrowed = self.narrow_overrides.get(&binding.name).copied();
        let unchanged = narrowed;
        for fact in facts {
            narrowed = Some(self.narrow_by(binding.name, narrowed, fact));
        }

        if narrowed == unchanged {
            return None;
        }
        narrowed
    }

    /// The types a binding's subject is intersected with.
    fn binding_facts(&mut self, binding: &crate::narrow::NarrowBinding) -> Vec<TyId> {
        match binding.predicate {
            crate::narrow::NarrowPredicate::ByCallee { fun, outcome } => {
                self.callee_narrowing(fun, outcome)
            }
            // The literal of `x == "a"` is shown as `string`, like `"a"`.
            ref test => vec![self.test_ty(test, LitOrigin::Value)],
        }
    }

    /// `name`'s type under one more fact, given its current override.
    fn narrow_by(&mut self, name: NameId, current: Option<TyId>, fact: TyId) -> TyId {
        // For narrowing, use the pre-allocated name slot (raw variable) rather
        // than the poly_type_env entry. The name slot variable retains all
        // lower bounds, so `Inter(name_slot, ~Null)` correctly represents
        // "the original type minus null".
        //
        // For nested narrowing (e.g. `if isAttrs x then if x ? y`), we
        // decompose any existing override into (base_var, existing_constraint)
        // and compose the new constraint with the existing one, keeping the
        // base variable at the top level of the Inter:
        //
        //   Inter(base_var, Inter(existing_constraint, new_constraint))
        let (base_var, existing_constraint) = match current {
            Some(overridden) => self.decompose_narrow_inter(overridden),
            None => (self.ty_for_name_direct(name), None),
        };
        self.types.storage.narrowed.insert(base_var);

        // Compose: Inter(base_var, Inter(existing, new)) or Inter(base_var, new)
        let combined = match existing_constraint {
            Some(existing) => self.alloc_concrete(Ty::Inter(existing, fact)),
            None => fact,
        };
        self.alloc_concrete(Ty::Inter(base_var, combined))
    }

    /// The type a syntactic test intersects the tested variable with:
    /// `isString x` → `string`, `x ? f` → `{ f: ⊤, ... }`.
    ///
    /// Shared by branch narrowing and by predicate synthesis, where it is
    /// the `T` of `a -> a is T`. `lit` is the origin of `x == "a"`'s `"a"`;
    /// its negation is always shown as written.
    pub(crate) fn test_ty(
        &mut self,
        test: &crate::narrow::NarrowPredicate,
        lit: LitOrigin,
    ) -> TyId {
        use crate::narrow::NarrowPredicate;

        match test {
            NarrowPredicate::IsType(prim) => self.alloc_prim(*prim),
            NarrowPredicate::IsStrLit(text) => self.types.alloc_str_lit(text.clone(), lit),
            NarrowPredicate::IsNotStrLit(text) => {
                let lit = self.types.alloc_str_lit(text.clone(), LitOrigin::Declared);
                self.alloc_concrete(Ty::Neg(lit))
            }
            NarrowPredicate::IsNotType(prim) => {
                let prim_ty = self.alloc_prim(*prim);
                self.alloc_concrete(Ty::Neg(prim_ty))
            }
            NarrowPredicate::HasField(field_name) => {
                let field_ty = self.types.alloc_top();
                self.alloc_single_field_open_attrset(field_name.clone(), field_ty)
            }
            NarrowPredicate::NotHasField(field_name) => {
                let field_ty = self.types.alloc_top();
                let has_field_ty =
                    self.alloc_single_field_open_attrset(field_name.clone(), field_ty);
                self.alloc_concrete(Ty::Neg(has_field_ty))
            }
            NarrowPredicate::IsAttrSet => self.alloc_empty_open_attrset(),
            NarrowPredicate::IsNotAttrSet => {
                let any_attrset = self.alloc_empty_open_attrset();
                self.alloc_concrete(Ty::Neg(any_attrset))
            }
            NarrowPredicate::IsList => self.alloc_any_list(),
            NarrowPredicate::IsNotList => {
                let any_list = self.alloc_any_list();
                self.alloc_concrete(Ty::Neg(any_list))
            }
            NarrowPredicate::IsFunction => self.alloc_any_function(),
            NarrowPredicate::IsNotFunction => {
                let any_function = self.alloc_any_function();
                self.alloc_concrete(Ty::Neg(any_function))
            }
            // A tag literal is shown as written: `~{ type: "a", ... }`.
            NarrowPredicate::Field(key, inner) => {
                let field_ty = self.test_ty(inner, LitOrigin::Declared);
                self.alloc_single_field_open_attrset(key.clone(), field_ty)
            }
            NarrowPredicate::NotField(key, inner) => {
                let field_ty = self.test_ty(inner, LitOrigin::Declared);
                let record = self.alloc_single_field_open_attrset(key.clone(), field_ty);
                self.alloc_concrete(Ty::Neg(record))
            }
            NarrowPredicate::Both(a, b) => {
                let (a, b) = (self.test_ty(a, lit), self.test_ty(b, lit));
                self.alloc_concrete(Ty::Inter(a, b))
            }
            NarrowPredicate::Either(a, b) => {
                let (a, b) = (self.test_ty(a, lit), self.test_ty(b, lit));
                self.alloc_concrete(Ty::Union(a, b))
            }
            NarrowPredicate::ByCallee { .. } => {
                unreachable!("ByCallee is resolved from the callee's type, not the syntax")
            }
        }
    }

    /// `[⊤]`: every list.
    fn alloc_any_list(&mut self) -> TyId {
        let elem = self.types.alloc_top();
        self.alloc_concrete(Ty::List(elem))
    }

    /// `⊥ -> ⊤`: every function.
    fn alloc_any_function(&mut self) -> TyId {
        let param = self.types.alloc_bottom();
        let body = self.types.alloc_top();
        self.alloc_concrete(Ty::Lambda { param, body })
    }

    /// `ret` is `lhs op rhs`, resolved once the operands' types are known.
    /// `ret` is the result of operator `kind` on `lhs` and `rhs`, resolved
    /// once they are known.
    pub(crate) fn defer_op(&mut self, kind: lang_ty::OpKind, lhs: TyId, rhs: TyId, ret: TyId) {
        let Some(op) = crate::operators::ast_op(kind) else {
            self.defer_merge(lhs, rhs, ret);
            return;
        };
        self.defer_arith(op, lhs, rhs, ret);
    }

    /// `ret = lhs // rhs`, resolved once both are known.
    fn defer_merge(&mut self, lhs: TyId, rhs: TyId, ret: TyId) {
        self.deferred
            .active
            .push(super::PendingConstraint::Merge(BinConstraint {
                lhs,
                rhs,
                ret,
                at_expr: self.current_expr,
            }));
    }

    pub(crate) fn defer_arith(&mut self, op: OverloadBinOp, lhs: TyId, rhs: TyId, ret: TyId) {
        self.types.storage.set_op_result(ret, (op, lhs, rhs));
        self.deferred
            .active
            .push(super::PendingConstraint::Overload(PendingOverload {
                op: DeferredOp::Arith(op),
                constraint: BinConstraint {
                    lhs,
                    rhs,
                    ret,
                    at_expr: self.current_expr,
                },
            }));
    }

    /// `lhs < rhs`, checked once both operands' types are known.
    fn defer_compare(&mut self, lhs: TyId, rhs: TyId) {
        self.defer_compare_at(lhs, rhs, self.current_expr);
    }

    /// `lhs < rhs` at `at_expr`, checked once both operands' types are known.
    pub(crate) fn defer_compare_at(&mut self, lhs: TyId, rhs: TyId, at_expr: ExprId) {
        let ret = self.alloc_prim(PrimitiveTy::Bool);
        self.deferred
            .active
            .push(super::PendingConstraint::Overload(PendingOverload {
                op: DeferredOp::Compare,
                constraint: BinConstraint {
                    lhs,
                    rhs,
                    ret,
                    at_expr,
                },
            }));
    }

    /// Decompose a narrowing override `Inter(base, constraint)` into its parts.
    ///
    /// After this fix, overrides always have the shape `Inter(var, C)` where
    /// C may itself be `Inter(C1, C2)` from multiple composed narrowings.
    /// Returns `(var, Some(C))` so the caller can compose additional
    /// constraints with C.
    ///
    /// If the override is not an Inter (shouldn't happen in practice), returns
    /// it as the base with no constraint.
    fn decompose_narrow_inter(&self, ty: TyId) -> (TyId, Option<TyId>) {
        match self.types.storage.get(ty) {
            TypeEntry::Concrete(Ty::Inter(a, b)) => (*a, Some(*b)),
            _ => (ty, None),
        }
    }

    /// Infer a branch body with type narrowing overrides applied.
    ///
    /// If `narrow_info` contains narrowings for the relevant branch, creates
    /// branch-local type variables and temporarily installs them as overrides
    /// in `narrow_overrides`. The overrides are removed after inference so
    /// they don't leak into sibling branches.
    fn infer_with_narrowing(
        &mut self,
        body: ExprId,
        narrow_info: &crate::narrow::NarrowInfo,
        is_then_branch: bool,
    ) -> Result<TyId, LocatedError> {
        let bindings = if is_then_branch {
            &narrow_info.then_branch
        } else {
            &narrow_info.else_branch
        };

        let saved = self.install_narrow_overrides(bindings);
        let result = self.infer_expr(body);
        self.restore_narrow_overrides(saved);

        result
    }

    /// Install narrowing overrides for a slice of NarrowBindings.
    /// Returns the saved state for restoration via `restore_narrow_overrides`.
    ///
    /// SAFETY INVARIANT: every call to `install_narrow_overrides` MUST be
    /// paired with `restore_narrow_overrides` on ALL exit paths (Ok, Err).
    /// A true RAII guard is not possible here because the guard would hold
    /// `&mut self` while the caller also needs `&mut self` for inference.
    /// If the code between install/restore panics, narrowing state is
    /// corrupted — this is acceptable because panics abort inference.
    pub(crate) fn install_narrow_overrides(
        &mut self,
        bindings: &[crate::narrow::NarrowBinding],
    ) -> SavedNarrowing {
        let mut saved = SavedNarrowing {
            names: Vec::new(),
            paths: self.narrow_paths.len(),
        };

        for binding in bindings.iter() {
            if !binding.path.is_empty() {
                for fact in self.binding_facts(binding) {
                    self.narrow_paths.push(PathFact {
                        name: binding.name,
                        path: binding.path.clone(),
                        fact,
                    });
                }
                continue;
            }

            let Some(override_ty) = self.compute_narrow_override(binding) else {
                continue;
            };
            let prev = self.narrow_overrides.insert(binding.name, override_ty);
            saved.names.push((binding.name, prev));
        }

        saved
    }

    /// Restore narrowing overrides from saved state. Handles nested narrowing
    /// correctly by restoring in reverse order.
    pub(crate) fn restore_narrow_overrides(&mut self, saved: SavedNarrowing) {
        self.narrow_paths.truncate(saved.paths);
        for (name, prev) in saved.names.into_iter().rev() {
            match prev {
                Some(ty) => {
                    self.narrow_overrides.insert(name, ty);
                }
                None => {
                    self.narrow_overrides.remove(&name);
                }
            }
        }
    }

    /// `ty`, the value at `name.path`, intersected with the facts known
    /// about that path.
    /// `name` read from the env of a single `with`.
    fn infer_with_field(&mut self, env_id: ExprId, name: &SmolStr) -> Result<TyId, LocatedError> {
        // `with lib;`: copy just the looked-up field.
        let field = self
            .poly_reference(env_id)
            .and_then(|env| self.instantiate_field(env, std::slice::from_ref(name)));
        if let Some((field, _)) = field {
            return Ok(field);
        }
        if self.is_builtins_ref(env_id) {
            return Ok(self.synthesize_builtin(name));
        }
        let env_ty = self.with_env_ty(env_id, name);
        let value_ty = self.new_var();
        let field_attr = self.alloc_single_field_open_attrset(name.clone(), value_ty);
        self.constrain_at(env_ty, field_attr)?;
        Ok(value_ty)
    }

    fn narrow_path(&mut self, ty: TyId, name: NameId, path: &[SmolStr]) -> TyId {
        let facts: Vec<TyId> = self
            .narrow_paths
            .iter()
            .filter(|f| f.name == name && f.path == path)
            .map(|f| f.fact)
            .collect();
        facts
            .into_iter()
            .fold(ty, |ty, fact| self.alloc_concrete(Ty::Inter(ty, fact)))
    }

    /// How many of `attrpath`'s keys can be read from `name.base` before
    /// reaching a path some fact is about (that key included).
    fn unnarrowed_keys(&self, name: NameId, base: &[SmolStr], attrpath: &[ExprId]) -> usize {
        let mut path = base.to_vec();
        for (i, &key) in attrpath.iter().enumerate() {
            let Expr::Literal(Literal::String(key)) = &self.syntax.module[key] else {
                return attrpath.len();
            };
            path.push(key.clone());
            if self
                .narrow_paths
                .iter()
                .any(|f| f.name == name && f.path == path)
            {
                return i + 1;
            }
        }
        attrpath.len()
    }

    /// The text of a static attrpath key.
    fn key_text(&self, key: ExprId) -> SmolStr {
        match &self.syntax.module[key] {
            Expr::Literal(Literal::String(key)) => key.clone(),
            _ => unreachable!("scheme selects read static keys only"),
        }
    }

    /// Infer `a && b` or `a || b` with short-circuit narrowing.
    ///
    /// `is_and = true` → `&&`: RHS gets then-branch narrowing (runs when LHS is true).
    /// `is_and = false` → `||`: RHS gets else-branch narrowing (runs when LHS is false).
    fn infer_bool_short_circuit(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        is_and: bool,
    ) -> Result<TyId, LocatedError> {
        let bool_ty = self.alloc_prim(PrimitiveTy::Bool);

        let lhs_ty = self.infer_expr(lhs)?;
        self.constrain_at(lhs_ty, bool_ty)?;

        // Analyze the LHS as a condition for narrowing.
        let narrow_info = lang_ast::narrow::analyze_condition(
            self.syntax.module,
            self.syntax.name_res,
            self.syntax.binding_exprs,
            lhs,
        );

        // Infer RHS under the appropriate narrowing branch.
        let rhs_ty = self.infer_with_narrowing(rhs, &narrow_info, is_and)?;
        self.constrain_at(rhs_ty, bool_ty)?;

        Ok(bool_ty)
    }

    /// An operand's concrete type for eager overload resolution, through
    /// narrowings (`x ∧ (int ∨ string) ∧ ¬string` is an `int`).
    fn single_operand(&mut self, ty: TyId) -> Option<Ty<TyId>> {
        let members = self.operand_members(ty, Self::resolve_operand_concrete);
        let [member] = <[_; 1]>::try_from(members).ok()?;
        Some(member)
    }

    fn infer_bin_op(&mut self, lhs: ExprId, rhs: ExprId, op: &BinOP) -> Result<TyId, LocatedError> {
        let lhs_ty = self.infer_expr(lhs)?;
        let rhs_ty = self.infer_expr(rhs)?;

        match op {
            BinOP::Overload(overload_op) => {
                let ret_ty = self.new_var();
                let spec = crate::operators::overload_spec(*overload_op);

                // If the operator has an immediate bound (-, *, / → Number),
                // constrain both operands and the result right away. This
                // gives partial type info even with polymorphic operands
                // (e.g. `a: b: a - b` → `number -> number -> number`).
                if let Some(bound) = spec.immediate_bound {
                    let bound_ty = self.alloc_prim(bound);
                    self.constrain_at(lhs_ty, bound_ty)?;
                    self.constrain_at(rhs_ty, bound_ty)?;
                    self.constrain_at(ret_ty, bound_ty)?;
                }

                // Eager resolution: if both operands are already concrete
                // primitives, resolve the overload immediately and skip the
                // deferred path entirely. This prevents PendingOverload
                // entries from accumulating and being carried across SCC
                // groups — the main cause of exponential blowup in files
                // like generators.nix and fileset/internal.nix.
                // An operand of several types (an `if`) waits for the
                // group: its result is one per member.
                let lhs_concrete = self.single_operand(lhs_ty);
                let rhs_concrete = self.single_operand(rhs_ty);

                if let (Some(Ty::Primitive(lhs_prim)), Some(Ty::Primitive(rhs_prim))) =
                    (&lhs_concrete, &rhs_concrete)
                {
                    if let Some(result_prim) = (spec.full_resolve)(lhs_prim, rhs_prim) {
                        let result_ty = self.alloc_prim(result_prim);
                        self.constrain_at(ret_ty, result_ty)?;
                        self.constrain_at(result_ty, ret_ty)?;
                        return Ok(ret_ty);
                    }
                }

                // Early LHS resolution: if only the LHS is concrete, we can
                // sometimes pin the return type early (e.g. string + _ → string).
                // Still push the overload for error detection, but the pinned
                // ret_ty means resolve_pending will fully resolve it within the
                // same SCC group, preventing it from being carried.
                if let Some(Ty::Primitive(lhs_prim)) = &lhs_concrete {
                    if let Some(result_prim) = (spec.early_ret_from_lhs)(lhs_prim) {
                        let result_ty = self.alloc_prim(result_prim);
                        self.constrain_at(ret_ty, result_ty)?;
                        self.constrain_at(result_ty, ret_ty)?;
                    }
                }

                // Push the overload for deferred full resolution, which
                // will pin to the precise type (int vs float) when both
                // operands become concrete.
                self.defer_arith(*overload_op, lhs_ty, rhs_ty, ret_ty);
                Ok(ret_ty)
            }

            BinOP::Normal(NormalBinOp::Bool(_)) => {
                let bool_ty = self.alloc_prim(PrimitiveTy::Bool);
                self.constrain_at(lhs_ty, bool_ty)?;
                self.constrain_at(rhs_ty, bool_ty)?;
                Ok(bool_ty)
            }

            // Equality/inequality — Nix's `==` is a total function that works
            // across types (`1 == "hi"` → false), so no type constraints are
            // imposed on the operands.
            BinOP::Normal(NormalBinOp::Expr(ExprBinOp::Equal | ExprBinOp::NotEqual)) => {
                Ok(self.alloc_prim(PrimitiveTy::Bool))
            }

            // Ordering — runtime errors on cross-type comparisons, so
            // bidirectional constraints are correct.
            BinOP::Normal(NormalBinOp::Expr(_)) => {
                self.defer_compare(lhs_ty, rhs_ty);
                Ok(self.alloc_prim(PrimitiveTy::Bool))
            }

            BinOP::Normal(NormalBinOp::ListConcat) => {
                // Use separate element variables for lhs, rhs, and result so that
                // `[1] ++ ["hi"]` infers `[int | string]` instead of forcing both
                // sides to unify into one element type.
                let lhs_elem = self.new_var();
                let rhs_elem = self.new_var();
                let result_elem = self.new_var();

                let lhs_list = self.alloc_concrete(Ty::List(lhs_elem));
                let rhs_list = self.alloc_concrete(Ty::List(rhs_elem));

                // Constrain operands to be lists.
                self.constrain_at(lhs_ty, lhs_list)?;
                self.constrain_at(rhs_ty, rhs_list)?;

                // Each side's elements flow into the result (directional, not bidirectional).
                self.constrain_at(lhs_elem, result_elem)?;
                self.constrain_at(rhs_elem, result_elem)?;

                Ok(self.alloc_concrete(Ty::List(result_elem)))
            }

            BinOP::Normal(NormalBinOp::AttrUpdate) => {
                // attr merge: we'll handle this as a pending constraint
                let ret_ty = self.new_var();
                self.defer_merge(lhs_ty, rhs_ty, ret_ty);
                Ok(ret_ty)
            }
        }
    }

    /// Infer bindings (for let-in or attrset bodies). Returns nothing for let-in,
    /// returns the AttrSetTy for attrsets.
    fn infer_bindings(&mut self, bindings: &Bindings) -> Result<(), LocatedError> {
        // Infer inherit-from expressions.
        // Errors below are deferred so one bad entry keeps its siblings' types.
        for &from_expr in bindings.inherit_froms.iter() {
            self.infer_deferring(from_expr);
        }

        for &(name, value) in bindings.statics.iter() {
            if self.poly_type_env.contains_idx(name) {
                // Already inferred in a previous SCC group.
                continue;
            }

            let name_ty = self.ty_for_name_direct(name);
            let value_ty = match value {
                BindingValue::Inherit(e) | BindingValue::Expr(e) | BindingValue::InheritFrom(e) => {
                    self.infer_expr(e)?
                }
            };
            // Value type flows into the name slot.
            // Named types flow through constrain_equal automatically.
            self.constrain_equal(value_ty, name_ty)?;
        }

        Ok(())
    }

    /// Infer `e` for its side effects, deferring any error.
    fn infer_deferring(&mut self, e: ExprId) {
        if let Err(err) = self.infer_expr(e) {
            self.diags.deferred_errors.push(err);
        }
    }

    /// Like infer_bindings, but also constructs the AttrSetTy for use in attrset expressions.
    fn infer_bindings_to_attrset(
        &mut self,
        bindings: &Bindings,
    ) -> Result<AttrSetTy<TyId>, LocatedError> {
        // Errors below are deferred so one bad entry keeps its siblings' types.
        for &from_expr in bindings.inherit_froms.iter() {
            self.infer_deferring(from_expr);
        }

        let mut fields = lang_ty::FieldMap::new();
        for &(name, value) in bindings.statics.iter() {
            let name_text = self.syntax.module[name].text.clone();

            if self.poly_type_env.contains_idx(name) {
                // Attribute any constraint propagation errors to this binding's value.
                let (BindingValue::Inherit(e)
                | BindingValue::Expr(e)
                | BindingValue::InheritFrom(e)) = value;
                self.current_expr = e;
                let instantiated = self.instantiate_name(name).expect("checked generalized");
                fields.insert(name_text, instantiated);
                continue;
            }

            let (BindingValue::Inherit(e) | BindingValue::Expr(e) | BindingValue::InheritFrom(e)) =
                value;

            // Non-rec fields never go through the SCC group loop, so doc
            // comment annotations must be applied here (GitHub issue #24).
            let value = self.infer_expr(e);
            let (value_ty, err) = self.bind_name(name, value);
            self.diags.deferred_errors.extend(err);

            // Like `let`: expose the value wrapped in the annotation's alias,
            // not the name slot, which also holds unchecked annotations.
            let name_slot = self.ty_for_name_direct(name);
            let field_ty = self.wrap_named_if_annotated(name_slot, value_ty);
            fields.insert(name_text, field_ty);
        }

        let dyn_ty = if !bindings.dynamics.is_empty() {
            // TODO: infer dynamic binding types for LSP completeness.
            // A proper implementation would unify all dynamic value types into
            // a single element variable (like list inference does), constrain
            // each key to string, and set dyn_ty to that element variable.
            // This would give `{ ${k} = 1; ${j} = 2; }` the type
            // `{ _: int, ... }` instead of `{ ... }`.
            // For now, infer the expressions (to populate sub-expression types)
            // but don't track dynamic keys in the attrset type.
            for &(key_expr, value_expr) in bindings.dynamics.iter() {
                self.infer_deferring(key_expr);

                let facts = lang_ast::narrow::dynamic_key_facts(
                    self.syntax.module,
                    self.syntax.name_res,
                    self.syntax.binding_exprs,
                    key_expr,
                );
                let saved = self.install_narrow_overrides(&facts);
                self.infer_deferring(value_expr);
                self.restore_narrow_overrides(saved);
            }
            None
        } else {
            None
        };

        Ok(AttrSetTy {
            fields,
            dyn_ty,
            open: false,
            extras: Default::default(),
        })
    }

    // =========================================================================
    // PBT assertion builtins (test-only)
    // =========================================================================

    /// Synthesize the type for a `__pbt_assert_<prim>` builtin reference.
    ///
    /// Each builtin acts as an identity function with a concrete type signature
    /// (e.g. `__pbt_assert_int :: int -> int`). When PBT-generated code applies
    /// the builtin to a lambda parameter, application contravariance constrains
    /// the param to the expected primitive type — avoiding the unreliable
    /// `if param == <value>` equality trick.
    #[cfg(test)]
    fn infer_pbt_assert_builtin(&mut self, name: &str) -> Result<TyId, LocatedError> {
        let prim = match name {
            "__pbt_assert_int" => PrimitiveTy::Int,
            "__pbt_assert_float" => PrimitiveTy::Float,
            "__pbt_assert_bool" => PrimitiveTy::Bool,
            "__pbt_assert_string" => PrimitiveTy::String,
            "__pbt_assert_null" => PrimitiveTy::Null,
            _ => return Ok(self.new_var()),
        };
        let p = self.alloc_prim(prim);
        Ok(self.alloc_concrete(Ty::Lambda { param: p, body: p }))
    }
}

// ==============================================================================
// Pending constraint types for deferred resolution
// ==============================================================================

/// The lhs/rhs/ret triple shared by all deferred binary constraints.
#[derive(Debug, Clone)]
pub struct BinConstraint {
    pub lhs: TyId,
    pub rhs: TyId,
    pub ret: TyId,
    /// The expression that created this constraint, so resolution errors
    /// can be attributed to the right source location.
    pub at_expr: ExprId,
}

#[derive(Debug, Clone)]
pub struct PendingOverload {
    pub op: DeferredOp,
    pub constraint: BinConstraint,
}

/// An operator resolved once its operands' types are known.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeferredOp {
    /// `+ - * /`.
    Arith(OverloadBinOp),
    /// `< <= > >=`: operands of one kind (numbers, strings, paths, lists).
    Compare,
}

/// A deferred attrset merge constraint (`//` operator).
pub type PendingMerge = BinConstraint;

/// A deferred has-field constraint: the set must eventually have the field,
/// and the field's type must be a subtype of the expected type.
///
/// Emitted during Select inference when the set type is not yet known to be
/// concrete. Checked during resolve_pending after merges/overloads have had
/// a chance to pin concrete types.
#[derive(Debug, Clone)]
pub struct PendingHasField {
    /// The attrset expression's type — typically a variable that may resolve
    /// to a concrete attrset.
    pub set_ty: TyId,
    /// `{ field: field_ty, ... }`, the record the select constrains `set_ty` to.
    pub demand: TyId,
    /// The field that must be present.
    pub field: SmolStr,
    /// The expected field type (fresh variable created at the Select site).
    /// When the field is found, we constrain actual_field_ty <: field_ty.
    pub field_ty: TyId,
    /// Location for error reporting.
    pub at_expr: ExprId,
}
