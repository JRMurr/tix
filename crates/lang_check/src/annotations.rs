// ==============================================================================
// Annotation interning — ParsedTy -> TyId subsystem
// ==============================================================================
//
// Converts parsed type annotations (doc comments, .tix stubs) and imported
// OutputTy values into inference-side TyIds: alias expansion, recursive-alias
// knot tying, frozen import wrapping, and annotation-bound propagation.
// Split out of lib.rs; all methods are on CheckCtx.

use std::borrow::Cow;
use std::sync::Arc;

use comment_parser::{ParsedTy, ParsedTyRef, TypeVarValue};

use lang_ast::{Expr, ExprId, NameId};
use lang_ty::{ExternTy, Frozen, OutputTy, SchemeRef, TyRef};
use rustc_hash::FxHashMap as HashMap;
use smol_str::SmolStr;

use crate::nf::SetOp;
use crate::storage::{InstanceVars, Nested, NestedInstance};
use crate::type_table::LitOrigin;
use crate::{uppercase_primitive_alias, CheckCtx, LocatedError, Ty, TyId, Warning};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum AliasKey {
    Local(SmolStr),
    /// The import path as written, and the alias name.
    Imported(SmolStr, SmolStr),
    /// A parameterized alias applied to arguments. Their generics are the
    /// annotation's own or uniquely renamed alias-body ones, so equal
    /// arguments mean the same types.
    Applied(Box<AliasKey>, Vec<ParsedTyRef>),
}

pub(crate) struct InProgressAlias {
    /// Variable handed to back-references; allocated on first re-entry only,
    /// so non-recursive aliases pay nothing.
    placeholder: Option<TyId>,
    guard_depth_at_entry: usize,
}

/// State threaded through one annotation's interning to detect and tie
/// recursive alias references.
#[derive(Default)]
pub(crate) struct AliasInternState {
    in_progress: HashMap<AliasKey, InProgressAlias>,
    /// Number of List/Lambda/AttrSet constructors above the current position.
    guard_depth: usize,
}

impl CheckCtx<'_> {
    // ==========================================================================
    // Type annotation interning (doc comment → internal types)
    // ==========================================================================

    // ==========================================================================
    // OutputTy interning (import results → internal types)
    // ==========================================================================

    /// `ty` as a new instance at the current level. Wraps it in one
    /// `Ty::Frozen`; parts are materialized on demand when `constrain`
    /// encounters them.
    pub(crate) fn intern_frozen(&mut self, ty: &SchemeRef) -> TyId {
        let level = self.types.storage.current_level;
        self.new_frozen(ty, level)
    }

    /// `ty` as a new instance whose variables live at `level`.
    pub(crate) fn new_frozen(&mut self, ty: &SchemeRef, level: u32) -> TyId {
        // Schemes keep re-exported imports as `Extern`s; lazy
        // materialization needs the node they stand for.
        let ty = ty.through_externs();
        let inst = self.types.storage.new_instance(level, ty.node);
        self.alloc_concrete(Ty::Frozen(Frozen { ty, inst }))
    }

    /// `node` of `frozen`'s arena, in the same instance. Records,
    /// functions, aliases and intersections stay frozen; the rest is
    /// materialized.
    pub(crate) fn frozen_part(&mut self, frozen: &Frozen, node: TyRef) -> TyId {
        let storage = &self.types.storage;
        let iv = storage.instance(frozen.inst).vars.as_ref();
        if let Some(&done) = iv.and_then(|iv| iv.nodes.get(&node)) {
            return done;
        }

        let part = Frozen {
            ty: frozen.ty.at(node),
            inst: frozen.inst,
        };
        match part.ty.get() {
            OutputTy::Rec(name) => match frozen.ty.scheme.rec_binder(name) {
                Some(binder) => {
                    let inst = self.types.storage.instance_mut(frozen.inst);
                    let mut iv = inst.vars.take().unwrap_or_default();
                    let alias = self.frozen_alias(frozen, binder, &mut iv);
                    self.types.storage.instance_mut(frozen.inst).vars = Some(iv);
                    alias
                }
                None => self.new_var(),
            },
            OutputTy::AttrSet(_)
            | OutputTy::Lambda { .. }
            | OutputTy::Named(..)
            | OutputTy::Intersection(_) => {
                // Parts share the instance's vars, materialized or not.
                let inst = self.types.storage.instance_mut(frozen.inst);
                inst.vars.get_or_insert_default();
                self.alloc_concrete(Ty::Frozen(part))
            }
            _ => self.materialize(&part),
        }
    }

    /// `frozen` as inference types, with its instance's variables. Isolated
    /// from the exporting file: constraints here don't reach it.
    pub(crate) fn materialize(&mut self, frozen: &Frozen) -> TyId {
        let inst = self.types.storage.instance_mut(frozen.inst);
        let (level, inst_root) = (inst.level, inst.root);
        let mut iv = inst.vars.take().unwrap_or_default();

        let root = frozen.ty.node;
        // Mapper-local vars only occur in their mapper, so binding them here
        // is the same as binding them at the Map. Local to the whole type: a
        // part's var may occur outside a mapper elsewhere in it.
        let locals = crate::mapped::output_mapper_locals(&frozen.ty.scheme, inst_root);
        for &var in locals.iter() {
            if let std::collections::hash_map::Entry::Vacant(slot) = iv.vars.entry(var) {
                slot.insert(self.new_mapper_local());
            }
        }
        let id = self.intern_output_ty_inner(frozen, root, &mut iv, level);

        let slot = &mut self.types.storage.instance_mut(frozen.inst).vars;
        debug_assert!(slot.is_none(), "instance materialized re-entrantly");
        *slot = Some(iv);

        // Bounds from `Extern` args: what the exporting file found for the
        // variables. Already checked there, so their errors are its own.
        while let Some((sub, sup)) = self.scratch.arg_bounds.pop() {
            let _ = self.constrain(sub, sup);
        }
        id
    }

    /// Alias `node` of `frozen`'s scheme, frozen: one part per instance, so
    /// that back-edges to it close the cycle.
    fn frozen_alias(&mut self, frozen: &Frozen, node: TyRef, iv: &mut InstanceVars) -> TyId {
        if let Some(&done) = iv.aliases.get(&node) {
            return done;
        }
        let alias = self.alloc_concrete(Ty::Frozen(Frozen {
            ty: frozen.ty.at(node),
            inst: frozen.inst,
        }));
        iv.aliases.insert(node, alias);
        alias
    }

    /// The instance `ext`, node `node` of an imported arena, stands for in
    /// the instance `iv` of that arena: one per slot.
    fn nested_frozen(
        &mut self,
        part: &Frozen,
        node: TyRef,
        ext: &ExternTy,
        iv: &mut InstanceVars,
        level: u32,
    ) -> TyId {
        let key = match ext.slot {
            ExternTy::OWN_SLOT => Nested::Node(node),
            slot => Nested::Slot(slot),
        };
        let ty = ext.ty.through_externs();
        let nested = match iv.nested.get(&key) {
            Some(&nested) => nested,
            None => {
                let inst = self.types.storage.new_instance(level, ty.node);
                NestedInstance { inst, bound: false }
            }
        };
        let bound = nested.bound || !ext.args.is_empty();
        iv.nested.insert(key, NestedInstance { bound, ..nested });

        if !nested.bound && !ext.args.is_empty() {
            self.bind_args(part, ext, nested.inst, iv, level);
        }
        self.alloc_concrete(Ty::Frozen(Frozen {
            ty,
            inst: nested.inst,
        }))
    }

    /// Variable `n` of `inst`, which is not being materialized.
    fn instance_var(&mut self, inst: u32, n: u32, level: u32) -> TyId {
        let storage = &mut self.types.storage;
        if let Some(&var) = storage
            .instance(inst)
            .vars
            .as_ref()
            .and_then(|iv| iv.vars.get(&n))
        {
            return var;
        }
        let var = storage.new_var_at(level);
        let iv = storage.instance_mut(inst).vars.get_or_insert_default();
        iv.vars.insert(n, var);
        var
    }

    /// Bind the variables of `inst` that `ext` has args for, each between
    /// its args (materialized in `iv`, the instance around it).
    fn bind_args(
        &mut self,
        part: &Frozen,
        ext: &ExternTy,
        inst: u32,
        iv: &mut InstanceVars,
        level: u32,
    ) {
        for arg in ext.args.iter() {
            let pos = self.intern_output_ty_inner(part, arg.pos, iv, level);
            let neg = self.intern_output_ty_inner(part, arg.neg, iv, level);
            let var = self.instance_var(inst, arg.var, level);
            self.scratch.arg_bounds.push((var, neg));
            self.scratch.arg_bounds.push((pos, var));
        }
    }

    fn intern_output_ty_inner(
        &mut self,
        part: &Frozen,
        ty: TyRef,
        iv: &mut InstanceVars,
        level: u32,
    ) -> TyId {
        // Preserve DAG sharing: if we already interned this TyRef, reuse it.
        // Without this, shared subtrees in the TypeArena expand exponentially
        // (e.g. common.nix's output type caused a 1.5GB allocation on chromium).
        // Checked before the stack guard so cache hits skip it.
        if let Some(&cached) = iv.nodes.get(&ty) {
            return cached;
        }
        lang_ast::stack::with_stack(|| self.intern_output_ty_guarded(part, ty, iv, level))
    }

    fn intern_output_ty_guarded(
        &mut self,
        part: &Frozen,
        ty: TyRef,
        iv: &mut InstanceVars,
        level: u32,
    ) -> TyId {
        let result = match &part.ty.arena()[ty] {
            OutputTy::TyVar(n) => *iv
                .vars
                .entry(*n)
                .or_insert_with(|| self.types.storage.new_var_at(level)),
            OutputTy::Primitive(prim) => self.alloc_prim(*prim),
            OutputTy::StrLit(text) => self.types.alloc_str_lit(text.clone(), LitOrigin::Declared),
            OutputTy::List(inner) => {
                let inner = *inner;
                let elem = self.intern_output_ty_inner(part, inner, iv, level);
                self.alloc_concrete(Ty::List(elem))
            }
            OutputTy::Lambda { param, body } => {
                let (param, body) = (*param, *body);
                let p = self.intern_output_ty_inner(part, param, iv, level);
                let b = self.intern_output_ty_inner(part, body, iv, level);
                self.alloc_concrete(Ty::Lambda { param: p, body: b })
            }
            OutputTy::AttrSet(attr) => {
                let fields_vec: Vec<_> = attr.fields.iter().map(|(k, &v)| (k.clone(), v)).collect();
                let dyn_ty = attr.dyn_ty;
                let open = attr.open;
                let optional_fields = attr.optional_fields().clone();
                let defaults_vec: Vec<_> = attr.defaults().map(|(k, &v)| (k.clone(), v)).collect();

                let mut fields = std::collections::BTreeMap::new();
                for (k, v) in fields_vec {
                    let field_ty = self.intern_output_ty_inner(part, v, iv, level);
                    fields.insert(k, field_ty);
                }
                let dyn_ty = dyn_ty.map(|d| self.intern_output_ty_inner(part, d, iv, level));
                let defaults = defaults_vec
                    .into_iter()
                    .map(|(k, v)| (k, self.intern_output_ty_inner(part, v, iv, level)))
                    .collect();
                self.alloc_concrete(Ty::AttrSet(lang_ty::AttrSetTy {
                    fields,
                    dyn_ty,
                    open,
                    extras: lang_ty::Extras::new(optional_fields, defaults),
                }))
            }
            OutputTy::Union(members) => {
                let members = members.clone();
                self.intern_output_set_op(part, &members, SetOp::Union, iv, level)
            }
            OutputTy::Intersection(members) => {
                let members = members.clone();
                self.intern_output_set_op(part, &members, SetOp::Inter, iv, level)
            }
            // Named: if the alias registry has a definition for this name,
            // re-instantiate from the alias definition (with fresh generic
            // variables) instead of interning the potentially-monomorphized
            // inner type from the exporting file. This prevents monomorphized
            // generics in dep files from polluting the importing file's types.
            OutputTy::Named(name, inner) => {
                let (name, inner) = (name.clone(), *inner);
                if let Some(alias_body) = self.type_aliases.get(&name).cloned() {
                    let fresh_inner = self.intern_fresh_ty(alias_body);
                    self.alloc_concrete(Ty::Named(name, fresh_inner))
                } else {
                    let inner_id = self.intern_output_ty_inner(part, inner, iv, level);
                    self.alloc_concrete(Ty::Named(name, inner_id))
                }
            }
            // Negation: intern the inner type and wrap in Ty::Neg.
            OutputTy::Neg(inner) => {
                let inner = *inner;
                let inner_id = self.intern_output_ty_inner(part, inner, iv, level);
                self.alloc_concrete(Ty::Neg(inner_id))
            }
            OutputTy::Bottom => self.types.alloc_bottom(),
            OutputTy::Top => self.types.alloc_top(),
            // The alias it refers back to, frozen: materialized on demand.
            OutputTy::Rec(name) => match part.ty.scheme.rec_binder(name) {
                Some(binder) => self.frozen_alias(part, binder, iv),
                None => self.types.storage.new_var_at(level),
            },
            OutputTy::Extern(ext) => {
                let ext = ext.clone();
                self.nested_frozen(part, ty, &ext, iv, level)
            }
            OutputTy::Pred(asserted) => {
                let asserted = self.intern_output_ty_guarded(part, *asserted, iv, level);
                self.alloc_concrete(Ty::Pred(asserted))
            }
            OutputTy::Map { src, mapper, mods } => {
                let (src, mapper, mods) = (*src, *mapper, *mods);
                let src = self.intern_output_ty_inner(part, src, iv, level);
                let mapper = self.intern_output_ty_inner(part, mapper, iv, level);
                self.intern_map(src, mapper, mods)
            }
            OutputTy::KeyOp(op) => {
                let op = op.clone();
                let op = op.map(|&arg| self.intern_output_ty_inner(part, arg, iv, level));
                match self.reduce_key_op(&op) {
                    Some(reduced) => reduced,
                    None => self.alloc_concrete(Ty::KeyOp(op)),
                }
            }
        };

        // Variables are kept by `vars`; primitives are shared already.
        if !matches!(
            part.ty.arena()[ty],
            OutputTy::TyVar(_) | OutputTy::Primitive(_) | OutputTy::Top | OutputTy::Bottom
        ) {
            iv.nodes.insert(ty, result);
        }
        result
    }

    /// A set operation's members interned, as a canonical chain. Not merged:
    /// merging records loses the flow into their fields' variables.
    fn intern_output_set_op(
        &mut self,
        part: &Frozen,
        members: &[TyRef],
        op: SetOp,
        iv: &mut InstanceVars,
        level: u32,
    ) -> TyId {
        let members: Vec<TyId> = members
            .iter()
            .map(|&m| self.intern_output_ty_inner(part, m, iv, level))
            .collect();
        self.types.mk_plain(&members, op)
    }

    /// `name_id`'s doc comment annotation (e.g. `/** type: x :: int */`),
    /// unless it has fewer arrows than the bound lambda (a warning).
    pub(crate) fn usable_annotation(&mut self, name_id: NameId) -> Option<ParsedTy> {
        let known_ty = self.syntax.module.annotations.name_ty(name_id).cloned()?;
        let name_str = self.syntax.module[name_id].text.clone();
        self.report_alias_app_errors(&known_ty, &name_str);

        // An intersection's top-level arity is 0 (it's not a Lambda node),
        // which would fail the arity guard below.
        if known_ty.is_intersection_of_lambdas() {
            return Some(known_ty);
        }

        // An annotation claiming fewer arguments than the expression's
        // visible lambda depth (`foo :: a -> a` on `x: y: ...`) can't
        // describe it. More arrows are fine: the body may return a function
        // (`escape :: [string] -> string -> string` on `escape = list: ...`).
        // Alias lookups go by name; imported aliases are inlined first.
        let view = self.inline_imported_aliases(&known_ty);
        let annot_arity = view.arity_resolving(&|name| self.type_aliases.get(name));
        let expr_arity = self
            .syntax
            .binding_exprs
            .get(&name_id)
            .map(|&e| self.expr_lambda_arity(e))
            .unwrap_or(0);
        if annot_arity < expr_arity && expr_arity > 0 {
            self.emit_warning(Warning::AnnotationArityMismatch {
                name: name_str,
                annotation_arity: annot_arity,
                expression_arity: expr_arity,
            });
            return None;
        }

        Some(known_ty)
    }

    /// An intersection-of-lambda annotation declares overloads. Verifying
    /// each against the body requires re-inference (not yet supported), so
    /// it is only shown for `name_id`: neither checked nor seen by
    /// references.
    fn show_overloads(&mut self, name_id: NameId, known_ty: ParsedTy) {
        let annotation_ty = self.intern_declared(name_id, known_ty);
        // The name slot is always a variable; the bound type may not be.
        let name_slot = self.ty_for_name_direct(name_id);
        self.types.storage.add_lower_bound(name_slot, annotation_ty);
        self.propagate_annotation_bounds(annotation_ty, name_id);
        self.emit_warning(Warning::AnnotationUnchecked {
            name: self.syntax.module[name_id].text.clone(),
            reason: "intersection-of-function annotations are accepted as declared types \
                     but not verified against the body"
                .into(),
        });
    }

    /// A param's annotation: the param `ty` is its declared type.
    pub(crate) fn apply_param_annotation(
        &mut self,
        name_id: NameId,
        ty: TyId,
    ) -> Result<(), LocatedError> {
        let Some(known_ty) = self.usable_annotation(name_id) else {
            return Ok(());
        };
        if known_ty.is_intersection_of_lambdas() {
            self.show_overloads(name_id, known_ty);
            return Ok(());
        }

        let annotation_ty = self.intern_declared(name_id, known_ty);
        self.constrain_equal(ty, annotation_ty)?;
        // constrain_equal unwraps Named transparently, so the Named
        // wrapper doesn't flow into bounds. Add it explicitly as a
        // lower bound on the name slot for display.
        let name_slot = self.ty_for_name_direct(name_id);
        self.types.storage.add_lower_bound(name_slot, annotation_ty);
        Ok(())
    }

    /// Bind `ty` to annotated `name_id`, linked to `name_slot`. Returns the
    /// binding's type: the declared one, unless the annotation declares
    /// overloads. The error, located at the binding, is for a value whose
    /// type `ty` is not within the declared one. Declared predicates
    /// (`a -> a is T`) are trusted: `constrain` reads `Pred` as `bool`.
    pub(crate) fn bind_annotated(
        &mut self,
        name_id: NameId,
        known_ty: ParsedTy,
        ty: TyId,
        name_slot: TyId,
    ) -> (TyId, Option<LocatedError>) {
        if known_ty.is_intersection_of_lambdas() {
            let err = self.constrain_equal(ty, name_slot).err();
            self.show_overloads(name_id, known_ty);
            return (ty, err);
        }

        let declared = self.intern_declared(name_id, known_ty);
        self.propagate_annotation_bounds(declared, name_id);

        if let Some(&expr) = self.syntax.binding_exprs.get(&name_id) {
            self.current_expr = expr;
        }
        let err = self.constrain_at(ty, declared).err();
        let link = self.constrain_equal(declared, name_slot).err();
        (declared, err.or(link))
    }

    /// `ty` with each plain imported alias (`import("x").T`) replaced by its
    /// body.
    fn inline_imported_aliases<'t>(&self, ty: &'t ParsedTy) -> Cow<'t, ParsedTy> {
        let mut imports = false;
        ty.visit(&mut |node| imports |= matches!(node, ParsedTy::ImportType(..)));
        if !imports {
            return Cow::Borrowed(ty);
        }
        Cow::Owned(self.inline_imports(ty))
    }

    fn inline_imports(&self, ty: &ParsedTy) -> ParsedTy {
        let ParsedTy::ImportType(path, name) = ty else {
            return ty.map_children(&mut |child| self.inline_imports(&child.0).into());
        };
        let body = self
            .inputs
            .imported_type_exports
            .get(path.as_str())
            .and_then(|exports| exports.get(name));
        match body {
            Some(body) if body.alias_params().is_empty() => body.clone(),
            _ => ty.clone(),
        }
    }

    /// Report malformed alias applications in `binding`'s annotation `ty`.
    /// They degrade to fresh variables when interned.
    fn report_alias_app_errors(&mut self, ty: &ParsedTy, binding: &SmolStr) {
        use comment_parser::HeadLookup;

        let lookup = |head: &ParsedTy| match head {
            ParsedTy::ImportType(path, name) => {
                match self.inputs.imported_type_exports.get(path.as_str()) {
                    Some(exports) => exports
                        .get(name)
                        .map_or(HeadLookup::Unknown, HeadLookup::Alias),
                    None => HeadLookup::Unchecked,
                }
            }
            _ => self.type_aliases.lookup_head(head),
        };
        let errors = ty.app_errors(&lookup);

        for error in errors {
            self.emit_warning(Warning::AnnotationParseError {
                name: binding.clone(),
                error: error.to_string().into(),
            });
        }
    }

    /// Walk an interned annotation type and the corresponding expression in
    /// parallel, adding the annotation's param types as lower bounds on the
    /// inferred param types at each Lambda level.
    ///
    /// For `renderArg :: BwrapArg -> string`, the annotation creates a
    /// `Lambda { param: Named("BwrapArg", ...), body: ... }`. The expression
    /// is `Lambda { param: Some(name_id), body }`. We add the annotation's
    /// param (which may be `Named`) as a lower bound of the inferred param
    /// so that canonicalization shows "BwrapArg" instead of the expanded type.
    pub(crate) fn propagate_annotation_bounds(&mut self, annotation_ty: TyId, name_id: NameId) {
        let Some(&expr_id) = self.syntax.binding_exprs.get(&name_id) else {
            return;
        };
        self.propagate_annotation_bounds_inner(annotation_ty, expr_id);
    }

    pub(crate) fn propagate_annotation_bounds_inner(
        &mut self,
        annotation_ty: TyId,
        expr_id: ExprId,
    ) {
        // Get the annotation type structure. Unwrap Named wrappers.
        let annot_entry = self.types.storage.get(annotation_ty).clone();
        let (annot_param, annot_body) = match annot_entry {
            crate::storage::TypeEntry::Concrete(Ty::Named(_, inner)) => {
                return self.propagate_annotation_bounds_inner(inner, expr_id);
            }
            crate::storage::TypeEntry::Concrete(Ty::Lambda { param, body }) => (param, body),
            _ => return,
        };

        // Get the expression structure.
        let (param_name, body_expr) = match self.syntax.module[expr_id] {
            Expr::Lambda { param, body, .. } => (param, body),
            _ => return,
        };

        // Add annotation param (which may be Named) as both lower and upper
        // bound of the inferred param, so canonicalization picks up the alias
        // name regardless of polarity. Both are needed because link_extruded_var
        // copies lower bounds for positive polarity and upper bounds for negative
        // polarity (Lambda params are extruded in negative polarity).
        if let Some(param_name_id) = param_name {
            let inferred_param_ty = self.ty_for_name_direct(param_name_id);
            self.types
                .storage
                .add_lower_bound(inferred_param_ty, annot_param);
            self.types
                .storage
                .add_upper_bound(inferred_param_ty, annot_param);
        }

        // Recurse into the body to transfer deeper param annotations.
        self.propagate_annotation_bounds_inner(annot_body, body_expr);
    }

    /// Resolve type-level operators (Param, Return, FieldAccess) by expanding
    /// aliases and destructuring at the ParsedTy level. Depth-guarded to 20.
    pub(crate) fn resolve_type_operators<'a>(&self, ty: &'a ParsedTy) -> Cow<'a, ParsedTy> {
        match ty {
            ParsedTy::Param(_) | ParsedTy::Return(_) | ParsedTy::FieldAccess(..) => {
                Cow::Owned(self.resolve_type_operators_inner(ty, 0))
            }
            _ => Cow::Borrowed(ty),
        }
    }

    pub(crate) fn resolve_type_operators_inner(&self, ty: &ParsedTy, depth: usize) -> ParsedTy {
        if depth > 20 {
            return ty.clone();
        }
        match ty {
            ParsedTy::Param(inner) => {
                let resolved = self.resolve_type_operators_inner(&inner.0, depth + 1);
                let expanded = self.expand_parsed_aliases(&resolved, depth + 1);
                match expanded {
                    ParsedTy::Lambda { param, .. } => (*param.0).clone(),
                    _ => ty.clone(), // can't extract — keep as-is, will degrade to fresh var
                }
            }
            ParsedTy::Return(inner) => {
                let resolved = self.resolve_type_operators_inner(&inner.0, depth + 1);
                let expanded = self.expand_parsed_aliases(&resolved, depth + 1);
                match expanded {
                    ParsedTy::Lambda { body, .. } => (*body.0).clone(),
                    _ => ty.clone(),
                }
            }
            ParsedTy::FieldAccess(inner, key) => {
                let resolved = self.resolve_type_operators_inner(&inner.0, depth + 1);
                let expanded = self.expand_parsed_aliases(&resolved, depth + 1);
                match expanded {
                    ParsedTy::AttrSet(ref attr) => {
                        if let Some(field_ty) = attr.fields.get(key.as_str()) {
                            (*field_ty.0).clone()
                        } else {
                            ty.clone() // field not found — keep, will degrade
                        }
                    }
                    _ => ty.clone(),
                }
            }
            // For all other variants, return as-is.
            _ => ty.clone(),
        }
    }

    /// Expand type alias references in a ParsedTy. Replaces Reference("Foo")
    /// with the alias body from the registry. Depth-guarded to prevent cycles.
    pub(crate) fn expand_parsed_aliases(&self, ty: &ParsedTy, depth: usize) -> ParsedTy {
        if depth > 20 {
            return ty.clone();
        }
        match ty {
            ParsedTy::TyVar(TypeVarValue::Reference(name)) => {
                if let Some(alias_body) = self.type_aliases.get(name.as_str()).cloned() {
                    self.expand_parsed_aliases(&alias_body, depth + 1)
                } else {
                    ty.clone()
                }
            }
            _ => ty.clone(),
        }
    }

    /// Interns `name`'s annotation. Records it for field completion when
    /// `name` is bound to an attrset literal (or `{ a }`, which parses as a
    /// pattern lambda); others are skipped, as canonicalizing a big
    /// declared type (`lib :: Lib`) is costly.
    fn intern_declared(&mut self, name: NameId, annotation: ParsedTy) -> TyId {
        let ty = self.intern_fresh_ty(annotation);
        let completes_fields = self.syntax.binding_exprs.get(&name).is_some_and(|&e| {
            matches!(
                self.syntax.module[e],
                Expr::AttrSet { .. } | Expr::Lambda { pat: Some(_), .. }
            )
        });
        if completes_fields {
            self.display.declared.insert(name, ty);
        }
        ty
    }

    /// Intern a ParsedTy with fresh type variables for each free generic var
    /// and alias resolution for Reference vars. Each call produces an independent
    /// "instance" — analogous to polymorphic instantiation.
    pub(crate) fn intern_fresh_ty(&mut self, ty: ParsedTy) -> TyId {
        let mut st = AliasInternState::default();
        self.intern_fresh_ty_inner(&ty, &mut st)
    }

    pub(crate) fn intern_fresh_ty_inner(
        &mut self,
        ty: &ParsedTy,
        st: &mut AliasInternState,
    ) -> TyId {
        self.intern_fresh_ty_bound(ty, HashMap::default(), st)
    }

    /// Like `intern_fresh_ty_inner`, but the generics in `bound` (a
    /// parameterized alias's params) stand for the given types.
    fn intern_fresh_ty_bound(
        &mut self,
        ty: &ParsedTy,
        bound: HashMap<TypeVarValue, TyId>,
        st: &mut AliasInternState,
    ) -> TyId {
        // Pre-resolve type operators (Param, Return, FieldAccess) at the
        // ParsedTy level before interning. This expands aliases and
        // destructures types so the result is a plain ParsedTy.
        let ty = self.resolve_type_operators(ty);

        // Generic vars get one fresh variable per instance. Alias references
        // are resolved lazily during the walk (see `intern_alias_ref`) so that
        // recursive aliases can tie the knot instead of unfolding forever.
        // Mapper-local generics are quantifiers, fresh per mapped field.
        let mapper_locals: Vec<_> = crate::mapped::parsed_mapper_locals(&ty)
            .into_iter()
            .filter(|var| !bound.contains_key(var))
            .collect();
        let mut subs: HashMap<TypeVarValue, TyId> = ty
            .free_vars()
            .into_iter()
            .filter(|var| matches!(var, TypeVarValue::Generic(_)))
            .filter(|var| !mapper_locals.contains(var) && !bound.contains_key(var))
            .map(|var| (var, self.new_var()))
            .collect();
        for var in mapper_locals {
            let local = self.new_mapper_local();
            subs.insert(var, local);
        }
        subs.extend(bound);

        let mut memo = HashMap::default();
        self.intern_parsed_ty(&ty, &subs, st, &mut memo)
    }

    /// Resolve one alias occurrence. `memo` is per alias body so repeated
    /// references within one body share an instance; `st.in_progress` spans
    /// the whole annotation so a back-reference to an alias being interned
    /// returns a placeholder variable instead of recursing.
    pub(crate) fn intern_alias_ref(
        &mut self,
        key: AliasKey,
        body: &ParsedTy,
        st: &mut AliasInternState,
        memo: &mut HashMap<AliasKey, TyId>,
    ) -> TyId {
        let display = match &key {
            AliasKey::Local(name) => Some(name.clone()),
            _ => None,
        };
        self.intern_alias(key, display, st, memo, |this, st| {
            this.intern_fresh_ty_inner(body, st)
        })
    }

    /// Resolve `abs` (a parameterized alias body named by `base`) applied to
    /// `args`: its body with the params replaced, interned with the
    /// annotation's `substitutions` for the generics the arguments bring.
    /// Each param occurrence is interned separately, exactly like the written
    /// expansion (`Endo(any)` is `any -> any`, two unrelated tops).
    ///
    /// Recursion with the same arguments ties the knot like a plain alias;
    /// recursion with other arguments has no finite unfolding and degrades to
    /// a fresh variable (`validate` reports it for stubs).
    #[allow(clippy::too_many_arguments)]
    fn intern_alias_app(
        &mut self,
        base: AliasKey,
        abs: &ParsedTy,
        args: &[ParsedTyRef],
        substitutions: &HashMap<TypeVarValue, TyId>,
        display: Option<SmolStr>,
        st: &mut AliasInternState,
        memo: &mut HashMap<AliasKey, TyId>,
    ) -> TyId {
        let Some(body) = abs.instantiate_abs(args) else {
            return self.new_var();
        };

        let non_regular = st.in_progress.keys().any(|key| {
            matches!(key, AliasKey::Applied(other, other_args) if **other == base && other_args != args)
        });
        if non_regular {
            return self.new_var();
        }

        let bound = body
            .free_vars()
            .into_iter()
            .filter_map(|var| Some((var.clone(), *substitutions.get(&var)?)))
            .collect();
        let key = AliasKey::Applied(Box::new(base), args.to_vec());
        self.intern_alias(key, display, st, memo, |this, st| {
            this.intern_fresh_ty_bound(&body, bound, st)
        })
    }

    /// The alias named by an application head (`Reference` or `ImportType`).
    fn alias_head(&self, head: &ParsedTy) -> Option<(AliasKey, ParsedTy)> {
        match head {
            ParsedTy::TyVar(TypeVarValue::Reference(name)) => {
                let body = self.type_aliases.get(name)?.clone();
                Some((AliasKey::Local(name.clone()), body))
            }
            ParsedTy::ImportType(path, name) => {
                let body = self
                    .inputs
                    .imported_type_exports
                    .get(path.as_str())?
                    .get(name)?
                    .clone();
                Some((AliasKey::Imported(path.into(), name.clone()), body))
            }
            _ => None,
        }
    }

    /// A mapper given as a two-param alias (`Map(r, Wrap)`) is
    /// `k -> a -> Wrap(k, a)`, `k` and `a` local to the mapper.
    fn intern_alias_mapper(
        &mut self,
        mapper: &ParsedTy,
        st: &mut AliasInternState,
        memo: &mut HashMap<AliasKey, TyId>,
    ) -> Option<TyId> {
        let (base, abs) = self.alias_head(mapper)?;
        if abs.alias_params().len() != comment_parser::MAPPER_ALIAS_PARAMS {
            return None;
        }

        let key = self.new_mapper_local();
        let value = self.new_mapper_local();
        // Names no annotation can spell, unique per mapper.
        let var = |ty: TyId, role: &str| TypeVarValue::Generic(format!("%{role}{}", ty.0).into());
        let (key_var, value_var) = (var(key, "key"), var(value, "value"));
        let args = [key_var.clone(), value_var.clone()].map(|v| ParsedTy::TyVar(v).into());
        let subs = [(key_var, key), (value_var, value)].into_iter().collect();
        let body = self.intern_alias_app(base, &abs, &args, &subs, None, st, memo);
        let rest = self.alloc_concrete(Ty::Lambda { param: value, body });
        Some(self.alloc_concrete(Ty::Lambda {
            param: key,
            body: rest,
        }))
    }

    /// Resolve one alias occurrence whose body `intern_body` interns, shown
    /// as `display` (no `Named` wrapper when `None`).
    fn intern_alias(
        &mut self,
        key: AliasKey,
        display: Option<SmolStr>,
        st: &mut AliasInternState,
        memo: &mut HashMap<AliasKey, TyId>,
        intern_body: impl FnOnce(&mut Self, &mut AliasInternState) -> TyId,
    ) -> TyId {
        if let Some(&id) = memo.get(&key) {
            return id;
        }

        if let Some(entry) = st.in_progress.get_mut(&key) {
            // Unguarded cycle (`type A = A`, `type A = A | int`): no constructor
            // between the alias and its own reference, so there is no finite
            // type to tie a knot on. Degrade to a fresh variable.
            if st.guard_depth == entry.guard_depth_at_entry {
                return self.types.new_var();
            }
            if let Some(p) = entry.placeholder {
                return p;
            }
            let p = self.types.new_var();
            entry.placeholder = Some(p);
            return p;
        }

        st.in_progress.insert(
            key.clone(),
            InProgressAlias {
                placeholder: None,
                guard_depth_at_entry: st.guard_depth,
            },
        );
        let inner = intern_body(self, st);
        let entry = st
            .in_progress
            .remove(&key)
            .expect("in_progress entry inserted above");

        let result = match display {
            Some(name) => self.alloc_concrete(Ty::Named(name, inner)),
            None => inner,
        };

        // Tie the knot: the placeholder handed to back-references is pinned
        // to the finished type. Direct bounds suffice — the placeholder is
        // fresh, so there is nothing to propagate.
        if let Some(p) = entry.placeholder {
            self.types.storage.add_lower_bound(p, result);
            self.types.storage.add_upper_bound(p, result);
        }

        memo.insert(key, result);
        result
    }

    pub(crate) fn intern_parsed_ty(
        &mut self,
        ty: &ParsedTy,
        substitutions: &HashMap<TypeVarValue, TyId>,
        st: &mut AliasInternState,
        memo: &mut HashMap<AliasKey, TyId>,
    ) -> TyId {
        match ty {
            ParsedTy::TyVar(TypeVarValue::Reference(name)) => {
                // `Any` is treated as a wildcard — each occurrence gets its own
                // fresh variable so `Any -> Any` doesn't unify the two positions.
                // This matches the noogle convention where `Any` means "some type"
                // rather than "the same type everywhere".
                if name == "Any" && self.type_aliases.get("Any").is_none() {
                    return self.new_var();
                }
                // Nixpkgs doc comments conventionally use uppercase primitive
                // names (String, Bool, Int, etc.). They win over a module's
                // alias (`module path` makes `Path`).
                if let Some(prim) = uppercase_primitive_alias(name) {
                    return self.alloc_prim(prim);
                }
                // Borrow the body through our own handle on the registry:
                // stub aliases like `Pkgs` are large to clone.
                let aliases = Arc::clone(&self.type_aliases);
                if let Some(body) = aliases.get(name) {
                    // A parameterized alias needs arguments (reported by
                    // `report_alias_app_errors`).
                    if !body.alias_params().is_empty() {
                        return self.new_var();
                    }
                    let key = AliasKey::Local(SmolStr::from(name.as_str()));
                    return self.intern_alias_ref(key, body, st, memo);
                }
                // Unknown reference — degrade to fresh variable.
                self.new_var()
            }
            ParsedTy::TyVar(var) => {
                match substitutions.get(var) {
                    Some(replacement) => *replacement,
                    None => {
                        // free_vars() missed this variable — shouldn't happen,
                        // but degrade to a fresh variable instead of panicking.
                        debug_assert!(
                            false,
                            "No substitution for {var:?}; free_vars() may be incomplete"
                        );
                        self.new_var()
                    }
                }
            }
            ParsedTy::Primitive(prim) => self.alloc_prim(*prim),
            ParsedTy::StrLit(text) => self.types.alloc_str_lit(text.clone(), LitOrigin::Declared),
            // List/Lambda/AttrSet are the constructors that guard alias
            // recursion: a back-reference beneath one of them denotes a
            // finite, well-formed recursive type.
            ParsedTy::List(inner) => {
                st.guard_depth += 1;
                let new_inner = self.intern_parsed_ty(&inner.0, substitutions, st, memo);
                st.guard_depth -= 1;
                self.alloc_concrete(Ty::List(new_inner))
            }
            ParsedTy::Lambda { param, body } => {
                st.guard_depth += 1;
                let new_param = self.intern_parsed_ty(&param.0, substitutions, st, memo);
                let new_body = self.intern_parsed_ty(&body.0, substitutions, st, memo);
                st.guard_depth -= 1;
                self.alloc_concrete(Ty::Lambda {
                    param: new_param,
                    body: new_body,
                })
            }
            ParsedTy::Pred(asserted) => {
                let asserted = self.intern_parsed_ty(&asserted.0, substitutions, st, memo);
                self.alloc_concrete(Ty::Pred(asserted))
            }
            ParsedTy::Neg(inner) => {
                let inner = self.intern_parsed_ty(&inner.0, substitutions, st, memo);
                self.negate_annotation(inner)
            }
            ParsedTy::Map { src, mapper, mods } => {
                let src = self.intern_parsed_ty(&src.0, substitutions, st, memo);
                let mapper = match self.intern_alias_mapper(&mapper.0, st, memo) {
                    Some(mapper) => mapper,
                    None => self.intern_parsed_ty(&mapper.0, substitutions, st, memo),
                };
                self.intern_map(src, mapper, *mods)
            }
            ParsedTy::KeyOp(op) => {
                let mut go = |arg: &comment_parser::ParsedTyRef| {
                    self.intern_parsed_ty(&arg.0, substitutions, st, memo)
                };
                let op = op.map_both(&mut go, |keys| keys.clone());
                let op = match op.key_set() {
                    Some(keys) => {
                        let keys = self.intern_parsed_ty(&keys.0, substitutions, st, memo);
                        op.map_both(|&arg| arg, |_| keys)
                    }
                    None => op.map_both(|&arg| arg, |_| unreachable!("no key argument")),
                };
                self.intern_key_op(op)
            }
            ParsedTy::App { head, args } => {
                let Some((base, abs)) = self.alias_head(&head.0) else {
                    return self.new_var();
                };
                let display = match &base {
                    AliasKey::Local(name) => {
                        crate::aliases::applied_alias_name(name, args, &self.type_aliases)
                    }
                    _ => None,
                };
                self.intern_alias_app(base, &abs, args, substitutions, display, st, memo)
            }
            // Only at the top of an alias body, which `intern_alias_app` unwraps.
            ParsedTy::Abs { .. } => self.new_var(),
            ParsedTy::AttrSet(attr) => {
                st.guard_depth += 1;
                let mut fields = std::collections::BTreeMap::new();
                for (k, v) in &attr.fields {
                    let new_v = self.intern_parsed_ty(&v.0, substitutions, st, memo);
                    fields.insert(k.clone(), new_v);
                }
                let dyn_ty = attr
                    .dyn_ty
                    .as_ref()
                    .map(|d| self.intern_parsed_ty(&d.0, substitutions, st, memo));
                st.guard_depth -= 1;
                // Annotations can't spell defaults.
                self.alloc_concrete(Ty::AttrSet(lang_ty::AttrSetTy {
                    fields,
                    dyn_ty,
                    open: attr.open,
                    extras: lang_ty::Extras::new(
                        attr.optional_fields().clone(),
                        Default::default(),
                    ),
                }))
            }
            // Union annotations: build a concrete Ty::Union tree instead of a
            // variable with lower bounds. This keeps types like `path | string`
            // fully concrete, which lets the extrusion short-circuit fire for
            // parent types (e.g. Derivation, Pkgs) that contain union fields.
            // Semantics are equivalent: constrain(Union(a,b), T) distributes to
            // constrain(a, T) ∧ constrain(b, T), same as the old variable approach.
            // `any` absorbs a union and `never` drops out of it, whatever
            // the member order.
            ParsedTy::Union(members) => {
                if members.iter().any(|m| matches!(*m.0, ParsedTy::Top)) {
                    return self.new_var();
                }
                let tys: Vec<TyId> = members
                    .iter()
                    .filter(|m| !matches!(*m.0, ParsedTy::Bottom))
                    .map(|m| self.intern_parsed_ty(&m.0, substitutions, st, memo))
                    .collect();
                tys.into_iter()
                    .reduce(|acc, ty| self.alloc_concrete(Ty::Union(acc, ty)))
                    .unwrap_or_else(|| self.new_var())
            }
            // Intersection annotations: build a concrete Ty::Inter tree.
            // Same rationale as Union above — keeps the type fully concrete.
            // Dually, `never` absorbs and `any` drops out.
            ParsedTy::Intersection(members) => {
                if members.iter().any(|m| matches!(*m.0, ParsedTy::Bottom)) {
                    return self.new_var();
                }
                let tys: Vec<TyId> = members
                    .iter()
                    .filter(|m| !matches!(*m.0, ParsedTy::Top))
                    .map(|m| self.intern_parsed_ty(&m.0, substitutions, st, memo))
                    .collect();
                tys.into_iter()
                    .reduce(|acc, ty| self.alloc_concrete(Ty::Inter(acc, ty)))
                    .unwrap_or_else(|| self.new_var())
            }
            // Top/Bottom: a fresh unconstrained variable is the correct
            // representation in the bounds system. For Top (any), no upper
            // bounds means "accepts anything" in negative position; for
            // Bottom (never), no lower bounds means "produces nothing" in
            // positive position. The variable won't reject constraints from
            // usage, so `any` effectively behaves like a generic parameter
            // rather than a true ⊤ — which is the desired behavior for
            // annotations like `val f :: any -> int`.
            ParsedTy::Top | ParsedTy::Bottom => self.new_var(),

            // typeof varname — resolve to the inferred type of a local binding.
            // The binding must be in an already-generalized SCC (in poly_type_env).
            ParsedTy::TypeOf(name) => {
                // Find the NameId for this binding name.
                let name_id = self
                    .syntax
                    .module
                    .names()
                    .find(|(_, n)| n.text.as_str() == name.as_str())
                    .map(|(id, _)| id);
                match name_id {
                    Some(name_id) => {
                        if let Some(instance) = self.instantiate_name(name_id) {
                            // A fresh instance, same as a normal reference.
                            instance
                        } else {
                            // Not yet generalized (same or later SCC). Degrade to
                            // fresh var — the annotation will have no constraining
                            // effect, which is the safe fallback.
                            // TODO: emit a diagnostic for this case
                            self.new_var()
                        }
                    }
                    None => {
                        // Unknown name. Degrade to fresh var.
                        // TODO: emit a diagnostic for this case
                        self.new_var()
                    }
                }
            }

            // Param/Return/FieldAccess that survived resolve_type_operators
            // (e.g. Param(typeof f) where typeof needs TyId-level resolution).
            // Intern the inner type, then inspect the concrete result.
            ParsedTy::Param(inner) => {
                let inner_ty = self.intern_parsed_ty(&inner.0, substitutions, st, memo);
                self.extract_param_ty(inner_ty)
            }
            ParsedTy::Return(inner) => {
                let inner_ty = self.intern_parsed_ty(&inner.0, substitutions, st, memo);
                self.extract_return_ty(inner_ty)
            }
            ParsedTy::FieldAccess(inner, key) => {
                let inner_ty = self.intern_parsed_ty(&inner.0, substitutions, st, memo);
                self.extract_field_ty(inner_ty, key)
            }

            // import("./path.nix").TypeName — resolve from imported type exports.
            ParsedTy::ImportType(path, name) => {
                let exports = self.inputs.imported_type_exports.get(path.as_str());
                if let Some(alias_body) = exports.and_then(|e| e.get(name.as_str())).cloned() {
                    let key = AliasKey::Imported(path.into(), name.clone());
                    return self.intern_alias_ref(key, &alias_body, st, memo);
                }
                // Unresolved — degrade to fresh var.
                // TODO: emit diagnostic
                self.new_var()
            }

            // typeof import("./path.nix") — resolve to the inferred root type
            // of another file.
            ParsedTy::TypeOfImport(path) => {
                if let Some(owned_ty) = self.inputs.typeof_import_types.get(path.as_str()).cloned()
                {
                    return self.intern_frozen(&owned_ty.root());
                }
                // Unresolved — degrade to fresh var.
                // TODO: emit diagnostic
                self.new_var()
            }
        }
    }

    /// `~ty` for an annotation. Negation is only on atoms (see CLAUDE.md
    /// narrowing notes): unions and intersections distribute (De Morgan), and
    /// an alias that expands to a record, list or function degrades to a
    /// fresh variable. The parser rejects such negations when written inline.
    fn negate_annotation(&mut self, ty: TyId) -> TyId {
        if self.types.is_var(ty) {
            return self.alloc_concrete(Ty::Neg(ty));
        }

        match *self.types.concrete_ref(ty) {
            Ty::Named(_, inner) => self.negate_annotation(inner),
            Ty::Primitive(_) | Ty::StrLit(_) | Ty::Neg(_) => self.alloc_concrete(Ty::Neg(ty)),
            Ty::Union(a, b) => {
                let (a, b) = (self.negate_annotation(a), self.negate_annotation(b));
                self.alloc_concrete(Ty::Inter(a, b))
            }
            Ty::Inter(a, b) => {
                let (a, b) = (self.negate_annotation(a), self.negate_annotation(b));
                self.alloc_concrete(Ty::Union(a, b))
            }
            _ => self.new_var(),
        }
    }

    /// Extract the parameter type from a TyId that should be a Lambda.
    /// On a type variable `f`, returns β with `f <: β -> ⊤` (see `extract_by_constraint`).
    pub(crate) fn extract_param_ty(&mut self, ty: TyId) -> TyId {
        match self.types.storage.get(ty).clone() {
            crate::storage::TypeEntry::Concrete(Ty::Lambda { param, .. }) => param,
            crate::storage::TypeEntry::Concrete(Ty::Named(_, inner)) => {
                self.extract_param_ty(inner)
            }
            crate::storage::TypeEntry::Variable(_) => {
                self.extract_by_constraint(ty, |this, param| {
                    let body = this.new_var();
                    Ty::Lambda { param, body }
                })
            }
            _ => self.new_var(), // Not a function — degrade
        }
    }

    /// Extract the return type from a TyId that should be a Lambda.
    /// On a type variable `f`, returns β with `f <: ⊤ -> β`.
    pub(crate) fn extract_return_ty(&mut self, ty: TyId) -> TyId {
        match self.types.storage.get(ty).clone() {
            crate::storage::TypeEntry::Concrete(Ty::Lambda { body, .. }) => body,
            crate::storage::TypeEntry::Concrete(Ty::Named(_, inner)) => {
                self.extract_return_ty(inner)
            }
            crate::storage::TypeEntry::Variable(_) => {
                self.extract_by_constraint(ty, |this, body| {
                    let param = this.new_var();
                    Ty::Lambda { param, body }
                })
            }
            _ => self.new_var(),
        }
    }

    /// Extract a field's type from a TyId that should be an AttrSet.
    /// On a type variable `f`, returns β with `f <: { key: β, ... }`.
    pub(crate) fn extract_field_ty(&mut self, ty: TyId, key: &str) -> TyId {
        match self.types.storage.get(ty).clone() {
            crate::storage::TypeEntry::Concrete(Ty::AttrSet(ref attr)) => {
                if let Some(&field_ty) = attr.fields.get(key) {
                    field_ty
                } else {
                    self.new_var() // Field not found — degrade
                }
            }
            crate::storage::TypeEntry::Concrete(Ty::Named(_, inner)) => {
                self.extract_field_ty(inner, key)
            }
            crate::storage::TypeEntry::Variable(_)
            | crate::storage::TypeEntry::Concrete(Ty::Map { .. } | Ty::KeyOp(_)) => self
                .extract_by_constraint(ty, |_, field| {
                    Ty::AttrSet(lang_ty::AttrSetTy {
                        fields: [(SmolStr::from(key), field)].into_iter().collect(),
                        dyn_ty: None,
                        open: true,
                        extras: Default::default(),
                    })
                }),
            _ => self.new_var(),
        }
    }

    /// Type operator on a type variable `operand`: return a fresh β and
    /// constrain `operand <: shape(β)`, where `shape` places β at the
    /// extracted position and ⊤ (an unbounded var) elsewhere.
    ///
    /// The operand's lower bounds (the actual argument) then flow into β
    /// through `shape`. For `.key` and `Return` β receives lower bounds, so it
    /// is exact in covariant positions; for `Param` β receives upper bounds,
    /// so it is exact in contravariant positions. The reverse bound is not
    /// expressible as a subtyping constraint on `operand`, so in the opposite
    /// position β is permissive (never rejects a correct use).
    ///
    /// The constraint lives on this instance's vars, so each `intern_fresh_ty`
    /// call (global vals) gets its own; generalized bindings (module stubs)
    /// carry it through extrusion as an upper bound of the operand.
    fn extract_by_constraint(
        &mut self,
        operand: TyId,
        shape: impl FnOnce(&mut Self, TyId) -> Ty<TyId>,
    ) -> TyId {
        let extracted = self.new_var();
        let shape = shape(self, extracted);
        let shape = self.alloc_concrete(shape);

        // Only fails if the operand already has incompatible lower bounds;
        // the extracted var then stays unbounded, as before.
        if let Err(err) = self.constrain(operand, shape) {
            log::debug!("type operator on {operand:?} failed to constrain: {err:?}");
        }

        extracted
    }

    /// Check whether a lambda expression has a `/** context: <name> */` doc
    /// comment annotation. If so, load the named context's stubs and return
    /// the arg→type map.
    pub(crate) fn resolve_doc_comment_context(
        &mut self,
        expr_id: ExprId,
    ) -> Option<Arc<HashMap<smol_str::SmolStr, ParsedTy>>> {
        let context_name = self.syntax.module.annotations.context(expr_id)?.clone();
        // Arc::make_mut triggers a clone only when the refcount > 1
        // AND this rare code path fires (context doc comments).
        match Arc::make_mut(&mut self.type_aliases).load_context_by_name(&context_name) {
            Some(Ok(args)) => Some(args),
            Some(Err(e)) => {
                log::warn!("Failed to parse context stubs for '{context_name}': {e}");
                None
            }
            None => {
                log::warn!("Unknown context name: '{context_name}'");
                None
            }
        }
    }
}
