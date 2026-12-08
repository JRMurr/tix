// ==============================================================================
// Predicate types — reading `a -> a is T` off a callee
// ==============================================================================
//
// `Ty::Pred(T)` only means something as the body of a lambda. This module is
// the one place that looks for it: given the callee of `if f x`, find `T`
// (through variables, aliases and imported types) and build the types the two
// branches intersect `x` with.
//
// See docs/internal/predicate-types-design.md.

use lang_ast::nameres::ResolveResult;
use lang_ast::narrow::CallOutcome;
use lang_ast::{Expr, ExprId, Literal};
use lang_ty::{AttrSetTy, OutputTy, OwnedTy, Ty};
use smol_str::SmolStr;

use super::{CheckCtx, TyId};
use crate::storage::TypeEntry;

/// Bound on alias/variable hops when looking through a type.
const MAX_SHALLOW_DEPTH: u8 = 16;

/// A type with variables and aliases peeled off: its head constructor is
/// either in this file's storage or in an imported file's arena.
enum Shallow {
    Local(TyId),
    Imported(OwnedTy),
}

impl CheckCtx<'_> {
    /// What `fun x` proves about `x` in the branch reached under `outcome`,
    /// as a type to intersect `x` with. `None` if `fun` is not a predicate,
    /// or the branch's fact is not representable.
    pub(crate) fn callee_narrowing(&mut self, fun: ExprId, outcome: CallOutcome) -> Option<TyId> {
        let asserted = self.asserted_by_callee(fun)?;

        match outcome {
            CallOutcome::Holds => self.without_aliases(asserted, 0),
            CallOutcome::Fails => self.negate_asserted(asserted, 0),
        }
    }

    /// `ty` with alias wrappers removed from its head and from the members
    /// of a head union/intersection. Narrowing decides `x ∧ T <: U` by
    /// constructor disjointness, which treats a `Named` as opaque:
    /// `int <: ¬Command` would fail for a record alias.
    fn without_aliases(&mut self, ty: TyId, depth: u8) -> Option<TyId> {
        if depth >= MAX_SHALLOW_DEPTH {
            return None;
        }

        let local = match self.shallow(ty)? {
            Shallow::Local(id) => id,
            Shallow::Imported(owned) => self.intern_output_ty(&owned),
        };

        match *self.types.concrete_ref(local) {
            Ty::Union(a, b) => {
                let a = self.without_aliases(a, depth + 1)?;
                let b = self.without_aliases(b, depth + 1)?;
                Some(self.alloc_concrete(Ty::Union(a, b)))
            }
            Ty::Inter(a, b) => {
                let a = self.without_aliases(a, depth + 1)?;
                let b = self.without_aliases(b, depth + 1)?;
                Some(self.alloc_concrete(Ty::Inter(a, b)))
            }
            _ => Some(local),
        }
    }

    /// `T` if the callee expression has type `_ -> _ is T`.
    fn asserted_by_callee(&mut self, fun: ExprId) -> Option<TyId> {
        let slot = self.ty_for_expr(fun);
        if self.is_inferred(slot) {
            return self.asserted_by(slot);
        }

        // The condition has not been inferred yet: we are in a let-binding
        // nested in a guarded branch, and SCC groups run before the
        // expression that contains them. Read the callee's type without
        // inferring it, so its expression slot is left for the real walk.
        let callee = self.peek_callee_ty(fun)?;
        let asserted = self.asserted_by(callee)?;

        // `callee` is a generalized type, not an instance.
        Some(self.extrude(asserted, super::Polarity::Positive, None))
    }

    /// Whether inference has reached the expression owning `slot`.
    fn is_inferred(&self, slot: TyId) -> bool {
        match self.types.storage.get(slot) {
            TypeEntry::Concrete(_) => true,
            TypeEntry::Variable(var) => {
                !var.lower_bounds.is_empty() || !var.upper_bounds.is_empty()
            }
        }
    }

    /// `T` if `callee` is `_ -> _ is T`.
    fn asserted_by(&mut self, callee: TyId) -> Option<TyId> {
        match self.shallow(callee)? {
            Shallow::Local(id) => {
                let Ty::Lambda { body, .. } = self.types.concrete_ref(id) else {
                    return None;
                };
                let body = *body;
                if self.types.is_var(body) {
                    return None;
                }

                match self.types.concrete_ref(body) {
                    Ty::Pred(asserted) => Some(*asserted),
                    _ => None,
                }
            }
            Shallow::Imported(owned) => {
                let OutputTy::Lambda { body, .. } = owned.get() else {
                    return None;
                };
                let OutputTy::Pred(asserted) = owned.arena.get(*body) else {
                    return None;
                };

                let asserted = OwnedTy::new(owned.arena.clone(), *asserted);
                Some(self.intern_output_ty(&asserted))
            }
        }
    }

    /// Peel variables (via their single lower bound), aliases and import
    /// wrappers off `ty`.
    fn shallow(&self, mut ty: TyId) -> Option<Shallow> {
        for _ in 0..MAX_SHALLOW_DEPTH {
            if self.types.is_var(ty) {
                ty = self.types.resolve_to_single_concrete_id(ty)?;
            }

            match self.types.concrete_ref(ty) {
                Ty::Named(_, inner) => ty = *inner,
                Ty::Frozen(owned) => return Some(Shallow::Imported(shallow_owned(owned))),
                _ => return Some(Shallow::Local(ty)),
            }
        }

        None
    }

    /// The type of a callee expression that inference has not walked yet:
    /// a generalized name, a `.tix` global, or a static field path off one.
    // TODO: callees rooted at a lambda param (`nargs: … nargs.isCommand x`)
    // have no type until the enclosing lambda is inferred, so let-bindings
    // nested under such a guard are not narrowed.
    fn peek_callee_ty(&mut self, fun: ExprId) -> Option<TyId> {
        match self.module[fun].clone() {
            Expr::Reference(name) => match self.name_res.get(fun) {
                Some(&ResolveResult::Definition(def)) => self.poly_type_env.get(def).copied(),
                Some(_) => None,
                None => {
                    let declared = self.type_aliases.global_vals().get(&name).cloned()?;
                    Some(self.intern_fresh_ty(declared))
                }
            },
            Expr::Select {
                set,
                attrpath,
                default_expr: None,
            } => {
                let mut ty = self.peek_callee_ty(set)?;
                for key in attrpath.iter() {
                    let Expr::Literal(Literal::String(key)) = &self.module[*key] else {
                        return None;
                    };
                    let key = key.clone();
                    ty = self.field_ty(ty, &key)?;
                }
                Some(ty)
            }
            _ => None,
        }
    }

    /// The type of field `key` of an attrset type.
    fn field_ty(&mut self, attrset: TyId, key: &SmolStr) -> Option<TyId> {
        match self.shallow(attrset)? {
            Shallow::Local(id) => match self.types.concrete_ref(id) {
                Ty::AttrSet(attr) => attr.fields.get(key).copied(),
                _ => None,
            },
            Shallow::Imported(owned) => {
                let OutputTy::AttrSet(attr) = owned.get() else {
                    return None;
                };
                let field = OwnedTy::new(owned.arena.clone(), *attr.fields.get(key)?);
                Some(self.intern_frozen_owned_ty(&field))
            }
        }
    }

    /// `¬asserted`, for the forms narrowing can represent:
    /// primitives, negated primitives, unions of those, and "has field `f`".
    fn negate_asserted(&mut self, asserted: TyId, depth: u8) -> Option<TyId> {
        if depth >= MAX_SHALLOW_DEPTH {
            return None;
        }

        let local = match self.shallow(asserted)? {
            Shallow::Local(id) => id,
            Shallow::Imported(owned) => self.intern_output_ty(&owned),
        };

        match self.types.concrete_ref(local).clone() {
            Ty::Primitive(_) => Some(self.alloc_concrete(Ty::Neg(local))),
            Ty::Neg(inner) => {
                let is_prim = !self.types.is_var(inner)
                    && matches!(self.types.concrete_ref(inner), Ty::Primitive(_));
                is_prim.then_some(inner)
            }
            Ty::Union(a, b) => {
                let not_a = self.negate_asserted(a, depth + 1)?;
                let not_b = self.negate_asserted(b, depth + 1)?;
                Some(self.alloc_concrete(Ty::Inter(not_a, not_b)))
            }
            Ty::AttrSet(attr) => {
                let field = self.sole_untyped_field(&attr)?;
                let any_value = self.new_var();
                let has_field = self.alloc_single_field_open_attrset(field, any_value);
                Some(self.alloc_concrete(Ty::Neg(has_field)))
            }
            _ => None,
        }
    }

    /// The field name if `attr` says exactly "has field `f`": open, one
    /// required field, of unconstrained type. Only then is its negation
    /// "lacks `f`"; `¬{ f: int, ... }` also admits a non-int `f`.
    fn sole_untyped_field(&self, attr: &AttrSetTy<TyId>) -> Option<SmolStr> {
        if !attr.open || attr.dyn_ty.is_some() || !attr.optional_fields.is_empty() {
            return None;
        }

        let mut fields = attr.fields.iter();
        let (name, &field_ty) = fields.next()?;
        if fields.next().is_some() {
            return None;
        }

        let unconstrained = match self.types.storage.get(field_ty) {
            TypeEntry::Variable(var) => var.lower_bounds.is_empty() && var.upper_bounds.is_empty(),
            TypeEntry::Concrete(_) => false,
        };
        unconstrained.then(|| name.clone())
    }
}

/// Follow aliases and nested import wrappers to the head constructor.
fn shallow_owned(owned: &OwnedTy) -> OwnedTy {
    let mut owned = OwnedTy::new(owned.arena.clone(), owned.arena.unwrap_named(owned.root));
    for _ in 0..MAX_SHALLOW_DEPTH {
        let OutputTy::Extern(inner) = owned.get() else {
            break;
        };
        owned = OwnedTy::new(inner.arena.clone(), inner.arena.unwrap_named(inner.root));
    }

    owned
}
