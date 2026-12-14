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
use lang_ast::narrow::{CallOutcome, NarrowPredicate, PredShape};
use lang_ast::{Expr, ExprId, Literal, NameId};
use lang_ty::{AttrSetTy, OutputTy, OwnedTy, Ty};
use smol_str::SmolStr;

use super::{CheckCtx, TyId};
use crate::storage::TypeEntry;
use crate::type_table::LitOrigin;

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
    /// as types to intersect `x` with. Empty if `fun` is not a predicate, or
    /// nothing the branch proves is usable.
    ///
    /// Negation is only usable on primitives and on "has field `f`"
    /// (`¬{ f: int, ... }` also admits a non-int `f`; `¬{ ... }`, `¬[a]` and
    /// `¬(a -> b)` have no constraint rules), and unions are not usable at
    /// all yet. Dropping a member of an intersection only weakens the
    /// narrowing.
    ///
    /// Alias wrappers are removed on the way: narrowing decides
    /// `x ∧ T <: U` by constructor disjointness, which treats a `Named` as
    /// opaque, so `int <: ¬Command` would fail for a record alias.
    pub(crate) fn callee_narrowing(&mut self, fun: ExprId, outcome: CallOutcome) -> Vec<TyId> {
        let fact = self
            .asserted_by_callee(fun)
            .and_then(|asserted| match outcome {
                CallOutcome::Holds => Some(asserted),
                CallOutcome::Fails => self.negate(asserted, 0),
            });

        let mut usable = Vec::new();
        if let Some(fact) = fact {
            self.usable_members(fact, 0, &mut usable);
        }

        self.survive_restart(usable)
    }

    /// Reorder `facts` so that applying them in sequence loses as little as
    /// possible to a "lacks field" fact.
    ///
    /// Such a narrowing restarts from the bare variable (see `narrow_by`),
    /// discarding the facts before it — as the inline condition
    /// `isAttrs x && !(x ? f)` loses `isAttrs`. Earlier facts on primitives
    /// are moved after it instead: `α ∧ ¬{ f } ∧ ¬int <: U` isolates `α`
    /// fine. Earlier structural facts stay lost: isolating `α` next to
    /// `{ ... }` would need `¬{ ... }`.
    fn survive_restart(&self, mut facts: Vec<TyId>) -> Vec<TyId> {
        let Some(restart) = facts
            .iter()
            .rposition(|&fact| self.is_negated_attrset(fact))
        else {
            return facts;
        };

        let after = facts.split_off(restart + 1);
        let lacks_field = facts.pop();
        let on_primitives = facts
            .into_iter()
            .filter(|&fact| self.is_primitive_fact(fact));

        lacks_field
            .into_iter()
            .chain(on_primitives)
            .chain(after)
            .collect()
    }

    /// `int` or `~int`.
    fn is_primitive_fact(&self, fact: TyId) -> bool {
        let atom = match *self.types.concrete_ref(fact) {
            Ty::Neg(inner) if !self.types.is_var(inner) => inner,
            _ => fact,
        };

        matches!(
            self.types.concrete_ref(atom),
            Ty::Primitive(_) | Ty::StrLit(_)
        )
    }

    /// Collect the usable members of the intersection `fact` into `out`.
    fn usable_members(&mut self, fact: TyId, depth: u8, out: &mut Vec<TyId>) {
        if depth >= MAX_SHALLOW_DEPTH {
            return;
        }
        let Some(local) = self.shallow_local(fact) else {
            return;
        };

        match *self.types.concrete_ref(local) {
            Ty::Inter(a, b) => {
                self.usable_members(a, depth + 1, out);
                self.usable_members(b, depth + 1, out);
            }
            // TODO: narrow by a union. `x ∧ (int | string)` then
            // `isString x` or `x + 1` gives false errors: constrain has no
            // rule distributing an intersection over a union member, and
            // overloads do not resolve on `int | string`.
            Ty::Union(..) => {}
            Ty::Neg(inner) => {
                let Some(inner) = self.shallow_local(inner) else {
                    return;
                };
                let is_usable = match self.types.concrete_ref(inner) {
                    Ty::Primitive(_) | Ty::StrLit(_) => true,
                    Ty::AttrSet(attr) => self.sole_untyped_field(attr).is_some(),
                    _ => false,
                };
                if is_usable {
                    out.push(self.alloc_concrete(Ty::Neg(inner)));
                }
            }
            _ => out.push(local),
        }
    }

    /// `ty` with variables, aliases and import wrappers peeled off, in this
    /// file's storage.
    fn shallow_local(&mut self, ty: TyId) -> Option<TyId> {
        match self.shallow(ty)? {
            Shallow::Local(id) => Some(id),
            Shallow::Imported(owned) => Some(self.intern_output_ty(&owned)),
        }
    }

    /// `Pred(T)` for a lambda `param: body` whose body is exactly a test on
    /// `param`; `None` for any other body.
    pub(crate) fn synthesize_pred(&mut self, body: ExprId, param: NameId) -> Option<TyId> {
        let shape = lang_ast::narrow::predicate_shape(
            self.syntax.module,
            self.syntax.name_res,
            self.syntax.binding_exprs,
            body,
            param,
        )?;
        let asserted = self.shape_ty(&shape)?;

        Some(self.alloc_concrete(Ty::Pred(asserted)))
    }

    /// The type a value has exactly when it passes `shape`. `None` if a
    /// callee in it is not a predicate.
    fn shape_ty(&mut self, shape: &PredShape) -> Option<TyId> {
        match shape {
            PredShape::Test(test) => Some(self.test_ty(test, LitOrigin::Declared)),
            PredShape::Callee(fun) => self.asserted_by_callee(*fun),
            // `isAttrs v && v ? f`: the field test already implies an
            // attrset, and `{ f: β, ... }` alone keeps a usable negation.
            PredShape::And(a, b) if is_attrset_test(a) && is_field_test(b) => self.shape_ty(b),
            PredShape::And(a, b) if is_field_test(a) && is_attrset_test(b) => self.shape_ty(a),
            PredShape::And(a, b) => {
                let (a, b) = (self.shape_ty(a)?, self.shape_ty(b)?);
                Some(self.alloc_concrete(Ty::Inter(a, b)))
            }
            PredShape::Or(a, b) => {
                let (a, b) = (self.shape_ty(a)?, self.shape_ty(b)?);
                Some(self.alloc_concrete(Ty::Union(a, b)))
            }
            PredShape::Not(inner) => {
                let inner = self.shape_ty(inner)?;
                self.negate(inner, 0)
            }
        }
    }

    /// `T` if the callee expression has type `_ -> _ is T`.
    fn asserted_by_callee(&mut self, fun: ExprId) -> Option<TyId> {
        let slot = self.ty_for_expr(fun);
        let callee = match self.is_inferred(slot) {
            true => slot,
            // The condition has not been inferred yet: we are in a
            // let-binding nested in a guarded branch, and SCC groups run
            // before the expression that contains them. Read the callee's
            // type without inferring it, so its expression slot is left for
            // the real walk.
            false => self.peek_callee_ty(fun)?,
        };
        let asserted = self.asserted_by(callee)?;

        // Instantiate. The callee may sit in the body of an already
        // generalized binding (a same-file predicate inlined at this call),
        // or be a generalized type from `peek_callee_ty`. For a callee in
        // the condition itself there is nothing to copy.
        Some(self.extrude(asserted))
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

    /// Whether `ty` is `_ -> _ is T`.
    pub(crate) fn is_predicate(&mut self, ty: TyId) -> bool {
        self.asserted_by(ty).is_some()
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
        match self.syntax.module[fun].clone() {
            Expr::Reference(name) => match self.syntax.name_res.get(fun) {
                Some(&ResolveResult::Definition(def)) => self.poly_type_env.get(def).map(|p| p.ty),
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
                    let Expr::Literal(Literal::String(key)) = &self.syntax.module[*key] else {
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

    /// `¬ty`, pushed down to the atoms by De Morgan. Fails only if `ty`
    /// has no head constructor to negate.
    fn negate(&mut self, ty: TyId, depth: u8) -> Option<TyId> {
        if depth >= MAX_SHALLOW_DEPTH {
            return None;
        }

        let local = self.shallow_local(ty)?;
        match *self.types.concrete_ref(local) {
            Ty::Neg(inner) => Some(inner),
            Ty::Union(a, b) => {
                let not_a = self.negate(a, depth + 1)?;
                let not_b = self.negate(b, depth + 1)?;
                Some(self.alloc_concrete(Ty::Inter(not_a, not_b)))
            }
            Ty::Inter(a, b) => {
                let not_a = self.negate(a, depth + 1)?;
                let not_b = self.negate(b, depth + 1)?;
                Some(self.alloc_concrete(Ty::Union(not_a, not_b)))
            }
            _ => Some(self.alloc_concrete(Ty::Neg(local))),
        }
    }

    /// The field name if `attr` says exactly "has field `f`": open, one
    /// required field, of unconstrained type. Only then is its negation
    /// "lacks `f`"; `¬{ f: int, ... }` also admits a non-int `f`.
    fn sole_untyped_field(&self, attr: &AttrSetTy<TyId>) -> Option<SmolStr> {
        if !attr.open || attr.dyn_ty.is_some() || !attr.optional_fields().is_empty() {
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

fn is_attrset_test(shape: &PredShape) -> bool {
    matches!(shape, PredShape::Test(NarrowPredicate::IsAttrSet))
}

fn is_field_test(shape: &PredShape) -> bool {
    matches!(shape, PredShape::Test(NarrowPredicate::HasField(_)))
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
