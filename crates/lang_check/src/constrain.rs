// ==============================================================================
// Core Subtyping Constraint Function — the heart of SimpleSub
// ==============================================================================
//
// Instead of equality-based unification, we record directional subtyping:
// constrain(sub, sup) means "sub flows into sup" or "sub <: sup".
// When a variable appears on the left, it gains an upper bound.
// When a variable appears on the right, it gains a lower bound.
// This naturally supports union and intersection types.
//
// Bidirectional vs. directional constraints
// ------------------------------------------
// Some call sites use bidirectional constraints (both directions):
//   constrain(a, b); constrain(b, a);   // "a equals b"
// This is used when two types must be identical, e.g.:
// - Linking a name slot to its inferred type (name_slot ≡ inferred_ty)
// - Pattern match bindings (param ≡ destructured attrset)
// - Overload return type pinning (ret ≡ resolved_type)
//
// Other call sites use directional (one-way) constraints:
//   constrain(sub, sup);                // "sub flows into sup"
// This is used for genuine subtyping relationships:
// - Function application: arg <: param (argument is subtype of parameter)
// - If-then-else branches: then_ty <: result, else_ty <: result
// - List concat elements: lhs_elem <: result_elem, rhs_elem <: result_elem
//
// The distinction matters for type variable bounds: bidirectional constraints
// make both variables equivalent (same upper and lower bounds), while
// directional constraints preserve the subtyping relationship and naturally
// produce union/intersection types during canonicalization.

use super::{CheckCtx, InferenceError, LocatedError, Polarity, TyId};

use crate::mapped::MapTy;
use crate::storage::TypeEntry;
use lang_ty::{
    disjoint::{are_shapes_disjoint, ConstructorShape},
    AttrSetTy, Frozen, KeyOp, PrimitiveTy, SNode, Ty,
};
use smallvec::SmallVec;
use smol_str::SmolStr;

/// What union routing counts as ruling a member out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Disjointness {
    /// Any provable disjointness, including missing or extra record fields.
    Full,
    /// Only a shared record field with disjoint types (the union's tag) or
    /// a required field the value lacks. Extra fields and other field
    /// mismatches don't count, so the error is reported against the member
    /// the value was meant for.
    Intended,
}

/// How deep union-routing disjointness follows aliases, unions and bounds.
const MAX_DISJOINT_DEPTH: u8 = 8;

impl CheckCtx<'_> {
    /// Constrain sub <: sup, locating any error at the current expression.
    pub(crate) fn constrain_at(&mut self, sub: TyId, sup: TyId) -> Result<(), LocatedError> {
        self.constrain(sub, sup).map_err(|err| self.locate_err(err))
    }

    /// Constrain a ≡ b (bidirectional: a <: b and b <: a), locating any error
    /// at the current expression.
    ///
    /// Also records the equivalence in storage so that later canonicalization
    /// can collapse `a` and `b` to a single representative in exported
    /// `SNode::TyVar` emissions — otherwise let-bound bridges like
    /// `let r = x; in r` export the param and body slot as distinct free
    /// vars and callers lose cross-file polymorphism.
    pub(crate) fn constrain_equal(&mut self, a: TyId, b: TyId) -> Result<(), LocatedError> {
        self.types.storage.record_equiv(a, b);
        self.constrain_at(a, b)?;
        self.constrain_at(b, a)
    }

    /// Record that `sub <: sup` — `sub` is a subtype of `sup`.
    pub fn constrain(&mut self, sub: TyId, sup: TyId) -> Result<(), InferenceError> {
        // Periodic RSS / cancellation check inside the constraint propagation
        // hotpath. This catches cases where a single infer_expr call triggers
        // a huge constrain() cascade (e.g. structural subtyping on large
        // attrsets). `should_bail()` caches a positive result in `bailed_out`.
        if self.budget.stopped() {
            return Ok(());
        }
        if self.budget.tick(self.types.work()) {
            log::warn!(
                "inference stopped during constrain (after {} operations, {} cache entries, {} type slots)",
                self.budget.ops(),
                self.types.constrain_cache.len(),
                self.types.storage.len(),
            );
            return Ok(());
        }

        // A predicate is a plain bool for subtyping: declared predicates are
        // trusted, never checked. Demoting here also keeps `Pred` out of
        // variable bounds, so it cannot leak into the return type of a
        // lambda whose argument it does not describe (`x: isCommand y`).
        self.bind_pred_var(sub, sup)?;
        let sub = self.demote_pred(sub);
        let sup = self.demote_pred(sup);

        // A string literal expression's type bounds others from below only.
        // Where `constrain_equal` (or an annotation check) makes it an upper
        // bound, it stands for `string`: `"a" < "b"` must not require
        // `"b" <: "a"`.
        let sup = self.demote_value_lit(sup);

        // Reflexivity: identical ids are trivially subtypes.
        if sub == sup {
            return Ok(());
        }
        // ⊥ <: x, x <: ⊤.
        if matches!(self.types.storage.get(sub), TypeEntry::Concrete(Ty::Bottom))
            || matches!(self.types.storage.get(sup), TypeEntry::Concrete(Ty::Top))
        {
            return Ok(());
        }

        // Cycle detection: if we've already processed this (sub, sup) pair, skip.
        if !self.types.constrain_cache.insert((sub, sup)) {
            return Ok(());
        }

        // Guard against stack overflow: constrain() recurses through variable
        // bounds chains and structural children, which can be very deep on
        // complex type graphs.
        let result = lang_ast::stack::with_stack(|| {
            // Check entry discriminants without cloning. We only clone the data
            // we actually need for each case: bounds Vecs for variables (cheap —
            // Vec<TyId> is Vec<u32>), or the full Ty for concrete types.
            let sub_is_var = self.types.is_var(sub);
            let sup_is_var = self.types.is_var(sup);

            match (sub_is_var, sup_is_var) {
                // sub is a variable — record sup as upper bound, propagate to existing lower bounds.
                (true, _) => {
                    // If this variable was pre-allocated for an expression, update
                    // current_expr so that any mismatch discovered during propagation
                    // is attributed to a specific sub-expression rather than a distant
                    // ancestor (e.g. the root lambda).
                    if let Some(expr) = self.expr_for_ty(sub) {
                        self.current_expr = expr;
                    }
                    self.types.storage.add_upper_bound(sub, sup);
                    self.lower_escapes_into(sub, sup);
                    // Clone just the bounds Vec (Vec<TyId> ~ Vec<u32>, cheap)
                    // to release the borrow on storage before recursive calls.
                    let lower_bounds = self
                        .types
                        .storage
                        .get_var(sub)
                        .expect("is_var(sub) was true but get_var(sub) returned None")
                        .lower_bounds
                        .clone();
                    for lb in lower_bounds {
                        self.constrain(lb, sup)?;
                    }
                    Ok(())
                }
                // sup is a variable — record sub as lower bound, propagate to existing upper bounds.
                (_, true) => {
                    if let Some(expr) = self.expr_for_ty(sup) {
                        self.current_expr = expr;
                    }
                    self.types.storage.add_lower_bound(sup, sub);
                    self.lower_escapes_into(sup, sub);
                    let upper_bounds = self
                        .types
                        .storage
                        .get_var(sup)
                        .expect("is_var(sup) was true but get_var(sup) returned None")
                        .upper_bounds
                        .clone();
                    for ub in upper_bounds {
                        self.constrain(sub, ub)?;
                    }
                    Ok(())
                }

                // Both concrete — structural subtyping.
                (false, false) => self.constrain_concrete(sub, sup),
            }
        });

        // Atoms (primitives, literals) are interned, so the same failing
        // atom pair recurs at unrelated sites (`stringLength null` twice):
        // check it again next time. Other failed pairs stay cached: they
        // only recur when linking variables re-walks bounds that already
        // failed, and re-reporting those would hide the new site's error.
        if result.is_err() && self.is_atom(sub) && self.is_atom(sup) {
            self.types.constrain_cache.remove(&(sub, sup));
        }
        if let Err(InferenceError::MissingField { field, .. }) = &result {
            self.diags.missing_fields.insert((sup, field.clone()));
        }
        result
    }

    /// `sub <: t is v` for a variable `v` (`filter :: (a -> a is t) -> …`):
    /// `v` is what `sub` asserts, `⊤` if it asserts nothing. A predicate
    /// with a declared type stays trusted, unchecked.
    fn bind_pred_var(&mut self, sub: TyId, sup: TyId) -> Result<(), InferenceError> {
        let Some(asserted) = self.pred_of(sup) else {
            return Ok(());
        };
        if !self.types.is_var(asserted) {
            return Ok(());
        }

        let fact = match self.pred_of(sub) {
            Some(fact) => fact,
            None => self.types.alloc_concrete(Ty::Top),
        };
        self.constrain(fact, asserted)
    }

    /// `T` if `ty` is `Pred(T)`.
    fn pred_of(&self, ty: TyId) -> Option<TyId> {
        if self.types.is_var(ty) {
            return None;
        }
        match self.types.concrete_ref(ty) {
            Ty::Pred(asserted) => Some(*asserted),
            _ => None,
        }
    }

    /// `bool` if `ty` is a predicate type, `ty` otherwise.
    fn demote_pred(&mut self, ty: TyId) -> TyId {
        if self.types.is_var(ty) || !matches!(self.types.concrete_ref(ty), Ty::Pred(_)) {
            return ty;
        }

        self.alloc_prim(lang_ty::PrimitiveTy::Bool)
    }

    /// `string` if `ty` is the literal type of a string literal expression.
    fn demote_value_lit(&mut self, ty: TyId) -> TyId {
        if !self.types.storage.is_value_lit(ty) {
            return ty;
        }

        self.alloc_prim(PrimitiveTy::String)
    }

    /// Structural subtyping between two concrete types.
    ///
    /// `sub_id`/`sup_id` are the original TyIds from `constrain()` — passed
    /// through so that Inter/Union decomposition reuses them instead of
    /// allocating fresh copies (which would defeat the constrain_cache).
    ///
    /// Matches on borrowed entries; each arm copies out only the TyIds it
    /// needs (or clones only what it must) before making `&mut self` calls.
    /// This is the hottest function in inference — no unconditional clones.
    fn constrain_concrete(&mut self, sub_id: TyId, sup_id: TyId) -> Result<(), InferenceError> {
        if self.wants_nf(sub_id, sup_id) {
            return self.constrain_nf(sub_id, sup_id);
        }

        match (
            self.types.concrete_ref(sub_id),
            self.types.concrete_ref(sup_id),
        ) {
            // Named is transparent — unwrap and constrain the inner type.
            (Ty::Named(_, inner), _) => {
                let inner = *inner;
                self.constrain(inner, sup_id)
            }
            (_, Ty::Named(_, inner)) => {
                let inner = *inner;
                self.constrain(sub_id, inner)
            }

            // ── Frozen imports: materialized lazily, per demanded part ─────
            // `a <: b & c` holds per member.
            (_, Ty::Frozen(frozen)) if frozen_is_intersection(frozen) => {
                let frozen = frozen.clone();
                for member in self.frozen_members(&frozen) {
                    self.constrain(sub_id, member)?;
                }
                Ok(())
            }
            (Ty::Frozen(frozen), Ty::AttrSet(sup_attr)) => {
                let (frozen, sup_attr) = (frozen.clone(), sup_attr.clone());
                self.constrain_frozen_attrset(&frozen, &sup_attr)
            }
            (Ty::AttrSet(sub_attr), Ty::Frozen(frozen)) => {
                let (frozen, sub_attr) = (frozen.clone(), sub_attr.clone());
                self.constrain_attrset_frozen(&sub_attr, &frozen)
            }
            (Ty::Frozen(frozen), Ty::Lambda { param, body }) => {
                let (frozen, param, body) = (frozen.clone(), *param, *body);
                self.constrain_frozen_lambda(&frozen, Side::Sub, param, body)
            }
            (Ty::Lambda { param, body }, Ty::Frozen(frozen)) => {
                let (frozen, param, body) = (frozen.clone(), *param, *body);
                self.constrain_frozen_lambda(&frozen, Side::Sup, param, body)
            }
            // Between imports, `sup`'s fields stay frozen too.
            (Ty::Frozen(frozen), Ty::Frozen(sup)) if frozen_is_attrset(sup) => {
                let (frozen, sup) = (frozen.clone(), sup.clone());
                let sup_attr = self.frozen_attrset(&sup);
                self.constrain_frozen_attrset(&frozen, &sup_attr)
            }
            // One level unfolded, e.g. into `x.a or d`'s `{ a?: β, ... } ∨ ¬{ ... }`.
            (Ty::Frozen(frozen), _) if frozen_is_attrset(frozen) => {
                let frozen = frozen.clone();
                let attr = self.frozen_attrset(&frozen);
                let record = self.alloc_concrete(Ty::AttrSet(attr));
                self.constrain(record, sup_id)
            }
            (Ty::Frozen(frozen), _) => {
                let frozen = frozen.clone();
                let materialized = self.materialize(&frozen);
                self.constrain(materialized, sup_id)
            }
            (_, Ty::Frozen(frozen)) => {
                let frozen = frozen.clone();
                let materialized = self.materialize(&frozen);
                self.constrain(sub_id, materialized)
            }

            // Lambda: contravariant in param, covariant in body.
            (
                Ty::Lambda {
                    param: p1,
                    body: b1,
                },
                Ty::Lambda {
                    param: p2,
                    body: b2,
                },
            ) => {
                let (p1, b1, p2, b2) = (*p1, *b1, *p2, *b2);
                self.constrain(p2, p1)?; // contravariant
                self.constrain(b1, b2)?; // covariant
                Ok(())
            }

            // List: covariant in element type.
            //
            // Covariance is sound here because Nix is a pure language — lists
            // are immutable values. In a language with mutable list operations
            // (e.g. `list[0] = x`), covariance would be unsound: you could
            // alias a `List<Cat>` as `List<Animal>`, then write a `Dog` into
            // it through the `Animal` reference, violating the `Cat` invariant.
            // Nix has no such mutation, so `[Cat] <: [Animal]` is safe.
            (Ty::List(e1), Ty::List(e2)) => {
                let (e1, e2) = (*e1, *e2);
                self.constrain(e1, e2)
            }

            // AttrSet: width subtyping — sub must have all fields that sup requires.
            (Ty::AttrSet(_), Ty::AttrSet(_)) => self.constrain_attrsets(sub_id, sup_id),

            // Identical primitives are subtypes of each other.
            (Ty::Primitive(p1), Ty::Primitive(p2)) if p1 == p2 => Ok(()),
            // Primitive subtyping: Int <: Number, Float <: Number.
            (Ty::Primitive(p1), Ty::Primitive(p2)) if p1.is_subtype_of(p2) => Ok(()),

            // Literal strings: `"a" <: "a"` and `"a" <: string`.
            (Ty::StrLit(a), Ty::StrLit(b)) if a == b => Ok(()),
            (Ty::StrLit(_), Ty::Primitive(PrimitiveTy::String)) => Ok(()),

            // ── Intersection / Union rules (MLstruct-style) ─────────────────
            //
            // The rest (`∧` on the left, `∨` on the right, `¬`) go through
            // normal forms above.

            // Intersection on RHS: V <: A ∧ B → V <: A and V <: B
            // Always decomposable regardless of what the sub-type is.
            (_, Ty::Inter(a, b)) => {
                let (a, b) = (*a, *b);
                // Reuse original sub_id — don't allocate a fresh copy.
                self.constrain(sub_id, a)?;
                self.constrain(sub_id, b)
            }

            // Union on LHS: A ∨ B <: V → A <: V and B <: V
            // Always decomposable regardless of what the super-type is.
            (Ty::Union(a, b), _) => {
                let (a, b) = (*a, *b);
                self.constrain(a, sup_id)?;
                self.constrain(b, sup_id)
            }

            // ── Key operators ───────────────────────────────────────────────
            //
            // Same placement as Map below: after set-op decomposition.
            (Ty::KeyOp(op), sup) => {
                let (op, sup) = (op.clone(), sup.clone());
                self.constrain_key_op_sub(&op, sup_id, &sup)
            }
            (sub, Ty::KeyOp(op)) => {
                let (sub, op) = (sub.clone(), op.clone());
                self.constrain_key_op_sup(&sub, sub_id, &op)
            }

            // ── Mapped types ────────────────────────────────────────────────
            //
            // After set-op decomposition: a Map sub meets a record, Map or
            // constructor; a Map sup meets anything but a set operation.
            (Ty::Map { src, mapper, mods }, sup) => {
                let map = MapTy::new(*src, *mapper, *mods);
                let sup = sup.clone();
                self.constrain_map_sub(sub_id, map, sup_id, &sup)
            }
            (sub, Ty::Map { src, mapper, mods }) => {
                let map = MapTy::new(*src, *mapper, *mods);
                let sub = sub.clone();
                self.constrain_map_sup(&sub, sub_id, map)
            }

            // ── __functor calling convention ──────────────────────────────
            //
            // In Nix, `{ __functor = self: x: body; ... }` can be called as
            // a function. When an AttrSet with a `__functor` field flows into
            // a Lambda constraint, we extract the functor and constrain it as
            // `self -> (param -> body)` where `self` is the attrset itself.
            (Ty::AttrSet(attr), Ty::Lambda { param, body })
                if attr.fields.contains_key("__functor") =>
            {
                let functor_ty = attr.fields["__functor"];
                let (param, body) = (*param, *body);
                // __functor has type `self -> arg -> result` in Nix.
                // Constrain: functor_ty <: (sub_id -> Lambda { param, body })
                let inner_lambda = self.alloc_concrete(Ty::Lambda { param, body });
                let expected_functor = self.alloc_concrete(Ty::Lambda {
                    param: sub_id,
                    body: inner_lambda,
                });
                self.constrain(functor_ty, expected_functor)
            }

            // Type mismatch.
            (sub, sup) => Err(InferenceError::TypeMismatch(Box::new((
                sub.clone(),
                sup.clone(),
            )))),
        }
    }

    /// An interned leaf type: a primitive or a literal string.
    fn is_atom(&self, ty: TyId) -> bool {
        matches!(
            self.types.storage.get(ty),
            TypeEntry::Concrete(Ty::Primitive(_) | Ty::StrLit(_))
        )
    }

    /// Follow `Named` wrappers to the aliased type.
    fn unwrap_named(&self, mut ty: TyId) -> TyId {
        while let TypeEntry::Concrete(Ty::Named(_, inner)) = self.types.storage.get(ty) {
            ty = *inner;
        }
        ty
    }

    /// Whether concrete `sub` provably can't be a value of union member
    /// `member`. Sees through aliases and nested unions, and treats records
    /// as disjoint when a shared field's types are (`type: "bool"` vs
    /// `type?: "string"`), so discriminated unions route by their tag.
    pub(crate) fn is_disjoint_from_member(
        &self,
        sub: &Ty<TyId>,
        member: TyId,
        mode: Disjointness,
        depth: u8,
    ) -> bool {
        if depth > MAX_DISJOINT_DEPTH {
            return false;
        }

        let member = self.unwrap_named(member);
        let TypeEntry::Concrete(member_ty) = self.types.storage.get(member) else {
            return false;
        };

        match member_ty {
            Ty::Union(x, y) => {
                self.is_disjoint_from_member(sub, *x, mode, depth + 1)
                    && self.is_disjoint_from_member(sub, *y, mode, depth + 1)
            }
            // A record is never a `~{ ... }` (the `or` select's non-attrset side).
            Ty::Neg(inner) => is_record_like(sub) && self.is_any_attrset(*inner),
            Ty::AttrSet(sup_attr) => {
                if mode == Disjointness::Full && are_types_disjoint(sub, member_ty) {
                    return true;
                }

                let Ty::AttrSet(sub_attr) = sub else {
                    return false;
                };

                let lacks_required = !sub_attr.open
                    && sub_attr.dyn_ty.is_none()
                    && sup_attr.fields.keys().any(|key| {
                        !sub_attr.fields.contains_key(key) && !sup_attr.is_optional(key)
                    });
                if lacks_required {
                    return true;
                }

                sub_attr.fields.iter().any(|(key, &sub_field)| {
                    let Some(&sup_field) = sup_attr.fields.get(key) else {
                        return false;
                    };

                    let counts = mode == Disjointness::Full || self.is_tag(sup_field);
                    counts && self.are_fields_disjoint(sub_field, sup_field)
                })
            }
            _ => are_types_disjoint(sub, member_ty),
        }
    }

    /// `{ ... }`: every attrset.
    fn is_any_attrset(&self, ty: TyId) -> bool {
        matches!(
            self.types.storage.get(self.unwrap_named(ty)),
            TypeEntry::Concrete(Ty::AttrSet(attr))
                if attr.open && attr.fields.is_empty() && attr.dyn_ty.is_none()
        )
    }

    /// Whether a record field's type is a tag: literal strings only.
    fn is_tag(&self, field: TyId) -> bool {
        self.disjoint_atoms(field, Polarity::Negative, 0)
            .is_some_and(|atoms| {
                atoms
                    .iter()
                    .all(|&atom| matches!(self.types.concrete_ref(atom), Ty::StrLit(_)))
            })
    }

    /// Whether every concrete type a sub field can hold is disjoint from
    /// every member of the sup field's type. Unknown (unbounded) types are
    /// never disjoint.
    fn are_fields_disjoint(&self, sub_field: TyId, sup_field: TyId) -> bool {
        let (Some(sub_atoms), Some(sup_atoms)) = (
            self.disjoint_atoms(sub_field, Polarity::Positive, 0),
            self.disjoint_atoms(sup_field, Polarity::Negative, 0),
        ) else {
            return false;
        };

        sub_atoms.iter().all(|&sub_atom| {
            sup_atoms.iter().all(|&sup_atom| {
                are_types_disjoint(
                    self.types.concrete_ref(sub_atom),
                    self.types.concrete_ref(sup_atom),
                )
            })
        })
    }

    /// The concrete non-union types `ty` stands for: through aliases and
    /// unions, and for a sub-side variable its concrete lower bounds. `None`
    /// when unknown.
    fn disjoint_atoms(&self, ty: TyId, polarity: Polarity, depth: u8) -> Option<Vec<TyId>> {
        if depth > MAX_DISJOINT_DEPTH {
            return None;
        }

        let ty = self.unwrap_named(ty);
        match self.types.storage.get(ty) {
            TypeEntry::Concrete(Ty::Union(x, y)) => {
                let mut atoms = self.disjoint_atoms(*x, polarity, depth + 1)?;
                atoms.extend(self.disjoint_atoms(*y, polarity, depth + 1)?);
                Some(atoms)
            }
            TypeEntry::Concrete(_) => Some(vec![ty]),
            TypeEntry::Variable(var) if polarity == Polarity::Positive => {
                if var.lower_bounds.is_empty() {
                    return None;
                }

                let mut atoms = Vec::new();
                for &lower in &var.lower_bounds {
                    atoms.extend(self.disjoint_atoms(lower, polarity, depth + 1)?);
                }
                Some(atoms)
            }
            TypeEntry::Variable(_) => None,
        }
    }

    /// Width subtyping for attribute sets: the sub-type must have every field the super-type has,
    /// and each field must be a subtype. The sub-type can have extra fields (width subtyping).
    ///
    /// Takes TyIds and collects the field constraint pairs up front so the
    /// attrset BTreeMaps are never cloned (this is the hottest structural arm).
    fn constrain_attrsets(&mut self, sub_id: TyId, sup_id: TyId) -> Result<(), InferenceError> {
        let (Ty::AttrSet(sub_attr), Ty::AttrSet(sup_attr)) = (
            self.types.concrete_ref(sub_id),
            self.types.concrete_ref(sup_id),
        ) else {
            unreachable!("constrain_attrsets called on non-attrset ids")
        };

        let mut pairs: SmallVec<[(TyId, TyId); 8]> = SmallVec::new();
        for (key, &sup_field) in &sup_attr.fields {
            match sub_attr.fields.get(key) {
                // A closed sub that may omit the field, as a missing one.
                Some(_)
                    if sub_attr.is_optional(key)
                        && !sub_attr.open
                        && sub_attr.dyn_ty.is_none()
                        && !sup_attr.is_optional(key) =>
                {
                    return Err(InferenceError::MissingField {
                        field: key.clone(),
                        available: sub_attr
                            .fields
                            .keys()
                            .filter(|k| *k != key)
                            .cloned()
                            .collect(),
                    });
                }
                Some(&sub_field) => pairs.push((sub_field, sup_field)),
                None => {
                    // The argument may omit the field: a pattern default
                    // then takes its place.
                    if let Some(&default) = sup_attr.default_of(key) {
                        if !self.defaults.failed.contains(&default) {
                            pairs.push((default, sup_field));
                        }
                    }
                    // If the sub has a dyn_ty, use it to satisfy the missing
                    // named field: dyn_ty represents the type of any field not
                    // explicitly listed, so sub.dyn_ty <: sup_field must hold.
                    if let Some(sub_dyn) = sub_attr.dyn_ty {
                        pairs.push((sub_dyn, sup_field));
                    } else if !sub_attr.open && !sup_attr.is_optional(key) {
                        // Skip the error if the field is optional in the supertype
                        // (it has a default value in the lambda pattern).
                        return Err(InferenceError::MissingField {
                            field: key.clone(),
                            available: sub_attr.fields.keys().cloned().collect(),
                        });
                    }
                    // Open attrsets intentionally pass here: the unknown "rest"
                    // portion may contain the required field. This is sound for
                    // pattern-match destructuring (`{ x, ... }: x`) where extra
                    // fields are expected.
                    //
                    // PendingHasField constraints (emitted at Select sites in
                    // infer_expr.rs) provide a second-chance check: after merges
                    // and overloads resolve, resolve_pending re-validates field
                    // presence on any attrset that became concrete or closed.
                }
            }
        }

        // A closed sup without a dyn field accepts no other fields: Nix rejects
        // `({ a }: a) { a = 1; b = 2; }` with "unexpected argument". Only the
        // sub's named fields are known to exist, so its open rest and dyn
        // fields can't be rejected.
        if !sup_attr.open && sup_attr.dyn_ty.is_none() {
            if let Some(extra) = sub_attr
                .fields
                .keys()
                .find(|key| !sup_attr.fields.contains_key(*key))
            {
                return Err(InferenceError::UnexpectedField {
                    field: extra.clone(),
                    expected: sup_attr.fields.keys().cloned().collect(),
                });
            }
        }

        // Propagate dyn_ty constraints: if both attrsets have a dynamic field
        // type, the sub's dyn_ty must be a subtype of the sup's dyn_ty.
        if let (Some(sub_dyn), Some(sup_dyn)) = (sub_attr.dyn_ty, sup_attr.dyn_ty) {
            pairs.push((sub_dyn, sup_dyn));
        }

        // Sub fields the sup doesn't name fall under the sup's dyn_ty.
        if let Some(sup_dyn) = sup_attr
            .dyn_ty
            .filter(|_| listed_bound_dyn(sub_attr, sup_attr))
        {
            for (key, &sub_field) in &sub_attr.fields {
                if !sup_attr.fields.contains_key(key) {
                    pairs.push((sub_field, sup_dyn));
                }
            }
        }

        for (sub_field, sup_field) in pairs {
            self.constrain(sub_field, sup_field)?;
        }
        Ok(())
    }

    /// `Frozen <: AttrSet`: materializes only the fields `sup` constrains.
    /// Same rules as `constrain_attrsets`.
    fn constrain_frozen_attrset(
        &mut self,
        frozen: &Frozen,
        sup: &AttrSetTy<TyId>,
    ) -> Result<(), InferenceError> {
        let arena = frozen.ty.arena().clone();
        let SNode::AttrSet(sub) = arena.get(arena.unwrap_named(frozen.ty.node)) else {
            let materialized = self.materialize(frozen);
            let sup_id = self.alloc_concrete(Ty::AttrSet(sup.clone()));
            return self.constrain(materialized, sup_id);
        };
        let closed = !sub.open && sub.dyn_ty.is_none();

        for (key, &sup_field) in &sup.fields {
            if let Some(&sub_field) = sub.fields.get(key) {
                if sub.is_optional(key) && closed && !sup.is_optional(key) {
                    return Err(missing_field(key, sub.fields.keys()));
                }
                let sub_field = self.frozen_part(frozen, sub_field);
                self.constrain(sub_field, sup_field)?;
                continue;
            }

            if let Some(&default) = sup.default_of(key) {
                if !self.defaults.failed.contains(&default) {
                    self.constrain(default, sup_field)?;
                }
            }
            if let Some(sub_dyn) = sub.dyn_ty {
                let sub_dyn = self.frozen_part(frozen, sub_dyn);
                self.constrain(sub_dyn, sup_field)?;
            } else if !sub.open && !sup.is_optional(key) {
                return Err(missing_field(key, sub.fields.keys()));
            }
        }

        if !sup.open && sup.dyn_ty.is_none() {
            if let Some(extra) = sub.fields.keys().find(|key| !sup.fields.contains_key(*key)) {
                return Err(unexpected_field(extra, sup.fields.keys()));
            }
        }

        if let (Some(sub_dyn), Some(sup_dyn)) = (sub.dyn_ty, sup.dyn_ty) {
            let sub_dyn = self.frozen_part(frozen, sub_dyn);
            self.constrain(sub_dyn, sup_dyn)?;
        }

        let Some(sup_dyn) = sup.dyn_ty.filter(|_| listed_bound_dyn(sub, sup)) else {
            return Ok(());
        };
        for (key, &sub_field) in &sub.fields {
            if sup.fields.contains_key(key) {
                continue;
            }
            let sub_field = self.frozen_part(frozen, sub_field);
            self.constrain(sub_field, sup_dyn)?;
        }
        Ok(())
    }

    /// The members of `frozen`'s intersection, each frozen.
    fn frozen_members(&mut self, frozen: &Frozen) -> Vec<TyId> {
        let arena = frozen.ty.arena().clone();
        let SNode::Intersection(members) = &arena[arena.unwrap_named(frozen.ty.node)] else {
            unreachable!("checked by `frozen_is_intersection`");
        };
        members
            .iter()
            .map(|&member| self.frozen_part(frozen, member))
            .collect()
    }

    /// `frozen`'s record, its fields frozen parts of the same instance.
    fn frozen_attrset(&mut self, frozen: &Frozen) -> AttrSetTy<TyId> {
        let arena = frozen.ty.arena().clone();
        let SNode::AttrSet(attr) = &arena[arena.unwrap_named(frozen.ty.node)] else {
            unreachable!("checked by `frozen_is_attrset`");
        };
        attr.map(|field| self.frozen_part(frozen, field))
    }

    /// `AttrSet <: Frozen`: same rules as `constrain_attrsets`, materializing
    /// only the fields `sub` has.
    fn constrain_attrset_frozen(
        &mut self,
        sub: &AttrSetTy<TyId>,
        frozen: &Frozen,
    ) -> Result<(), InferenceError> {
        let arena = frozen.ty.arena().clone();
        let SNode::AttrSet(sup) = arena.get(arena.unwrap_named(frozen.ty.node)) else {
            let materialized = self.materialize(frozen);
            let sub_id = self.alloc_concrete(Ty::AttrSet(sub.clone()));
            return self.constrain(sub_id, materialized);
        };
        let sub_closed = !sub.open && sub.dyn_ty.is_none();

        for (key, &sup_field) in &sup.fields {
            if let Some(&sub_field) = sub.fields.get(key) {
                if sub.is_optional(key) && sub_closed && !sup.is_optional(key) {
                    return Err(missing_field(key, sub.fields.keys()));
                }
                let sup_field = self.frozen_part(frozen, sup_field);
                self.constrain(sub_field, sup_field)?;
                continue;
            }

            // The argument may omit the field: the default takes its place.
            if let Some(&default) = sup.default_of(key) {
                let default = self.frozen_part(frozen, default);
                let sup_field = self.frozen_part(frozen, sup_field);
                self.constrain(default, sup_field)?;
            }
            if let Some(sub_dyn) = sub.dyn_ty {
                let sup_field = self.frozen_part(frozen, sup_field);
                self.constrain(sub_dyn, sup_field)?;
            } else if !sub.open && !sup.is_optional(key) {
                return Err(missing_field(key, sub.fields.keys()));
            }
        }

        if !sup.open && sup.dyn_ty.is_none() {
            if let Some(extra) = sub.fields.keys().find(|key| !sup.fields.contains_key(*key)) {
                return Err(unexpected_field(extra, sup.fields.keys()));
            }
        }

        let Some(sup_dyn) = sup.dyn_ty else {
            return Ok(());
        };
        let sup_dyn = self.frozen_part(frozen, sup_dyn);
        if let Some(sub_dyn) = sub.dyn_ty {
            self.constrain(sub_dyn, sup_dyn)?;
        }
        if !listed_bound_dyn(sub, sup) {
            return Ok(());
        }
        for (key, &sub_field) in &sub.fields {
            if !sup.fields.contains_key(key) {
                self.constrain(sub_field, sup_dyn)?;
            }
        }
        Ok(())
    }

    /// `Frozen <: param -> body` (`side` is `Sub`) or `param -> body <:
    /// Frozen`: param and body as parts of the same instance.
    fn constrain_frozen_lambda(
        &mut self,
        frozen: &Frozen,
        side: Side,
        param: TyId,
        body: TyId,
    ) -> Result<(), InferenceError> {
        let arena = frozen.ty.arena().clone();
        let SNode::Lambda {
            param: frozen_param,
            body: frozen_body,
        } = *arena.get(arena.unwrap_named(frozen.ty.node))
        else {
            let materialized = self.materialize(frozen);
            let lambda = self.alloc_concrete(Ty::Lambda { param, body });
            return match side {
                Side::Sub => self.constrain(materialized, lambda),
                Side::Sup => self.constrain(lambda, materialized),
            };
        };

        let frozen_param = self.frozen_part(frozen, frozen_param);
        let frozen_body = self.frozen_part(frozen, frozen_body);
        match side {
            Side::Sub => {
                self.constrain(param, frozen_param)?;
                self.constrain(frozen_body, body)
            }
            Side::Sup => {
                self.constrain(frozen_param, param)?;
                self.constrain(body, frozen_body)
            }
        }
    }
}

/// Whether `frozen` is, under aliases, an intersection.
fn frozen_is_intersection(frozen: &Frozen) -> bool {
    let arena = &frozen.ty.arena();
    matches!(
        arena[arena.unwrap_named(frozen.ty.node)],
        SNode::Intersection(_)
    )
}

/// Whether `frozen` is, under aliases, a record.
fn frozen_is_attrset(frozen: &Frozen) -> bool {
    let arena = &frozen.ty.arena();
    matches!(arena[arena.unwrap_named(frozen.ty.node)], SNode::AttrSet(_))
}

/// Which side of `<:` a frozen import is on.
#[derive(Debug, Clone, Copy)]
enum Side {
    Sub,
    Sup,
}

/// `field` is missing; `available` are the record's fields, the field itself
/// (present but optional) left out.
/// Whether `sub`'s fields that `sup` doesn't name bound `sup`'s dyn field.
/// Not when `sup` is `{ _: d, ... }`, any field (what a dynamic select or
/// `attrValues` reads), and `sub` is open: its unlisted fields are unknown,
/// so the listed ones don't say what any field is.
fn listed_bound_dyn<A, B>(sub: &AttrSetTy<A>, sup: &AttrSetTy<B>) -> bool {
    let any_field = sup.open && sup.fields.is_empty();
    !(any_field && sub.open)
}

fn missing_field<'a>(
    field: &SmolStr,
    available: impl Iterator<Item = &'a SmolStr>,
) -> InferenceError {
    InferenceError::MissingField {
        field: field.clone(),
        available: available.filter(|name| *name != field).cloned().collect(),
    }
}

fn unexpected_field<'a>(
    field: &SmolStr,
    expected: impl Iterator<Item = &'a SmolStr>,
) -> InferenceError {
    InferenceError::UnexpectedField {
        field: field.clone(),
        expected: expected.cloned().collect(),
    }
}

/// A record, a Map or a key operator producing a record.
fn is_record_like(ty: &Ty<TyId>) -> bool {
    match ty {
        Ty::AttrSet(_) | Ty::Map { .. } => true,
        Ty::KeyOp(op) => op.is_record(),
        _ => false,
    }
}

/// Check whether two concrete types are provably disjoint (their intersection
/// is uninhabited). Delegates to the shared `are_shapes_disjoint` logic in
/// `lang_ty::disjoint`.
///
/// See `lang_ty::disjoint::are_shapes_disjoint` for the full disjointness rules.
fn are_types_disjoint(a: &Ty<TyId>, b: &Ty<TyId>) -> bool {
    // Named is transparent, but we can't dereference TyId here (no storage
    // access), so Named conservatively falls through to Opaque below. This is
    // sound but could be refined if needed.

    // Collect field keys as sorted slices — avoids building a throwaway
    // BTreeMap<SmolStr, ()> just to check key membership.
    let a_keys: SmallVec<[SmolStr; 8]>;
    let b_keys: SmallVec<[SmolStr; 8]>;

    // A Map is a record whose keys are not known here.
    let no_optional = std::collections::BTreeSet::new();
    let map_shape = || ConstructorShape::AttrSet {
        field_keys: &[],
        open: true,
        optional: &no_optional,
    };

    let a_shape = match a {
        Ty::Primitive(p) => ConstructorShape::Primitive(*p),
        Ty::StrLit(text) => ConstructorShape::StrLit(text),
        Ty::KeyOp(KeyOp::Keys(_)) => ConstructorShape::Primitive(PrimitiveTy::String),
        ty if is_record_like(ty) && !matches!(ty, Ty::AttrSet(_)) => map_shape(),
        Ty::AttrSet(attr) => {
            a_keys = attr.fields.keys().cloned().collect();
            ConstructorShape::AttrSet {
                field_keys: &a_keys,
                open: attr.open || attr.dyn_ty.is_some(),
                optional: attr.optional_fields(),
            }
        }
        Ty::List(_) => ConstructorShape::List,
        Ty::Lambda { .. } => ConstructorShape::Lambda,
        // Named falls through to Opaque — conservative (never claims disjoint).
        _ => ConstructorShape::Opaque,
    };

    let b_shape = match b {
        Ty::Primitive(p) => ConstructorShape::Primitive(*p),
        Ty::StrLit(text) => ConstructorShape::StrLit(text),
        Ty::KeyOp(KeyOp::Keys(_)) => ConstructorShape::Primitive(PrimitiveTy::String),
        ty if is_record_like(ty) && !matches!(ty, Ty::AttrSet(_)) => map_shape(),
        Ty::AttrSet(attr) => {
            b_keys = attr.fields.keys().cloned().collect();
            ConstructorShape::AttrSet {
                field_keys: &b_keys,
                open: attr.open || attr.dyn_ty.is_some(),
                optional: attr.optional_fields(),
            }
        }
        Ty::List(_) => ConstructorShape::List,
        Ty::Lambda { .. } => ConstructorShape::Lambda,
        _ => ConstructorShape::Opaque,
    };

    are_shapes_disjoint(&a_shape, &b_shape)
}
