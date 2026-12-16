//! Normal-form solving (docs/internal/bas-solver-design.md, "Solving `S <: T`"):
//! a concrete constraint with a set operation at the top holds iff every
//! conjunct of `nf(S) ∧ ¬nf(T)` is empty.

use std::collections::BTreeSet;

use lang_ty::Ty;
use smol_str::SmolStr;

use crate::constrain::Disjointness;
use crate::nf::{Comp, Conj, Ext, Fun, Ground, Nf, Presence, Rec, Rest, SetOp, Strs};
use crate::storage::TypeEntry;
use crate::type_table::LitOrigin;
use crate::{CheckCtx, InferenceError, TyId};

/// The head of an opaque conjunct member.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OpaqueHead {
    /// `Map`, `Pick`, `Omit`, `Record`.
    Record,
    /// `Keys`: strings.
    Keys,
    /// A cycle compaction left without a structural guard.
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sign {
    Pos,
    Neg,
}

type Solved = Result<(), InferenceError>;

impl CheckCtx<'_> {
    /// Whether `sub <: sup` (both concrete) goes through normal forms: a set
    /// operation at the top that the structural rules don't split exactly.
    pub(crate) fn wants_nf(&self, sub: TyId, sup: TyId) -> bool {
        let (sub, sup) = (self.types.concrete_ref(sub), self.types.concrete_ref(sup));
        let split_first = matches!(sub, Ty::Union(..) | Ty::Named(..) | Ty::Frozen(_))
            || matches!(sup, Ty::Inter(..) | Ty::Named(..) | Ty::Frozen(_));
        let set_op = matches!(sub, Ty::Inter(..) | Ty::Neg(_) | Ty::Top)
            || matches!(sup, Ty::Union(..) | Ty::Neg(_) | Ty::Bottom);
        set_op && !split_first
    }

    /// `sub <: sup` by normal forms.
    pub(crate) fn constrain_nf(&mut self, sub: TyId, sup: TyId) -> Solved {
        if let Some(member) = self.only_fitting_record(sub, sup) {
            return self.constrain(sub, member);
        }

        let s = self.types.nf(sub);
        let t = self.types.nf(sup);
        let not_t = t.negate(&mut self.types);
        let c = s.inter(&mut self.types, &not_t);
        self.solve_nf(&s, &t, &c, sub, sup)
    }

    fn solve_nf(&mut self, s: &Nf, t: &Nf, c: &Nf, sub: TyId, sup: TyId) -> Solved {
        if self.narrowed_away(s, t) {
            return Err(self.mismatch(sub, sup));
        }
        for conj in &c.conjs {
            self.solve_conj(conj, t, sub, sup)?;
        }
        Ok(())
    }

    /// The one member of union `sup` a record `sub` can belong to, when every
    /// other is provably disjoint from it. Then `sub <: sup` is exactly
    /// `sub <: member`, and checking that keeps the flow into the member's
    /// variables, which the merged record union loses
    /// (`{ a: ⊤, ... } ∨ { b: γ, ... }` merges to `{ ... }`).
    fn only_fitting_record(&mut self, sub: TyId, sup: TyId) -> Option<TyId> {
        let sub_ty = self.types.concrete_ref(sub);
        if !matches!(sub_ty, Ty::AttrSet(_))
            || !matches!(self.types.concrete_ref(sup), Ty::Union(..))
        {
            return None;
        }
        let sub_ty = sub_ty.clone();

        let mut fit = None;
        for member in self.types.flatten(&[sup], SetOp::Union) {
            let member = self.types.peel(member);
            let fits = match self.types.storage.get(member) {
                TypeEntry::Concrete(Ty::AttrSet(_)) => {
                    !self.is_disjoint_from_member(&sub_ty, member, Disjointness::Full, 0)
                }
                TypeEntry::Concrete(Ty::Neg(inner)) => {
                    let inner = *inner;
                    !self.within(sub, inner)
                }
                TypeEntry::Concrete(
                    Ty::Primitive(_)
                    | Ty::StrLit(_)
                    | Ty::Pred(_)
                    | Ty::List(_)
                    | Ty::Lambda { .. }
                    | Ty::Bottom,
                ) => false,
                _ => return None,
            };
            if !fits {
                continue;
            }
            let record = matches!(
                self.types.storage.get(member),
                TypeEntry::Concrete(Ty::AttrSet(_))
            );
            if fit.is_some() || !record {
                return None;
            }
            fit = Some(member);
        }
        fit
    }

    /// `sub <: sup` by the algebra alone.
    fn within(&mut self, sub: TyId, sup: TyId) -> bool {
        let s = self.types.nf(sub);
        let t = self.types.nf(sup);
        let not_t = t.negate(&mut self.types);
        s.inter(&mut self.types, &not_t).is_bot()
    }

    /// A narrowed `α ∧ G <: T` with `G` disjoint from a variable-free `T`.
    /// It holds only if `α ∧ G` is empty, which says the branch is dead; an
    /// error is more useful (`if isInt x then stringLength x`).
    fn narrowed_away(&mut self, s: &Nf, t: &Nf) -> bool {
        let t_has_vars = t
            .conjs
            .iter()
            .any(|conj| !conj.pos.is_empty() || !conj.neg.is_empty());
        if t_has_vars {
            return false;
        }

        for conj in &s.conjs {
            if conj.pos.is_empty() || conj.ground.is_full() {
                continue;
            }
            let ground = Nf::of_ground(conj.ground.clone());
            if ground.inter(&mut self.types, t).is_bot() {
                return true;
            }
        }
        false
    }

    /// The variable to isolate: highest level, then highest id.
    fn pick_var(&self, conj: &Conj) -> Option<(TyId, Sign)> {
        let pos = conj.pos.iter().map(|&id| (id, Sign::Pos));
        let neg = conj.neg.iter().map(|&id| (id, Sign::Neg));
        pos.chain(neg)
            .filter_map(|(id, sign)| {
                let var = self.types.storage.get_var(id)?;
                Some(((var.level, id), sign))
            })
            .max_by_key(|(key, _)| *key)
            .map(|((_, id), sign)| (id, sign))
    }

    fn solve_conj(&mut self, conj: &Conj, t: &Nf, sub: TyId, sup: TyId) -> Solved {
        if let Some((var, sign)) = self.pick_var(conj) {
            return self.isolate(conj, var, sign, sub, sup);
        }
        if conj.pos.is_empty() && conj.neg.is_empty() {
            return self.ground_empty(&conj.ground, t, sub, sup);
        }
        self.opaque_empty(conj, sub, sup)
    }

    /// Move member `id` of `conj` across `<:`. The other side is `sub` or
    /// `sup` itself when it has the same normal form: rebuilding it would
    /// lose what normal forms don't keep (a literal's origin, ids).
    fn isolate(&mut self, conj: &Conj, id: TyId, sign: Sign, sub: TyId, sup: TyId) -> Solved {
        let mut rest = conj.clone();
        match sign {
            Sign::Pos => rest.pos.remove(&id),
            Sign::Neg => rest.neg.remove(&id),
        };
        let rest = Nf { conjs: vec![rest] };
        match sign {
            // α ∧ R <: ⊥ ⟺ α <: ¬R
            Sign::Pos => {
                let upper = rest.negate(&mut self.types);
                let upper = self.same_or_ty(upper, sup);
                self.constrain(id, upper)
            }
            // ¬α ∧ R <: ⊥ ⟺ R <: α
            Sign::Neg => {
                let lower = self.same_or_ty(rest, sub);
                self.constrain(lower, id)
            }
        }
    }

    /// `side` if its normal form is `nf`, else `nf` as a type.
    fn same_or_ty(&mut self, nf: Nf, side: TyId) -> TyId {
        if *self.types.nf(side) == nf {
            return side;
        }
        self.types.nf_ty(&nf)
    }

    /// A variable-free conjunct with opaque members is empty. A frozen
    /// import is isolated like a variable: the structural rules materialize
    /// it. A `Map` or key operator meets the conjunct's part of its head
    /// through its own rules.
    fn opaque_empty(&mut self, conj: &Conj, sub: TyId, sup: TyId) -> Solved {
        let pos = conj.pos.iter().map(|&id| (id, Sign::Pos));
        let neg = conj.neg.iter().map(|&id| (id, Sign::Neg));
        let members: Vec<(TyId, Sign)> = pos.chain(neg).collect();

        let frozen = members
            .iter()
            .find(|(id, _)| matches!(self.types.concrete_ref(*id), Ty::Frozen(_)));
        if let Some(&(id, sign)) = frozen {
            return self.isolate(conj, id, sign, sub, sup);
        }

        // Approximation: opaque types are not related to each other.
        let [(id, sign)] = members[..] else {
            return Ok(());
        };

        let ground = &conj.ground;
        let other_heads = !ground.lists.is_empty() || !ground.funs.is_empty();
        match (self.opaque_head(id), sign) {
            (OpaqueHead::Record, Sign::Pos) => self.opaque_into_recs(id, ground, sub, sup),
            (OpaqueHead::Record, Sign::Neg) => {
                if other_heads || !ground.atoms.is_empty() {
                    return Err(self.mismatch(sub, sup));
                }
                for part in &ground.recs.parts {
                    let rec = match &part.pos {
                        Some(rec) => self.types.rec_ty(rec),
                        None => self.alloc_empty_open_attrset(),
                    };
                    self.constrain(rec, id)?;
                }
                Ok(())
            }
            (OpaqueHead::Keys, Sign::Pos) => match &ground.atoms.strs {
                // Keys within the listed literals.
                Strs::Except(lits) => {
                    let lits = lits.clone();
                    self.keys_within(id, &lits)
                }
                // Approximation: keys avoiding some literals.
                Strs::Only(_) => Ok(()),
            },
            (OpaqueHead::Keys, Sign::Neg) => {
                if other_heads || !ground.recs.is_empty() || ground.atoms.prims != 0 {
                    return Err(self.mismatch(sub, sup));
                }
                // Approximation: which keys a variable record has is unknown.
                Ok(())
            }
            (OpaqueHead::Unknown, _) => Ok(()),
        }
    }

    fn opaque_head(&self, id: TyId) -> OpaqueHead {
        match self.types.storage.get(id) {
            TypeEntry::Concrete(Ty::KeyOp(op)) if !op.is_record() => OpaqueHead::Keys,
            TypeEntry::Concrete(Ty::Map { .. } | Ty::KeyOp(_)) => OpaqueHead::Record,
            _ => OpaqueHead::Unknown,
        }
    }

    /// Record-valued `id` avoids `ground`'s records: it is within each
    /// part's negations, merged. Their own positive part is not used, which
    /// only asks more.
    fn opaque_into_recs(&mut self, id: TyId, ground: &Ground, sub: TyId, sup: TyId) -> Solved {
        for part in &ground.recs.parts {
            let Some((first, rest)) = part.neg.split_first() else {
                return Err(self.mismatch(sub, sup));
            };
            let mut merged = first.clone();
            for neg in rest {
                // Approximation: records that don't merge are not routed.
                let Some(joined) = merged.join(&mut self.types, neg) else {
                    return Ok(());
                };
                merged = joined;
            }
            let rec = self.types.rec_ty(&merged);
            self.constrain(id, rec)?;
        }
        Ok(())
    }

    /// `Keys(..)` `id` is among `lits`.
    fn keys_within(&mut self, id: TyId, lits: &BTreeSet<SmolStr>) -> Solved {
        let members: Vec<TyId> = lits
            .iter()
            .map(|lit| self.types.alloc_str_lit(lit.clone(), LitOrigin::Declared))
            .collect();
        let sup = match members[..] {
            [] => self.types.alloc_bottom(),
            _ => self.types.mk_plain(&members, SetOp::Union),
        };
        let Ty::KeyOp(op) = self.types.concrete_ref(id).clone() else {
            unreachable!("keys_within on a non-key operator")
        };
        let sup_ty = self.types.concrete_ref(sup).clone();
        self.constrain_key_op_sub(&op, sup, &sup_ty)
    }

    /// A variable-free conjunct is empty: per head, its positive part is
    /// within its negations.
    fn ground_empty(&mut self, ground: &Ground, t: &Nf, sub: TyId, sup: TyId) -> Solved {
        if !ground.atoms.is_empty() {
            return Err(self.mismatch(sub, sup));
        }

        for part in &ground.lists.parts {
            let (Some(pos), [neg]) = (&part.pos, &part.neg[..]) else {
                return Err(self.mismatch(sub, sup));
            };
            let (elem, sup_elem) = (self.types.ext_ty(pos.elem), self.types.ext_ty(neg.elem));
            self.constrain(elem, sup_elem)?;
        }

        for part in &ground.funs.parts {
            let Some(pos) = &part.pos else {
                return Err(self.mismatch(sub, sup));
            };
            let Some(neg) = part.neg.iter().find(|neg| neg.arrows.len() == 1) else {
                return Err(self.mismatch(sub, sup));
            };
            let [arrow] = neg.arrows[..] else {
                unreachable!("found a single arrow")
            };
            self.overloads_into_arrow(pos, arrow)?;
        }

        for part in &ground.recs.parts {
            // `{ ... }`: leniently, any record.
            let pos = &part.pos.clone().unwrap_or_else(Rec::any);
            if let Some(solved) = self.functor_into(pos, t) {
                solved?;
                continue;
            }
            // Disjoint from every record of `sup`: check against the one it
            // was meant for, so the error names the field.
            let negs = match part.neg.is_empty() {
                true => sup_recs(t),
                false => part.neg.clone(),
            };
            if negs.is_empty() {
                return Err(self.mismatch(sub, sup));
            }
            let neg = self.route(pos, &negs, sub, sup)?;
            self.rec_sub(pos, &neg)?;
        }
        Ok(())
    }

    /// An overload set (a single function, or an intersection of them) used
    /// as `arrow`: every overload must fit it.
    ///
    /// TODO: resolve overloads per argument. Requiring all of them is
    /// stronger than the intersection: `(int -> int) & (string -> string)`
    /// fits `int -> int`.
    fn overloads_into_arrow(&mut self, overloads: &Fun, arrow: (Ext, Ext)) -> Solved {
        for &overload in &overloads.arrows {
            self.constrain_arrow(overload, arrow)?;
        }
        Ok(())
    }

    fn constrain_arrow(&mut self, (p1, b1): (Ext, Ext), (p2, b2): (Ext, Ext)) -> Solved {
        let (p1, b1) = (self.types.ext_ty(p1), self.types.ext_ty(b1));
        let (p2, b2) = (self.types.ext_ty(p2), self.types.ext_ty(b2));
        self.constrain(p2, p1)?;
        self.constrain(b1, b2)
    }

    /// The negated record `pos` must fit: by tag, else the one not ruled
    /// out, else the merge of those that fit. With none, the intended one
    /// (see `Disjointness::Intended`) so the error names it.
    fn route(
        &mut self,
        pos: &Rec,
        negs: &[Rec],
        sub: TyId,
        sup: TyId,
    ) -> Result<Rec, InferenceError> {
        if let [neg] = negs {
            return Ok(neg.clone());
        }
        if let Some(neg) = negs
            .iter()
            .find(|neg| pos.tag.is_some() && neg.tag == pos.tag)
        {
            return Ok(neg.clone());
        }

        let pos_id = self.types.rec_ty(pos);
        let pos_ty = self.types.concrete_ref(pos_id).clone();
        let ids: Vec<TyId> = negs.iter().map(|neg| self.types.rec_ty(neg)).collect();
        let fits = |this: &Self, mode| -> Vec<usize> {
            (0..negs.len())
                .filter(|&i| !this.is_disjoint_from_member(&pos_ty, ids[i], mode, 0))
                .collect()
        };

        let full = fits(self, Disjointness::Full);
        if let [i] = full[..] {
            return Ok(negs[i].clone());
        }
        if full.is_empty() {
            let intended = fits(self, Disjointness::Intended);
            let [i] = intended[..] else {
                return Err(self.mismatch(sub, sup));
            };
            return Ok(negs[i].clone());
        }

        let mut merged = negs[full[0]].clone();
        for &i in &full[1..] {
            let Some(joined) = merged.join(&mut self.types, &negs[i]) else {
                return Err(self.mismatch(sub, sup));
            };
            merged = joined;
        }
        Ok(merged)
    }

    /// `sub <: sup` for records, with the structural rules' leniency: an
    /// open sub's unknown fields and an optional field for a required one
    /// pass.
    fn rec_sub(&mut self, sub: &Rec, sup: &Rec) -> Solved {
        let mut names: Vec<&SmolStr> = sub.fields.keys().chain(sup.fields.keys()).collect();
        names.sort();
        names.dedup();

        for name in names {
            let (a, b) = (sub.field(name), sup.field(name));
            let listed = sub.fields.contains_key(name);
            match (a.presence, b.presence) {
                (Presence::Absent, Presence::Required) => {
                    return Err(InferenceError::MissingField {
                        field: name.clone(),
                        available: present_names(sub),
                    });
                }
                (Presence::Absent, _) => continue,
                (Presence::Optional, Presence::Required) if listed && sub.rest == Rest::Closed => {
                    let mut available = present_names(sub);
                    available.retain(|n| n != name);
                    return Err(InferenceError::MissingField {
                        field: name.clone(),
                        available,
                    });
                }
                (_, Presence::Absent) if listed => {
                    return Err(InferenceError::UnexpectedField {
                        field: name.clone(),
                        expected: present_names(sup),
                    });
                }
                (_, Presence::Absent) => continue,
                _ => {}
            }
            // A `⊤` sub field is one only known to exist (an open rest, or
            // `x ? f` on a record that doesn't list `f`): unknown, as the
            // structural rules treat an open record's other fields.
            if a.ty == Ext::Top || b.ty == Ext::Top {
                continue;
            }
            let (a, b) = (self.types.ext_ty(a.ty), self.types.ext_ty(b.ty));
            self.constrain(a, b)?;
        }

        if let (Rest::Dyn(a), Rest::Dyn(b)) = (sub.rest, sup.rest) {
            if a != Ext::Top && b != Ext::Top {
                let (a, b) = (self.types.ext_ty(a), self.types.ext_ty(b));
                self.constrain(a, b)?;
            }
        }
        Ok(())
    }

    /// A record with `__functor` where `sup` has a function.
    fn functor_into(&mut self, rec: &Rec, t: &Nf) -> Option<Solved> {
        if !rec.fields.contains_key("__functor") {
            return None;
        }
        let fun: Fun = t
            .conjs
            .iter()
            .flat_map(|conj| &conj.ground.funs.parts)
            .find_map(|part| part.pos.as_ref().filter(|fun| fun.arrows.len() == 1))?
            .clone();

        let rec = self.types.rec_ty(rec);
        let fun = self.types.fun_ty(&fun);
        Some(self.constrain(rec, fun))
    }

    fn mismatch(&self, sub: TyId, sup: TyId) -> InferenceError {
        InferenceError::TypeMismatch(Box::new((
            self.types.concrete_ref(sub).clone(),
            self.types.concrete_ref(sup).clone(),
        )))
    }
}

/// The records `t` admits.
fn sup_recs(t: &Nf) -> Vec<Rec> {
    t.conjs
        .iter()
        .flat_map(|conj| &conj.ground.recs.parts)
        .filter_map(|part| part.pos.clone())
        .collect()
}

fn present_names(rec: &Rec) -> Vec<SmolStr> {
    rec.fields
        .iter()
        .filter(|(_, field)| field.presence != Presence::Absent)
        .map(|(name, _)| name.clone())
        .collect()
}
