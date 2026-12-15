//! Canonical `Union`/`Inter` constructors.

use std::collections::BTreeMap;

use lang_ty::{PrimitiveTy, Ty};
use smol_str::SmolStr;

use super::atoms::{Atoms, Strs, NUMBER, PRIM_BITS};
use super::comp::{Comp, Fun, Rec, Tag};
use super::Ext;
use crate::storage::TypeEntry;
use crate::type_table::{LitOrigin, TypeTable};
use crate::TyId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SetOp {
    Union,
    Inter,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum HeadKind {
    Atoms,
    List,
    Fun,
    Rec,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum AtomKey {
    Prim(PrimitiveTy),
    Lit(SmolStr),
}

/// A member's role in a set operation.
enum Kind {
    Atom(Atoms, AtomKey),
    NegAtom(Atoms),
    List(TyId),
    Fun,
    Rec,
    NegStruct(HeadKind),
    /// `¬x` for a variable or opaque `x`.
    NegOther(TyId),
    Other,
}

/// Members sorted into the parts a set operation treats differently.
#[derive(Default)]
struct Sorted {
    atoms: Option<Atoms>,
    reps: BTreeMap<AtomKey, TyId>,
    neg_atoms: Option<Atoms>,
    lists: Vec<(TyId, TyId)>,
    funs: Vec<TyId>,
    recs: Vec<TyId>,
    neg_structs: Vec<(HeadKind, TyId)>,
    others: Vec<TyId>,
    negated_others: Vec<TyId>,
}

impl Sorted {
    fn pos_heads(&self) -> Vec<HeadKind> {
        let present = [
            (HeadKind::Atoms, self.atoms.is_some()),
            (HeadKind::List, !self.lists.is_empty()),
            (HeadKind::Fun, !self.funs.is_empty()),
            (HeadKind::Rec, !self.recs.is_empty()),
        ];
        present
            .into_iter()
            .filter_map(|(head, here)| here.then_some(head))
            .collect()
    }

    fn neg_heads(&self) -> Vec<HeadKind> {
        let mut heads: Vec<_> = self.neg_structs.iter().map(|(head, _)| *head).collect();
        if self.neg_atoms.is_some() {
            heads.push(HeadKind::Atoms);
        }
        heads.sort();
        heads.dedup();
        heads
    }
}

impl TypeTable {
    /// `m₁ ∨ … ∨ mₙ` as a canonical right-nested `Union` chain: nested unions
    /// flattened, duplicates and absorbed members dropped, same-head members
    /// merged, sorted by `(head rank, TyId)`.
    pub(crate) fn mk_union(&mut self, members: &[TyId]) -> Ext {
        lang_ast::stack::with_stack(|| self.mk_union_inner(members))
    }

    /// `m₁ ∧ … ∧ mₙ`, canonical like `mk_union`; same-head members intersect.
    pub(crate) fn mk_inter(&mut self, members: &[TyId]) -> Ext {
        lang_ast::stack::with_stack(|| self.mk_inter_inner(members))
    }

    fn mk_union_inner(&mut self, members: &[TyId]) -> Ext {
        let flat = self.flatten(members, SetOp::Union);
        let sorted = self.sort_members(&flat, SetOp::Union);
        if sorted
            .negated_others
            .iter()
            .any(|x| sorted.others.contains(x))
        {
            return Ext::Top;
        }

        let neg_heads = sorted.neg_heads();
        if neg_heads.len() > 1 {
            return Ext::Top;
        }
        let neg_head = neg_heads.first().copied();
        // ¬N contains every other head.
        let keeps = |head: HeadKind| neg_head.is_none_or(|n| n == head);

        let mut out = sorted.others.clone();
        out.extend(sorted.neg_structs.iter().map(|(_, id)| *id));

        let atoms = sorted.atoms.clone().unwrap_or_else(Atoms::empty);
        match &sorted.neg_atoms {
            Some(negated) => {
                let rest = negated.minus(&atoms);
                if rest.is_empty() {
                    return Ext::Top;
                }
                let (negs, lits) = self.negated_atoms(&rest, &sorted.reps);
                out.extend(self.chain(SetOp::Inter, negs).id());
                out.extend(lits);
            }
            None if keeps(HeadKind::Atoms) => out.extend(self.atom_members(&atoms, &sorted.reps)),
            None => {}
        }

        if keeps(HeadKind::List) {
            let lists = sorted.lists.clone();
            out.extend(self.join_lists(&lists));
        }
        if keeps(HeadKind::Fun) {
            let funs = sorted.funs.clone();
            out.extend(self.join_funs(&funs));
        }
        if keeps(HeadKind::Rec) {
            let recs = sorted.recs.clone();
            out.extend(self.join_recs(&recs));
        }

        let out = self.drop_absorbed(out, SetOp::Inter);
        self.chain(SetOp::Union, out)
    }

    fn mk_inter_inner(&mut self, members: &[TyId]) -> Ext {
        let flat = self.flatten(members, SetOp::Inter);
        let sorted = self.sort_members(&flat, SetOp::Inter);
        if sorted
            .negated_others
            .iter()
            .any(|x| sorted.others.contains(x))
        {
            return Ext::Bot;
        }

        let pos_heads = sorted.pos_heads();
        if pos_heads.len() > 1 {
            return Ext::Bot;
        }
        let pos_head = pos_heads.first().copied();
        // A positive head excludes every other head's negations.
        let keeps_neg = |head: HeadKind| pos_head.is_none_or(|p| p == head);

        let mut out = sorted.others.clone();
        out.extend(
            sorted
                .neg_structs
                .iter()
                .filter(|(head, _)| keeps_neg(*head))
                .map(|(_, id)| *id),
        );

        let neg_atoms = sorted.neg_atoms.clone().unwrap_or_else(Atoms::empty);
        match &sorted.atoms {
            Some(atoms) => {
                let rest = atoms.minus(&neg_atoms);
                if rest.is_empty() {
                    return Ext::Bot;
                }
                let members = self.atom_members(&rest, &sorted.reps);
                out.extend(self.chain(SetOp::Union, members).id());
            }
            None if keeps_neg(HeadKind::Atoms) && !neg_atoms.is_empty() => {
                let (negs, lits) = self.negated_atoms(&neg_atoms, &sorted.reps);
                let mut union = Vec::new();
                union.extend(self.chain(SetOp::Inter, negs).id());
                union.extend(lits);
                match &union[..] {
                    [single] if self.is_inter(*single) => {
                        let flat = self.flatten(&[*single], SetOp::Inter);
                        out.extend(flat);
                    }
                    _ => out.extend(self.chain(SetOp::Union, union).id()),
                }
            }
            None => {}
        }

        let lists = sorted.lists.clone();
        out.extend(self.meet_lists(&lists));
        out.extend(sorted.funs.iter().copied());
        let recs = sorted.recs.clone();
        match self.meet_recs(&recs) {
            Some(recs) => out.extend(recs),
            None => return Ext::Bot,
        }

        let out = self.drop_absorbed(out, SetOp::Union);
        self.chain(SetOp::Inter, out)
    }

    /// Members of nested `op` nodes, in order, without going through `Named`.
    fn flatten(&self, members: &[TyId], op: SetOp) -> Vec<TyId> {
        let mut out = Vec::new();
        let mut stack: Vec<TyId> = members.iter().rev().copied().collect();
        while let Some(id) = stack.pop() {
            match (op, self.storage.get(id)) {
                (SetOp::Union, TypeEntry::Concrete(Ty::Union(a, b)))
                | (SetOp::Inter, TypeEntry::Concrete(Ty::Inter(a, b))) => {
                    stack.push(*b);
                    stack.push(*a);
                }
                _ => out.push(id),
            }
        }
        out
    }

    fn is_inter(&self, id: TyId) -> bool {
        matches!(self.storage.get(id), TypeEntry::Concrete(Ty::Inter(..)))
    }

    fn kind(&self, id: TyId) -> Kind {
        let TypeEntry::Concrete(ty) = self.storage.get(id) else {
            return Kind::Other;
        };
        match ty {
            Ty::Primitive(prim) => Kind::Atom(Atoms::prim(*prim), AtomKey::Prim(*prim)),
            Ty::StrLit(text) => Kind::Atom(Atoms::lit(text.clone()), AtomKey::Lit(text.clone())),
            Ty::List(elem) => Kind::List(*elem),
            Ty::Lambda { .. } => Kind::Fun,
            Ty::AttrSet(_) => Kind::Rec,
            Ty::Neg(inner) => match self.storage.get(*inner) {
                TypeEntry::Concrete(Ty::Primitive(prim)) => Kind::NegAtom(Atoms::prim(*prim)),
                TypeEntry::Concrete(Ty::StrLit(text)) => Kind::NegAtom(Atoms::lit(text.clone())),
                TypeEntry::Concrete(Ty::List(_)) => Kind::NegStruct(HeadKind::List),
                TypeEntry::Concrete(Ty::Lambda { .. }) => Kind::NegStruct(HeadKind::Fun),
                TypeEntry::Concrete(Ty::AttrSet(_)) => Kind::NegStruct(HeadKind::Rec),
                _ => Kind::NegOther(*inner),
            },
            _ => Kind::Other,
        }
    }

    fn sort_members(&self, members: &[TyId], op: SetOp) -> Sorted {
        let mut sorted = Sorted::default();
        for &id in members {
            match self.kind(id) {
                Kind::Atom(atoms, key) => {
                    sorted.atoms = Some(match (&sorted.atoms, op) {
                        (None, _) => atoms,
                        (Some(acc), SetOp::Union) => acc.union(&atoms),
                        (Some(acc), SetOp::Inter) => acc.inter(&atoms),
                    });
                    let rep = sorted.reps.entry(key).or_insert(id);
                    *rep = (*rep).min(id);
                }
                // ¬a ∨ ¬b = ¬(a ∧ b); ¬a ∧ ¬b = ¬(a ∨ b)
                Kind::NegAtom(atoms) => {
                    sorted.neg_atoms = Some(match (&sorted.neg_atoms, op) {
                        (None, _) => atoms,
                        (Some(acc), SetOp::Union) => acc.inter(&atoms),
                        (Some(acc), SetOp::Inter) => acc.union(&atoms),
                    });
                }
                Kind::List(elem) => sorted.lists.push((id, elem)),
                Kind::Fun => sorted.funs.push(id),
                Kind::Rec => sorted.recs.push(id),
                Kind::NegStruct(head) => sorted.neg_structs.push((head, id)),
                Kind::NegOther(inner) => {
                    sorted.negated_others.push(inner);
                    sorted.others.push(id);
                }
                Kind::Other => sorted.others.push(id),
            }
        }
        sorted.funs.sort();
        sorted.funs.dedup();
        sorted
    }

    /// Positive atoms as union members.
    fn atom_members(&mut self, atoms: &Atoms, reps: &BTreeMap<AtomKey, TyId>) -> Vec<TyId> {
        let mut out = Vec::new();
        let mut prims = atoms.prims;
        if prims & NUMBER == NUMBER {
            out.push(self.rep_prim(PrimitiveTy::Number, reps));
            prims &= !NUMBER;
        }
        for (bit, prim) in PRIM_BITS {
            if prims & bit != 0 {
                out.push(self.rep_prim(prim, reps));
            }
        }

        match &atoms.strs {
            Strs::Only(lits) => {
                for lit in lits {
                    out.push(self.rep_lit(lit, reps));
                }
            }
            Strs::Except(lits) => {
                let mut members = vec![self.rep_prim(PrimitiveTy::String, reps)];
                for lit in lits {
                    let lit = self.rep_lit(lit, reps);
                    members.push(self.alloc_concrete(Ty::Neg(lit)));
                }
                out.extend(self.chain(SetOp::Inter, members).id());
            }
        }
        out
    }

    /// `¬atoms` as `(¬c₁, …, ¬cₙ)` to intersect, plus literals to add:
    /// `¬(string ∧ ¬"a") = ¬string ∨ "a"`.
    fn negated_atoms(
        &mut self,
        atoms: &Atoms,
        reps: &BTreeMap<AtomKey, TyId>,
    ) -> (Vec<TyId>, Vec<TyId>) {
        let (cover, extra) = match &atoms.strs {
            Strs::Only(_) => (atoms.clone(), Default::default()),
            Strs::Except(lits) => {
                let cover = Atoms {
                    prims: atoms.prims,
                    strs: Strs::Except(Default::default()),
                };
                (cover, lits.clone())
            }
        };

        let negs = self
            .atom_members(&cover, reps)
            .into_iter()
            .map(|id| self.alloc_concrete(Ty::Neg(id)))
            .collect();
        let lits = extra.iter().map(|lit| self.rep_lit(lit, reps)).collect();
        (negs, lits)
    }

    fn rep_prim(&mut self, prim: PrimitiveTy, reps: &BTreeMap<AtomKey, TyId>) -> TyId {
        match reps.get(&AtomKey::Prim(prim)) {
            Some(&id) => id,
            None => self.alloc_prim(prim),
        }
    }

    fn rep_lit(&mut self, lit: &SmolStr, reps: &BTreeMap<AtomKey, TyId>) -> TyId {
        match reps.get(&AtomKey::Lit(lit.clone())) {
            Some(&id) => id,
            None => self.alloc_str_lit(lit.clone(), LitOrigin::Declared),
        }
    }

    fn join_lists(&mut self, lists: &[(TyId, TyId)]) -> Vec<TyId> {
        let originals = || lists.iter().map(|(id, _)| *id).collect();
        if lists.len() < 2 {
            return originals();
        }
        let elems: Vec<TyId> = lists.iter().map(|(_, elem)| *elem).collect();
        match self.mk_union(&elems) {
            Ext::Ty(elem) => vec![self.cons(Ty::List(elem))],
            _ => originals(),
        }
    }

    fn meet_lists(&mut self, lists: &[(TyId, TyId)]) -> Vec<TyId> {
        let originals = || lists.iter().map(|(id, _)| *id).collect();
        if lists.len() < 2 {
            return originals();
        }
        let elems: Vec<TyId> = lists.iter().map(|(_, elem)| *elem).collect();
        match self.mk_inter(&elems) {
            Ext::Ty(elem) => vec![self.cons(Ty::List(elem))],
            _ => originals(),
        }
    }

    fn arrow(&self, id: TyId) -> Fun {
        let Ty::Lambda { param, body } = self.concrete_ref(id) else {
            unreachable!("sorted as a function")
        };
        Fun {
            arrows: vec![(Ext::Ty(*param), Ext::Ty(*body))],
        }
    }

    fn join_funs(&mut self, funs: &[TyId]) -> Vec<TyId> {
        let Some((&first, rest)) = funs.split_first() else {
            return Vec::new();
        };
        let mut joined = self.arrow(first);
        for &id in rest {
            let next = self.arrow(id);
            joined = joined.join(self, &next);
        }
        self.rebuild(&joined, funs)
    }

    fn join_recs(&mut self, recs: &[TyId]) -> Vec<TyId> {
        let mut groups: BTreeMap<Option<Tag>, (Rec, Vec<TyId>)> = BTreeMap::new();
        for &id in recs {
            let rec = self.rec(id);
            match groups.remove(&rec.tag) {
                Some((acc, mut ids)) => {
                    ids.push(id);
                    let joined = acc.join(self, &rec);
                    groups.insert(joined.tag.clone(), (joined, ids));
                }
                None => {
                    groups.insert(rec.tag.clone(), (rec, vec![id]));
                }
            }
        }

        let mut out = Vec::new();
        for (rec, ids) in groups.into_values() {
            out.extend(self.rebuild(&rec, &ids));
        }
        out
    }

    /// `None` when the records are disjoint.
    fn meet_recs(&mut self, recs: &[TyId]) -> Option<Vec<TyId>> {
        let Some((&first, rest)) = recs.split_first() else {
            return Some(Vec::new());
        };
        let mut met = self.rec(first);
        for &id in rest {
            let next = self.rec(id);
            met = met.meet(self, &next)?;
        }
        Some(self.rebuild(&met, recs))
    }

    fn rec(&self, id: TyId) -> Rec {
        let Ty::AttrSet(attr) = self.concrete_ref(id) else {
            unreachable!("sorted as a record")
        };
        Rec::of_attr(self, attr)
    }

    /// The combined component as one type, or the originals when it has no
    /// `Ty` (a ⊤/⊥ child, an absent field) or nothing was combined.
    fn rebuild<P: Comp>(&mut self, comp: &P, originals: &[TyId]) -> Vec<TyId> {
        if let [single] = originals {
            return vec![*single];
        }
        match comp.to_ty() {
            Some(ty) => vec![self.cons(ty)],
            None => originals.to_vec(),
        }
    }

    /// Drop members absorbed by another: `x ∨ (x ∧ y) = x`, `x ∧ (x ∨ y) = x`.
    /// `inner` is the operation of the absorbed member.
    fn drop_absorbed(&self, members: Vec<TyId>, inner: SetOp) -> Vec<TyId> {
        members
            .iter()
            .copied()
            .filter(|&m| {
                let parts = self.flatten(&[m], inner);
                parts.len() < 2 || !parts.iter().any(|p| *p != m && members.contains(p))
            })
            .collect()
    }

    /// Sort, dedup and nest. No members is the operation's identity.
    fn chain(&mut self, op: SetOp, mut members: Vec<TyId>) -> Ext {
        members.sort_by_key(|&id| (self.rank(id), id));
        members.dedup();

        let Some(mut acc) = members.pop() else {
            return match op {
                SetOp::Union => Ext::Bot,
                SetOp::Inter => Ext::Top,
            };
        };
        while let Some(member) = members.pop() {
            acc = match op {
                SetOp::Union => self.cons(Ty::Union(member, acc)),
                SetOp::Inter => self.cons(Ty::Inter(member, acc)),
            };
        }
        Ext::Ty(acc)
    }

    fn rank(&self, id: TyId) -> u8 {
        const LIT: u8 = 8;
        const VAR: u8 = 30;
        let TypeEntry::Concrete(ty) = self.storage.get(id) else {
            return VAR;
        };
        match ty {
            Ty::Primitive(prim) => *prim as u8,
            Ty::StrLit(_) => LIT,
            Ty::List(_) => LIT + 1,
            Ty::Lambda { .. } => LIT + 2,
            Ty::AttrSet(_) => LIT + 3,
            Ty::Pred(_) => LIT + 4,
            Ty::Neg(_) => LIT + 5,
            Ty::Inter(..) => LIT + 6,
            Ty::Union(..) => LIT + 7,
            Ty::Named(..) => LIT + 8,
            Ty::Map { .. } | Ty::KeyOp(_) | Ty::Frozen(_) => LIT + 9,
            Ty::TyVar(_) => VAR,
        }
    }

    /// Allocate `ty`, reusing the id of an equal type built here before.
    fn cons(&mut self, ty: Ty<TyId>) -> TyId {
        if let Some(&id) = self.cons_cache.get(&ty) {
            return id;
        }
        let id = self.alloc_concrete(ty.clone());
        self.cons_cache.insert(ty, id);
        id
    }
}
