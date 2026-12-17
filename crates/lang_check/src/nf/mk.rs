//! Canonical `Union`/`Inter` constructors.

use std::collections::BTreeMap;

use lang_ty::{PrimitiveTy, Ty};
use smol_str::SmolStr;

use super::atoms::{Atoms, Strs, NUMBER, PRIM_BITS};
use super::comp::{Comp, Rec};
use super::Ext;
use crate::storage::TypeEntry;
use crate::type_table::{LitOrigin, TypeTable};
use crate::TyId;

const MAX_MK_DEPTH: u32 = 64;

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
    fn add_atoms(&mut self, atoms: Atoms, op: SetOp) {
        self.atoms = Some(match (&self.atoms, op) {
            (None, _) => atoms,
            (Some(acc), SetOp::Union) => acc.union(&atoms),
            (Some(acc), SetOp::Inter) => acc.inter(&atoms),
        });
    }

    fn add_rep(&mut self, key: AtomKey, id: TyId) {
        let rep = self.reps.entry(key).or_insert(id);
        *rep = (*rep).min(id);
    }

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
        self.mk(members, SetOp::Union)
    }

    /// `m₁ ∧ … ∧ mₙ`, canonical like `mk_union`; same-head members intersect.
    pub(crate) fn mk_inter(&mut self, members: &[TyId]) -> Ext {
        self.mk(members, SetOp::Inter)
    }

    /// Past `MAX_MK_DEPTH` nested merges (a cyclic type after compaction),
    /// members are chained without merging.
    fn mk(&mut self, members: &[TyId], op: SetOp) -> Ext {
        if self.mk_depth >= MAX_MK_DEPTH {
            let flat = self.flatten(members, op);
            return self.chain(op, flat);
        }

        self.mk_depth += 1;
        let out = lang_ast::stack::with_stack(|| match op {
            SetOp::Union => self.mk_union_inner(members),
            SetOp::Inter => self.mk_inter_inner(members),
        });
        self.mk_depth -= 1;
        out
    }

    /// `m₁ op … op mₙ` without merging members: flattened, ⊤ and ⊥
    /// absorbed, sorted like `mk_union`. Merging records loses fields
    /// (`{ a: A, ... } ∨ { b: B, ... }` is `{ ... }`) and with them the flow
    /// into their variables.
    pub(crate) fn mk_plain(&mut self, members: &[TyId], op: SetOp) -> TyId {
        let (absorbing, identity) = match op {
            SetOp::Union => (Ty::Top, Ty::Bottom),
            SetOp::Inter => (Ty::Bottom, Ty::Top),
        };

        let mut out = Vec::new();
        for member in self.flatten(members, op) {
            let TypeEntry::Concrete(ty) = self.storage.get(self.peel(member)) else {
                out.push(member);
                continue;
            };
            if *ty == absorbing {
                return self.alloc_concrete(absorbing);
            }
            if *ty != identity {
                out.push(member);
            }
        }
        let chained = self.chain(op, out);
        self.ext_ty(chained)
    }

    /// Atoms as union members.
    pub(crate) fn atoms_members(&mut self, atoms: &Atoms) -> Vec<TyId> {
        self.atom_members(atoms, &BTreeMap::new())
    }

    fn mk_union_inner(&mut self, members: &[TyId]) -> Ext {
        let flat = self.flatten(members, SetOp::Union);
        let flat = match self.canon_members(flat, SetOp::Union) {
            Ok(flat) => flat,
            Err(absorbing) => return absorbing,
        };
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
        let flat = match self.canon_members(flat, SetOp::Inter) {
            Ok(flat) => flat,
            Err(absorbing) => return absorbing,
        };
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
        if let Some(head) = pos_head {
            match self.narrow_unions(&flat, &sorted.others, head) {
                Ok(Some(narrowed)) => return self.mk_inter_inner(&narrowed),
                Ok(None) => {}
                Err(bot) => return bot,
            }
        }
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
                let atoms = self.chain(SetOp::Union, members).id();
                out.extend(self.flatten(&Vec::from_iter(atoms), SetOp::Inter));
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

    /// Within an intersection whose values all have `head`, union members
    /// lose their members of other heads: `"a" ∧ (string ∨ [x]) = "a" ∧ string`.
    /// `Ok(None)` when nothing changes, `Err` when a union has nothing left.
    fn narrow_unions(
        &mut self,
        members: &[TyId],
        others: &[TyId],
        head: HeadKind,
    ) -> Result<Option<Vec<TyId>>, Ext> {
        let mut changed = false;
        let mut out = Vec::new();
        for &member in members {
            let is_union = matches!(
                self.storage.get(self.peel(member)),
                TypeEntry::Concrete(Ty::Union(..))
            );
            if !is_union || !others.contains(&member) {
                out.push(member);
                continue;
            }

            let parts = self.flatten(&[member], SetOp::Union);
            let mut kept = Vec::new();
            let mut covers_head = false;
            for &part in &parts {
                match self.kind(part) {
                    Kind::Atom(..) if head != HeadKind::Atoms => {}
                    Kind::List(_) if head != HeadKind::List => {}
                    Kind::Fun if head != HeadKind::Fun => {}
                    Kind::Rec if head != HeadKind::Rec => {}
                    Kind::NegAtom(_) if head != HeadKind::Atoms => covers_head = true,
                    Kind::NegStruct(other) if other != head => covers_head = true,
                    _ => kept.push(part),
                }
            }

            if covers_head {
                changed = true;
                continue;
            }
            if kept.len() == parts.len() {
                out.push(member);
                continue;
            }
            changed = true;
            match self.mk_union(&kept) {
                Ext::Ty(id) => out.push(id),
                Ext::Top => {}
                Ext::Bot => return Err(Ext::Bot),
            }
        }
        Ok(changed.then_some(out))
    }

    /// Members of nested `op` nodes, in order. Aliases are transparent, as in
    /// normal forms, so an aliased set operation loses its name.
    pub(crate) fn flatten(&self, members: &[TyId], op: SetOp) -> Vec<TyId> {
        let mut out = Vec::new();
        let mut stack: Vec<TyId> = members.iter().rev().copied().collect();
        while let Some(id) = stack.pop() {
            self.count_work();
            match (op, self.storage.get(self.peel(id))) {
                (SetOp::Union, TypeEntry::Concrete(Ty::Union(a, b)))
                | (SetOp::Inter, TypeEntry::Concrete(Ty::Inter(a, b))) => {
                    stack.push(*b);
                    stack.push(*a);
                }
                _ if out.contains(&id) => {}
                _ => out.push(id),
            }
        }
        out
    }

    /// Canonicalize members of the other set operation, flattening what
    /// they become. `Err` when one is the absorbing element of `op`.
    fn canon_members(&mut self, members: Vec<TyId>, op: SetOp) -> Result<Vec<TyId>, Ext> {
        let (absorbing, identity) = match op {
            SetOp::Union => (Ext::Top, Ext::Bot),
            SetOp::Inter => (Ext::Bot, Ext::Top),
        };

        let mut out = Vec::new();
        for member in members {
            let canon = match (op, self.storage.get(self.peel(member))) {
                (_, TypeEntry::Concrete(Ty::Top)) => Ext::Top,
                (_, TypeEntry::Concrete(Ty::Bottom)) => Ext::Bot,
                (SetOp::Union, TypeEntry::Concrete(Ty::Inter(..))) => self.mk_inter(&[member]),
                (SetOp::Inter, TypeEntry::Concrete(Ty::Union(..))) => self.mk_union(&[member]),
                _ => Ext::Ty(member),
            };
            if canon == absorbing {
                return Err(absorbing);
            }
            if canon == identity {
                continue;
            }
            let Ext::Ty(canon) = canon else {
                unreachable!("⊤ and ⊥ handled above")
            };
            for flat in self.flatten(&[canon], op) {
                if !out.contains(&flat) {
                    out.push(flat);
                }
            }
        }
        Ok(out)
    }

    fn is_inter(&self, id: TyId) -> bool {
        matches!(
            self.storage.get(self.peel(id)),
            TypeEntry::Concrete(Ty::Inter(..))
        )
    }

    /// What `id` is, through aliases.
    fn kind(&self, id: TyId) -> Kind {
        let TypeEntry::Concrete(ty) = self.storage.get(self.peel(id)) else {
            return Kind::Other;
        };
        match ty {
            Ty::Primitive(prim) => Kind::Atom(Atoms::prim(*prim), AtomKey::Prim(*prim)),
            Ty::StrLit(text) => Kind::Atom(Atoms::lit(text.clone()), AtomKey::Lit(text.clone())),
            Ty::Pred(_) => Kind::Atom(
                Atoms::prim(PrimitiveTy::Bool),
                AtomKey::Prim(PrimitiveTy::Bool),
            ),
            Ty::List(elem) => Kind::List(*elem),
            Ty::Lambda { .. } => Kind::Fun,
            Ty::AttrSet(_) => Kind::Rec,
            Ty::Neg(inner) => match self.storage.get(self.peel(*inner)) {
                TypeEntry::Concrete(Ty::Primitive(prim)) => Kind::NegAtom(Atoms::prim(*prim)),
                TypeEntry::Concrete(Ty::StrLit(text)) => Kind::NegAtom(Atoms::lit(text.clone())),
                TypeEntry::Concrete(Ty::List(_)) => Kind::NegStruct(HeadKind::List),
                TypeEntry::Concrete(Ty::Lambda { .. }) => Kind::NegStruct(HeadKind::Fun),
                TypeEntry::Concrete(Ty::AttrSet(_)) => Kind::NegStruct(HeadKind::Rec),
                _ => Kind::NegOther(self.peel(*inner)),
            },
            _ => Kind::Other,
        }
    }

    fn sort_members(&self, members: &[TyId], op: SetOp) -> Sorted {
        let mut sorted = Sorted::default();
        for &id in members {
            if let Some((atoms, reps)) = self.atom_set(id, op) {
                sorted.add_atoms(atoms, op);
                for (key, rep) in reps {
                    sorted.add_rep(key, rep);
                }
                continue;
            }
            match self.kind(id) {
                Kind::Atom(atoms, key) => {
                    sorted.add_atoms(atoms, op);
                    sorted.add_rep(key, id);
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

    /// The atoms a member of the other operation stands for, when it is
    /// made of atoms only (`int ∨ "a"` in an intersection, `string ∧ ¬"a"` in
    /// a union), with their representatives.
    fn atom_set(&self, id: TyId, op: SetOp) -> Option<(Atoms, Vec<(AtomKey, TyId)>)> {
        let inner = match (op, self.storage.get(self.peel(id))) {
            (SetOp::Inter, TypeEntry::Concrete(Ty::Union(..))) => SetOp::Union,
            (SetOp::Union, TypeEntry::Concrete(Ty::Inter(..))) => SetOp::Inter,
            _ => return None,
        };

        let mut atoms: Option<Atoms> = None;
        let mut negated = Atoms::empty();
        let mut reps = Vec::new();
        for member in self.flatten(&[id], inner) {
            match (self.kind(member), inner) {
                (Kind::Atom(set, key), _) => {
                    atoms = Some(match (atoms, inner) {
                        (None, _) => set,
                        (Some(acc), SetOp::Union) => acc.union(&set),
                        (Some(acc), SetOp::Inter) => acc.inter(&set),
                    });
                    reps.push((key, member));
                }
                (Kind::NegAtom(set), SetOp::Inter) => negated = negated.union(&set),
                _ => return None,
            }
        }
        Some((atoms?.minus(&negated), reps))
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
        if lists.len() < 2 {
            return lists.iter().map(|(id, _)| *id).collect();
        }
        let elems: Vec<TyId> = lists.iter().map(|(_, elem)| *elem).collect();
        let elem = self.mk_union(&elems);
        let elem = self.ext_ty(elem);
        vec![self.cons(Ty::List(elem))]
    }

    fn meet_lists(&mut self, lists: &[(TyId, TyId)]) -> Vec<TyId> {
        if lists.len() < 2 {
            return lists.iter().map(|(id, _)| *id).collect();
        }
        let elems: Vec<TyId> = lists.iter().map(|(_, elem)| *elem).collect();
        let elem = self.mk_inter(&elems);
        let elem = self.ext_ty(elem);
        vec![self.cons(Ty::List(elem))]
    }

    fn join_funs(&mut self, funs: &[TyId]) -> Vec<TyId> {
        let Some((&first, rest)) = funs.split_first() else {
            return Vec::new();
        };
        let mut joined = self.fun_comp(first);
        for &id in rest {
            let next = self.fun_comp(id);
            joined = joined
                .join(self, &next)
                .expect("function joins are inhabited");
        }
        self.rebuild(&joined, funs)
    }

    fn join_recs(&mut self, recs: &[TyId]) -> Vec<TyId> {
        if recs.len() < 2 {
            return recs.to_vec();
        }
        // Not every pair merges, so which merge happens first matters: go in
        // a canonical order.
        let mut members: Vec<(Rec, TyId)> = recs
            .iter()
            .filter_map(|&id| Some((Rec::of_id(self, id)?, id)))
            .collect();
        members.sort();

        let mut groups: Vec<(Rec, Vec<TyId>)> = Vec::new();
        let mut kept = Vec::new();
        'recs: for (rec, id) in members {
            // `{f absent, ...}` is a negation in normal forms; it doesn't merge.
            if rec.as_negation().is_some() {
                kept.push(id);
                continue;
            }
            // A join can change the tag: keep joining into its new group.
            let (mut rec, mut ids) = (rec, vec![id]);
            while let Some(i) = groups
                .iter()
                .position(|(other, _)| other.tag == rec.tag && other.merges_with(&rec))
            {
                let (other, other_ids) = groups.remove(i);
                let Some(joined) = other.join(self, &rec) else {
                    continue 'recs;
                };
                rec = joined;
                ids.extend(other_ids);
            }
            groups.push((rec, ids));
        }

        // As `head::merge`: drop groups another group covers, when that one
        // is built as one type (otherwise its originals cover less).
        groups.sort();
        groups.dedup_by(|a, b| a.0 == b.0);
        let built: Vec<bool> = groups
            .iter()
            .map(|(rec, ids)| ids.len() == 1 || rec.to_ty(self).is_some())
            .collect();
        let mut covered = vec![false; groups.len()];
        for i in 0..groups.len() {
            for j in 0..groups.len() {
                if i != j && built[j] && groups[j].0.covers(self, &groups[i].0) {
                    covered[i] = true;
                }
            }
        }

        let mut out = kept;
        for ((rec, ids), covered) in groups.into_iter().zip(covered) {
            if covered {
                continue;
            }
            // A member the join equals stands for the group, whatever order
            // they joined in.
            let same = ids
                .iter()
                .find(|&&id| Rec::of_id(self, id).as_ref() == Some(&rec));
            match same {
                Some(&id) => out.push(id),
                None => out.extend(self.rebuild(&rec, &ids)),
            }
        }
        out
    }

    /// `None` when the records are disjoint.
    fn meet_recs(&mut self, recs: &[TyId]) -> Option<Vec<TyId>> {
        if recs.len() < 2 {
            return Some(recs.to_vec());
        }
        let (&first, rest) = recs.split_first()?;
        let mut met = Rec::of_id(self, first)?;
        for &id in rest {
            let next = Rec::of_id(self, id)?;
            met = met.meet(self, &next)?;
        }
        Some(self.rebuild(&met, recs))
    }

    /// The combined component as one type, or the originals when it has no
    /// `Ty` (an absent field, an overload set) or nothing was combined.
    fn rebuild<P: Comp>(&mut self, comp: &P, originals: &[TyId]) -> Vec<TyId> {
        if let [single] = originals {
            return vec![*single];
        }
        match comp.to_ty(self) {
            Some(ty) => vec![self.cons(ty)],
            None => self.interned(originals),
        }
    }

    /// Members that could not combine, as built by `cons`, so structurally
    /// equal ones (a member and an earlier combination) share an id.
    fn interned(&mut self, originals: &[TyId]) -> Vec<TyId> {
        let mut out: Vec<TyId> = originals
            .iter()
            .map(|&id| {
                let ty = self.concrete_ref(id).clone();
                self.cons(ty)
            })
            .collect();
        out.sort();
        out.dedup();
        out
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
            Ty::Top | Ty::Bottom => LIT + 10,
            Ty::TyVar(_) => VAR,
        }
    }

    /// Allocate `ty`, reusing the id of an equal type built here before.
    pub(crate) fn cons(&mut self, ty: Ty<TyId>) -> TyId {
        if let Some(&id) = self.cons_cache.get(&ty) {
            return id;
        }
        let id = self.alloc_concrete(ty.clone());
        self.cons_cache.insert(ty, id);
        id
    }
}
