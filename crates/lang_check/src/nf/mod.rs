//! Boolean-algebraic normal forms of types, and canonical `Union`/`Inter`
//! constructors. See docs/internal/bas-solver-design.md.
//!
//! An `Nf` is a DNF over conjuncts `pos ∧ ¬neg ∧ ground`. Heads are disjoint,
//! so a conjunct's ground keeps one part per head: atoms, lists, functions,
//! records. Structural unions merge per head (an over-approximation, as in
//! MLstruct); intersections and negations are exact.

mod atoms;
mod comp;
mod head;
mod mk;
mod ty;

#[cfg(test)]
mod hegel_tests;
#[cfg(test)]
mod tests;

use std::collections::BTreeSet;
use std::sync::Arc;

use lang_ty::{PrimitiveTy, Ty};
use smol_str::SmolStr;

pub(crate) use atoms::{Atoms, Strs};
pub(crate) use comp::{Comp, Fun, List, Presence, Rec, Rest};
pub(crate) use head::Head;
pub(crate) use mk::SetOp;

use crate::storage::TypeEntry;
use crate::type_table::TypeTable;
use crate::TyId;

/// A child type, with ⊤ and ⊥ apart so components compare and test them
/// without a table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Ext {
    Bot,
    Ty(TyId),
    Top,
}

impl Ext {
    pub(crate) fn id(self) -> Option<TyId> {
        match self {
            Ext::Ty(id) => Some(id),
            _ => None,
        }
    }
}

/// A conjunct's variable-free part: a union over the heads.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Ground {
    pub(crate) atoms: Atoms,
    pub(crate) lists: Head<List>,
    pub(crate) funs: Head<Fun>,
    pub(crate) recs: Head<Rec>,
}

impl Ground {
    pub(crate) fn empty() -> Self {
        Ground {
            atoms: Atoms::empty(),
            lists: Head::empty(),
            funs: Head::empty(),
            recs: Head::empty(),
        }
    }

    pub(crate) fn full() -> Self {
        Ground {
            atoms: Atoms::all(),
            lists: Head::full(),
            funs: Head::full(),
            recs: Head::full(),
        }
    }

    fn of_atoms(atoms: Atoms) -> Self {
        Ground {
            atoms,
            ..Ground::empty()
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.atoms.is_empty()
            && self.lists.is_empty()
            && self.funs.is_empty()
            && self.recs.is_empty()
    }

    pub(crate) fn is_full(&self) -> bool {
        self.atoms.is_all() && self.lists.is_full() && self.funs.is_full() && self.recs.is_full()
    }

    /// How many heads have values.
    fn head_count(&self) -> usize {
        [
            self.atoms.is_empty(),
            self.lists.is_empty(),
            self.funs.is_empty(),
            self.recs.is_empty(),
        ]
        .iter()
        .filter(|empty| !**empty)
        .count()
    }

    fn union(&self, tt: &mut TypeTable, other: &Self) -> Self {
        Ground {
            atoms: self.atoms.union(&other.atoms),
            lists: self.lists.union(tt, &other.lists),
            funs: self.funs.union(tt, &other.funs),
            recs: self.recs.union(tt, &other.recs),
        }
    }

    fn inter(&self, tt: &mut TypeTable, other: &Self) -> Self {
        Ground {
            atoms: self.atoms.inter(&other.atoms),
            lists: self.lists.inter(tt, &other.lists),
            funs: self.funs.inter(tt, &other.funs),
            recs: self.recs.inter(tt, &other.recs),
        }
    }

    pub(crate) fn negate(&self, tt: &mut TypeTable) -> Self {
        Ground {
            atoms: self.atoms.complement(),
            lists: self.lists.negate(tt),
            funs: self.funs.negate(tt),
            recs: self.recs.negate(tt),
        }
    }
}

/// `pos₁ ∧ … ∧ ¬neg₁ ∧ … ∧ ground`. `pos`/`neg` hold type variables and
/// opaque types (`Map`, `KeyOp`, `Frozen`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Conj {
    pub(crate) pos: BTreeSet<TyId>,
    pub(crate) neg: BTreeSet<TyId>,
    pub(crate) ground: Ground,
}

impl Conj {
    fn ground(ground: Ground) -> Self {
        Conj {
            pos: BTreeSet::new(),
            neg: BTreeSet::new(),
            ground,
        }
    }

    fn key_within(&self, other: &Self) -> bool {
        self.pos.is_subset(&other.pos) && self.neg.is_subset(&other.neg)
    }
}

/// Disjunctive normal form; no conjuncts is ⊥.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Nf {
    pub(crate) conjs: Vec<Conj>,
}

impl Nf {
    pub(crate) fn bot() -> Self {
        Nf { conjs: Vec::new() }
    }

    pub(crate) fn top() -> Self {
        Nf::of_ground(Ground::full())
    }

    pub(crate) fn of_ground(ground: Ground) -> Self {
        Nf {
            conjs: vec![Conj::ground(ground)],
        }
    }

    fn atom(id: TyId, polarity: AtomSign) -> Self {
        let mut conj = Conj::ground(Ground::full());
        match polarity {
            AtomSign::Pos => conj.pos.insert(id),
            AtomSign::Neg => conj.neg.insert(id),
        };
        Nf { conjs: vec![conj] }
    }

    pub(crate) fn is_bot(&self) -> bool {
        self.conjs.is_empty()
    }

    #[cfg(test)]
    pub(crate) fn is_top(&self) -> bool {
        matches!(&self.conjs[..], [c] if c.pos.is_empty() && c.neg.is_empty() && c.ground.is_full())
    }

    pub(crate) fn union(&self, tt: &mut TypeTable, other: &Self) -> Self {
        let conjs = self.conjs.iter().chain(&other.conjs).cloned().collect();
        normalize(tt, conjs)
    }

    pub(crate) fn inter(&self, tt: &mut TypeTable, other: &Self) -> Self {
        let mut conjs = Vec::new();
        for a in &self.conjs {
            for b in &other.conjs {
                let pos: BTreeSet<_> = a.pos.union(&b.pos).copied().collect();
                let neg: BTreeSet<_> = a.neg.union(&b.neg).copied().collect();
                if !pos.is_disjoint(&neg) {
                    continue;
                }
                let ground = a.ground.inter(tt, &b.ground);
                conjs.push(Conj { pos, neg, ground });
            }
        }
        normalize(tt, conjs)
    }

    pub(crate) fn negate(&self, tt: &mut TypeTable) -> Self {
        let mut acc = Nf::top();
        for conj in &self.conjs {
            let mut negated: Vec<Conj> = Vec::new();
            for &id in &conj.pos {
                negated.extend(Nf::atom(id, AtomSign::Neg).conjs);
            }
            for &id in &conj.neg {
                negated.extend(Nf::atom(id, AtomSign::Pos).conjs);
            }
            negated.push(Conj::ground(conj.ground.negate(tt)));
            let negated = normalize(tt, negated);
            acc = acc.inter(tt, &negated);
        }
        acc
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AtomSign {
    Pos,
    Neg,
}

/// Drop empty conjuncts, union grounds per `(pos, neg)`, and subtract from
/// each conjunct the grounds of those whose variables it extends
/// (`α ∨ (α ∧ β ∧ G) = α ∨ (α ∧ β ∧ G ∧ ¬⊤)`).
fn normalize(tt: &mut TypeTable, conjs: Vec<Conj>) -> Nf {
    let mut grouped: Vec<Conj> = Vec::new();
    for conj in conjs {
        add_conj(tt, &mut grouped, conj);
    }
    add_consensus(tt, &mut grouped);

    let mut out = Vec::new();
    for (i, conj) in grouped.iter().enumerate() {
        let mut ground = conj.ground.clone();
        for (j, smaller) in grouped.iter().enumerate() {
            if i == j || ground.is_empty() || !smaller.key_within(conj) {
                continue;
            }
            let rest = smaller.ground.negate(tt);
            ground = ground.inter(tt, &rest);
        }
        if ground.is_empty() {
            continue;
        }
        out.push(Conj {
            ground,
            ..conj.clone()
        });
    }

    out.sort();
    Nf { conjs: out }
}

/// Add `conj`, unioning its ground into a conjunct with the same variables.
/// Returns whether that changed anything.
fn add_conj(tt: &mut TypeTable, grouped: &mut Vec<Conj>, conj: Conj) -> bool {
    if conj.ground.is_empty() || !conj.pos.is_disjoint(&conj.neg) {
        return false;
    }
    let same = grouped
        .iter()
        .position(|g| g.pos == conj.pos && g.neg == conj.neg);
    let Some(i) = same else {
        grouped.push(conj);
        return true;
    };
    let ground = grouped[i].ground.union(tt, &conj.ground);
    let changed = ground != grouped[i].ground;
    grouped[i].ground = ground;
    changed
}

/// Rounds of consensus before giving up on a fixpoint.
const MAX_CONSENSUS_ROUNDS: usize = 8;

/// `(X ∧ α ∧ G) ∨ (Y ∧ ¬α ∧ H)` contains `X ∧ Y ∧ G ∧ H`: add it, so that
/// absorption can see `α ∨ ¬α = ⊤`.
fn add_consensus(tt: &mut TypeTable, grouped: &mut Vec<Conj>) {
    for _ in 0..MAX_CONSENSUS_ROUNDS {
        let mut found = Vec::new();
        for a in grouped.iter() {
            for b in grouped.iter() {
                let Some(conj) = consensus(tt, a, b) else {
                    continue;
                };
                found.push(conj);
            }
        }

        let mut changed = false;
        for conj in found {
            changed |= add_conj(tt, grouped, conj);
        }
        if !changed {
            return;
        }
    }
}

fn consensus(tt: &mut TypeTable, a: &Conj, b: &Conj) -> Option<Conj> {
    let &var = a.pos.iter().find(|v| b.neg.contains(v))?;
    let pos: BTreeSet<_> = a
        .pos
        .iter()
        .chain(&b.pos)
        .filter(|v| **v != var)
        .copied()
        .collect();
    let neg: BTreeSet<_> = a
        .neg
        .iter()
        .chain(&b.neg)
        .filter(|v| **v != var)
        .copied()
        .collect();
    if !pos.is_disjoint(&neg) {
        return None;
    }
    let ground = a.ground.inter(tt, &b.ground);
    Some(Conj { pos, neg, ground })
}

impl TypeTable {
    /// The normal form of `id`'s top level, cached. Children stay `TyId`s.
    pub(crate) fn nf(&mut self, id: TyId) -> Arc<Nf> {
        if let Some(nf) = self.nf_cache.get(&id) {
            return nf.clone();
        }
        // A cycle without a structural guard (compaction can pin one): opaque.
        if !self.nf_active.insert(id) {
            return Arc::new(Nf::atom(id, AtomSign::Pos));
        }

        let nf = Arc::new(lang_ast::stack::with_stack(|| self.compute_nf(id)));
        self.nf_active.remove(&id);
        self.nf_cache.insert(id, nf.clone());
        nf
    }

    fn compute_nf(&mut self, id: TyId) -> Nf {
        let ty = match self.storage.get(id) {
            TypeEntry::Variable(_) => return Nf::atom(id, AtomSign::Pos),
            TypeEntry::Concrete(ty) => ty,
        };

        match ty {
            Ty::TyVar(_) => unreachable!("TyVar is not stored as a concrete type"),
            Ty::Top => Nf::top(),
            Ty::Bottom => Nf::bot(),
            Ty::Primitive(prim) => Nf::of_ground(Ground::of_atoms(Atoms::prim(*prim))),
            Ty::Pred(_) => Nf::of_ground(Ground::of_atoms(Atoms::prim(PrimitiveTy::Bool))),
            Ty::StrLit(text) => Nf::of_ground(Ground::of_atoms(Atoms::lit(text.clone()))),
            Ty::List(_) => {
                let list = self.list_comp(id);
                Nf::of_ground(Ground {
                    lists: Head::of(list),
                    ..Ground::empty()
                })
            }
            Ty::Lambda { .. } => {
                let fun = self.fun_comp(id);
                Nf::of_ground(Ground {
                    funs: Head::of(fun),
                    ..Ground::empty()
                })
            }
            Ty::AttrSet(_) => match Rec::of_id(self, id) {
                Some(rec) => Nf::of_ground(Ground {
                    recs: Head::of(rec),
                    ..Ground::empty()
                }),
                None => Nf::bot(),
            },
            Ty::Named(_, inner) => {
                let inner = *inner;
                (*self.nf(inner)).clone()
            }
            Ty::Neg(inner) => {
                let inner = self.nf(*inner);
                inner.negate(self)
            }
            Ty::Inter(a, b) => {
                let (a, b) = (*a, *b);
                let (a, b) = (self.nf(a), self.nf(b));
                a.inter(self, &b)
            }
            Ty::Union(a, b) => {
                let (a, b) = (*a, *b);
                let (a, b) = (self.nf(a), self.nf(b));
                a.union(self, &b)
            }
            // TODO: materialize the demanded part of a frozen import.
            Ty::Frozen(_) | Ty::Map { .. } | Ty::KeyOp(_) => Nf::atom(id, AtomSign::Pos),
        }
    }

    /// `a ∨ b` on children.
    pub(crate) fn ext_union(&mut self, a: Ext, b: Ext) -> Ext {
        match (a, b) {
            (Ext::Top, _) | (_, Ext::Top) => Ext::Top,
            (Ext::Bot, x) | (x, Ext::Bot) => x,
            (Ext::Ty(a), Ext::Ty(b)) => self.mk_union(&[a, b]),
        }
    }

    /// `a ∧ b` on children.
    pub(crate) fn ext_inter(&mut self, a: Ext, b: Ext) -> Ext {
        match (a, b) {
            (Ext::Bot, _) | (_, Ext::Bot) => Ext::Bot,
            (Ext::Top, x) | (x, Ext::Top) => x,
            (Ext::Ty(a), Ext::Ty(b)) => self.mk_inter(&[a, b]),
        }
    }

    /// `ext` as a type.
    pub(crate) fn ext_ty(&mut self, ext: Ext) -> TyId {
        match ext {
            Ext::Bot => self.alloc_bottom(),
            Ext::Ty(id) => id,
            Ext::Top => self.alloc_top(),
        }
    }

    /// `id` without its `Named` wrappers.
    pub(crate) fn peel(&self, mut id: TyId) -> TyId {
        while let TypeEntry::Concrete(Ty::Named(_, inner)) = self.storage.get(id) {
            id = *inner;
        }
        id
    }

    /// `id` as `mk_union` builds it, so equal types share an id.
    pub(crate) fn canon(&mut self, id: TyId) -> Ext {
        match self.storage.get(self.peel(id)) {
            TypeEntry::Concrete(Ty::Top) => Ext::Top,
            TypeEntry::Concrete(Ty::Bottom) => Ext::Bot,
            TypeEntry::Concrete(Ty::Union(..) | Ty::Inter(..) | Ty::Neg(_)) => self.mk_union(&[id]),
            _ => Ext::Ty(id),
        }
    }

    pub(crate) fn list_comp(&mut self, id: TyId) -> List {
        let Ty::List(elem) = self.concrete_ref(self.peel(id)) else {
            unreachable!("expected a list type")
        };
        let elem = *elem;
        List {
            elem: self.canon(elem),
        }
    }

    pub(crate) fn fun_comp(&mut self, id: TyId) -> Fun {
        let Ty::Lambda { param, body } = self.concrete_ref(self.peel(id)) else {
            unreachable!("expected a function type")
        };
        let (param, body) = (*param, *body);
        Fun {
            arrows: vec![(self.canon(param), self.canon(body))],
        }
    }

    /// The primitive a narrowed `α ∧ F` is within, read from its
    /// variable-free members: `α ∧ (int ∨ string) ∧ ¬string` is an `int`.
    pub(crate) fn narrowed_prim(&mut self, id: TyId) -> Option<PrimitiveTy> {
        let TypeEntry::Concrete(Ty::Inter(..)) = self.storage.get(id) else {
            return None;
        };

        let mut members = Vec::new();
        self.inter_members(id, &mut members);
        let mut meet = Nf::top();
        for member in members {
            if self.is_var(member) {
                continue;
            }
            let nf = self.nf(member);
            meet = meet.inter(self, &nf);
        }

        let [conj] = &meet.conjs[..] else {
            return None;
        };
        let ground = &conj.ground;
        if !conj.pos.is_empty() || !conj.neg.is_empty() || ground.head_count() != 1 {
            return None;
        }
        ground.atoms.single_prim()
    }

    /// The members of a nested `Inter` chain.
    fn inter_members(&self, id: TyId, out: &mut Vec<TyId>) {
        match self.storage.get(id) {
            TypeEntry::Concrete(Ty::Inter(a, b)) => {
                let (a, b) = (*a, *b);
                self.inter_members(a, out);
                self.inter_members(b, out);
            }
            _ => out.push(id),
        }
    }

    /// The text of `id` when it is one literal string type, through aliases
    /// and unions of that literal.
    pub(crate) fn single_lit(&self, id: TyId) -> Option<SmolStr> {
        match self.storage.get(id) {
            TypeEntry::Concrete(Ty::StrLit(text)) => Some(text.clone()),
            TypeEntry::Concrete(Ty::Named(_, inner)) => self.single_lit(*inner),
            TypeEntry::Concrete(Ty::Union(a, b)) => {
                let lit = self.single_lit(*a)?;
                (self.single_lit(*b)? == lit).then_some(lit)
            }
            _ => None,
        }
    }
}
