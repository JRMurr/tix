//! Boolean-algebraic normal forms of types, and canonical `Union`/`Inter`
//! constructors. See docs/internal/bas-solver-design.md.
//!
//! An `Nf` is a DNF over conjuncts `pos ∧ ¬neg ∧ ground`. Heads are disjoint,
//! so a conjunct's ground keeps one part per head: atoms, lists, functions,
//! records. Structural unions merge per head (an over-approximation, as in
//! MLstruct); intersections and negations are exact.

// Wired into constrain by the normal-form solver; until then only tests use it.
#![allow(dead_code)]

mod atoms;
mod comp;
mod head;
mod mk;

#[cfg(test)]
mod tests;

use std::collections::BTreeSet;
use std::sync::Arc;

use lang_ty::{PrimitiveTy, Ty};
use smol_str::SmolStr;

pub(crate) use atoms::Atoms;
pub(crate) use comp::{Fun, List, Rec};
pub(crate) use head::Head;

use crate::storage::TypeEntry;
use crate::type_table::TypeTable;
use crate::TyId;

/// A child type. Inference has no `Ty` for ⊤ or ⊥, so they live here.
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

    fn negate(&self, tt: &mut TypeTable) -> Self {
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

    fn of_ground(ground: Ground) -> Self {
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
        if conj.ground.is_empty() || !conj.pos.is_disjoint(&conj.neg) {
            continue;
        }
        let same = grouped
            .iter()
            .position(|g| g.pos == conj.pos && g.neg == conj.neg);
        match same {
            Some(i) => grouped[i].ground = grouped[i].ground.union(tt, &conj.ground),
            None => grouped.push(conj),
        }
    }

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

impl TypeTable {
    /// The normal form of `id`'s top level, cached. Children stay `TyId`s.
    pub(crate) fn nf(&mut self, id: TyId) -> Arc<Nf> {
        if let Some(nf) = self.nf_cache.get(&id) {
            return nf.clone();
        }

        let nf = Arc::new(lang_ast::stack::with_stack(|| self.compute_nf(id)));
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
            Ty::Primitive(prim) => Nf::of_ground(Ground::of_atoms(Atoms::prim(*prim))),
            Ty::Pred(_) => Nf::of_ground(Ground::of_atoms(Atoms::prim(PrimitiveTy::Bool))),
            Ty::StrLit(text) => Nf::of_ground(Ground::of_atoms(Atoms::lit(text.clone()))),
            Ty::List(elem) => Nf::of_ground(Ground {
                lists: Head::of(List {
                    elem: Ext::Ty(*elem),
                }),
                ..Ground::empty()
            }),
            Ty::Lambda { param, body } => Nf::of_ground(Ground {
                funs: Head::of(Fun {
                    arrows: vec![(Ext::Ty(*param), Ext::Ty(*body))],
                }),
                ..Ground::empty()
            }),
            Ty::AttrSet(attr) => Nf::of_ground(Ground {
                recs: Head::of(Rec::of_attr(self, attr)),
                ..Ground::empty()
            }),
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

    /// The text of `id` when it is one literal string type.
    pub(crate) fn single_lit(&self, id: TyId) -> Option<SmolStr> {
        match self.storage.get(id) {
            TypeEntry::Concrete(Ty::StrLit(text)) => Some(text.clone()),
            TypeEntry::Concrete(Ty::Named(_, inner)) => self.single_lit(*inner),
            _ => None,
        }
    }
}
