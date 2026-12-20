//! `Head`: the values of one structural head, as a union of `Part`s.

use super::comp::Comp;
use crate::type_table::TypeTable;

/// `pos ∧ ¬(neg₁ ∨ … ∨ negₖ)`. `pos: None` is the whole head; `neg` is a
/// merged union.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Part<P> {
    pub(crate) pos: Option<P>,
    pub(crate) neg: Vec<P>,
}

/// A union of parts; no parts is no value of this head.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Head<P> {
    pub(crate) parts: Vec<Part<P>>,
}

impl<P: Comp> Head<P> {
    pub(crate) fn empty() -> Self {
        Head { parts: Vec::new() }
    }

    pub(crate) fn full() -> Self {
        Head {
            parts: vec![Part {
                pos: None,
                neg: Vec::new(),
            }],
        }
    }

    pub(crate) fn of(comp: P) -> Self {
        if comp.is_full() {
            return Head::full();
        }
        if let Some(negation) = comp.as_negation() {
            return Head {
                parts: vec![Part {
                    pos: None,
                    neg: vec![negation],
                }],
            };
        }
        Head {
            parts: vec![Part {
                pos: Some(comp),
                neg: Vec::new(),
            }],
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    pub(crate) fn is_full(&self) -> bool {
        matches!(&self.parts[..], [Part { pos: None, neg }] if neg.is_empty())
    }

    pub(crate) fn union(&self, tt: &mut TypeTable, other: &Self) -> Self {
        let parts = self.parts.iter().chain(&other.parts).cloned().collect();
        normalize(tt, parts)
    }

    pub(crate) fn inter(&self, tt: &mut TypeTable, other: &Self) -> Self {
        let mut parts = Vec::new();
        for a in &self.parts {
            for b in &other.parts {
                let pos = match (&a.pos, &b.pos) {
                    (None, pos) | (pos, None) => pos.clone(),
                    (Some(x), Some(y)) => match x.meet(tt, y) {
                        Some(meet) => Some(meet),
                        None => continue,
                    },
                };
                let neg = a.neg.iter().chain(&b.neg).cloned().collect();
                let Some(part) = fold_complements(tt, pos, neg) else {
                    continue;
                };
                let neg = merge(tt, part.neg);
                parts.push(Part { pos: part.pos, neg });
            }
        }
        normalize(tt, parts)
    }

    pub(crate) fn negate(&self, tt: &mut TypeTable) -> Self {
        let mut acc = Head::full();
        for part in &self.parts {
            let mut negated: Vec<Part<P>> = part
                .neg
                .iter()
                .map(|n| Part {
                    pos: Some(n.clone()),
                    neg: Vec::new(),
                })
                .collect();
            if let Some(pos) = &part.pos {
                negated.push(match pos.as_negation() {
                    Some(negation) => Part {
                        pos: Some(negation),
                        neg: Vec::new(),
                    },
                    None => Part {
                        pos: None,
                        neg: vec![pos.clone()],
                    },
                });
            }
            let negated = normalize(tt, negated);
            acc = acc.inter(tt, &negated);
        }
        acc
    }
}

/// Fold negations that are components (`¬{f: ⊤, ...}`) into `pos`, so they
/// don't merge with the other negations. `None` when the part is empty.
fn fold_complements<P: Comp>(tt: &mut TypeTable, pos: Option<P>, neg: Vec<P>) -> Option<Part<P>> {
    let mut pos = pos;
    let mut kept = Vec::new();
    for n in neg {
        let Some(complement) = n.complement() else {
            kept.push(n);
            continue;
        };
        pos = Some(match pos {
            None => complement,
            Some(pos) => pos.meet(tt, &complement)?,
        });
    }
    Some(Part { pos, neg: kept })
}

/// Merge union members per key; keyless members stay apart.
pub(crate) fn merge<P: Comp>(tt: &mut TypeTable, mut comps: Vec<P>) -> Vec<P> {
    // Not every pair merges, so which merge happens first matters: go in a
    // canonical order.
    comps.sort();
    // A join can change a key (a record's tag); merge again until nothing does.
    loop {
        let count = comps.len();
        comps = merge_once(tt, comps);
        if comps.len() == count {
            return absorb(tt, comps);
        }
    }
}

fn merge_once<P: Comp>(tt: &mut TypeTable, comps: Vec<P>) -> Vec<P> {
    let mut merged: Vec<P> = Vec::new();
    for comp in comps {
        let Some(key) = comp.key() else {
            merged.push(comp);
            continue;
        };
        let same = merged
            .iter()
            .position(|m| m.key().as_ref() == Some(&key) && m.merges_with(&comp));
        let Some(i) = same else {
            merged.push(comp);
            continue;
        };
        match merged[i].join(tt, &comp) {
            Some(joined) => merged[i] = joined,
            None => {
                merged.remove(i);
            }
        }
    }
    merged
}

/// Drop components another covers.
fn absorb<P: Comp>(tt: &mut TypeTable, mut merged: Vec<P>) -> Vec<P> {
    merged.sort();
    merged.dedup();

    let mut kept = Vec::new();
    for (i, comp) in merged.iter().enumerate() {
        let absorbed = merged
            .iter()
            .enumerate()
            .any(|(j, other)| i != j && other.covers(tt, comp));
        if !absorbed {
            kept.push(comp.clone());
        }
    }
    kept
}

/// `(u₁ ∨ …) ∧ (v₁ ∨ …)`, distributed and merged.
fn meet_unions<P: Comp>(tt: &mut TypeTable, us: &[P], vs: &[P]) -> Vec<P> {
    let mut meets = Vec::new();
    for u in us {
        for v in vs {
            meets.extend(u.meet(tt, v));
        }
    }
    merge(tt, meets)
}

fn normalize<P: Comp>(tt: &mut TypeTable, parts: Vec<Part<P>>) -> Head<P> {
    let mut plain = Vec::new();
    let mut negs: Option<Vec<P>> = None;
    let mut mixed: Vec<(P, Vec<P>)> = Vec::new();

    for part in parts {
        if part.neg.iter().any(P::is_full) {
            continue;
        }
        let mut neg = part.neg;
        let mut pos = part.pos.filter(|pos| !pos.is_full());
        // Kept positive beside other negations, which would merge with it.
        let negation = pos.as_ref().and_then(P::as_negation);
        if let (Some(negation), true) = (negation, neg.is_empty()) {
            neg = vec![negation];
            pos = None;
        }
        let part = Part { pos, neg };
        match (part.pos, part.neg.is_empty()) {
            (None, true) => return Head::full(),
            (Some(pos), true) => plain.push(pos),
            // ¬U ∨ ¬V = ¬(U ∧ V)
            (None, false) => {
                negs = Some(match negs {
                    None => part.neg,
                    Some(acc) if acc == part.neg => acc,
                    Some(acc) => meet_unions(tt, &acc, &part.neg),
                });
            }
            (Some(pos), false) => {
                if any_covers(tt, &part.neg, &pos) {
                    continue;
                }
                let mut neg = Vec::new();
                for n in part.neg {
                    if pos.meet(tt, &n).is_some() {
                        neg.push(n);
                    }
                }
                if neg.is_empty() {
                    plain.push(pos);
                } else {
                    mixed.push((pos, neg));
                }
            }
        }
    }

    // (P ∧ ¬U) ∨ Q = P ∨ Q when U ⊆ Q.
    let mut plain = merge(tt, plain);
    while let Some(i) = freed(tt, &mixed, &plain) {
        let (pos, _) = mixed.remove(i);
        plain.push(pos);
        plain = merge(tt, plain);
    }
    if plain.iter().any(P::is_full) {
        return Head::full();
    }

    let mut out = Vec::new();
    let mut pure_neg = Vec::new();
    if let Some(neg) = negs {
        // ¬(u ∨ U) ∨ P = ¬U ∨ P when u ⊆ P.
        let mut kept = Vec::new();
        for n in neg {
            if !any_covers(tt, &plain, &n) {
                kept.push(n);
            }
        }
        if kept.is_empty() {
            return Head::full();
        }
        pure_neg = kept;
    }

    // P is within ¬V when it meets no member of V.
    if !pure_neg.is_empty() {
        let mut kept = Vec::new();
        for pos in plain {
            if !disjoint_from_all(tt, &pos, &pure_neg) {
                kept.push(pos);
            }
        }
        plain = kept;
    }

    // P ∧ ¬U is within ¬V when V ⊆ U or P meets no member of V, and within
    // Q when P ⊆ Q.
    for (pos, neg) in mixed {
        let in_neg = !pure_neg.is_empty()
            && (pure_neg.iter().all(|v| any_covers(tt, &neg, v))
                || disjoint_from_all(tt, &pos, &pure_neg));
        if in_neg || any_covers(tt, &plain, &pos) {
            continue;
        }
        out.push(Part {
            pos: Some(pos),
            neg,
        });
    }
    if !pure_neg.is_empty() {
        out.push(Part {
            pos: None,
            neg: pure_neg,
        });
    }
    out.extend(plain.into_iter().map(|pos| Part {
        pos: Some(pos),
        neg: Vec::new(),
    }));
    out.sort();
    out.dedup();
    Head { parts: out }
}

/// Some member of `sups` covers `sub`.
fn any_covers<P: Comp>(tt: &mut TypeTable, sups: &[P], sub: &P) -> bool {
    sups.iter().any(|sup| sup.covers(tt, sub))
}

fn disjoint_from_all<P: Comp>(tt: &mut TypeTable, pos: &P, others: &[P]) -> bool {
    others.iter().all(|other| pos.meet(tt, other).is_none())
}

/// A mixed part whose negations the plain parts cover.
fn freed<P: Comp>(tt: &mut TypeTable, mixed: &[(P, Vec<P>)], plain: &[P]) -> Option<usize> {
    mixed
        .iter()
        .position(|(_, neg)| neg.iter().all(|n| any_covers(tt, plain, n)))
}
