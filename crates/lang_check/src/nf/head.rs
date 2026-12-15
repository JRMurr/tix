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
                let neg = merge(tt, a.neg.iter().chain(&b.neg).cloned().collect());
                parts.push(Part { pos, neg });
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
                negated.push(Part {
                    pos: None,
                    neg: vec![pos.clone()],
                });
            }
            let negated = normalize(tt, negated);
            acc = acc.inter(tt, &negated);
        }
        acc
    }
}

/// Merge union members per key; keyless members stay apart.
pub(crate) fn merge<P: Comp>(tt: &mut TypeTable, comps: Vec<P>) -> Vec<P> {
    let mut merged: Vec<P> = Vec::new();
    for comp in comps {
        let Some(key) = comp.key() else {
            merged.push(comp);
            continue;
        };
        let same = merged.iter().position(|m| m.key().as_ref() == Some(&key));
        match same {
            Some(i) => merged[i] = merged[i].join(tt, &comp),
            None => merged.push(comp),
        }
    }
    merged.sort();
    merged.dedup();
    merged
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
    let mut mixed = Vec::new();

    for part in parts {
        match (part.pos, part.neg.is_empty()) {
            (None, true) => return Head::full(),
            (Some(pos), true) => plain.push(pos),
            // ¬U ∨ ¬V = ¬(U ∧ V)
            (None, false) => {
                negs = Some(match negs {
                    None => part.neg,
                    Some(acc) => meet_unions(tt, &acc, &part.neg),
                });
            }
            (Some(pos), false) => {
                let neg: Vec<P> = part
                    .neg
                    .into_iter()
                    .filter(|n| pos.meet(tt, n).is_some())
                    .collect();
                if neg.is_empty() {
                    plain.push(pos);
                } else {
                    mixed.push(Part {
                        pos: Some(pos),
                        neg,
                    });
                }
            }
        }
    }

    let mut out = Vec::new();
    match negs {
        Some(neg) if neg.is_empty() => return Head::full(),
        Some(neg) => match &neg[..] {
            [single] if single.complement().is_some() => {
                plain.extend(single.complement());
            }
            _ => out.push(Part { pos: None, neg }),
        },
        None => {}
    }

    out.extend(merge(tt, plain).into_iter().map(|pos| Part {
        pos: Some(pos),
        neg: Vec::new(),
    }));
    out.extend(mixed);
    out.sort();
    out.dedup();
    Head { parts: out }
}
