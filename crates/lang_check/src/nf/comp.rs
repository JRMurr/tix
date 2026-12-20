//! Structural components: one list, function or record shape, children kept
//! as `Ext`. A component never stands for ⊥.

use std::collections::BTreeMap;
use std::fmt::Debug;

use lang_ty::{AttrSetTy, Ty};
use smol_str::SmolStr;

use super::Ext;
use crate::type_table::TypeTable;
use crate::TyId;

/// A component of a structural head (list, function, record).
pub(crate) trait Comp: Clone + Ord + Debug {
    /// Union members whose keys are equal and `Some` merge.
    type Key: Ord;

    fn key(&self) -> Option<Self::Key>;

    /// Whether `self ∨ other` (same key) merges into one component.
    fn merges_with(&self, _other: &Self) -> bool {
        true
    }

    /// `self ∨ other`, for components with the same key. `None` is ⊥: both
    /// were empty in a way only the join's canonical children show.
    fn join(&self, tt: &mut TypeTable, other: &Self) -> Option<Self>;

    /// `self ∧ other`; `None` is ⊥.
    fn meet(&self, tt: &mut TypeTable, other: &Self) -> Option<Self>;

    /// `sub ⊆ self`, as far as joins show it.
    fn covers(&self, tt: &mut TypeTable, sub: &Self) -> bool {
        self == sub
            || (self.key().is_some()
                && sub.key().is_some()
                && self.join(tt, sub).as_ref() == Some(self))
    }

    /// Whether this is every value of the head.
    fn is_full(&self) -> bool;

    /// `N` when this component is canonically written `¬N` within the head.
    fn as_negation(&self) -> Option<Self> {
        None
    }

    /// `¬self` within the head as one component, when it is one.
    fn complement(&self) -> Option<Self> {
        None
    }

    /// The component as one `Ty`, when expressible.
    fn to_ty(&self, tt: &mut TypeTable) -> Option<Ty<TyId>>;
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct List {
    pub(crate) elem: Ext,
}

impl Comp for List {
    type Key = ();

    fn key(&self) -> Option<()> {
        Some(())
    }

    fn join(&self, tt: &mut TypeTable, other: &Self) -> Option<Self> {
        Some(List {
            elem: tt.ext_union(self.elem, other.elem),
        })
    }

    fn meet(&self, tt: &mut TypeTable, other: &Self) -> Option<Self> {
        Some(List {
            elem: tt.ext_inter(self.elem, other.elem),
        })
    }

    fn is_full(&self) -> bool {
        self.elem == Ext::Top
    }

    fn to_ty(&self, tt: &mut TypeTable) -> Option<Ty<TyId>> {
        Some(Ty::List(tt.ext_ty(self.elem)))
    }
}

/// An overload set: the intersection of its arrows. Only single arrows merge
/// in unions.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Fun {
    pub(crate) arrows: Vec<(Ext, Ext)>,
}

impl Comp for Fun {
    type Key = ();

    fn key(&self) -> Option<()> {
        (self.arrows.len() == 1).then_some(())
    }

    fn join(&self, tt: &mut TypeTable, other: &Self) -> Option<Self> {
        let [(p1, b1)] = self.arrows[..] else {
            unreachable!("only single arrows merge")
        };
        let [(p2, b2)] = other.arrows[..] else {
            unreachable!("only single arrows merge")
        };
        let arrow = (tt.ext_inter(p1, p2), tt.ext_union(b1, b2));
        Some(Fun {
            arrows: vec![arrow],
        })
    }

    /// An overload set is within an arrow when one of its arrows is.
    fn covers(&self, tt: &mut TypeTable, sub: &Self) -> bool {
        if self == sub {
            return true;
        }
        if self.key().is_none() {
            return false;
        }
        sub.arrows.iter().any(|&arrow| {
            let arrow = Fun {
                arrows: vec![arrow],
            };
            self.join(tt, &arrow).as_ref() == Some(self)
        })
    }

    fn meet(&self, _tt: &mut TypeTable, other: &Self) -> Option<Self> {
        let mut arrows: Vec<_> = self.arrows.iter().chain(&other.arrows).copied().collect();
        arrows.sort();
        arrows.dedup();
        Some(Fun { arrows })
    }

    fn is_full(&self) -> bool {
        self.arrows == [(Ext::Bot, Ext::Top)]
    }

    fn to_ty(&self, tt: &mut TypeTable) -> Option<Ty<TyId>> {
        let [(param, body)] = self.arrows[..] else {
            return None;
        };
        Some(Ty::Lambda {
            param: tt.ext_ty(param),
            body: tt.ext_ty(body),
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Presence {
    Required,
    Optional,
    Absent,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Field {
    pub(crate) ty: Ext,
    pub(crate) presence: Presence,
}

/// The fields a record doesn't list: none, or any number of type `T`
/// (`Dyn(Top)` is an open record).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Rest {
    Closed,
    Dyn(Ext),
}

/// A record's tag head: its first required field typed by one literal.
pub(crate) type Tag = (SmolStr, SmolStr);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Rec {
    pub(crate) tag: Option<Tag>,
    pub(crate) fields: BTreeMap<SmolStr, Field>,
    pub(crate) rest: Rest,
}

const ABSENT: Field = Field {
    ty: Ext::Bot,
    presence: Presence::Absent,
};

impl Rec {
    /// Normalizes presence and rest; `None` when a required field is ⊥.
    pub(crate) fn build(
        tt: &TypeTable,
        fields: BTreeMap<SmolStr, Field>,
        rest: Rest,
    ) -> Option<Self> {
        let rest = match rest {
            Rest::Dyn(Ext::Bot) => Rest::Closed,
            rest => rest,
        };

        let mut kept = BTreeMap::new();
        for (name, field) in fields {
            let field = match (field.presence, field.ty) {
                (Presence::Required, Ext::Bot) => return None,
                (Presence::Absent, _) | (_, Ext::Bot) => ABSENT,
                _ => field,
            };
            if field == Rec::rest_field(rest) {
                continue;
            }
            kept.insert(name, field);
        }

        let tag = kept.iter().find_map(|(name, field)| {
            if field.presence != Presence::Required {
                return None;
            }
            let lit = tt.single_lit(field.ty.id()?)?;
            Some((name.clone(), lit))
        });

        Some(Rec {
            tag,
            fields: kept,
            rest,
        })
    }

    /// The record type `id`, children canonical; `None` when a required
    /// field is ⊥.
    pub(crate) fn of_id(tt: &mut TypeTable, id: TyId) -> Option<Self> {
        let Ty::AttrSet(attr) = tt.concrete_ref(tt.peel(id)) else {
            unreachable!("expected a record type")
        };
        let (dyn_ty, open) = (attr.dyn_ty, attr.open);
        let listed = Rec::listed(attr);

        let rest = match (dyn_ty, open) {
            (Some(dyn_ty), _) => Rest::Dyn(tt.canon(dyn_ty)),
            (None, true) => Rest::Dyn(Ext::Top),
            (None, false) => Rest::Closed,
        };
        let fields = listed
            .into_iter()
            .map(|(name, ty, presence)| {
                let ty = tt.canon(ty);
                (name, Field { ty, presence })
            })
            .collect();
        Rec::build(tt, fields, rest)
    }

    fn listed(attr: &AttrSetTy<TyId>) -> Vec<(SmolStr, TyId, Presence)> {
        attr.fields
            .iter()
            .map(|(name, &ty)| {
                let presence = if attr.is_optional(name) {
                    Presence::Optional
                } else {
                    Presence::Required
                };
                (name.clone(), ty, presence)
            })
            .collect()
    }

    fn rest_field(rest: Rest) -> Field {
        match rest {
            Rest::Closed => ABSENT,
            Rest::Dyn(ty) => Field {
                ty,
                presence: Presence::Optional,
            },
        }
    }

    /// `{ ... }`.
    pub(crate) fn any() -> Self {
        Rec {
            tag: None,
            fields: Default::default(),
            rest: Rest::Dyn(Ext::Top),
        }
    }

    pub(crate) fn field(&self, name: &SmolStr) -> Field {
        self.fields
            .get(name)
            .cloned()
            .unwrap_or_else(|| Rec::rest_field(self.rest))
    }

    fn names<'a>(&'a self, other: &'a Self) -> Vec<SmolStr> {
        let mut names: Vec<_> = self
            .fields
            .keys()
            .chain(other.fields.keys())
            .cloned()
            .collect();
        names.sort();
        names.dedup();
        names
    }

    /// `{f: ⊤, ...}` or `{f absent, ...}`: the one field of an open record,
    /// when it is a presence test.
    fn presence_test(&self) -> Option<(&SmolStr, Presence)> {
        if self.rest != Rest::Dyn(Ext::Top) || self.fields.len() != 1 {
            return None;
        }
        let (name, field) = self.fields.iter().next()?;
        match (field.presence, field.ty) {
            (Presence::Required, Ext::Top) | (Presence::Absent, _) => Some((name, field.presence)),
            _ => None,
        }
    }
}

impl Comp for Rec {
    type Key = Option<Tag>;

    fn key(&self) -> Option<Option<Tag>> {
        Some(self.tag.clone())
    }

    /// Not when an open record lacks a field the other lists: the join's
    /// field would be `⊤`, losing the other's field type (and the flow into
    /// its variables): `{ a: A, ... } ∨ { b: B, ... }` would be `{ ... }`.
    fn merges_with(&self, other: &Self) -> bool {
        let widens = |a: &Rec, b: &Rec| {
            a.rest == Rest::Dyn(Ext::Top)
                && b.fields.keys().any(|name| !a.fields.contains_key(name))
        };
        !widens(self, other) && !widens(other, self)
    }

    fn join(&self, tt: &mut TypeTable, other: &Self) -> Option<Self> {
        let mut fields = BTreeMap::new();
        for name in self.names(other) {
            let (a, b) = (self.field(&name), other.field(&name));
            let presence = match (a.presence, b.presence) {
                (Presence::Required, Presence::Required) => Presence::Required,
                (Presence::Absent, Presence::Absent) => Presence::Absent,
                _ => Presence::Optional,
            };
            let ty = tt.ext_union(a.ty, b.ty);
            fields.insert(name, Field { ty, presence });
        }

        let rest = match (self.rest, other.rest) {
            (Rest::Closed, rest) | (rest, Rest::Closed) => rest,
            (Rest::Dyn(a), Rest::Dyn(b)) => Rest::Dyn(tt.ext_union(a, b)),
        };

        Rec::build(tt, fields, rest)
    }

    fn meet(&self, tt: &mut TypeTable, other: &Self) -> Option<Self> {
        let mut fields = BTreeMap::new();
        for name in self.names(other) {
            let (a, b) = (self.field(&name), other.field(&name));
            let presence = match (a.presence, b.presence) {
                (Presence::Absent, Presence::Required) | (Presence::Required, Presence::Absent) => {
                    return None
                }
                (Presence::Absent, _) | (_, Presence::Absent) => Presence::Absent,
                (Presence::Required, _) | (_, Presence::Required) => Presence::Required,
                (Presence::Optional, Presence::Optional) => Presence::Optional,
            };
            let ty = match presence {
                Presence::Absent => Ext::Bot,
                _ => tt.ext_inter(a.ty, b.ty),
            };
            fields.insert(name, Field { ty, presence });
        }

        let rest = match (self.rest, other.rest) {
            (Rest::Closed, _) | (_, Rest::Closed) => Rest::Closed,
            (Rest::Dyn(a), Rest::Dyn(b)) => Rest::Dyn(tt.ext_inter(a, b)),
        };

        Rec::build(tt, fields, rest)
    }

    /// `{f absent, ...}` is `¬{f: ⊤, ...}`.
    fn as_negation(&self) -> Option<Self> {
        let (name, Presence::Absent) = self.presence_test()? else {
            return None;
        };
        let field = Field {
            ty: Ext::Top,
            presence: Presence::Required,
        };
        Some(Rec {
            tag: None,
            fields: BTreeMap::from([(name.clone(), field)]),
            rest: self.rest,
        })
    }

    /// `{f: ⊤, ...}` is `¬{f absent, ...}`.
    fn complement(&self) -> Option<Self> {
        let (name, Presence::Required) = self.presence_test()? else {
            return None;
        };
        Some(Rec {
            tag: None,
            fields: BTreeMap::from([(name.clone(), ABSENT)]),
            rest: self.rest,
        })
    }

    fn is_full(&self) -> bool {
        self.fields.is_empty() && self.rest == Rest::Dyn(Ext::Top)
    }

    fn to_ty(&self, tt: &mut TypeTable) -> Option<Ty<TyId>> {
        let (dyn_ty, open) = match self.rest {
            Rest::Closed => (None, false),
            Rest::Dyn(Ext::Top) => (None, true),
            Rest::Dyn(ty) => (Some(tt.ext_ty(ty)), false),
        };

        let mut attr = AttrSetTy::new();
        attr.dyn_ty = dyn_ty;
        attr.open = open;
        for (name, field) in &self.fields {
            match field.presence {
                Presence::Absent => return None,
                Presence::Optional => attr.insert_optional(name.clone()),
                Presence::Required => {}
            }
            attr.fields.insert(name.clone(), tt.ext_ty(field.ty));
        }
        Some(Ty::AttrSet(attr))
    }
}
