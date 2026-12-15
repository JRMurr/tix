//! Normal forms back to types.

use std::collections::BTreeMap;

use lang_ty::{AttrSetTy, Ty};

use super::comp::{Comp, Field, Fun, List, Presence, Rec, Rest};
use super::head::{Head, Part};
use super::mk::SetOp;
use super::{Conj, Ext, Ground, Nf};
use crate::type_table::TypeTable;
use crate::TyId;

impl TypeTable {
    /// `nf` as a canonical type.
    pub(crate) fn nf_ty(&mut self, nf: &Nf) -> TyId {
        let members: Vec<TyId> = nf.conjs.iter().map(|conj| self.conj_ty(conj)).collect();
        self.mk_plain(&members, SetOp::Union)
    }

    pub(crate) fn rec_ty(&mut self, rec: &Rec) -> TyId {
        rec.comp_ty(self)
    }

    pub(crate) fn fun_ty(&mut self, fun: &Fun) -> TyId {
        fun.comp_ty(self)
    }

    pub(crate) fn conj_ty(&mut self, conj: &Conj) -> TyId {
        let mut members: Vec<TyId> = conj.pos.iter().copied().collect();
        for &id in &conj.neg {
            members.push(self.alloc_concrete(Ty::Neg(id)));
        }
        members.push(self.ground_ty(&conj.ground));
        self.mk_plain(&members, SetOp::Inter)
    }

    /// As a negation when the complement has fewer heads: `~{ f: ⊤, ... }`,
    /// not every atom, list and function and the other records.
    pub(crate) fn ground_ty(&mut self, ground: &Ground) -> TyId {
        if ground.is_full() {
            return self.alloc_top();
        }

        let complement = ground.negate(self);
        if complement.head_count() < ground.head_count() {
            let inner = self.ground_ty(&complement);
            return self.alloc_concrete(Ty::Neg(inner));
        }

        let mut members = self.atoms_members(&ground.atoms);
        members.extend(self.head_members(&ground.lists, List::full_ty));
        members.extend(self.head_members(&ground.funs, Fun::full_ty));
        members.extend(self.head_members(&ground.recs, Rec::full_ty));
        self.mk_plain(&members, SetOp::Union)
    }

    fn head_members<P: CompTy>(
        &mut self,
        head: &Head<P>,
        full: fn(&mut TypeTable) -> TyId,
    ) -> Vec<TyId> {
        head.parts
            .iter()
            .map(|part| self.part_ty(part, full))
            .collect()
    }

    fn part_ty<P: CompTy>(&mut self, part: &Part<P>, full: fn(&mut TypeTable) -> TyId) -> TyId {
        let mut members = vec![match &part.pos {
            Some(pos) => pos.comp_ty(self),
            None => full(self),
        }];
        for neg in &part.neg {
            let neg = neg.comp_ty(self);
            members.push(self.alloc_concrete(Ty::Neg(neg)));
        }
        self.mk_plain(&members, SetOp::Inter)
    }
}

/// A component as one type.
pub(crate) trait CompTy: Comp {
    fn comp_ty(&self, tt: &mut TypeTable) -> TyId;

    /// Every value of the head.
    fn full_ty(tt: &mut TypeTable) -> TyId;
}

impl CompTy for List {
    fn comp_ty(&self, tt: &mut TypeTable) -> TyId {
        let elem = tt.ext_ty(self.elem);
        tt.cons(Ty::List(elem))
    }

    fn full_ty(tt: &mut TypeTable) -> TyId {
        List { elem: Ext::Top }.comp_ty(tt)
    }
}

impl CompTy for Fun {
    fn comp_ty(&self, tt: &mut TypeTable) -> TyId {
        let arrows: Vec<TyId> = self
            .arrows
            .iter()
            .map(|&(param, body)| {
                let (param, body) = (tt.ext_ty(param), tt.ext_ty(body));
                tt.cons(Ty::Lambda { param, body })
            })
            .collect();
        tt.mk_plain(&arrows, SetOp::Inter)
    }

    fn full_ty(tt: &mut TypeTable) -> TyId {
        Fun {
            arrows: vec![(Ext::Bot, Ext::Top)],
        }
        .comp_ty(tt)
    }
}

impl CompTy for Rec {
    /// Absent fields of a record with a rest become `¬{f: ⊤, ...}`.
    fn comp_ty(&self, tt: &mut TypeTable) -> TyId {
        let mut attr = AttrSetTy::new();
        match self.rest {
            Rest::Closed => {}
            Rest::Dyn(Ext::Top) => attr.open = true,
            Rest::Dyn(ty) => attr.dyn_ty = Some(tt.ext_ty(ty)),
        }

        let mut absent = Vec::new();
        for (name, field) in &self.fields {
            match field.presence {
                Presence::Absent => {
                    absent.push(name.clone());
                    continue;
                }
                Presence::Optional => attr.insert_optional(name.clone()),
                Presence::Required => {}
            }
            attr.fields.insert(name.clone(), tt.ext_ty(field.ty));
        }

        let mut members = vec![tt.cons(Ty::AttrSet(attr))];
        if self.rest != Rest::Closed {
            for name in absent {
                let has = Rec {
                    tag: None,
                    fields: BTreeMap::from([(
                        name,
                        Field {
                            ty: Ext::Top,
                            presence: Presence::Required,
                        },
                    )]),
                    rest: Rest::Dyn(Ext::Top),
                };
                let has = has.comp_ty(tt);
                members.push(tt.alloc_concrete(Ty::Neg(has)));
            }
        }
        tt.mk_plain(&members, SetOp::Inter)
    }

    fn full_ty(tt: &mut TypeTable) -> TyId {
        let mut attr = AttrSetTy::new();
        attr.open = true;
        tt.cons(Ty::AttrSet(attr))
    }
}
