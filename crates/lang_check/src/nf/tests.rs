use std::collections::{BTreeMap, BTreeSet};

use lang_ty::{AttrSetTy, MapMods, PrimitiveTy, Ty};
use smol_str::SmolStr;

use super::atoms::Strs;
use super::comp::{Comp, Field, Presence, Rest};
use super::head::Part;
use super::*;
use crate::storage::TypeEntry;
use crate::type_table::LitOrigin;

/// Builds types in a `TypeTable` without the canonical constructors.
pub(super) struct Tb {
    pub(super) tt: TypeTable,
}

impl Tb {
    pub(super) fn new() -> Self {
        Tb {
            tt: TypeTable::new(),
        }
    }

    pub(super) fn prim(&mut self, prim: PrimitiveTy) -> TyId {
        self.tt.alloc_prim(prim)
    }

    pub(super) fn int(&mut self) -> TyId {
        self.prim(PrimitiveTy::Int)
    }

    pub(super) fn string(&mut self) -> TyId {
        self.prim(PrimitiveTy::String)
    }

    pub(super) fn lit(&mut self, text: &str) -> TyId {
        self.tt.alloc_str_lit(text.into(), LitOrigin::Declared)
    }

    pub(super) fn var(&mut self) -> TyId {
        self.tt.new_var()
    }

    pub(super) fn ty(&mut self, ty: Ty<TyId>) -> TyId {
        self.tt.alloc_concrete(ty)
    }

    pub(super) fn list(&mut self, elem: TyId) -> TyId {
        self.ty(Ty::List(elem))
    }

    pub(super) fn fun(&mut self, param: TyId, body: TyId) -> TyId {
        self.ty(Ty::Lambda { param, body })
    }

    pub(super) fn neg(&mut self, inner: TyId) -> TyId {
        self.ty(Ty::Neg(inner))
    }

    pub(super) fn union(&mut self, a: TyId, b: TyId) -> TyId {
        self.ty(Ty::Union(a, b))
    }

    pub(super) fn inter(&mut self, a: TyId, b: TyId) -> TyId {
        self.ty(Ty::Inter(a, b))
    }

    /// A record; a name ending in `?` is optional.
    pub(super) fn rec(&mut self, fields: &[(&str, TyId)], open: Openness) -> TyId {
        let mut attr = AttrSetTy::new();
        attr.open = open == Openness::Open;
        for (name, ty) in fields {
            let name = SmolStr::from(name.trim_end_matches('?'));
            if fields
                .iter()
                .any(|(n, _)| n.ends_with('?') && n.trim_end_matches('?') == name)
            {
                attr.insert_optional(name.clone());
            }
            attr.fields.insert(name, *ty);
        }
        self.ty(Ty::AttrSet(attr))
    }

    pub(super) fn nf(&mut self, id: TyId) -> Nf {
        (*self.tt.nf(id)).clone()
    }

    pub(super) fn ground(&mut self, id: TyId) -> Ground {
        let nf = self.nf(id);
        let [conj] = &nf.conjs[..] else {
            panic!("expected one conjunct: {nf:?}")
        };
        assert!(conj.pos.is_empty() && conj.neg.is_empty());
        conj.ground.clone()
    }

    pub(super) fn union_id(&mut self, members: &[TyId]) -> TyId {
        self.tt.mk_union(members).id().expect("not ⊤/⊥")
    }

    pub(super) fn inter_id(&mut self, members: &[TyId]) -> TyId {
        self.tt.mk_inter(members).id().expect("not ⊤/⊥")
    }

    pub(super) fn get(&self, id: TyId) -> Ty<TyId> {
        self.tt.concrete_ref(id).clone()
    }

    /// Members of a `Union`/`Inter` chain.
    pub(super) fn chain_members(&self, id: TyId) -> Vec<TyId> {
        let disc = |id| match self.tt.storage.get(id) {
            TypeEntry::Concrete(ty) => Some(std::mem::discriminant(ty)),
            TypeEntry::Variable(_) => None,
        };
        let TypeEntry::Concrete(ty) = self.tt.storage.get(id) else {
            return vec![id];
        };
        match ty.clone() {
            Ty::Union(a, b) | Ty::Inter(a, b) => {
                let mut out = vec![a];
                if disc(b) == disc(id) {
                    out.extend(self.chain_members(b));
                } else {
                    out.push(b);
                }
                out
            }
            _ => vec![id],
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Openness {
    Open,
    Closed,
}

use Openness::{Closed, Open};

fn lits(texts: &[&str]) -> BTreeSet<SmolStr> {
    texts.iter().map(|t| SmolStr::from(*t)).collect()
}

fn only_rec(ground: &Ground) -> Rec {
    let [Part {
        pos: Some(rec),
        neg,
    }] = &ground.recs.parts[..]
    else {
        panic!("expected one record: {ground:?}")
    };
    assert!(neg.is_empty());
    rec.clone()
}

fn field(ty: TyId, presence: Presence) -> Field {
    Field {
        ty: Ext::Ty(ty),
        presence,
    }
}

// ---------------------------------------------------------------------------
// nf: leaves and wrappers
// ---------------------------------------------------------------------------

#[test]
fn nf_number_is_int_or_float() {
    let mut tb = Tb::new();
    let int = tb.int();
    let float = tb.prim(PrimitiveTy::Float);
    let number = tb.prim(PrimitiveTy::Number);
    let int_or_float = tb.union(int, float);
    assert_eq!(tb.nf(number), tb.nf(int_or_float));
}

#[test]
fn nf_named_and_pred_unwrap() {
    let mut tb = Tb::new();
    let int = tb.int();
    let named = tb.ty(Ty::Named("Count".into(), int));
    assert_eq!(tb.nf(named), tb.nf(int));

    let bool_ = tb.prim(PrimitiveTy::Bool);
    let pred = tb.ty(Ty::Pred(int));
    assert_eq!(tb.nf(pred), tb.nf(bool_));
}

#[test]
fn nf_opaque_and_var_are_atoms() {
    let mut tb = Tb::new();
    let var = tb.var();
    let src = tb.var();
    let mapper = tb.var();
    let map = tb.ty(Ty::Map {
        src,
        mapper,
        mods: MapMods::Keep,
    });

    for id in [var, map] {
        let nf = tb.nf(id);
        let [conj] = &nf.conjs[..] else {
            panic!("{nf:?}")
        };
        assert_eq!(conj.pos, BTreeSet::from([id]));
        assert!(conj.ground.is_full());
    }
}

#[test]
fn nf_is_cached() {
    let mut tb = Tb::new();
    let int = tb.int();
    let a = tb.tt.nf(int);
    let b = tb.tt.nf(int);
    assert!(Arc::ptr_eq(&a, &b));
}

// ---------------------------------------------------------------------------
// Atoms
// ---------------------------------------------------------------------------

#[test]
fn string_minus_literal_is_representable() {
    let mut tb = Tb::new();
    let string = tb.string();
    let a = tb.lit("a");
    let not_a = tb.neg(a);
    let ty = tb.inter(string, not_a);
    let atoms = tb.ground(ty).atoms;
    assert_eq!(atoms.prims, 0);
    assert_eq!(atoms.strs, Strs::Except(lits(&["a"])));
}

#[test]
fn literal_union_is_a_literal_set() {
    let mut tb = Tb::new();
    let a = tb.lit("a");
    let b = tb.lit("b");
    let ty = tb.union(a, b);
    assert_eq!(tb.ground(ty).atoms.strs, Strs::Only(lits(&["a", "b"])));
}

#[test]
fn atoms_intersect_by_set() {
    let mut tb = Tb::new();
    let string = tb.string();
    let a = tb.lit("a");
    let int = tb.int();
    assert_eq!(tb.tt.mk_inter(&[string, a]), Ext::Ty(a));
    assert_eq!(tb.tt.mk_inter(&[int, string]), Ext::Bot);

    let ty = tb.inter(int, string);
    assert!(tb.nf(ty).is_bot());
}

#[test]
fn negated_atom_is_everything_else() {
    let mut tb = Tb::new();
    let int = tb.int();
    let not_int = tb.neg(int);
    let ground = tb.ground(not_int);
    assert_eq!(ground.atoms, Atoms::prim(PrimitiveTy::Int).complement());
    assert!(ground.lists.is_full() && ground.funs.is_full() && ground.recs.is_full());
}

#[test]
fn mk_union_absorbs_literals_into_string() {
    let mut tb = Tb::new();
    let string = tb.string();
    let a = tb.lit("a");
    assert_eq!(tb.tt.mk_union(&[a, string]), Ext::Ty(string));
}

#[test]
fn mk_union_int_float_is_number() {
    let mut tb = Tb::new();
    let int = tb.int();
    let float = tb.prim(PrimitiveTy::Float);
    let number = tb.prim(PrimitiveTy::Number);
    assert_eq!(tb.tt.mk_union(&[float, int]), Ext::Ty(number));
}

#[test]
fn mk_union_of_complements_is_top() {
    let mut tb = Tb::new();
    let int = tb.int();
    let not_int = tb.neg(int);
    assert_eq!(tb.tt.mk_union(&[int, not_int]), Ext::Top);

    let string = tb.string();
    let a = tb.lit("a");
    let not_a = tb.neg(a);
    assert_eq!(tb.tt.mk_union(&[string, not_a]), Ext::Top);
}

#[test]
fn mk_union_negation_absorbs_other_heads() {
    let mut tb = Tb::new();
    let int = tb.int();
    let not_int = tb.neg(int);
    let list = tb.list(int);
    let string = tb.string();
    // ¬int ∨ [int] ∨ string = ¬int
    assert_eq!(tb.tt.mk_union(&[list, not_int, string]), Ext::Ty(not_int));
}

#[test]
fn mk_inter_string_minus_literal() {
    let mut tb = Tb::new();
    let string = tb.string();
    let a = tb.lit("a");
    let not_a = tb.neg(a);
    let id = tb.inter_id(&[not_a, string]);
    assert_eq!(tb.chain_members(id), vec![string, not_a]);
    // ∧ "a" again: empty.
    assert_eq!(tb.tt.mk_inter(&[id, a]), Ext::Bot);
}

#[test]
fn mk_inter_negations_merge() {
    let mut tb = Tb::new();
    let int = tb.int();
    let null = tb.prim(PrimitiveTy::Null);
    let not_int = tb.neg(int);
    let not_null = tb.neg(null);
    let a = tb.inter_id(&[not_int, not_null]);
    let b = tb.inter_id(&[not_null, not_int]);
    assert_eq!(a, b);
    assert_eq!(tb.chain_members(a), vec![not_int, not_null]);
}

// ---------------------------------------------------------------------------
// Lists and functions
// ---------------------------------------------------------------------------

#[test]
fn list_union_merges_elements() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let ints = tb.list(int);
    let strings = tb.list(string);

    let merged = tb.union_id(&[ints, strings]);
    let Ty::List(elem) = tb.get(merged) else {
        panic!("expected a list")
    };
    assert_eq!(tb.chain_members(elem), vec![int, string]);

    let ty = tb.union(ints, strings);
    let lists = tb.ground(ty).lists;
    assert_eq!(
        lists,
        Head::of(List {
            elem: Ext::Ty(elem)
        })
    );
}

#[test]
fn list_inter_meets_elements() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let ints = tb.list(int);
    let strings = tb.list(string);
    let ty = tb.inter(ints, strings);
    // [int ∧ string] = [⊥]: the empty list, not ⊥.
    let lists = tb.ground(ty).lists;
    assert_eq!(lists, Head::of(List { elem: Ext::Bot }));
    let id = tb.inter_id(&[strings, ints]);
    let Ty::List(elem) = tb.get(id) else {
        panic!("expected a list, got {:?}", tb.get(id));
    };
    assert_eq!(tb.get(elem), Ty::Bottom);
}

#[test]
fn function_union_merges_contravariantly() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let null = tb.prim(PrimitiveTy::Null);
    let a = tb.var();
    let f = tb.fun(a, int);
    let g = tb.fun(string, null);

    let merged = tb.union_id(&[f, g]);
    let Ty::Lambda { param, body } = tb.get(merged) else {
        panic!("expected a function")
    };
    assert_eq!(tb.chain_members(param), vec![string, a]);
    assert_eq!(tb.chain_members(body), vec![null, int]);
}

#[test]
fn function_inter_is_an_overload_set() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let f = tb.fun(int, int);
    let g = tb.fun(string, string);

    let id = tb.inter_id(&[g, f]);
    assert_eq!(tb.chain_members(id), vec![f, g]);

    let ty = tb.inter(f, g);
    let funs = tb.ground(ty).funs;
    let arrows = vec![
        (Ext::Ty(int), Ext::Ty(int)),
        (Ext::Ty(string), Ext::Ty(string)),
    ];
    assert_eq!(funs, Head::of(Fun { arrows }));
}

#[test]
fn overload_sets_do_not_merge_in_unions() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let f = tb.fun(int, int);
    let g = tb.fun(string, string);
    let h = tb.fun(int, string);
    let overloads = tb.inter(f, g);
    let ty = tb.union(overloads, h);
    assert_eq!(tb.ground(ty).funs.parts.len(), 2);
}

// ---------------------------------------------------------------------------
// Records
// ---------------------------------------------------------------------------

#[test]
fn closed_record_union_makes_missing_fields_optional() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let null = tb.prim(PrimitiveTy::Null);
    let a = tb.rec(&[("f", int), ("g", string)], Closed);
    let b = tb.rec(&[("f", null)], Closed);

    let ty = tb.union(a, b);
    let rec = only_rec(&tb.ground(ty));
    let f_ty = tb.union_id(&[int, null]);
    assert_eq!(rec.fields["f"], field(f_ty, Presence::Required));
    assert_eq!(rec.fields["g"], field(string, Presence::Optional));
    assert_eq!(rec.rest, Rest::Closed);

    let merged = tb.union_id(&[a, b]);
    let Ty::AttrSet(attr) = tb.get(merged) else {
        panic!("expected a record")
    };
    assert!(!attr.open && attr.is_optional("g") && !attr.is_optional("f"));
    assert_eq!(attr.fields["f"], f_ty);
}

/// `{f: A, ...} ∨ {g: B}` would merge to `{f?: A, ...}`: the open member
/// admits any `g`, so `B` is lost, and with it the flow into its variables.
/// The members stay apart.
#[test]
fn open_record_union_with_other_fields_stays_apart() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let a = tb.rec(&[("f", int)], Open);
    let b = tb.rec(&[("g", string)], Closed);

    let ty = tb.union(a, b);
    assert_eq!(tb.ground(ty).recs.parts.len(), 2);

    // Fields both list still merge.
    let c = tb.rec(&[("f", string)], Open);
    let ty = tb.union(a, c);
    let rec = only_rec(&tb.ground(ty));
    assert_eq!(rec.rest, Rest::Dyn(Ext::Top));
    assert_eq!(rec.fields.keys().collect::<Vec<_>>(), ["f"]);
}

#[test]
fn record_inter_requires_either() {
    let mut tb = Tb::new();
    let int = tb.int();
    let number = tb.prim(PrimitiveTy::Number);
    let string = tb.string();
    let a = tb.rec(&[("f?", number)], Open);
    let b = tb.rec(&[("f", int), ("g", string)], Open);

    let ty = tb.inter(a, b);
    let rec = only_rec(&tb.ground(ty));
    assert_eq!(rec.fields["f"], field(int, Presence::Required));
    assert_eq!(rec.fields["g"], field(string, Presence::Required));
}

#[test]
fn closed_record_lacking_required_field_is_disjoint() {
    let mut tb = Tb::new();
    let int = tb.int();
    let a = tb.rec(&[("f", int)], Closed);
    let b = tb.rec(&[("g", int)], Open);
    assert_eq!(tb.tt.mk_inter(&[a, b]), Ext::Bot);

    let ty = tb.inter(a, b);
    assert!(tb.nf(ty).is_bot());
}

#[test]
fn required_field_of_bottom_is_disjoint() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let a = tb.rec(&[("f", int)], Open);
    let b = tb.rec(&[("f", string)], Open);
    assert_eq!(tb.tt.mk_inter(&[a, b]), Ext::Bot);
}

#[test]
fn optional_field_of_bottom_is_absent() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let a = tb.rec(&[("f?", int)], Closed);
    let b = tb.rec(&[("f?", string)], Closed);
    let id = tb.inter_id(&[a, b]);
    let Ty::AttrSet(attr) = tb.get(id) else {
        panic!("expected a record")
    };
    assert!(attr.fields.is_empty() && !attr.open);
}

#[test]
fn dyn_field_types_rest() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let mut attr = AttrSetTy::new();
    attr.dyn_ty = Some(int);
    let dynamic = tb.ty(Ty::AttrSet(attr));
    let named = tb.rec(&[("f", string)], Closed);

    let ty = tb.union(dynamic, named);
    let rec = only_rec(&tb.ground(ty));
    let f_ty = tb.union_id(&[int, string]);
    assert_eq!(rec.rest, Rest::Dyn(Ext::Ty(int)));
    assert_eq!(rec.fields["f"], field(f_ty, Presence::Optional));
}

#[test]
fn tagged_records_stay_apart() {
    let mut tb = Tb::new();
    let int = tb.int();
    let a = tb.lit("a");
    let b = tb.lit("b");
    let ra = tb.rec(&[("type", a), ("x", int)], Closed);
    let rb = tb.rec(&[("type", b), ("y", int)], Closed);

    let ty = tb.union(ra, rb);
    let tags: Vec<_> = tb
        .ground(ty)
        .recs
        .parts
        .iter()
        .map(|p| p.pos.as_ref().unwrap().tag.clone())
        .collect();
    assert_eq!(
        tags,
        vec![
            Some(("type".into(), "a".into())),
            Some(("type".into(), "b".into()))
        ]
    );

    let id = tb.union_id(&[rb, ra]);
    assert_eq!(tb.chain_members(id), vec![ra, rb]);
}

#[test]
fn same_tag_records_merge() {
    let mut tb = Tb::new();
    let int = tb.int();
    let a = tb.lit("a");
    let value_a = tb.tt.alloc_str_lit("a".into(), LitOrigin::Value);
    let r1 = tb.rec(&[("type", a), ("x", int)], Closed);
    let r2 = tb.rec(&[("type", value_a), ("y", int)], Closed);

    let ty = tb.union(r1, r2);
    let rec = only_rec(&tb.ground(ty));
    assert_eq!(rec.tag, Some(("type".into(), "a".into())));
    assert_eq!(rec.fields["x"].presence, Presence::Optional);
}

#[test]
fn untagged_records_do_not_merge_with_tagged() {
    let mut tb = Tb::new();
    let int = tb.int();
    let a = tb.lit("a");
    let tagged = tb.rec(&[("type", a)], Closed);
    let plain = tb.rec(&[("x", int)], Closed);
    let ty = tb.union(tagged, plain);
    assert_eq!(tb.ground(ty).recs.parts.len(), 2);
}

fn has_field(name: &str) -> Rec {
    Rec {
        tag: None,
        fields: BTreeMap::from([(
            name.into(),
            Field {
                ty: Ext::Top,
                presence: Presence::Required,
            },
        )]),
        rest: Rest::Dyn(Ext::Top),
    }
}

fn lacks_field(name: &str) -> Rec {
    Rec {
        tag: None,
        fields: BTreeMap::from([(
            name.into(),
            Field {
                ty: Ext::Bot,
                presence: Presence::Absent,
            },
        )]),
        rest: Rest::Dyn(Ext::Top),
    }
}

/// `{f absent, ...}` is written `¬{f: ⊤, ...}`, so it combines with other
/// negations like one.
#[test]
fn absent_field_is_negated_presence_test() {
    let mut tb = Tb::new();
    let negated = Head {
        parts: vec![Part {
            pos: None,
            neg: vec![has_field("f")],
        }],
    };
    assert_eq!(Head::of(lacks_field("f")), negated);
    assert_eq!(Head::of(has_field("f")).negate(&mut tb.tt), negated);
    assert_eq!(negated.negate(&mut tb.tt), Head::of(has_field("f")));
}

#[test]
fn closed_record_lacks_unlisted_fields() {
    let mut tb = Tb::new();
    let int = tb.int();
    let closed = tb.rec(&[("g", int)], Closed);
    let ground = tb.ground(closed);
    let lacks = Head {
        parts: vec![Part {
            pos: None,
            neg: vec![has_field("f")],
        }],
    };
    assert_eq!(ground.recs.inter(&mut tb.tt, &lacks), ground.recs);
}

#[test]
fn absent_field_meets_required_as_bottom() {
    let mut tb = Tb::new();
    let int = tb.int();
    let lacks_f = Rec {
        tag: None,
        fields: BTreeMap::from([(
            "f".into(),
            Field {
                ty: Ext::Bot,
                presence: Presence::Absent,
            },
        )]),
        rest: Rest::Dyn(Ext::Top),
    };
    let has_f = Rec::build(
        &tb.tt,
        BTreeMap::from([("f".into(), field(int, Presence::Required))]),
        Rest::Closed,
    )
    .unwrap();
    assert_eq!(lacks_f.meet(&mut tb.tt, &has_f), None);
}

#[test]
fn record_minus_record_keeps_negation() {
    let mut tb = Tb::new();
    let int = tb.int();
    let a = tb.rec(&[("f", int)], Open);
    let b = tb.rec(&[("g", int)], Open);
    let not_b = tb.neg(b);
    let ty = tb.inter(a, not_b);
    let parts = tb.ground(ty).recs.parts;
    let [Part { pos: Some(_), neg }] = &parts[..] else {
        panic!("{parts:?}")
    };
    assert_eq!(neg.len(), 1);
}

// ---------------------------------------------------------------------------
// Variables and DNF
// ---------------------------------------------------------------------------

#[test]
fn var_and_its_negation() {
    let mut tb = Tb::new();
    let a = tb.var();
    let not_a = tb.neg(a);
    assert_eq!(tb.tt.mk_inter(&[a, not_a]), Ext::Bot);
    assert_eq!(tb.tt.mk_union(&[not_a, a]), Ext::Top);

    let ty = tb.inter(a, not_a);
    assert!(tb.nf(ty).is_bot());
}

#[test]
fn de_morgan_with_var() {
    let mut tb = Tb::new();
    let a = tb.var();
    let int = tb.int();
    let either = tb.union(a, int);
    let nf = tb.nf(either).negate(&mut tb.tt);
    let [conj] = &nf.conjs[..] else {
        panic!("{nf:?}")
    };
    assert_eq!(conj.neg, BTreeSet::from([a]));
    assert_eq!(
        conj.ground.atoms,
        Atoms::prim(PrimitiveTy::Int).complement()
    );
}

#[test]
fn inter_distributes_over_union() {
    let mut tb = Tb::new();
    let a = tb.var();
    let int = tb.int();
    let string = tb.string();
    let either = tb.union(int, string);
    let ty = tb.inter(a, either);
    let nf = tb.nf(ty);
    let [conj] = &nf.conjs[..] else {
        panic!("{nf:?}")
    };
    assert_eq!(conj.pos, BTreeSet::from([a]));
    assert_eq!(
        conj.ground.atoms,
        Atoms::prim(PrimitiveTy::Int).union(&Atoms::prim(PrimitiveTy::String))
    );
}

#[test]
fn wider_conjunct_absorbs_narrower() {
    let mut tb = Tb::new();
    let a = tb.var();
    let b = tb.var();
    let both = tb.inter(a, b);
    let ty = tb.union(a, both);
    assert_eq!(tb.nf(ty), tb.nf(a));
}

#[test]
fn top_conjunct_absorbs_everything() {
    let mut tb = Tb::new();
    let a = tb.var();
    let int = tb.int();
    let not_int = tb.neg(int);
    let either = tb.union(int, not_int);
    let ty = tb.union(a, either);
    assert!(tb.nf(ty).is_top());
}

// ---------------------------------------------------------------------------
// Canonical chains
// ---------------------------------------------------------------------------

#[test]
fn chain_is_sorted_by_head_then_id() {
    let mut tb = Tb::new();
    let a = tb.var();
    let int = tb.int();
    let null = tb.prim(PrimitiveTy::Null);
    let list = tb.list(int);
    let id = tb.union_id(&[a, list, int, null]);
    assert_eq!(tb.chain_members(id), vec![null, int, list, a]);
}

#[test]
fn equal_member_sets_share_a_chain() {
    let mut tb = Tb::new();
    let a = tb.var();
    let b = tb.var();
    let int = tb.int();
    let nested = tb.union(b, int);
    let x = tb.union_id(&[a, nested]);
    let y = tb.union_id(&[int, a, b, a]);
    assert_eq!(x, y);
}

#[test]
fn single_member_is_itself() {
    let mut tb = Tb::new();
    let a = tb.var();
    assert_eq!(tb.tt.mk_union(&[a]), Ext::Ty(a));
    assert_eq!(tb.tt.mk_inter(&[a, a]), Ext::Ty(a));
    assert_eq!(tb.tt.mk_union(&[]), Ext::Bot);
    assert_eq!(tb.tt.mk_inter(&[]), Ext::Top);
}

#[test]
fn absorbed_members_drop() {
    let mut tb = Tb::new();
    let a = tb.var();
    let b = tb.var();
    let both = tb.inter(a, b);
    let either = tb.union(a, b);
    assert_eq!(tb.tt.mk_union(&[a, both]), Ext::Ty(a));
    assert_eq!(tb.tt.mk_inter(&[either, a]), Ext::Ty(a));
}

#[test]
fn named_members_are_kept() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let named = tb.ty(Ty::Named("Count".into(), int));
    let id = tb.union_id(&[named, string]);
    assert_eq!(tb.chain_members(id), vec![string, named]);
}

// ---------------------------------------------------------------------------
// Regressions
// ---------------------------------------------------------------------------

/// A field whose type is an empty record: the join of two such records is ⊥.
#[test]
fn join_of_records_with_empty_record_fields() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let never = tb.inter(int, string);
    let a = tb.rec(&[("g", never)], Closed);
    let b = tb.rec(&[("h", never)], Closed);
    let ra = tb.rec(&[("f", a)], Closed);
    let rb = tb.rec(&[("f", b)], Closed);

    let ty = tb.union(ra, rb);
    assert!(tb.nf(ty).is_bot());
    assert_eq!(tb.tt.mk_union(&[ra, rb]), Ext::Bot);
}

/// A record covered by a join that has no `Ty` must stay.
#[test]
fn mk_union_drops_records_covered_by_top_field_join() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let not_int = tb.neg(int);
    let a = tb.lit("a");
    let r1 = tb.rec(&[("k", int), ("v", int)], Closed);
    let r2 = tb.rec(&[("k", not_int), ("v", string)], Closed);
    let r3 = tb.rec(&[("k", a), ("v", int)], Closed);

    // r1 ∨ r2 = {k: ⊤, v: int ∨ string}, which covers r3.
    let id = tb.union_id(&[r1, r2, r3]);
    let Ty::AttrSet(attr) = tb.get(id) else {
        panic!("expected one record, got {:?}", tb.get(id));
    };
    assert_eq!(tb.get(attr.fields["k"]), Ty::Top);
}

#[test]
fn mk_inter_flattens_atom_remainder() {
    let mut tb = Tb::new();
    let string = tb.string();
    let a = tb.lit("a");
    let not_a = tb.neg(a);
    let var = tb.var();
    let id = tb.inter_id(&[string, not_a, var]);
    assert_eq!(tb.chain_members(id), vec![string, not_a, var]);
}

#[test]
fn pred_is_bool_in_constructors() {
    let mut tb = Tb::new();
    let int = tb.int();
    let pred = tb.ty(Ty::Pred(int));
    let bool_ = tb.prim(PrimitiveTy::Bool);
    let not_bool = tb.neg(bool_);
    assert_eq!(tb.tt.mk_inter(&[pred, int]), Ext::Bot);
    assert_eq!(tb.tt.mk_union(&[not_bool, pred]), Ext::Top);
}

#[test]
fn presence_negation_does_not_merge_with_other_negations() {
    let mut tb = Tb::new();
    let int = tb.int();
    let string = tb.string();
    let top = tb.ty(Ty::Top);
    let has_a = tb.rec(&[("a", top)], Open);
    let lacks_a = tb.neg(has_a);
    let with_b = tb.rec(&[("b", int)], Open);
    let b_string = tb.rec(&[("b", string)], Open);
    let not_b_string = tb.neg(b_string);

    // {b: int, ...} ∧ ¬{a: ⊤, ...} ∧ ¬{b: string, ...} = {b: int, a absent, ...}:
    // merging ¬{a: ⊤, ...} with ¬{b: string, ...} would give ¬{...} = ⊥.
    let narrowed = tb.inter(with_b, lacks_a);
    let ty = tb.inter(narrowed, not_b_string);
    assert!(!tb.nf(ty).is_bot());
}

#[test]
fn top_and_bottom_normalize() {
    let mut tb = Tb::new();
    let top = tb.ty(Ty::Top);
    let bottom = tb.ty(Ty::Bottom);
    assert!(tb.nf(top).is_top());
    assert!(tb.nf(bottom).is_bot());
    let int = tb.int();
    assert_eq!(tb.tt.mk_union(&[int, top]), Ext::Top);
    assert_eq!(tb.tt.mk_inter(&[int, bottom]), Ext::Bot);
}
