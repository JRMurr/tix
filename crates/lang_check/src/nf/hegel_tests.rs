//! Boolean-algebra laws of normal forms and canonical constructors.

use hegel::generators;
use hegel::TestCase;
use lang_ty::hegel_gen::shuffle;
use lang_ty::{AttrSetTy, PrimitiveTy, Ty};
use smol_str::SmolStr;

use super::tests::Tb;
use super::*;

const VARS: usize = 3;
const LITS: [&str; 3] = ["a", "b", "c"];
const FIELDS: [&str; 3] = ["f", "g", "type"];
const PRIMS: [PrimitiveTy; 8] = [
    PrimitiveTy::Null,
    PrimitiveTy::Bool,
    PrimitiveTy::Int,
    PrimitiveTy::Float,
    PrimitiveTy::String,
    PrimitiveTy::Path,
    PrimitiveTy::Uri,
    PrimitiveTy::Number,
];
const DEPTH: u32 = 3;
const MAX_MEMBERS: usize = 4;

/// Shapes drawn before any type is allocated.
#[derive(Debug, Clone)]
enum Spec {
    Var(usize),
    Prim(PrimitiveTy),
    Lit(&'static str),
    List(Box<Spec>),
    Fun(Box<Spec>, Box<Spec>),
    Rec {
        fields: Vec<(&'static str, Presence, Spec)>,
        open: bool,
        dyn_ty: Option<Box<Spec>>,
    },
    Union(Box<Spec>, Box<Spec>),
    Inter(Box<Spec>, Box<Spec>),
    Neg(Box<Spec>),
    Named(Box<Spec>),
}

#[derive(Debug, Clone, Copy)]
enum Presence {
    Required,
    Optional,
}

/// Which constructors a generated type may use.
///
/// Structural unions merge (`[a] ∨ [b] = [a ∨ b]`), an over-approximation,
/// while absorption and negation are exact. Mixing the two, the order of
/// operations shows in the representation, so laws beyond commutativity and
/// idempotence are only checked where they cannot mix. Neither restricted
/// vocabulary has aliases: a merged atom keeps the id of a member that is it,
/// an alias or a fresh allocation depending on grouping.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Vocab {
    All,
    /// Lists, atoms and unions: no exact simplification (negation,
    /// absorption, ⊥ from a meet) can see a merge, so merging (`[a] ∨ [b] =
    /// [a ∨ b]`, an over-approximation) and the Boolean laws agree. Functions
    /// are out: merging meets parameters, and a ⊥ parameter has no `Ty`, so
    /// `mk_union` keeps such members apart. Records are out: tagged records
    /// merge per tag, and a record covered by another is absorbed, so which
    /// happens first depends on grouping.
    Positive,
    /// Variables, atoms and set operations: a true Boolean algebra.
    Flat,
}

const VAR: u8 = 0;
const LEAF_KINDS: [u8; 3] = [VAR, 1, 2];
const STRUCTURAL: [u8; 3] = [3, FUN, REC];
const FUN: u8 = 4;
const REC: u8 = 5;
const INTER: u8 = 7;
const NEG: u8 = 8;
const NAMED: u8 = 9;
const NODE_KINDS: [u8; 7] = [3, FUN, REC, 6, INTER, NEG, NAMED];

fn spec(tc: &TestCase, depth: u32) -> Spec {
    spec_in(tc, depth, Vocab::All)
}

fn spec_in(tc: &TestCase, depth: u32, vocab: Vocab) -> Spec {
    let mut kinds: Vec<u8> = LEAF_KINDS.to_vec();
    if depth > 0 {
        kinds.extend(NODE_KINDS);
    }
    kinds.retain(|kind| match vocab {
        Vocab::All => true,
        Vocab::Positive => ![VAR, NEG, FUN, REC, INTER, NAMED].contains(kind),
        Vocab::Flat => !STRUCTURAL.contains(kind) && *kind != NAMED,
    });
    let next = || Box::new(spec_in(tc, depth - 1, vocab));
    let spec = |tc, depth| spec_in(tc, depth, vocab);

    match tc.draw(generators::sampled_from(kinds)) {
        0 => Spec::Var(tc.draw(generators::integers::<usize>().max_value(VARS - 1))),
        1 => Spec::Prim(tc.draw(generators::sampled_from(PRIMS.to_vec()))),
        2 => Spec::Lit(tc.draw(generators::sampled_from(LITS.to_vec()))),
        3 => Spec::List(next()),
        4 => Spec::Fun(next(), next()),
        5 => {
            let names: Vec<&'static str> = tc.draw(
                generators::vecs(generators::sampled_from(FIELDS.to_vec()))
                    .max_size(FIELDS.len())
                    .unique(true),
            );
            let fields = names
                .into_iter()
                .map(|name| {
                    let presence = if tc.draw(generators::booleans()) {
                        Presence::Optional
                    } else {
                        Presence::Required
                    };
                    (name, presence, spec(tc, depth - 1))
                })
                .collect();
            let dyn_ty = tc.draw(generators::weighted_booleans(0.2)).then(next);
            Spec::Rec {
                fields,
                open: tc.draw(generators::booleans()),
                dyn_ty,
            }
        }
        6 => Spec::Union(next(), next()),
        7 => Spec::Inter(next(), next()),
        8 => Spec::Neg(next()),
        _ => Spec::Named(next()),
    }
}

/// A table with `VARS` variables allocated first.
fn table() -> (Tb, Vec<TyId>) {
    let mut tb = Tb::new();
    let vars = (0..VARS).map(|_| tb.var()).collect();
    (tb, vars)
}

fn build(tb: &mut Tb, vars: &[TyId], spec: &Spec) -> TyId {
    match spec {
        Spec::Var(i) => vars[*i],
        Spec::Prim(prim) => tb.prim(*prim),
        Spec::Lit(text) => tb.lit(text),
        Spec::List(elem) => {
            let elem = build(tb, vars, elem);
            tb.list(elem)
        }
        Spec::Fun(param, body) => {
            let param = build(tb, vars, param);
            let body = build(tb, vars, body);
            tb.fun(param, body)
        }
        Spec::Rec {
            fields,
            open,
            dyn_ty,
        } => {
            let mut attr = AttrSetTy::new();
            attr.open = *open;
            attr.dyn_ty = dyn_ty.as_ref().map(|d| build(tb, vars, d));
            for (name, presence, field) in fields {
                let field = build(tb, vars, field);
                attr.fields.insert(SmolStr::from(*name), field);
                if matches!(presence, Presence::Optional) {
                    attr.insert_optional(SmolStr::from(*name));
                }
            }
            tb.ty(Ty::AttrSet(attr))
        }
        Spec::Union(a, b) => {
            let (a, b) = (build(tb, vars, a), build(tb, vars, b));
            tb.union(a, b)
        }
        Spec::Inter(a, b) => {
            let (a, b) = (build(tb, vars, a), build(tb, vars, b));
            tb.inter(a, b)
        }
        Spec::Neg(inner) => {
            let inner = build(tb, vars, inner);
            tb.neg(inner)
        }
        Spec::Named(inner) => {
            let inner = build(tb, vars, inner);
            tb.ty(Ty::Named("Alias".into(), inner))
        }
    }
}

/// Draw `n` types into one table and return their normal forms.
fn draw_nfs<const N: usize>(tc: &TestCase) -> (Tb, [Nf; N]) {
    draw_nfs_in(tc, Vocab::All)
}

fn draw_nfs_in<const N: usize>(tc: &TestCase, vocab: Vocab) -> (Tb, [Nf; N]) {
    let (mut tb, vars) = table();
    let specs: Vec<Spec> = (0..N).map(|_| spec_in(tc, DEPTH, vocab)).collect();
    let ids: Vec<TyId> = specs.iter().map(|s| build(&mut tb, &vars, s)).collect();
    let nfs = ids.map_nfs(&mut tb);
    (tb, nfs.try_into().expect("N normal forms"))
}

trait MapNfs {
    fn map_nfs(&self, tb: &mut Tb) -> Vec<Nf>;
}

impl MapNfs for Vec<TyId> {
    fn map_nfs(&self, tb: &mut Tb) -> Vec<Nf> {
        self.iter().map(|&id| tb.nf(id)).collect()
    }
}

#[hegel::test]
fn union_commutes(tc: TestCase) {
    let (mut tb, [a, b]) = draw_nfs(&tc);
    let ab = a.union(&mut tb.tt, &b);
    let ba = b.union(&mut tb.tt, &a);
    assert_eq!(ab, ba);
}

#[hegel::test]
fn union_idempotent(tc: TestCase) {
    let (mut tb, [a]) = draw_nfs(&tc);
    assert_eq!(a.union(&mut tb.tt, &a), a);
}

fn union_associative_in(tc: &TestCase, vocab: Vocab) {
    let (mut tb, [a, b, c]) = draw_nfs_in(tc, vocab);
    let ab = a.union(&mut tb.tt, &b);
    let ab_c = ab.union(&mut tb.tt, &c);
    let bc = b.union(&mut tb.tt, &c);
    let a_bc = a.union(&mut tb.tt, &bc);
    assert_eq!(ab_c, a_bc);
}

#[hegel::test]
fn union_associative_positive(tc: TestCase) {
    union_associative_in(&tc, Vocab::Positive);
}

#[hegel::test]
fn union_associative_flat(tc: TestCase) {
    union_associative_in(&tc, Vocab::Flat);
}

#[hegel::test]
fn inter_commutes(tc: TestCase) {
    let (mut tb, [a, b]) = draw_nfs(&tc);
    let ab = a.inter(&mut tb.tt, &b);
    let ba = b.inter(&mut tb.tt, &a);
    assert_eq!(ab, ba);
}

fn de_morgan_in(tc: &TestCase, vocab: Vocab) {
    let (mut tb, [a, b]) = draw_nfs_in(tc, vocab);
    let either = a.union(&mut tb.tt, &b);
    let lhs = either.negate(&mut tb.tt);
    let not_a = a.negate(&mut tb.tt);
    let not_b = b.negate(&mut tb.tt);
    let rhs = not_a.inter(&mut tb.tt, &not_b);
    assert_eq!(lhs, rhs);
}

#[hegel::test]
fn de_morgan_positive(tc: TestCase) {
    de_morgan_in(&tc, Vocab::Positive);
}

#[hegel::test]
fn de_morgan_flat(tc: TestCase) {
    de_morgan_in(&tc, Vocab::Flat);
}

fn double_negation_in(tc: &TestCase, vocab: Vocab) {
    let (mut tb, [a]) = draw_nfs_in(tc, vocab);
    let not_a = a.negate(&mut tb.tt);
    assert_eq!(not_a.negate(&mut tb.tt), a);
}

#[hegel::test]
fn double_negation_positive(tc: TestCase) {
    double_negation_in(&tc, Vocab::Positive);
}

#[hegel::test]
fn double_negation_flat(tc: TestCase) {
    double_negation_in(&tc, Vocab::Flat);
}

#[hegel::test]
fn nf_of_union_node_is_union_of_nfs(tc: TestCase) {
    let (mut tb, vars) = table();
    let (sa, sb) = (spec(&tc, DEPTH), spec(&tc, DEPTH));
    let (a, b) = (build(&mut tb, &vars, &sa), build(&mut tb, &vars, &sb));
    let ab = tb.union(a, b);
    let ba = tb.union(b, a);
    assert_eq!(tb.nf(ab), tb.nf(ba));
}

fn draw_members(tc: &TestCase) -> (Tb, Vec<TyId>) {
    draw_members_in(tc, Vocab::All)
}

fn draw_members_in(tc: &TestCase, vocab: Vocab) -> (Tb, Vec<TyId>) {
    let (mut tb, vars) = table();
    let count = tc.draw(generators::integers::<usize>().max_value(MAX_MEMBERS));
    let members = (0..count)
        .map(|_| {
            let spec = spec_in(tc, DEPTH, vocab);
            build(&mut tb, &vars, &spec)
        })
        .collect();
    (tb, members)
}

#[hegel::test]
fn mk_union_order_independent(tc: TestCase) {
    let (mut tb, members) = draw_members(&tc);
    let mut shuffled = members.clone();
    shuffle(&tc, &mut shuffled);
    assert_eq!(tb.tt.mk_union(&members), tb.tt.mk_union(&shuffled));
}

#[hegel::test]
fn mk_inter_order_independent(tc: TestCase) {
    let (mut tb, members) = draw_members(&tc);
    let mut shuffled = members.clone();
    shuffle(&tc, &mut shuffled);
    assert_eq!(tb.tt.mk_inter(&members), tb.tt.mk_inter(&shuffled));
}

#[hegel::test]
fn mk_union_idempotent(tc: TestCase) {
    let (mut tb, members) = draw_members(&tc);
    let Ext::Ty(once) = tb.tt.mk_union(&members) else {
        return;
    };
    let mut again = members.clone();
    again.push(once);
    assert_eq!(tb.tt.mk_union(&again), Ext::Ty(once));
}

fn ext_nf(tb: &mut Tb, ext: Ext) -> Nf {
    match ext {
        Ext::Bot => Nf::bot(),
        Ext::Top => Nf::top(),
        Ext::Ty(id) => tb.nf(id),
    }
}

/// The canonical constructors build what the normal forms compute.
/// Intersections only over `Vocab::Flat`: a meet of structural members can
/// leave a ⊥ child (`[[a]] ∧ [a]`), which has no `Ty`, so `mk_inter` keeps
/// the members apart where the normal form has `[⊥]`.
fn mk_agrees_in(tc: &TestCase, vocab: Vocab, op: mk::SetOp) {
    let (mut tb, members) = draw_members_in(tc, vocab);
    let built = match op {
        mk::SetOp::Union => tb.tt.mk_union(&members),
        mk::SetOp::Inter => tb.tt.mk_inter(&members),
    };
    let built = ext_nf(&mut tb, built);

    let mut expected = match op {
        mk::SetOp::Union => Nf::bot(),
        mk::SetOp::Inter => Nf::top(),
    };
    for member in members {
        let nf = tb.nf(member);
        expected = match op {
            mk::SetOp::Union => expected.union(&mut tb.tt, &nf),
            mk::SetOp::Inter => expected.inter(&mut tb.tt, &nf),
        };
    }
    assert_eq!(built, expected);
}

#[hegel::test]
fn mk_union_agrees_with_nf_positive(tc: TestCase) {
    mk_agrees_in(&tc, Vocab::Positive, mk::SetOp::Union);
}

#[hegel::test]
fn mk_union_agrees_with_nf_flat(tc: TestCase) {
    mk_agrees_in(&tc, Vocab::Flat, mk::SetOp::Union);
}

#[hegel::test]
fn mk_inter_agrees_with_nf_flat(tc: TestCase) {
    mk_agrees_in(&tc, Vocab::Flat, mk::SetOp::Inter);
}
