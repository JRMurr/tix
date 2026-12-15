//! Hegel generators shared across crates (see `raw_ty` for the `RawTy` tree).
//!
//! Enabled under `cfg(test)` or the `hegel_support` feature so downstream
//! crates' tests can reuse them.

use std::collections::BTreeMap;

use hegel::generators::{self, Generator};
use hegel::TestCase;
use smol_str::SmolStr;

use crate::raw_ty::RawTy;
use crate::{KeyOp, KeySet, MapMods, PrimitiveTy};

/// Primitives that have a Nix literal form. `Path`/`Uri` are excluded because
/// the Nix-text generators have no literal for them; `Number` is synthetic.
pub const LITERAL_PRIMS: [PrimitiveTy; 5] = [
    PrimitiveTy::Null,
    PrimitiveTy::Bool,
    PrimitiveTy::Int,
    PrimitiveTy::Float,
    PrimitiveTy::String,
];

/// Every `PrimitiveTy` variant, including synthetic `Number`.
pub const ALL_PRIMS: [PrimitiveTy; 8] = [
    PrimitiveTy::Null,
    PrimitiveTy::Bool,
    PrimitiveTy::Int,
    PrimitiveTy::Float,
    PrimitiveTy::String,
    PrimitiveTy::Path,
    PrimitiveTy::Uri,
    PrimitiveTy::Number,
];

#[hegel::composite]
pub fn prims(tc: &TestCase) -> PrimitiveTy {
    tc.draw(generators::sampled_from(LITERAL_PRIMS.to_vec()))
}

#[hegel::composite]
pub fn all_prims(tc: &TestCase) -> PrimitiveTy {
    tc.draw(generators::sampled_from(ALL_PRIMS.to_vec()))
}

#[hegel::composite]
pub fn idents(tc: &TestCase) -> SmolStr {
    tc.draw(generators::from_regex(r"_pbt_[a-zA-Z0-9_]{1,10}").map(SmolStr::from))
}

/// Text of a literal string type, including characters display must escape.
#[hegel::composite]
pub fn str_lits(tc: &TestCase) -> SmolStr {
    tc.draw(
        generators::from_regex(r#"[ab"\\. ]{0,4}"#)
            .fullmatch(true)
            .map(SmolStr::from),
    )
}

/// Recursive `RawTy` generator. `depth` bounds nesting; branch weights match
/// `arbitrary::arb_raw_ty`. Draws lean toward leaves so trees stay small.
#[hegel::composite]
pub fn raw_tys(tc: &TestCase, depth: u32) -> RawTy {
    // Leaf weights: 8 prim / 1 tyvar / 1 top / 1 bottom / 1 literal string.
    const LEAF_WEIGHT: u32 = 12;
    // Node weights: 3 list / 3 lambda / 3 attrset / 2 union / 2 inter / 1 neg / 1 named.
    const NODE_WEIGHT: u32 = 15;
    const MAX_SET_MEMBERS: usize = 4;
    const MAX_FIELDS: usize = 4;

    let total = if depth == 0 {
        LEAF_WEIGHT
    } else {
        LEAF_WEIGHT + NODE_WEIGHT
    };
    let pick = tc.draw(generators::integers::<u32>().max_value(total - 1));

    match pick {
        0..=7 => RawTy::Primitive(tc.draw(prims())),
        8 => RawTy::TyVar(tc.draw(generators::integers::<u32>().min_value(1).max_value(8))),
        9 => RawTy::Top,
        10 => RawTy::Bottom,
        11 => RawTy::StrLit(tc.draw(str_lits())),
        12..=14 => RawTy::List(Box::new(tc.draw(raw_tys(depth - 1)))),
        15..=17 => RawTy::Lambda {
            param: Box::new(tc.draw(raw_tys(depth - 1))),
            body: Box::new(tc.draw(raw_tys(depth - 1))),
        },
        18..=20 => {
            let names: Vec<SmolStr> =
                tc.draw(generators::vecs(idents()).max_size(MAX_FIELDS).unique(true));
            let mut fields = BTreeMap::new();
            for name in names {
                fields.insert(name, tc.draw(raw_tys(depth - 1)));
            }
            RawTy::AttrSet(fields)
        }
        21..=22 => RawTy::Union(
            tc.draw(
                generators::vecs(raw_tys(depth - 1))
                    .min_size(2)
                    .max_size(MAX_SET_MEMBERS),
            ),
        ),
        23..=24 => RawTy::Intersection(
            tc.draw(
                generators::vecs(raw_tys(depth - 1))
                    .min_size(2)
                    .max_size(MAX_SET_MEMBERS),
            ),
        ),
        25 => RawTy::Neg(Box::new(tc.draw(raw_tys(depth - 1)))),
        26 => RawTy::Named(tc.draw(idents()), Box::new(tc.draw(raw_tys(depth - 1)))),
        _ => unreachable!("pick < total"),
    }
}

/// In-place Fisher-Yates shuffle driven by drawn indices, so the permutation
/// shrinks like any other value.
pub fn shuffle<T>(tc: &TestCase, items: &mut [T]) {
    for i in (1..items.len()).rev() {
        let j = tc.draw(generators::integers::<usize>().max_value(i));
        items.swap(i, j);
    }
}

/// Recursively shuffle every Union/Intersection member list.
pub fn shuffle_set_ops(tc: &TestCase, ty: &mut RawTy) {
    match ty {
        RawTy::Union(members) | RawTy::Intersection(members) => {
            shuffle(tc, members);
            for m in members {
                shuffle_set_ops(tc, m);
            }
        }
        RawTy::List(inner) | RawTy::Neg(inner) | RawTy::Named(_, inner) | RawTy::Pred(inner) => {
            shuffle_set_ops(tc, inner)
        }
        RawTy::Lambda { param, body } => {
            shuffle_set_ops(tc, param);
            shuffle_set_ops(tc, body);
        }
        RawTy::Map { src, mapper, .. } => {
            shuffle_set_ops(tc, src);
            shuffle_set_ops(tc, mapper);
        }
        RawTy::KeyOp(op) => {
            for arg in op.args_mut() {
                shuffle_set_ops(tc, arg);
            }
        }
        RawTy::AttrSet(fields) => {
            for v in fields.values_mut() {
                shuffle_set_ops(tc, v);
            }
        }
        RawTy::TyVar(_) | RawTy::Primitive(_) | RawTy::StrLit(_) | RawTy::Top | RawTy::Bottom => {}
    }
}

// ------------------------------------------------------------------------------
// Printable types: the fragment the type printer and the annotation grammar share
// ------------------------------------------------------------------------------

/// Primitives with a keyword in the annotation grammar (no `Uri`).
pub const KEYWORD_PRIMS: [PrimitiveTy; 7] = [
    PrimitiveTy::Null,
    PrimitiveTy::Bool,
    PrimitiveTy::Int,
    PrimitiveTy::Float,
    PrimitiveTy::String,
    PrimitiveTy::Path,
    PrimitiveTy::Number,
];

/// Field names of generated key sets and records.
const KEY_NAMES: [&str; 4] = ["a", "b", "c", "d"];

/// Highest generated type variable id.
const MAX_VAR: u32 = 6;

fn ty_var(tc: &TestCase) -> RawTy {
    RawTy::TyVar(
        tc.draw(
            generators::integers::<u32>()
                .min_value(1)
                .max_value(MAX_VAR),
        ),
    )
}

fn lambda(param: RawTy, body: RawTy) -> RawTy {
    RawTy::Lambda {
        param: Box::new(param),
        body: Box::new(body),
    }
}

/// A non-empty key set. An empty one prints as `never`, which the grammar
/// rejects as a key set.
fn key_set(tc: &TestCase) -> KeySet {
    let mut keys: KeySet = KEY_NAMES
        .iter()
        .filter(|_| tc.draw(generators::booleans()))
        .map(|&key| SmolStr::from(key))
        .collect();
    if keys.is_empty() {
        keys.insert(tc.draw(generators::sampled_from(KEY_NAMES.to_vec())).into());
    }
    keys
}

/// An atom `~` may apply to: a primitive, literal string or type variable.
fn negatable(tc: &TestCase) -> RawTy {
    match tc.draw(generators::integers::<u8>().max_value(2)) {
        0 => RawTy::Primitive(tc.draw(generators::sampled_from(KEYWORD_PRIMS.to_vec()))),
        1 => RawTy::StrLit(tc.draw(str_lits())),
        _ => ty_var(tc),
    }
}

/// Mapper-local vars of `Map(r, k -> a -> T)`, shared by every `Map`: the
/// printer names them by id and the parser by name, so sharing round-trips.
const KEY_VAR: u32 = MAX_VAR + 1;
const VALUE_VAR: u32 = MAX_VAR + 2;
/// Locals of the identity mapper of `Partial`/`Required`. Display hides that
/// mapper and the parser gives every one the same locals, so they are shared
/// too, and never with a `Map`'s.
const IDENTITY_KEY_VAR: u32 = MAX_VAR + 3;
const IDENTITY_VALUE_VAR: u32 = MAX_VAR + 4;

/// `Map(v, k -> a -> T)`, or `Partial(v)`/`Required(v)` (identity mapper).
/// The source is a variable: a record source is reduced when interned, so it
/// would never be printed as `Map`.
fn map_ty(tc: &TestCase, depth: u32) -> RawTy {
    let mods = tc.draw(generators::sampled_from(vec![
        MapMods::Keep,
        MapMods::AllOptional,
        MapMods::AllRequired,
    ]));
    let (key, value) = match mods {
        MapMods::Keep => (KEY_VAR, VALUE_VAR),
        MapMods::AllOptional | MapMods::AllRequired => (IDENTITY_KEY_VAR, IDENTITY_VALUE_VAR),
    };
    let body = match mods {
        MapMods::AllOptional | MapMods::AllRequired => RawTy::TyVar(value),
        MapMods::Keep => match tc.draw(generators::integers::<u8>().max_value(2)) {
            0 => tc.draw(printable_raw_tys(depth - 1)),
            1 => RawTy::List(Box::new(RawTy::TyVar(value))),
            _ => RawTy::Union(vec![
                RawTy::TyVar(value),
                tc.draw(printable_raw_tys(depth - 1)),
            ]),
        },
    };
    let mapper = lambda(RawTy::TyVar(key), lambda(RawTy::TyVar(value), body));
    RawTy::Map {
        src: Box::new(ty_var(tc)),
        mapper: Box::new(mapper),
        mods,
    }
}

/// A key operator over a variable record (concrete ones reduce when interned).
fn key_op_ty(tc: &TestCase, depth: u32) -> RawTy {
    let src = Box::new(ty_var(tc));
    let op = match tc.draw(generators::integers::<u8>().max_value(3)) {
        0 => KeyOp::Keys(src),
        1 => KeyOp::Pick(src, key_set(tc)),
        2 => KeyOp::Omit(src, key_set(tc)),
        _ => KeyOp::Record {
            keys: src,
            value: Box::new(tc.draw(printable_raw_tys(depth - 1))),
        },
    };
    RawTy::KeyOp(op)
}

/// Types the printer emits and the annotation grammar reads back: like
/// `raw_tys`, plus predicates (as lambda bodies only), `Map`/`Partial`/
/// `Required` and key operators; negation only on atoms; no `Named` (it
/// prints as the bare alias name) and no `Uri` (no keyword).
#[hegel::composite]
pub fn printable_raw_tys(tc: &TestCase, depth: u32) -> RawTy {
    // Leaf weights: 6 prim / 2 tyvar / 1 top / 1 bottom / 1 literal string.
    const LEAF_WEIGHT: u32 = 11;
    // Node weights: 2 list / 2 lambda / 1 predicate / 2 attrset / 2 union /
    // 2 inter / 1 neg / 1 map / 1 key op.
    const NODE_WEIGHT: u32 = 14;
    const MAX_SET_MEMBERS: usize = 3;
    const MAX_FIELDS: usize = 3;

    let total = if depth == 0 {
        LEAF_WEIGHT
    } else {
        LEAF_WEIGHT + NODE_WEIGHT
    };
    let pick = tc.draw(generators::integers::<u32>().max_value(total - 1));
    let inner = || tc.draw(printable_raw_tys(depth - 1));
    let members = || {
        tc.draw(
            generators::vecs(printable_raw_tys(depth - 1))
                .min_size(2)
                .max_size(MAX_SET_MEMBERS),
        )
    };

    match pick {
        0..=5 => RawTy::Primitive(tc.draw(generators::sampled_from(KEYWORD_PRIMS.to_vec()))),
        6..=7 => ty_var(tc),
        8 => RawTy::Top,
        9 => RawTy::Bottom,
        10 => RawTy::StrLit(tc.draw(str_lits())),
        11..=12 => RawTy::List(Box::new(inner())),
        13..=14 => lambda(inner(), inner()),
        15 => lambda(inner(), RawTy::Pred(Box::new(inner()))),
        16..=17 => {
            let names: Vec<SmolStr> =
                tc.draw(generators::vecs(idents()).max_size(MAX_FIELDS).unique(true));
            RawTy::AttrSet(names.into_iter().map(|name| (name, inner())).collect())
        }
        18..=19 => RawTy::Union(members()),
        20..=21 => RawTy::Intersection(members()),
        22 => RawTy::Neg(Box::new(negatable(tc))),
        23 => map_ty(tc, depth),
        24 => key_op_ty(tc, depth),
        _ => unreachable!("pick < total"),
    }
}
