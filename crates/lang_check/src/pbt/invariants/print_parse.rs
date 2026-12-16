//! Print/parse round-trip: `parse(print(t)) == t`.
//!
//! Types come from two sources: `printable_raw_tys` (the printable fragment,
//! including predicates, mapped types and key operators) and inference over
//! generated programs (what `tix stubs infer` prints). The printed text is
//! parsed back in both annotation grammars and compared by `Scheme`.

use comment_parser::{parse_and_collect, parse_tix_file, ParsedTy, TixDeclaration};
use hegel::TestCase;
use lang_ty::hegel_gen::printable_raw_tys;
use lang_ty::raw_ty::intern_raw;
use lang_ty::{OwnedTy, SArena, TypeArena};

use super::{
    flat_signature, has_compound_negation, has_shown_default, programs::program, signature_ty,
};
use crate::aliases::{parsed_ty_to_snode, TypeAliasRegistry};

const DEPTH: u32 = 3;

#[derive(Clone, Copy, Debug)]
enum Grammar {
    /// `val x :: T;` in a `.tix` file.
    Tix,
    /// `type: x :: T` in a doc comment.
    DocComment,
}

fn parse(grammar: Grammar, printed: &str) -> Result<ParsedTy, String> {
    match grammar {
        Grammar::Tix => {
            let file =
                parse_tix_file(&format!("val x :: {printed};")).map_err(|e| e.to_string())?;
            file.declarations
                .into_iter()
                .find_map(|decl| match decl {
                    TixDeclaration::ValDecl { ty, .. } => Some(ty),
                    _ => None,
                })
                .ok_or_else(|| "no val".to_string())
        }
        Grammar::DocComment => {
            let decls =
                parse_and_collect(&format!("type: x :: {printed}")).map_err(|e| e.to_string())?;
            decls
                .into_iter()
                .next()
                .map(|decl| decl.type_expr)
                .ok_or_else(|| "no type line".to_string())
        }
    }
}

/// Print `ty`, parse it back with `grammar`, and compare.
#[track_caller]
fn assert_roundtrips(ty: &OwnedTy, grammar: Grammar, context: &str) {
    assert_roundtrips_with(ty, grammar, &TypeAliasRegistry::new(), context);
}

#[track_caller]
fn assert_roundtrips_with(
    ty: &OwnedTy,
    grammar: Grammar,
    registry: &TypeAliasRegistry,
    context: &str,
) {
    let printed = ty.arena.display(ty.root).to_string();
    let parsed = parse(grammar, &printed)
        .unwrap_or_else(|err| panic!("{grammar:?} rejects printed `{printed}`: {err}\n{context}"));

    let mut nodes = SArena::new();
    let back = parsed_ty_to_snode(&parsed, registry, &mut nodes, 0);
    let back = nodes.intern(back);
    let back = lang_ty::render(&nodes, back);

    let expected = flat_signature(&ty.arena, ty.root);
    let actual = flat_signature(&back.arena, back.root);
    assert_eq!(
        expected, actual,
        "printed: {printed}\nreparsed: {back}\n{context}"
    );
}

fn generated(tc: &TestCase) -> OwnedTy {
    let raw = tc.draw(printable_raw_tys(DEPTH));
    let mut arena = TypeArena::new();
    let root = intern_raw(&mut arena, &raw);
    OwnedTy::new(arena.into(), root)
}

#[hegel::test]
fn generated_type_roundtrips_tix(tc: TestCase) {
    assert_roundtrips(&generated(&tc), Grammar::Tix, "");
}

#[hegel::test]
fn generated_type_roundtrips_doc_comment(tc: TestCase) {
    assert_roundtrips(&generated(&tc), Grammar::DocComment, "");
}

/// An alias prints as its bare name; with the alias declared, the name
/// parses back to the same `Named` type.
#[hegel::test]
fn named_type_roundtrips(tc: TestCase) {
    use lang_ty::raw_ty::RawTy;

    let inner = tc.draw(printable_raw_tys(DEPTH));
    // Free vars in an alias body are generic: fresh at each reference.
    tc.assume(inner.free_type_vars().is_empty());
    let outer = tc.draw(printable_raw_tys(DEPTH));

    let mut arena = TypeArena::new();
    let inner_ref = intern_raw(&mut arena, &inner);
    let tix = format!("type {ALIAS} = {};", arena.display(inner_ref));
    let registry = crate::tests::registry_from_tix(&tix);

    let raw = RawTy::Lambda {
        param: Box::new(RawTy::Named(ALIAS.into(), Box::new(inner))),
        body: Box::new(outer),
    };
    let root = intern_raw(&mut arena, &raw);
    let grammar = tc.draw(hegel::generators::sampled_from(vec![
        Grammar::Tix,
        Grammar::DocComment,
    ]));
    assert_roundtrips_with(&OwnedTy::new(arena.into(), root), grammar, &registry, &tix);
}

const ALIAS: &str = "Alias";

/// What `tix stubs infer` prints for a file parses back to the file's type.
#[hegel::test(test_cases = 200)]
fn inferred_type_roundtrips(tc: TestCase) {
    let src = program(&tc);
    let Some(ty) = signature_ty(&src) else {
        return;
    };
    // Known: `~{..}` and field defaults have no annotation syntax (see the
    // ignored tests below).
    if has_compound_negation(&ty.arena, ty.root) || has_shown_default(&ty.arena, ty.root) {
        return;
    }
    let grammar = tc.draw(hegel::generators::sampled_from(vec![
        Grammar::Tix,
        Grammar::DocComment,
    ]));
    assert_roundtrips(&ty, grammar, &format!("source: {src}"));
}

// ------------------------------------------------------------------------------
// Known counterexamples
// ------------------------------------------------------------------------------

#[test]
#[ignore = "narrowing on `x ? a` prints `~{ a: b, ... }`, which annotations can't negate"]
fn negated_record_roundtrips() {
    let src = "x: if x ? a then x.a else 1";
    let ty = signature_ty(src).expect("signature");
    assert_roundtrips(&ty, Grammar::Tix, src);
}

#[test]
#[ignore = "a defaulted field prints as `b?: b = int`, which annotations can't parse"]
fn field_default_roundtrips() {
    let src = "{ b ? 1 }: b";
    let ty = signature_ty(src).expect("signature");
    assert_roundtrips(&ty, Grammar::Tix, src);
}

#[test]
#[ignore = "an empty `Pick` key set prints as `never`, which the grammar rejects"]
fn empty_pick_roundtrips() {
    use lang_ty::raw_ty::RawTy;
    use lang_ty::KeyOp;

    let raw = RawTy::KeyOp(KeyOp::Pick(Box::new(RawTy::TyVar(1)), Default::default()));
    let mut arena = TypeArena::new();
    let root = intern_raw(&mut arena, &raw);
    assert_roundtrips(&OwnedTy::new(arena.into(), root), Grammar::Tix, "");
}

/// Two `Partial(a)` whose identity mappers have their own locals: equal
/// types, but the parser gives every mapper the same locals, and signatures
/// compare locals as free vars.
#[test]
#[ignore = "mapper-local vars are compared as free vars, so alpha-equivalent maps differ"]
fn distinct_mapper_locals_roundtrip() {
    use lang_ty::raw_ty::RawTy;
    use lang_ty::MapMods;

    let partial = |key, value| RawTy::Map {
        src: Box::new(RawTy::TyVar(1)),
        mapper: Box::new(RawTy::Lambda {
            param: Box::new(RawTy::TyVar(key)),
            body: Box::new(RawTy::Lambda {
                param: Box::new(RawTy::TyVar(value)),
                body: Box::new(RawTy::TyVar(value)),
            }),
        }),
        mods: MapMods::AllOptional,
    };
    let raw = RawTy::Lambda {
        param: Box::new(partial(2, 3)),
        body: Box::new(partial(4, 5)),
    };
    let mut arena = TypeArena::new();
    let root = intern_raw(&mut arena, &raw);
    assert_roundtrips(&OwnedTy::new(arena.into(), root), Grammar::Tix, "");
}

/// What `tix stubs infer` prints for `src` parses back to its type.
#[track_caller]
fn assert_source_roundtrips(src: &str) {
    let ty = signature_ty(src).expect("signature");
    assert_roundtrips(&ty, Grammar::Tix, src);
}

#[test]
#[ignore = "`uri` prints as a keyword the grammar reads as a type variable"]
fn uri_roundtrips() {
    assert_source_roundtrips("{ u = http://example.com; }");
}

#[test]
#[ignore = "non-identifier field names print bare: `{ a.b: int }`"]
fn quoted_field_roundtrips() {
    assert_source_roundtrips(r#"{ "a.b" = 1; }"#);
}

#[test]
#[ignore = "a field named `_` prints as `_: int`, which reads back as a dynamic field"]
fn underscore_field_roundtrips() {
    assert_source_roundtrips(r#"{ "_" = 1; }"#);
}

#[test]
#[ignore = "lowering turns types nested past depth 20 into a fresh var"]
fn deep_type_roundtrips() {
    let params: String = (0..22).map(|i| format!("a{i}: ")).collect();
    assert_source_roundtrips(&format!("x: {params}x + 1"));
}
