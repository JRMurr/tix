// ==============================================================================
// Scheme equality across independent inferences
// ==============================================================================
//
// Salsa backdates a query whose new value `Eq`s the old one. For
// `file_signature` that needs two inferences of the same (or export-equivalent)
// source to produce equal `Scheme`s, even though the arenas, TyRef indices
// and inference-time var ids differ.

use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use indoc::indoc;
use lang_ty::Scheme;

use crate::aliases::TypeAliasRegistry;
use crate::{extract_file_signature, CheckBuilder};

pub(crate) fn try_signature_of(src: &str) -> Option<Arc<Scheme>> {
    let result = CheckBuilder::from_source(
        src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    let sig = extract_file_signature(&result)?;
    Some(Scheme::new(sig.scheme.ty()))
}

fn signature_of(src: &str) -> Arc<Scheme> {
    try_signature_of(src).expect("signature")
}

pub(crate) fn hash_of(sig: &Scheme) -> u64 {
    let mut hasher = DefaultHasher::new();
    sig.hash(&mut hasher);
    hasher.finish()
}

fn assert_same(a_src: &str, b_src: &str) {
    let a = signature_of(a_src);
    let b = signature_of(b_src);
    assert_eq!(a, b, "{a} vs {b}");
    assert_eq!(hash_of(&a), hash_of(&b), "{a}");
}

const SOURCES: &[&str] = &[
    "1",
    "x: x",
    "f: g: x: f (g x)",
    "{ a, b ? null }: if b == null then a else b",
    "rec { a = 1; b = a + 1; f = x: x; g = y: f y; }",
    "let fix = f: let x = f x; in x; in fix",
    "x: y: [ x y ]",
    "{ mapAttrs = f: s: builtins.mapAttrs f s; id = x: x; }",
    "x: if builtins.isString x then x else builtins.toString x",
    indoc! {"
        # type Port = int;
        {
            /** type: p :: Port */
            p = 1;
            /** type: f :: Port -> a -> { port: Port, v: a } */
            f = p: v: { port = p; inherit v; };
        }
    "},
    indoc! {"
        # type Tree = { v: a, kids: [Tree] };
        let
            /** type: leaf :: a -> Tree */
            leaf = v: { inherit v; kids = []; };
        in { inherit leaf; }
    "},
];

#[test]
fn reinference_gives_equal_signature() {
    for src in SOURCES {
        assert_same(src, src);
    }
}

/// Edits that do not touch the exported type must not change the signature.
/// These shift arena indices and inference var ids.
#[test]
fn export_preserving_edit_gives_equal_signature() {
    assert_same("x: x", "let unused = { a = 1; b = [ 2 ]; }; in x: x");
    assert_same("f: g: x: f (g x)", "let k = a: b: a; in f: g: x: f (g x)");
    assert_same(
        "{ a = x: x; b = 1; }",
        "let pad = y: z: [ y z ]; in { a = x: x; b = 1; }",
    );
    assert_same("x: y: [ x y ]", "let s = \"s\"; in x: y: [ x y ]");
    assert_same(
        "x: y: z: { c = z; a = x; b = y; }",
        "x: y: z: { a = x; b = y; c = z; }",
    );
}

/// Same-kind union members are ordered by insertion, not by arena indices
/// that padding perturbs (pre-interning `string` before `int`).
#[test]
fn padding_keeps_union_member_order() {
    let unions = [
        r#"b: if b then { a = 1; } else { a = "s"; }"#,
        r#"b: if b then [ 1 ] else [ "s" ]"#,
        r#"b: if b then (x: x + 1) else (x: x + "s")"#,
        "{ a, b }: if a then b else 1",
    ];
    for src in unions {
        assert_same(
            src,
            &format!(r#"let pad = {{ q = "x"; r = 2.0; }}; in {src}"#),
        );
    }

    // Shrunk by hegel: the pad allocates the `null` prim first, and bounds
    // are sorted by allocation, giving `null | bool` instead of `bool | null`.
    let src = "{ a = if true then null else false; }";
    assert_same(src, &format!("let pad = null; in {src}"));
}

#[test]
fn different_exports_differ() {
    let pairs = [
        ("1", "\"s\""),
        ("x: x", "x: 1"),
        ("x: y: x", "x: y: y"),
        ("{ a = 1; }", "{ a = 1; b = 2; }"),
    ];
    for (a, b) in pairs {
        assert_ne!(signature_of(a), signature_of(b), "{a} vs {b}");
    }
}

/// Whether an `Intersection` under `ty` has an `Intersection` member.
fn has_nested_intersection(arena: &lang_ty::SArena, ty: lang_ty::SRef) -> bool {
    use lang_ty::{SNode, TyNode};

    let mut stack = vec![ty];
    let mut seen = std::collections::HashSet::new();
    while let Some(ty) = stack.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if let SNode::Intersection(members) = &arena[ty] {
            if members
                .iter()
                .any(|&m| matches!(arena[m], SNode::Intersection(_)))
            {
                return true;
            }
        }
        arena[ty].for_each_child(&mut |child| stack.push(child));
    }
    false
}

/// A field required by many records is one intersection: a chain of
/// pairwise ones makes var colour refinement take a round per link.
#[test]
fn merged_field_intersection_is_flat() {
    let src = r#"self: { a = self.f 1; b = self.f "x"; c = self.f true; d = self.f null; }"#;
    let result = CheckBuilder::from_source(
        src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    let sig = extract_file_signature(&result).expect("signature");
    let ty = sig.scheme.ty();
    assert!(!has_nested_intersection(&ty.arena, ty.root), "{ty}");
}
