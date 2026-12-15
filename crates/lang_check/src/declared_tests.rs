//! A binding's doc comment annotation is its declared type: the value is
//! checked against it, and references see it.

use crate::aliases::TypeAliasRegistry;
use crate::diagnostic::TixDiagnosticKind;
use indoc::indoc;

use super::{
    check_multifile_with_aliases, check_str, get_check_error, get_inferred_root, get_name_type,
};

#[track_caller]
fn no_error(src: &str) {
    if let Err(err) = check_str(src).1 {
        panic!("{src}\nunexpected error: {err:?}");
    }
}

#[test]
fn union_annotation_on_value_accepts_member() {
    let src = indoc! {"
        let
          /** type: x :: int | null */
          x = 1;
        in x
    "};
    no_error(src);
    assert_eq!(get_inferred_root(src).to_string(), "int | null");
    assert_eq!(get_name_type(src, "x").to_string(), "int | null");
}

#[test]
fn union_annotation_accepts_record_member() {
    no_error(indoc! {r#"
        let
          /** type: empty :: path | { ... } */
          empty = { _type = "fileset"; };
        in empty
    "#});
}

#[test]
fn functor_record_satisfies_function_annotation() {
    let src = indoc! {"
        let
          /** type: h :: int -> int */
          h = { __functor = self: x: x + 1; };
        in h
    "};
    no_error(src);
    assert_eq!(get_inferred_root(src).to_string(), "int -> int");
}

/// References see the declared type, not the narrower inferred one.
#[test]
fn declared_type_is_binding_type() {
    let src = indoc! {"
        let
          /** type: n :: number */
          n = 1;
        in n
    "};
    assert_eq!(get_inferred_root(src).to_string(), "number");
}

#[test]
fn return_union_annotation_checks_body() {
    let error = get_check_error(indoc! {"
        let
          /** type: g :: int -> { b: string | null } */
          g = x: { b = x; };
        in g
    "});
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );

    let src = indoc! {"
        let
          /** type: g :: int -> { b: string | null } */
          g = x: { b = null; };
        in g
    "};
    assert_eq!(
        get_inferred_root(src).to_string(),
        "int -> { b: string | null }"
    );
}

#[test]
fn param_union_with_type_var_keeps_var() {
    let src = indoc! {r#"
        let
          /** type: f :: (a | null) -> [a] */
          f = x: if x == null then [] else [x];
        in f "s"
    "#};
    assert_eq!(get_inferred_root(src).to_string(), "[string]");

    let src = indoc! {r#"
        let
          /** type: f :: (a | int) -> int */
          f = x: 1;
        in f "s"
    "#};
    assert_eq!(get_inferred_root(src).to_string(), "int");
}

#[test]
fn param_union_with_type_var_cross_file() {
    let (ty, errors, diagnostics) = check_multifile_with_aliases(
        &[
            ("/main.nix", r#"(import /f.nix) "s""#),
            (
                "/f.nix",
                indoc! {"
                let
                  /** type: f :: (a | int) -> int */
                  f = x: 1;
                in f
            "},
            ),
        ],
        &TypeAliasRegistry::default(),
    );
    assert!(errors.is_empty(), "import errors: {errors:?}");
    assert!(diagnostics.is_empty(), "diagnostics: {diagnostics:?}");
    assert_eq!(ty.to_string(), "int");
}

#[test]
fn param_union_with_type_var_displays_var() {
    let src = indoc! {"
        let
          /** type: f :: (a | int) -> int */
          f = x: 1;
        in f
    "};
    assert_eq!(get_name_type(src, "f").to_string(), "(a | int) -> int");
}

/// `T | ~T` is `any` whatever the other members and their order.
#[test]
fn complement_pair_makes_union_any() {
    let root = |ty: &str| {
        let src = format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
        get_inferred_root(&src).to_string()
    };
    let any = root("any");
    assert_eq!(root("~null | null | int"), any);
    assert_eq!(root("int | null | ~null"), any);
    assert_eq!(root("null | null | ~null"), any);
}

/// A closed record whose field may be missing doesn't fit a required one.
#[test]
fn optional_field_annotation_rejects_required_pattern() {
    let src = indoc! {"
        let
          /** type: f :: { a?: int } -> int */
          f = { a }: a;
        in f
    "};
    assert!(
        matches!(get_check_error(src), TixDiagnosticKind::MissingField { .. }),
        "{src}"
    );
}

#[test]
fn optional_field_value_rejects_required_pattern() {
    let src = indoc! {"
        let
          /** type: r :: { a?: int } */
          r = { };
        in ({ a }: a) r
    "};
    assert!(
        matches!(get_check_error(src), TixDiagnosticKind::MissingField { .. }),
        "{src}"
    );
}

#[test]
fn optional_field_fits_pattern_default() {
    no_error(indoc! {"
        let
          /** type: f :: { a?: int } -> int */
          f = { a ? 1 }: a;
        in f { }
    "});
}

/// Nixdoc's `Path` is the primitive, not the alias of a `module path`.
#[test]
fn uppercase_primitive_beats_module_alias() {
    let registry = super::registry_from_tix("module path { val join :: [string] -> string; }");
    let src = indoc! {"
        let
          /** type: f :: Path -> int */
          f = p: builtins.stringLength (toString p);
        in f
    "};
    let ty = super::get_inferred_root_with_aliases(src, &registry);
    assert_eq!(ty.to_string(), "path -> int");
}
