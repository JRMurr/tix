// Deferred operators resolve over every member of their operands' types,
// whichever order the members arrived in.

use crate::diagnostic::TixDiagnosticKind;
use crate::tests::{get_check_error, get_inferred_root};

#[track_caller]
fn assert_root(src: &str, expected: &str) {
    assert_eq!(get_inferred_root(src).to_string(), expected);
}

#[track_caller]
fn assert_checks(src: &str) {
    if let Err(diag) = crate::check_source(src) {
        panic!("expected no error, got: {}", diag.kind);
    }
}

#[track_caller]
fn assert_invalid_bin_op(src: &str) {
    let err = get_check_error(src);
    assert!(
        matches!(err, TixDiagnosticKind::InvalidBinOp { .. }),
        "expected an invalid operator error, got: {err}"
    );
}

// ==============================================================================
// Unions: every member, any order
// ==============================================================================

#[test]
fn arith_on_union_keeps_both_branches() {
    assert_root("c: (if c then 1 else 2.0) + 1", "bool -> int | float");
    assert_root("c: (if c then 2.0 else 1) + 1", "bool -> float | int");
}

#[test]
fn arith_on_let_bound_union() {
    assert_root(
        "hiDpi: let scale = if hiDpi then 2 else 1.5; in scale * 10",
        "bool -> int | float",
    );
}

#[test]
fn arith_rejects_any_invalid_member() {
    assert_invalid_bin_op(r#"c: (if c then 1 else "a") + 1"#);
    assert_invalid_bin_op(r#"c: (if c then "a" else 1) + 1"#);
}

#[test]
fn merge_on_union_keeps_both_branches() {
    assert_root(
        r#"c: ((if c then { a = 1; } else { a = "s"; }) // {}).a"#,
        "bool -> int | string",
    );
}

#[test]
fn merge_rhs_union_keeps_else_branch() {
    assert_checks("c: ({ z = 1; } // (if c then { x = 1; } else { y = 2; })).y or 0");
    assert_root(
        "c: ({ z = 1; } // (if c then { x = 1; } else { y = 2; })).z",
        "bool -> int",
    );
}

#[test]
fn merge_checks_every_operand_member() {
    let err = get_check_error("c: (if c then { a = 1; } else 2) // { }");
    assert!(
        matches!(err, TixDiagnosticKind::InvalidAttrMerge { .. }),
        "got: {err}"
    );
}

// ==============================================================================
// Unknown operands
// ==============================================================================

#[test]
fn unresolved_add_shows_operator() {
    assert_root("a: b: a + b", "a -> b -> Add(a, b)");
    assert_root(r#"a: a + "s""#, "a -> Add(a, string)");
    assert_root("a: a + 1", "number -> number");
    assert_root("a: b: a * b", "number -> number -> number");
}

/// The result stays an operator where an expression it flows into is used.
#[test]
fn unresolved_add_through_slots() {
    assert_root("a: b: [(a + b)]", "a -> b -> [Add(a, b)]");
}

#[test]
fn annotated_add_resolves_per_use() {
    let src = r#"
        let
          /** type: add :: a -> b -> Add(a, b) */
          add = throw "add";
        in [ (add 1 2) (add "x" "y") ]
    "#;
    assert_root(src, "[int | string]");
}

// ==============================================================================
// Comparisons
// ==============================================================================

#[test]
fn compare_int_with_float() {
    assert_root("1 < 2.0", "bool");
    assert_root("2.5 >= 1", "bool");
    assert_root("let x = 1; in x < 2.5", "bool");
}

#[test]
fn compare_rejects_mixed_kinds() {
    let err = get_check_error(r#"1 < "a""#);
    assert!(
        matches!(err, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {err}"
    );
}

#[test]
fn compare_lists_elementwise() {
    assert_root("[ 1 ] < [ 2.0 ]", "bool");
    let err = get_check_error(r#"[ 1 ] < [ "a" ]"#);
    assert!(
        matches!(err, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {err}"
    );
}

#[test]
fn compare_in_scheme_checks_uses() {
    let err = get_check_error(r#"let lt = a: b: a < b; in lt 1 "a""#);
    assert!(
        matches!(err, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {err}"
    );
    assert_checks(r#"let lt = a: b: a < b; in [ (lt 1 2.0) (lt "a" "b") ]"#);
}

/// An unresolved `//` in a generalized binding resolves at each use.
#[test]
fn merge_in_scheme_resolves_per_use() {
    let src = r#"
        let f = a: b: a // b;
        in [ (f { x = 1; } { y = "s"; }) (f { z = true; } { }) ]
    "#;
    assert_root(src, "[{ x: int, y: string } | { z: bool }]");
}

// An unresolved result shows through a var it flows into.
#[test]
fn op_result_through_returned_var() {
    let registry = crate::tests::registry_from_tix("val ret :: (a -> b) -> b;");
    let root = crate::tests::get_inferred_root_with_aliases("{ r = ret (x: x + 1); }", &registry);
    assert_eq!(root.to_string(), "{ r: number }");
}

// ==============================================================================
// String coercion
// ==============================================================================

#[test]
fn add_coerces_out_path_record() {
    assert_root(
        r#"let src = { outPath = "/nix/store/x"; name = "x"; }; in src + "/patches""#,
        "string",
    );
    assert_root(
        r#"let src = { outPath = "/nix/store/x"; }; in "${src}" + src"#,
        "string",
    );
}

// An open record may have `outPath`, as in interpolation.
#[test]
fn add_coerces_open_record() {
    assert_root(
        r#"let /** type: src :: { rev: string, ... } */ src = src; in src + "/flake.nix""#,
        "string",
    );
}

mod hegel_tests {
    use hegel::generators;
    use hegel::TestCase;

    const OPERANDS: [&str; 7] = ["1", "2.5", r#""s""#, "./p", "true", "null", "{ a = 1; }"];
    const OPERATORS: [&str; 6] = ["+", "-", "*", "/", "//", "<"];

    fn pick<'a>(tc: &TestCase, items: &[&'a str]) -> &'a str {
        items[tc.draw(generators::integers::<usize>().max_value(items.len() - 1))]
    }

    /// The members of `c: (if c then a else b) op rhs`'s result, or `None`
    /// on an error.
    fn result_members(src: &str) -> Option<Vec<String>> {
        let root = crate::check_source(src).ok()?;
        let module = lang_ast::run_syntax_pipeline(src).module;
        let ty = root.expr_ty(module.entry_expr)?;
        let shown = crate::tests::RootTy::from(ty).to_string();
        let body = shown.strip_prefix("bool -> ")?;
        let mut members: Vec<String> = body.split(" | ").map(str::to_owned).collect();
        members.sort();
        Some(members)
    }

    /// An operator over an `if` gives the same result members, or the same
    /// error, whichever branch comes first.
    #[hegel::test(test_cases = 256)]
    fn operator_on_union_is_order_independent(tc: TestCase) {
        let (a, b, rhs) = (
            pick(&tc, &OPERANDS),
            pick(&tc, &OPERANDS),
            pick(&tc, &OPERANDS),
        );
        let op = pick(&tc, &OPERATORS);

        let first = format!("c: (if c then {a} else {b}) {op} {rhs}");
        let swapped = format!("c: (if c then {b} else {a}) {op} {rhs}");
        assert_eq!(result_members(&first), result_members(&swapped), "{first}");
    }
}
