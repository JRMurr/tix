// Narrowing by facts about paths (`x.a`), tags and composed conditions.
// See docs/internal/proposition-narrowing.md.

use indoc::indoc;

use crate::tests::get_inferred_root;

#[track_caller]
fn assert_checks(src: &str) {
    if let Err(diag) = crate::check_source(src) {
        panic!("expected no error, got: {}", diag.kind);
    }
}

#[track_caller]
fn assert_fails(src: &str) {
    assert!(crate::check_source(src).is_err(), "expected an error");
}

#[track_caller]
fn assert_root(src: &str, expected: &str) {
    assert_eq!(get_inferred_root(src).to_string(), expected);
}

// ==============================================================================
// Field paths
// ==============================================================================

#[test]
fn field_not_null_narrows_select() {
    assert_root(
        "x: if x.a != null then x.a.b else 1",
        "{ a: null | { b: a, ... }, ... } -> a | int",
    );
}

#[test]
fn field_not_null_accepts_null_field() {
    assert_checks("let f = x: if x.a != null then x.a.b else 1; in f { a = null; }");
}

#[test]
fn field_is_string_narrows_both_branches() {
    assert_checks(indoc! {"
        let f = x: if builtins.isString x.a then builtins.stringLength x.a else x.a + 1;
        in [ (f { a = \"s\"; }) (f { a = 2; }) ]
    "});
}

#[test]
fn field_guard_still_checks_dead_branch_use() {
    assert_fails(indoc! {"
        let f = x: if builtins.isString x.a then x.a + 1 else 0;
        in f { a = \"s\"; }
    "});
}

#[test]
fn nested_field_path() {
    assert_checks(indoc! {"
        let f = x: if x.a.b != null then builtins.stringLength x.a.b else 0;
        in f { a.b = null; }
    "});
}

#[test]
fn field_has_attr_narrows_select() {
    assert_checks(indoc! {"
        let f = x: x.result ? right && x.result.right;
        in f { result = { wrong = 1; }; }
    "});
}

#[test]
fn field_guard_on_let_bound_record() {
    assert_checks(indoc! {"
        c: let m = if c then { sshKey = null; } else { sshKey = \"k\"; };
        in if m.sshKey != null then builtins.stringLength m.sshKey else 0
    "});
}

#[test]
fn field_guard_in_let_binding_of_branch() {
    assert_checks(indoc! {"
        let f = x: if x.a != null then (let n = builtins.stringLength x.a; in n) else 0;
        in f { a = null; }
    "});
}

// ==============================================================================
// Multi-key `?`
// ==============================================================================

#[test]
fn multi_key_has_attr_then() {
    assert_root(
        "x: if x ? foo.bar then x.foo.bar else 0",
        "({ foo: { bar: a, ... } | ~{ bar: any, ... }, ... } | ~{ foo: any, ... }) -> a | int",
    );
}

#[test]
fn multi_key_has_attr_accepts_missing() {
    assert_checks(
        "let f = x: if x ? foo.bar then x.foo.bar else 0; in [ (f { }) (f { foo = { }; }) ]",
    );
}

#[test]
fn multi_key_has_attr_let_bound_record() {
    assert_checks(indoc! {"
        c: let t = if c then { package = { name = \"n\"; version = \"v\"; }; } else { };
        in if t ? package.name then t.package.version else null
    "});
}

#[test]
fn dynamic_key_has_attr_narrows_prefix() {
    assert_checks(indoc! {r#"
        let f = system: result:
          if result ? defaultPackage.${system} then result.defaultPackage.${system} else null;
        in f "x86_64-linux" { }
    "#});
}

// ==============================================================================
// Composed conditions
// ==============================================================================

#[test]
fn field_guard_survives_and_not_nesting() {
    assert_checks(indoc! {"
        let f = x: if !(x.a == null) && x.b != null then x.a.c + x.b.d else 0;
        in f { a = null; b = null; }
    "});
}
