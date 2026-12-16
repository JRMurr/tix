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
// `x.a or d`
// ==============================================================================

#[test]
fn select_default_sees_missing_field() {
    assert_checks(indoc! {"
        c: let r = if c then { value = 1; } else { error = \"e\"; };
        in r.value or (throw r.error)
    "});
}

#[test]
fn select_default_null_comparison() {
    assert_checks(
        r#"let f = r: if r.e or null != null then r.e.message else "ok"; in f { e = null; }"#,
    );
}

#[test]
fn select_default_null_eq_else() {
    assert_checks(indoc! {"
        c: let s = if c then { readers = [ 1 ]; } else { };
        in if (s.readers or null) == null then [ ] else s.readers
    "});
}

// ==============================================================================
// Tags
// ==============================================================================

#[test]
fn string_tag_narrows_record() {
    assert_root(
        indoc! {r#"
            c: let r = if c then { type = "a"; value = 1; } else { type = "b"; error = "e"; };
            in if r.type == "a" then r.value else r.error
        "#},
        "bool -> int | string",
    );
}

#[test]
fn string_tag_with_default() {
    assert_checks(indoc! {r#"
        let load = m: if m._type or "module" == "module" then 1 else if m._type == "if" then 2 else 3;
        in load { }
    "#});
}

#[test]
fn string_tag_in_list_elements() {
    assert_checks(indoc! {r#"
        let ls = [ { kind = "endpoint"; path = "/p"; } { kind = "port"; port = 1; } ];
        in map (l: if l.kind == "endpoint" then l.path else toString l.port) ls
    "#});
}

// ==============================================================================
// Composed conditions
// ==============================================================================

#[test]
fn implication_narrows_rhs() {
    assert_checks("let f = x: x != null -> x.a == 1; in f null");
}

#[test]
fn or_throw_narrows_assert() {
    assert_checks(
        r#"let f = x: assert x != null || throw "no"; builtins.stringLength x; in f null"#,
    );
}

#[test]
fn let_bound_condition_narrows() {
    assert_checks(
        "let f = x: let isEmpty = x == null; in if isEmpty then 0 else x.base; in f null",
    );
}

#[test]
fn inherited_predicate_alias_narrows() {
    assert_checks(indoc! {"
        { lib }:
        let
          inherit (lib) isString;
          f = value: if isString value then builtins.stringLength value else 0;
        in f null
    "});
}

#[test]
fn field_guard_survives_and_not_nesting() {
    assert_checks(indoc! {"
        let f = x: if !(x.a == null) && x.b != null then x.a.c + x.b.d else 0;
        in f { a = null; b = null; }
    "});
}

// ==============================================================================
// Narrowing by a union
// ==============================================================================

#[test]
fn union_predicate_narrows_then() {
    assert_checks(indoc! {"
        let inherit (builtins) isInt isString;
        p = v: isInt v || isString v;
        f = x: if p x then (if isString x then x else x + 1) else 0; in f true
    "});
}

#[test]
fn string_tag_narrows_declared_union_param() {
    assert_checks(indoc! {r#"
        let
          /** type: area :: { type: "circle", radius: int } | { type: "rect", width: int } -> int */
          area = shape: if shape.type == "circle" then shape.radius else shape.width;
        in area { type = "rect"; width = 2; }
    "#});
}

#[test]
fn string_tag_else_on_open_record() {
    assert_checks(indoc! {r#"
        let
          /** type: user :: { ... } */
          user = { };
        in
        if user.name != "root" then user.home else null
    "#});
}

// ==============================================================================
// Let-bound values
// ==============================================================================

// A param flows into the binding's expression slot, the narrowed branch
// constrains its name slot: the signature must read both.
#[test]
fn narrowed_let_keeps_param_flowing_in() {
    assert_root(
        "x: a: let v = if x then a else null; in if v != null then v.foo else 0",
        "bool -> (null | { foo: a, ... }) -> a | int",
    );
}

// ==============================================================================
// Higher-order predicates
// ==============================================================================

#[test]
fn filter_not_null_drops_null() {
    assert_checks(indoc! {r#"
        let f = s: if s == "" then null else { name = s; };
        in map (d: d.name) (builtins.filter (x: x != null) (map f [ "a" "" ]))
    "#});
}

#[test]
fn filter_has_field_narrows_elements() {
    assert_checks(indoc! {r#"
        let deps = [ { name = "a"; } { name = "b"; rename = "c"; } ];
        in map (d: d.rename) (builtins.filter (d: d ? rename) deps)
    "#});
}

#[test]
fn filter_by_builtin_predicate() {
    assert_root(r#"builtins.filter builtins.isString [ 1 "a" ]"#, "[string]");
}

#[test]
fn filter_by_plain_function_keeps_elements() {
    assert_root("builtins.filter (x: x > 1) [ 1 2 ]", "[int]");
}

#[test]
fn filter_by_field_test_narrows_field() {
    assert_checks(indoc! {r#"
        let ps = [ { config = null; } { config = "a"; } ];
        in builtins.concatStringsSep "\n" (map (p: p.config) (builtins.filter (p: p.config != null) ps))
    "#});
}

#[test]
fn field_test_is_a_record_predicate() {
    assert_root(
        "p: p.config != null",
        "{ config: a, ... } -> _ is { config: ~null, ... }",
    );
}

// ==============================================================================
// Conditional attribute names
// ==============================================================================

// A binding whose name is `null` is omitted, its value never evaluated.
#[test]
fn null_key_guard_narrows_value() {
    assert_checks(indoc! {r#"
        let f = p: { ${if p ? override then "override" else null} = p.override; };
        in f { }
    "#});
}

#[test]
fn null_key_in_then_narrows_by_else() {
    assert_checks(indoc! {r#"
        let f = p: { ${if p.x == null then null else "x"} = p.x + 1; };
        in f { x = null; }
    "#});
}

#[test]
fn null_key_guard_narrows_nested_let() {
    assert_checks(indoc! {r#"
        let f = p: { ${if p ? o then "o" else null} = let o = p.o; in o; };
        in f { }
    "#});
}

// ==============================================================================
// Let-bindings used only under a guard
// ==============================================================================

// A `let` value is evaluated only where it is used: if every use is under a
// guard, so is the value.
#[test]
fn binding_used_only_under_guard_is_narrowed() {
    assert_checks(
        r#"c: let u = if c then null else "a"; r = u; in if u != null then "${r}" else """#,
    );
}

#[test]
fn binding_used_under_guard_in_another_binding() {
    assert_checks(indoc! {r#"
        { shell ? null }:
        let
          maybeImport = obj: if builtins.isPath obj then import obj else obj;
          shell_ = maybeImport shell;
          outputs = system: if shell != null then { devShell = shell_ { inherit system; }; } else { };
        in outputs "x86_64-linux"
    "#});
}

#[test]
fn guard_reaches_bindings_through_guarded_binding() {
    assert_checks(indoc! {r#"
        let
          base = null;
          tree = base.components;
          result = [ tree ];
          empty = base == null;
        in if empty then [ ] else result
    "#});
}

#[test]
fn binding_also_used_unguarded_is_not_narrowed() {
    assert_fails(indoc! {r#"
        c: let u = if c then null else { a = 1; }; r = u.a; in [ (if u != null then r else 0) r ]
    "#});
}

#[test]
fn binding_used_only_under_guard_selects_field() {
    assert_checks(
        "c: let u = if c then null else { a = 1; }; r = u.a; in if u != null then r else 0",
    );
}
