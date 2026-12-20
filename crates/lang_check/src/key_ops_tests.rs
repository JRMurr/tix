// ==============================================================================
// Key operators: `Keys(R)`, `Pick(R, K)`, `Omit(R, K)`, `Record(K, T)`
// ==============================================================================

use super::*;

#[track_caller]
fn root(tix: &str, nix: &str) -> String {
    let registry = registry_from_tix(tix);
    get_inferred_root_with_aliases(nix, &registry).to_string()
}

#[track_caller]
fn checks(tix: &str, nix: &str) -> bool {
    let registry = registry_from_tix(tix);
    check_str_with_aliases(nix, &registry).1.is_ok()
}

/// The type of `g` shown, reparsed as a stub and shown again.
#[track_caller]
fn assert_round_trips(tix: &str) {
    let shown = root(tix, "g");
    let reshown = root(&format!("val g :: {shown};"), "g");
    assert_eq!(shown, reshown);
}

// ---- Keys ----

#[test]
fn keys_concrete() {
    let cases = [
        ("Keys({ a: int, b?: string })", r#""a" | "b""#),
        ("Keys({ a: int, ... })", "string"),
        ("Keys({ a: int, _: int })", "string"),
    ];
    for (ty, expected) in cases {
        assert_eq!(root(&format!("val k :: {ty};"), "k"), expected, "{ty}");
    }

    // No keys: ⊥, interned like `never`.
    assert_eq!(
        root("val k :: Keys({});", "k"),
        root("val k :: never;", "k")
    );
}

const NAMES: &str = "val names :: r -> [Keys(r)];";

#[test]
fn keys_var_display() {
    assert_eq!(root(NAMES, "names { x = 1; y = 2; }"), r#"["x" | "y"]"#);
    assert_eq!(
        root(NAMES, "names { x = 1; } ++ names { y = 2; }"),
        r#"["x" | "y"]"#
    );
}

#[test]
fn keys_var_into_literals() {
    let tix = format!("{NAMES} val onlyAB :: [\"a\" | \"b\"] -> int;");
    assert!(checks(&tix, "onlyAB (names { a = 1; })"));
    assert!(!checks(&tix, "onlyAB (names { c = 1; })"));
}

#[test]
fn keys_var_into_string() {
    let tix = format!("{NAMES} val join :: [string] -> string;");
    assert!(checks(&tix, "join (names { a = 1; })"));
}

/// Keys are strings: never ints.
#[test]
fn keys_var_into_int() {
    let tix = format!("{NAMES} val sum :: [int] -> int;");
    assert!(!checks(&tix, "sum (names { a = 1; })"));
}

#[test]
fn keys_round_trips() {
    assert_round_trips("val g :: r -> [Keys(r)];");
}

#[test]
fn keys_via_module() {
    let tix = "module lib { val names :: r -> [Keys(r)]; }";
    let nix = indoc! {"
        let
            /** type: lib :: Lib */
            lib = import ./lib.nix;
        in { a = lib.names { x = 1; }; b = lib.names { y = 1; }; }
    "};
    assert_eq!(root(tix, nix), r#"{ a: ["x"], b: ["y"] }"#);
}

#[test]
fn keys_cross_file() {
    let registry = registry_from_tix(NAMES);
    let (ty, errors, _) = check_multifile_with_aliases(
        &[
            ("/main.nix", "(import /lib.nix) { x = 1; }"),
            ("/lib.nix", "names"),
        ],
        &registry,
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(ty.to_string(), r#"["x"]"#);
}

// ---- Pick / Omit on concrete records ----

#[test]
fn pick_omit_concrete() {
    let r = "{ a: int, b?: string, c: bool }";
    let cases = [
        (format!(r#"Pick({r}, "a" | "b")"#), "{ a: int, b?: string }"),
        (format!(r#"Omit({r}, "a")"#), "{ b?: string, c: bool }"),
        // A key the record lacks is dropped.
        (format!(r#"Pick({r}, "a" | "z")"#), "{ a: int }"),
        (
            format!(r#"Omit({r}, "z")"#),
            "{ a: int, b?: string, c: bool }",
        ),
        // Open records: a picked key may be in the rest.
        // `any` is interned as a fresh variable, shown as one.
        (
            r#"Pick({ a: int, ... }, "a" | "b")"#.into(),
            "{ a: int, b?: a }",
        ),
        (
            r#"Omit({ a: int, b: int, ... }, "a")"#.into(),
            "{ b: int, ... }",
        ),
        (r#"Pick({ _: int }, "a")"#.into(), "{ a?: int }"),
        (r#"Omit({ a: int, _: int }, "a")"#.into(), "{ _: int }"),
        (r#"Pick(Partial({ a: int }), "a")"#.into(), "{ a?: int }"),
    ];
    for (ty, expected) in cases {
        assert_eq!(root(&format!("val p :: {ty};"), "p"), expected, "{ty}");
    }
}

#[test]
fn pick_keys_alias() {
    let tix = indoc! {r#"
        type Secret = "password" | "token";
        val strip :: Omit({ user: string, password: string, token: string }, Secret);
    "#};
    assert_eq!(root(tix, "strip"), "{ user: string }");
}

#[test]
fn pick_keys_from_keys() {
    let tix = r#"val p :: Pick({ a: int, b: int, c: int }, Keys({ a: bool, b: bool }));"#;
    assert_eq!(root(tix, "p"), "{ a: int, b: int }");
}

// ---- Pick / Omit on variables ----

const OMIT_A: &str = r#"val omitA :: r -> Omit(r, "a");"#;
const PICK_A: &str = r#"val pickA :: r -> Pick(r, "a" | "b");"#;

#[test]
fn omit_var() {
    assert_eq!(
        root(OMIT_A, r#"omitA { a = 1; b = "s"; }"#),
        "{ b: string }"
    );
    assert_eq!(root(OMIT_A, "(omitA { a = 1; b = 2; }).b"), "int");
    assert!(!checks(OMIT_A, "(omitA { a = 1; b = 2; }).a"));
}

#[test]
fn pick_var() {
    assert_eq!(root(PICK_A, r#"pickA { a = 1; c = "s"; }"#), "{ a: int }");
    assert_eq!(root(PICK_A, "(pickA { a = 1; c = 2; }).a"), "int");
    assert!(!checks(PICK_A, "(pickA { a = 1; c = 2; }).c"));
}

#[test]
fn pick_var_into_closed() {
    let tix = format!("{PICK_A} val needA :: {{ a: int }} -> int;");
    assert!(checks(&tix, "needA (pickA { a = 1; c = 2; })"));
    assert!(!checks(&tix, "needA (pickA { c = 2; })"));
    assert!(!checks(&tix, "needA (pickA { a = \"s\"; })"));
}

#[test]
fn omit_var_into_closed() {
    let tix = format!("{OMIT_A} val needB :: {{ b: int }} -> int;");
    assert!(checks(&tix, "needB (omitA { a = 1; b = 2; })"));
    assert!(!checks(&tix, "needB (omitA { a = 1; b = 2; c = 3; })"));
    assert!(!checks(&tix, "needB (omitA { b = \"s\"; })"));
}

/// Omitted keys can't be required downstream.
#[test]
fn omit_var_omitted_key_required() {
    let tix = format!("{OMIT_A} val needA :: {{ a: int, ... }} -> int;");
    assert!(!checks(&tix, "needA (omitA { a = 1; })"));
}

#[test]
fn pick_omit_round_trip() {
    assert_round_trips(r#"val g :: r -> Omit(r, "x" | "y");"#);
    assert_round_trips(r#"val g :: r -> Pick(r, "x");"#);
}

#[test]
fn pick_via_module() {
    let tix = r#"module lib { val omitA :: r -> Omit(r, "a"); }"#;
    let nix = indoc! {"
        let
            /** type: lib :: Lib */
            lib = import ./lib.nix;
        in { x = lib.omitA { a = 1; b = 2; }; y = lib.omitA { a = 1; c = true; }; }
    "};
    assert_eq!(root(tix, nix), "{ x: { b: int }, y: { c: bool } }");
}

// ---- Diagnostics ----

#[test]
fn pick_non_literal_keys_rejected() {
    for ty in [
        "Pick(r, string)",
        "Omit(r, k)",
        "Pick(r, { a: int })",
        r#"Pick(r, "a" | int)"#,
    ] {
        let src = format!("let\n  /** type: f :: r -> {ty} */\n  f = x: x;\nin f");
        let diags = collect_diagnostics(&src);
        assert!(
            diags.iter().any(|d| matches!(
                &d.kind,
                TixDiagnosticKind::AnnotationParseError { name, .. } if name.as_deref() == Some("f")
            )),
            "{ty}: expected AnnotationParseError, got {:?}",
            diags.iter().map(|d| &d.kind).collect::<Vec<_>>()
        );
    }
}

/// An alias that is not a literal union degrades to an unchecked type.
#[test]
fn pick_non_literal_alias_degrades() {
    let tix = indoc! {"
        type K = string;
        val p :: Pick({ a: int }, K);
    "};
    let registry = registry_from_tix(tix);
    assert!(check_str_with_aliases("p.a", &registry).1.is_ok());
}

// ---- Record ----

#[test]
fn record_concrete() {
    let cases = [
        (r#"Record("a" | "b", int)"#, "{ a: int, b: int }"),
        ("Record(string, int)", "{ _: int }"),
        (r#"Record(Keys({ x: bool }), [int])"#, "{ x: [int] }"),
    ];
    for (ty, expected) in cases {
        assert_eq!(root(&format!("val r :: {ty};"), "r"), expected, "{ty}");
    }
}

const GEN: &str = "val gen :: [k] -> (k -> a) -> Record(k, a);";

#[test]
fn record_var_keeps_literal_keys() {
    assert_eq!(root(GEN, r#"gen [ "a" "b" ] (n: 1)"#), "{ a: int, b: int }");
    assert_eq!(root(GEN, r#"(gen [ "a" "b" ] (n: 1)).a"#), "int");
}

#[test]
fn record_var_non_literal_keys() {
    assert_eq!(root(GEN, r#"gen [ ("a" + "b") ] (n: 1)"#), "{ _: int }");
}

/// A closed supertype bounds the keys.
#[test]
fn record_var_into_closed() {
    let tix = format!("{GEN} val needA :: {{ a: int }} -> int;");
    assert!(checks(&tix, r#"needA (gen [ "a" ] (n: 1))"#));
    assert!(!checks(&tix, r#"needA (gen [ "a" "b" ] (n: 1))"#));
    assert!(!checks(&tix, r#"needA (gen [ "a" ] (n: "s"))"#));
}

#[test]
fn record_round_trips() {
    assert_round_trips("val g :: [k] -> (k -> a) -> Record(k, a);");
}

// ---- Builtins ----

#[test]
fn builtin_attr_names_keys() {
    let ty = get_inferred_root("builtins.attrNames { x = 1; y = 2; }");
    assert_eq!(ty.to_string(), r#"["x" | "y"]"#);
}

#[test]
fn builtin_attr_names_requires_attrset() {
    assert!(check_str("builtins.attrNames 1").1.is_err());
}

/// Keys of an unknown record are still strings for operators.
#[test]
fn builtin_attr_names_of_param_are_strings() {
    let nix = "x: builtins.sort (a: b: a < b) (builtins.attrNames x)";
    assert!(check_str(nix).1.is_ok());
    let nix = r#"x: map (n: n + "!") (builtins.attrNames x)"#;
    assert!(check_str(nix).1.is_ok());
}

#[test]
fn builtin_list_to_attrs_literal_names() {
    let nix = r#"builtins.listToAttrs [ { name = "a"; value = 1; } { name = "b"; value = 2; } ]"#;
    assert_eq!(get_inferred_root(nix).to_string(), "{ a: int, b: int }");

    let nix = r#"x: builtins.listToAttrs [ { name = builtins.toString x; value = 1; } ]"#;
    let ty = get_inferred_root(nix).to_string();
    assert!(ty.ends_with("{ _: int }"), "{ty}");
}

// ---- lib stubs ----

#[test]
fn lib_gen_attrs_keeps_names() {
    let ty = lib_root(r#"lib.genAttrs [ "x86_64-linux" "aarch64-linux" ] (system: system)"#);
    assert_eq!(ty, "{ aarch64-linux: string, x86_64-linux: string }");
    lib_check(r#"(lib.genAttrs [ "a" ] (n: 1)).a"#).expect("field a");
}

#[test]
fn lib_attr_names_keys() {
    assert_eq!(lib_root("lib.attrNames { a = 1; }"), r#"["a"]"#);
}
