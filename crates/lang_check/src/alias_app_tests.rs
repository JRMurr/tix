// ==============================================================================
// Parameterized type aliases: `type Overridable(t) = t | (t -> t);`
// ==============================================================================

use smol_str::SmolStr;
use std::collections::HashMap;
use std::sync::Arc;

use indoc::indoc;

use crate::aliases::TypeAliasRegistry;
use crate::diagnostic::{TixDiagnostic, TixDiagnosticKind};
use crate::tests::{
    check_multifile_with_aliases, check_str_with_aliases, get_inferred_root_with_aliases,
    registry_from_tix,
};

const OVERRIDABLE: &str = "type Overridable(t) = t | (t -> t);";

fn diagnostics_with(src: &str, registry: TypeAliasRegistry) -> Vec<TixDiagnostic> {
    crate::CheckBuilder::from_source(src, Arc::new(registry), HashMap::default(), Arc::default())
        .run()
        .diagnostics
}

/// The `AnnotationParseError` messages reported for binding `name`.
fn annotation_errors(diags: &[TixDiagnostic], name: &str) -> Vec<String> {
    diags
        .iter()
        .filter_map(|d| match &d.kind {
            TixDiagnosticKind::AnnotationParseError { name: n, error, .. }
                if n.as_deref() == Some(name) =>
            {
                Some(error.to_string())
            }
            _ => None,
        })
        .collect()
}

#[test]
fn stub_application_checks_args() {
    let registry = registry_from_tix(&format!("{OVERRIDABLE} val f :: Overridable(int) -> int;"));

    for ok in ["f 1", "f (x: x + 1)"] {
        let (_, result) = check_str_with_aliases(ok, &registry);
        assert!(result.is_ok(), "{ok}: {result:?}");
    }

    let (_, result) = check_str_with_aliases("f \"s\"", &registry);
    assert!(result.is_err(), "string is not Overridable(int)");
}

#[test]
fn ground_application_displays_applied() {
    let registry = registry_from_tix(&format!("{OVERRIDABLE} val v :: Overridable(int);"));
    let ty = get_inferred_root_with_aliases("v", &registry);
    assert_eq!(ty.to_string(), "Overridable(int)");
}

#[test]
fn nested_ground_application_displays_applied() {
    let registry = registry_from_tix(indoc! {"
        type Overridable(t) = t | (t -> t);
        type Pair(a, b) = { fst: a, snd: b };
        val v :: Pair(Overridable([string]), { x: int });
    "});
    let ty = get_inferred_root_with_aliases("v", &registry);
    assert_eq!(ty.to_string(), "Pair(Overridable([string]), { x: int })");
}

/// An argument with a type variable shows the expansion: the alias name
/// can't spell the variable the output renames.
#[test]
fn generic_application_displays_expansion() {
    let registry = registry_from_tix(&format!("{OVERRIDABLE} val g :: a -> Overridable(a);"));
    let ty = get_inferred_root_with_aliases("g 1", &registry);
    assert_eq!(ty.to_string(), "int | (int -> int)");
}

/// A param is the caller's variable, not a fresh one.
#[test]
fn param_shares_caller_var() {
    let registry = registry_from_tix(indoc! {"
        type Endo(t) = t -> t;
        val apply :: Endo(a) -> a -> a;
    "});
    let ty = get_inferred_root_with_aliases("apply (x: x + 1) 2", &registry);
    assert_eq!(ty.to_string(), "int");

    let (_, result) = check_str_with_aliases("apply (x: x + 1) \"s\"", &registry);
    assert!(result.is_err(), "string flows into x + 1");
}

/// A generic in the body that is not a param is fresh per use, like in a
/// plain alias, and doesn't capture a caller variable of the same name.
#[test]
fn body_generic_is_not_captured() {
    let registry = registry_from_tix(indoc! {"
        type Tagged(t) = { tag: a, value: t };
        val mk :: a -> Tagged(int) -> a;
    "});
    let ty = get_inferred_root_with_aliases("mk \"s\" { tag = true; value = 1; }", &registry);
    assert_eq!(ty.to_string(), "string");
}

#[test]
fn doc_comment_declaration_and_use() {
    let nix = indoc! {"
        /** type Endo(t) = t -> t; */
        let
          /** type: f :: Endo(int) */
          f = x: x + 1;
        in f
    "};
    let ty = get_inferred_root_with_aliases(nix, &TypeAliasRegistry::default());
    assert_eq!(ty.to_string(), "Endo(int)");
}

#[test]
fn module_block_alias() {
    let registry = registry_from_tix(indoc! {"
        module lib {
          type Endo(t) = t -> t;
          val twice :: Endo(a) -> Endo(a);
        }
    "});
    let nix = indoc! {"
        let
            /** type: lib :: Lib */
            lib = import ./lib.nix;
        in lib.twice (x: x + 1) 1
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "int");
}

#[test]
fn arity_error_in_annotation() {
    let nix = indoc! {"
        /** type Endo(t) = t -> t; */
        let
          /** type: f :: Endo(int, string) */
          f = x: x;
        in f
    "};
    let errors = annotation_errors(&diagnostics_with(nix, TypeAliasRegistry::default()), "f");
    assert_eq!(
        errors,
        ["`Endo` takes 1 type argument, got 2"],
        "{errors:?}"
    );
}

#[test]
fn bare_parameterized_alias_is_an_error() {
    let nix = indoc! {"
        /** type Endo(t) = t -> t; */
        let
          /** type: f :: Endo */
          f = x: x;
        in f
    "};
    let errors = annotation_errors(&diagnostics_with(nix, TypeAliasRegistry::default()), "f");
    assert_eq!(
        errors,
        ["`Endo` takes 1 type argument, got 0"],
        "{errors:?}"
    );
}

#[test]
fn applying_plain_alias_is_an_error() {
    let nix = indoc! {"
        /** type Num = int; */
        let
          /** type: f :: Num(int) */
          f = x: x;
        in f
    "};
    let errors = annotation_errors(&diagnostics_with(nix, TypeAliasRegistry::default()), "f");
    assert_eq!(
        errors,
        ["`Num` takes no type arguments, got 1"],
        "{errors:?}"
    );
}

#[test]
fn applying_unknown_alias_is_an_error() {
    let nix = indoc! {"
        let
          /** type: f :: Nope(int) */
          f = x: x;
        in f
    "};
    let errors = annotation_errors(&diagnostics_with(nix, TypeAliasRegistry::default()), "f");
    assert_eq!(errors, ["unknown type alias `Nope`"], "{errors:?}");
}

/// Stubs are checked by `validate`: arity errors anywhere in a declaration.
#[test]
fn validate_reports_stub_arity_errors() {
    let registry = registry_from_tix(indoc! {"
        type Endo(t) = t -> t;
        type Bad = Endo(int, int);
        val f :: Endo -> int;
        module lib { val g :: { x: Endo(int, string) }; }
    "});
    let mut errors: Vec<String> = registry
        .validate()
        .expect_err("arity errors")
        .iter()
        .map(ToString::to_string)
        .collect();
    errors.sort();
    assert_eq!(
        errors,
        [
            "`Bad`: `Endo` takes 1 type argument, got 2",
            "`Lib`: `Endo` takes 1 type argument, got 2",
            "`f`: `Endo` takes 1 type argument, got 0",
        ]
    );
}

#[test]
fn validate_accepts_well_formed_applications() {
    let registry = registry_from_tix(indoc! {"
        type Endo(t) = t -> t;
        type Wrap(k, a) = [a];
        type Tree(a) = { value: a, children: [Tree(a)] };
        val f :: Endo(int) -> Tree(string);
        val m :: f -> Map(f, Wrap);
    "});
    assert!(registry.validate().is_ok(), "{:?}", registry.validate());
}

// ------------------------------------------------------------------------------
// Aliases as Map mappers
// ------------------------------------------------------------------------------

#[test]
fn two_param_alias_is_a_mapper() {
    let registry = registry_from_tix(indoc! {"
        type Wrap(k, a) = [a];
        val wrap :: f -> Map(f, Wrap);
    "});
    let ty = get_inferred_root_with_aliases("wrap { x = 1; y = \"s\"; }", &registry);
    assert_eq!(ty.to_string(), "{ x: [int], y: [string] }");
}

/// The first param receives the key.
#[test]
fn mapper_alias_receives_key() {
    let registry = registry_from_tix(indoc! {"
        type KeyOf(k, a) = k;
        val keys :: Map({ x: int, y: bool }, KeyOf);
    "});
    let ty = get_inferred_root_with_aliases("keys", &registry);
    assert_eq!(ty.to_string(), "{ x: \"x\", y: \"y\" }");
}

#[test]
fn one_param_alias_is_not_a_mapper() {
    let registry = registry_from_tix(indoc! {"
        type List(a) = [a];
        val m :: Map({ x: int }, List);
    "});
    let errors: Vec<String> = registry
        .validate()
        .expect_err("not a mapper")
        .iter()
        .map(ToString::to_string)
        .collect();
    assert_eq!(errors, ["`m`: `List` takes 1 type argument, got 0"]);
}

// ------------------------------------------------------------------------------
// Recursion
// ------------------------------------------------------------------------------

#[test]
fn regular_recursion_ties_the_knot() {
    let registry = registry_from_tix(indoc! {"
        type Tree(a) = { value: a, children: [Tree(a)] };
        val t :: Tree(int);
    "});
    let ty = get_inferred_root_with_aliases("t", &registry);
    assert_eq!(ty.to_string(), "Tree(int)");

    let ty = get_inferred_root_with_aliases("(builtins.head t.children).value", &registry);
    assert_eq!(ty.to_string(), "int");
}

/// Recursion that changes the arguments has no finite expansion: `validate`
/// rejects it and interning stops at the back-reference.
#[test]
fn non_regular_recursion_is_rejected_and_terminates() {
    let registry = registry_from_tix(indoc! {"
        type Nest(a) = { value: a, next: Nest([a]) };
        type DeepPartial(r) = Map(r, k -> a -> DeepPartial(a));
        val n :: Nest(int);
        val d :: f -> DeepPartial(f);
    "});
    let mut errors: Vec<String> = registry
        .validate()
        .expect_err("non-regular")
        .iter()
        .map(ToString::to_string)
        .collect();
    errors.sort();
    assert_eq!(
        errors,
        [
            "`DeepPartial`: recursive use `DeepPartial(a)` must pass the params unchanged",
            "`Nest`: recursive use `Nest([a])` must pass the params unchanged",
        ]
    );

    let ty = get_inferred_root_with_aliases("n.value", &registry);
    assert_eq!(ty.to_string(), "int");
    let (_, result) = check_str_with_aliases("d { x = 1; }", &registry);
    assert!(result.is_ok(), "{result:?}");
}

// ------------------------------------------------------------------------------
// Across files
// ------------------------------------------------------------------------------

#[test]
fn applied_alias_crosses_files() {
    let registry = registry_from_tix(&format!("{OVERRIDABLE} val v :: Overridable(int);"));
    let (ty, errors, _) = check_multifile_with_aliases(
        &[("/main.nix", "import /lib.nix"), ("/lib.nix", "v")],
        &registry,
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(ty.to_string(), "Overridable(int)");
}

#[test]
fn imported_alias_application() {
    let lib = lang_ast::run_syntax_pipeline("/** type Box(t) = { value: t }; */ 1");
    let exports = crate::extract_type_exports(&lib.module);
    let imported = [(SmolStr::from("./lib.nix"), Arc::new(exports))]
        .into_iter()
        .collect();

    let nix = indoc! {r#"
        let
          /** type: b :: import("./lib.nix").Box(int) */
          b = { value = 1; };
        in b
    "#};
    let r = lang_ast::run_syntax_pipeline(nix);
    let aliases = crate::load_inline_aliases(Arc::new(TypeAliasRegistry::new()), &r.module);
    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        rustc_hash::FxHashMap::default(),
        Arc::default(),
    )
    .with_imported_type_exports(imported);

    let (result, diagnostics, _) = check.infer_prog_partial(r.grouped_defs);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let root = result.expr_ty(r.module.entry_expr).expect("root type");
    assert_eq!(root.arena.display(root.root).to_string(), "{ value: int }");
}

/// Aliases declared in a module are visible to its vals.
#[test]
fn module_block_plain_alias() {
    let registry = registry_from_tix("module lib { type Num = int; val n :: Num; }");
    let nix = "let /** type: lib :: Lib */ lib = import ./lib.nix; in lib.n";
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "Num");
}

/// Each param occurrence is its own copy of the argument, as if written out:
/// `Endo(any)` is `any -> any`, two unrelated tops.
#[test]
fn param_occurrences_are_independent_copies() {
    let registry = registry_from_tix("type Endo(t) = t -> t; val f :: Endo(any);");
    let applied = get_inferred_root_with_aliases("f 1", &registry).to_string();

    let registry = registry_from_tix("val f :: any -> any;");
    let expanded = get_inferred_root_with_aliases("f 1", &registry).to_string();
    assert_eq!(applied, expanded);
}

// ---- Parameterized aliases with key operators ----

const KEY_ALIASES: &str = indoc! {r#"
    type Only(r) = Pick(r, "a");
    type FromAB(k) = Pick({ a: int, b: string }, k);
    type Names(r) = [Keys(r)];
    val only :: Only({ a: int, b: string });
    val fromB :: FromAB("b");
    val names :: r -> Names(r);
"#};

fn key_alias_root(src: &str) -> String {
    get_inferred_root_with_aliases(src, &registry_from_tix(KEY_ALIASES)).to_string()
}

fn key_alias_fails(src: &str) -> bool {
    check_str_with_aliases(src, &registry_from_tix(KEY_ALIASES))
        .1
        .is_err()
}

#[test]
fn alias_body_uses_pick() {
    assert_eq!(key_alias_root("only.a"), "int");
    assert!(key_alias_fails("only.b"), "Pick(r, \"a\") drops `b`");
}

#[test]
fn alias_param_is_pick_key_set() {
    assert_eq!(key_alias_root("fromB.b"), "string");
    assert!(key_alias_fails("fromB.a"), "FromAB(\"b\") drops `a`");
}

#[test]
fn generic_alias_over_keys() {
    assert_eq!(key_alias_root("names { a = 1; b = 2; }"), r#"["a" | "b"]"#);
}

#[test]
fn pick_key_set_var_must_be_alias_param() {
    assert!(comment_parser::parse_tix_file(r#"type Bad(r) = Pick(r, k);"#).is_err());
    assert!(comment_parser::parse_tix_file(r#"type Ok(r, k) = Pick(r, k);"#).is_ok());
}
