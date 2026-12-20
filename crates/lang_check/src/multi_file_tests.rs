//! Multi-file regressions: a file used through `import` must check like the
//! same code used locally.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use indoc::indoc;
use lang_ty::TyNode;

use crate::aliases::TypeAliasRegistry;
use crate::coordinator::{CoordinatedResult, InferenceCoordinator, SyntaxProvider};
use crate::diagnostic::Severity;
use crate::{GeneratedFiles, InferenceLimits, SyntaxBundle};

const MAIN: &str = "main.nix";

/// Files of one project, `(name, source)`.
struct Project {
    dir: tempfile::TempDir,
}

/// What checking the main file gives.
struct Outcome {
    root: String,
    errors: Vec<&'static str>,
}

impl Project {
    fn new(files: &[(&str, &str)]) -> Self {
        let dir = tempfile::tempdir().expect("tempdir");
        for (name, src) in files {
            std::fs::write(dir.path().join(name), src).expect("write source");
        }
        Self { dir }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir
            .path()
            .join(name)
            .canonicalize()
            .expect("canonicalize")
    }

    /// Exported signature of `name`, displayed.
    fn signature(&self, name: &str) -> String {
        self.check(name).root
    }

    fn check(&self, name: &str) -> Outcome {
        let result = InferenceCoordinator::new()
            .demand_file(&self.path(name), &Provider)
            .expect("file infers");
        let errors = result
            .check_result
            .diagnostics
            .iter()
            .filter(|d| d.kind.severity() == Severity::Error)
            .map(|d| d.kind.name())
            .collect();
        let root = result
            .signature
            .map(|sig| sig.scheme.to_string())
            .unwrap_or_default();
        Outcome { root, errors }
    }
}

/// `main.nix` = `main`, plus `lib.nix` = `lib`.
fn check_with_lib(lib: &str, main: &str) -> Outcome {
    Project::new(&[("lib.nix", lib), (MAIN, main)]).check(MAIN)
}

struct Provider;

impl SyntaxProvider for Provider {
    fn syntax_for_file(&self, path: &Path) -> Option<SyntaxBundle> {
        let contents = std::fs::read_to_string(path).ok()?;
        let r = lang_ast::run_syntax_pipeline_for_file(path, &contents);
        Some(SyntaxBundle::new(
            path,
            r,
            Arc::new(TypeAliasRegistry::default()),
            Arc::default(),
        ))
    }
}

/// `{ a, b }: { inherit a b; f1 = 1; ... }` with `n` result fields.
fn big_pattern_fn(n: usize) -> String {
    let body: String = (1..n - 1).map(|i| format!("f{i} = {i}; ")).collect();
    format!("{{ a, b }}: {{ inherit a b; {body}}}")
}

/// `x: { f0 = x; f1 = 1; ... }` with `n` result fields.
fn big_lambda(n: usize) -> String {
    let body: String = (1..n).map(|i| format!(" f{i} = {i};")).collect();
    format!("x: {{ f0 = x;{body} }}")
}

/// Above the frozen-import field cutoff.
const BIG: usize = 65;

#[test]
fn imported_union_param_rejects_null() {
    let lib = "x: if builtins.isInt x then x + 1 else builtins.stringLength x";
    assert_eq!(
        Project::new(&[("lib.nix", lib)]).signature("lib.nix"),
        "(int | string) -> int"
    );

    let out = check_with_lib(lib, "(import ./lib.nix) null");
    assert_eq!(out.errors, ["type-mismatch"]);
}

#[test]
fn param_beside_list_sibling_stays_generic() {
    let lib = "extra: builtins.length [ extra { a = 1; } ]";
    assert_eq!(
        Project::new(&[("lib.nix", lib)]).signature("lib.nix"),
        "a -> int"
    );

    let out = check_with_lib(lib, "(import ./lib.nix) { b = 2; }");
    assert!(out.errors.is_empty(), "errors {:?}", out.errors);
}

#[test]
fn imported_never_param_rejects_int() {
    let lib = "x: [ (builtins.stringLength x) (builtins.length x) ]";
    assert_eq!(
        Project::new(&[("lib.nix", lib)]).signature("lib.nix"),
        "never -> [int]"
    );

    let out = check_with_lib(lib, "(import ./lib.nix) 1");
    assert!(!out.errors.is_empty(), "no error, root {}", out.root);
}

#[test]
fn imported_small_pattern_fn_checks_fields() {
    let lib = big_pattern_fn(BIG - 1);
    assert_eq!(
        check_with_lib(&lib, "(import ./lib.nix) { a = 1; }").errors,
        ["missing-field"]
    );
    let extra = check_with_lib(&lib, "(import ./lib.nix) { a = 1; b = 2; c = 3; }");
    assert_eq!(extra.errors, ["unexpected-field"]);
}

#[test]
fn imported_big_pattern_fn_checks_fields() {
    let lib = big_pattern_fn(BIG);
    assert_eq!(
        check_with_lib(&lib, "(import ./lib.nix) { a = 1; }").errors,
        ["missing-field"]
    );
    let extra = check_with_lib(&lib, "(import ./lib.nix) { a = 1; b = 2; c = 3; }");
    assert_eq!(extra.errors, ["unexpected-field"]);
}

#[test]
fn imported_small_lambda_keeps_param_body_link() {
    let out = check_with_lib(&big_lambda(BIG - 1), r#"((import ./lib.nix) "s").f0"#);
    assert_eq!(out.root, "string");
}

#[test]
fn imported_big_lambda_keeps_param_body_link() {
    let out = check_with_lib(&big_lambda(BIG), r#"((import ./lib.nix) "s").f0"#);
    assert_eq!(out.root, "string");
}

/// An imported function returning one of several records merges like a
/// local one.
#[test]
fn imported_record_union_merges() {
    let lib = r#"p: if p.a then { gcc = { arch = "x"; }; } else { }"#;
    let main = "final: ({ gcc = { }; } // (import ./lib.nix) final).gcc";
    assert_eq!(check_with_lib(lib, main).errors, Vec::<&str>::new());
}

/// Param and body stay frozen parts of one instance; their shared var must
/// survive re-export.
#[test]
fn imported_lambda_parts_keep_link() {
    let out = check_with_lib("{ a, c }: { b = c; }", "x: (import ./lib.nix) x");
    assert_eq!(out.root, "{ a: a, c: b } -> { b: b }");
}

#[test]
fn imported_record_fields_share_vars() {
    let lib = indoc! {r#"
        let
          /** type: r :: { get: a -> b, put: b -> a } */
          r = throw "r";
        in r
    "#};
    let out = check_with_lib(lib, "(i: i.put (i.get 1)) (import ./lib.nix)");
    assert_eq!(out.root, "int");
}

/// Exports `f`, whose narrowed param is passed to a function from a param.
const NARROWED_ARG_LIB: &str = r#"{ lib }: { f = x: if x != null then lib.toUpper x else ""; }"#;

#[test]
fn narrowed_arg_export_keeps_var() {
    let sig = Project::new(&[("lib.nix", NARROWED_ARG_LIB)]).signature("lib.nix");
    assert_eq!(
        sig,
        "{ lib: { toUpper: (a & ~null) -> b, ... } } -> { f: a -> b | string }"
    );
}

#[test]
fn narrowed_arg_import_accepts_matching_lib() {
    let main = indoc! {r#"
        let lib = { toUpper = s: builtins.substring 0 1 s; }; in
        (import ./lib.nix { inherit lib; }).f "a"
    "#};
    let out = check_with_lib(NARROWED_ARG_LIB, main);
    assert_eq!(out.errors, [] as [&str; 0], "root {}", out.root);
}

/// `x` must be `int | null`, `string | null` and `~null`: never `null`.
const FACTORED_PARAM_LIB: &str = indoc! {"
    let
      /** type: g :: (int | null) -> int */
      g = x: 1;
      /** type: h :: (string | null) -> int */
      h = x: 2;
      /** type: k :: ~null -> int */
      k = x: 3;
    in x: [ (g x) (h x) (k x) ]
"};

#[test]
fn factored_param_export_rejects_null() {
    let sig = Project::new(&[("lib.nix", FACTORED_PARAM_LIB)]).signature("lib.nix");
    assert_eq!(sig, "((int | null) & (string | null) & ~null) -> [int]");
}

#[test]
fn factored_param_import_rejects_null() {
    let out = check_with_lib(FACTORED_PARAM_LIB, "(import ./lib.nix) null");
    assert_eq!(out.errors, ["type-mismatch"], "root {}", out.root);
}

#[test]
fn top_and_bottom_absorb_in_any_member_order() {
    let sig = |ty: &str| {
        let src = format!("let /** type: x :: {ty} */ x = throw \"x\"; in {{ inherit x; }}");
        Project::new(&[("lib.nix", &src)]).signature("lib.nix")
    };
    assert_eq!(sig("never | int"), sig("int | never"));
    assert_eq!(sig("any & int"), sig("int & any"));
    assert_eq!(sig("any | (null & bool)"), sig("(null & bool) | any"));
}

/// Sibling imports keep their vars apart.
#[test]
fn sibling_imports_name_vars_apart() {
    let project = Project::new(&[
        ("id.nix", "x: x"),
        (
            MAIN,
            "{ f = import ./id.nix; g = import ./id.nix; h = y: y; }",
        ),
    ]);
    assert_eq!(
        project.signature(MAIN),
        "{ f: a -> a, g: b -> b, h: c -> c }"
    );
}

/// An imported predicate's subject is named like its param.
#[test]
fn imported_predicate_subject_named_like_param() {
    let project = Project::new(&[
        ("p.nix", "x: builtins.isInt x"),
        (MAIN, "{ g = y: y; p = import ./p.nix; }"),
    ]);
    assert_eq!(project.signature(MAIN), "{ g: a -> a, p: b -> b is int }");
}

/// A recursive alias exports with a back-edge; importers follow it back to
/// the alias.
#[test]
fn imported_recursive_alias_follows_back_edge() {
    let lib = indoc! {"
        # type Node = { next: Node, v: int };
        let
          # type: n :: Node
          n = let self = { next = self; v = 1; }; in self;
        in n
    "};
    let project = Project::new(&[
        ("lib.nix", lib),
        ("main.nix", "(import ./lib.nix).next.next.v"),
    ]);
    assert_eq!(project.signature("lib.nix"), "Node");
    assert_eq!(project.signature("main.nix"), "int");
}

/// Display arena nodes per binding that uses `h`, an imported record of
/// helpers bound once per binding: var-free parts of each instance must
/// be shared, not referenced per instance.
#[test]
fn import_parts_shared_across_instances() {
    const BLOCKS: usize = 40;

    let helpers = indoc! {"
        {
          /** type: flagsOf :: { _: a, ... } -> { _: { value: a, description?: string } } */
          flagsOf = builtins.mapAttrs (k: v: { value = v; });
          /** type: withDefaults :: { ... } -> { ... } -> { ... } */
          withDefaults = defaults: given: defaults // given;
          /** type: pickAB :: { a: int, b: int, ... } -> { a: int, b: int } */
          pickAB = r: { inherit (r) a b; };
          /** type: names :: { ... } -> [string] */
          names = builtins.attrNames;
        }
    "};
    let nodes = |blocks: usize| {
        let body: String = (0..blocks)
            .map(|i| {
                format!(
                    "v{i} = let h = helpers; r = {{ a = {i}; b = 1; c{i} = \"x\"; }}; in {{ \
                     flags = h.flagsOf r; merged = h.withDefaults r {{ a = 2; }}; \
                     ab = h.pickAB r; keys = h.names r; \
                     use = (h.flagsOf r).a.value + (h.pickAB r).b; }};\n"
                )
            })
            .collect();
        let main = format!("let helpers = import ./lib.nix; in {{\n{body}}}");
        let project = Project::new(&[("lib.nix", helpers), (MAIN, &main)]);
        let result = InferenceCoordinator::new()
            .demand_file(&project.path(MAIN), &Provider)
            .expect("file infers");
        result.check_result.inference.expect("inferred").arena.len()
    };

    let per_block = (nodes(2 * BLOCKS) - nodes(BLOCKS)) / BLOCKS;
    assert_eq!(per_block, 0, "display nodes per block");
}

/// A `rec` set nested in a binding is inferred before that binding, so its
/// functions stay polymorphic for siblings and importers alike.
#[test]
fn nested_rec_set_stays_polymorphic_through_import() {
    let lib = indoc! {r#"
        rec {
          top = inner.b;
          inner = rec {
            id = x: x;
            a = id 1;
            b = id "s";
          };
        }
    "#};
    let project = Project::new(&[("lib.nix", lib), (MAIN, "(import ./lib.nix).inner.id true")]);
    assert_eq!(
        project.signature("lib.nix"),
        "{ inner: { a: int, b: string, id: a -> a }, top: string }"
    );
    assert_eq!(project.signature(MAIN), "bool");
}

/// An imported `+` resolves at each use.
#[test]
fn imported_add_resolves_per_use() {
    let out = check_with_lib("a: b: a + b", "let add = import ./lib.nix; in add 1 2");
    assert_eq!(out.root, "int");
    let out = check_with_lib("a: b: a + b", r#"(import ./lib.nix) "a" "b""#);
    assert_eq!(out.root, "string");
}

/// An imported `*` on a defaulted field: the importer passing an `int`
/// function must not see `number`.
#[test]
fn imported_mul_on_default_is_int() {
    let lib = "{ f }: { lvl ? 0 }: f (lvl * 2)";
    let main = indoc! {"
        let
          /** type: f :: int -> string */
          f = throw \"f\";
        in (import ./lib.nix { inherit f; }) { }
    "};
    let out = check_with_lib(lib, main);
    assert!(out.errors.is_empty(), "errors {:?}", out.errors);
}

/// An imported string literal field keeps its literal type.
#[test]
fn imported_value_lit_keeps_literal() {
    let lib = r#"{ e = { _type = "fileset"; }; }"#;
    let main = indoc! {r#"
        let
          inherit (import ./lib.nix) e;
          /** type: x :: { _type: "fileset" } */
          x = e;
        in x
    "#};
    let out = check_with_lib(lib, main);
    assert!(out.errors.is_empty(), "errors {:?}", out.errors);
}

/// An imported string literal expression displays as `string`, like a local one.
#[test]
fn imported_value_lit_displays_widened() {
    let out = check_with_lib(
        r#"{ v = "a"; }"#,
        "let v = (import ./lib.nix).v; in [ v true ]",
    );
    assert_eq!(out.root, "[string | bool]");
}

/// What a file passes to a function parameter exports as `string`: few
/// importers check it, and each literal costs a scheme node.
#[test]
fn param_value_lits_export_widened() {
    let src =
        r#"{ build }: build { pname = "foo"; version = if build == null then "1" else "2"; }"#;
    let project = Project::new(&[(MAIN, src)]);
    let sig = InferenceCoordinator::new()
        .demand_file(&project.path(MAIN), &Provider)
        .expect("file infers")
        .signature
        .expect("signature");
    let scheme = sig.scheme.ty();
    let arena = &scheme.arena;
    let mut lits = 0;
    let mut stack = vec![scheme.root];
    while let Some(node) = stack.pop() {
        if let lang_ty::SNode::StrLit(..) = arena[node] {
            lits += 1;
        }
        arena[node].for_each_child(&mut |child| stack.push(child));
    }
    assert_eq!(lits, 0);
}

#[test]
fn narrowed_let_of_param_accepts_caller_value() {
    let lib = indoc! {"
        { get = a: key: let v = if builtins.hasAttr key a then a.${key} else null;
          in if builtins.isList v then v ++ [ 0 ] else null; }
    "};
    assert_eq!(
        Project::new(&[("lib.nix", lib)]).signature("lib.nix"),
        "{ get: { _: [a] | ~[any], ... } -> string -> [a | int] | null }"
    );

    let out = check_with_lib(lib, r#"(import ./lib.nix).get { k = [ 1 ]; } "k""#);
    assert!(out.errors.is_empty(), "errors {:?}", out.errors);
}

#[test]
fn imported_lambda_rejected_in_interpolation() {
    let outcome = check_with_lib("x: x", r#""${import ./lib.nix}""#);
    assert_eq!(outcome.errors, ["invalid-interpolation"]);
}

/// A branch an imported predicate narrows to `never` is dead: its
/// arithmetic is not checked.
#[test]
fn imported_never_predicate_branch_is_dead() {
    let lib = "v: builtins.isString v && v == null";
    let main = "let p = import ./lib.nix; in x: if p x then x + 1 else 0";
    assert_eq!(check_with_lib(lib, main).errors, Vec::<&str>::new());
}

/// A field selected twice keeps both uses linked to it.
#[test]
fn field_selected_twice_exports_linked() {
    let lib = "r: { x = r.bar; y = r.bar; sum = r.foo + r.bar; }";
    let main = "(import ./lib.nix) { foo = 1; bar = 2; }";
    assert_eq!(
        check_with_lib(lib, main).root,
        "{ sum: int, x: int, y: int }"
    );
}

/// An imported operator no use reached shows its result once its operands
/// are known.
#[test]
fn unreached_imported_add_shows_result() {
    let outcome = check_with_lib("r: { sum = r.bar + 1; }", "(import ./lib.nix) { bar = 2; }");
    assert_eq!(outcome.root, "{ sum: int }");
}

/// Applying an imported `a: b: a + b` to a number makes `b` a number, though
/// nothing uses the result yet.
#[test]
fn imported_add_partial_constrains_other_param() {
    let outcome = check_with_lib("a: b: a + b", "(import ./lib.nix) 1");
    assert_eq!(outcome.root, "(a & number) -> number");
}

/// A missing optional field of an imported record is not listed as
/// available.
#[test]
fn imported_optional_field_missing_not_available() {
    let lib = "let /** type: r :: { a?: int, b: int } */ r = { b = 1; }; in r";
    let main = "({ a, ... }: a) (import ./lib.nix)";
    let result = InferenceCoordinator::new()
        .demand_file(
            &Project::new(&[("lib.nix", lib), (MAIN, main)]).path(MAIN),
            &Provider,
        )
        .expect("file infers");
    let messages: Vec<String> = result
        .check_result
        .diagnostics
        .iter()
        .map(|d| d.kind.to_string())
        .collect();
    assert_eq!(
        messages,
        ["missing field `a`, did you mean `b`? (available fields: `b`)"]
    );
}

/// An export refers to an imported file's scheme instead of copying it:
/// copies grow with every file along an import chain.
#[test]
fn export_keeps_import_of_file_scheme() {
    let lib = "{ f = x: { inherit x; }; g = 1; }";
    let main = "let lib = import ./lib.nix; in { inherit (lib) f; h = lib.f 1; }";
    let project = Project::new(&[("lib.nix", lib), (MAIN, main)]);
    let result = InferenceCoordinator::new()
        .demand_file(&project.path(MAIN), &Provider)
        .expect("file infers");
    let scheme = result.signature.expect("main exports").scheme;
    let arena = &scheme.ty().arena;
    let imports = (0..arena.len() as u32)
        .map(|i| arena.get(la_arena::Idx::from_raw(la_arena::RawIdx::from_u32(i))))
        .filter(|node| matches!(node, lang_ty::SNode::Import(..)));
    assert!(imports.count() > 0, "export: {scheme}");
}

/// A binding taken from a param (`strip = lib.removeSuffix "/"`) and
/// applied in the same file: the export links the param's field to the
/// application.
#[test]
fn export_links_param_field_through_local_binding() {
    let lib = indoc::indoc! {r#"
        { config, lib, ... }:
        let
          strip = lib.removeSuffix "/";
        in
        { home = strip config.home.dir; }
    "#};
    let project = Project::new(&[("lib.nix", lib)]);
    assert_eq!(
        project.signature("lib.nix"),
        "{ config: { home: { dir: a, ... }, ... }, lib: { removeSuffix: string -> a -> b, ... }, ... } -> { home: b }"
    );
}

const GENERATED_HEADER: &str = "# This file was @generated by crate2nix 0.15.0\n";

/// A generated file with a type error in it.
fn generated_lib() -> String {
    format!("{GENERATED_HEADER}{{ crates = {{ a = 1 + \"x\"; }}; }}")
}

fn demand(project: &Project, name: &str, limits: InferenceLimits) -> CoordinatedResult {
    InferenceCoordinator::new()
        .with_limits(limits)
        .demand_file(&project.path(name), &Provider)
        .expect("file infers")
}

#[test]
fn generated_file_is_skipped() {
    let project = Project::new(&[("lib.nix", &generated_lib())]);
    let result = demand(&project, "lib.nix", InferenceLimits::default());

    assert!(result.check_result.diagnostics.is_empty());
    let sig = result.signature.expect("signature");
    assert_eq!(sig.scheme.to_string(), "a");
}

#[test]
fn importer_of_generated_file_sees_any() {
    let out = check_with_lib(&generated_lib(), "(import ./lib.nix).crates.b.c + 1");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
}

#[test]
fn generated_file_checked_on_request() {
    let project = Project::new(&[("lib.nix", &generated_lib())]);
    let limits = InferenceLimits {
        generated: GeneratedFiles::Check,
        ..Default::default()
    };
    let result = demand(&project, "lib.nix", limits);

    let errors: Vec<_> = result
        .check_result
        .diagnostics
        .iter()
        .map(|d| d.kind.name())
        .collect();
    assert_eq!(errors, ["invalid-bin-op"]);
}
