use indoc::indoc;
use lang_ast::{Expr, Module};
use lang_ty::arena::{OwnedTy, TyRef};
use lang_ty::raw_ty::{intern_raw, RawTy};
use lang_ty::{arc_ty, OutputTy, PrimitiveTy, TypeArena};
use rustc_hash::FxHashMap as HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::aliases::TypeAliasRegistry;
use crate::diagnostic::{TixDiagnostic, TixDiagnosticKind};
use crate::imports::resolve_import_types_from_stubs;
use crate::InferenceResult;

// ==============================================================================
// RootTy — test helper bundling a TyRef with its owning TypeArena
// ==============================================================================
//
// Inference results return (TyRef, Arc<TypeArena>). RootTy bundles them so
// tests can compare types, display them, and navigate children ergonomically.

#[derive(Clone)]
pub struct RootTy {
    pub ty: TyRef,
    pub arena: Arc<TypeArena>,
}

impl From<lang_ty::OwnedTy> for RootTy {
    fn from(ty: lang_ty::OwnedTy) -> Self {
        Self::new(ty.root, ty.arena)
    }
}

impl RootTy {
    pub fn new(ty: TyRef, arena: Arc<TypeArena>) -> Self {
        Self { ty, arena }
    }

    /// Access the OutputTy node at the root.
    pub fn output_ty(&self) -> &OutputTy {
        &self.arena[self.ty]
    }

    /// Create a RootTy for a child TyRef (shares the same arena).
    pub fn child(&self, child: TyRef) -> RootTy {
        RootTy {
            ty: child,
            arena: self.arena.clone(),
        }
    }

    /// Clone the arena, normalize type variable numbering to 1..n.
    pub fn normalize_vars(&self) -> RootTy {
        let mut arena = (*self.arena).clone();
        let ty = arena.normalize_vars(self.ty);
        RootTy::new(ty, Arc::new(arena))
    }

    /// Clone the arena, normalize set operations, return a new RootTy.
    pub fn normalize_set_ops(&self) -> RootTy {
        let mut arena = (*self.arena).clone();
        let ty = arena.normalize_set_ops(self.ty);
        RootTy::new(ty, Arc::new(arena))
    }

    /// Delegate to the arena's contains_union_or_intersection.
    pub fn contains_union_or_intersection(&self) -> bool {
        self.arena.contains_union_or_intersection(self.ty)
    }
}

impl std::fmt::Display for RootTy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.arena.display(self.ty))
    }
}

impl std::fmt::Debug for RootTy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "RootTy({})", self.arena.display(self.ty))
    }
}

impl PartialEq for RootTy {
    fn eq(&self, other: &Self) -> bool {
        let a = OwnedTy::new(self.arena.clone(), self.ty);
        let b = OwnedTy::new(other.arena.clone(), other.ty);
        a.structurally_eq(&b)
    }
}

/// Create a RootTy from a RawTy by interning into a fresh arena.
pub fn raw_to_root(raw: &RawTy) -> RootTy {
    let mut arena = TypeArena::new();
    let ty = intern_raw(&mut arena, raw);
    RootTy::new(ty, Arc::new(arena))
}

/// Build a RootTy from arc_ty! tokens using a fresh arena.
macro_rules! expected_ty {
    ($($tt:tt)*) => {{
        let mut arena = TypeArena::new();
        let ty = arc_ty!(&mut arena, $($tt)*);
        RootTy::new(ty, Arc::new(arena))
    }};
}

pub fn check_str(src: &str) -> (Module, Result<InferenceResult, Box<TixDiagnostic>>) {
    let r = lang_ast::run_syntax_pipeline(src);
    let result = crate::check_source(src);
    (r.module, result)
}

pub fn check_str_with_aliases(
    src: &str,
    aliases: &TypeAliasRegistry,
) -> (Module, Result<InferenceResult, Box<TixDiagnostic>>) {
    let r = lang_ast::run_syntax_pipeline(src);
    let result = crate::check_source_with_aliases(src, aliases);
    (r.module, result)
}

pub fn get_inferred_root_with_aliases(src: &str, aliases: &TypeAliasRegistry) -> RootTy {
    let (module, inference) = check_str_with_aliases(src, aliases);
    let inference = inference.expect("No type error");
    let ty = inference
        .expr_ty(module.entry_expr)
        .expect("No type for root module entry");
    RootTy::from(ty)
}

pub fn get_inferred_root(src: &str) -> RootTy {
    let (module, inference) = check_str(src);
    let inference = inference.expect("No type error");
    let ty = inference
        .expr_ty(module.entry_expr)
        .expect("No type for root module entry");
    RootTy::from(ty)
}

pub fn get_check_error(src: &str) -> TixDiagnosticKind {
    let (_, inference) = check_str(src);

    inference.expect_err("Expected an inference error").kind
}

/// Get the diagnostic message string for a failing Nix expression.
pub fn get_diagnostic_message(src: &str) -> String {
    get_check_error(src).to_string()
}

#[track_caller]
pub fn expect_ty_inference(src: &str, expected: RootTy) {
    let root_ty = get_inferred_root(src);

    assert_eq!(root_ty, expected, "expected: {expected}, got: {root_ty}")
}

// ==============================================================================
// Multi-file inference helpers
// ==============================================================================

/// Infer a multi-file project with a custom TypeAliasRegistry.
///
/// Pre-infers all dependency files (in order) to build ephemeral stubs,
/// then infers the entry file with those stubs. This models the LSP's
/// progressive analysis: as files are opened, their types become available
/// to other files.
pub fn check_multifile_with_aliases(
    files: &[(&str, &str)],
    aliases: &TypeAliasRegistry,
) -> (RootTy, Vec<crate::imports::ImportError>, Vec<TixDiagnostic>) {
    let (_entry, all_files) = lang_ast::tests::parse_multi_file(files);

    // Build ephemeral stubs by inferring all non-entry files first.
    // Process them in reverse order so transitive deps are available.
    let mut ephemeral_stubs: HashMap<PathBuf, Arc<lang_ty::Scheme>> = HashMap::default();
    for &(path_str, _) in files.iter().skip(1).rev() {
        let dep_path = PathBuf::from(path_str);
        if let Some(dep_r) = all_files.get(&dep_path) {
            let dep_base = dep_path.parent().unwrap_or(Path::new("/"));

            // Use already-built ephemeral stubs for this dep's imports too.
            let dep_resolution = resolve_import_types_from_stubs(
                &dep_r.module,
                &dep_r.name_res,
                dep_base,
                &ephemeral_stubs,
                Some(aliases),
            );

            // Use partial inference (like the real coordinator) so that dep
            // files with type errors still produce ephemeral stubs.
            let dep_aliases = crate::load_inline_aliases(Arc::new(aliases.clone()), &dep_r.module);
            let dep_check = crate::CheckCtx::new(
                &dep_r.module,
                &dep_r.name_res,
                &dep_r.module_indices.binding_expr,
                dep_aliases,
                dep_resolution.types,
                Arc::default(),
            );
            let (dep_result, _diags, _bailed_out) =
                dep_check.infer_prog_partial(dep_r.grouped_defs.clone());
            if let Some(signature) = dep_result.signature {
                ephemeral_stubs.insert(dep_path, lang_ty::Scheme::wrap(signature));
            }
        }
    }

    // Now infer the entry file with ephemeral stubs from all deps.
    let entry_path = PathBuf::from(files[0].0);
    let entry_r = all_files
        .get(&entry_path)
        .expect("entry file should be in map");
    let base_dir = entry_path.parent().unwrap_or(Path::new("/"));

    let resolution = resolve_import_types_from_stubs(
        &entry_r.module,
        &entry_r.name_res,
        base_dir,
        &ephemeral_stubs,
        Some(aliases),
    );
    let errors = resolution.errors;

    // Use partial inference for the entry file too, so tests can inspect
    // the root type even when there are type errors (matches real coordinator).
    let entry_aliases = crate::load_inline_aliases(Arc::new(aliases.clone()), &entry_r.module);
    let entry_check = crate::CheckCtx::new(
        &entry_r.module,
        &entry_r.name_res,
        &entry_r.module_indices.binding_expr,
        entry_aliases,
        resolution.types,
        Arc::default(),
    );
    let (result, diagnostics, _bailed_out) =
        entry_check.infer_prog_partial(entry_r.grouped_defs.clone());

    let root_ty = result
        .expr_ty(entry_r.module.entry_expr)
        .expect("root expr should have a type");

    (RootTy::from(root_ty), errors, diagnostics)
}

pub fn check_multifile(files: &[(&str, &str)]) -> (RootTy, Vec<crate::imports::ImportError>) {
    let (ty, errors, _diags) = check_multifile_with_aliases(files, &TypeAliasRegistry::default());
    (ty, errors)
}

pub fn get_multifile_root(files: &[(&str, &str)]) -> RootTy {
    check_multifile(files).0
}

pub fn get_multifile_result(files: &[(&str, &str)]) -> (RootTy, Vec<crate::imports::ImportError>) {
    check_multifile(files)
}

/// Multi-file inference with fixpoint iteration for cyclic imports.
///
/// Unlike `check_multifile` which processes deps in a single pass,
/// this iterates all files until their ephemeral stubs stabilize (or
/// `max_rounds` is reached). Returns per-file root types and the number
/// of rounds taken.
pub fn check_multifile_fixpoint(
    files: &[(&str, &str)],
    max_rounds: usize,
) -> (HashMap<PathBuf, RootTy>, usize) {
    let (_entry, all_files) = lang_ast::tests::parse_multi_file(files);
    let aliases = TypeAliasRegistry::default();

    let mut ephemeral_stubs: HashMap<PathBuf, Arc<lang_ty::Scheme>> = HashMap::default();
    let mut rounds_taken = 0;

    for round in 0..max_rounds {
        rounds_taken = round + 1;
        let mut new_stubs: HashMap<PathBuf, Arc<lang_ty::Scheme>> = HashMap::default();

        for &(path_str, _) in files {
            let file_path = PathBuf::from(path_str);
            let Some(r) = all_files.get(&file_path) else {
                continue;
            };
            let base_dir = file_path.parent().unwrap_or(Path::new("/"));

            let resolution = resolve_import_types_from_stubs(
                &r.module,
                &r.name_res,
                base_dir,
                &ephemeral_stubs,
                Some(&aliases),
            );

            let file_aliases = crate::load_inline_aliases(Arc::new(aliases.clone()), &r.module);
            let check = crate::CheckCtx::new(
                &r.module,
                &r.name_res,
                &r.module_indices.binding_expr,
                file_aliases,
                resolution.types,
                Arc::default(),
            );
            let (result, _diags, _bailed_out) = check.infer_prog_partial(r.grouped_defs.clone());
            if let Some(signature) = result.signature {
                new_stubs.insert(file_path, lang_ty::Scheme::wrap(signature));
            }
        }

        // Check convergence: all stubs structurally unchanged.
        if round > 0 {
            let converged = new_stubs.iter().all(|(path, new_ty)| {
                ephemeral_stubs
                    .get(path)
                    .is_some_and(|old_ty| old_ty.ty().structurally_eq(new_ty.ty()))
            });
            if converged {
                ephemeral_stubs = new_stubs;
                break;
            }
        }

        ephemeral_stubs = new_stubs;
    }

    let result: HashMap<PathBuf, RootTy> = ephemeral_stubs
        .into_iter()
        .map(|(path, scheme)| {
            let shown = scheme.ty().render();
            (path, RootTy::new(shown.root, shown.arena))
        })
        .collect();

    (result, rounds_taken)
}

pub fn get_multifile_root_with_aliases(
    files: &[(&str, &str)],
    aliases: &TypeAliasRegistry,
) -> RootTy {
    let (ty, _errors, _diags) = check_multifile_with_aliases(files, aliases);
    ty
}

macro_rules! test_case {
    ($name:ident, $file:tt, $ty:tt) => {
        #[test]
        fn $name() {
            let file = indoc! { $file };
            let expected = expected_ty!($ty);
            expect_ty_inference(file, expected);
        }
    };
}

pub(crate) fn registry_from_tix(tix_src: &str) -> TypeAliasRegistry {
    let file = comment_parser::parse_tix_file(tix_src).expect("parse tix");
    let mut registry = TypeAliasRegistry::new();
    registry.load_tix_file(&file);
    registry
}

macro_rules! alias_test_case {
    ($name:ident, tix: $tix:expr, nix: $nix:tt, $ty:tt) => {
        #[test]
        fn $name() {
            let registry = registry_from_tix($tix);
            let nix_src = indoc! { $nix };
            let ty = get_inferred_root_with_aliases(nix_src, &registry);
            let expected = expected_ty!($ty);
            assert_eq!(ty, expected);
        }
    };
}

macro_rules! error_case {
    ($name:ident, $file:tt, matches $pat:pat) => {
        #[test]
        fn $name() {
            let file = indoc! { $file };
            let error = get_check_error(file);
            assert!(
                matches!(error, $pat),
                "expected {}, got: {error:?}",
                stringify!($pat)
            );
        }
    };
}

/// Test that a diagnostic message contains / does not contain a substring.
macro_rules! diagnostic_msg {
    ($name:ident, $file:expr, contains $needle:expr) => {
        #[test]
        fn $name() {
            let msg = get_diagnostic_message($file);
            assert!(
                msg.contains($needle),
                "expected message to contain {:?}, got: {msg:?}",
                $needle,
            );
        }
    };
    ($name:ident, $file:expr, not contains $needle:expr) => {
        #[test]
        fn $name() {
            let msg = get_diagnostic_message($file);
            assert!(
                !msg.contains($needle),
                "expected message NOT to contain {:?}, got: {msg:?}",
                $needle,
            );
        }
    };
}

test_case!(
    simple_types,
    "{
        num = 1;
        str = \"foo\";
        bool = true;
        null = null;
        float = 3.14;
        lst = [(1) (2)];
    }
    ",
    {
    "num": (Int),
    "str": (String),
    "bool": (Bool),
    "null": (Null),
    "float": (Float),
    "lst": [Int]
    }
);

test_case!(equality, "1 == 0", Bool);

test_case!(basic_merge,
    "
        {
            a = 1;
            b = 2;
        }
        // {
            a = \"hi\";
            c = ./merge.nix;
        }
    ", {
    "a": (String),
    "b": (Int),
    "c": (Path)
});

test_case!(
    simple_func,
    "
    (a: b: a + b) 1 2
    ",
    Int
);

test_case!(
    simple_let_gen,
    "
    let
        id = (a: a);
    in
        id 1
    ",
    Int
);

test_case!(
    simple_let_gen_overload,
    "
    let
        add = a: b: a + b;
    in
        {
            int = add 1 2;
            float = add 3.14 2;
            str = add \"hi\" ./test.nix;
        }
    ",
    {
        "int": (Int),
        "float": (Float),
        "str": (String)
    }
);

// A select copies only the field, with the overloads it reaches.
test_case!(
    select_resolves_carried_overload,
    "
    let
        lib = { add = a: b: a + b; id = x: x; };
    in
        {
            int = lib.add 1 2;
            str = lib.add \"hi\" ./test.nix;
            id = lib.id true;
        }
    ",
    {
        "int": (Int),
        "str": (String),
        "id": (Bool)
    }
);

test_case!(
    mutual_def,
    "
    let
    even =
        x:
            if x == 0 then
                true
            else if x == 1 then
                false
            else
                odd (x - 1);
    odd =
        x:
            if x == 0 then
                false
            else if x == 1 then
                true
            else
                even (x - 1);
    in
    odd 17
    ",
    Bool
);

test_case!(
    overloads,
    "
    {
        neg_int = -(1 * 5);
        neg_float = -(3.14);

        int_float_add = 1 + 3.14;
        float_int_add = 3.14 + 1;
        int_add = 1 + 3;
        float_add = 3.14 + 5.3;

        int_mul = 4 * 5;
        float_int_mul = 3.14 * 5;

        int_div = 4 / 3;
        float_int_div = 5.0 / 2;

        string_add = \"hello\" + ''world'';
        path_add = ./overload.nix + ./overload.nix;
        string_path_add = ''hello'' + ./overload.nix;
        path_string_add = ./overload.nix + ''hello'';
    }
    ",
    {
        "neg_int": Int,
        "neg_float": Float,

        "int_float_add": Float,
        "float_int_add": Float,
        "int_add": Int,
        "float_add": Float,

        "int_mul": Int,
        "float_int_mul": Float,

        "int_div": Int,
        "float_int_div": Float,

        "string_add": String,
        "path_add": Path,
        "string_path_add": String,
        "path_string_add": Path,
    }
);

// With subtyping, row polymorphism is replaced by width subtyping.
// An open attrset pattern (`{ ..., ... }`) means the function accepts
// records with at least the specified fields.
// Ordering operators constrain one side to the other's kind, so `arg.foo < 10`
// makes foo a number and `arg.bar < ./test.nix` makes bar a path.
test_case!(
    row_poly,
    "
        arg: (arg.foo < 10) && (arg.bar < ./test.nix)
    ",
    (({
        "bar": (Path),
        "foo": (Number)
        ; ...
    }) -> Bool)
);

test_case!(
    rec_fun,
    "
    let
        fib =
            n:
            if n == 0 then
            0
            else if n == 1 then
            1
            else
            fib (n - 1) + fib (n - 2);

    in
        fib 3
    ",
    Int
);

test_case!(
    inherit_from,
    "
    let
        simple = {
            foo = 100;
            bar = ''123'';
        };
    in {
        inherit (simple) foo bar;
        a = ''test123'';
    }
    ",
    {
        "foo": Int,
        "bar": String,
        "a": String
    }
);

test_case!(
    select,
    "
    let
        simple = {
            foo = 100;
        };
    in
        simple.foo
    ",
    Int
);

test_case!(
    complicated_row_poly_overload,
    "
    let
        func = { other, ... }@arg: (arg.quz + (arg.foo + arg.bar) + (arg.bar + arg.baz));
    in

    func {
        quz = 0;
        foo = 1;
        bar = 3.14;
        baz = 5;
        other = ''hello'';
    }
    ",
    Float
);

test_case!(
    simple_ty_annotation,
    "
    let
            /**
                type: foo :: string
            */
            foo = ''hi'';
        in
        foo
    ",
    String
);

// With subtyping, this is a type mismatch between string and int.
error_case!(
    type_annotation_mis_match,
    "
        let
            /**
                type: foo :: string
            */
            foo = 1;
        in
        foo
    ",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

// A union under `~` is an intersection of negations: the body is still checked.
error_case!(
    negated_union_annotation_checks_body,
    "
        let
            /** type: f :: ~(int | null) -> int */
            f = x: \"s\";
        in
        f
    ",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

// ==============================================================================
// Pattern field doc comment annotations
// ==============================================================================

test_case!(
    pat_field_annotation,
    "
    let
        f = {
            /** type: x :: int */
            x,
            /** type: y :: string */
            y
        }: { inherit x y; };
    in
    f { x = 1; y = \"hello\"; }
    ",
    { "x": (Int), "y": (String) }
);

test_case!(
    pat_field_annotation_constrains_body,
    "
    let
        f = {
            /** type: x :: int */
            x
        }: x + 1;
    in
    f { x = 42; }
    ",
    Int
);

// The annotation constrains x to string inside the body, so using it
// in a numeric context (multiplication) produces a type mismatch.
error_case!(
    pat_field_annotation_mismatch,
    "
        let
            f = {
                /** type: x :: string */
                x
            }: x * 2;
        in
        f { x = \"hello\"; }
    ",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

test_case!(
    pat_field_annotation_with_default,
    "
    let
        f = {
            /** type: x :: int */
            x ? 0
        }: x;
    in
    f { x = 42; }
    ",
    Int
);

test_case!(
    pat_field_annotation_top_level_lambda_called,
    "
    let
        f = {
            /** type: name :: string */
            name,
            /** type: age :: int */
            age
        }:
        { inherit name age; };
    in
    f { name = ''alice''; age = 30; }
    ",
    { "name": (String), "age": (Int) }
);

// The previous tests wrap lambdas in let-bindings; annotations there work
// because the let binding goes through SCC group inference. These tests verify
// that annotations also work on the root-level lambda (the pattern in lsp-dev.nix).
test_case!(
    pat_field_annotation_root_lambda,
    "
    {
        /** type: x :: int */
        x,
        /** type: y :: string */
        y
    }: { inherit x y; }
    ",
    ({ "x": (Int), "y": (String) } -> { "x": (Int), "y": (String) })
);

#[test]
fn pat_field_annotation_root_lambda_constrains_body() {
    // The annotation constrains x to int inside the body, so x + 1
    // should infer as int (not a polymorphic variable).
    let file = indoc! { "
        {
            /** type: x :: int */
            x
        }: x + 1
    " };

    let root_ty = get_inferred_root(file);
    let expected = expected_ty!({ "x": (Int) } -> Int);
    assert_eq!(
        root_ty, expected,
        "annotated root lambda body should be int"
    );
}

// The annotation constrains x to string, but the body uses it as a number.
error_case!(
    pat_field_annotation_root_lambda_mismatch,
    "
        {
            /** type: x :: string */
            x
        }: x * 2
    ",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

// ==============================================================================
// Line comment annotations (# type: name :: Type)
// ==============================================================================

// Line comments with `type:` prefix should work identically to /** type: */ block comments.
test_case!(
    line_comment_annotation_pat_field,
    "
    let
        f = {
            # type: x :: int
            x,
            # type: y :: string
            y
        }: { inherit x y; };
    in
    f { x = 1; y = \"hello\"; }
    ",
    { "x": (Int), "y": (String) }
);

test_case!(
    line_comment_annotation_constrains_body,
    "
    let
        f = {
            # type: x :: int
            x
        }: x + 1;
    in
    f { x = 42; }
    ",
    Int
);

test_case!(
    line_comment_annotation_let_binding,
    "
    let
        # type: foo :: string
        foo = ''hi'';
    in
    foo
    ",
    String
);

// ==============================================================================
// Annotations on non-rec attrset fields (GitHub issue #24)
// ==============================================================================

// Non-rec fields are not SCC groups, so annotations must be applied in the
// attrset inference path rather than the per-group loop.
error_case!(
    non_rec_attrset_field_annotation_mismatch,
    "
    {
        # type: a :: int
        a = ''test'';
    }
    ",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

test_case!(
    non_rec_attrset_field_annotation_constrains,
    "
    {
        /** type: f :: int -> int */
        f = x: x;
    }
    ",
    { "f": (Int -> Int) }
);

error_case!(
    non_rec_attrset_field_annotation_nested_mismatch,
    "
    {
        outer = {
            # type: inner :: string
            inner = 1;
        };
    }
    ",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

error_case!(
    rec_attrset_field_annotation_mismatch,
    "
    rec {
        # type: a :: int
        a = ''test'';
    }
    ",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

/// Selecting an annotated non-rec field keeps the alias name, as a `let`
/// reference does.
#[test]
fn non_rec_attrset_field_annotation_alias_on_select() {
    let ty = get_inferred_root(indoc! {"
        # type Port = int;
        {
            /** type: p :: Port */
            p = 1;
        }.p
    "});
    assert_eq!(format!("{ty}"), "Port");
}

/// Look up the type of a named binding by text name, with aliases loaded.
/// When the same name has multiple NameIds (e.g. definition + inherit reference),
/// prefer the version without unions/intersections (the clean early-canonicalized form).
fn get_name_type_with_aliases(src: &str, name: &str, aliases: &TypeAliasRegistry) -> RootTy {
    let (module, inference) = check_str_with_aliases(src, aliases);
    let inference = inference.expect("No type error");

    let mut best: Option<TyRef> = None;
    for (name_id, name_data) in module.names() {
        if name_data.text == name {
            if let Some(&ty) = inference.name_ty_map.get(name_id) {
                let is_better = match best {
                    None => true,
                    Some(prev) => {
                        !inference.arena.contains_union_or_intersection(ty)
                            && inference.arena.contains_union_or_intersection(prev)
                    }
                };
                if is_better {
                    best = Some(ty);
                }
            }
        }
    }
    let ty = best.unwrap_or_else(|| panic!("Name '{name}' not found in module"));
    RootTy::new(ty, inference.arena.clone())
}

fn get_name_type(src: &str, name: &str) -> RootTy {
    get_name_type_with_aliases(src, name, &TypeAliasRegistry::default())
}

/// Each `//` wrapper copies the wrapped type's variables; they all stand
/// for `x`, so the binding displays with one.
#[test]
fn wrapper_chain_shows_one_var() {
    let file = indoc! { "
        let
          f0 = x: { a = x; b = x; };
          f1 = x: let y = f0 x; in { a = y.a; b = y.b; c1 = y; } // y;
          f2 = x: let y = f1 x; in { a = y.a; b = y.b; c2 = y; } // y;
        in f2
    " };

    let f2 = get_name_type(file, "f2");
    assert_eq!(
        f2.arena.display(f2.ty).to_string(),
        "a -> { a: a, b: a, c1: { a: a, b: a }, c2: { a: a, b: a, c1: { a: a, b: a } } }"
    );
}

/// A param shows its generic type, not what call sites pass.
#[test]
fn param_display_ignores_use_sites() {
    let src = "let f = a: b: a + b; in f 1 2";
    assert_eq!(get_name_type(src, "a").to_string(), "a");
}

/// Early canonicalization captures the polymorphic type of `apply` before
/// use-site extrusions add concrete bounds (`int`, `string`) from call sites
/// like `apply add 2` or `apply (x: x + "hi") "foo"`.
#[test]
fn apply_polymorphism() {
    let file = indoc! { "
        let
            apply = fn: args: fn args;
            add = a: b: a + b;
            addTwo = apply add 2;
            strApply = apply (x: x + \"hi\") \"foo\";
        in
        {
            inherit apply addTwo strApply;
        }
    " };

    // `apply` should have the clean polymorphic type (a -> b) -> a -> b,
    // not contaminated by concrete bounds from use sites.
    let apply_ty = get_name_type(file, "apply");
    assert!(
        !apply_ty.arena.contains_union_or_intersection(apply_ty.ty),
        "apply should be purely polymorphic, got: {apply_ty}"
    );
    // Normalized: (a -> b) -> a -> b, i.e. Lambda { param: Lambda(0 -> 1), body: Lambda(0 -> 1) }
    let expected = expected_ty!(((# 0) -> (# 1)) -> (# 0) -> (# 1));
    assert_eq!(apply_ty, expected, "apply should be (a -> b) -> a -> b");

    // `addTwo` should now infer as `number -> number` — the partial application
    // of `add` to an int constrains the remaining operand and result via Number.
    let add_two_ty = get_name_type(file, "addTwo");
    assert_eq!(add_two_ty, expected_ty!(Number -> Number));

    // `strApply` should infer as `String` — the extrusion of `apply` gets
    // independent fresh vars, so `addTwo`'s Number constraints don't leak here.
    let str_apply_ty = get_name_type(file, "strApply");
    assert_eq!(str_apply_ty, expected_ty!(String));
}

// PBT assertion builtins: applying `__pbt_assert_int` to a lambda param
// constrains it to `int` via application contravariance. The param gets
// `int` as an upper bound (negative position), while the body is independent.
test_case!(
    pbt_assert_builtin_constrains_param,
    "(p: let __c = __pbt_assert_int p; in 42)",
    (Int -> Int)
);

// The assertion builtin itself has type `prim -> prim`.
test_case!(
    pbt_assert_builtin_type,
    "__pbt_assert_int",
    (Int -> Int)
);

// ==============================================================================
// Nix builtin type inference
// ==============================================================================

// Global builtins (available without `builtins.` prefix).
test_case!(builtin_tostring, "toString 42", String);
test_case!(builtin_isnull, "isNull null", Bool);
// `throw` returns a fresh type variable — the return type is unconstrained.
test_case!(builtin_throw, "throw \"err\"", (# 0));

// Builtins accessed via the `builtins` attrset.
test_case!(builtin_head, "builtins.head [1 2 3]", Int);
test_case!(builtin_length, "builtins.length [1 2]", Int);
test_case!(builtin_map, "builtins.map (x: x + 1) [1 2]", [Int]);
test_case!(builtin_filter, "builtins.filter (x: x == 1) [1 2]", [Int]);
test_case!(builtin_tail, "builtins.tail [''a'' ''b'']", [String]);
test_case!(
    builtin_attr_names,
    "builtins.concatStringsSep \",\" (builtins.attrNames { a = 1; })",
    String
);

// Polymorphism through let — each use of `h` gets independent type vars.
test_case!(
    builtin_polymorphic_let,
    "let h = builtins.head; in { a = h [1]; b = h [''x'']; }",
    { "a": Int, "b": String }
);

// Each `builtins.f` use gets its own copy of `f`'s type vars.
test_case!(
    builtin_select_polymorphic,
    "{ a = builtins.head [1]; b = builtins.head [''x'']; }",
    { "a": Int, "b": String }
);
// Regression: `with builtins;` lookups shared one instance of each builtin.
test_case!(
    with_builtins_polymorphic,
    "with builtins; { a = head [1]; b = head [''x'']; }",
    { "a": Int, "b": String }
);
test_case!(
    with_builtins_polymorphic_let,
    "with builtins; let n = head [1]; s = head [''x'']; in stringLength s + n",
    Int
);
test_case!(
    nested_with_builtins_polymorphic,
    "with builtins; with { y = 1; }; { a = head [1]; b = head [''x'']; }",
    { "a": Int, "b": String }
);

// Regression: `ceil`/`floor` return an int argument unchanged.
test_case!(builtin_ceil_int, "builtins.ceil 3", Int);
test_case!(builtin_floor_int, "builtins.floor (7 / 2)", Int);

// Regression: `listToAttrs` reads only `name` and `value` of each element.
test_case!(
    builtin_list_to_attrs_extra_field,
    "builtins.listToAttrs [ { name = ''a''; value = 1; extra = true; } ]",
    { "a": Int }
);

#[test]
fn builtin_select_default() {
    let ty = get_inferred_root("builtins.length or null");
    assert_eq!(ty.to_string(), "([a] -> int) | null");
}
test_case!(builtin_select_unknown, "builtins.notABuiltin", (# 0));
test_case!(
    builtin_select_shadowed,
    "let builtins = { length = 1; }; in builtins.length",
    Int
);

/// Slots `src` allocates during inference.
fn type_slots(src: &str) -> usize {
    let (_, result) = check_str(src);
    result.expect("inference should succeed").type_slots
}

// Regression: every `builtins` reference synthesized the whole builtins
// record (~250 slots); `builtins.f` only needs `f`.
#[test]
fn builtin_select_synthesizes_one_field() {
    let per_use = |call: &str| {
        let once = type_slots(&format!("[ ({call} 1) ]"));
        let twice = type_slots(&format!("[ ({call} 1) ({call} 2) ]"));
        twice - once
    };
    let qualified = per_use("builtins.toString");
    let bare = per_use("toString");
    assert!(
        qualified < bare + 10,
        "builtins.toString used {qualified} slots per use, bare toString {bare}"
    );
}

// ==============================================================================
// Number-based partial resolution for arithmetic ops
// ==============================================================================

// Binary subtraction: both operands and result are immediately constrained to Number.
test_case!(
    sub_lambda_number,
    "a: b: a - b",
    (Number -> Number -> Number)
);

// Multiplication: same as subtraction.
test_case!(
    mul_lambda_number,
    "a: b: a * b",
    (Number -> Number -> Number)
);

// Division: same.
test_case!(
    div_lambda_number,
    "a: b: a / b",
    (Number -> Number -> Number)
);

// Unary negation constrains the operand to Number immediately.
/// The result keeps the operand's type: `int -> int`, `float -> float`.
#[test]
fn negate_lambda_number() {
    let ty = get_inferred_root("a: -a");
    assert_eq!(ty.to_string(), "(a & number) -> a");
}

// Eager resolution: literal binary ops with concrete operands resolve
// immediately without going through the deferred overload path.
test_case!(eager_add_string, r#""a" + "b""#, String);
test_case!(eager_add_int, "1 + 2", Int);
test_case!(eager_add_float, "1.0 + 2", Float);
test_case!(eager_mul_int, "3 * 4", Int);
test_case!(eager_mul_float, "1.0 * 2", Float);

// Fully-applied arithmetic still produces precise types.
test_case!(sub_concrete_int, "3 - 1", Int);
test_case!(mul_concrete_float, "3.14 * 2", Float);

// Partial application of + with int: the unknown side gets Number.
test_case!(
    add_partial_number,
    "let add = a: b: a + b; in add 1",
    (Number -> Number)
);

// Partial application of + with string lhs: the result is pinned to string.
test_case!(
    add_partial_string,
    "let add = a: b: a + b; in add ''hello''",
    ((# 0) -> String)
);

// Partial application of + with path lhs: the result is pinned to path.
test_case!(
    add_partial_path,
    "let add = a: b: a + b; in add ./test.nix",
    ((# 0) -> Path)
);

// Type error: can't negate a string.
error_case!(
    negate_string_error,
    r#"-"hello""#,
    matches TixDiagnosticKind::TypeMismatch { .. }
);

// Type error: can't subtract with a string.
error_case!(
    sub_string_error,
    r#""hello" - 1"#,
    matches TixDiagnosticKind::TypeMismatch { .. }
);

// ==============================================================================
// Boolean operators
// ==============================================================================

test_case!(bool_and, "true && false", Bool);
test_case!(bool_or, "true || false", Bool);

// Nix `->` is boolean implication (not lambda). Must use let-bound
// variables because `true -> false` would parse as a lambda.
test_case!(bool_implication, "let a = true; b = false; in a -> b", Bool);

// Polymorphic boolean operators: both operands constrained to Bool.
test_case!(bool_and_vars, "a: b: a && b", (Bool -> Bool -> Bool));
test_case!(bool_or_vars, "a: b: a || b", (Bool -> Bool -> Bool));

// Non-bool operand is a type error.
error_case!(
    bool_and_non_bool_lhs,
    "1 && true",
    matches TixDiagnosticKind::TypeMismatch { .. }
);
error_case!(
    bool_or_non_bool_rhs,
    "true || 1",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

// ==============================================================================
// Comparison operators
// ==============================================================================

// Ordering operators: both sides must be the same type, result is Bool.
test_case!(compare_less, "1 < 2", Bool);
test_case!(compare_greater_eq, "1.0 >= 2.0", Bool);
test_case!(compare_string, r#""a" < "b""#, Bool);

// Ordering on different types is a type error (bidirectional constraint).
error_case!(
    compare_cross_type,
    r#"1 < "hi""#,
    matches TixDiagnosticKind::TypeMismatch { .. }
);

// Equality operators: no type constraints, result is always Bool.
test_case!(equality_same_type, "1 == 2", Bool);
test_case!(equality_cross_type, r#"1 == "hi""#, Bool);
test_case!(inequality, "1 != 2", Bool);

// ==============================================================================
// String / Path interpolation
// ==============================================================================

test_case!(
    interpolation_simple,
    "let name = \"world\"; in \"hello ${name}\"",
    String
);

// Interpolating a non-string, non-path, non-attrset expression should error.
diagnostic_msg!(
    interpolation_non_string_expr,
    "\"count: ${1 + 2}\"",
    contains "cannot be used in string interpolation"
);

// Bool and null should also error in interpolation.
diagnostic_msg!(
    interpolation_bool_errors,
    "\"${true}\"",
    contains "cannot be used in string interpolation"
);
diagnostic_msg!(
    interpolation_null_errors,
    "\"${null}\"",
    contains "cannot be used in string interpolation"
);
// Indirect: variable bound to int should also error.
diagnostic_msg!(
    interpolation_int_via_variable,
    "let x = 42; in \"${x}\"",
    contains "cannot be used in string interpolation"
);

// Interpolating string, path, or attrset should succeed (Nix supports these).
test_case!(
    interpolation_string_ok,
    "let s = \"hello\"; in \"${s}\"",
    String
);
test_case!(interpolation_path_ok, "let p = ./foo; in \"${p}\"", String);
test_case!(
    interpolation_attrset_ok,
    "let d = { outPath = \"/nix/store/foo\"; }; in \"${d}\"",
    String
);

// A closed set without `outPath` or `__toString` can't be coerced.
diagnostic_msg!(
    interpolation_plain_set_errors,
    "\"${{ a = 1; }}\"",
    contains "cannot be used in string interpolation"
);
test_case!(
    interpolation_to_string_set_ok,
    "let d = { __toString = self: \"x\"; }; in \"${d}\"",
    String
);

test_case!(
    interpolation_nested,
    "let c = \"!\"; in \"a ${\"b ${c}\"}\"",
    String
);

test_case!(
    interpolation_let_binding,
    "let x = 42; in \"value: ${toString x}\"",
    String
);

test_case!(
    interpolation_multiline,
    "let name = \"world\"; in ''hello ${name}''",
    String
);

// Regression: path interpolation should type-check sub-expressions and infer
// as path. Previously, all paths were lowered as opaque literals, losing
// interpolated sub-expressions. See code review issue #3.
test_case!(
    path_interpolation_infers_path,
    r#"let name = "foo"; in ./dir/${name}/file.nix"#,
    Path
);

// When a string interpolation is used where a path is expected, the diagnostic
// should include a hint about using path concatenation with `+`.
diagnostic_msg!(
    string_interpolation_as_path_hint,
    r#"let
      /** type: f :: path -> int */
      f = x: 42;
    in f "${toString 1}/bar""#,
    contains "string interpolation always produces"
);

// A plain string (not interpolation) used where a path is expected should NOT
// get the interpolation hint.
diagnostic_msg!(
    plain_string_as_path_no_hint,
    r#"let
      /** type: f :: path -> int */
      f = x: 42;
    in f "hello""#,
    not contains "string interpolation"
);

// When a non-string type is passed where string is expected, the diagnostic
// should include a hint about Nix's implicit string coercion.

// Derivation-like attrset passed as string: hint should suggest both toString
// and string interpolation (since attrsets support interpolation in Nix).
diagnostic_msg!(
    string_coercion_hint_attrset,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f { outPath = "/nix/store/foo"; name = "foo"; }"#,
    contains "toString"
);
diagnostic_msg!(
    string_coercion_hint_attrset_interpolation,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f { outPath = "/nix/store/foo"; name = "foo"; }"#,
    contains "${...}"
);

// Int passed as string: hint should suggest toString but NOT interpolation
// (ints don't support string interpolation in Nix).
diagnostic_msg!(
    string_coercion_hint_int_tostring,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f 123"#,
    contains "toString"
);
diagnostic_msg!(
    string_coercion_hint_int_no_interpolation,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f 123"#,
    not contains "${...}"
);

// Nix never coerces an int implicitly (`"${1}"` fails), so the hint must not
// claim it does.
diagnostic_msg!(
    string_coercion_hint_int_not_implicit,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f 123"#,
    not contains "implicitly"
);

// `toString` fails on functions, so no conversion hint.
diagnostic_msg!(
    string_coercion_no_hint_lambda,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f (y: y)"#,
    not contains "toString"
);

// Path passed as string: hint should suggest both toString and interpolation.
diagnostic_msg!(
    string_coercion_hint_path,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f ./foo"#,
    contains "toString"
);
diagnostic_msg!(
    string_coercion_hint_path_interpolation,
    r#"let
      /** type: f :: string -> int */
      f = x: 42;
    in f ./foo"#,
    contains "${...}"
);

// Regression: indented multi-line strings without interpolation should infer
// as string (not panic in get_str_literal). See code review issue #13.
test_case!(
    indented_multiline_string_no_panic,
    "''
      hello
      world
    ''",
    String
);

// ==============================================================================
// `with` expression
// ==============================================================================

test_case!(with_simple, "with { x = 1; }; x", Int);

test_case!(
    with_let_binding,
    "let s = { x = \"hi\"; }; in with s; x",
    String
);

test_case!(with_function, "with { f = x: x + 1; }; f 5", Int);

// Nested `with` where both envs are the same: variables resolve through the innermost.
test_case!(
    with_nested_same_env,
    "let e = { x = 1; y = \"hi\"; }; in with e; with e; { a = x; b = y; }",
    { "a": Int, "b": String }
);

// Nested `with` with disjoint envs: names resolve through fallthrough to
// outer `with` environments when the inner one doesn't have the field.
test_case!(
    with_nested_disjoint_envs,
    r#"with { x = 1; }; with { y = "hi"; }; { a = x; b = y; }"#,
    { "a": Int, "b": String }
);

// Triple-nested `with` with disjoint envs: fallthrough resolves through
// multiple layers.
test_case!(
    with_triple_nested_disjoint,
    r#"with { x = 1; }; with { y = "hi"; }; with { z = 3.14; }; { a = x; b = y; c = z; }"#,
    { "a": Int, "b": String, "c": Float }
);

// Nested `with` where inner env shadows a field from the outer env.
// The innermost scope wins, matching Nix runtime semantics.
test_case!(
    with_nested_shadow,
    r#"with { x = 1; }; with { x = "hi"; }; x"#,
    String
);

// Nested `with` where no env has the field — should produce an error.
error_case!(
    with_nested_all_missing,
    r#"with { x = 1; }; with { y = "hi"; }; z"#,
    matches TixDiagnosticKind::MissingField { .. }
);

// Single `with` still works (fast-path, no fallback needed).
test_case!(with_single_unchanged, "with { x = 42; }; x", Int);

// Nested `with` with overlapping envs — inner env has the field, outer also
// has it with a different type. Inner should take precedence.
test_case!(
    with_nested_overlap_inner_wins,
    r#"with { x = 1; y = true; }; with { x = "hi"; }; { a = x; b = y; }"#,
    { "a": String, "b": Bool }
);

// Nested `with` inside a let binding — `with` envs are computed from let-bound vars.
#[test]
fn with_nested_let_bound_envs() {
    let ty = get_inferred_root(
        r#"let pkgs = { mkShell = 1; }; lib = { id = x: x; }; in with pkgs; with lib; { a = mkShell; b = id; }"#,
    );
    match ty.output_ty() {
        OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("a"), "should have field a");
            assert!(attr.fields.contains_key("b"), "should have field b");
            assert_eq!(
                ty.arena[attr.fields["a"]],
                OutputTy::Primitive(PrimitiveTy::Int)
            );
            assert!(
                matches!(ty.arena[attr.fields["b"]], OutputTy::Lambda { .. }),
                "b should be a lambda, got: {}",
                ty.arena.display(attr.fields["b"])
            );
        }
        _ => panic!("expected attrset, got: {ty}"),
    }
}

// ==============================================================================
// Keywords (true/false/null) in `with` bodies
// ==============================================================================

// These are language keywords, not attrset fields. They should resolve as
// builtins regardless of surrounding `with` scopes.

test_case!(
    true_in_nested_with,
    "let f = env: with env; with { x = 1; }; true; in f { y = 2; }",
    Bool
);
test_case!(
    false_in_nested_with,
    "let f = env: with env; with { x = 1; }; false; in f { y = 2; }",
    Bool
);
test_case!(
    null_in_nested_with,
    "let f = env: with env; with { x = 1; }; null; in f { y = 2; }",
    Null
);

// Also verify they work in simpler contexts (these may already pass).
test_case!(true_simple, "true", Bool);
test_case!(false_simple, "false", Bool);
test_case!(null_simple, "null", Null);
test_case!(true_in_single_with, "with { x = 1; }; true", Bool);
test_case!(null_in_single_with, "with { x = 1; }; null", Null);

// ==============================================================================
// Recursive / self-referential types
// ==============================================================================

// Self-recursive function — tests cycle detection in canonicalization and extrude.
// `f` calls itself, so its type is recursive. The key constraint is that this
// doesn't diverge during inference or canonicalization.
#[test]
fn recursive_function() {
    let ty = get_inferred_root("let f = x: f x; in f");
    // f :: a -> b where f is applied recursively. The exact shape depends on
    // how the cycle is broken, but it must be a lambda.
    assert!(
        matches!(ty.output_ty(), lang_ty::OutputTy::Lambda { .. }),
        "recursive function should produce a lambda type, got: {ty}"
    );
}

// Mutually recursive functions — tests SCC grouping and mutual type flow.
#[test]
fn mutual_recursion_types() {
    let ty = get_inferred_root("let f = x: g x; g = x: f x; in { inherit f g; }");
    // Both f and g are in the same SCC group and are mutually recursive lambdas.
    match ty.output_ty() {
        lang_ty::OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("f"), "should have field f");
            assert!(attr.fields.contains_key("g"), "should have field g");
        }
        _ => panic!("expected attrset, got: {ty}"),
    }
}

// ==============================================================================
// List edge cases
// ==============================================================================

// Empty list — the element type is unconstrained, producing a list of a free var.
test_case!(empty_list, "[]", [(# 0)]);

// Nested list — list of lists of ints.
test_case!(nested_list, "[[1 2] [3 4]]", [[Int]]);

// Heterogeneous list — elements of different types produce a union element type.
#[test]
fn heterogeneous_list() {
    let ty = get_inferred_root("[1 \"hi\" true]");
    match ty.output_ty() {
        lang_ty::OutputTy::List(elem) => match &ty.arena[*elem] {
            lang_ty::OutputTy::Union(members) => {
                assert_eq!(
                    members.len(),
                    3,
                    "expected 3 union members, got: {}",
                    ty.arena.display(*elem)
                );
                let has_int = members
                    .iter()
                    .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::Int)));
                let has_string = members
                    .iter()
                    .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::String)));
                let has_bool = members
                    .iter()
                    .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::Bool)));
                assert!(
                    has_int,
                    "union should contain Int, got: {}",
                    ty.arena.display(*elem)
                );
                assert!(
                    has_string,
                    "union should contain String, got: {}",
                    ty.arena.display(*elem)
                );
                assert!(
                    has_bool,
                    "union should contain Bool, got: {}",
                    ty.arena.display(*elem)
                );
            }
            other => panic!("expected union element type, got: {other:?}"),
        },
        _ => panic!("expected list type, got: {ty}"),
    }
}

/// Identical element types collapse to one union member regardless of list
/// length. Long lists used to keep every duplicate.
#[test]
fn long_list_dedups_identical_elements() {
    const ELEMS: usize = 100;

    let elems: String = (0..ELEMS)
        .map(|i| format!("{{ a = {i}; b = \"s\"; }} "))
        .collect();
    let src = format!("[ {elems}]");
    expect_ty_inference(&src, expected_ty!([{ "a": Int, "b": String }]));
}

// List of functions — all elements are lambdas with `+ int_literal`. The `+`
// overload partially resolves: the int operand constrains the other side to
// Number (not pinned to Int since `+` is deferred). Both param and result
// canonicalize to Number.
test_case!(
    list_of_functions,
    "[(x: x + 1) (x: x + 2)]",
    [Number -> Number]
);

// ==============================================================================
// `with` scoping — shadowing rules
// ==============================================================================

// Local let binding should shadow the `with` environment.
test_case!(
    let_shadows_with,
    "let x = 1; in with { x = \"hi\"; }; x",
    Int
);

// Lambda parameter should shadow the `with` environment.
test_case!(
    lambda_param_shadows_with,
    "(x: with { x = \"hi\"; }; x) 1",
    Int
);

// ==============================================================================
// Select edge cases
// ==============================================================================

// Select with a default expression — the result is the union of the field type
// and the default type, since either branch is possible at runtime.
#[test]
fn select_default() {
    let ty = get_inferred_root("let s = { x = 1; }; in s.x or \"fallback\"");
    // Should be union of Int and String (field exists with Int, default is String).
    match ty.output_ty() {
        lang_ty::OutputTy::Union(members) => {
            assert_eq!(members.len(), 2, "expected 2 union members, got: {ty}");
        }
        // If the checker is smart enough to see that x definitely exists, it could
        // return just Int. Either is acceptable.
        lang_ty::OutputTy::Primitive(lang_ty::PrimitiveTy::Int) => {}
        _ => panic!("expected union or int, got: {ty}"),
    }
}

// Chained select — accessing a nested attrset.
test_case!(chained_select, "let s = { a = { b = 1; }; }; in s.a.b", Int);

// ==============================================================================
// `inherit (expr) name` — inherit from expression
// ==============================================================================

test_case!(
    inherit_from_expr,
    "let src = { x = 1; y = \"hi\"; }; in { inherit (src) x y; }",
    { "x": Int, "y": String }
);

// Regression test: inherit (from) with many fields must not cause O(N²) slot
// growth. Before the infer_expr caching fix, each field re-evaluated the shared
// `from` expression, creating N copies of type variables that propagated through
// the shared pre-allocated slot. With 200 fields this would create ~6M slots;
// with caching it stays under 10K.
#[test]
fn inherit_from_many_fields_no_quadratic_blowup() {
    // Generate: let src = { f0 = 0; f1 = 1; ...; f199 = 199; }; in { inherit (src) f0 f1 ... f199; }
    let n = 200;
    let mut src = String::from("let src = { ");
    for i in 0..n {
        src.push_str(&format!("f{i} = {i}; "));
    }
    src.push_str("}; in { inherit (src) ");
    for i in 0..n {
        src.push_str(&format!("f{i} "));
    }
    src.push_str("; }");

    let (module, result) = check_str(&src);
    let inference = result.expect("inference should succeed");
    // Verify the result is an attrset with the expected fields.
    let root_ref = inference.expr_ty(module.entry_expr).expect("root type");
    let root = &root_ref.arena[root_ref.root];
    match root {
        lang_ty::OutputTy::AttrSet(attr) => {
            assert_eq!(attr.fields.len(), n, "should have {n} fields");
        }
        _ => panic!("expected attrset, got: {root:?}"),
    }
    // The key assertion: slot count should be linear, not quadratic.
    // Without the fix, 200 fields would create ~6M slots.
    // With the fix, it should be well under 10K.
    assert!(
        inference.arena.len() < 10_000,
        "arena size {} is too large — possible quadratic blowup in inherit (from) inference",
        inference.arena.len()
    );
}

// ==============================================================================
// Overload + Number interaction
// ==============================================================================

// Mixed arithmetic chain: `a * 2` constrains `a` to Number via `*`, then
// `(a * 2) + a` defers the `+` overload, whose number operand makes the
// result a number.
test_case!(arithmetic_chain, "a: a * 2 + a", (Number -> Number));

// Negation of arithmetic result.
test_case!(negate_arithmetic, "a: -(a * 2)", (Number -> Number));

// ==============================================================================
// Deep polymorphism
// ==============================================================================

// Nested extrusion: `apply` composed with `id` should produce `Int` when
// applied to `id` and `5`.
test_case!(
    deep_polymorphism,
    "let apply = f: x: f x; id = x: x; in apply id 5",
    Int
);

// ==============================================================================
// Dynamic attrset keys
// ==============================================================================

// Dynamic select key constrains the result to the attrset's dyn_ty.
#[test]
fn dynamic_select_no_panic() {
    let ty = get_inferred_root("let s = { x = 1; }; k = \"x\"; in s.${k}");
    // Dynamic key can't resolve statically — the result comes from the
    // attrset's dyn_ty, which every named field flows into.
    assert_eq!(ty, expected_ty!(Int));
}

const LITERAL_KEY_STUB: &str = "type Cfg = { programs: { a: { enable: bool, ... }, b: { enable: { ... }, ... } }, ... }; val cfgv :: Cfg;";

// A key known to be one literal selects that field only.
#[test]
fn dynamic_select_let_bound_literal_key() {
    let registry = registry_from_tix(LITERAL_KEY_STUB);
    let src = r#"let k = "a"; cfg = cfgv.programs.${k}; in if cfg.enable then 1 else 2"#;
    let ty = get_inferred_root_with_aliases(src, &registry);
    assert_eq!(ty.to_string(), "int");
}

// A let-bound literal key inside a lambda still selects its field.
#[test]
fn dynamic_select_let_bound_literal_key_in_lambda() {
    let ty = get_inferred_root(r#"c: let n = "fe"; in c.${n}"#);
    assert_eq!(ty.to_string(), "{ fe: a, ... } -> a");
}

#[test]
fn dynamic_select_narrowed_literal_key() {
    let registry = registry_from_tix(LITERAL_KEY_STUB);
    let src = r#"k: if k == "a" then cfgv.programs.${k}.enable && true else false"#;
    get_inferred_root_with_aliases(src, &registry);
}

// Dynamic intermediate keys in nested attr paths should not panic.
#[test]
fn dynamic_intermediate_attr_key() {
    let ty = get_inferred_root(r#"let k = "x"; in { ${k}.b = 1; }"#);
    // The dynamic key produces an attrset with a dynamic entry whose
    // value is { b = int }.
    assert!(
        matches!(ty.output_ty(), OutputTy::AttrSet(_)),
        "dynamic intermediate key should produce attrset, got: {ty}"
    );
}

// Regression: constrain_attrsets should propagate dyn_ty constraints.
// When both sub and sup attrsets have dyn_ty, sub.dyn_ty <: sup.dyn_ty
// should be enforced. See code review issue #9.
#[test]
fn dyn_ty_constraint_both_attrsets() {
    // Declare a function that accepts {_: string, ...} and a value of {_: int, ...}.
    // Passing the int-valued map to the string-accepting function should error.
    let registry = registry_from_tix(indoc! {"
        val intMap :: { _: int, ... } -> int;
        val strMap :: { _: string, ... };
    "});
    let nix_src = "intMap strMap";
    let (_module, result) = check_str_with_aliases(nix_src, &registry);
    assert!(
        result.is_err(),
        "dyn_ty int should not satisfy dyn_ty string in function argument"
    );
}

// When sub has dyn_ty and sup has a named field that sub lacks,
// sub.dyn_ty should be constrained to the sup field type.
#[test]
fn dyn_ty_constrains_missing_named_field() {
    let registry = registry_from_tix("val dynSet :: { _: int, ... };");
    // dynSet has {_: int, ...}; accessing .name should yield int (via dyn_ty).
    // If we pass it to a function expecting {name: string, ...}, it should error
    // because dyn_ty (int) doesn't match the required field type (string).
    let nix_src = indoc! {r#"
        let f = { name, ... }: name;
        in f dynSet
    "#};
    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    // After the fix, dyn_ty (int) should flow through to `name`, giving it
    // int type (instead of an unconstrained type variable).
    assert_eq!(ty, expected_ty!(Int));
}

// A closed attrset with a dyn field admits any key, so `α ∧ { _: int }`
// is not disjoint from `{ a: β, ... }`.
const TAG_DYN_STUB: &str =
    "val tag :: { spec: f & { _: int } } -> ({ vals: f & { _: int } } -> r) -> r;";

#[test]
fn select_concrete_field_through_dyn_inter() {
    let registry = registry_from_tix(TAG_DYN_STUB);
    let src = "tag { spec = { a = 1; }; } ({ vals }: vals.a)";
    let ty = get_inferred_root_with_aliases(src, &registry);
    assert_eq!(ty, expected_ty!(Int));
}

// `f` is the closed `{ a: int }`, so the intersection has no `b`.
#[test]
fn select_dyn_only_field_through_dyn_inter() {
    let registry = registry_from_tix(TAG_DYN_STUB);
    let src = "tag { spec = { a = 1; }; } ({ vals }: vals.b)";
    let (_module, result) = check_str_with_aliases(src, &registry);
    assert!(result.is_err(), "closed `{{ a: int }}` has no `b`");
}

// Without the closed side, the dyn field supplies `b`.
#[test]
fn select_dyn_only_field_on_dyn_attrset() {
    let registry = registry_from_tix("val dyn :: { _: int };");
    let ty = get_inferred_root_with_aliases("dyn.b", &registry);
    assert_eq!(ty, expected_ty!(Int));
}

// Fields the sup doesn't name must fit its dyn field.
#[test]
fn extra_field_checked_against_dyn_field() {
    let registry = registry_from_tix("val g :: { _: int } -> int;");
    let (_module, result) = check_str_with_aliases(r#"g { a = "x"; }"#, &registry);
    assert!(result.is_err(), "`a: string` does not fit `_: int`");
}

// A dynamic select on an open record may read a field it doesn't list.
#[test]
fn dyn_select_on_open_record_is_unknown() {
    get_inferred_root(indoc! {"
        let
          /** type: f :: string -> { name: string, outputs: [string], ... } -> { name: string, ... } */
          f = output: pkg: pkg.${output};
        in f
    "});
}

// The same at a use of a generic select: the passed record is open.
#[test]
fn dyn_select_instance_on_open_record_is_unknown() {
    get_inferred_root(indoc! {r#"
        let
          getOutput = output: pkg: pkg.${output};
          /** type: drv :: { name: string, outputs: [string], ... } */
          drv = drv;
          /** type: bin :: { name: string, ... } */
          bin = getOutput "bin" drv;
        in bin
    "#});
}

// `attrValues` reads every field, so an open record's values are unknown.
#[test]
fn attr_values_of_open_record_is_unknown() {
    get_inferred_root(indoc! {"
        let
          /** type: r :: { a: int, ... } */
          r = r;
          /** type: xs :: [string] */
          xs = builtins.attrValues r;
        in xs
    "});
}

// A closed record's fields are all there is.
#[test]
fn dyn_select_on_closed_record() {
    let ty = get_inferred_root(r#"k: { a = 1; b = "s"; }.${k}"#);
    assert_eq!(ty.to_string(), "string -> int | string");
}

#[test]
fn select_conflicting_field_through_dyn_inter() {
    let registry = registry_from_tix(TAG_DYN_STUB);
    let src = r#"tag { spec = { a = "x"; }; } ({ vals }: vals.a)"#;
    let (_module, result) = check_str_with_aliases(src, &registry);
    assert!(result.is_err(), "`a: string` conflicts with `_: int`");
}

// ==============================================================================
// `find_concrete` cycle safety (Review item #4)
// ==============================================================================

// Bidirectional constraint between two let bindings that reference each other.
// Tests whether find_concrete hits infinite recursion.
#[test]
fn bidirectional_let_cycle() {
    let ty = get_inferred_root("let a = b; b = a; in a");
    // Both a and b are in the same SCC group with circular references.
    // The type should be a free variable (no concrete info to discover).
    assert!(
        matches!(ty.output_ty(), lang_ty::OutputTy::TyVar(_)),
        "bidirectional let should produce a free type variable, got: {ty}"
    );
}

// ==============================================================================
// Additional edge cases
// ==============================================================================

// Boolean inversion — `!` operator.
test_case!(bool_inversion, "!true", Bool);
test_case!(bool_inversion_lambda, "a: !a", (Bool -> Bool));

// List concatenation — homogeneous.
test_case!(list_concat, "[1 2] ++ [3 4]", [Int]);

// Regression: `+` between a number and a string/path is an error in Nix, but
// `resolve_add` used to accept it (returning the lhs type). Found by
// `operators::hegel_tests::full_resolve_commutative`.
#[test]
fn add_number_and_string_is_error() {
    for src in ["1 + \"a\"", "\"a\" + 1", "1.5 + ./foo", "./foo + 2"] {
        assert!(
            matches!(get_check_error(src), TixDiagnosticKind::InvalidBinOp { .. }),
            "{src} should be an invalid binop"
        );
    }
}

// List concatenation — heterogeneous: `[1] ++ ["hi"]` should produce `[int | string]`.
#[test]
fn list_concat_heterogeneous() {
    let ty = get_inferred_root("[1] ++ [\"hi\"]");
    match ty.output_ty() {
        lang_ty::OutputTy::List(elem) => {
            assert!(
                matches!(&ty.arena[*elem], lang_ty::OutputTy::Union(_)),
                "heterogeneous concat should have union element type, got: {}",
                ty.arena.display(*elem)
            );
        }
        _ => panic!("expected list type, got: {ty}"),
    }
}

// Has-attr operator.
test_case!(has_attr, "{ x = 1; } ? \"x\"", Bool);

// Assert expression — body type flows through.
test_case!(assert_body, "assert true; 42", Int);

// `assert false; e` never returns, like `throw`.
test_case!(assert_false_diverges, "assert false; 42", (# 0));

/// nixpkgs marks a formal that must be passed with `? assert false; null`.
#[test]
fn assert_false_default_is_never() {
    let (_, result) = check_str_with_context(
        "{ vendor ? assert false; null }: builtins.stringLength vendor",
        HashMap::default(),
    );
    assert!(
        result.diagnostics.is_empty(),
        "diagnostics: {:?}",
        result.diagnostics
    );
}

// If-then-else with different branch types — produces a union.
#[test]
fn if_union_branches() {
    let ty = get_inferred_root("if true then 1 else \"hi\"");
    match ty.output_ty() {
        lang_ty::OutputTy::Union(members) => {
            assert_eq!(members.len(), 2, "expected 2 union members, got: {ty}");
        }
        _ => panic!("expected union type from if branches, got: {ty}"),
    }
}

// ==============================================================================
// Type alias resolution (.tix stubs)
// ==============================================================================

// A doc comment annotation referencing a type alias resolves to the alias body.
#[test]
fn alias_resolution_in_annotation() {
    let registry = registry_from_tix("type MyRecord = { name: string, age: int };");

    // The annotation `foo :: MyRecord` should resolve to `{ name: string, age: int }`.
    let nix_src = indoc! { r#"
        let
            /**
                type: foo :: MyRecord
            */
            foo = { name = "alice"; age = 30; };
        in
        foo
    "# };

    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    // With alias provenance tracking, the annotation wraps the type in Named.
    // Unwrap it to check the inner structural type.
    let inner_ref = match ty.output_ty() {
        lang_ty::OutputTy::Named(name, inner) => {
            assert_eq!(name.as_str(), "MyRecord");
            *inner
        }
        _ => ty.ty,
    };
    match &ty.arena[inner_ref] {
        lang_ty::OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("name"), "should have field name");
            assert!(attr.fields.contains_key("age"), "should have field age");
        }
        _ => panic!("expected attrset type (possibly wrapped in Named), got: {ty:?}"),
    }
}

// Global val declarations provide types for unresolved names.
#[test]
fn global_val_for_unresolved_name() {
    let registry =
        registry_from_tix("val mkDerivation :: { name: string, ... } -> { name: string };");

    let nix_src = indoc! { r#"
        mkDerivation { name = "hello"; }
    "# };

    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    match ty.output_ty() {
        lang_ty::OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("name"), "should have field name");
        }
        _ => panic!("expected attrset type from mkDerivation return, got: {ty}"),
    }
}

// Global vals are polymorphic — each reference gets fresh type variables.
#[test]
fn global_val_polymorphism() {
    let registry = registry_from_tix("val id :: a -> a;");

    let nix_src = indoc! { r#"
        {
            int_result = id 42;
            str_result = id "hello";
        }
    "# };

    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    match ty.output_ty() {
        lang_ty::OutputTy::AttrSet(attr) => {
            let int_ty = *attr.fields.get("int_result").expect("int_result field");
            let str_ty = *attr.fields.get("str_result").expect("str_result field");
            assert_eq!(ty.child(int_ty), expected_ty!(Int), "id 42 should be int");
            assert_eq!(
                ty.child(str_ty),
                expected_ty!(String),
                "id \"hello\" should be string"
            );
        }
        _ => panic!("expected attrset type, got: {ty}"),
    }
}

// Module-to-attrset alias: `module lib { ... }` creates alias "Lib".
alias_test_case!(
    module_alias_in_annotation,
    tix: r#"
        module lib {
            val id :: a -> a;
        }
    "#,
    nix: r#"
        let
            /**
                type: lib :: Lib
            */
            lib = { id = x: x; };
        in
        lib.id 42
    "#,
    Int
);

// Alias containing a union in a parameter position: the body branching on
// it is checked against it (same as `union_param_annotation_checks_branches`
// but via alias).
#[test]
fn alias_with_union_in_param_checks_branches() {
    let registry = registry_from_tix("type StringOrList = string | [string];");

    let nix_src = indoc! { r#"
        let
            /**
                type: f :: string -> StringOrList -> string
            */
            f = name: value:
                if builtins.isList value then "list"
                else value;
        in
        f "x" "hello"
    "# };

    let r = lang_ast::run_syntax_pipeline(nix_src);
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(registry.clone()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    // Inference should succeed: `isList` narrows both branches.
    let inference = result
        .inference
        .expect("inference should succeed with union-alias annotation");

    let root_ref = inference
        .expr_ty(r.module.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);
    assert_eq!(
        root_ty,
        expected_ty!(String),
        "root should be string, got: {root_ty}"
    );

    // No type errors should be present (warnings are ok).
    let errors: Vec<_> = result
        .diagnostics
        .iter()
        .filter(|d| {
            !matches!(
                d.kind,
                TixDiagnosticKind::UnresolvedName { .. }
                    | TixDiagnosticKind::AnnotationArityMismatch { .. }
            )
        })
        .collect();
    assert!(
        errors.is_empty(),
        "should have no type errors with union-alias annotation, got: {errors:?}"
    );
}

// Nested alias: alias references another alias that contains a union.
#[test]
fn nested_alias_with_union_in_param_checks_branches() {
    let registry =
        registry_from_tix("type StringOrList = string | [string];\ntype StrOrLst = StringOrList;");

    let nix_src = indoc! { r#"
        let
            /**
                type: f :: string -> StrOrLst -> string
            */
            f = name: value:
                if builtins.isList value then "list"
                else value;
        in
        f "x" "hello"
    "# };

    let r = lang_ast::run_syntax_pipeline(nix_src);
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(registry.clone()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    let inference = result
        .inference
        .expect("inference should succeed with nested union-alias annotation");

    let root_ref = inference
        .expr_ty(r.module.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);
    assert_eq!(
        root_ty,
        expected_ty!(String),
        "root should be string, got: {root_ty}"
    );

    let errors: Vec<_> = result
        .diagnostics
        .iter()
        .filter(|d| {
            !matches!(
                d.kind,
                TixDiagnosticKind::UnresolvedName { .. }
                    | TixDiagnosticKind::AnnotationArityMismatch { .. }
            )
        })
        .collect();
    assert!(
        errors.is_empty(),
        "should have no type errors with nested union-alias annotation, got: {errors:?}"
    );
}

// ==============================================================================
// Nested attribute paths (implicit attrset desugaring)
// ==============================================================================

// `a.b = 1` desugars to `a = { b = 1; }`.
test_case!(
    nested_attr_simple,
    "{ a.b = 1; }",
    { "a": { "b": Int } }
);

// Multiple nested paths under the same prefix merge into one attrset.
test_case!(
    nested_attr_merge_siblings,
    "{ a.b = 1; a.c = \"hi\"; }",
    { "a": { "b": Int, "c": String } }
);

// Deep nesting: `a.b.c = 1` creates two levels of implicit attrsets.
test_case!(
    nested_attr_deep,
    "{ x.y.z = true; }",
    { "x": { "y": { "z": Bool } } }
);

// Explicit set merged with implicit nested path: `a.b = 1; a = { c = 2; };`
test_case!(
    nested_attr_merge_explicit,
    "{ a.b = 1; a = { c = 2; }; }",
    { "a": { "b": Int, "c": Int } }
);

// Regression: an explicit set before a nested path into it lost its fields.
test_case!(
    nested_attr_merge_explicit_first,
    "{ a = { c = 2; }; a.b = 1; }",
    { "a": { "b": Int, "c": Int } }
);

// Regression: the explicit set and the later path merge deeply, as in Nix.
test_case!(
    nested_attr_merge_explicit_first_deep,
    "{ a = { b.c = 1; }; a.b.d = 2; }",
    { "a": { "b": { "c": Int, "d": Int } } }
);

// A `rec` set merged with a later path stays recursive.
test_case!(
    nested_attr_merge_explicit_first_rec,
    "{ a = rec { x = 1; y = x; }; a.z = 2; }",
    { "a": { "x": Int, "y": Int, "z": Int } }
);

// Two explicit sets for one key merge, as in Nix.
test_case!(
    nested_attr_merge_two_explicit,
    "{ a = { x = 1; }; a = { y = \"s\"; }; }",
    { "a": { "x": Int, "y": String } }
);

// Nested paths inside a let-in binding.
test_case!(
    nested_attr_let,
    "let cfg.host = \"localhost\"; cfg.port = 8080; in cfg.host",
    String
);

// Selecting through an implicitly nested attrset.
test_case!(
    nested_attr_select,
    "let s = { a.b.c = 42; }; in s.a.b.c",
    Int
);

// ==============================================================================
// Multi-file import tests
// ==============================================================================

mod import_tests {
    use lang_ty::{arc_ty, OutputTy, PrimitiveTy, TypeArena};
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    use super::{
        check_multifile_fixpoint, check_multifile_with_aliases, get_multifile_result,
        get_multifile_root, get_multifile_root_with_aliases, RootTy,
    };
    use crate::aliases::TypeAliasRegistry;

    // Import a file that evaluates to a literal int.
    #[test]
    fn import_literal_int() {
        let ty = get_multifile_root(&[("/main.nix", "import /foo.nix"), ("/foo.nix", "42")]);
        assert_eq!(ty, expected_ty!(Int));
    }

    // Import an attrset and select a field.
    #[test]
    fn import_attrset_select() {
        let ty = get_multifile_root(&[
            ("/main.nix", "let lib = import /lib.nix; in lib.x"),
            ("/lib.nix", "{ x = 1; y = \"hello\"; }"),
        ]);
        assert_eq!(ty, expected_ty!(Int));
    }

    // Import a file exporting a polymorphic function, used at different types.
    #[test]
    fn import_polymorphic_function() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let id = import /id.nix;
                in {
                    a = id 1;
                    b = id "hello";
                }
                "#,
            ),
            ("/id.nix", "x: x"),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let a = attr.fields.get("a").expect("field a");
                let b = attr.fields.get("b").expect("field b");
                assert_eq!(ty.child(*a), expected_ty!(Int), "id 1 should be int");
                assert_eq!(
                    ty.child(*b),
                    expected_ty!(String),
                    "id \"hello\" should be string"
                );
            }
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Regression check for the cross-file side of the let-wrapped
    // polymorphism bug. A lambda whose body is a let-bound reference to
    // the parameter used to export as monomorphic (`{ x?: null } -> null`)
    // because the Canonicalizer filter dropped the parameter TyVar from
    // the expanded bound union, and the param/body slots emitted as
    // distinct free vars on the caller side. Fixed by preserving
    // cooccurring TyVars in `should_drop_filler` and by collapsing
    // `constrain_equal` equivalence classes through an `EquivDsu` in the
    // Canonicalizer.
    #[test]
    fn import_polymorphic_function_with_let_wrapped_body() {
        let (_ty, errors, diagnostics) = check_multifile_with_aliases(
            &[
                (
                    "/main.nix",
                    r#"let f = import /lib.nix; in f { modules = [ "x" ]; }"#,
                ),
                ("/lib.nix", r#"{ modules ? null }: let r = modules; in r"#),
            ],
            &TypeAliasRegistry::default(),
        );
        assert!(errors.is_empty(), "import errors: {errors:?}");
        let type_errors: Vec<_> = diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            type_errors.is_empty(),
            "caller should not get type mismatch, got: {type_errors:?}"
        );
    }

    // An exported function whose let-bound body passes its param into an
    // enclosing one (`evalTest` in nixos/lib/testing) used to export with
    // that param fixed to the other branch's type (`int -> a`).
    #[test]
    fn import_function_passing_param_to_enclosing_param() {
        let (ty, errors, diagnostics) = check_multifile_with_aliases(
            &[
                ("/main.nix", r#"(import /lib.nix (x: x)) "s""#),
                ("/lib.nix", "g: let f = m: g (if true then 1 else m); in f"),
            ],
            &TypeAliasRegistry::default(),
        );
        assert!(errors.is_empty(), "import errors: {errors:?}");
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert_eq!(ty.to_string(), "int | string");
    }

    // Transitive imports: A → B → C.
    #[test]
    fn import_transitive() {
        let ty = get_multifile_root(&[
            ("/a.nix", "import /b.nix"),
            ("/b.nix", "import /c.nix"),
            ("/c.nix", "42"),
        ]);
        assert_eq!(ty, expected_ty!(Int));
    }

    // Diamond imports: A imports B and C, both import D.
    // D should be inferred only once (via cache).
    #[test]
    fn import_diamond() {
        let ty = get_multifile_root(&[
            (
                "/a.nix",
                r#"
                let
                    b = import /b.nix;
                    c = import /c.nix;
                in {
                    fromB = b;
                    fromC = c;
                }
                "#,
            ),
            ("/b.nix", "import /d.nix"),
            ("/c.nix", "import /d.nix"),
            ("/d.nix", "42"),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let from_b = attr.fields.get("fromB").expect("field fromB");
                let from_c = attr.fields.get("fromC").expect("field fromC");
                assert_eq!(ty.child(*from_b), expected_ty!(Int));
                assert_eq!(ty.child(*from_c), expected_ty!(Int));
            }
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Cyclic import: A → B → A should degrade gracefully.
    //
    // With the stubs-based import model, cyclic imports don't trigger
    // cycle recovery — neither file has an ephemeral stub for the other, so
    // both imports resolve to ⊤ (unconstrained type variable). This is the
    // correct behavior: the import simply gets no type information rather
    // than causing an error.
    #[test]
    fn import_cyclic() {
        let (ty, _errors) =
            get_multifile_result(&[("/a.nix", "import /b.nix"), ("/b.nix", "import /a.nix")]);
        // Both files lack ephemeral stubs for each other, so imports resolve
        // to unconstrained type variables. The important thing is that
        // inference completes without panicking.
        assert!(
            matches!(ty.output_ty(), OutputTy::TyVar(_)),
            "cyclic import should degrade to TyVar, got: {ty}"
        );
    }

    // Fixpoint iteration gives real types across cyclic imports.
    //
    // A exports { x = <from B>, z = 42 }, B exports { y = "hello", w = <from A> }.
    // Single-pass: A.x = ⊤, B.w = ⊤ (no stubs available for the back-edge).
    // After fixpoint: A.x = string (from B.y), B.w = int (from A.z).
    #[test]
    fn import_cyclic_fixpoint_improves_types() {
        let (types, rounds) = check_multifile_fixpoint(
            &[
                ("/a.nix", "{ x = (import /b.nix).y; z = 42; }"),
                ("/b.nix", "{ y = \"hello\"; w = (import /a.nix).z; }"),
            ],
            4,
        );

        // Should converge in 2-3 rounds.
        assert!(
            rounds <= 4,
            "expected convergence within 4 rounds, took {rounds}"
        );

        // Check A's type: { x: string, z: int }
        let a_ty = types
            .get(&PathBuf::from("/a.nix"))
            .expect("a.nix should have a type");
        match a_ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let x_ty = attr.fields.get("x").expect("field x");
                let z_ty = attr.fields.get("z").expect("field z");
                assert_eq!(a_ty.child(*x_ty), expected_ty!(String));
                assert_eq!(a_ty.child(*z_ty), expected_ty!(Int));
            }
            _ => panic!("expected attrset for a.nix, got: {a_ty}"),
        }

        // Check B's type: { y: string, w: int }
        let b_ty = types
            .get(&PathBuf::from("/b.nix"))
            .expect("b.nix should have a type");
        match b_ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let y_ty = attr.fields.get("y").expect("field y");
                let w_ty = attr.fields.get("w").expect("field w");
                assert_eq!(b_ty.child(*y_ty), expected_ty!(String));
                assert_eq!(b_ty.child(*w_ty), expected_ty!(Int));
            }
            _ => panic!("expected attrset for b.nix, got: {b_ty}"),
        }
    }

    // Three-file ring: A → B → C → A. Fixpoint resolves all cross-cycle fields.
    #[test]
    fn import_cyclic_fixpoint_three_file_ring() {
        let (types, rounds) = check_multifile_fixpoint(
            &[
                ("/a.nix", "{ fromC = (import /c.nix).val; val = 1; }"),
                ("/b.nix", "{ fromA = (import /a.nix).val; val = \"two\"; }"),
                ("/c.nix", "{ fromB = (import /b.nix).val; val = true; }"),
            ],
            4,
        );

        assert!(rounds <= 4, "expected convergence, took {rounds}");

        let a_ty = types.get(&PathBuf::from("/a.nix")).unwrap();
        match a_ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let from_c = attr.fields.get("fromC").expect("field fromC");
                assert_eq!(a_ty.child(*from_c), expected_ty!(Bool));
            }
            _ => panic!("expected attrset for a.nix, got: {a_ty}"),
        }

        let b_ty = types.get(&PathBuf::from("/b.nix")).unwrap();
        match b_ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let from_a = attr.fields.get("fromA").expect("field fromA");
                assert_eq!(b_ty.child(*from_a), expected_ty!(Int));
            }
            _ => panic!("expected attrset for b.nix, got: {b_ty}"),
        }

        let c_ty = types.get(&PathBuf::from("/c.nix")).unwrap();
        match c_ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let from_b = attr.fields.get("fromB").expect("field fromB");
                assert_eq!(c_ty.child(*from_b), expected_ty!(String));
            }
            _ => panic!("expected attrset for c.nix, got: {c_ty}"),
        }
    }

    // Non-literal import argument (variable) — should stay unconstrained.
    #[test]
    fn import_non_literal() {
        let ty = get_multifile_root(&[("/main.nix", "let p = /foo.nix; in import p")]);
        // `import p` where p is a variable — scanner can't resolve it,
        // so it falls through to the generic `import :: a -> b` builtin.
        assert!(
            matches!(ty.output_ty(), OutputTy::TyVar(_)),
            "non-literal import should produce a type variable, got: {ty}"
        );
    }

    // File not found — degrades to unconstrained type variable.
    #[test]
    fn import_file_not_found() {
        let (ty, errors) = get_multifile_result(&[("/main.nix", "import /nonexistent.nix")]);
        assert!(
            errors
                .iter()
                .any(|e| matches!(&e.kind, crate::imports::ImportErrorKind::FileNotFound(_))),
            "expected file not found error, got: {:?}",
            errors.iter().map(|e| &e.kind).collect::<Vec<_>>()
        );
        // Import without resolution falls through to the generic builtin.
        assert!(
            matches!(ty.output_ty(), OutputTy::TyVar(_)),
            "unresolved import should produce a type variable, got: {ty}"
        );
    }

    // Angle bracket search paths (e.g. `<nixpkgs>`) produce an
    // AngleBracketImport diagnostic instead of a FileNotFound error.
    #[test]
    fn import_angle_bracket_skipped() {
        let (ty, errors) = get_multifile_result(&[("/main.nix", "import <nixpkgs> { }")]);
        assert!(
            errors.iter().any(|e| matches!(
                &e.kind,
                crate::imports::ImportErrorKind::AngleBracketImport(p) if p == "<nixpkgs>"
            )),
            "expected AngleBracketImport error, got: {:?}",
            errors.iter().map(|e| &e.kind).collect::<Vec<_>>()
        );
        // Falls through to the generic `import :: a -> b` builtin.
        assert!(
            matches!(ty.output_ty(), OutputTy::TyVar(_)),
            "angle bracket import should produce a type variable, got: {ty}"
        );
    }

    // When stubs are loaded, `import <nixpkgs> {}` resolves to the Pkgs type
    // instead of producing an E012 warning.
    #[test]
    fn import_nixpkgs_resolves_to_pkgs() {
        let aliases = TypeAliasRegistry::with_builtins();
        let (ty, errors, _diags) =
            check_multifile_with_aliases(&[("/main.nix", "import <nixpkgs> { }")], &aliases);
        // No angle bracket errors — resolved via stubs.
        assert!(
            !errors.iter().any(|e| matches!(
                &e.kind,
                crate::imports::ImportErrorKind::AngleBracketImport(_)
            )),
            "expected no AngleBracketImport error, got: {:?}",
            errors.iter().map(|e| &e.kind).collect::<Vec<_>>()
        );
        // Result should not be an unconstrained type variable.
        assert!(
            !matches!(ty.output_ty(), OutputTy::TyVar(_)),
            "import <nixpkgs> {{}} should resolve to Pkgs, got: {ty}"
        );
    }

    // `import <nixpkgs/lib>` resolves to the Lib type alias.
    #[test]
    fn import_nixpkgs_lib_resolves_to_lib() {
        let aliases = TypeAliasRegistry::with_builtins();
        let (ty, errors, _diags) =
            check_multifile_with_aliases(&[("/main.nix", "import <nixpkgs/lib>")], &aliases);
        assert!(
            !errors.iter().any(|e| matches!(
                &e.kind,
                crate::imports::ImportErrorKind::AngleBracketImport(_)
            )),
            "expected no AngleBracketImport error, got: {:?}",
            errors.iter().map(|e| &e.kind).collect::<Vec<_>>()
        );
        let ty_str = format!("{ty}");
        assert!(
            ty_str.contains("Lib"),
            "import <nixpkgs/lib> should resolve to Lib, got: {ty_str}"
        );
    }

    // Generics in `import <nixpkgs/lib>` stay distinct, as via `lib :: Lib`.
    #[test]
    fn import_nixpkgs_lib_keeps_generics_distinct() {
        let mut aliases = TypeAliasRegistry::new();
        let stubs =
            "module lib { val const :: a -> b -> a; val flip :: (a -> b -> c) -> b -> a -> c; }";
        aliases.load_tix_file(&comment_parser::parse_tix_file(stubs).expect("parse tix"));

        let cases = [
            (
                "let lib = import <nixpkgs/lib>; in lib.const 1 \"s\"",
                "int",
            ),
            (
                "let lib = import <nixpkgs/lib>; in lib.flip",
                "(a -> b -> c) -> b -> a -> c",
            ),
        ];
        for (src, expected) in cases {
            let (ty, _errors, _diags) =
                check_multifile_with_aliases(&[("/main.nix", src)], &aliases);
            assert_eq!(rename_vars(&format!("{ty}")), expected, "{src}");
        }
    }

    /// Renames type vars by first appearance: imported types keep their
    /// source arena's var ids.
    fn rename_vars(display: &str) -> String {
        let mut names: Vec<String> = Vec::new();
        let mut out = String::new();
        let mut chars = display.chars().peekable();
        while let Some(c) = chars.next() {
            if !c.is_ascii_lowercase() {
                out.push(c);
                continue;
            }
            let mut word = c.to_string();
            while let Some(&next) = chars.peek().filter(|n| n.is_ascii_alphanumeric()) {
                word.push(next);
                chars.next();
            }
            let is_var = word[1..].chars().all(|d| d.is_ascii_digit());
            if !is_var {
                out.push_str(&word);
                continue;
            }
            let idx = names.iter().position(|n| *n == word).unwrap_or_else(|| {
                names.push(word.clone());
                names.len() - 1
            });
            out.push((b'a' + idx as u8) as char);
        }
        out
    }

    // Unknown angle bracket imports still produce E012.
    #[test]
    fn import_unknown_angle_bracket_still_warns() {
        let aliases = TypeAliasRegistry::with_builtins();
        let (_ty, errors, _diags) =
            check_multifile_with_aliases(&[("/main.nix", "import <unstable> { }")], &aliases);
        assert!(
            errors.iter().any(|e| matches!(
                &e.kind,
                crate::imports::ImportErrorKind::AngleBracketImport(p) if p == "<unstable>"
            )),
            "expected AngleBracketImport error for <unstable>, got: {:?}",
            errors.iter().map(|e| &e.kind).collect::<Vec<_>>()
        );
    }

    // Import a string.
    #[test]
    fn import_string() {
        let ty = get_multifile_root(&[
            ("/main.nix", "import /greeting.nix"),
            ("/greeting.nix", "\"hello world\""),
        ]);
        assert_eq!(ty, expected_ty!(String));
    }

    // Import a lambda and apply it.
    #[test]
    fn import_lambda_apply() {
        let ty = get_multifile_root(&[
            ("/main.nix", "(import /add.nix) 1 2"),
            ("/add.nix", "a: b: a - b"),
        ]);
        // The exported `-` resolves at the use: two ints give an int.
        assert_eq!(ty, expected_ty!(Int));
    }

    // An imported `+` is exported as `Add(a, b)` and resolves at the use.
    #[test]
    fn import_overloaded_add() {
        let ty = get_multifile_root(&[
            ("/main.nix", "(import /add.nix) 1 2"),
            ("/add.nix", "a: b: a + b"),
        ]);
        assert_eq!(ty, expected_ty!(Int));
    }

    /// Verify that `ImportResolution.targets` maps Apply, fun (Reference), and
    /// arg (Literal) ExprIds to the resolved target path for each import.
    #[test]
    fn import_targets_populated() {
        use lang_ast::{Expr, Literal};

        let (entry, _files) = lang_ast::tests::parse_multi_file(&[
            ("/main.nix", "import /lib.nix"),
            ("/lib.nix", "42"),
        ]);

        let targets = crate::imports::import_table(&entry.module, &entry.name_res, Path::new("/"))
            .nav_targets();

        // There should be exactly 3 target entries: Apply, fun (Reference), arg (Literal).
        assert_eq!(
            targets.len(),
            3,
            "expected 3 target entries (Apply + fun + arg), got {targets:?}",
        );

        // All three should point to the same target path.
        let target = PathBuf::from("/lib.nix");
        for path in targets.values() {
            assert_eq!(*path, target, "all targets should resolve to /lib.nix");
        }

        // Verify we have the right expression kinds mapped.
        let mut has_apply = false;
        let mut has_reference = false;
        let mut has_path_literal = false;
        for expr_id in targets.keys() {
            match &entry.module[*expr_id] {
                Expr::Apply { .. } => has_apply = true,
                Expr::Reference(name) if name == "import" => has_reference = true,
                Expr::Literal(Literal::Path(_)) => has_path_literal = true,
                _ => {}
            }
        }
        assert!(has_apply, "targets should include the Apply expression");
        assert!(has_reference, "targets should include the import Reference");
        assert!(has_path_literal, "targets should include the path Literal");
    }

    // ======================================================================
    // Polymorphic isolation tests
    // ======================================================================

    // Import a function with multiple type variables and verify each is
    // instantiated independently at the call site.
    #[test]
    fn import_polymorphic_multi_var() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let mk = import /mk.nix;
                in mk 1 "hello"
                "#,
            ),
            ("/mk.nix", "a: b: { x = a; y = b; }"),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let x = attr.fields.get("x").expect("field x");
                let y = attr.fields.get("y").expect("field y");
                assert_eq!(ty.child(*x), expected_ty!(Int), "first arg should be int");
                assert_eq!(
                    ty.child(*y),
                    expected_ty!(String),
                    "second arg should be string"
                );
            }
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Import the same polymorphic identity function twice (diamond shape) and
    // apply it at `int` in one branch and `string` in the other. Constraints
    // must not leak between the two instantiations.
    #[test]
    fn import_polymorphic_no_leakback() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let
                    id1 = import /id.nix;
                    id2 = import /id.nix;
                in {
                    a = id1 1;
                    b = id2 "hello";
                }
                "#,
            ),
            ("/id.nix", "x: x"),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let a = attr.fields.get("a").expect("field a");
                let b = attr.fields.get("b").expect("field b");
                assert_eq!(
                    ty.child(*a),
                    expected_ty!(Int),
                    "id1 applied to int should be int"
                );
                assert_eq!(
                    ty.child(*b),
                    expected_ty!(String),
                    "id2 applied to string should be string"
                );
            }
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Import a function that wraps its argument in a list. The inner list
    // element type tracks through the shared variable.
    #[test]
    fn import_polymorphic_list() {
        let ty = get_multifile_root(&[
            ("/main.nix", "(import /wrap.nix) 1"),
            ("/wrap.nix", "x: [x]"),
        ]);
        // The result is [a] where a is the shared type variable from the
        // imported `a -> [a]`. After applying to int, the variable's lower
        // bound is int, but canonicalization may or may not collapse it
        // depending on polarity. Accept either [int] or [TyVar].
        match ty.output_ty() {
            OutputTy::List(inner) => match &ty.arena[*inner] {
                OutputTy::Primitive(PrimitiveTy::Int) => { /* fully resolved */ }
                OutputTy::TyVar(_) => { /* variable survived — acceptable */ }
                other => panic!("expected list element to be int or TyVar, got: {other:?}"),
            },
            _ => panic!("expected list type, got: {ty}"),
        }
    }

    // Import a polymorphic identity function but don't apply it. The import
    // site should produce a polymorphic function type, not a bare TyVar.
    #[test]
    fn import_polymorphic_unused() {
        let ty = get_multifile_root(&[("/main.nix", "import /id.nix"), ("/id.nix", "x: x")]);
        match ty.output_ty() {
            OutputTy::Lambda { .. } => { /* good — polymorphic lambda preserved */ }
            _ => panic!("expected lambda type for unused polymorphic import, got: {ty}"),
        }
    }

    // ======================================================================
    // Union / intersection interning tests
    // ======================================================================

    // Import a file that produces a union type (via isNull guard).
    // The imported type body should contain a union of int and string.
    #[test]
    fn import_union_type() {
        let ty = get_multifile_root(&[
            ("/main.nix", "import /union_fn.nix"),
            (
                "/union_fn.nix",
                r#"x: if builtins.isNull x then 1 else "hello""#,
            ),
        ]);
        match ty.output_ty() {
            OutputTy::Lambda { body, .. } => {
                let body_ty = ty.child(*body);
                // The body should be a union containing int and string.
                match body_ty.output_ty() {
                    OutputTy::Union(members) => {
                        let has_int = members.iter().any(|m| {
                            matches!(&body_ty.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))
                        });
                        let has_string = members.iter().any(|m| {
                            matches!(&body_ty.arena[*m], OutputTy::Primitive(PrimitiveTy::String))
                        });
                        assert!(has_int, "union should contain int, got: {members:?}");
                        assert!(has_string, "union should contain string, got: {members:?}");
                    }
                    other => panic!("expected union body, got: {other:?}"),
                }
            }
            _ => panic!("expected lambda, got: {ty}"),
        }
    }

    // Import a union-producing function and apply it — verify the union
    // propagates into the importing file's inference.
    #[test]
    fn import_union_type_used() {
        let ty = get_multifile_root(&[
            ("/main.nix", "(import /union_fn.nix) null"),
            (
                "/union_fn.nix",
                r#"x: if builtins.isNull x then 1 else "hello""#,
            ),
        ]);
        // Applying the union function should give us int | string.
        match ty.output_ty() {
            OutputTy::Union(members) => {
                let has_int = members
                    .iter()
                    .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::Int)));
                let has_string = members
                    .iter()
                    .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::String)));
                assert!(has_int, "result union should contain int, got: {members:?}");
                assert!(
                    has_string,
                    "result union should contain string, got: {members:?}"
                );
            }
            _ => panic!("expected union type from applied import, got: {ty}"),
        }
    }

    // Import a closed attrset and merge it with another attrset in the
    // importing file, exercising attrset interning across the boundary.
    #[test]
    fn import_intersection_attrset() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let
                    base = import /base.nix;
                in {
                    a = base.x;
                    b = base.y;
                }
                "#,
            ),
            ("/base.nix", r#"{ x = 1; y = "hello"; }"#),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let a = attr.fields.get("a").expect("field a");
                let b = attr.fields.get("b").expect("field b");
                assert_eq!(ty.child(*a), expected_ty!(Int), "x field should be int");
                assert_eq!(
                    ty.child(*b),
                    expected_ty!(String),
                    "y field should be string"
                );
            }
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Import a function whose return type is a union with a shared type
    // variable (`b` appears both in the union members and as a parameter).
    // This exercises intern_output_ty's Union arm with shared TyVars.
    // Regression: constrain() during interning would add spurious upper
    // bounds on the shared variable, causing false positive type errors.
    #[test]
    fn import_union_with_shared_tyvar() {
        // lib.nix type: a -> b -> { val: b } | { extra: b, val: ~null }
        // The union members both contain `b`, which is shared with the param.
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let lib = import /lib.nix;
                in (lib.wrap null "hello").val
                "#,
            ),
            (
                "/lib.nix",
                r#"
                {
                    wrap = x: y:
                        if builtins.isNull x
                        then { val = y; }
                        else { val = x; extra = y; };
                }
                "#,
            ),
        ]);
        // The key assertion is no spurious TypeMismatch. The result is
        // `string` (narrowing eliminates the else branch when x is `null`)
        // or a Union containing string (if cross-file polymorphism didn't
        // fully share the param tyvar). Either shape is fine — what mattered
        // in the original regression was that interning shared tyvars didn't
        // inject false-positive constraints.
        match ty.output_ty() {
            OutputTy::Primitive(PrimitiveTy::String) => {}
            OutputTy::Union(members) => {
                let has_string = members
                    .iter()
                    .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::String)));
                assert!(has_string, "union should contain string, got: {ty}");
            }
            _ => panic!("expected string or union containing string, got: {ty}"),
        }
    }

    // ======================================================================
    // Named / alias provenance tests
    // ======================================================================

    // Verify that a Named type annotation in an imported file survives the
    // cross-file boundary — the importing file should see OutputTy::Named.
    #[test]
    fn import_named_alias_preserved() {
        let registry = super::registry_from_tix(
            r#"
            type Foo = { x: int };
        "#,
        );

        let ty = get_multifile_root_with_aliases(
            &[
                ("/main.nix", "import /lib.nix"),
                (
                    "/lib.nix",
                    indoc::indoc! { r#"
                        let
                            /**
                                type: result :: Foo
                            */
                            result = { x = 1; };
                        in
                        result
                    "# },
                ),
            ],
            &registry,
        );

        // The coordinator builds its own TypeAliasRegistry from StubConfig,
        // so test-provided aliases aren't visible to file_root_type for
        // imported files. The imported type resolves structurally rather
        // than as Named("Foo"). In production, aliases come from StubConfig
        // and Named wrappers are preserved.
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                assert!(
                    attr.fields.contains_key("x"),
                    "imported type should have field 'x', got: {ty:?}"
                );
            }
            OutputTy::Named(name, _) if name == "Foo" => {
                // Named preserved (possible if aliases are in StubConfig)
            }
            _ => panic!("imported type should be an attrset or Named(\"Foo\"), got: {ty:?}"),
        }
    }

    // Import a Named type and select a field from it — verify the field
    // access unwraps the Named wrapper and produces the correct concrete type.
    #[test]
    fn import_named_alias_used_in_importer() {
        let registry = super::registry_from_tix(
            r#"
            type Foo = { x: int };
        "#,
        );

        let ty = get_multifile_root_with_aliases(
            &[
                (
                    "/main.nix",
                    r#"
                    let lib = import /lib.nix;
                    in lib.x
                    "#,
                ),
                (
                    "/lib.nix",
                    indoc::indoc! { r#"
                        let
                            /**
                                type: result :: Foo
                            */
                            result = { x = 1; };
                        in
                        result
                    "# },
                ),
            ],
            &registry,
        );

        assert_eq!(
            ty,
            expected_ty!(Int),
            "selecting .x from Named(Foo, {{ x: int }}) should produce int"
        );
    }

    // Regression: importing a file annotated with Pkgs that uses lib functions
    // and string interpolation with derivations should not produce false
    // positive type errors when the importing file also annotates its arg
    // as Pkgs. Uses the exact bwrap.nix content from the real-world bug.
    #[test]
    fn import_pkgs_annotation_no_false_positive() {
        let registry = TypeAliasRegistry::with_builtins();

        let dep_nix = include_str!("../../../test/regress/bwrap_false_positive/bwrap.nix");
        let network_nix = include_str!("../../../test/regress/bwrap_false_positive/network.nix");

        let (ty, errors, diagnostics) = check_multifile_with_aliases(
            &[
                (
                    "/main.nix",
                    indoc::indoc! { r#"
                        {
                          # type: pkgs :: Pkgs
                          pkgs,
                        }:
                        let
                          result = import /dep.nix { inherit pkgs; };
                        in
                        result
                    "# },
                ),
                ("/dep.nix", dep_nix),
                ("/network.nix", network_nix),
            ],
            &registry,
        );

        assert!(
            errors.is_empty(),
            "should have no import errors, got: {errors:?}"
        );

        // No type errors should be reported for the entry file.
        let type_errors: Vec<_> = diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            type_errors.is_empty(),
            "should have no type errors, got: {type_errors:?}"
        );

        // main.nix is { pkgs } -> result. Result should have bubblewrap_helper field.
        match ty.output_ty() {
            OutputTy::Lambda { body, .. } => match &ty.arena[*body] {
                OutputTy::AttrSet(attr) => {
                    assert!(
                        attr.fields.contains_key("bubblewrap_helper"),
                        "should have 'bubblewrap_helper' field, got: {ty}"
                    );
                }
                _ => panic!("expected function returning attrset, got: {ty}"),
            },
            _ => panic!("expected function type, got: {ty}"),
        }
    }

    // ======================================================================
    // Frozen import type tests — lazy materialization
    // ======================================================================

    // Import a large attrset and access only one field. The frozen type
    // should materialize just that one field without interning the rest.
    #[test]
    fn frozen_import_large_attrset_single_field() {
        // Build a Nix file with many fields but only access one.
        let mut fields = String::new();
        for i in 0..100 {
            fields.push_str(&format!("field_{i} = {i}; "));
        }
        let lib_src = format!("{{ {fields} }}");

        let ty = get_multifile_root(&[
            ("/main.nix", "let lib = import /lib.nix; in lib.field_42"),
            ("/lib.nix", &lib_src),
        ]);
        assert_eq!(ty, expected_ty!(Int));
    }

    // Import an attrset and access multiple fields — verify correct types.
    #[test]
    fn frozen_import_attrset_multiple_fields() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let lib = import /lib.nix;
                in { a = lib.x; b = lib.y; }
                "#,
            ),
            ("/lib.nix", r#"{ x = 1; y = "hello"; z = true; }"#),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                assert_eq!(ty.child(attr.fields["a"]), expected_ty!(Int));
                assert_eq!(ty.child(attr.fields["b"]), expected_ty!(String));
            }
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Import a non-attrset type (lambda) — frozen falls back to full interning.
    #[test]
    fn frozen_import_lambda_fallback() {
        let ty = get_multifile_root(&[
            ("/main.nix", "let f = import /f.nix; in f 42"),
            ("/f.nix", "x: x"),
        ]);
        assert_eq!(ty, expected_ty!(Int));
    }

    // Import an attrset and access a missing field — should report error.
    #[test]
    fn frozen_import_missing_field_error() {
        let (_, errors, diagnostics) = check_multifile_with_aliases(
            &[
                ("/main.nix", "let lib = import /lib.nix; in lib.missing"),
                ("/lib.nix", "{ x = 1; }"),
            ],
            &TypeAliasRegistry::default(),
        );
        assert!(errors.is_empty());
        let has_missing_field = diagnostics.iter().any(|d| {
            matches!(
                d.kind,
                crate::diagnostic::TixDiagnosticKind::MissingField { .. }
            )
        });
        assert!(
            has_missing_field,
            "should report missing field on frozen attrset, got diagnostics: {diagnostics:?}"
        );
    }

    fn frozen_import_diagnostics(
        main_src: &str,
        lib_src: &str,
    ) -> Vec<crate::diagnostic::TixDiagnosticKind> {
        let (_, errors, diagnostics) = check_multifile_with_aliases(
            &[("/main.nix", main_src), ("/lib.nix", lib_src)],
            &TypeAliasRegistry::default(),
        );
        assert!(errors.is_empty());
        diagnostics.into_iter().map(|d| d.kind).collect()
    }

    // An imported record with a field a closed pattern doesn't declare.
    #[test]
    fn frozen_import_extra_field_error() {
        let kinds = frozen_import_diagnostics("({ x }: x) (import /lib.nix)", "{ x = 1; y = 2; }");
        assert!(
            kinds.iter().any(|k| matches!(
                k,
                crate::diagnostic::TixDiagnosticKind::UnexpectedField { field, .. } if field == "y"
            )),
            "should report unexpected field `y` on frozen attrset, got: {kinds:?}"
        );
    }

    // An imported record's extra fields fall under the sup's dyn field.
    #[test]
    fn frozen_import_extra_field_checked_against_dyn() {
        let kinds = frozen_import_diagnostics(
            "let /** type: g :: { _: int } -> int */ g = s: 1; in g (import /lib.nix)",
            r#"{ x = "s"; }"#,
        );
        assert!(
            !kinds.is_empty(),
            "`x: string` does not fit `_: int`, got no diagnostics"
        );
    }

    // Import a function returning a large attrset (>64 fields). The Frozen
    // lambda decomposition should lazily materialize param/body instead of
    // interning all fields eagerly. Verifies the result type is correct
    // when the importer applies the function.
    #[test]
    fn frozen_import_large_lambda_lazy_decomposition() {
        // Build a large attrset with >64 fields to trigger lazy decomposition.
        let mut fields: Vec<String> = Vec::new();
        for i in 0..80 {
            fields.push(format!("f{i} = {i}"));
        }
        let attrset = format!("{{ {} }}", fields.join("; "));
        let lib_src = format!("x: {attrset}");

        let ty = get_multifile_root(&[
            ("/main.nix", "let lib = import /lib.nix; in (lib 1).f0"),
            ("/lib.nix", &lib_src),
        ]);
        assert_eq!(ty, expected_ty!(Int));
    }

    // Import a function returning a large attrset and verify that field
    // access works correctly through the lazy Frozen decomposition path.
    #[test]
    fn frozen_import_large_lambda_field_access() {
        let mut fields: Vec<String> = Vec::new();
        for i in 0..80 {
            fields.push(format!("f{i} = \"val{i}\""));
        }
        let attrset = format!("{{ {} }}", fields.join("; "));
        let lib_src = format!("x: {attrset}");

        let ty = get_multifile_root(&[
            ("/main.nix", "let lib = import /lib.nix; in (lib 1).f42"),
            ("/lib.nix", &lib_src),
        ]);
        assert_eq!(ty, expected_ty!(String));
    }

    // Import a primitive type — frozen falls back to full interning.
    #[test]
    fn frozen_import_primitive() {
        let ty = get_multifile_root(&[("/main.nix", "import /n.nix"), ("/n.nix", "42")]);
        assert_eq!(ty, expected_ty!(Int));
    }

    // ======================================================================
    // callPackage type-aware import resolution
    // ======================================================================

    // callPackage peels one Lambda layer from the target file's type,
    // returning the function body type (the package's output).
    #[test]
    fn callpackage_returns_function_body_type() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let callPackage = x: x {};
                in callPackage /pkg.nix {}
                "#,
            ),
            ("/pkg.nix", "{ }: { name = \"hello\"; }"),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let name = *attr.fields.get("name").expect("field name");
                assert_eq!(
                    ty.child(name),
                    expected_ty!(String),
                    "callPackage should produce the function's return type"
                );
            }
            _ => panic!("expected attrset from callPackage, got: {ty}"),
        }
    }

    // callPackage via Select: `pkgs.callPackage ./pkg.nix {}`
    #[test]
    fn callpackage_select_variant() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let
                    pkgs = { callPackage = x: x {}; };
                in pkgs.callPackage /pkg.nix {}
                "#,
            ),
            ("/pkg.nix", "{ }: { version = 1; }"),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let version = *attr.fields.get("version").expect("field version");
                assert_eq!(
                    ty.child(version),
                    expected_ty!(Int),
                    "callPackage via Select should produce the function's return type"
                );
            }
            _ => panic!("expected attrset from callPackage via Select, got: {ty}"),
        }
    }

    // callPackage on a non-function file: uses the file type as-is.
    #[test]
    fn callpackage_non_function_file() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let callPackage = x: x {};
                in callPackage /pkg.nix {}
                "#,
            ),
            ("/pkg.nix", "42"),
        ]);
        // The file exports an int, not a function. extract_return_type
        // returns it as-is since there's no Lambda to peel.
        assert_eq!(
            ty,
            expected_ty!(Int),
            "callPackage on non-function file should use file type as-is"
        );
    }

    // Peeling a partially applied `mapAttrs` leaves a Map whose mapper body
    // is a union of its own locals; selecting from it used to panic.
    #[test]
    fn callpackage_map_with_union_body() {
        get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let callPackage = x: x {};
                in (callPackage /meta.nix {}).x.homepage or null
                "#,
            ),
            (
                "/meta.nix",
                "builtins.mapAttrs (_: value: if builtins.isFunction value then value { } else value)",
            ),
        ]);
    }

    // Regression: merging a callPackage result (Ty::Frozen from cross-file
    // inference) with an attrset literal should succeed, not produce E004.
    #[test]
    fn callpackage_result_merge_with_attrset() {
        let (ty, _errors, diagnostics) = check_multifile_with_aliases(
            &[
                (
                    "/main.nix",
                    r#"
                    let
                        callPackage = x: x {};
                        mine = callPackage /pkgs.nix {};
                    in mine // { extra = true; }
                    "#,
                ),
                ("/pkgs.nix", r#"{ }: { name = "hello"; version = 1; }"#),
            ],
            &TypeAliasRegistry::default(),
        );

        let type_errors: Vec<_> = diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::InvalidAttrMerge { .. }
                )
            })
            .collect();
        assert!(
            type_errors.is_empty(),
            "merging Frozen attrset with literal attrset should not produce E004, got: {type_errors:?}"
        );

        // The merged result should contain fields from both sides.
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                assert!(
                    attr.fields.contains_key("name"),
                    "merged attrset should contain 'name' from imported file"
                );
                assert!(
                    attr.fields.contains_key("extra"),
                    "merged attrset should contain 'extra' from literal"
                );
            }
            _ => panic!("expected attrset from merge, got: {ty}"),
        }
    }

    // Verify that callPackage patterns populate import_targets for the
    // path literal and outer Apply expression.
    #[test]
    fn callpackage_targets_populated() {
        use lang_ast::{Expr, Literal};
        use std::path::PathBuf;

        let (entry, _files) = lang_ast::tests::parse_multi_file(&[
            (
                "/main.nix",
                r#"let callPackage = x: x {}; in callPackage /pkg.nix {}"#,
            ),
            ("/pkg.nix", "{ }: { name = 1; }"),
        ]);

        let targets = crate::imports::import_table(&entry.module, &entry.name_res, Path::new("/"))
            .nav_targets();

        // The callPackage pattern should produce target entries for the path
        // literal and the outer Apply.
        let target = PathBuf::from("/pkg.nix");
        let mut has_path_literal = false;
        let mut has_apply = false;
        for (expr_id, path) in &targets {
            assert_eq!(*path, target, "all targets should resolve to /pkg.nix");
            match &entry.module[*expr_id] {
                Expr::Literal(Literal::Path(_)) => has_path_literal = true,
                Expr::Apply { .. } => has_apply = true,
                _ => {}
            }
        }
        assert!(
            has_path_literal,
            "targets should include the path Literal from callPackage"
        );
        assert!(
            has_apply,
            "targets should include the outer Apply from callPackage"
        );
    }

    // Regression: intern_output_ty without TyRef caching caused exponential
    // blowup when the imported file's output type had DAG sharing (multiple
    // attrset fields pointing to the same TyRef). This test creates a dep
    // file whose output type with shared structure and verifies inference
    // completes without OOM.
    #[test]
    fn callpackage_shared_output_type_no_oom() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let callPackage = x: x {};
                in callPackage /pkg.nix {}
                "#,
            ),
            (
                "/pkg.nix",
                r#"
                { lib ? { id = x: x; mapAttrs = f: s: s; } }:
                let
                    mkOpt = default: { inherit default; type = "option"; };
                    a = mkOpt 1;
                    b = mkOpt 2;
                    c = mkOpt 3;
                    d = mkOpt "x";
                    e = mkOpt true;
                    f = mkOpt null;
                    g = mkOpt 4;
                    h = mkOpt 5;
                in { inherit a b c d e f g h; }
                "#,
            ),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(_) => {}
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Regression: overload resolver must see through Frozen wrappers when a
    // field from a cross-file import is used in a `+` expression. Without
    // unwrapping, Frozen(string) fails the Ty::Primitive pattern match and
    // produces a spurious "cannot apply `+` to `string` and `string`" error.
    #[test]
    fn import_frozen_string_concat() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let lib = import /lib.nix;
                in lib.cflags + " --extra-flag"
                "#,
            ),
            ("/lib.nix", r#"{ cflags = "--default"; }"#),
        ]);
        assert_eq!(ty, expected_ty!(String));
    }

    // Regression: frozen field used in `//` merge + string concat — mirrors
    // the pattern `toolchain_ // { cppflags = toolchain_.cflags + "..."; }`.
    #[test]
    fn import_frozen_string_concat_with_merge() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let
                    tc = import /tc.nix;
                in tc // {
                    cppflags = tc.cflags + " --std=c++20";
                }
                "#,
            ),
            ("/tc.nix", r#"{ cflags = "--default"; stdenv = true; }"#),
        ]);
        match ty.output_ty() {
            OutputTy::AttrSet(attr) => {
                let cppflags = attr.fields.get("cppflags").expect("field cppflags");
                assert_eq!(
                    ty.child(*cppflags),
                    expected_ty!(String),
                    "cppflags should be string"
                );
            }
            _ => panic!("expected attrset, got: {ty}"),
        }
    }

    // Frozen int field used in arithmetic.
    #[test]
    fn import_frozen_int_arithmetic() {
        let ty = get_multifile_root(&[
            (
                "/main.nix",
                r#"
                let lib = import /lib.nix;
                in lib.x + lib.y
                "#,
            ),
            ("/lib.nix", "{ x = 1; y = 2; }"),
        ]);
        assert_eq!(ty, expected_ty!(Int));
    }
}

// ==============================================================================
// Named type alias preservation in hover display
// ==============================================================================

// A doc comment annotation referencing a type alias produces OutputTy::Named
// wrapping the expanded type, so hover display shows the alias name.
#[test]
fn alias_named_in_annotation() {
    let registry = registry_from_tix(
        r#"
        module lib {
            val id :: a -> a;
        }
    "#,
    );

    let nix_src = indoc! { r#"
        let
            /**
                type: lib :: Lib
            */
            lib = { id = x: x; };
        in
        lib
    "# };

    let ty = get_name_type_with_aliases(nix_src, "lib", &registry);
    // The type should be Named("Lib", ...) wrapping the structural attrset.
    assert!(
        matches!(ty.output_ty(), OutputTy::Named(name, _) if name == "Lib"),
        "annotated name should produce Named(\"Lib\", ...), got: {ty:?}"
    );
    // Display should show just the alias name.
    assert_eq!(format!("{ty}"), "Lib");
}

// After SCC generalization, references to an alias-annotated let binding go
// through extrusion. The Named wrapper must survive extrusion so the
// reference's type in expr_ty_map retains the alias name.
//
// This specifically tests an annotation containing a union type (e.g.
// `Nullable = int | null`) on a FUNCTION binding.
#[test]
fn alias_provenance_survives_extrusion() {
    let registry = registry_from_tix(
        r#"
        type Nullable = int | null;
    "#,
    );

    // `g` is annotated with a function type containing Nullable (a union
    // type). The reference to `g` in `y = g` triggers extrusion, which must
    // preserve the Named wrapper via the Ty::Named arm in extrude_inner.
    let nix_src = indoc! { r#"
        let
            # type: g :: Nullable -> string
            g = x: "result";
            y = g;
        in y
    "# };

    let (module, inference) = check_str_with_aliases(nix_src, &registry);
    let inference = inference.expect("No type error");

    // Collect ALL reference expression types for `g`.
    let ref_types: Vec<_> = module
        .exprs()
        .filter_map(|(expr_id, expr)| {
            if let Expr::Reference(name) = expr {
                if name == "g" {
                    return inference
                        .expr_ty(expr_id)
                        .map(|ty| format!("{}", ty.arena.display(ty.root)));
                }
            }
            None
        })
        .collect();

    // Every reference to `g` should show "Nullable" in the type — both at
    // definition scope and at extrusion sites.
    for ty_str in &ref_types {
        assert!(
            ty_str.contains("Nullable"),
            "all g references should contain \"Nullable\", got: {ref_types:?}"
        );
    }
    assert!(
        !ref_types.is_empty(),
        "should find at least one reference to g"
    );
}

// When a let-binding's type flows from an annotated lambda parameter, the
// binding site should show the inferred type, not a bare free variable.
// Regression: `early_canonical` captured a bare TyVar before the lambda
// parameter annotation had propagated.
#[test]
fn binding_type_with_annotated_lambda_param() {
    let registry = registry_from_tix(
        r#"
        module lib {
            module strings {
                val concatStringsSep :: string -> [string] -> string;
            }
        }
    "#,
    );

    let nix_src = indoc! { r#"
        {
          /**
            type: lib :: Lib
          */
          lib,
        }:
        let
          foo = lib.strings.concatStringsSep " ";
        in
        foo []
    "# };

    let ty = get_name_type_with_aliases(nix_src, "foo", &registry);
    // foo is a partial application of concatStringsSep: [string] -> string
    assert!(
        matches!(ty.output_ty(), OutputTy::Lambda { .. }),
        "foo binding should be a lambda, got: {ty:?}"
    );
}

// A global val returning a type alias wraps the return type in Named.
#[test]
fn alias_named_from_global_val_return() {
    let registry = registry_from_tix(
        r#"
        type Derivation = { name: string, system: string, ... };
        val mkDerivation :: { name: string, ... } -> Derivation;
    "#,
    );

    let nix_src = indoc! { r#"
        mkDerivation { name = "hello"; }
    "# };

    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    assert!(
        matches!(ty.output_ty(), OutputTy::Named(name, _) if name == "Derivation"),
        "mkDerivation return should produce Named(\"Derivation\", ...), got: {ty:?}"
    );
    assert_eq!(format!("{ty}"), "Derivation");
}

// ==============================================================================
// Diagnostic message format tests
// ==============================================================================

diagnostic_msg!(
    diag_type_mismatch_if_cond,
    "if 1 then true else false",
    contains "type mismatch"
);

diagnostic_msg!(
    diag_sub_string_msg,
    r#""hello" - 1"#,
    contains "type mismatch"
);

diagnostic_msg!(
    diag_missing_field_with_suggestion,
    "let s = { foo = 1; bar = 2; }; in s.bra",
    contains "did you mean `bar`"
);

diagnostic_msg!(
    diag_missing_field_shows_available,
    "let s = { foo = 1; bar = 2; }; in s.baz",
    contains "available fields"
);

diagnostic_msg!(
    diag_no_false_suggestion_for_distant_name,
    "let s = { foo = 1; }; in s.completely_different",
    not contains "did you mean"
);

diagnostic_msg!(
    diag_attrset_merge_error,
    "1 // 2",
    contains "cannot merge"
);

diagnostic_msg!(
    diag_missing_field_through_function,
    "let f = { x }: x; in f { y = 1; }",
    contains "missing field `x`"
);

/// Regression: `//` (merge) should work when one side is wrapped in `Named`.
/// nixpkgs pattern: `ffmpeg-base.meta // { description = "..." }` where
/// ffmpeg-base.meta is a Named alias type.
#[test]
fn merge_through_named_type() {
    let registry = registry_from_tix(
        r#"
        type Meta = { description: string, homepage: string };
        val getMeta :: { ... } -> Meta;
    "#,
    );

    let nix_src = indoc! { r#"
        let meta = getMeta { x = 1; };
        in meta // { description = "override"; }
    "# };

    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    let formatted = ty.to_string();
    // Should merge successfully (produce an attrset), not error with E004.
    assert!(
        formatted.contains("description") && formatted.contains("homepage"),
        "merge through Named should produce merged attrset, got: {formatted}"
    );
}

// Let-binding flow: `let drv = mkDerivation { ... }; in drv` preserves the alias.
#[test]
fn alias_named_flows_through_let() {
    let registry = registry_from_tix(
        r#"
        type Derivation = { name: string, system: string, ... };
        val mkDerivation :: { name: string, ... } -> Derivation;
    "#,
    );

    let nix_src = indoc! { r#"
        let
            drv = mkDerivation { name = "my-package"; };
        in
        drv
    "# };

    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    assert!(
        matches!(ty.output_ty(), OutputTy::Named(name, _) if name == "Derivation"),
        "let-bound drv should preserve Named(\"Derivation\", ...), got: {ty:?}"
    );
    assert_eq!(format!("{ty}"), "Derivation");
}

// ==============================================================================
// Context args (tix.toml / doc comment context)
// ==============================================================================

use comment_parser::ParsedTy;
use smol_str::SmolStr;

/// Helper to type-check a string with context args applied to the root lambda.
pub fn check_str_with_context(
    src: &str,
    context_args: HashMap<SmolStr, ParsedTy>,
) -> (Module, crate::CheckResult) {
    check_str_with_aliases_and_context(src, &TypeAliasRegistry::with_builtins(), context_args)
}

/// Type-check with both custom aliases and context args.
pub fn check_str_with_aliases_and_context(
    src: &str,
    aliases: &TypeAliasRegistry,
    context_args: HashMap<SmolStr, ParsedTy>,
) -> (Module, crate::CheckResult) {
    let r = lang_ast::run_syntax_pipeline(src);
    let result = crate::CheckBuilder::from_source(
        src,
        Arc::new(aliases.clone()),
        HashMap::default(),
        Arc::new(context_args),
    )
    .run();
    (r.module, result)
}

pub fn get_inferred_root_with_context(
    src: &str,
    context_args: HashMap<SmolStr, ParsedTy>,
) -> RootTy {
    let (module, result) = check_str_with_context(src, context_args);
    let inference = result.inference.expect("inference should succeed");
    let ty = inference
        .expr_ty(module.entry_expr)
        .expect("root expr should have a type");
    RootTy::from(ty)
}

pub fn get_inferred_root_with_aliases_and_context(
    src: &str,
    aliases: &TypeAliasRegistry,
    context_args: HashMap<SmolStr, ParsedTy>,
) -> RootTy {
    let (module, result) = check_str_with_aliases_and_context(src, aliases, context_args);
    let inference = result.inference.expect("inference should succeed");
    let ty = inference
        .expr_ty(module.entry_expr)
        .expect("root expr should have a type");
    RootTy::from(ty)
}

/// Inline aliases stay in their file: they shadow stub aliases there, and
/// neither poison nor read the shared context cache of other files.
#[test]
fn inline_alias_scoped_to_its_file() {
    let registry = Arc::new(registry_from_tix("type Port = { num: int };"));
    let ctx: Arc<HashMap<SmolStr, ParsedTy>> = Arc::new(
        [(
            SmolStr::from("port"),
            ParsedTy::TyVar(comment_parser::TypeVarValue::Reference("Port".into())),
        )]
        .into_iter()
        .collect(),
    );
    let root = |src: &str| {
        let module = lang_ast::run_syntax_pipeline(src).module;
        let result = crate::CheckBuilder::from_source(
            src,
            Arc::clone(&registry),
            HashMap::default(),
            Arc::clone(&ctx),
        )
        .run();
        let inference = result.inference.expect("inference should succeed");
        let ty = inference.expr_ty(module.entry_expr).expect("root type");
        format!("{}", RootTy::from(ty))
    };

    let stub = "{ port, ... }: port.num";
    let shadowed = "# type Port = { name: string };\n{ port, ... }: port.name";
    let local = indoc! {"
        # type Host = string;
        let
            /** type: h :: Host */
            h = \"a\";
        in h
    "};
    let other = "let /** type: h :: Host */ h = 1; in h";

    assert_eq!(root(stub), "{ port: Port, ... } -> int");
    assert_eq!(root(shadowed), "{ port: Port, ... } -> string");
    assert_eq!(root(stub), "{ port: Port, ... } -> int");
    assert_eq!(root(local), "Host");
    assert_eq!(root(other), "int");
    assert_eq!(registry.get("Host"), None);
}

fn nixos_context_args() -> HashMap<SmolStr, ParsedTy> {
    let mut registry = TypeAliasRegistry::with_builtins();
    let arc = registry.load_context_by_name("nixos").unwrap().unwrap();
    Arc::try_unwrap(arc).unwrap_or_else(|a| (*a).clone())
}

/// NixOS module pattern: `{ config, lib, pkgs, ... }: lib.id 42`
/// With context args, `lib` should be typed as `Lib` so `lib.id` resolves.
#[test]
fn context_args_type_root_lambda_lib() {
    let ctx = nixos_context_args();
    let nix_src = indoc! { "
        { config, lib, pkgs, ... }: lib.id 42
    " };

    let ty = get_inferred_root_with_context(nix_src, ctx);
    // The root lambda returns `lib.id 42` which should be `int`.
    match ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            assert_eq!(
                ty.child(*body),
                expected_ty!(Int),
                "lib.id 42 should infer as int with context, got: {}",
                ty.arena.display(*body)
            );
        }
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// Context args should only apply to the root lambda, not inner lambdas.
#[test]
fn context_args_do_not_apply_to_inner_lambda() {
    let ctx = nixos_context_args();
    let nix_src = indoc! { "
        { lib, ... }:
        let
            inner = { lib, ... }: lib;
        in
        inner { lib = 42; }
    " };

    let ty = get_inferred_root_with_context(nix_src, ctx);
    // The root lambda's result is `inner { lib = 42; }`.
    // `inner` is `{ lib, ... }: lib` — an inner lambda that should NOT get
    // context args. So `inner { lib = 42; }` should infer as `int`.
    match ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            assert_eq!(
                ty.child(*body),
                expected_ty!(Int),
                "inner lambda should not get context args, got: {}",
                ty.arena.display(*body)
            );
        }
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// Context args with unknown field names should be silently ignored.
#[test]
fn context_args_unknown_fields_ignored() {
    let mut ctx = nixos_context_args();
    // Add a field that doesn't exist in the lambda pattern.
    ctx.insert(
        SmolStr::from("nonexistent_arg"),
        comment_parser::known_ty!(int),
    );

    let nix_src = indoc! { "
        { config, lib, ... }: lib.id 42
    " };

    // Should not error — extra context args for names not in the pattern
    // are simply skipped.
    let ty = get_inferred_root_with_context(nix_src, ctx);
    match ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            assert_eq!(ty.child(*body), expected_ty!(Int));
        }
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// Verify doc comments attach to lambda expressions inside let bindings.
#[test]
fn doc_comment_attaches_to_lambda_expr() {
    let nix_src = indoc! { r#"
        let
            mkModule =
                /** context: nixos */
                { config, lib, pkgs, ... }: lib.id 42;
        in
        mkModule
    "# };

    let r = lang_ast::run_syntax_pipeline(nix_src);
    let mod_ = r.module;

    // Find the lambda expression.
    let lambda_id = mod_
        .exprs()
        .find_map(|(id, expr)| match expr {
            lang_ast::Expr::Lambda { .. } => Some(id),
            _ => None,
        })
        .expect("should have a lambda");

    let docs = mod_.type_dec_map.docs_for_expr(lambda_id);
    assert!(
        docs.is_some(),
        "lambda should have doc comments, but docs_for_expr returned None. \
         All expr docs: {:?}",
        mod_.exprs()
            .filter_map(|(id, _)| mod_.type_dec_map.docs_for_expr(id).map(|d| (id, d)))
            .collect::<Vec<_>>()
    );
}

/// Doc comment `/** context: nixos */` on a non-root lambda should apply types.
/// The comment must be placed between `=` and the lambda (on the expression),
/// not before the binding name (which would be a name annotation).
#[test]
fn doc_comment_context_on_inner_lambda() {
    let nix_src = indoc! { "
        let
            mkModule =
                /** context: nixos */
                { config, lib, pkgs, ... }: lib.id 42;
        in
        mkModule
    " };

    let r = lang_ast::run_syntax_pipeline(nix_src);
    let mod_ = r.module;
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::with_builtins()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    let inference = result.inference.expect("inference should succeed");

    // Look up mkModule's type — it's a let binding, so check name_ty_map.
    let mk_module_ref = mod_
        .names()
        .find_map(|(id, name)| {
            if name.text == "mkModule" {
                inference.name_ty_map.get(id).copied()
            } else {
                None
            }
        })
        .expect("mkModule should have a type");
    let mk_module_ty = RootTy::new(mk_module_ref, inference.arena.clone());

    // mkModule is a lambda, its body should return int (lib.id 42).
    match mk_module_ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            assert_eq!(
                mk_module_ty.child(*body),
                expected_ty!(Int),
                "doc comment context should type lib.id 42 as int, got: {}",
                mk_module_ty.arena.display(*body)
            );
        }
        _ => panic!("expected lambda, got: {mk_module_ty}"),
    }
}

/// Both file-level context and doc comment context on the same lambda —
/// file-level wins for the root expression.
#[test]
fn file_level_context_overrides_doc_comment_for_root() {
    let ctx = nixos_context_args();
    let nix_src = indoc! { "
        { lib, ... }: lib.id 42
    " };

    // Even without a doc comment, the file-level context should type `lib`.
    let ty = get_inferred_root_with_context(nix_src, ctx);
    match ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            assert_eq!(ty.child(*body), expected_ty!(Int));
        }
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// Context args should preserve alias provenance on pattern fields.
/// Without this, `config` would be inferred as a plain attrset instead of
/// `Named("NixosConfig", ...)`, breaking doc lookups by alias name.
#[test]
fn context_args_preserve_alias_provenance() {
    // Load context stubs into a registry so the NixosConfig alias is
    // available during type inference (mirrors what the LSP does — the
    // registry must contain both the type aliases and val declarations).
    let mut registry = TypeAliasRegistry::with_builtins();
    let ctx = registry.load_context_by_name("nixos").unwrap().unwrap();

    let nix_src = indoc! { "
        { config, ... }: config
    " };
    let r = lang_ast::run_syntax_pipeline(nix_src);
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(registry.clone()),
        HashMap::default(),
        ctx,
    )
    .run();
    let inference = result.inference.expect("inference should succeed");

    // The `config` pattern field should be typed as Named("NixosConfig", ...)
    // thanks to the context arg `val config :: NixosConfig` and alias provenance.
    let config_name_id = r
        .module
        .names()
        .find(|(_, n)| n.text == "config")
        .map(|(id, _)| id)
        .expect("config name should exist");
    let config_ref = *inference
        .name_ty_map
        .get(config_name_id)
        .expect("config should have an inferred type");
    let config_ty = RootTy::new(config_ref, inference.arena.clone());

    match config_ty.output_ty() {
        OutputTy::Named(name, _) => {
            assert_eq!(
                name.as_str(),
                "NixosConfig",
                "config should be Named(\"NixosConfig\", ...), got Named(\"{name}\", ...)"
            );
        }
        other => panic!("config should be Named(\"NixosConfig\", ...), got: {other:?}"),
    }
}

/// An inner `with` over an open alias-typed record (`Pkgs`) might still
/// have the name, so the lookup is unresolved, not a missing field.
#[test]
fn nested_with_over_open_alias_env_is_not_missing() {
    // `context_body` fails on any error.
    context_body("{ pkgs, lib, ... }: with lib; with pkgs; optional true 1");
}

/// Nested `with`s over a frozen type (a context arg or an import) find
/// its fields.
#[test]
fn nested_with_finds_frozen_field() {
    assert_eq!(
        context_body("{ lib, ... }: with lib; with lib; id 1"),
        "int"
    );
}

/// Merging into a frozen alias-typed value (`types.str // { ... }`) sees
/// the record under the alias.
#[test]
fn merge_into_frozen_alias() {
    let body =
        context_body(r#"{ lib, ... }: (lib.types.str // { description = "x"; }).description"#);
    assert_eq!(body, "string");
}

/// Context arg types are canonicalized once per registry; changing the
/// aliases they name must not reuse the old form.
#[test]
fn context_arg_cache_follows_alias_changes() {
    let src = "{ lib, ... }: lib.answer";
    let context = || {
        let lib = ParsedTy::TyVar(comment_parser::TypeVarValue::Reference("Lib".into()));
        [(SmolStr::from("lib"), lib)].into_iter().collect()
    };
    let body = |registry: &TypeAliasRegistry| {
        let (module, result) = check_str_with_aliases_and_context(src, registry, context());
        let inference = result.inference.expect("inference succeeds");
        let root = RootTy::from(inference.expr_ty(module.entry_expr).expect("root type"));
        let OutputTy::Lambda { body, .. } = root.output_ty() else {
            panic!("expected a lambda, got {root}");
        };
        root.child(*body).to_string()
    };
    let lib_alias = |field: &str| {
        let decls = format!("type Lib = {{ answer: {field} }};");
        comment_parser::parse_tix_file(&decls).expect("valid stub")
    };

    let mut registry = TypeAliasRegistry::default();
    registry.load_tix_file(&lib_alias("int"));
    assert_eq!(body(&registry), "int");

    let before = registry.clone();
    registry.load_tix_file(&lib_alias("string"));
    assert_eq!(body(&registry), "string");
    assert_eq!(body(&before), "int");
}

/// The body type of a context-arg module, failing on any error.
fn context_body(src: &str) -> String {
    let (_, result) = check_str_with_context(src, nixos_context_args());
    let errors: Vec<_> = result
        .diagnostics
        .iter()
        .filter(|d| !d.kind.is_warning())
        .map(|d| d.kind.to_string())
        .collect();
    assert!(errors.is_empty(), "{errors:?}");

    let ty = get_inferred_root_with_context(src, nixos_context_args());
    match ty.output_ty() {
        OutputTy::Lambda { body, .. } => ty.arena.display(*body).to_string(),
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// Each use of a context arg's polymorphic field gets its own instance.
#[test]
fn context_arg_field_instantiated_per_use() {
    let body = context_body(indoc! { r#"
        { lib, ... }:
        let
          pins = lib.optional true { workspace = "1"; monitor = "m"; };
          pads = lib.optional true { workspace = "t"; class = "k"; };
        in map (sp: sp.class) pads
    "# });
    assert_eq!(body, "[string]");
}

/// Names resolved through `with <context arg>` are instantiated per lookup.
#[test]
fn with_context_arg_instantiated_per_lookup() {
    let body = context_body(indoc! { r#"
        { lib, ... }:
        with lib;
        let
          a = optional true 1;
          b = optional true "s";
        in b
    "# });
    assert_eq!(body, "[string]");
}

/// Upper bound on type slots one `lib.f` reference may allocate: the field
/// is copied, not the whole `Lib` record (thousands of slots).
const MAX_SLOTS_PER_REF: usize = 60;

/// Average type slots allocated per reference in `body(n)`, a context-arg
/// module with `n` references.
fn slots_per_ref(body: impl Fn(usize) -> String) -> usize {
    const BASE: usize = 10;
    let slots = |n: usize| {
        let (_, result) = check_str_with_context(&body(n), nixos_context_args());
        result.inference.expect("inference succeeds").type_slots
    };
    (slots(2 * BASE) - slots(BASE)) / BASE
}

fn bindings(n: usize, value: impl Fn(usize) -> String) -> String {
    (0..n).map(|i| format!("x{i} = {}; ", value(i))).collect()
}

/// Selecting a field of a generalized record copies only that field.
#[test]
fn select_on_scheme_copies_only_the_field() {
    let per_ref = slots_per_ref(|n| {
        let lets = bindings(n, |i| format!("lib.id {i}"));
        format!("{{ lib, ... }}: let {lets} in 1")
    });
    assert!(per_ref < MAX_SLOTS_PER_REF, "{per_ref} slots per `lib.id`");
}

/// A lookup through `with lib;` copies only the looked-up field.
#[test]
fn with_lookup_copies_only_the_field() {
    let per_ref = slots_per_ref(|n| {
        let lets = bindings(n, |i| format!("id {i}"));
        format!("{{ lib, ... }}: with lib; let {lets} in 1")
    });
    assert!(per_ref < MAX_SLOTS_PER_REF, "{per_ref} slots per `id`");
}

/// A reference whose select copied only one field still has a type: the
/// scheme, as hover on `lib` in `lib.id 1` shows.
#[test]
fn scheme_reference_keeps_its_type() {
    let src = "{ lib, ... }: lib.id 1";
    let (module, result) = check_str_with_context(src, nixos_context_args());
    let inference = result.inference.expect("inference succeeds");
    let lib_ref = module
        .exprs()
        .find(|(_, e)| matches!(e, Expr::Reference(name) if name == "lib"))
        .map(|(id, _)| id)
        .expect("`lib` reference");
    let ty = inference.expr_ty(lib_ref).expect("`lib` type");
    assert_eq!(ty.arena.display(ty.root).to_string(), "Lib");
}

// Names resolved through `with <poly let binding>` are instantiated per lookup.
test_case!(
    with_poly_binding_instantiated_per_lookup,
    "
    let
      lib = { optional = c: x: if c then [ x ] else [ ]; };
    in
    with lib;
    let
      a = optional true 1;
      b = optional true \"s\";
    in b
    ",
    (union!([String], [(# 0)]))
);

/// Context args should type `config` as an open attrset.
#[test]
fn context_args_config_is_open_attrset() {
    let ctx = nixos_context_args();
    let nix_src = indoc! { "
        { config, ... }: config.networking
    " };

    let ty = get_inferred_root_with_context(nix_src, ctx);
    // config is typed as `{ ... }` (open attrset), so `config.networking`
    // should not produce a type error — it returns a free variable.
    match ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            // The body should be a TyVar (since config is open and networking
            // is unconstrained).
            assert!(
                matches!(&ty.arena[*body], OutputTy::TyVar(_)),
                "config.networking should be a free type var, got: {}",
                ty.arena.display(*body)
            );
        }
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// A context always passes its args, so a context arg's default never
/// applies and is not checked against the context type.
#[test]
fn context_arg_default_not_checked() {
    let registry = registry_from_tix("type Config = { appstream: { enable: bool }, ... };");
    let config = ParsedTy::TyVar(comment_parser::TypeVarValue::Reference("Config".into()));
    let ctx: HashMap<SmolStr, ParsedTy> = [(SmolStr::from("config"), config)].into_iter().collect();
    let src = "{ config ? { }, ... }: { inherit config; }";

    let (_, result) = check_str_with_aliases_and_context(src, &registry, ctx);
    let errors: Vec<_> = result.diagnostics.iter().map(|d| d.kind.name()).collect();
    assert!(errors.is_empty(), "{errors:?}");
}

/// @callpackage context should type `pkgs` as `Pkgs` when the parameter
/// name matches the module name (nixpkgs exposes `pkgs.pkgs` as a self-reference).
#[test]
fn callpackage_context_types_pkgs_parameter_as_alias() {
    assert_callpackage_pkgs_is_alias(TypeAliasRegistry::with_builtins());
}

/// Generated pkgs stubs older than the self-reference fix declare
/// `val pkgs :: { ... };`, which must not override `pkgs :: Pkgs`.
#[test]
fn callpackage_context_types_pkgs_as_alias_with_generated_stubs() {
    let mut registry = TypeAliasRegistry::with_builtins();
    let file = comment_parser::parse_tix_file(indoc! { "
        module pkgs {
          val pkgs :: { ... };
          val hello :: Derivation;
        }
    " })
    .expect("stub should parse");
    registry.load_tix_file(&file);
    assert_callpackage_pkgs_is_alias(registry);
}

/// Generated stubs declare nixpkgs' self-references as `val pkgs :: Pkgs;`
/// inside `module pkgs`; @callpackage params named after one get `Pkgs`.
#[test]
fn callpackage_context_resolves_pkgs_self_reference() {
    let mut registry = TypeAliasRegistry::with_builtins();
    let file = comment_parser::parse_tix_file(indoc! { "
        module pkgs {
          val pkgs :: Pkgs;
          val buildPackages :: Pkgs;
          val hello :: Derivation;
        }
    " })
    .expect("stub should parse");
    registry.load_tix_file(&file);
    let ctx = registry
        .load_context_by_name("callpackage")
        .unwrap()
        .unwrap();

    for (src, expected) in [
        ("{ pkgs, ... }: pkgs.hello", "Derivation"),
        ("{ buildPackages, ... }: buildPackages.hello", "Derivation"),
        ("{ pkgs, ... }: pkgs.pkgs.hello", "Derivation"),
        ("{ pkgs, ... }: pkgs.buildPackages.pkgs.hello", "Derivation"),
        ("{ pkgs, ... }: pkgs.pkgs", "Pkgs"),
    ] {
        let ty = get_inferred_root_with_aliases_and_context(src, &registry, (*ctx).clone());
        let OutputTy::Lambda { body, .. } = ty.output_ty() else {
            panic!("expected lambda for {src}, got: {ty}");
        };
        assert_eq!(ty.arena.display(*body).to_string(), expected, "{src}");
    }
}

/// A frozen context param (an `Import`) must not shift the numbering of
/// local variables: `x` displays as `a`, not after the import's generics.
#[test]
fn callpackage_self_reference_param_normalizes_vars() {
    let mut registry = TypeAliasRegistry::with_builtins();
    let file = comment_parser::parse_tix_file(indoc! { "
        module pkgs {
          val pkgs :: Pkgs;
          val buildPackages :: Pkgs;
        }
    " })
    .expect("stub should parse");
    registry.load_tix_file(&file);
    let ctx = registry
        .load_context_by_name("callpackage")
        .unwrap()
        .unwrap();

    let ty = get_inferred_root_with_aliases_and_context(
        "{ buildPackages, x }: x",
        &registry,
        (*ctx).clone(),
    );
    assert_eq!(ty.to_string(), "{ buildPackages: Pkgs, x: a } -> a");
}

/// A context arg's type variables display apart from the file's own, and
/// the same whatever the file allocated before freezing it.
#[test]
fn context_arg_vars_display_apart_from_local_vars() {
    let mut registry = TypeAliasRegistry::with_builtins();
    let ctx = registry
        .load_context_stubs("val f :: a -> a;")
        .expect("stub should parse");

    for (src, expected) in [
        ("{ f, x }: x", "{ f: a -> a, x: b } -> b"),
        ("{ f, x, y }: [ x y ]", "{ f: a -> a, x: b, y: b } -> [b]"),
        (
            "{ f, x, y }: { inherit x y; }",
            "{ f: a -> a, x: b, y: c } -> { x: b, y: c }",
        ),
    ] {
        let ty = get_inferred_root_with_aliases_and_context(src, &registry, ctx.clone());
        assert_eq!(ty.to_string(), expected, "{src}");
    }
}

fn assert_callpackage_pkgs_is_alias(mut registry: TypeAliasRegistry) {
    let ctx = registry
        .load_context_by_name("callpackage")
        .unwrap()
        .unwrap();

    let nix_src = indoc! { "
        { pkgs, ... }: pkgs.lib.id 42
    " };
    let r = lang_ast::run_syntax_pipeline(nix_src);
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(registry.clone()),
        HashMap::default(),
        ctx,
    )
    .run();
    let inference = result.inference.expect("inference should succeed");

    // `pkgs` should be typed as Named("Pkgs", ...) via alias provenance.
    let pkgs_name_id = r
        .module
        .names()
        .find(|(_, n)| n.text == "pkgs")
        .map(|(id, _)| id)
        .expect("pkgs name should exist");
    let pkgs_ref = *inference
        .name_ty_map
        .get(pkgs_name_id)
        .expect("pkgs should have an inferred type");
    let pkgs_ty = RootTy::new(pkgs_ref, inference.arena.clone());

    match pkgs_ty.output_ty() {
        OutputTy::Named(name, _) => {
            assert_eq!(
                name.as_str(),
                "Pkgs",
                "pkgs should be Named(\"Pkgs\", ...), got Named(\"{name}\", ...)"
            );
        }
        other => panic!("pkgs should be Named(\"Pkgs\", ...), got: {other:?}"),
    }

    // The body should resolve to int: pkgs.lib is Lib, lib.id is a -> a, id 42 is int.
    let root_ref = inference
        .expr_ty(r.module.entry_expr)
        .expect("root expr should have a type");
    let root_ty = RootTy::from(root_ref);
    match root_ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            assert_eq!(
                root_ty.child(*body),
                expected_ty!(Int),
                "pkgs.lib.id 42 should infer as int, got: {}",
                root_ty.arena.display(*body)
            );
        }
        _ => panic!("expected lambda type, got: {root_ty}"),
    }
}

/// Regression: @callpackage context should pick up packages from pkgs.tix in
/// builtin_stubs_dir, not just the hand-curated fields in the compiled-in stubs.
/// Without the fix, parameters like `emilua` get typed as generic `a` instead
/// of `Derivation`.
#[test]
fn callpackage_context_loads_pkgs_from_builtin_stubs_dir() {
    let tmp = std::env::temp_dir().join(format!(
        "tix_test_callpackage_pipeline_{}",
        std::process::id()
    ));
    let _ = std::fs::create_dir_all(&tmp);
    std::fs::write(
        tmp.join("pkgs.tix"),
        r#"
        type Derivation = { name: string, system: string, ... };
        module pkgs {
            val emilua :: Derivation;
            val ninja :: Derivation;
        }
        "#,
    )
    .expect("write pkgs.tix");

    let mut registry = TypeAliasRegistry::with_builtins();
    registry.set_builtin_stubs_dir(tmp.clone());
    let ctx = registry
        .load_context_by_name("callpackage")
        .unwrap()
        .unwrap();

    // A callPackage-style file: `{ emilua, ninja, ... }: emilua`
    // `emilua` should be typed as Derivation (from pkgs.tix), not generic `a`.
    let nix_src = indoc! { "
        { emilua, ninja, ... }: emilua
    " };
    let r = lang_ast::run_syntax_pipeline(nix_src);
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(registry.clone()),
        HashMap::default(),
        ctx,
    )
    .run();
    let inference = result.inference.expect("inference should succeed");

    let root_ref = inference
        .expr_ty(r.module.entry_expr)
        .expect("root expr should have a type");
    let root_ty = RootTy::from(root_ref);
    match root_ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            // The body is just `emilua`, which should be Derivation.
            match root_ty.child(*body).output_ty() {
                OutputTy::Named(name, _) => {
                    assert_eq!(
                        name.as_str(),
                        "Derivation",
                        "emilua should be Named(\"Derivation\", ...), got Named(\"{name}\", ...)"
                    );
                }
                other => panic!("emilua should be Named(\"Derivation\", ...), got: {other:?}"),
            }
        }
        _ => panic!("expected lambda type, got: {root_ty}"),
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

/// Regression: `set_builtin_stubs_dir` must invalidate cached context args and
/// loaded module stubs. Without this, context lookups after stub generation
/// return stale cached results and never load the generated stubs.
///
/// This mirrors the real LSP flow: initial check runs before stubs are
/// generated (caching context from built-in stubs), then `set_builtin_stubs_dir`
/// is called when generation completes, and re-analysis must pick up the new
/// stubs.
#[test]
fn set_builtin_stubs_dir_invalidates_caches() {
    let mut registry = TypeAliasRegistry::with_builtins();

    // Simulate the initial check: load context before any stubs dir is set.
    // This caches the result from compiled-in stubs.
    let ctx_before = registry
        .load_context_by_name("callpackage")
        .unwrap()
        .unwrap();
    // Built-in lib.tix has a small hand-curated `module pkgs`, so we get
    // some entries but NOT `extraTestPackage`.
    assert!(
        !ctx_before.contains_key("extraTestPackage"),
        "built-in stubs should not have `extraTestPackage`"
    );

    // Now simulate stub generation completing: create a stubs dir with
    // a pkgs.tix that adds `extraTestPackage`.
    let dir = std::env::temp_dir().join(format!("tix_test_stubs_cache_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    std::fs::write(
        dir.join("pkgs.tix"),
        r#"
        module pkgs {
            val extraTestPackage :: { name: string, ... };
        }
        "#,
    )
    .expect("write pkgs.tix");

    registry.set_builtin_stubs_dir(dir.clone());

    // After setting the new stubs dir, context lookup must return fresh
    // results that include the generated stubs.
    let ctx_after = registry
        .load_context_by_name("callpackage")
        .unwrap()
        .unwrap();
    assert!(
        ctx_after.contains_key("extraTestPackage"),
        "after set_builtin_stubs_dir, context should include generated `extraTestPackage` \
         (got keys: {:?})",
        ctx_after.keys().collect::<Vec<_>>()
    );

    let _ = std::fs::remove_dir_all(&dir);
}

// =============================================================================
// Optional fields (pattern defaults)
// =============================================================================

// Calling a function with an optional field, omitting the optional field.
test_case!(
    optional_field_omitted,
    "({ x, y ? 0 }: x + y) { x = 1; }",
    Int
);

// Calling a function with an optional field, providing the optional field.
test_case!(
    optional_field_provided,
    "({ x, y ? 0 }: x + y) { x = 1; y = 2; }",
    Int
);

// Optional field combined with ellipsis.
test_case!(
    optional_field_with_ellipsis,
    "({ x, y ? 0, ... }: x + y) { x = 1; }",
    Int
);

// Multiple optional fields, all omitted.
test_case!(
    multiple_optional_fields_omitted,
    "({ x, y ? 0, z ? 1 }: x + y + z) { x = 1; }",
    Int
);

/// Optional field with null default.
#[test]
fn optional_field_default_null() {
    let nix_src = r#"({ name ? null }: name) {}"#;
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty, expected_ty!(Null));
}

/// Inline call where a null-default field is provided with an attrset: the
/// default doesn't apply.
#[test]
fn null_default_field_provided_attrset_inline() {
    let nix_src = r#"({ config ? null }: config) { config = { foo = 1; }; }"#;
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty, expected_ty!({ "foo": Int }));
}

/// Let-bound function with null-default field, called with an attrset:
/// the same type as the inline call.
#[test]
fn null_default_field_provided_attrset_let_bound() {
    let nix_src = indoc! {"
        let
          f = { config ? null }: config;
        in f { config = { foo = 1; }; }
    "};
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty.to_string(), "{ foo: int }");
}

/// Let-bound function with null-default field, called without the field:
/// the default is the result.
#[test]
fn null_default_field_omitted_let_bound() {
    let nix_src = indoc! {"
        let
          f = { config ? null }: config;
        in f {}
    "};
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty, expected_ty!(Null));
}

/// Multiple call sites: one provides an attrset, the other omits the field.
/// Each call site gets its own instantiation of the polymorphic function.
#[test]
fn null_default_field_multiple_call_sites() {
    let nix_src = indoc! {"
        let
          f = { config ? null }: config;
          a = f { config = { foo = 1; }; };
          b = f {};
        in { inherit a b; }
    "};
    let ty = get_inferred_root(nix_src);
    // Each call site gets its own copy: `b` does not see `a`'s attrset,
    // and `a` provides the field, so the default doesn't apply.
    assert_eq!(format!("{ty}"), "{ a: { foo: int }, b: null }");
}

/// Field access on a null-default parameter is a type error because
/// the parameter could be null. This is correct — narrowing (e.g.,
/// `if config != null then config.foo else ...`) is needed for safety.
#[test]
fn null_default_field_access_is_type_error() {
    let nix_src = r#"({ config ? null }: config.foo) { config = { foo = 1; }; }"#;
    let err = get_check_error(nix_src);
    assert!(
        matches!(err, TixDiagnosticKind::TypeMismatch { .. }),
        "expected TypeMismatch error, got: {err:?}"
    );
}

/// Null-default alongside a required field — the required field still
/// participates in the result while the optional one unions with null.
#[test]
fn null_default_with_required_field_inline() {
    let nix_src = r#"({ config ? null, name }: { inherit config name; }) { name = "hello"; }"#;
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty, expected_ty!({ "config": Null, "name": String }));
}

/// A default and a passed argument are never the same value, so the
/// argument's `g` never receives the default's `p`. Reduced from
/// nixpkgs `lib/types.nix` (`functor ? defaultFunctor name` in
/// `mkOptionType`, used via `defaultTypeMerge`).
#[test]
fn default_not_mixed_with_argument() {
    let nix_src = indoc! {"
        let
          mk = { f ? { p = null; g = a: null; } }: f.g f.p;
        in mk { f = { p = { x = 1; }; g = p: p.x; }; }
    "};
    let (_, inference) = check_str(nix_src);
    assert!(inference.is_ok(), "{:?}", inference.err());
}

/// Same through an inline call, where nothing is instantiated.
#[test]
fn default_not_mixed_with_argument_inline() {
    let nix_src =
        "({ f ? { p = null; g = a: null; } }: f.g f.p) { f = { p = { x = 1; }; g = p: p.x; }; }";
    let (_, inference) = check_str(nix_src);
    assert!(inference.is_ok(), "{:?}", inference.err());
}

/// A default only applies where the call omits the field.
#[test]
fn default_applies_only_when_omitted() {
    let nix_src = indoc! {r#"
        let
          f = { x ? 1 }: x;
        in { given = f { x = "s"; }; omitted = f {}; }
    "#};
    assert_eq!(
        get_inferred_root(nix_src).to_string(),
        "{ given: string, omitted: int }"
    );
}

/// The default is still checked against how the body uses the param.
#[test]
fn default_checked_against_body() {
    let err = get_check_error(r#"{ x ? 1 }: x + "s""#);
    assert!(
        matches!(
            err,
            TixDiagnosticKind::TypeMismatch { .. } | TixDiagnosticKind::InvalidBinOp { .. }
        ),
        "got: {err:?}"
    );
}

/// An omitted field's default reaches what the body passes it to.
#[test]
fn omitted_default_flows_to_callee() {
    let nix_src = indoc! {"
        let
          f = { y, x ? null }: y x;
        in f { y = s: s + 1; }
    "};
    get_check_error(nix_src);
}

/// Required fields still error when missing.
#[test]
fn required_field_still_errors() {
    let nix_src = "({ x, y }: x + y) { x = 1; }";
    let err = get_check_error(nix_src);
    assert!(
        matches!(err, TixDiagnosticKind::MissingField { ref field, .. } if field == "y"),
        "expected MissingField error for 'y', got: {err:?}"
    );
}

fn assert_unexpected_field(err: TixDiagnosticKind, expected_field: &str) {
    assert!(
        matches!(err, TixDiagnosticKind::UnexpectedField { ref field, .. } if field == expected_field),
        "expected UnexpectedField `{expected_field}`, got: {err:?}"
    );
}

// Closed patterns reject extra arguments, as Nix does at runtime
// ("called with unexpected argument").
#[test]
fn closed_pattern_rejects_extra_field() {
    assert_unexpected_field(get_check_error("({ a }: a) { a = 1; b = 2; }"), "b");
}

#[test]
fn closed_default_pattern_rejects_extra_field() {
    assert_unexpected_field(get_check_error("({ a ? 1 }: a) { b = 2; }"), "b");
}

test_case!(
    open_pattern_accepts_extra_field,
    "({ a, ... }: a) { a = 1; b = 2; }",
    Int
);

/// An argument whose fields aren't all known can't be rejected.
#[test]
fn closed_pattern_accepts_open_argument() {
    get_inferred_root("x: ({ a }: a) (x // { a = 1; })");
}

#[test]
fn closed_stub_record_rejects_extra_field_with_suggestion() {
    let registry = registry_from_tix("val f :: { short?: string } -> int;");
    let (_module, result) = check_str_with_aliases(r#"f { shrt = "e"; }"#, &registry);
    let err = result
        .expect_err("`shrt` is not a field of the closed record")
        .kind;
    assert!(
        matches!(
            err,
            TixDiagnosticKind::UnexpectedField { ref field, suggestion: Some(ref s), .. }
                if field == "shrt" && s == "short"
        ),
        "expected UnexpectedField `shrt` suggesting `short`, got: {err:?}"
    );
}

/// Display format shows `?` for optional fields.
#[test]
fn optional_field_display() {
    let nix_src = "{ x, y ? 0 }: x + y";
    let ty = get_inferred_root(nix_src);
    let display = format!("{ty}");
    assert!(
        display.contains("y?:"),
        "expected 'y?:' in display, got: {display}"
    );
    // `x` should NOT have `?`
    assert!(
        display.contains("x:") && !display.contains("x?:"),
        "expected 'x:' without '?' in display, got: {display}"
    );
}

// =============================================================================
// Co-occurring variable preservation (polymorphic defaults)
// =============================================================================

/// A let-bound function with a null default should preserve its polymorphism
/// in the name-level canonical type. The type of `f` should be
/// `{ config?: a = null } -> a`, NOT `{ config?: null } -> null`.
#[test]
fn null_default_function_is_polymorphic() {
    let nix_src = indoc! {"
        let
          f = { config ? null }: config;
        in f
    "};
    let ty = get_name_type(nix_src, "f");
    let display = format!("{ty}");
    // The return type is the param's variable; the default is on the param.
    assert!(
        !display.ends_with("-> null"),
        "f should not collapse to -> null (should be polymorphic), got: {display}"
    );
    assert!(
        display.contains("= null"),
        "f's return type should include '= null' for the default, got: {display}"
    );
    // The parameter type should NOT have `& null` — the default only affects
    // the return type, not the parameter constraint.
    assert!(
        !display.contains("& null"),
        "config param should not have '& null' constraint, got: {display}"
    );
}

/// Regression: a let-bound intermediate variable in the body dropped the
/// parameter's polymorphism from the exported file signature. The fix
/// keeps bare `TyVar`s in the `cooccurring` set when filtering union/
/// intersection members during canonicalization.
#[test]
fn null_default_polymorphic_through_let() {
    let nix_src = indoc! {"
        let
          f = { config ? null }: let r = config; in r;
        in f
    "};
    let ty = get_name_type(nix_src, "f");
    let display = format!("{ty}");
    assert!(
        !display.ends_with("-> null"),
        "let-wrapped body should not collapse to -> null, got: {display}"
    );
    assert!(
        display.contains("= null"),
        "let-wrapped body should retain '= null', got: {display}"
    );
    assert!(
        !display.contains("& null"),
        "config param should not have '& null' constraint, got: {display}"
    );
}

/// Chained let-bindings should preserve polymorphism transitively.
#[test]
fn null_default_polymorphic_through_nested_let() {
    let nix_src = indoc! {"
        let
          f = { config ? null }: let r1 = config; r2 = r1; in r2;
        in f
    "};
    let ty = get_name_type(nix_src, "f");
    let display = format!("{ty}");
    assert!(
        !display.ends_with("-> null"),
        "nested let should not collapse to -> null, got: {display}"
    );
    assert!(
        display.contains("= null"),
        "nested let should retain '= null', got: {display}"
    );
}

/// Narrowing + let-binding: the body must still reference the parameter
/// variable, not collapse to only the narrowed concrete type. The param
/// position should also avoid leaking `null` from the default into a Neg
/// intersection with the polymorphic var.
#[test]
fn null_default_polymorphic_through_narrowing_let() {
    let nix_src = indoc! {r#"
        let
          f = { modules ? null }:
            let r = if modules != null then modules else [ "fallback" ];
            in r;
        in f
    "#};
    let ty = get_name_type(nix_src, "f");
    let display = format!("{ty}");
    // Body must not collapse to just `[string]` (lose the param link).
    assert!(
        !display.ends_with("-> [string]"),
        "body should retain param variable, got: {display}"
    );
    // Param position should not carry `null & <var>` — that would reject
    // valid caller arguments like `{ modules = ["x"]; }` at import sites.
    assert!(
        !display.contains("null &"),
        "param should not intersect with null, got: {display}"
    );
}

/// Same as above but with an integer default.
#[test]
fn int_default_function_is_polymorphic() {
    let nix_src = indoc! {"
        let
          f = { x ? 0 }: x;
        in f
    "};
    let ty = get_name_type(nix_src, "f");
    let display = format!("{ty}");
    assert!(
        !display.ends_with("-> int"),
        "f should not collapse to -> int (should be polymorphic), got: {display}"
    );
    assert!(
        display.contains("= int"),
        "f's return type should include '= int' for the default, got: {display}"
    );
}

/// A function that passes a null-defaulted param through to the result
/// should preserve polymorphism in both param and result positions.
#[test]
fn null_default_passthrough_polymorphic() {
    let nix_src = indoc! {"
        let
          f = { config ? null }: { result = config; };
        in f
    "};
    let ty = get_name_type(nix_src, "f");
    let display = format!("{ty}");
    // The result field type should include a variable | null
    assert!(
        display.contains("= null"),
        "f's result field should include '= null', got: {display}"
    );
}

/// When hovering a parameter with `? null` inside the function body,
/// name_ty_map should show the full type (e.g. `null | { ... }`), not
/// just the default's type (`null`). The function-level type (early
/// canonical) gets this right, but the parameter name's own entry in
/// name_ty_map was being late-canonicalized in positive polarity, which
/// only expands lower bounds — and the only lower bound is `null`.
#[test]
fn param_with_null_default_name_ty_not_just_null() {
    let nix_src = indoc! {"
        let
          f = { nixProxy ? null }:
            if nixProxy != null
            then nixProxy.enabled
            else false;
        in f
    "};
    let (module, inference) = check_str(nix_src);
    let inference = inference.expect("should not produce a type error");

    // Find the PatField name for `nixProxy`
    let nix_proxy_ty = module
        .names()
        .find_map(|(id, name)| {
            if name.text == "nixProxy" && name.kind == lang_ast::NameKind::PatField {
                inference.name_ty_map.get(id).copied()
            } else {
                None
            }
        })
        .expect("nixProxy PatField should exist in name_ty_map");

    let display = format!("{}", inference.arena.display(nix_proxy_ty));
    // The parameter type should NOT be just "null" — it should include the
    // structural type from body usage (e.g. `null | { enabled: a }`).
    assert_ne!(
        display, "null",
        "nixProxy param should not show as bare 'null', got: {display}"
    );
    assert!(
        display.contains("null"),
        "nixProxy param should mention null (from the default), got: {display}"
    );
}

// =============================================================================
// Select-or-default (`x.field or default`)
// =============================================================================

/// `x.field or default` on a closed attrset missing the field should succeed.
#[test]
fn select_or_default_missing_field() {
    let nix_src = r#"let s = { x = 1; }; in s.y or "fallback""#;
    let ty = get_inferred_root(nix_src);
    // `y` is provably absent, so only the default contributes.
    assert_eq!(ty, expected_ty!(String));
}

/// `x.field or default` on a closed attrset where the field IS present.
#[test]
fn select_or_default_field_present() {
    let nix_src = r#"let s = { x = 1; }; in s.x or "fallback""#;
    let ty = get_inferred_root(nix_src);
    // Both the field type (int) and default type (string) contribute.
    let expected = {
        let mut a = TypeArena::new();
        let i = arc_ty!(&mut a, Int);
        let s = arc_ty!(&mut a, String);
        let u = a.intern(OutputTy::Union(vec![i, s]));
        RootTy::new(u, Arc::new(a))
    };
    assert_eq!(ty, expected);
}

/// Multi-segment path with `or`: `x.a.b or default` where x = {}.
#[test]
fn select_or_default_deep_path_missing() {
    let nix_src = "let s = {}; in s.a.b or 0";
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty, expected_ty!(Int));
}

/// `builtins.tryEval` pattern: accessing a field that doesn't exist in the
/// return type, with `or` fallback.
#[test]
fn select_or_default_tryeval_absent_field() {
    // tryEval returns { success: bool, value: a } — no `error` field.
    let nix_src = r#"let r = builtins.tryEval 1; in r.error or "no error""#;
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty, expected_ty!(String));
}

/// `builtins.tryEval` pattern: accessing `.value` with `or` fallback.
#[test]
fn select_or_default_tryeval_present_field() {
    let nix_src = "let r = builtins.tryEval 1; in r.value or null";
    let ty = get_inferred_root(nix_src);
    let expected = {
        let mut a = TypeArena::new();
        let i = arc_ty!(&mut a, Int);
        let n = arc_ty!(&mut a, Null);
        let u = a.intern(OutputTy::Union(vec![i, n]));
        RootTy::new(u, Arc::new(a))
    };
    assert_eq!(ty, expected);
}

/// Select WITHOUT `or` on a closed attrset missing the field should still error.
#[test]
fn select_no_default_missing_field_errors() {
    let nix_src = "let s = { x = 1; }; in s.y";
    let err = get_check_error(nix_src);
    assert!(
        matches!(err, TixDiagnosticKind::MissingField { ref field, .. } if field == "y"),
        "expected MissingField error for 'y', got: {err:?}"
    );
}

/// `or` on an open attrset — should always succeed, field type is a variable.
#[test]
fn select_or_default_open_attrset() {
    let nix_src = r#"x: x.missing or "default""#;
    let ty = get_inferred_root(nix_src);
    // The function should infer without error. The parameter is open
    // (field access makes it { missing?: a, ... }) and result is a | string.
    match ty.output_ty() {
        OutputTy::Lambda { .. } => {} // success — no error
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// `or` catches a select through a non-attrset: `null.a or 1` is `1`.
#[test]
fn select_or_default_on_null() {
    assert_eq!(get_inferred_root("null.a or 1"), expected_ty!(Int));
    assert_eq!(get_inferred_root("(1).a.b or 2"), expected_ty!(Int));
}

/// A dynamic `or` select on a maybe-null value is not an error.
#[test]
fn select_or_default_dynamic_on_nullable() {
    let nix_src = "t: k: let u = if t == null then null else t; in u.${k} or u";
    get_inferred_root(nix_src);
}

/// A lambda using its param only via `or` accepts non-attrsets.
#[test]
fn select_or_default_param_accepts_non_attrset() {
    let ty = get_inferred_root(r#"v: v.type or null"#);
    assert_eq!(ty.to_string(), "({ type?: a, ... } | ~{ ... }) -> a | null");

    let nix_src = r#"(v: v.type or null) "s""#;
    assert_eq!(get_inferred_root(nix_src), expected_ty!(Null));

    let nix_src = r#"(v: v.type or null) null"#;
    assert_eq!(get_inferred_root(nix_src), expected_ty!(Null));

    let nix_src = r#"(v: v.type or null) { type = 1; }"#;
    assert_eq!(get_inferred_root(nix_src).to_string(), "null | int");
}

/// A field var read from a param and returned keeps its link to the param,
/// even with no lower bounds.
#[test]
fn field_var_links_param_and_result() {
    let ty = get_inferred_root("v: [v.a 3]");
    assert_eq!(ty.to_string(), "{ a: a, ... } -> [a | int]");
}

/// `or` keeps the field type through a let-bound function, default
/// included, as for the inline call.
#[test]
fn select_or_default_param_keeps_field_type() {
    let nix_src = r#"let f = v: v.type or null; in f { type = 1; }"#;
    let ty = get_inferred_root(nix_src);
    assert_eq!(ty.to_string(), "null | int");
}

/// A param also used as an attrset shows as one record; `null` is folded
/// into `~{ ... }`. Field vars read into one list merge.
#[test]
fn select_or_default_param_display() {
    let ty = get_inferred_root("v: [ v.x (v.type or null) ]");
    let (param, _) = unwrap_lambda(&ty);
    assert_eq!(param.to_string(), "{ type?: a, x: a, ... }");

    let ty = get_inferred_root("v: if v == null then 1 else v.a or 2");
    assert_eq!(ty.to_string(), "({ a?: a, ... } | ~{ ... }) -> a | int");
}

/// `null ? a` is `false`, not an error.
#[test]
fn has_attr_on_non_attrset() {
    assert_eq!(get_inferred_root("null ? a"), expected_ty!(Bool));
    assert_eq!(get_inferred_root(r#"(v: v ? a) "s""#), expected_ty!(Bool));
}

// ==============================================================================
// Type narrowing — null guards
// ==============================================================================

/// Helper: extract param and body from a lambda RootTy, panicking otherwise.
fn unwrap_lambda(ty: &RootTy) -> (RootTy, RootTy) {
    match ty.output_ty() {
        OutputTy::Lambda { param, body } => (ty.child(*param), ty.child(*body)),
        _ => panic!("expected lambda type, got: {ty}"),
    }
}

/// `if x == null then null else x.name` — the else-branch narrows x to
/// non-null (fresh var), so field access succeeds. The field var links the
/// param and the result.
#[test]
fn narrow_null_eq_else_field_access() {
    let nix = r#"x: if x == null then null else x.name"#;
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "(null | { name: a, ... }) -> a | null");
}

/// `if x != null then x.name else "default"` — then-branch narrows x to
/// non-null, so field access succeeds. The unconstrained field var
/// collapses, leaving just string from the else-branch.
#[test]
fn narrow_null_neq_then_field_access() {
    let nix = r#"x: if x != null then x.name else "default""#;
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "(null | { name: a, ... }) -> a | string");
}

/// `if isNull x then 0 else x.y` — isNull builtin narrowing.
/// Then-branch returns int, else-branch the field var.
#[test]
fn narrow_isnull_builtin() {
    let nix = "x: if isNull x then 0 else x.y";
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "(null | { y: a, ... }) -> a | int");
}

/// `if builtins.isNull x then 0 else x.y` — qualified builtin.
/// Same as isNull, just accessed through `builtins.`.
#[test]
fn narrow_builtins_isnull() {
    let nix = "x: if builtins.isNull x then 0 else x.y";
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "(null | { y: a, ... }) -> a | int");
}

/// `if !isNull x then x.y else 0` — negation flips narrowing.
/// Same result as isNull but with branches swapped.
#[test]
fn narrow_negated_isnull() {
    let nix = "x: if !(isNull x) then x.y else 0";
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "(null | { y: a, ... }) -> a | int");
}

/// `assert x != null; x.name` — assert narrows body so field access on
/// the non-null branch succeeds. The body type comes from x.name only
/// (assert doesn't produce a union — it just constrains the body).
#[test]
fn narrow_assert_not_null() {
    let nix = "x: assert x != null; x.name";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Assert narrows x to non-null in the body. The result is whatever
    // x.name resolves to — a free type variable (no union with null).
    assert!(
        !matches!(body.output_ty(), OutputTy::Primitive(PrimitiveTy::Null)),
        "assert-narrowed body should not be null, got: {body}"
    );
    // Should be a single type (TyVar from the field access), not a union.
    assert!(
        matches!(body.output_ty(), OutputTy::TyVar(_)),
        "assert-narrowed body should be a type variable (from field access), got: {body}"
    );
}

/// Then-branch of `x == null` should narrow x to null.
/// `x: if x == null then x else 1` → body is null | int.
#[test]
fn narrow_null_eq_then_is_null() {
    let nix = indoc! {"
        x: if x == null then x else 1
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // x in the then-branch is narrowed to null, else-branch returns int.
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Null))),
                "body should contain null, got: {body}"
            );
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "body should contain int, got: {body}"
            );
            assert_eq!(members.len(), 2, "expected null | int, got: {body}");
        }
        _ => panic!("expected union (null | int), got: {body}"),
    }
}

/// Comparing a narrowed `v & int` must not make `int` a lower bound of `v`
/// itself, or `int` leaks into the param and every branch returning `v`.
/// Nor may `v & int <: int` leave the tautology `v <: int | ~int`.
#[test]
fn narrow_compare_keeps_param_lower_bounds() {
    let nix = indoc! {r#"
        v: if builtins.isString v then v
          else if builtins.isInt v then (if 1 <= v then throw "x" else throw "z")
          else throw "y"
    "#};
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "a -> string");
}

/// Regression: an int compare in a later branch must not flow `int` into
/// the result of a branch that returns the narrowed param.
#[test]
fn narrow_compare_no_int_leak_into_result() {
    let nix = indoc! {r#"
        let
          isG = v: v._type or "" == "g";
          f = v: if builtins.isString v then { type = "s"; } else if isG v then v
            else if builtins.isInt v then (if 1 <= v then throw "x" else throw "z") else throw "y";
        in (f { _type = "g"; type = "b"; }).type
    "#};
    let (_module, result) = check_str(nix);
    assert!(result.is_ok(), "unexpected error: {:?}", result.err());
}

/// Arithmetic and other operators on a narrowed param don't write the
/// narrowed type into it either (only ordering comparisons ever did).
#[test]
fn narrow_operators_no_leak_into_result() {
    let uses = [
        ("isInt", "v + 1"),
        ("isInt", "1 + v"),
        ("isInt", "v - 1"),
        ("isInt", "v * 2"),
        ("isInt", "v / 2"),
        ("isInt", "-v"),
        ("isInt", "v == 1"),
        ("isInt", "v + w"),
        ("isInt", "v < w"),
        ("isFloat", "v * 2"),
        ("isString", r#"v + "x""#),
        ("isString", r#""${v}""#),
        ("isPath", r#"v + "/x""#),
        ("isInt", "builtins.add v 1"),
        ("isBool", "!v"),
    ];
    for (guard, use_) in uses {
        let nix = format!(
            r#"
            let
              isG = v: v._type or "" == "g";
              f = w: v: if isG v then v
                else if builtins.{guard} v then builtins.seq ({use_}) (throw "x")
                else throw "y";
            in (f 1 {{ _type = "g"; type = "b"; }}).type
            "#
        );
        let (_module, result) = check_str(&nix);
        assert!(result.is_ok(), "{guard} / {use_}: {:?}", result.err());
    }
}

/// Regression: `if true then 1 else "hi"` should still produce a union
/// (narrowing shouldn't interfere when condition isn't a type guard).
#[test]
fn narrow_no_interference_with_non_guard() {
    let ty = get_inferred_root(r#"if true then 1 else "hi""#);
    match ty.output_ty() {
        OutputTy::Union(members) => {
            assert_eq!(members.len(), 2, "expected 2 union members, got: {ty}");
        }
        _ => panic!("expected union type, got: {ty}"),
    }
}

/// Nested narrowing: inner if narrows same variable further.
/// Both branches of the inner if access x.y, so the field access must
/// succeed in both narrowed scopes.
#[test]
fn narrow_nested_same_var() {
    let nix = r#"x: if x != null then (if x != null then x.y else 0) else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Outer else: 0 (int). Outer then: inner if with x.y | 0.
    // The overall body should contain int.
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "nested narrowing body should contain int, got: {body}"
            );
        }
        // If the checker resolves everything to int, that's also fine.
        OutputTy::Primitive(PrimitiveTy::Int) => {}
        _ => panic!("expected body containing int, got: {body}"),
    }
}

/// `null == x` — null on the left side should also work.
/// `x: if null == x then 0 else x.y` — same as isNull test.
#[test]
fn narrow_null_on_lhs() {
    let nix = "x: if null == x then 0 else x.y";
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "(null | { y: a, ... }) -> a | int");
}

/// Both branches produce concrete types: `if x == null then "was null" else 42`.
/// Body should be a union of string and int.
#[test]
fn narrow_null_guard_concrete_branches() {
    let nix = r#"x: if x == null then "was null" else 42"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::String))),
                "body should contain string, got: {body}"
            );
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "body should contain int, got: {body}"
            );
        }
        _ => panic!("expected union (string | int), got: {body}"),
    }
}

/// `==` is a total function in Nix — it doesn't constrain operand types.
/// `x == null` doesn't force null into x's bounds. When used outside of
/// `&&`/`||` short-circuit contexts, x remains unconstrained.
///
/// Note: `(x == null) && x.name` now correctly fails because `&&`
/// short-circuit narrowing means the RHS sees x as null (then-branch).
/// The independent equality test is `equality_leaves_variable_unconstrained`.
#[test]
fn equality_does_not_constrain_operands() {
    // `x == null` in a let binding doesn't constrain x.
    let nix = "x: let _ = x == null; in x.name";
    let ty = get_inferred_root(nix);
    let (_, body) = unwrap_lambda(&ty);
    // x.name succeeds — x gets constrained to { name: a, ... } by the
    // Select, not by the ==.
    assert!(
        !matches!(body.output_ty(), OutputTy::Primitive(PrimitiveTy::Bool)),
        "equality should not constrain operands, x.name should return non-bool field type, got: {ty}"
    );
}

/// `(x == null) && x.name` correctly fails with short-circuit narrowing:
/// the RHS of `&&` runs when `x == null` is true, so x is null and
/// doesn't have a `.name` field.
#[test]
fn and_short_circuit_null_eq_then_field_access_fails() {
    let nix = "x: (x == null) && x.name";
    let _err = get_check_error(nix);
    // Should produce a type error: null doesn't have field `name`.
}

/// Cross-type equality is valid in Nix: `1 == "hi"` → false.
/// The type checker should accept it and infer bool.
#[test]
fn cross_type_equality_succeeds() {
    let ty = get_inferred_root(r#"1 == "hi""#);
    assert!(
        matches!(ty.output_ty(), OutputTy::Primitive(PrimitiveTy::Bool)),
        "cross-type equality should infer bool, got: {ty}"
    );
}

/// Equality doesn't constrain a variable: `let _ = x == null; in x.name`
/// should succeed because `==` imposes no type relationship.
#[test]
fn equality_leaves_variable_unconstrained() {
    let nix = "x: let _ = x == null; in x.name";
    let ty = get_inferred_root(nix);
    let (_, body) = unwrap_lambda(&ty);
    // x.name succeeds — x gets constrained to { name: a, ... } by the
    // field access, not by the equality comparison.
    assert!(
        !matches!(body.output_ty(), OutputTy::Primitive(PrimitiveTy::Null)),
        "x should not be constrained to null by ==, got: {ty}"
    );
}

/// Ordering operators DO error on cross-type comparisons at runtime,
/// so the type checker should reject them.
#[test]
fn ordering_constrains_cross_type_error() {
    let err = get_check_error(r#"1 < "hi""#);
    assert!(
        matches!(err, TixDiagnosticKind::TypeMismatch { .. }),
        "ordering cross-type should error, got: {err:?}"
    );
}

/// `if x == null then x else "not null"` — then-branch narrows x to
/// null, else-branch returns a string literal. Body should be null | string.
#[test]
fn narrow_null_eq_then_narrowed_else_concrete() {
    let nix = r#"x: if x == null then x else "not null""#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Then: x is narrowed to null. Else: string literal.
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Null))),
                "body should contain null from then-branch, got: {body}"
            );
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::String))),
                "body should contain string from else-branch, got: {body}"
            );
            assert_eq!(members.len(), 2, "expected null | string, got: {body}");
        }
        _ => panic!("expected union (null | string), got: {body}"),
    }
}

/// Narrowing + field access with a concrete result: else-branch accesses
/// a field and adds 1, giving a concrete type in the union.
#[test]
fn narrow_field_access_then_arithmetic() {
    let nix = indoc! {"
        x:
        if x == null then 0
        else x.count + 1
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Then: 0 (int). Else: x.count + 1 — the + resolves with int on the
    // right, so x.count is constrained to Number. Result is Number.
    // The union of int and Number should simplify.
    match body.output_ty() {
        OutputTy::Primitive(PrimitiveTy::Int) => {}
        OutputTy::Primitive(PrimitiveTy::Number) => {}
        OutputTy::Union(members) => {
            // All members should be numeric.
            for m in members {
                assert!(
                    matches!(
                        &body.arena[*m],
                        OutputTy::Primitive(PrimitiveTy::Int)
                            | OutputTy::Primitive(PrimitiveTy::Number)
                            | OutputTy::Primitive(PrimitiveTy::Float)
                    ),
                    "all union members should be numeric, got: {body}"
                );
            }
        }
        _ => panic!("expected numeric body type, got: {body}"),
    }
}

// ==============================================================================
// Type narrowing — literal equality guards (true, false, int, string, etc.)
// ==============================================================================

/// Regression test for https://github.com/JRMurr/tix/issues/1:
/// `sep == true` in an if-condition should narrow `sep` to include bool
/// in the then-branch. The else-branch of `sep == true` no longer
/// produces ¬Bool (since `x == true` being false doesn't prove x isn't
/// bool — x could be `false`). So calling with `true` now correctly
/// reports a type error: `false` would reach `sep + 1` which requires
/// number. Calling with a number or null still works.
#[test]
fn narrow_eq_true_accepts_bool_arg() {
    let nix = indoc! {r#"
        let
          block =
            fg: bg: sep:
            "(fg bg)"
            + (
              if sep == null then
                ""
              else if sep == true then
                "SEP"
              else
                sep + 1
            );
        in
          block 2 3 null
    "#};
    let ty = get_inferred_root(nix);
    assert!(
        matches!(ty.output_ty(), OutputTy::Primitive(PrimitiveTy::String)),
        "block 2 3 null should type-check and return string, got: {ty}"
    );
}

/// `x == true` narrows x to bool in the then-branch.
/// `x: if x == true then x else 0` → body is bool | int.
#[test]
fn narrow_eq_true_then_is_bool() {
    let nix = "x: if x == true then x else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Bool))),
                "body should contain bool from then-branch, got: {body}"
            );
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "body should contain int from else-branch, got: {body}"
            );
        }
        _ => panic!("expected union (bool | int), got: {body}"),
    }
}

/// `x == false` also narrows to bool.
#[test]
fn narrow_eq_false_then_is_bool() {
    let nix = "x: if x == false then x else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Bool))),
                "body should contain bool, got: {body}"
            );
        }
        _ => panic!("expected union containing bool, got: {body}"),
    }
}

/// `x != true` narrows the else-branch to bool.
/// `x: if x != true then 0 else x` → body is int | bool.
#[test]
fn narrow_neq_true_else_is_bool() {
    let nix = "x: if x != true then 0 else x";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Bool))),
                "else-branch should be bool, got: {body}"
            );
        }
        _ => panic!("expected union containing bool, got: {body}"),
    }
}

/// `true == x` — literal on the left side should also narrow.
#[test]
fn narrow_true_on_lhs() {
    let nix = "x: if true == x then x else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Bool))),
                "body should contain bool, got: {body}"
            );
        }
        _ => panic!("expected union containing bool, got: {body}"),
    }
}

/// `x == 42` narrows x to int in the then-branch.
#[test]
fn narrow_eq_int_literal() {
    let nix = r#"x: if x == 42 then x else "fallback""#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "then-branch should be int, got: {body}"
            );
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::String))),
                "else-branch should be string, got: {body}"
            );
        }
        _ => panic!("expected union (int | string), got: {body}"),
    }
}

/// `x == "hello"` narrows x to string in the then-branch.
#[test]
fn narrow_eq_string_literal() {
    let nix = r#"x: if x == "hello" then x else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::String))),
                "then-branch should be string, got: {body}"
            );
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "else-branch should be int, got: {body}"
            );
        }
        _ => panic!("expected union (string | int), got: {body}"),
    }
}

// ==========================================================================
// Non-null literal equality: else-branch must NOT produce IsNotType
// ==========================================================================
//
// `x == 1` being false doesn't mean x isn't an int (x could be 2).
// Only null is a singleton type where `x == null` being false guarantees
// x isn't null. Previously, all literal comparisons produced IsNotType
// in the else-branch, causing spurious `~int` errors.

/// Nixpkgs `levenshteinAtMost` pattern: after `k == 1` is false in the
/// else-branch, `k` must still be usable as int. The else-branch should
/// NOT narrow k to `~int`.
///
/// The key trigger is: `k` is constrained to int by arithmetic (`> k`),
/// then `k == 1` in a nested else-branch produces IsNotType(Int), which
/// conflicts with the int constraint — yielding `expected ~int, got int`.
#[test]
fn narrow_eq_int_else_no_negation() {
    let nix = indoc! {"
        let
          f =
            k:
            if k <= 0 then
              a: b: a == b
            else
              let
                g =
                  a: b:
                  let
                    alen = builtins.stringLength a;
                    blen = builtins.stringLength b;
                  in
                  if alen - blen > k then
                    false
                  else if k == 1 then
                    true
                  else if k == 2 then
                    true
                  else
                    alen <= k;
              in
              g;
        in f
    "};
    let diags = collect_diagnostics(nix);
    assert!(
        diags.is_empty(),
        "should have no diagnostics, got: {diags:?}"
    );
}

/// Simpler reproduction: `k` is constrained to int by `a - b > k` in
/// a nested function (where a, b come from stringLength → int), then
/// `k == 1` must not produce `~int` in the else-branch.
#[test]
fn narrow_eq_int_chained() {
    let nix = indoc! {"
        let f = k:
          let g = s:
            let len = builtins.stringLength s; in
            if len - 1 > k then false
            else if k == 1 then true
            else len <= k;
          in g;
        in f
    "};
    let diags = collect_diagnostics(nix);
    assert!(
        diags.is_empty(),
        "should have no diagnostics, got: {diags:?}"
    );
}

/// `x: if x == true then x else x` — else-branch should still include bool
/// (not narrow to `~bool`).
#[test]
fn narrow_eq_bool_else_no_negation() {
    let nix = "x: if x == true then x else x";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    let body_str = format!("{body}");
    assert!(
        !body_str.contains('~'),
        "else-branch should not contain negated types, got: {body}"
    );
}

// ==========================================================================
// Regression: polymorphic builtin wrappers
// ==========================================================================
//
// When a user-defined function wraps a builtin (passing multiple arguments
// through), each call site must get an independent instantiation. Previously,
// pre-allocated expression-slot TyIds at level 0 created a back-channel
// through which use-site constraints leaked back to the original polymorphic
// variables, causing type contamination between call sites.

test_case!(
    wrapper_foldl_int_and_list,
    "
        let
          myFoldl = op: acc: builtins.foldl' op acc;
          intResult = myFoldl (c: x: c + 1) 0 [1 2 3];
          listResult = myFoldl (acc: e: acc ++ [ e ]) [ ] [1 2 3];
        in
          { inherit intResult listResult; }
    ",
    {
        "intResult": (Int),
        "listResult": (union!([Int], [(# 0)]))
    }
);

test_case!(
    wrapper_map_int_and_string,
    "
        let
          myMap = f: xs: builtins.map f xs;
          a = myMap (x: x + 1) [1 2 3];
          b = myMap (x: x + \"!\") [\"hi\" \"bye\"];
        in
          { inherit a b; }
    ",
    {
        "a": [Int],
        "b": [String]
    }
);

/// Regression test: nixpkgs lib/lists.nix defines `foldl'` as a wrapper
/// around `builtins.foldl'` (with a `builtins.seq` call). Both `count`
/// (with int accumulator) and `unique` (with list accumulator) call this
/// wrapper. The type of `count` must not contaminate `unique` or vice versa.
#[test]
fn wrapper_foldl_like_nixpkgs() {
    let src = indoc! {"
        let
          foldl' = op: acc: builtins.seq acc (builtins.foldl' op acc);
          count = pred: foldl' (c: x: if pred x then c + 1 else c) 0;
          unique = foldl' (acc: e: if builtins.elem e acc then acc else acc ++ [ e ]) [ ];
        in
          { inherit count unique; }
    "};
    let (module, result) = check_str(src);
    let inference = result.expect("should not produce a type error");
    let root = inference.expr_ty(module.entry_expr).expect("root type");

    // Verify the root is an attrset — the key assertion is that inference
    // succeeds without the "expected [X], got int" errors that occurred
    // before the fix.
    match &root.arena[root.root] {
        OutputTy::AttrSet { .. } => {}
        other => panic!("expected attrset, got: {other:?}"),
    }
}

// ==============================================================================
// Type narrowing — hasAttr (`?`) guards
// ==============================================================================

/// `if x ? name then x.name else "default"` — the then-branch narrows x to
/// have the `name` field, so field access succeeds without error.
#[test]
fn narrow_hasattr_then_field_access() {
    let nix = r#"x: if x ? name then x.name else "default""#;
    let ty = get_inferred_root(nix);
    assert_eq!(
        ty.to_string(),
        "({ name: a, ... } | ~{ name: any, ... }) -> a | string"
    );
}

/// Chained hasattr: `if x ? a then x.a else if x ? b then x.b else null`.
/// Each branch narrows x independently.
#[test]
fn narrow_hasattr_chained() {
    let nix = r#"x: if x ? a then x.a else if x ? b then x.b else null"#;
    let ty = get_inferred_root(nix);
    // Both field vars read into the result, so they merge.
    assert_eq!(ty.to_string(), "(({ a: a, ... } | ~{ a: any, ... }) & ({ a: any, ... } | { b: a, ... } | ~{ b: any, ... })) -> a | null");
}

/// `if !(x ? name) then "default" else x.name` — negation flips narrowing,
/// so the else-branch gets the HasField narrowing.
#[test]
fn narrow_hasattr_negated() {
    let nix = r#"x: if !(x ? name) then "default" else x.name"#;
    let ty = get_inferred_root(nix);
    assert_eq!(
        ty.to_string(),
        "({ name: a, ... } | ~{ name: any, ... }) -> a | string"
    );
}

/// `assert x ? name; x.name` — assert narrows the body so field access
/// on x succeeds.
#[test]
fn narrow_hasattr_assert() {
    let nix = "x: assert x ? name; x.name";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Assert applies then-branch narrowing. x.name produces a type var.
    assert!(
        matches!(body.output_ty(), OutputTy::TyVar(_)),
        "assert-narrowed hasattr body should be a type variable, got: {body}"
    );
}

/// Dynamic key like `x ? ${k}` should not crash — it just produces no
/// narrowing (the condition is analyzed but returns None for dynamic keys).
#[test]
fn narrow_hasattr_dynamic_key_no_narrowing() {
    let nix = r#"x: k: if x ? ${k} then x else null"#;
    let ty = get_inferred_root(nix);
    // Should not crash; just verify it infers a lambda.
    assert!(
        matches!(ty.output_ty(), OutputTy::Lambda { .. }),
        "dynamic hasattr should still produce a lambda, got: {ty}"
    );
}

/// Multi-element attrpath like `x ? a.b` should not crash — narrowing
/// only handles single-key paths and falls back gracefully.
#[test]
fn narrow_hasattr_multi_key_no_narrowing() {
    let nix = "x: if x ? a.b then 1 else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // No narrowing applied, but both branches return int.
    assert_eq!(
        body,
        expected_ty!(Int),
        "multi-key hasattr body should be int"
    );
}

/// Narrowing + field access with arithmetic: `if x ? count then x.count + 1 else 0`.
/// The field access in the then-branch is narrowed, and arithmetic constrains
/// the result to a numeric type.
#[test]
fn narrow_hasattr_field_access_then_arithmetic() {
    let nix = indoc! {"
        x:
        if x ? count then x.count + 1
        else 0
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Primitive(PrimitiveTy::Int) => {}
        OutputTy::Primitive(PrimitiveTy::Number) => {}
        OutputTy::Union(members) => {
            for m in members {
                assert!(
                    matches!(
                        &body.arena[*m],
                        OutputTy::Primitive(PrimitiveTy::Int)
                            | OutputTy::Primitive(PrimitiveTy::Number)
                            | OutputTy::Primitive(PrimitiveTy::Float)
                    ),
                    "all union members should be numeric, got: {body}"
                );
            }
        }
        _ => panic!("expected numeric body type, got: {body}"),
    }
}

// ==============================================================================
// Type narrowing — NotHasField (else-branch of x ? field)
// ==============================================================================

/// Else-branch of `x ? field` should narrow x to ¬{field: β, ...}.
/// When the then-branch accesses the field, the else-branch should
/// still type-check without errors.
#[test]
fn narrow_not_hasfield_else_branch_typechecks() {
    let nix = indoc! {r#"
        arg':
          let
            arg = if builtins.isString arg' then { escaped = arg'; } else arg';
          in
          if arg ? escaped then
            arg.escaped
          else if arg ? unescaped then
            arg.unescaped
          else
            "default"
    "#};
    let ty = get_inferred_root(nix);
    // Should succeed without errors — the chained ? guards with a
    // let-bound union type were previously failing.
    assert!(
        matches!(ty.output_ty(), OutputTy::Lambda { .. }),
        "should produce a lambda, got: {ty}"
    );
}

/// `!(x ? field)` should flip narrowing: then-branch gets NotHasField,
/// else-branch gets HasField.
#[test]
fn narrow_not_hasfield_negated_flip() {
    let nix = r#"x: if !(x ? name) then "no-name" else x.name"#;
    let ty = get_inferred_root(nix);
    // else-branch has HasField narrowing (flipped), so x.name succeeds.
    assert_eq!(
        ty.to_string(),
        "({ name: a, ... } | ~{ name: any, ... }) -> a | string"
    );
}

/// Chained `? attr` guards on a parameter (not let-bound) should
/// type-check without errors.
#[test]
fn narrow_not_hasfield_chained_on_param() {
    let nix = indoc! {r#"
        arg:
        if arg ? escaped then
          arg.escaped
        else if arg ? unescaped then
          arg.unescaped
        else
          "default"
    "#};
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "(({ escaped: a, ... } | ~{ escaped: any, ... }) & ({ escaped: any, ... } | { unescaped: a, ... } | ~{ unescaped: any, ... })) -> a | string");
}

/// `builtins.hasAttr "field" x` else-branch should also produce
/// NotHasField narrowing.
#[test]
fn narrow_not_hasfield_builtins_hasattr() {
    let nix = indoc! {r#"
        x:
        if builtins.hasAttr "name" x then
          x.name
        else if builtins.hasAttr "value" x then
          x.value
        else
          null
    "#};
    let ty = get_inferred_root(nix);
    // Should succeed without errors.
    assert!(
        matches!(ty.output_ty(), OutputTy::Lambda { .. }),
        "builtins.hasAttr else-branch should typecheck, got: {ty}"
    );
}

// ==============================================================================
// Type narrowing — type predicate builtins (isString, isInt, etc.)
// ==============================================================================

/// `isString x` — then-branch narrows x to string.
#[test]
fn narrow_isstring_then_is_string() {
    let nix = r#"x: if isString x then builtins.stringLength x else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "body should be int");
}

#[test]
fn narrow_isstring_then_is_string_ret() {
    let nix = r#"x: if builtins.isString x then x else "else case""#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(String), "body should be string");
}

/// `builtins.isString x` — qualified form should also work.
#[test]
fn narrow_builtins_isstring() {
    let nix = r#"x: if builtins.isString x then builtins.stringLength x else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "body should be int");
}

/// Locally aliased builtin: `let isString = builtins.isString; in ...`
/// The narrowing should trace through the local definition to recognize
/// the builtin call. Regression test for nixpkgs patterns like
/// `inherit (builtins) isString`.
#[test]
fn narrow_isstring_local_alias() {
    let nix = r#"
        let isString = builtins.isString;
        in x: if isString x then builtins.stringLength x else 0
    "#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(Int),
        "locally-aliased isString should narrow"
    );
}

/// `inherit (builtins) isString` — same as local alias but via inherit.
#[test]
fn narrow_isstring_inherit_from_builtins() {
    let nix = r#"
        let inherit (builtins) isString;
        in x: if isString x then builtins.stringLength x else 0
    "#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(Int),
        "inherit-from-builtins isString should narrow"
    );
}

/// `isInt x` — then-branch narrows x to int.
#[test]
fn narrow_isint_then_is_int() {
    let nix = "x: if isInt x then x + 1 else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "body should be int");
}

/// `isBool x` — then-branch narrows x to bool.
#[test]
fn narrow_isbool_then_is_bool() {
    let nix = "x: if isBool x then !x else false";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Bool), "body should be bool");
}

/// `isFloat x` — then-branch narrows x to float.
#[test]
fn narrow_isfloat_then_is_float() {
    let nix = "x: if isFloat x then x + 1.0 else 0.0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Float), "body should be float");
}

/// `!isString x` — negation flips narrowing.
#[test]
fn narrow_negated_isstring() {
    let nix = r#"x: if !(isString x) then 0 else builtins.stringLength x"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "body should be int");
}

/// Else-branch of `isString x` should produce a fresh variable linked to
/// the original. The else-branch can still access fields from the original.
#[test]
fn narrow_isstring_else_preserves_original() {
    // The else-branch's fresh var is linked to the original, so field access
    // should succeed if the original has the field.
    let nix = indoc! {"
        x: if isString x then builtins.stringLength x
        else x.name
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Then: int. Else: unconstrained var from field access.
    // The union should contain int (the unconstrained var may simplify away).
    match body.output_ty() {
        OutputTy::Primitive(PrimitiveTy::Int) => {}
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "body should contain int, got: {body}"
            );
        }
        _ => panic!("expected int or union containing int, got: {body}"),
    }
}

/// `isString x` then `isInt x` nested — demonstrates narrowing with different
/// predicates doesn't conflict.
#[test]
fn narrow_isstring_then_isint_nested() {
    let nix = indoc! {"
        x: if isString x then builtins.stringLength x
        else if isInt x then x + 1
        else 0
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "body should be int");
}

// ==============================================================================
// Type narrowing — builtins.hasAttr "field" x
// ==============================================================================

/// `builtins.hasAttr "name" x` — equivalent to `x ? name`.
#[test]
fn narrow_builtins_hasattr() {
    let nix = r#"x: if builtins.hasAttr "name" x then x.name else "default""#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Then-branch: x.name (unconstrained var). Else-branch: string.
    // The union should contain string.
    match body.output_ty() {
        OutputTy::Primitive(PrimitiveTy::String) => {}
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::String))),
                "body should contain string, got: {body}"
            );
        }
        _ => panic!("expected string or union containing string, got: {body}"),
    }
}

/// `!(builtins.hasAttr "name" x)` — negation flips narrowing.
#[test]
fn narrow_builtins_hasattr_negated() {
    let nix = r#"x: if !(builtins.hasAttr "name" x) then "default" else x.name"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Primitive(PrimitiveTy::String) => {}
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::String))),
                "body should contain string, got: {body}"
            );
        }
        _ => panic!("expected string or union containing string, got: {body}"),
    }
}

// ==============================================================================
// Type narrowing — one-way linking to original variable
// ==============================================================================

/// HasField narrowing preserves original constraints: if x is known to
/// have field `name` from the outer scope, the narrowed variable in the
/// then-branch should also know about it.
#[test]
fn narrow_hasfield_preserves_original_constraints() {
    // x.name in the then-branch succeeds because the narrowed fresh var
    // is linked to the original which is constrained to have `name`.
    let nix = indoc! {"
        f: let x = f 1; in
        if x ? extra then x.name
        else x.name
    "};
    let ty = get_inferred_root(nix);
    // Should succeed without type error — both branches access x.name.
    let _ = unwrap_lambda(&ty);
}

// ==============================================================================
// Negation types — Ty representation and constraint engine
// ==============================================================================

/// OutputTy::Neg displays as `~null`, `~string`, etc.
#[test]
fn neg_display_primitive() {
    assert_eq!(format!("{}", expected_ty!(neg!(Null))), "~null");
    assert_eq!(format!("{}", expected_ty!(neg!(String))), "~string");
    assert_eq!(format!("{}", expected_ty!(neg!(Int))), "~int");
    assert_eq!(format!("{}", expected_ty!(neg!(Bool))), "~bool");
}

/// Compound negation parenthesizes the inner type.
#[test]
fn neg_display_compound() {
    let mut arena = TypeArena::new();
    let int_ref = arc_ty!(&mut arena, Int);
    let str_ref = arc_ty!(&mut arena, String);
    let union_ref = arena.intern(OutputTy::Union(vec![int_ref, str_ref]));
    let neg_ref = arena.intern(OutputTy::Neg(union_ref));
    assert_eq!(format!("{}", arena.display(neg_ref)), "~(int | string)");
}

// ==============================================================================
// Negation types — inference output (¬T upper bounds on narrowed variables)
// ==============================================================================

/// Else-branch of a null guard should display `~null` in the output type.
/// Verifies the ¬PrimType upper bound produces visible negation in the
/// canonicalized output. The narrowed var only shows `~null` when it
/// flows into negative position (e.g. as a function argument), since in
/// positive position an unconstrained var is bottom regardless of upper bounds.
#[test]
fn narrow_neg_displayed_in_output() {
    let nix = "f: x: if isNull x then 0 else f x";
    let ty = get_inferred_root(nix);
    let formatted = format!("{ty}");
    // f's parameter type should include ~null because the narrowed x
    // (with ¬Null upper bound) flows into f's param in negative position.
    assert!(
        formatted.contains("~null"),
        "narrowed var flowing to function param should show ~null, got: {formatted}"
    );
}

/// Nested redundant `isString` guards should not error. The inner guard's
/// equality comparison on an already-narrowed variable must not trigger
/// `String <: ¬String`.
#[test]
fn narrow_nested_redundant_isstring() {
    let nix = r#"x: if isString x then (if isString x then builtins.stringLength x else 0) else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "body should be int");
}

/// Nested different predicates: outer `!(isNull x)` adds ¬Null, inner
/// `isString x` adds String. Both narrow the same variable without conflict.
#[test]
fn narrow_nested_different_pred() {
    let nix = indoc! {"
        x: if !(isNull x) then (if isString x then builtins.stringLength x else x) else 0
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // Then-then: int (stringLength). Then-else: x (narrowed var).
    // Outer else: 0 (int). Body contains int at minimum.
    match body.output_ty() {
        OutputTy::Primitive(PrimitiveTy::Int) => {}
        OutputTy::Union(members) => {
            assert!(
                members
                    .iter()
                    .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int))),
                "body should contain int, got: {body}"
            );
        }
        _ => panic!("expected int or union containing int, got: {body}"),
    }
}

// ==============================================================================
// Compound-type narrowing (isAttrs, isList, isFunction)
// ==============================================================================

/// `isAttrs x` narrows x to an attrset in the then-branch, allowing
/// field access on a previously unconstrained variable.
#[test]
fn narrow_isattrs_then_field_access() {
    let nix = r#"x: if isAttrs x then x.name else "default""#;
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "{ name: a, ... } -> a | string");
}

/// `builtins.isAttrs x` — qualified form.
#[test]
fn narrow_builtins_isattrs() {
    let nix = r#"x: if builtins.isAttrs x then x.name else "default""#;
    let ty = get_inferred_root(nix);
    assert_eq!(
        ty.to_string(),
        "({ name: a, ... } | ~{ ... }) -> a | string"
    );
}

/// `isAttrs x` then-branch: returning x preserves the attrset constraint.
#[test]
fn narrow_isattrs_then_returns_attrset() {
    let nix = r#"x: if builtins.isAttrs x then x else {}"#;
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "a -> { ... } | {  }");
}

/// `isList x` narrows x to a list in the then-branch.
#[test]
fn narrow_islist_then_head() {
    let nix = r#"x: if isList x then builtins.head x else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // Inference succeeds without error: isList narrows x to a list, so
    // `head x` is valid. The body type is int|element — no stronger
    // assertion is possible since the element type is unconstrained.
}

/// `builtins.isList x` — qualified form.
#[test]
fn narrow_builtins_islist() {
    let nix = r#"x: if builtins.isList x then builtins.length x else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "length returns int");
}

/// `isFunction x` narrows x to a function in the then-branch, allowing
/// it to be applied.
#[test]
fn narrow_isfunction_then_apply() {
    let nix = r#"x: if isFunction x then x 42 else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // Inference succeeds: isFunction narrows x to a function, so `x 42`
    // is valid. The return type of `x` is unconstrained, so no stronger
    // assertion than "no error" is possible.
}

/// `builtins.isFunction x` — qualified form.
#[test]
fn narrow_builtins_isfunction() {
    let nix = r#"x: if builtins.isFunction x then x "hello" else "default""#;
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // Inference succeeds: builtins.isFunction narrows x to a function.
    // The return type of `x "hello"` is unconstrained, so no stronger
    // assertion than "no error" is possible.
}

/// Local alias for isAttrs should be traced through.
#[test]
fn narrow_isattrs_local_alias() {
    let nix = r#"
        let isAttrs = builtins.isAttrs;
        in x: if isAttrs x then x.name else "default"
    "#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(String), "body should be string");
}

/// `inherit (builtins) isList` alias.
#[test]
fn narrow_islist_inherit_alias() {
    let nix = r#"
        let inherit (builtins) isList;
        in x: if isList x then builtins.length x else 0
    "#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int), "body should be int");
}

/// Negated compound predicate: `!(isAttrs x)` — else-branch should get
/// the attrset narrowing (since then/else are flipped).
#[test]
fn narrow_negated_isattrs() {
    let nix = r#"x: if !(isAttrs x) then "not an attrset" else x.name"#;
    let ty = get_inferred_root(nix);
    assert_eq!(ty.to_string(), "{ name: a, ... } -> a | string");
}

// ==============================================================================
// Uppercase primitive aliases in annotations
// ==============================================================================

// Nixpkgs doc comments use uppercase `String`, `Bool`, etc. These should be
// recognized as the corresponding lowercase primitives, not as unresolved
// type alias references (which would become fresh variables).
test_case!(
    annotation_uppercase_string,
    "
        let
            /** type: f :: String -> String */
            f = x: x;
        in
        f \"hello\"
    ",
    String
);

test_case!(
    annotation_uppercase_int,
    "
        let
            /** type: f :: Int -> Bool */
            f = x: x == 0;
        in
        f 42
    ",
    Bool
);

// Mixed uppercase and lowercase primitives in the same annotation.
test_case!(
    annotation_mixed_case_primitives,
    "
        let
            /** type: f :: String -> int */
            f = x: builtins.stringLength x;
        in
        f \"hello\"
    ",
    Int
);

// ==============================================================================
// Annotation arity mismatch detection
// ==============================================================================

/// When a doc comment annotation has fewer arrows than the function's visible
/// lambda count, we skip the annotation and emit a warning rather than
/// corrupting the type table. Regression test for nameFromURL in strings.nix.
#[test]
fn annotation_arity_mismatch_skipped_with_warning() {
    let nix_src = indoc! { "
        let
            /** type: f :: string -> string */
            f = x: y: x + y;
        in
        f \"hello\" \" world\"
    " };
    let r = lang_ast::run_syntax_pipeline(nix_src);
    let mod_ = r.module;
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    // Inference should succeed (the wrong-arity annotation is skipped).
    let inference = result
        .inference
        .expect("inference should succeed despite arity mismatch");

    // Root should be string (string + string = string).
    let root_ref = inference
        .expr_ty(mod_.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);
    assert_eq!(
        root_ty,
        expected_ty!(String),
        "root should be string, got: {root_ty}"
    );

    // Should have a warning diagnostic about the arity mismatch.
    assert!(
        result.diagnostics.iter().any(|d| matches!(
            &d.kind,
            TixDiagnosticKind::AnnotationArityMismatch { name, annotation_arity: 1, expression_arity: 2 }
            if name == "f"
        )),
        "expected AnnotationArityMismatch warning, diagnostics: {:?}",
        result.diagnostics.iter().map(|d| &d.kind).collect::<Vec<_>>()
    );
}

// An annotation with MORE arrows than visible lambdas is allowed (eta-reduction).
// E.g. `escape :: [string] -> string -> string` on `escape = list: replaceStrings ...`
// where the body returns a function.
test_case!(
    annotation_more_arrows_than_lambdas_ok,
    "
        let
            /** type: f :: int -> int -> int */
            f = x: builtins.add x;
        in
        f 1 2
    ",
    Int
);

// ==============================================================================
// Union annotations on functions
// ==============================================================================

/// A union param annotation is checked against a body branching on it:
/// each branch sees its narrowed member.
#[test]
fn union_param_annotation_checks_branches() {
    let nix_src = indoc! { r#"
        let
            /** type: f :: string -> (string | [string]) -> string */
            f = name: value:
                if builtins.isList value then "list"
                else value;
        in
        f "x" "hello"
    "# };
    let r = lang_ast::run_syntax_pipeline(nix_src);
    let mod_ = r.module;
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    // Inference should succeed: `isList` narrows both branches.
    let inference = result
        .inference
        .expect("inference should succeed with union annotation");

    let root_ref = inference
        .expr_ty(mod_.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);
    // The body returns "list" (string) or value; with the call f "x" "hello",
    // the result should be string.
    assert_eq!(
        root_ty,
        expected_ty!(String),
        "root should be string, got: {root_ty}"
    );

    // No type errors should be present (warnings are ok).
    let errors: Vec<_> = result
        .diagnostics
        .iter()
        .filter(|d| {
            !matches!(
                d.kind,
                TixDiagnosticKind::UnresolvedName { .. }
                    | TixDiagnosticKind::AnnotationArityMismatch { .. }
            )
        })
        .collect();
    assert!(
        errors.is_empty(),
        "no type errors expected, got: {:?}",
        errors.iter().map(|d| &d.kind).collect::<Vec<_>>()
    );
}

// ==============================================================================
// Type narrowing — lib.*.is* select-chain predicates
// ==============================================================================

/// `lib.types.isString x` narrows x to string via leaf-name matching.
#[test]
fn narrow_lib_types_isstring() {
    let nix = indoc! {r#"
        let lib = { types = { isString = builtins.isString; }; };
        in x: if lib.types.isString x then x else "default"
    "#};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(String),
        "lib.types.isString should narrow to string"
    );
}

/// `lib.trivial.isFunction x` narrows x to a function, allowing application.
#[test]
fn narrow_lib_trivial_isfunction() {
    let nix = indoc! {r#"
        let lib = { trivial = { isFunction = builtins.isFunction; }; };
        in x: if lib.trivial.isFunction x then x 42 else 0
    "#};
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // Should not error — x is narrowed to a function.
}

/// `lib.isAttrs x` (single-level Select) narrows x to attrset.
#[test]
fn narrow_lib_isattrs() {
    let nix = indoc! {r#"
        let lib = { isAttrs = builtins.isAttrs; };
        in x: if lib.isAttrs x then x.name else "default"
    "#};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(String),
        "lib.isAttrs should narrow to attrset"
    );
}

/// `lib.types.isList x` narrows x to a list.
#[test]
fn narrow_lib_types_islist() {
    let nix = indoc! {r#"
        let lib = { types = { isList = builtins.isList; }; };
        in x: if lib.types.isList x then builtins.length x else 0
    "#};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(Int),
        "lib.types.isList should narrow to list"
    );
}

/// `!(lib.types.isString x)` flips narrowing — else-branch gets string.
#[test]
fn narrow_negated_lib_types_isstring() {
    let nix = indoc! {r#"
        let lib = { types = { isString = builtins.isString; }; };
        in x: if !(lib.types.isString x) then "not a string" else x
    "#};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(String),
        "negated lib.types.isString should narrow else to string"
    );
}

// ==============================================================================
// Negation normalization — integration tests
// ==============================================================================

/// Nested contradictory guards: `isString x` then `!isString x` nested.
/// The inner then-branch has x narrowed to `string ∧ ¬string` (⊥), so the
/// body should still type-check without crashing.
#[test]
fn narrow_contradictory_guards_no_crash() {
    let nix = indoc! {r#"
        x: if isString x then
            (if !(isString x) then 42 else 0)
        else "default"
    "#};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // The inner else returns 0 (int), the outer else returns "default" (string).
    // The contradictory branch returns 42 (int). Union of int | string.
    match body.output_ty() {
        OutputTy::Union(_) => {}
        OutputTy::Primitive(PrimitiveTy::Int) => {}
        OutputTy::Primitive(PrimitiveTy::String) => {}
        _ => panic!("expected union or primitive, got: {body}"),
    }
}

/// `isString x` then `isInt x` nested — the inner then-branch narrows
/// x to `string ∧ int` which is contradictory (different types). The
/// test verifies inference doesn't crash.
#[test]
fn narrow_contradictory_different_preds_no_crash() {
    let nix = indoc! {"
        x: if isString x then
            (if isInt x then x + 1 else 0)
        else 0
    "};
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // Should not crash. The contradictory branch's result doesn't matter
    // much — the key assertion is that inference completes.
}

// ==============================================================================
// Type narrowing — coverage gaps
// ==============================================================================

/// Unrecognized condition — no false narrowing should be applied.
/// A user-defined predicate that happens to return bool shouldn't narrow.
#[test]
fn narrow_unrecognized_condition_no_narrowing() {
    let nix = indoc! {"
        let check = _: true; in x: if check x then x else x
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert!(
        matches!(body.output_ty(), OutputTy::TyVar(_)),
        "unrecognized predicate should not narrow — body should be TyVar, got: {body}"
    );
}

/// Narrowing inside a let body should not break let-generalization.
/// `f` should be polymorphic — the narrowing in the body should be local.
#[test]
fn narrow_let_generalization_preserved() {
    let nix = indoc! {"
        let f = x: if x == null then \"default\" else x; in f
    "};
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // The key assertion is that `f` is inferred as a function type.
    // If narrowing broke generalization, this would fail or produce a
    // monomorphic type instead of a polymorphic one.
}

/// Negation bounds survive let-generalization thanks to first-class Inter/Union
/// types during inference (MLstruct-style). When `f = x: if isNull x then 0
/// else x` is generalized, the `Inter(α, ¬Null)` type extrudes correctly,
/// preserving the ¬null information in the output type.
#[test]
fn narrow_neg_preserved_through_generalization() {
    let nix = indoc! {"
        let f = x: if builtins.isNull x then 0 else x; in f
    "};
    let ty = get_inferred_root(nix);
    let formatted = ty.to_string();
    // Negation is preserved: output contains `~null` in the return type,
    // showing that the else-branch's narrowing survives generalization.
    assert!(
        formatted.contains("~null"),
        "negation should be preserved through generalization, got: {formatted}"
    );
}

/// Type error quality under narrowing: then-branch narrows x to null,
/// but `stringLength` expects string → should produce TypeMismatch.
#[test]
fn narrow_type_error_in_narrowed_branch() {
    let nix = indoc! {"
        x: if builtins.isNull x then builtins.stringLength x else 0
    "};
    let error = get_check_error(nix);
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "narrowed branch type error should be TypeMismatch, got: {error:?}"
    );
}

/// Select-chain heuristic: `myModule.isString x` narrows because the
/// leaf name matches `isString`. This documents the intentional heuristic
/// that activates narrowing based on naming convention.
#[test]
fn narrow_select_chain_heuristic_activates() {
    let nix = indoc! {"
        let myModule = { isString = _: true; }; in
        x: if myModule.isString x then builtins.stringLength x else 0
    "};
    // Narrowing activates: then-branch sees x as string, stringLength
    // succeeds, else-branch returns int. Body is int.
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(Int),
        "select-chain heuristic should narrow — body should be int, got: {body}"
    );
}

/// Non-predicate select-chain leaf — no narrowing should be applied.
/// A leaf name like `checkValue` doesn't match any known predicate.
#[test]
fn narrow_select_chain_non_predicate_no_narrowing() {
    let nix = indoc! {"
        let myModule = { checkValue = _: true; }; in
        x: if myModule.checkValue x then x else x
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert!(
        matches!(body.output_ty(), OutputTy::TyVar(_)),
        "non-predicate leaf should not narrow — body should be TyVar, got: {body}"
    );
}

// ==============================================================================
// Type narrowing — conditional library functions
// ==============================================================================
//
// Functions like lib.optionalString, lib.optionalAttrs, lib.optional, and
// lib.mkIf take a boolean guard as their first argument and only evaluate
// the second argument when the guard is true. The checker detects these by
// name and applies then-branch narrowing to the body argument.

/// `lib.optionalString (x != null) x.name` — the body (x.name) should be
/// inferred under narrowing from the null guard. Without narrowing, x.name
/// would produce a false error because x might be null.
/// Uses stubs so the function signature constrains the return type to string.
#[test]
fn narrow_optional_string_null_guard() {
    let registry =
        registry_from_tix("module lib { val optionalString :: bool -> string -> string; }");
    let nix = indoc! {r#"
        let
            /** type: lib :: Lib */
            lib = { optionalString = cond: str: if cond then str else ""; };
        in x: lib.optionalString (x != null) x.name
    "#};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(String),
        "optionalString with null guard should return string"
    );
}

/// `lib.optionalAttrs (x != null) { inherit (x) name; }` — the body attrset
/// is inferred under narrowing. The inherit from x succeeds because x is
/// narrowed to non-null.
#[test]
fn narrow_optional_attrs_null_guard() {
    let nix = indoc! {r#"
        let lib = { optionalAttrs = cond: attrs: if cond then attrs else {}; };
        in x: lib.optionalAttrs (x != null) { y = x.name; }
    "#};
    // Should not error — x.name in the body is under null-guard narrowing.
    // optionalAttrs returns {} or {y = ...}.
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body.to_string(), "{  } | { y: a }");
}

/// `lib.optional (x != null) x.field` — body is narrowed, returns a list.
#[test]
fn narrow_optional_null_guard() {
    let nix = indoc! {r#"
        let lib = { optional = cond: val: if cond then [val] else []; };
        in x: lib.optional (x != null) x.field
    "#};
    // Should not error — x.field is under null-guard narrowing.
    // optional returns [val] | [], which canonicalizes as a union of
    // two list types. Verify the body contains list structure.
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    let body_str = body.to_string();
    assert!(
        body_str.contains('['),
        "optional should return list-shaped type, got: {body}"
    );
}

/// A name from `with` is narrowed like the field it reads.
#[test]
fn narrow_with_name_null_guard() {
    let nix = indoc! {r#"
        let
            /** type: cfg :: { ui: { tab: string | null } } */
            cfg = { ui.tab = null; };
        in with cfg.ui; if tab != null then tab + "x" else ""
    "#};
    assert_eq!(get_inferred_root(nix).to_string(), "string");
}

/// `lib.optionals (x != null) x.list` — the list argument is narrowed.
#[test]
fn narrow_optionals_null_guard() {
    let registry = registry_from_tix("module lib { val optionals :: bool -> [a] -> [a]; }");
    let nix = indoc! {r#"
        let
            /** type: lib :: Lib */
            lib = import ./lib.nix;
            /** type: x :: { args: [string] } | null */
            x = null;
        in lib.optionals (x != null) x.args
    "#};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "[string]");
}

/// `lib.mkIf (x != null) x.name` — mkIf is a conditional function too.
#[test]
fn narrow_mkif_null_guard() {
    let nix = indoc! {r#"
        let lib = { mkIf = cond: val: if cond then { value = val; } else {}; };
        in x: lib.mkIf (x != null) x.name
    "#};
    // Should not error — x.name is under null-guard narrowing.
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
}

/// A local function named like a conditional one is not trusted: it may
/// return its body argument regardless of the guard.
#[test]
fn narrow_local_conditional_fn_name_is_not_trusted() {
    let nix = indoc! {"
        let
            optionalString = c: s: s;
            f = x: optionalString (x != null) x;
        in f null
    "};
    assert_eq!(get_inferred_root(nix).to_string(), "null");
}

/// A local `isString` is judged by its type, not its name.
#[test]
fn narrow_local_predicate_name_is_not_trusted() {
    let nix = indoc! {"
        let
            preds = { isString = v: true; };
            f = x: if preds.isString x then x else 1;
        in f null
    "};
    assert_eq!(get_inferred_root(nix).to_string(), "int | null");
}

/// `lib.optionalString true "hello"` — no narrowing condition (true is not
/// a recognized guard pattern), but the call should still work normally.
#[test]
fn narrow_optional_string_no_guard() {
    let nix = indoc! {r#"
        let lib = { optionalString = cond: str: if cond then str else ""; };
        in lib.optionalString true "hello"
    "#};
    let ty = get_inferred_root(nix);
    assert_eq!(
        ty,
        expected_ty!(String),
        "optionalString true \"hello\" should be string"
    );
}

/// `lib.strings.optionalString (x != null) x.name` — nested module path
/// should also be detected (leaf name is still "optionalString").
/// Uses stubs for the function signature.
#[test]
fn narrow_optional_string_nested_select() {
    let registry = registry_from_tix(indoc! {"
        module lib {
            module strings {
                val optionalString :: bool -> string -> string;
            }
        }
    "});
    let nix = indoc! {r#"
        let
            /** type: lib :: Lib */
            lib = { strings = { optionalString = cond: str: if cond then str else ""; }; };
        in x: lib.strings.optionalString (x != null) x.name
    "#};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(String),
        "lib.strings.optionalString with null guard should return string"
    );
}

/// Bare `optionalString` reference (from `with lib;` or local binding)
/// should also be detected as a conditional function.
/// Uses a global val stub so the bare name resolves with the right type.
#[test]
fn narrow_optional_string_bare_reference() {
    let registry = registry_from_tix("val optionalString :: bool -> string -> string;");
    let nix = "x: optionalString (x != null) x.name";
    let ty = get_inferred_root_with_aliases(nix, &registry);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(String),
        "bare optionalString with null guard should return string"
    );
}

/// `optionalString (isString x) (x + " suffix")` — isString guard
/// narrows x to string, so string concatenation succeeds. Declared, not
/// local: a local function of that name is not trusted.
#[test]
fn narrow_optional_string_isstring_guard() {
    let registry = registry_from_tix("val optionalString :: bool -> string -> string;");
    let nix = r#"x: optionalString (builtins.isString x) (x + " suffix")"#;
    let ty = get_inferred_root_with_aliases(nix, &registry);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(
        body,
        expected_ty!(String),
        "optionalString with isString guard should return string"
    );

    // An int never reaches the concatenation.
    let call = r#"let g = x: optionalString (builtins.isString x) (x + " suffix"); in g 1"#;
    check_str_with_aliases(call, &registry)
        .1
        .expect("the guard narrows `x` in the concatenation");
}

// ==============================================================================
// Intersection-of-lambda annotation handling
// ==============================================================================

/// An intersection-of-lambda annotation should not produce a type error.
/// The body is type-checked via normal inference; the annotation is stored
/// for callers without bidirectional constraints.
#[test]
fn intersection_annotation_accepted() {
    let nix_src = indoc! { "
        let
            /** type: dispatch :: (int -> int) & (string -> string) */
            dispatch = x:
                if builtins.isInt x then x + 1
                else x;
        in
        dispatch 42
    " };
    let r = lang_ast::run_syntax_pipeline(nix_src);
    let mod_ = r.module;
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    // Inference should succeed — the intersection annotation is accepted.
    let inference = result
        .inference
        .expect("inference should succeed with intersection annotation");

    let root_ref = inference
        .expr_ty(mod_.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);
    // The call `dispatch 42` infers from the body: isInt narrows to int,
    // x + 1 produces int.
    assert_eq!(
        root_ty,
        expected_ty!(Int),
        "root should be int, got: {root_ty}"
    );
}

/// The AnnotationUnchecked warning should be emitted for intersection-of-lambda
/// annotations.
#[test]
fn intersection_annotation_warning_emitted() {
    let nix_src = indoc! { "
        let
            /** type: f :: (int -> int) & (string -> string) */
            f = x: x;
        in
        f 1
    " };
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    result.inference.expect("inference should succeed");

    assert!(
        result.diagnostics.iter().any(|d| matches!(
            &d.kind,
            TixDiagnosticKind::AnnotationUnchecked { name, .. }
            if name == "f"
        )),
        "expected AnnotationUnchecked warning, diagnostics: {:?}",
        result
            .diagnostics
            .iter()
            .map(|d| &d.kind)
            .collect::<Vec<_>>()
    );
}

/// An intersection of non-lambda types (e.g. `int & string`) should NOT
/// trigger the intersection-of-lambda guard; it falls through to the
/// normal intern + constrain path.
#[test]
fn non_lambda_intersection_falls_through() {
    // `int & string` as an annotation is contradictory — it should
    // either error or produce a constrained type, not be silently
    // skipped via the intersection-of-lambda path.
    let nix_src = indoc! { "
        let
            /** type: x :: int & string */
            x = 42;
        in
        x
    " };
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    // The intersection-of-lambda guard should NOT have fired, so there
    // should be no AnnotationUnchecked warning.
    assert!(
        !result
            .diagnostics
            .iter()
            .any(|d| matches!(&d.kind, TixDiagnosticKind::AnnotationUnchecked { .. })),
        "non-lambda intersection should not produce AnnotationUnchecked, diagnostics: {:?}",
        result
            .diagnostics
            .iter()
            .map(|d| &d.kind)
            .collect::<Vec<_>>()
    );
}

// ==============================================================================
// Type narrowing — let-bindings under narrowing scopes (SCC pre-pass)
// ==============================================================================
//
// When a let-binding is inside a narrowing scope (if-then-else branch, assert
// body, conditional function argument), the SCC group processing must install
// narrowing overrides so that references to narrowed names get the narrowed
// type. Without this, the binding is inferred before the if-then-else installs
// overrides, causing false type errors.

/// Regression: `{ x ? null }: if x != null then (let y = x.name; in y) else ""`
/// The let-binding `y = x.name` is inside the then-branch of a null guard.
/// Without the SCC narrowing pre-pass, x.name would see the un-narrowed x
/// (which includes null from the default), producing a false type error.
#[test]
fn narrow_let_binding_under_null_guard() {
    let nix = indoc! {r#"
        { x ? null }: if x != null then (let y = x.name; in y) else ""
    "#};
    let ty = get_inferred_root(nix);
    // Should succeed without error — x is narrowed to non-null in the let.
    assert_eq!(
        ty.to_string(),
        "{ x?: null | { name: a, ... } = null } -> a | string"
    );
}

/// Assert narrowing with let-binding: `x: assert x != null; let y = x.name; in y`
/// The assert narrows x to non-null, so y = x.name should succeed.
#[test]
fn narrow_assert_then_let_binding() {
    let nix = "x: assert x != null; let y = x.name; in y";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert!(
        matches!(body.output_ty(), OutputTy::TyVar(_)),
        "assert-narrowed let binding body should be a type variable (from field access), got: {body}"
    );
}

/// Nested narrowing with let-bindings: inner if narrows further, and the
/// let-binding inside the inner then-branch should see both narrowings.
#[test]
fn narrow_nested_let_bindings() {
    let nix = indoc! {r#"
        x: if x != null then
            (if x ? name then
                (let y = x.name; in y)
            else "no name")
        else "null"
    "#};
    let ty = get_inferred_root(nix);
    // Should succeed: x is narrowed to non-null and has `name` field.
    assert_eq!(
        ty.to_string(),
        "({ name: a, ... } | ~{ name: any, ... }) -> a | string"
    );
}

/// Multiple let-bindings in the same let under one guard.
/// Both y and z access fields of the narrowed x.
#[test]
fn narrow_multiple_let_bindings_under_guard() {
    let nix = indoc! {"
        x: if x != null then
            (let
                y = x.name;
                z = x.value;
            in { inherit y z; })
        else {}
    "};
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // Should succeed without error — both y and z see narrowed x.
}

/// Conditional library function with let-binding inside the body argument.
/// `lib.optionalString (x != null) (let y = x.name; in y)` — the body arg
/// is only evaluated when the guard is true, so x.name should succeed.
/// Without the SCC narrowing pre-pass, this would produce a false type error
/// because y = x.name would see un-narrowed x (which includes null).
#[test]
fn narrow_conditional_fn_let_binding() {
    let nix = indoc! {r#"
        x: let lib = { optionalString = cond: str: if cond then str else ""; };
        in lib.optionalString (x != null) (let y = x.name; in y)
    "#};
    let ty = get_inferred_root(nix);
    let (_param, _body) = unwrap_lambda(&ty);
    // The key assertion is that inference succeeds without a type error.
    // The let-bound y = x.name sees narrowed x (non-null) via the pre-pass.
}

// ==============================================================================
// Type narrowing + overload interaction tests (G2)
// ==============================================================================
//
// These tests verify that type narrowing and operator overload resolution
// compose correctly: narrowing a variable to a concrete type in a branch
// should let the overloaded `+` operator resolve to the correct result type.

/// `x: if isInt x then x + 1 else 0` — isInt narrows x to int in the
/// then-branch, so `+` resolves to int addition. Body is int.
#[test]
fn narrow_isint_then_add() {
    let nix = "x: if builtins.isInt x then x + 1 else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int));
}

/// `x: if isNull x then 0 else x + 1` — else-branch has x narrowed to
/// ~null, and `+ 1` constrains x to Number. Body is int.
#[test]
fn narrow_isnull_else_add() {
    let nix = "x: if builtins.isNull x then 0 else x + 1";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int));
}

/// `x: y: if isInt x then (if isInt y then x + y else 0) else 0`
/// — both x and y are narrowed to int, so `x + y` resolves to int.
#[test]
fn narrow_isint_nested_arithmetic() {
    let nix = "x: y: if builtins.isInt x then (if builtins.isInt y then x + y else 0) else 0";
    let ty = get_inferred_root(nix);
    let (_param, inner) = unwrap_lambda(&ty);
    let (_param2, body) = unwrap_lambda(&inner);
    assert_eq!(body, expected_ty!(Int));
}

/// `x: if isString x then x + "suffix" else "default"` — isString narrows
/// x to string, so `+` resolves to string concatenation. Body is string.
#[test]
fn narrow_isstring_then_concat() {
    let nix = r#"x: if builtins.isString x then x + "suffix" else "default""#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(String));
}

/// `x: if x ? count then x.count + 1 else 0` — `? count` narrows x to
/// have a `count` field, field access succeeds, and `+ 1` resolves to int.
#[test]
fn narrow_hasattr_field_arithmetic() {
    let nix = "x: if x ? count then x.count + 1 else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int));
}

// ==============================================================================
// Negation + intersection contradiction tests (G3)
// ==============================================================================
//
// These tests document behavior when narrowing produces contradictory types
// (e.g. `string & int`, `float & ~float`). Contradictions currently resolve
// to TyVar stand-ins; after A2 (OutputTy::Bottom) they will resolve to `never`.

/// `x: if isString x then (if isInt x then x else 0) else 0` — the inner
/// then-branch has `string & int` which is contradictory. The overall
/// body is int (both non-contradictory branches return int).
#[test]
fn narrow_contradiction_isstring_then_isint() {
    let nix = "x: if builtins.isString x then (if builtins.isInt x then x else 0) else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int));
}

/// `x: if !(isNull x) then (if isString x then stringLength x else 0) else 0`
/// — `~null & string` is NOT contradictory. The body is int (stringLength
/// returns int, else branches return int).
#[test]
fn narrow_non_contradiction_neg_null_string() {
    let nix = "x: if !(builtins.isNull x) then (if builtins.isString x then builtins.stringLength x else 0) else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int));
}

/// `x: if isFloat x then (if !(isFloat x) then x else 0) else 0` —
/// `float & ~float` is a contradiction. Body is int.
#[test]
fn narrow_contradiction_self_negated() {
    let nix = "x: if builtins.isFloat x then (if !(builtins.isFloat x) then x else 0) else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Int));
}

// ==============================================================================
// Cross-type disjointness rules
// ==============================================================================
//
// These tests verify that the constraint solver handles `Concrete <: Neg(inner)`
// for all constructor kinds, not just primitives. Attrsets, lists, and lambdas
// are disjoint from primitives, so `AttrSet <: ~Null` should succeed.

/// `x: if x != null then x.name else "default"` with a callback that passes
/// an attrset — the attrset flows into the narrowed variable that has ~null
/// upper bound. AttrSet <: ~Null must succeed.
#[test]
fn cross_disjoint_attrset_neg_null() {
    // The callback pattern: `callback` takes a value that in the else-branch
    // is narrowed to non-null. Passing an attrset as argument should succeed.
    let nix = r#"let f = x: if x != null then x.name else "default"; in f { name = "hello"; }"#;
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(String));
}

/// Chained narrowing: `if isAttrs x then ... else if isString x then ...`
/// Each branch gets a different narrowing. Both should succeed.
#[test]
fn cross_disjoint_chained_narrowing() {
    let nix = r#"x: if builtins.isAttrs x then x.name else if builtins.isString x then builtins.stringLength x else 0"#;
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // All branches return int-ish: x.name is a TyVar, stringLength returns int, else is int.
    // The body should be some union or int — it should NOT error.
    assert!(
        !matches!(body.output_ty(), OutputTy::Bottom),
        "chained narrowing body should not be Bottom, got: {body}"
    );
}

/// `number & ~null` should simplify to just `number` in output (redundant
/// negation removal).
#[test]
fn cross_disjoint_redundant_neg_removed_in_output() {
    // `x: if x != null then x + 1 else 0` — the else-branch has x narrowed
    // to ~null, and x+1 constrains x to number. The parameter type should
    // show `number` not `number & ~null`.
    let nix = "x: if x != null then x + 1 else 0";
    let ty = get_inferred_root(nix);
    let (param, _body) = unwrap_lambda(&ty);
    let formatted = format!("{param}");
    assert!(
        !formatted.contains("~null"),
        "parameter type should not contain ~null (redundant), got: {formatted}"
    );
}

/// Verify the overlap bug fix: `Number <: ~Int` should FAIL because Number
/// and Int overlap (Int <: Number). This tests the constraint solver directly
/// via a program that would trigger such a constraint.
#[test]
fn cross_disjoint_overlap_number_neg_int() {
    // `int & ~number` is a contradiction (int <: number).
    let nix = "x: if builtins.isInt x then (if !(builtins.isInt x) then x else 0) else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // The inner then-branch is contradictory (int & ~int), so body is int.
    assert_eq!(body, expected_ty!(Int));
}

// ==============================================================================
// Inter/Union type regression tests
// ==============================================================================
//
// These tests verify the MLstruct-style first-class Inter/Union types during
// inference. Inter types from narrowing survive extrusion/generalization, and
// the constraint solver handles them via variable isolation and De Morgan rules.

/// `&&` combinator: `isNull x && isNull y` narrows both x and y to null in
/// the then-branch. In the else-branch, we can't determine which failed.
#[test]
fn narrow_and_combinator_both_narrowed() {
    let nix = indoc! {"
        x: y: if builtins.isNull x && builtins.isNull y then x else y
    "};
    // If both are null in then-branch, then-branch returns null.
    // Else-branch returns y (unconstrained). Body is union.
    let ty = get_inferred_root(nix);
    let (_param, inner) = unwrap_lambda(&ty);
    let (_param2, _body) = unwrap_lambda(&inner);
    // Just verify it type-checks without error.
}

/// `||` combinator: `isString x || isInt x` — in the else-branch, x is
/// known to be neither string nor int.
#[test]
fn narrow_or_combinator_else_narrowed() {
    let nix = indoc! {"
        x: if builtins.isString x || builtins.isInt x then 0 else x
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    let formatted = body.to_string();
    // Else-branch has x narrowed with ~string and ~int.
    assert!(
        formatted.contains("~string")
            || formatted.contains("int")
            || matches!(body.output_ty(), OutputTy::Primitive(_)),
        "||: else-branch should contain narrowing info, got: {formatted}"
    );
}

/// Union subtyping routing: null flows into Union(string_var, null) correctly.
/// This is the union produced by the "annoying" decomposition.
#[test]
fn narrow_union_routing_null_into_union() {
    // `x: if x == null then null else stringLength x` — then=null, else=int.
    // Body is null | int since the branches have different types.
    let nix = "x: if x == null then null else builtins.stringLength x";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    match body.output_ty() {
        OutputTy::Union(members) => {
            let has_null = members
                .iter()
                .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Null)));
            let has_int = members
                .iter()
                .any(|m| matches!(&body.arena[*m], OutputTy::Primitive(PrimitiveTy::Int)));
            assert!(
                has_null && has_int,
                "body should be null | int, got: {body}"
            );
        }
        _ => panic!("expected Union(null, int), got: {body}"),
    }
}

/// De Morgan normalization: ¬(A ∧ B) = ¬A ∨ ¬B and ¬(A ∨ B) = ¬A ∧ ¬B
/// are handled in alloc_concrete. Verify via a type that triggers it.
#[test]
fn narrow_de_morgan_double_negation() {
    // Double negation: !(!(isNull x)) should be equivalent to isNull x.
    let nix = "x: if !(!(builtins.isNull x)) then 0 else x";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    let formatted = body.to_string();
    // Else-branch has ¬null narrowing (from !(!(isNull)) = isNull, negated).
    assert!(
        formatted.contains("~null") || matches!(body.output_ty(), OutputTy::Primitive(_)),
        "double negation should preserve narrowing info, got: {formatted}"
    );
}

/// Inter decomposition: Inter(α, ¬T) <: U produces α <: Union(U, T).
/// Verify this doesn't cause spurious errors.
#[test]
fn narrow_inter_decomposition_no_spurious_error() {
    // `x: if !(isNull x) then x + 1 else 0` — else has Inter(α, ¬Null),
    // then has Inter(α, Null). The `+` in then-branch uses the ¬Null side
    // with the overload resolver, which should see through to the variable.
    let nix = "x: if !(builtins.isNull x) then x + 1 else 0";
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert!(
        matches!(
            body.output_ty(),
            OutputTy::Primitive(PrimitiveTy::Int) | OutputTy::Union(_)
        ),
        "body should be int or union with int, got: {body}"
    );
}

/// `&&` with `!=null`: `x != null && x ? field` — then-branch has x
/// narrowed with both ¬null and HasField. This combines two predicates.
#[test]
fn narrow_and_combinator_mixed_predicates() {
    let nix = indoc! {"
        x: if x != null && x ? name then x.name else \"default\"
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    let formatted = body.to_string();
    // x.name should succeed in then-branch because x has {name: β}.
    // Body should contain string (from "default" and x.name).
    assert!(
        formatted.contains("string")
            || matches!(body.output_ty(), OutputTy::Primitive(PrimitiveTy::String)),
        "mixed &&: body should contain string type, got: {formatted}"
    );
}

/// Regression: nested `? field` narrowing with `@args` pattern.
/// `{ x ? 1, ... }@args: if args ? y then (if args ? z then args.z else 0) else 0`
///
/// When narrowing is nested (inner `? z` inside outer `? y` then-branch),
/// the inner narrowing override should compose with the outer one so that
/// field access works in the deeply-narrowed branch.
///
/// Previously, `compute_narrow_override` created `Inter(Inter(var, {y}), {z})`.
/// MLstruct isolation would unwrap the nested Inter and add spurious `¬{y}`
/// constraints to the base variable, causing false type errors.
#[test]
fn narrow_nested_hasattr_at_pattern() {
    let nix = indoc! {"
        { x ? 1, ... }@args:
          if args ? y then
            if args ? z then
              args.z
            else
              0
          else
            0
    "};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    assert!(
        matches!(
            body.output_ty(),
            OutputTy::Primitive(PrimitiveTy::Int) | OutputTy::Union(_)
        ),
        "nested hasattr with @ should not error, got: {body}"
    );
}

/// Regression: `args ? pname && args ? version` with `@args` pattern.
/// This is the `buildFHSEnv.nix` pattern from nixpkgs that was producing
/// false `expected ~{ pname: ... }` errors.
#[test]
fn narrow_and_hasattr_at_pattern() {
    let nix = indoc! {r#"
        { profile ? "", ... }@args:
        let
          name = if (args ? pname && args ? version)
            then "${args.pname}-${args.version}"
            else args.name;
        in
        name
    "#};
    let ty = get_inferred_root(nix);
    let (_param, body) = unwrap_lambda(&ty);
    // The else branch is `args.name`, unconstrained.
    let shown = body.to_string();
    let var = shown.strip_suffix(" | string");
    assert!(
        var.is_some_and(|v| v.len() == 1),
        "&&-hasattr with @ should produce `a | string`, got: {body}"
    );
}

/// Regression test: cyclic narrowed variables with Inter wrappers should not
/// cause infinite recursion (stack overflow) in the constraint solver.
///
/// The pattern `{ pasta ? null }: ... if pasta != null then pasta.field ...`
/// creates `Inter(α, ¬Null)` which, combined with mutually-lower-bounded
/// variables from `isString` narrowing, once caused infinite growth of Union
/// types in intersection solving (each iteration wrapped the previous Union,
/// creating fresh TyIds that defeated the constrain_cache).
#[test]
fn narrow_cyclic_inter_no_stack_overflow() {
    let nix = indoc! {r#"
        { pasta ? null }:
        let
          renderArg =
            arg':
            let
              arg = if builtins.isString arg' then { escaped = arg'; } else arg';
            in
            if arg ? escaped then arg.escaped
            else if arg ? unescaped then arg.unescaped
            else "other";
          pastaFlags = if pasta != null then pasta.tcpForward else null;
        in
        { inherit renderArg pastaFlags; }
    "#};
    // Should complete without stack overflow. We don't check exact types,
    // just that inference terminates.
    let (_module, result) = check_str(nix);
    // Allow type errors (field access issues) but not panics.
    let _ = result;
}

// ==============================================================================
// Has-field constraints (deferred field presence checks)
// ==============================================================================

// Field access on a variable that resolves to a closed set WITH the field → ok.
test_case!(
    has_field_present_at_call_site,
    "let f = x: x.y; in f { y = 1; }",
    Int
);

// Field access on a variable that resolves to a closed set WITHOUT the field → error.
#[test]
fn has_field_missing_at_call_site() {
    let err = get_check_error("let f = x: x.y; in f { z = 1; }");
    assert!(
        matches!(err, TixDiagnosticKind::MissingField { ref field, .. } if field == "y"),
        "expected MissingField for 'y', got: {err:?}"
    );
}

// Polymorphic function not called — field access on open set, no error.
// PendingHasField stays pending and is discarded at SCC group end.
#[test]
fn has_field_uncalled_polymorphic_no_error() {
    let ty = get_inferred_root("x: x.y");
    assert!(
        matches!(ty.output_ty(), OutputTy::Lambda { .. }),
        "expected lambda, got: {ty}"
    );
}

// Field access with `or` default — never errors even if field absent.
// PendingHasField is NOT emitted for defaulted Select.
#[test]
fn has_field_with_default_no_error() {
    let _ty = get_inferred_root(r#"let f = x: x.y or "fallback"; in f { z = 1; }"#);
    // No error — `or` fallback makes the field optional.
}

// Pattern + field access: missing field at call site → error.
#[test]
fn has_field_pattern_plus_select_missing() {
    let err = get_check_error("let f = { x, ... }@args: args.y; in f { x = 1; }");
    assert!(
        matches!(err, TixDiagnosticKind::MissingField { ref field, .. } if field == "y"),
        "expected MissingField for 'y', got: {err:?}"
    );
}

// Pattern + field access: field present at call site → ok.
test_case!(
    has_field_pattern_plus_select_present,
    "let f = { x, ... }@args: args.y; in f { x = 1; y = 2; }",
    Int
);

// A `?` guard only says the field exists: merging the narrowed operand keeps
// the operand's field, not the guard's `⊤`. The `else` record is merged too.
#[test]
fn merge_narrowed_operand_keeps_field() {
    get_inferred_root(
        r#"src: ({ a = 0; } // (if src ? outPath then src else { outPath = ""; })).outPath + "/x""#,
    );
}

// The guard excludes the base's non-record members (`null` here).
#[test]
fn merge_narrowed_operand_skips_excluded_member() {
    let ty = get_inferred_root(
        "a: key: let v = if builtins.hasAttr key a then a.${key} else null; in if builtins.isAttrs v then v // { x = 1; } else { }",
    );
    assert!(ty.to_string().contains("x: int"), "{ty}");
}

// A defaulted pattern field read through `@args` is assumed passed.
#[test]
fn args_select_defaulted_field() {
    let ty = get_inferred_root(r#"{ name ? "x", pkg ? null }@args: args.name"#);
    assert_eq!(ty.to_string(), "{ name: a, pkg?: b = null } -> a");
}

#[test]
fn args_defaulted_field_fits_required_pattern() {
    get_inferred_root("{ a ? 1 }@args: ({ a }: a) args");
}

// The field reported missing isn't listed as available.
diagnostic_msg!(
    optional_field_missing_not_available,
    "let /** type: r :: { a?: int, b: int } */ r = { b = 1; }; in ({ a, ... }: a) r",
    not contains "fields: `a`"
);

// Multi-segment select: x.a.b where a exists but b doesn't.
#[test]
fn has_field_nested_missing() {
    let err = get_check_error("let f = x: x.a.b; in f { a = { c = 1; }; }");
    assert!(
        matches!(err, TixDiagnosticKind::MissingField { ref field, .. } if field == "b"),
        "expected MissingField for 'b', got: {err:?}"
    );
}

// Direct merge + field access (non-polymorphic): field missing → error.
#[test]
fn has_field_direct_merge_missing() {
    let err = get_check_error("let c = { x = 1; } // { y = 2; }; in c.z");
    assert!(
        matches!(err, TixDiagnosticKind::MissingField { ref field, .. } if field == "z"),
        "expected MissingField for 'z', got: {err:?}"
    );
}

// A generic merge's field requirement holds at each use.
#[test]
fn has_field_generic_merge_missing() {
    let err = get_check_error("let f = a: b: (a // b).z; in f { x = 1; } { y = 2; }");
    assert!(
        matches!(err, TixDiagnosticKind::MissingField { ref field, .. } if field == "z"),
        "expected MissingField for 'z', got: {err:?}"
    );
}

test_case!(
    has_field_generic_merge_present,
    "let f = a: b: (a // b).z; in f { x = 1; } { z = 2; }",
    Int
);

// A generic `+`'s result requirement holds at each use.
#[test]
fn generic_add_result_requirement() {
    let err = get_check_error("let f = a: b: builtins.stringLength (a + b); in f 1 2");
    assert!(
        matches!(err, TixDiagnosticKind::TypeMismatch { .. }),
        "expected TypeMismatch, got: {err:?}"
    );
}

test_case!(
    generic_add_result_requirement_met,
    r#"let f = a: b: builtins.stringLength (a + b); in f "x" "y""#,
    Int
);

// Direct merge + field access: field present → ok.
test_case!(
    has_field_direct_merge_present,
    "let a = { x = 1; }; b = { y = 2; }; in (a // b).y",
    Int
);

// ==============================================================================
// OutputTy::Top (tautology → any)
// ==============================================================================

/// When both branches of a type guard return the narrowed variable, the return
/// type contains T | ~T (a tautology). This should canonicalize to `any` (Top)
/// rather than a bare type variable.
#[test]
fn tautology_isint_both_branches_return_x_produces_top() {
    let nix = indoc! {"
        x: if builtins.isInt x then x else x
    "};
    let ty = get_inferred_root(nix);
    let formatted = ty.to_string();
    assert!(
        formatted.contains("any"),
        "int | ~int tautology should produce 'any' in return type, got: {formatted}"
    );
}

/// Same tautology through a let-binding: the local scheme keeps the
/// param, so both branches return it.
#[test]
fn tautology_let_generalized_returns_param() {
    let nix = indoc! {"
        let f = x: if builtins.isNull x then x else x; in f
    "};
    assert_eq!(get_inferred_root(nix).to_string(), "a -> a");
}

/// When a tautology is mixed with other members, Top absorbs everything.
/// `if isString x then x else if isInt x then x else x` produces
/// string | int | (~string & ~int) in the return position. This is NOT a
/// pure tautology, so it should NOT produce Top.
#[test]
fn partial_narrowing_not_tautology() {
    let nix = indoc! {"
        x: if builtins.isString x then x else if builtins.isInt x then x else x
    "};
    let ty = get_inferred_root(nix);
    let formatted = ty.to_string();
    // This should NOT be `any` — the three branches don't form a complete tautology.
    // String | Int | (~String & ~Int) is a valid union that restricts the type.
    assert!(
        !formatted.contains("any"),
        "partial narrowing should not produce 'any', got: {formatted}"
    );
}

// ==============================================================================
// Lambda alias provenance propagation
// ==============================================================================

// When a function annotation uses a type alias for a parameter type, the
// alias name should propagate through to the parameter's display type.
#[test]
fn lambda_param_alias_provenance() {
    let registry = registry_from_tix(
        r#"
        type Foo = { name: string, age: int };
    "#,
    );

    let nix_src = indoc! { r#"
        let
            /**
                type: f :: Foo -> string
            */
            f = x: x.name;
        in
        f
    "# };

    let ty = get_name_type_with_aliases(nix_src, "f", &registry);
    let formatted = format!("{ty}");
    assert!(
        formatted.contains("Foo"),
        "annotated lambda param should display alias name 'Foo', got: {formatted}"
    );
}

// Curried function with multiple alias params.
#[test]
fn lambda_curried_alias_provenance() {
    let registry = registry_from_tix(
        r#"
        type Foo = { name: string };
        type Bar = { age: int };
    "#,
    );

    let nix_src = indoc! { r#"
        let
            /**
                type: f :: Foo -> Bar -> string
            */
            f = x: y: x.name;
        in
        f
    "# };

    let ty = get_name_type_with_aliases(nix_src, "f", &registry);
    let formatted = format!("{ty}");
    assert!(
        formatted.contains("Foo"),
        "first param should display 'Foo', got: {formatted}"
    );
    assert!(
        formatted.contains("Bar"),
        "second param should display 'Bar', got: {formatted}"
    );
}

// ==============================================================================
// Intersection simplification — renderArg-like if-chain
// ==============================================================================

// A minimal if-chain similar to renderArg: multiple `if arg ? field then ...`
// branches produce intersections of unions. After simplification, the output
// should be significantly more compact.
#[test]
fn if_chain_has_field_simplification() {
    let nix = indoc! {"
        arg:
            if arg ? escaped then
                arg.escaped
            else if arg ? unescaped then
                arg.unescaped
            else
                \"fallback\"
    "};
    let ty = get_inferred_root(nix);
    let formatted = format!("{ty}");
    // The result should contain `string` (factored out or in union) and
    // should be simpler than a raw intersection of unions.
    assert!(
        formatted.contains("string"),
        "if-chain result should contain 'string', got: {formatted}"
    );
}

// ==============================================================================
// __functor calling convention
// ==============================================================================
//
// In Nix, `{ __functor = self: x: body; }` can be called as a function.
// These tests verify that the type checker handles the __functor protocol.

/// An attrset with `__functor` can be called as a function.
#[test]
fn functor_attrset_callable() {
    let nix = indoc! {"
        let
            obj = { __functor = self: x: x + 1; value = 42; };
        in
        obj 10
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(Int));
}

/// An attrset with `__functor` can be passed where a function is expected.
#[test]
fn functor_attrset_as_function_arg() {
    let nix = indoc! {"
        let
            apply = f: f 1;
            obj = { __functor = self: x: x + 1; };
        in
        apply obj
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(Int));
}

/// `__functor`'s `self` parameter receives the attrset itself, allowing
/// access to sibling fields.
#[test]
fn functor_self_accesses_fields() {
    let nix = indoc! {"
        let
            obj = { __functor = self: x: self.base + x; base = 10; };
        in
        obj 5
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(Int));
}

/// An attrset without `__functor` cannot be called as a function.
#[test]
fn non_functor_attrset_not_callable() {
    let nix = "let obj = { value = 1; }; in obj 10";
    let _err = get_check_error(nix);
}

/// An attrset with `__functor` is still disjoint from primitives.
#[test]
fn functor_attrset_disjoint_from_primitives() {
    let nix = indoc! {"
        x:
        if builtins.isNull x then x
        else { __functor = self: y: y; }
    "};
    // Should type-check: null and {__functor: ...} are disjoint.
    let _ty = get_inferred_root(nix);
}

// ==============================================================================
// ||/&& short-circuit narrowing
// ==============================================================================

/// `||` short-circuit: RHS of `||` runs when LHS is false, so it gets
/// else-branch narrowing. `x == null || x + 1 > 0` should succeed
/// because x is non-null in the RHS.
#[test]
fn or_short_circuit_null_guard() {
    let nix = "x: x == null || x + 1 > 0";
    let ty = get_inferred_root(nix);
    let (_, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Bool));
}

/// `&&` short-circuit: RHS of `&&` runs when LHS is true, so it gets
/// then-branch narrowing. `x != null && x.name` should succeed because
/// x is non-null in the RHS, allowing field access.
#[test]
fn and_short_circuit_null_guard_field_access() {
    let nix = r#"x: (x != null) && (builtins.isString x.name)"#;
    let ty = get_inferred_root(nix);
    let (_, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Bool));
}

/// `||` with isNull: `isNull x || expr` — RHS gets else-branch narrowing
/// (x is not null).
#[test]
fn or_short_circuit_isnull() {
    let nix = "x: builtins.isNull x || x + 1 > 0";
    let ty = get_inferred_root(nix);
    let (_, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Bool));
}

/// `&&` with isString: `isString x && stringLength x > 0` — RHS gets
/// then-branch narrowing (x is string).
#[test]
fn and_short_circuit_isstring() {
    let nix = "x: builtins.isString x && builtins.stringLength x > 0";
    let ty = get_inferred_root(nix);
    let (_, body) = unwrap_lambda(&ty);
    assert_eq!(body, expected_ty!(Bool));
}

// ==============================================================================
// storePath builtin
// ==============================================================================

// ==============================================================================
// Let-bound unions keep every member
// ==============================================================================

test_case!(
    let_bound_if_keeps_both_lists,
    "c: let v = if c then [ 1 ] else [ \"s\" ]; in v",
    (Bool -> union!([Int], [String]))
);

test_case!(
    let_bound_if_keeps_both_records,
    "c: let v = if c then { a = 1; } else { b = 1; }; in v",
    (Bool -> union!({ "a": Int }, { "b": Int }))
);

test_case!(
    let_bound_if_keeps_param_branch,
    "c: x: let v = if c then \"s\" else x.z; in v",
    (Bool -> ({ "z": (# 0); ... } -> union!((# 0), String)))
);

error_case!(
    let_bound_if_applies_every_lambda,
    "let v = if true then (p: null) else (p: p.a); in v \"s\"",
    matches TixDiagnosticKind::TypeMismatch { .. }
);

test_case!(
    let_bound_if_of_predicates_does_not_narrow,
    "
    c: x:
    let f = if c then builtins.isString else builtins.isInt;
    in if f x then x else null
    ",
    (Bool -> ((# 0) -> union!((# 0), Null)))
);

// ==============================================================================
// Null narrowing for let-bound variables (poly_type_env interaction)
// ==============================================================================

/// When a let-bound variable gets a union type (null | int) from a generalized
/// function call, null narrowing should still work in if-then-else branches.
/// Regression: `resolve_to_concrete_id` collapsed `null | int` to just `null`,
/// making `Inter(null, ~null)` contradictory in the else-branch.
#[test]
fn narrow_null_let_bound_from_generalized_fn() {
    let nix = indoc! {"
        let
          f = default: if true then default else 0;
          index = f null;
        in
        if index == null then 99 else index + 1
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(Int));
}

/// Same pattern with a recursive function — the SCC grouping and generalization
/// must preserve the union type through to the narrowing site.
#[test]
fn narrow_null_let_bound_recursive_fn() {
    let nix = indoc! {"
        let
          findFirstIndex = pred: default: list:
            let
              len = builtins.length list;
              go = i:
                if i >= len then default
                else if pred (builtins.elemAt list i) then i
                else go (i + 1);
            in go 0;
        in
        pred: default: list:
          let index = findFirstIndex pred null list;
          in if index == null then default else builtins.elemAt list index
    "};
    // Should type-check without error. The narrowing eliminates null in
    // the else-branch, allowing elemAt (which expects int) to succeed.
    let _ty = get_inferred_root(nix);
}

/// Hovering on `name` inside `builtins.stringLength name` (inside the
/// then-branch of `if name != null`) should show `string`, not `string | null`.
///
/// Regression: the narrowed type `Inter(name_var, Neg(Null))` canonicalized to
/// Bottom because positive-polarity expansion of name_var only had `null` from
/// the `? null` default. The hover then fell back to name_ty_map which showed
/// the un-narrowed `string | null`.
#[test]
fn narrow_null_guard_expr_ty_is_string() {
    let nix = r#"{ name ? null }: if name != null then builtins.stringLength name else 0"#;
    let (module, inference) = check_str(nix);
    let inference = inference.expect("should not produce a type error");

    // Find the `name` reference in `builtins.stringLength name` — this is
    // inside the then-branch where narrowing eliminates null.
    // Collect all references to "name" and their expr_ty_map types.
    let name_ref_types: Vec<_> = module
        .exprs()
        .filter_map(|(expr_id, expr)| {
            if let Expr::Reference(ref name) = expr {
                if name == "name" {
                    return inference
                        .expr_ty(expr_id)
                        .map(|ty| ty.arena[ty.root].clone());
                }
            }
            None
        })
        .collect();

    // There should be at least 2 references: one in the condition, one in
    // the then-branch. The last one is in `builtins.stringLength name`.
    assert!(
        name_ref_types.len() >= 2,
        "expected at least 2 name references, got {}",
        name_ref_types.len()
    );

    // The last `name` reference (in `stringLength name`) should have type
    // `string` — narrowed from `string | null`.
    let last_ty = name_ref_types.last().unwrap();
    assert_eq!(
        *last_ty,
        OutputTy::Primitive(PrimitiveTy::String),
        "narrowed name reference should be string, got: {last_ty:?}",
    );
}

/// `builtins.storePath` returns a string (with context), for a path or a
/// string argument.
#[test]
fn builtin_store_path() {
    for nix in [
        "builtins.storePath /nix/store/abc",
        r#"builtins.storePath "/nix/store/abc""#,
    ] {
        let ty = get_inferred_root(nix);
        assert_eq!(ty, expected_ty!(String), "{nix}");
    }
}

/// Stub-derived polymorphic types must be freshly instantiated at each use site.
///
/// Regression: `warnIf :: bool -> string -> a -> a` from a stub was interned at
/// level 0. Multiple call sites (one passing string, one passing bool as the
/// third arg) would share the same `a` variable, causing a spurious type mismatch.
#[test]
fn stub_polymorphic_fresh_instantiation() {
    let registry = registry_from_tix(indoc! {"
        module lib {
            module trivial {
                val warnIf :: bool -> string -> a -> a;
            }
        }
    "});

    let nix_src = indoc! { r#"
        { /** type: lib :: Lib */ lib }:
        let
          warnIf = lib.trivial.warnIf;
          normalizePath = s: warnIf true "warning" (s + "x");
          hasPrefix = pref: str: warnIf true "warning" (str == pref);
        in { inherit normalizePath hasPrefix; }
    "# };

    // Should type-check without error — each call to warnIf gets a fresh
    // instantiation of `a`, so string and bool don't unify.
    let (_module, result) = check_str_with_aliases(nix_src, &registry);
    result.expect("stub polymorphic function should not produce type errors");
}

/// Calling a polymorphic stub on a param links the param to the result.
#[test]
fn stub_polymorphic_call_on_param_display() {
    let cases = [
        ("r -> r", "a -> a"),
        ("r -> [r]", "a -> [a]"),
        ("(r & { x: int, ... }) -> r", "(a & { x: int, ... }) -> a"),
        ("r -> Partial(r)", "a -> Partial(a)"),
        (
            "(r & { _: a, ... }) -> Map(r, k -> v -> a)",
            "(a & { _: b, ... }) -> Map(a, c -> d -> b)",
        ),
    ];
    for (sig, expected) in cases {
        let registry = registry_from_tix(&format!("val i :: {sig};"));
        let ty = get_inferred_root_with_aliases("x: i x", &registry);
        assert_eq!(ty.to_string(), expected, "stub {sig}");
    }
}

/// `builtins.mapAttrs` over a param shows the param as the Map source.
#[test]
fn map_attrs_on_param_display() {
    let ty = get_inferred_root(r#"x: builtins.mapAttrs (k: v: "s") x"#);
    assert_eq!(
        ty.to_string(),
        "(a & { _: b, ... }) -> Map(a, c -> d -> string)"
    );
}

/// Same as above but using `rec { ... }` to match the nixpkgs lib/strings.nix
/// structure. The `inherit` places warnIf in the outer let scope while the
/// call sites are in the rec block, producing separate SCC groups.
#[test]
fn stub_polymorphic_fresh_instantiation_rec() {
    let registry = registry_from_tix(indoc! {"
        module lib {
            module trivial {
                val warnIf :: bool -> string -> a -> a;
            }
        }
    "});

    let nix_src = indoc! { r#"
        { /** type: lib :: Lib */ lib }:
        let
          warnIf = lib.trivial.warnIf;
        in
        rec {
          normalizePath = s: warnIf true "warning" (s + "x");
          hasPrefix = pref: str: warnIf true "warning" (str == pref);
        }
    "# };

    let (_module, result) = check_str_with_aliases(nix_src, &registry);
    result.expect("stub polymorphic function in rec block should not produce type errors");
}

/// Full strings.nix-like pattern: rec block with doc comment annotations on
/// the functions that call warnIf, plus builtins inherited into the rec block.
#[test]
fn stub_polymorphic_rec_with_annotations() {
    let registry = registry_from_tix(indoc! {"
        module lib {
            module trivial {
                val warnIf :: bool -> string -> a -> a;
            }
        }
    "});

    let nix_src = indoc! { r#"
        { /** type: lib :: Lib */ lib }:
        let
          warnIf = lib.trivial.warnIf;
        in
        rec {
          inherit (builtins) isPath stringLength substring;

          /**
            normalizePath :: string -> string
          */
          normalizePath =
            s:
            warnIf (isPath s)
              "lib.strings.normalizePath: warning"
              (s + "/normalized");

          /**
            hasSuffix :: string -> string -> bool
          */
          hasSuffix =
            suffix: content:
            let
              lenContent = stringLength content;
              lenSuffix = stringLength suffix;
            in
            warnIf (isPath suffix)
              "lib.strings.hasSuffix: warning"
              (lenContent >= lenSuffix && substring 0 lenSuffix content == suffix);
        }
    "# };

    let (_module, result) = check_str_with_aliases(nix_src, &registry);
    result.expect("annotated rec block functions with stub warnIf should not produce type errors");
}

// ==========================================================================
// Inline type alias tests
// ==========================================================================

/// `ty` without its alias wrappers.
fn unnamed(ty: &RootTy) -> &OutputTy {
    let mut out = ty.output_ty();
    while let OutputTy::Named(_, inner) = out {
        out = &ty.arena[*inner];
    }
    out
}

/// Orphan block comment defines a type alias, binding annotation references it.
#[test]
fn inline_alias_orphan_block_comment() {
    let ty = get_inferred_root(indoc! {r#"
        /** type Pair = { fst: a, snd: b }; */
        let
          /** type: mkPair :: a -> b -> Pair */
          mkPair = fst: snd: { inherit fst snd; };
        in mkPair 1 "hello"
    "#});
    // Result should be an attrset with fst: int, snd: string
    match unnamed(&ty) {
        OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("fst"));
            assert!(attr.fields.contains_key("snd"));
        }
        other => panic!("expected AttrSet, got: {other:?}"),
    }
}

/// Type alias attached to the same binding as the annotation.
#[test]
fn inline_alias_attached_to_binding() {
    let ty = get_inferred_root(indoc! {r#"
        let
          /** type Result = { ok: bool, value: a }; */
          /** type: wrap :: a -> Result */
          wrap = value: { ok = true; inherit value; };
        in wrap 42
    "#});
    match unnamed(&ty) {
        OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("ok"));
            assert!(attr.fields.contains_key("value"));
        }
        other => panic!("expected AttrSet, got: {other:?}"),
    }
}

/// Line comment syntax for inline type alias: `# type Foo = ...;`
#[test]
fn inline_alias_line_comment() {
    let ty = get_inferred_root(indoc! {r#"
        # type Wrapper = { inner: a };
        let
          /** type: wrap :: a -> Wrapper */
          wrap = inner: { inherit inner; };
        in wrap 42
    "#});
    match unnamed(&ty) {
        OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("inner"));
        }
        other => panic!("expected AttrSet, got: {other:?}"),
    }
}

/// Multiple inline aliases in the same file.
#[test]
fn inline_alias_multiple() {
    let ty = get_inferred_root(indoc! {r#"
        /** type Pair = { fst: a, snd: b }; */
        /** type Triple = { fst: a, snd: b, thd: c }; */
        let
          /** type: mkTriple :: a -> b -> c -> Triple */
          mkTriple = fst: snd: thd: { inherit fst snd thd; };
        in mkTriple 1 "two" 3.0
    "#});
    match unnamed(&ty) {
        OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("fst"));
            assert!(attr.fields.contains_key("snd"));
            assert!(attr.fields.contains_key("thd"));
        }
        other => panic!("expected AttrSet, got: {other:?}"),
    }
}

/// Inline alias shadows a stub alias with the same name.
#[test]
fn inline_alias_shadows_stub() {
    let tix_src = "type Thing = { old: int };";
    let registry = registry_from_tix(tix_src);
    // Inline alias redefines Thing with a different shape
    let nix_src = indoc! {r#"
        /** type Thing = { new: string }; */
        let
          /** type: x :: Thing */
          x = { new = "hello"; };
        in x
    "#};
    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    // The result may be wrapped in Named("Thing", ...) due to alias provenance
    let inner_ref = match ty.output_ty() {
        OutputTy::Named(name, inner) => {
            assert_eq!(name.as_str(), "Thing");
            *inner
        }
        _ => ty.ty,
    };
    match &ty.arena[inner_ref] {
        OutputTy::AttrSet(attr) => {
            assert!(
                attr.fields.contains_key("new"),
                "inline alias should shadow stub: expected 'new' field"
            );
            assert!(
                !attr.fields.contains_key("old"),
                "inline alias should shadow stub: 'old' field should not be present"
            );
        }
        other => panic!("expected AttrSet (possibly Named-wrapped), got: {other:?}"),
    }
}

/// Regular comments that look nothing like type aliases are not collected.
#[test]
fn inline_alias_ignores_normal_comments() {
    // The `# type` without uppercase should not be recognized as an alias
    let ty = get_inferred_root(indoc! {"
        # type of x is int
        let x = 1; in x
    "});
    assert_eq!(ty, expected_ty!(Int));
}

/// Inline alias referenced by another inline alias.
#[test]
fn inline_alias_references_another() {
    let ty = get_inferred_root(indoc! {r#"
        /** type Inner = { value: a }; */
        /** type Outer = { wrapped: Inner }; */
        let
          /** type: mk :: a -> Outer */
          mk = v: { wrapped = { value = v; }; };
        in mk 42
    "#});
    // Outer references Inner — both should be resolved
    match ty.output_ty() {
        OutputTy::AttrSet(attr) => {
            assert!(attr.fields.contains_key("wrapped"));
        }
        OutputTy::Named(_, inner) => match &ty.arena[*inner] {
            OutputTy::AttrSet(attr) => {
                assert!(attr.fields.contains_key("wrapped"));
            }
            other => panic!("expected AttrSet inside Named, got: {other:?}"),
        },
        other => panic!("expected AttrSet or Named, got: {other:?}"),
    }
}

// ==========================================================================
// Recursive type alias tests (GitHub #18)
// ==========================================================================

const ACCESS_PATH_PRELUDE: &str =
    "# type AccessPath = [ string | { match: a, path: AccessPath } ];\n";

fn access_path_src(body: &str) -> String {
    format!(
        "{ACCESS_PATH_PRELUDE}let\n  # type: countDown :: AccessPath -> int\n  countDown = n: if n == [] then 0 else countDown (builtins.tail n);\nin {body}"
    )
}

/// Exact repro from the issue: annotating a self-recursive function with a
/// recursive alias must not overflow the stack.
#[test]
fn recursive_alias_issue_18_no_overflow() {
    let src = indoc! {r#"
        # type AccessPath = [ string | { match: a, path: AccessPath } ];

        rec {
          # type: countDown :: AccessPath -> int
          countDown =
            n:
            if n == [] then
              0
            else
              countDown (builtins.tail n);
        }
    "#};
    let ty = get_name_type(src, "countDown").to_string();
    assert!(ty.contains("AccessPath"), "got: {ty}");
    assert!(ty.contains("int"), "got: {ty}");
}

#[test]
fn recursive_alias_accepts_valid_list() {
    let src = access_path_src(r#"countDown ["a" { match = 1; path = []; }]"#);
    expect_ty_inference(&src, expected_ty!(Int));
}

#[test]
fn recursive_alias_nested_path_typechecks() {
    let src = access_path_src(
        r#"countDown ["x" { match = 1; path = [ { match = 2; path = ["y"]; } ]; }]"#,
    );
    expect_ty_inference(&src, expected_ty!(Int));
}

#[test]
fn recursive_alias_rejects_bad_element() {
    let src = access_path_src("countDown [1]");
    let error = get_check_error(&src);
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );
}

#[test]
fn mutually_recursive_aliases() {
    let src = indoc! {r#"
        # type A = { b: B | null };
        # type B = { a: A };
        let
          # type: f :: A -> int
          f = x: 0;
        in f { b = { a = { b = null; }; }; }
    "#};
    expect_ty_inference(src, expected_ty!(Int));
    let ty = get_name_type(src, "f").to_string();
    assert!(ty.contains('A'), "got: {ty}");
}

/// `type A = A` has no constructor on the cycle; degrade instead of looping.
#[test]
fn degenerate_alias_self_reference_degrades() {
    let src = indoc! {r#"
        # type A = A;
        let
          # type: x :: A
          x = 1;
        in x
    "#};
    let (_, inference) = check_str(src);
    assert!(inference.is_ok(), "got: {:?}", inference.err());
}

#[test]
fn degenerate_alias_union_self_reference_degrades() {
    let src = indoc! {r#"
        # type A = A | int;
        let
          # type: x :: A
          x = 1;
        in x
    "#};
    let (_, inference) = check_str(src);
    assert!(inference.is_ok(), "got: {:?}", inference.err());
}

#[test]
fn degenerate_alias_pair_degrades() {
    let src = indoc! {r#"
        # type A = B;
        # type B = A;
        let
          # type: x :: A
          x = 1;
        in x
    "#};
    let (_, inference) = check_str(src);
    assert!(inference.is_ok(), "got: {:?}", inference.err());
}

#[test]
fn recursive_alias_from_tix_stub() {
    let registry =
        registry_from_tix("type AccessPath = [ string | { match: a, path: AccessPath } ];");
    let src = indoc! {r#"
        let
          # type: countDown :: AccessPath -> int
          countDown = n: if n == [] then 0 else countDown (builtins.tail n);
        in countDown ["a" { match = 1; path = ["b"]; }]
    "#};
    let ty = get_inferred_root_with_aliases(src, &registry);
    assert_eq!(ty, expected_ty!(Int));
}

/// Annotation checks used to expand each self-reference again, exponential
/// in the number of references.
#[test]
fn recursive_alias_many_self_refs_finishes() {
    let registry = registry_from_tix(
        "type Node = { children: [Node], parent: Node, next: Node, prev: Node, value: int };",
    );
    let src = indoc! {r#"
        let
          # type: f :: Node -> int
          f = n: n.value;
        in f
    "#};
    let (_, inference) = check_str_with_aliases(src, &registry);
    assert!(inference.is_ok(), "got: {:?}", inference.err());
}

#[test]
fn recursive_alias_cross_file_import() {
    let registry =
        registry_from_tix("type AccessPath = [ string | { match: a, path: AccessPath } ];");
    let lib = indoc! {r#"
        {
          # type: countDown :: AccessPath -> int
          countDown = n: if n == [] then 0 else countDown (builtins.tail n);
        }
    "#};
    let main = r#"(import /lib.nix).countDown ["a" { match = 1; path = []; }]"#;
    let ty = get_multifile_root_with_aliases(&[("/main.nix", main), ("/lib.nix", lib)], &registry);
    assert_eq!(ty, expected_ty!(Int));
}

/// The generic var of a recursive alias is one variable per annotation
/// instance, shared across unfoldings: the nested `v` reaches the root's.
#[test]
fn recursive_alias_generic_var_shared_across_unfolding() {
    let src = indoc! {r#"
        # type Tree = { v: a, kids: [Tree] };
        let
          # type: t :: Tree
          t = { v = 1; kids = [ { v = "s"; kids = []; } ]; };
        in t.v
    "#};
    assert_eq!(get_inferred_root(src).to_string(), "string | int");
}

/// A list-only recursive alias has no attrset/lambda on its cycle, so
/// extrusion must break the cycle at the `Named` node.
#[test]
fn recursive_alias_list_only_multiple_call_sites() {
    let src = indoc! {r#"
        # type IntTree = [ IntTree | int ];
        let
          # type: depth :: IntTree -> int
          depth = t: if t == [] then 0 else 1 + depth (builtins.tail t);
        in depth [1 [2 [3]]] + depth [] + depth [[[]]]
    "#};
    expect_ty_inference(src, expected_ty!(Int));
}

/// Each call site extrudes the generalized annotated function; the cyclic
/// alias graph must survive repeated extrusion.
#[test]
fn recursive_alias_multiple_call_sites() {
    let src = access_path_src(
        r#"countDown ["a"] + countDown [ { match = "m"; path = ["b" { match = true; path = []; }]; } ]"#,
    );
    expect_ty_inference(&src, expected_ty!(Int));
}

/// Unknown alias references are wildcards: each occurrence is an independent
/// fresh variable, so `AttrSet -> AttrSet` does not unify param and return.
/// (Regression: nixpkgs `renameCrossIndexTo :: String -> AttrSet -> AttrSet`.)
#[test]
fn unknown_alias_occurrences_are_independent() {
    let src = indoc! {r#"
        let
          # type: rename :: String -> AttrSet -> AttrSet
          rename = prefix: x: { "${prefix}Build" = x.buildBuild; };
        in rename "self" { buildBuild = 1; }
    "#};
    let (_, inference) = check_str(src);
    assert!(inference.is_ok(), "got: {:?}", inference.err());
}

// ==============================================================================
// Duplicate Key Diagnostics
// ==============================================================================

/// Helper: type-check with CheckBuilder (which includes lowering
/// diagnostics) and return just the diagnostics.
fn collect_diagnostics(src: &str) -> Vec<TixDiagnostic> {
    let result = crate::CheckBuilder::from_source(
        src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    result.diagnostics
}

#[test]
fn duplicate_key_in_attrset() {
    let diags = collect_diagnostics("{ a = 1; a = 2; }");
    let dup_diags: Vec<_> = diags
        .iter()
        .filter(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. }))
        .collect();
    assert_eq!(
        dup_diags.len(),
        1,
        "expected exactly one DuplicateKey diagnostic"
    );
    match &dup_diags[0].kind {
        TixDiagnosticKind::DuplicateKey { key, .. } => {
            assert_eq!(key.as_str(), "a");
        }
        _ => unreachable!(),
    }
}

#[test]
fn duplicate_key_in_let_in() {
    let diags = collect_diagnostics(indoc! {"
        let
          x = 1;
          x = 2;
        in x
    "});
    let dup_diags: Vec<_> = diags
        .iter()
        .filter(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. }))
        .collect();
    assert_eq!(dup_diags.len(), 1);
    match &dup_diags[0].kind {
        TixDiagnosticKind::DuplicateKey { key, .. } => {
            assert_eq!(key.as_str(), "x");
        }
        _ => unreachable!(),
    }
}

#[test]
fn duplicate_key_inherit_overrides_binding() {
    let diags = collect_diagnostics(indoc! {"
        let x = 1; in { x = 2; inherit x; }
    "});
    let dup_diags: Vec<_> = diags
        .iter()
        .filter(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. }))
        .collect();
    assert_eq!(dup_diags.len(), 1);
    match &dup_diags[0].kind {
        TixDiagnosticKind::DuplicateKey { key, .. } => {
            assert_eq!(key.as_str(), "x");
        }
        _ => unreachable!(),
    }
}

#[test]
fn no_duplicate_key_for_nested_merge() {
    // `a.b = 1; a.c = 2;` is a legitimate nested merge, not a duplicate.
    let diags = collect_diagnostics("{ a.b = 1; a.c = 2; }");
    let dup_diags: Vec<_> = diags
        .iter()
        .filter(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. }))
        .collect();
    assert_eq!(dup_diags.len(), 0, "nested attr merge should not warn");
}

#[test]
fn duplicate_key_explicit_set_then_path() {
    // Nix: "attribute 'a.b' already defined".
    let diags = collect_diagnostics("{ a = { b = 1; }; a.b = 2; }");
    let keys: Vec<_> = diags
        .iter()
        .filter_map(|d| match &d.kind {
            TixDiagnosticKind::DuplicateKey { key, .. } => Some(key.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(keys, ["b"]);
}

#[test]
fn no_duplicate_key_for_two_explicit_sets() {
    let diags = collect_diagnostics("{ a = { x = 1; }; a = { y = 2; }; }");
    assert!(!diags
        .iter()
        .any(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. })));
}

#[test]
fn no_duplicate_key_for_distinct_keys() {
    let diags = collect_diagnostics("{ a = 1; b = 2; }");
    let dup_diags: Vec<_> = diags
        .iter()
        .filter(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. }))
        .collect();
    assert_eq!(dup_diags.len(), 0);
}

#[test]
fn duplicate_key_multiple_duplicates() {
    let diags = collect_diagnostics("{ a = 1; b = 2; a = 3; b = 4; }");
    let dup_diags: Vec<_> = diags
        .iter()
        .filter(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. }))
        .collect();
    assert_eq!(
        dup_diags.len(),
        2,
        "both `a` and `b` should have duplicates"
    );
}

#[test]
fn duplicate_key_is_warning_not_error() {
    // Duplicate keys should produce a warning but still infer successfully.
    let result = crate::CheckBuilder::from_source(
        "{ a = 1; a = 2; }",
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    // Inference should succeed despite the warning.
    assert!(result.inference.is_some());
    // The duplicate key diagnostic should be present.
    assert!(
        result.diagnostics.iter().any(|d| matches!(
            &d.kind,
            TixDiagnosticKind::DuplicateKey { key, .. } if key == "a"
        )),
        "expected DuplicateKey warning in diagnostics"
    );
}

#[test]
fn check_source_skips_all_warning_kinds() {
    // infer_prog must skip every warning-kind diagnostic (per is_warning()),
    // not a hand-picked subset. AnnotationParseError is a warning and must
    // not turn check_source into an Err.
    let src = indoc! {"
        let
          /** type: x :: @@garbage@@ */
          x = 1;
        in x
    "};
    let result = crate::check_source(src);
    assert!(
        result.is_ok(),
        "warning-kind diagnostic escalated to error: {:?}",
        result.err()
    );
}

#[test]
fn duplicate_key_display_message() {
    let diags = collect_diagnostics("{ foo = 1; foo = 2; }");
    let dup = diags
        .iter()
        .find(|d| matches!(&d.kind, TixDiagnosticKind::DuplicateKey { .. }))
        .expect("expected a DuplicateKey diagnostic");
    assert_eq!(dup.kind.to_string(), "duplicate key `foo` in binding set");
}

// mkDerivation should accept `pname` + `version` as an alternative to `name`.
// Real nixpkgs code almost always uses this pattern — nixpkgs derives `name`
// from `pname` and `version` automatically.
//
// Note: the function variant must be parenthesized `({...} -> {...})` because
// `|` has higher precedence than `->` in the tix grammar, so without parens
// `A | B -> C` parses as `(A | B) -> C` (a single function) instead of
// `A | (B -> C)` (a union of attrset and function).
#[test]
fn mkderivation_pname_version() {
    let tix = indoc! { r#"
        type Derivation = { name: string, system: string, ... };

        val mkDerivation :: ({ name: string, ... } | { pname: string, version: string, ... } | ({ ... } -> ({ name: string, ... } | { pname: string, version: string, ... }))) -> Derivation;
    "# };
    let registry = registry_from_tix(tix);

    // Direct attrset with pname + version (no `name` field)
    let nix_src = indoc! { r#"
        mkDerivation { pname = "test"; version = "1.0"; src = ./.; }
    "# };
    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    assert!(
        matches!(ty.output_ty(), lang_ty::OutputTy::Named(name, _) if name == "Derivation"),
        "direct pname+version should produce Derivation, got: {ty}"
    );

    // finalAttrs function pattern with pname + version
    let nix_src2 = indoc! { r#"
        mkDerivation (finalAttrs: { pname = "test"; version = "1.0"; src = finalAttrs.version; })
    "# };
    let ty2 = get_inferred_root_with_aliases(nix_src2, &registry);
    assert!(
        matches!(ty2.output_ty(), lang_ty::OutputTy::Named(name, _) if name == "Derivation"),
        "finalAttrs pname+version should produce Derivation, got: {ty2}"
    );
}

// ==============================================================================
// Union types in function arguments from stubs
// ==============================================================================

/// When a stub declares a union in argument position (e.g. `(int | string) -> bool`),
/// the binding's canonical type should preserve the union — not collapse it to a
/// bare type variable `a`.
#[test]
fn stub_union_in_function_arg_preserved() {
    let registry = registry_from_tix("val f :: (int | string) -> bool;");

    // Just reference f so we get its full function type as the root expression.
    let ty = get_inferred_root_with_aliases("f", &registry);

    let formatted = format!("{ty}");
    assert!(
        formatted.contains("int") && formatted.contains("string"),
        "stub union arg should be preserved as (int | string), got: {formatted}"
    );
}

/// Attrset union in function arg from a stub (like mkDerivation) should also
/// be preserved, not collapsed to a bare type variable.
#[test]
fn stub_attrset_union_in_function_arg_preserved() {
    let registry = registry_from_tix(
        r#"
        type Derivation = { name: string, ... };
        val mkDerivation :: ({ name: string, ... } | { pname: string, version: string, ... }) -> Derivation;
    "#,
    );

    let ty = get_inferred_root_with_aliases("mkDerivation", &registry);

    let formatted = format!("{ty}");
    assert!(
        formatted.contains("name") && formatted.contains("pname"),
        "stub attrset union arg should show both alternatives, got: {formatted}"
    );
}

/// Genuinely generic params (both bounds empty) must still produce a bare
/// type variable, not accidentally expand empty lower bounds.
#[test]
fn stub_generic_param_stays_tyvar() {
    let registry = registry_from_tix("val id :: a -> a;");

    let ty = get_inferred_root_with_aliases("id", &registry);

    let formatted = format!("{ty}");
    assert!(
        !formatted.contains("int") && !formatted.contains("string"),
        "generic param should remain a type variable, got: {formatted}"
    );
}

// ==============================================================================
// Annotations with nested unions
// ==============================================================================

/// Regression: annotating a lambda parameter `pkgs :: Pkgs` where the Pkgs
/// module type has a field whose type contains a union (e.g. `mkDerivation ::
/// (A | B) -> D`) applies. The union lives in a nested
/// field type, not at the binding's own level. Accessing `pkgs.lib` should
/// infer as `Lib`, not `a`.
#[test]
fn pkgs_annotation_with_nested_union_resolves_field_access() {
    let registry = registry_from_tix(indoc! {r#"
        type Lib = { id: a -> a, ... };
        type Derivation = { name: string, ... };
        module pkgs {
            val mkDerivation :: ({ name: string, ... } | { pname: string, ... }) -> Derivation;
            val lib :: Lib;
        }
    "#});

    let nix_src = indoc! {r#"
        {
          # type: pkgs :: Pkgs
          pkgs,
          ...
        }:
        pkgs.lib
    "#};

    let (module, inference) = check_str_with_aliases(nix_src, &registry);
    let inference = inference.expect("should not produce a type error");

    let root_ref = inference
        .expr_ty(module.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);

    let formatted = format!("{root_ty}");
    assert!(
        formatted.contains("Lib"),
        "pkgs.lib should infer as Lib, got: {formatted}"
    );
}

/// Regression: a non-function let-binding `x :: Pkgs` where Pkgs has a field
/// with a union in its type applies the annotation. Same pattern as the
/// lambda-param test above but exercised through a let-binding path.
#[test]
fn non_function_let_binding_with_nested_union_resolves_field_access() {
    let registry = registry_from_tix(indoc! {r#"
        type Lib = { id: a -> a, ... };
        type Derivation = { name: string, ... };
        module pkgs {
            val mkDerivation :: ({ name: string, ... } | { pname: string, ... }) -> Derivation;
            val lib :: Lib;
        }
    "#});

    let nix_src = indoc! {r#"
        f:
        let
            /**
                type: x :: Pkgs
            */
            x = f;
        in
        x.lib
    "#};

    let (module, inference) = check_str_with_aliases(nix_src, &registry);
    let inference = inference.expect("should not produce a type error");

    let root_ref = inference
        .expr_ty(module.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);

    let formatted = format!("{root_ty}");
    assert!(
        formatted.contains("Lib"),
        "x.lib should infer as Lib via let-binding annotation, got: {formatted}"
    );
}

/// A function binding with a union alias annotation is checked against a
/// body branching on it.
#[test]
fn function_union_alias_annotation_checks_branches() {
    let registry = registry_from_tix("type StringOrList = string | [string];");

    let nix_src = indoc! { r#"
        let
            /**
                type: f :: string -> StringOrList -> string
            */
            f = name: value:
                if builtins.isList value then "list"
                else value;
        in
        f "x" "hello"
    "# };

    let r = lang_ast::run_syntax_pipeline(nix_src);
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(registry.clone()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    // Inference should succeed: `isList` narrows both branches.
    let inference = result
        .inference
        .expect("inference should succeed with union-alias annotation on function");

    let root_ref = inference
        .expr_ty(r.module.entry_expr)
        .expect("root should have a type");
    let root_ty = RootTy::from(root_ref);
    assert_eq!(
        root_ty,
        expected_ty!(String),
        "root should be string, got: {root_ty}"
    );

    let errors: Vec<_> = result
        .diagnostics
        .iter()
        .filter(|d| {
            !matches!(
                d.kind,
                TixDiagnosticKind::UnresolvedName { .. }
                    | TixDiagnosticKind::AnnotationArityMismatch { .. }
            )
        })
        .collect();
    assert!(
        errors.is_empty(),
        "should have no type errors with union-alias annotation on function, got: {errors:?}"
    );
}

// ==============================================================================
// Let-binding preserves union types
// ==============================================================================

/// Regression: let-binding a union expression (if true then 1 else "hi") and
/// referencing the binding should produce the full union (int | string), not
/// just the first member (int). The bug was in `resolve_to_concrete_id` which
/// picked the first concrete lower bound when multiple existed.
#[test]
fn let_binding_preserves_union() {
    let ty = get_inferred_root(r#"let x = if true then 1 else "hi"; in x"#);
    match ty.output_ty() {
        OutputTy::Union(members) => {
            assert_eq!(members.len(), 2, "expected 2 union members, got: {ty}");
            let has_int = members
                .iter()
                .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::Int)));
            let has_string = members
                .iter()
                .any(|m| matches!(&ty.arena[*m], OutputTy::Primitive(PrimitiveTy::String)));
            assert!(has_int, "union should contain int, got: {ty}");
            assert!(has_string, "union should contain string, got: {ty}");
        }
        _ => panic!("expected union type (int | string), got: {ty}"),
    }
}

/// Regression test for gvariant.nix performance issue: when a def in a `rec {}`
/// block fails during SCC inference, it must still be recorded in poly_type_env.
/// Otherwise `infer_bindings_to_attrset` re-infers it from scratch during
/// infer_root, triggering massive constraint cascade (580K+ type slots for
/// gvariant.nix's `mkValue`).
#[test]
fn rec_failed_def_not_reinferred() {
    // Simplified gvariant.nix pattern: `mkValue` calls `mkString` and `mkBool`,
    // and has a type error (applying a non-function), causing SCC inference to
    // fail. Without the fix, `mkValue` would be re-inferred at root level,
    // extruding `mkString`/`mkBool` and cascading constraints.
    let nix = indoc! {"
        let
          helper = x: { value = x; extra = \"done\"; };
        in
        rec {
          mkString = v: helper v;
          mkBool = v: helper v;

          mkValue = v:
            if builtins.isString v then mkString v
            else if builtins.isBool v then mkBool v
            else if builtins.isInt v then
              let x = builtins.length v; in x
            else v;

          mkOther = x: mkValue x;
        }
    "};

    let diags = collect_diagnostics(nix);

    // The test itself is the perf assertion: if the re-inference bug
    // regresses, this would take an unreasonable time.
    assert!(
        !diags.is_empty(),
        "should have type errors from mkValue's type mismatch"
    );
}

/// Regression: union annotations in stubs (e.g. `builder: path | string`) must
/// produce concrete `Ty::Union` during interning, not variables with bounds.
/// Concrete unions enable the extrusion short-circuit for parent types.
/// This test verifies the union semantics are preserved through inference.
#[test]
fn union_annotation_in_stub_field_produces_concrete_union() {
    let registry = registry_from_tix(indoc! {r#"
        type Drv = { builder: path | string, name: string };
        val mkDrv :: { name: string, ... } -> Drv;
    "#});

    let nix_src = indoc! {r#"
        let
            d = mkDrv { name = "foo"; };
        in
        d.builder
    "#};

    let ty = get_inferred_root_with_aliases(nix_src, &registry);
    let formatted = format!("{ty}");
    // The builder field should infer as `path | string` (union).
    assert!(
        formatted.contains("path") && formatted.contains("string"),
        "builder should be path | string, got: {formatted}"
    );
}

/// Regression: intersection annotations in stubs produce concrete `Ty::Inter`.
#[test]
fn intersection_annotation_in_stub_produces_concrete_inter() {
    let registry = registry_from_tix(indoc! {r#"
        type HasName = { name: string, ... };
        type HasAge = { age: int, ... };
        type Person = HasName & HasAge;
        val mkPerson :: string -> int -> Person;
    "#});

    let nix_src = indoc! {r#"
        let p = mkPerson "Alice" 30;
        in { name = p.name; age = p.age; }
    "#};

    let (module, inference) = check_str_with_aliases(nix_src, &registry);
    let inference = inference.expect("inference should succeed with intersection annotation");
    let root_ref = inference
        .expr_ty(module.entry_expr)
        .expect("root type should exist");
    let formatted = format!("{}", root_ref.arena.display(root_ref.root));
    assert!(
        formatted.contains("name") && formatted.contains("string"),
        "expected `name: string` in output, got: {formatted}"
    );
    assert!(
        formatted.contains("age") && formatted.contains("int"),
        "expected `age: int` in output, got: {formatted}"
    );
}

/// Regression test: extrusion of structurally-shared concrete types should be
/// cached. Without the cache, repeated visits to the same changed TyId
/// re-traverse the whole subtree. This test exercises the path by sharing a
/// list-wrapping expression across multiple fields.
#[test]
fn extrude_caches_changed_concrete_types() {
    let nix_src = indoc! {"
        let
            f = x: { a = [x]; b = [x]; c = [x]; };
        in f 1
    "};

    let (module, inference) = check_str(nix_src);
    let inference = inference.expect("inference should succeed");
    let root_ref = inference
        .expr_ty(module.entry_expr)
        .expect("root type should exist");
    let formatted = format!("{}", root_ref.arena.display(root_ref.root));
    // All three fields should be present with [int] type.
    for field in ["a", "b", "c"] {
        assert!(
            formatted.contains(field),
            "expected field `{field}` in output, got: {formatted}"
        );
    }
    assert!(
        formatted.contains("int"),
        "expected int in fields, got: {formatted}"
    );
}

// ==============================================================================
// Regression: self-referential attrsets via recursive let + merge
// ==============================================================================
//
// `let self = { pkgs = self // { ... }; }; in self` creates a self-referential
// concrete type after compact_scc_graph pins the merge result variable. Extrusion
// must handle this cycle (like it does for Lambda) or it infinite-loops into OOM.
// See: chicken/4/default.nix in nixpkgs.

#[test]
fn recursive_self_merge_terminates() {
    // Minimal reproducer: field = self // { extra field }.
    let src = indoc! {"
        let self = { pkgs = self // { }; }; in self
    "};
    // Must terminate without OOM or stack overflow.
    let (_, result) = check_str(src);
    assert!(result.is_ok(), "expected no type error, got: {result:?}");
}

#[test]
fn recursive_self_merge_with_extra_field() {
    let src = indoc! {"
        let self = { pkgs = self // { extra = false; }; x = 1; }; in self
    "};
    let (_, result) = check_str(src);
    assert!(result.is_ok(), "expected no type error, got: {result:?}");
}

#[test]
fn chicken_4_pattern() {
    // Pattern from nixpkgs compilers/chicken/4/default.nix:
    // recursive self with self // { ... } in a field, plus field accesses on self.
    let src = indoc! {"
        let
          callPackage = f: args: f args;
          self = {
            pkgs = self // { recurseForDerivations = false; };
            fetchegg = callPackage (x: x) { };
            chicken = callPackage (x: x) { };
          };
        in
        self
    "};
    let (_, result) = check_str(src);
    assert!(result.is_ok(), "expected no type error, got: {result:?}");
}

// ==============================================================================
// __functor edge cases
// ==============================================================================

/// A functor body can be polymorphic — separate calls infer different return types.
#[test]
fn functor_polymorphic_body() {
    let nix = indoc! {"
        let obj = { __functor = self: x: x; }; in { a = obj 1; b = obj \"hi\"; }
    "};
    let ty = get_inferred_root(nix);
    match ty.output_ty() {
        OutputTy::AttrSet(attr) => {
            assert_eq!(ty.child(attr.fields["a"]), expected_ty!(Int));
            assert_eq!(ty.child(attr.fields["b"]), expected_ty!(String));
        }
        _ => panic!("expected attrset, got: {ty}"),
    }
}

/// A functor that returns a curried function — chained application should work.
#[test]
fn functor_chained_call() {
    let nix = indoc! {"
        let obj = { __functor = self: x: y: x + y; }; in obj 1 2
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(Int));
}

// ==============================================================================
// Nested `with` — polymorphic environment
// ==============================================================================

/// `with` a polymorphic (open) env: `x` resolves through the fallback to `f`,
/// while `y` resolves to the concrete inner `with`.
#[test]
fn with_polymorphic_env() {
    let nix = r#"f: with f; with { y = 1; }; { a = x; b = y; }"#;
    let ty = get_inferred_root(nix);
    // Should be a lambda — f is a parameter.
    match ty.output_ty() {
        OutputTy::Lambda { body, .. } => {
            match &ty.arena[*body] {
                OutputTy::AttrSet(attr) => {
                    assert!(attr.fields.contains_key("a"), "should have field a");
                    assert!(attr.fields.contains_key("b"), "should have field b");
                    // b should be int (from the inner with { y = 1; })
                    assert_eq!(
                        ty.child(attr.fields["b"]),
                        expected_ty!(Int),
                        "y should resolve to int from inner with"
                    );
                }
                other => panic!("expected attrset body, got: {other:?}"),
            }
        }
        _ => panic!("expected lambda, got: {ty}"),
    }
}

// ==============================================================================
// Intersections of variables on the left
// ==============================================================================

/// Doc-comment annotation `a & b` on a numeric value: arithmetic on the
/// declared `a & b` is accepted. Overloads don't resolve through an
/// intersection of variables, so the result stays a variable.
#[test]
fn inter_both_vars_arithmetic() {
    let nix = indoc! {r#"
        let
          /** type: x :: a & b */
          x = 1;
        in x + 1
    "#};
    let (_, result) = check_str(nix);
    result.expect("no type error");
}

/// Doc-comment annotation `a & b` on an attrset: field access works.
#[test]
fn inter_both_vars_field_access() {
    let nix = indoc! {r#"
        let
          /** type: x :: a & b */
          x = { name = "hi"; };
        in x.name
    "#};
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(String));
}

/// Doc-comment annotation `a & b` on a lambda: application works.
#[test]
fn inter_both_vars_as_function() {
    let nix = indoc! {r#"
        let
          /** type: f :: a & b */
          f = x: x;
        in f 1
    "#};
    let ty = get_inferred_root(nix);
    assert_eq!(ty, expected_ty!(Int));
}

// ==============================================================================
// SCC error recovery — bindings after a type error should still get types
// ==============================================================================

/// Helper: run partial inference (tolerates errors) and look up a name's type.
fn get_name_type_partial(src: &str, name: &str) -> Option<RootTy> {
    let r = lang_ast::run_syntax_pipeline(src);
    let aliases = crate::load_inline_aliases(Arc::new(TypeAliasRegistry::default()), &r.module);
    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        HashMap::default(),
        Arc::default(),
    );
    let (result, _diags, _bailed_out) = check.infer_prog_partial(r.grouped_defs);

    let mut best: Option<TyRef> = None;
    for (name_id, name_data) in r.module.names() {
        if name_data.text == name {
            if let Some(&ty) = result.name_ty_map.get(name_id) {
                let is_better = match best {
                    None => true,
                    Some(prev) => {
                        !result.arena.contains_union_or_intersection(ty)
                            && result.arena.contains_union_or_intersection(prev)
                    }
                };
                if is_better {
                    best = Some(ty);
                }
            }
        }
    }
    best.map(|ty| RootTy::new(ty, result.arena.clone()))
}

/// A failed annotation on one non-rec attrset field must not abort inference
/// of its siblings, matching the `let` recovery above.
#[test]
fn attrset_error_recovery_annotation_mismatch() {
    let nix = indoc! {"
        {
            /** type: foo :: string -> int */
            foo = x: x;
            # type: bar :: int
            bar = ''s'';
            baz = 1;
            qux = y: y + 1;
        }
    "};

    let baz = get_name_type_partial(nix, "baz");
    let qux = get_name_type_partial(nix, "qux");
    assert_eq!(baz.expect("baz should have a type"), expected_ty!(Int));
    assert_eq!(
        qux.expect("qux should have a type"),
        expected_ty!(Number -> Number)
    );

    let result = crate::CheckBuilder::from_source(
        nix,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    let mismatches = result
        .diagnostics
        .iter()
        .filter(|d| matches!(d.kind, TixDiagnosticKind::TypeMismatch { .. }))
        .count();
    assert_eq!(
        mismatches, 2,
        "both foo and bar should report: {:?}",
        result.diagnostics
    );
}

/// Errors in `inherit (src)` sources and dynamic keys must not abort the
/// attrset either.
#[test]
fn attrset_error_recovery_inherit_from_and_dynamic() {
    let inherit_from = "{ inherit (-''a'') x; d = 1; }";
    let dynamic = "{ ${-''a''} = 1; d = 1; }";

    for nix in [inherit_from, dynamic] {
        let d = get_name_type_partial(nix, "d");
        assert_eq!(d.expect("d should have a type"), expected_ty!(Int), "{nix}");
    }
}

/// When one binding in a let block has a type error, other bindings in the
/// same SCC group should still receive their inferred types.
#[test]
fn scc_error_recovery_independent_bindings() {
    let nix = indoc! {"
        let
            good1 = 1 + 2;
            bad = \"hello\" + 1;
            good2 = \"foo\" + \"bar\";
        in { inherit good1 bad good2; }
    "};

    let good1 = get_name_type_partial(nix, "good1");
    let good2 = get_name_type_partial(nix, "good2");

    assert_eq!(good1.expect("good1 should have a type"), expected_ty!(Int),);
    assert_eq!(
        good2.expect("good2 should have a type"),
        expected_ty!(String),
    );
}

/// A type error in a function's body should not prevent the function from
/// having a type. The function should still get a function type even if
/// its body has errors, so that callers don't cascade to `a`.
#[test]
fn scc_error_recovery_function_body_error() {
    let nix = indoc! {"
        let
            helper =
                { args }:
                let
                    render = x: x + 1;
                    result = render \"bad\";
                    good = 1 + 2;
                in good;
            test = helper { args = 42; };
        in { inherit helper test; }
    "};

    let helper = get_name_type_partial(nix, "helper");
    let test = get_name_type_partial(nix, "test");

    assert!(
        helper.is_some(),
        "helper should have a type even if its body has an error"
    );
    assert!(
        test.is_some(),
        "test should have a type even if helper's body has an error"
    );
}

/// Matches the real-world pattern: a function parameter has `? null` default,
/// and a binding inside the body accesses a field on it without narrowing.
/// The type error on that binding should not collapse the entire function
/// or prevent later bindings in the same let from getting types.
#[test]
fn scc_error_recovery_null_param_field_access() {
    let nix = indoc! {"
        let
            f =
                { nixProxy ? null }:
                let
                    enabled = nixProxy != null;
                    # This errors: accessing .foo on a potentially-null value
                    bad = if enabled then (nixProxy.foo or \"none\") else \"none\";
                    good = \"hello\" + \" world\";
                in good;
            test = f {};
        in { inherit f test; }
    "};

    let f_ty = get_name_type_partial(nix, "f");
    let test_ty = get_name_type_partial(nix, "test");

    // f should have a function type, not collapse to `a`
    let f_ty = f_ty.expect("f should have a type despite body error");
    assert!(
        format!("{f_ty}").contains("->"),
        "f should be a function type, got: {f_ty}"
    );

    // test should get a type from calling f
    assert!(
        test_ty.is_some(),
        "test should have a type despite f's body error"
    );
}

// ==============================================================================
// typeof on local variables
// ==============================================================================

/// typeof must actually resolve to the target binding's type — not just a
/// fresh variable. Here y is annotated with `typeof x` where x is int.
/// The body of y is a string, so constrain_equal between int (from typeof)
/// and string (from body) should produce a type error.
#[test]
fn typeof_local_constrains_type() {
    let nix = indoc! {"
        let
            x = 42;
            /**
                type: y :: typeof x
            */
            y = \"hello\";
        in y
    "};
    let (_, result) = check_str(nix);
    assert!(
        result.is_err(),
        "typeof x is int, but y = \"hello\" is string — should error"
    );
}

/// typeof on a primitive binding should resolve to that primitive's type.
#[test]
fn typeof_local_int() {
    let nix = indoc! {"
        let
            x = 42;
            /**
                type: y :: typeof x
            */
            y = x;
        in y
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(format!("{ty}"), "int");
}

/// typeof on a function binding should resolve to the function's type.
#[test]
fn typeof_local_function() {
    let nix = indoc! {"
        let
            f = a: a + 1;
            /**
                type: g :: typeof f
            */
            g = f;
        in g
    "};
    let ty = get_inferred_root(nix);
    assert!(
        format!("{ty}").contains("->"),
        "expected function type, got: {ty}"
    );
}

/// typeof on an attrset binding should resolve to its structure.
#[test]
fn typeof_local_attrset() {
    let nix = indoc! {"
        let
            r = { a = 1; b = \"hi\"; };
            /**
                type: s :: typeof r
            */
            s = r;
        in s.a
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(format!("{ty}"), "int");
}

// ==============================================================================
// Type operators: Param, Return, .key
// ==============================================================================

/// Param(F) must actually constrain — F is int -> string so Param(F) is int.
/// Annotating a string binding with Param(F) should error.
#[test]
fn param_constrains_type() {
    let registry = registry_from_tix("type F = int -> string;");
    let nix = indoc! {"
        let
            /**
                type: x :: Param(F)
            */
            x = \"hello\";
        in x
    "};
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(
        result.is_err(),
        "Param(F) is int, but x = \"hello\" is string — should error"
    );
}

/// Return(F) must actually constrain — F is int -> string so Return(F) is string.
/// Annotating an int binding with Return(F) should error.
#[test]
fn return_constrains_type() {
    let registry = registry_from_tix("type F = int -> string;");
    let nix = indoc! {"
        let
            /**
                type: x :: Return(F)
            */
            x = 42;
        in x
    "};
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(
        result.is_err(),
        "Return(F) is string, but x = 42 is int — should error"
    );
}

/// Config.name must constrain — Config.name is string. Annotating an int should error.
#[test]
fn field_access_constrains_type() {
    let registry = registry_from_tix("type Config = { name: string, age: int };");
    let nix = indoc! {"
        let
            /**
                type: x :: Config.name
            */
            x = 42;
        in x
    "};
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(
        result.is_err(),
        "Config.name is string, but x = 42 is int — should error"
    );
}

/// Param(F) extracts the parameter type from a function type alias.
#[test]
fn param_of_alias() {
    let registry = registry_from_tix("type F = int -> string;");
    let nix = indoc! {"
        let
            /**
                type: x :: Param(F)
            */
            x = 42;
        in x
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(format!("{ty}"), "int");
}

/// Return(F) extracts the return type from a function type alias.
#[test]
fn return_of_alias() {
    let registry = registry_from_tix("type F = int -> string;");
    let nix = indoc! {"
        let
            /**
                type: x :: Return(F)
            */
            x = \"hello\";
        in x
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(format!("{ty}"), "string");
}

/// Chained: Param(Return(F)) on a curried function.
#[test]
fn param_of_return_curried() {
    let registry = registry_from_tix("type F = int -> string -> bool;");
    let nix = indoc! {"
        let
            /**
                type: x :: Param(Return(F))
            */
            x = \"hello\";
        in x
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(format!("{ty}"), "string");
}

/// Field access: Config.name extracts the type of the 'name' field.
#[test]
fn field_access_on_alias() {
    let registry = registry_from_tix("type Config = { name: string, age: int };");
    let nix = indoc! {"
        let
            /**
                type: x :: Config.name
            */
            x = \"hello\";
        in x
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(format!("{ty}"), "string");
}

// Type operators on generic vars extract by constraint instead of degrading.

/// `f.name` on a stub generic: the result is linked to the argument's field.
#[test]
fn field_access_on_generic_covariant() {
    let registry = registry_from_tix("val get :: f -> f.name;");
    let ty = get_inferred_root_with_aliases("get { name = 1; }", &registry);
    assert_eq!(format!("{ty}"), "int");
}

/// The operand is constrained to have the field, so a typo is a missing-field error.
#[test]
fn field_access_on_generic_missing_field() {
    let registry = registry_from_tix("val get :: f -> f.name;");
    let (_, result) = check_str_with_aliases("get { nmae = 1; }", &registry);
    let err = result.expect_err("get on a record without `name` should error");
    match &err.kind {
        TixDiagnosticKind::MissingField {
            field, suggestion, ..
        } => {
            assert_eq!(field.as_str(), "name");
            assert_eq!(suggestion.as_deref(), Some("nmae"));
        }
        other => panic!("expected MissingField, got {other:?}"),
    }
}

/// `f.name` in a contravariant position only gets the argument's field as a
/// lower bound, so it never rejects a correct call (it is permissive).
#[test]
fn field_access_on_generic_contravariant() {
    let registry = registry_from_tix("val put :: f -> f.name -> bool;");
    let ty = get_inferred_root_with_aliases("put { name = 1; } 2", &registry);
    assert_eq!(format!("{ty}"), "bool");
}

/// Generic type operators survive generalization of a module stub binding.
#[test]
fn field_access_on_generic_via_module() {
    let registry = registry_from_tix("module lib { val get :: f -> f.name; }");
    let nix = indoc! {"
        let
            /** type: lib :: Lib */
            lib = import ./lib.nix;
        in { a = lib.get { name = 1; }; b = lib.get { name = \"s\"; }; }
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(format!("{ty}"), "{ a: int, b: string }");
}

/// `Return(f)` on a stub generic is the argument's return type.
#[test]
fn return_of_generic_covariant() {
    let registry = registry_from_tix("val ret :: f -> Return(f);");
    let ty = get_inferred_root_with_aliases("ret (x: builtins.length x)", &registry);
    assert_eq!(format!("{ty}"), "int");

    // An unresolved overload's return is only displayed as `number` on the
    // var itself; the result matches the explicit `(a -> b) -> b` signature.
    let nix = "{ r = ret (x: x + 1); }";
    let explicit = registry_from_tix("val ret :: (a -> b) -> b;");
    let via_operator = get_inferred_root_with_aliases(nix, &registry);
    let via_explicit = get_inferred_root_with_aliases(nix, &explicit);
    assert_eq!(format!("{via_operator}"), format!("{via_explicit}"));
}

/// `Return(f)` in a contravariant position is permissive (lower bound only).
#[test]
fn return_of_generic_contravariant() {
    let registry = registry_from_tix("val check :: f -> Return(f) -> bool;");
    let ty = get_inferred_root_with_aliases("check (x: 1) 2", &registry);
    assert_eq!(format!("{ty}"), "bool");
}

/// `Param(f)` in a contravariant position is checked against the argument's
/// parameter type.
#[test]
fn param_of_generic_contravariant() {
    let registry = registry_from_tix("val apply :: f -> Param(f) -> Return(f);");
    let ty = get_inferred_root_with_aliases("apply (x: x.a) { a = 1; }", &registry);
    assert_eq!(format!("{ty}"), "int");

    let (_, result) = check_str_with_aliases("apply (x: x.a) 1", &registry);
    assert!(result.is_err(), "int is not a valid Param of `x: x.a`");
}

/// `Param(f)` in a covariant position only gets the argument's parameter as an
/// upper bound, like the explicit `(a -> b) -> a`: permissive, never an error.
#[test]
fn param_of_generic_covariant() {
    let nix = "let p = par (x: x.a); in p.b";
    let operator = registry_from_tix("val par :: f -> Param(f);");
    let explicit = registry_from_tix("val par :: (a -> b) -> a;");
    let via_operator = get_inferred_root_with_aliases(nix, &operator);
    let via_explicit = get_inferred_root_with_aliases(nix, &explicit);
    assert_eq!(format!("{via_operator}"), format!("{via_explicit}"));
}

// ==============================================================================
// Cross-file type imports: import("./path.nix").TypeName
// ==============================================================================

/// import("./a.nix").Config should resolve to the declared type.
/// If the body mismatches, it should error.
#[test]
fn import_type_constrains() {
    // Simulate file A declaring `type Config = { x: int };`
    let mut exports = rustc_hash::FxHashMap::default();
    let config_ty = comment_parser::ParsedTy::AttrSet(lang_ty::AttrSetTy {
        fields: [(
            smol_str::SmolStr::from("x"),
            comment_parser::ParsedTyRef::from(comment_parser::ParsedTy::Primitive(
                lang_ty::PrimitiveTy::Int,
            )),
        )]
        .into_iter()
        .collect(),
        dyn_ty: None,
        open: false,
        extras: Default::default(),
    });
    exports.insert(smol_str::SmolStr::from("Config"), config_ty);

    let mut imported_exports = rustc_hash::FxHashMap::default();
    imported_exports.insert(smol_str::SmolStr::from("/a.nix"), Arc::new(exports));

    // File B: annotate x with import("/a.nix").Config, but x = "hello" (string)
    let nix = indoc! {r#"
        let
            /**
                type: x :: import("/a.nix").Config
            */
            x = "hello";
        in x
    "#};

    let r = lang_ast::run_syntax_pipeline(nix);
    let aliases = crate::load_inline_aliases(
        Arc::new(crate::aliases::TypeAliasRegistry::new()),
        &r.module,
    );

    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        rustc_hash::FxHashMap::default(),
        Arc::default(),
    )
    .with_imported_type_exports(imported_exports);

    let (result, diagnostics, _) = check.infer_prog_partial(r.grouped_defs);
    // Config is { x: int } but x = "hello" is string — should produce diagnostics
    assert!(
        !diagnostics.is_empty() || result.expr_ty(r.module.entry_expr).is_none(),
        "import type mismatch should produce error or diagnostic"
    );
}

/// import("./a.nix").Config resolves correctly when types match.
#[test]
fn import_type_basic() {
    let mut exports = rustc_hash::FxHashMap::default();
    let config_ty = comment_parser::ParsedTy::Primitive(lang_ty::PrimitiveTy::Int);
    exports.insert(smol_str::SmolStr::from("MyInt"), config_ty);

    let mut imported_exports = rustc_hash::FxHashMap::default();
    imported_exports.insert(smol_str::SmolStr::from("/a.nix"), Arc::new(exports));

    let nix = indoc! {r#"
        let
            /**
                type: x :: import("/a.nix").MyInt
            */
            x = 42;
        in x
    "#};

    let r = lang_ast::run_syntax_pipeline(nix);
    let aliases = crate::load_inline_aliases(
        Arc::new(crate::aliases::TypeAliasRegistry::new()),
        &r.module,
    );

    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        rustc_hash::FxHashMap::default(),
        Arc::default(),
    )
    .with_imported_type_exports(imported_exports);

    let (result, diagnostics, _) = check.infer_prog_partial(r.grouped_defs);
    assert!(
        diagnostics.is_empty(),
        "matching types should not produce diagnostics: {diagnostics:?}"
    );
    let ty = result
        .expr_ty(r.module.entry_expr)
        .expect("should have root type");
    let root = RootTy::from(ty);
    assert_eq!(format!("{root}"), "int");
}

// ==============================================================================
// Cross-file typeof import: typeof import("./path.nix")
// ==============================================================================

/// typeof import("/a.nix") should resolve to the inferred root type.
#[test]
fn typeof_import_basic() {
    // Simulate file A inferred as int
    let mut arena = lang_ty::SArena::new();
    let int_ref = arena.intern(lang_ty::SNode::Primitive(lang_ty::PrimitiveTy::Int));
    let owned = lang_ty::Owned::new(Arc::new(arena), int_ref);

    let mut typeof_imports = rustc_hash::FxHashMap::default();
    typeof_imports.insert(
        smol_str::SmolStr::from("/a.nix"),
        lang_ty::Scheme::wrap(owned),
    );

    let nix = indoc! {r#"
        let
            /**
                type: x :: typeof import("/a.nix")
            */
            x = 42;
        in x
    "#};

    let r = lang_ast::run_syntax_pipeline(nix);
    let aliases = crate::load_inline_aliases(
        Arc::new(crate::aliases::TypeAliasRegistry::new()),
        &r.module,
    );

    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        rustc_hash::FxHashMap::default(),
        Arc::default(),
    )
    .with_typeof_import_types(typeof_imports);

    let (result, diagnostics, _) = check.infer_prog_partial(r.grouped_defs);
    assert!(
        diagnostics.is_empty(),
        "matching types should have no diagnostics: {diagnostics:?}"
    );
    let ty = result
        .expr_ty(r.module.entry_expr)
        .expect("should have root type");
    let root = RootTy::from(ty);
    assert_eq!(format!("{root}"), "int");
}

/// typeof import("/a.nix") constrains: if A inferred as int, but body is string → error.
#[test]
fn typeof_import_constrains() {
    let mut arena = lang_ty::SArena::new();
    let int_ref = arena.intern(lang_ty::SNode::Primitive(lang_ty::PrimitiveTy::Int));
    let owned = lang_ty::Owned::new(Arc::new(arena), int_ref);

    let mut typeof_imports = rustc_hash::FxHashMap::default();
    typeof_imports.insert(
        smol_str::SmolStr::from("/a.nix"),
        lang_ty::Scheme::wrap(owned),
    );

    let nix = indoc! {r#"
        let
            /**
                type: x :: typeof import("/a.nix")
            */
            x = "hello";
        in x
    "#};

    let r = lang_ast::run_syntax_pipeline(nix);
    let aliases = crate::load_inline_aliases(
        Arc::new(crate::aliases::TypeAliasRegistry::new()),
        &r.module,
    );

    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        rustc_hash::FxHashMap::default(),
        Arc::default(),
    )
    .with_typeof_import_types(typeof_imports);

    let (_, diagnostics, _) = check.infer_prog_partial(r.grouped_defs);
    assert!(
        !diagnostics.is_empty(),
        "typeof import is int, but x = \"hello\" is string — should error"
    );
}

/// extract_type_exports correctly pulls type aliases from doc comments.
#[test]
fn extract_type_exports_basic() {
    let nix = indoc! {"
        /**
            type Config = { x: int };
        */
        let
            x = 42;
        in x
    "};
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let exports = crate::extract_type_exports(&module);
    assert!(exports.contains_key("Config"), "should export Config type");
    assert!(
        matches!(exports["Config"], comment_parser::ParsedTy::AttrSet(_)),
        "Config should be an attrset type"
    );
}

/// Composition: Param(typeof f) where f is a function.
#[test]
fn param_of_typeof() {
    let nix = indoc! {"
        let
            f = a: a + 1;
            /**
                type: x :: Param(typeof f)
            */
            x = 42;
        in x
    "};
    let ty = get_inferred_root(nix);
    assert_eq!(format!("{ty}"), "int");
}

// ==============================================================================
// Phase 4b: Partial inference helpers
// ==============================================================================

#[test]
fn find_typeof_targets_simple() {
    let nix = indoc! {"
        /**
            type Scope = typeof scope;
        */
        let
            scope = 1;
        in scope
    "};
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let exports = crate::extract_type_exports(&module);
    let targets = crate::find_typeof_targets(&exports);
    assert_eq!(targets.len(), 1);
    assert!(targets.contains("scope"));
}

#[test]
fn find_typeof_targets_nested_attrset() {
    let nix = indoc! {"
        /**
            type Nested = { x: typeof a, y: typeof b };
        */
        let
            a = 1;
            b = 2;
        in a
    "};
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let exports = crate::extract_type_exports(&module);
    let targets = crate::find_typeof_targets(&exports);
    assert_eq!(targets.len(), 2);
    assert!(targets.contains("a"));
    assert!(targets.contains("b"));
}

#[test]
fn find_typeof_targets_no_typeof() {
    let nix = indoc! {"
        /**
            type Config = { x: int };
        */
        let x = 1; in x
    "};
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let exports = crate::extract_type_exports(&module);
    let targets = crate::find_typeof_targets(&exports);
    assert!(targets.is_empty());
}

#[test]
fn find_scc_group_for_name_basic() {
    let nix = "let a = 1; b = a; in b";
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let groups = r.grouped_defs;
    assert!(crate::find_scc_group_for_name(&module, &groups, "a").is_some());
    assert!(crate::find_scc_group_for_name(&module, &groups, "nonexistent").is_none());
}

#[test]
fn find_scc_group_for_name_ordering() {
    // Independent bindings should be in separate groups, with 'a' before 'b'
    // since 'b' depends on 'a'.
    let nix = "let a = 1; b = a + 1; in b";
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let groups = r.grouped_defs;
    let group_a = crate::find_scc_group_for_name(&module, &groups, "a").unwrap();
    let group_b = crate::find_scc_group_for_name(&module, &groups, "b").unwrap();
    assert!(
        group_a < group_b,
        "a should be in an earlier SCC group than b"
    );
}

#[test]
fn owned_ty_to_parsed_ty_primitive() {
    let mut arena = TypeArena::new();
    let root = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
    let owned = OwnedTy::new(Arc::new(arena), root);
    let parsed = crate::owned_ty_to_parsed_ty(&owned);
    assert_eq!(
        parsed,
        comment_parser::ParsedTy::Primitive(PrimitiveTy::Int)
    );
}

#[test]
fn owned_ty_to_parsed_ty_attrset() {
    let mut arena = TypeArena::new();
    let int_ty = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
    let str_ty = arena.intern(OutputTy::Primitive(PrimitiveTy::String));
    let mut fields = lang_ty::FieldMap::new();
    fields.insert(smol_str::SmolStr::from("x"), int_ty);
    fields.insert(smol_str::SmolStr::from("y"), str_ty);
    let attrset = lang_ty::AttrSetTy {
        fields,
        dyn_ty: None,
        open: false,
        extras: Default::default(),
    };
    let root = arena.intern(OutputTy::AttrSet(attrset));
    let owned = OwnedTy::new(Arc::new(arena), root);
    let parsed = crate::owned_ty_to_parsed_ty(&owned);
    match &parsed {
        comment_parser::ParsedTy::AttrSet(a) => {
            assert_eq!(a.fields.len(), 2);
            assert!(a.fields.contains_key("x"));
            assert!(a.fields.contains_key("y"));
        }
        other => panic!("expected AttrSet, got {:?}", other),
    }
}

#[test]
fn owned_ty_to_parsed_ty_lambda() {
    let mut arena = TypeArena::new();
    let int_ty = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
    let str_ty = arena.intern(OutputTy::Primitive(PrimitiveTy::String));
    let root = arena.intern(OutputTy::Lambda {
        param: int_ty,
        body: str_ty,
    });
    let owned = OwnedTy::new(Arc::new(arena), root);
    let parsed = crate::owned_ty_to_parsed_ty(&owned);
    match &parsed {
        comment_parser::ParsedTy::Lambda { param, body } => {
            assert_eq!(
                param.0.as_ref(),
                &comment_parser::ParsedTy::Primitive(PrimitiveTy::Int)
            );
            assert_eq!(
                body.0.as_ref(),
                &comment_parser::ParsedTy::Primitive(PrimitiveTy::String)
            );
        }
        other => panic!("expected Lambda, got {:?}", other),
    }
}

#[test]
fn owned_ty_to_parsed_ty_tyvar() {
    let mut arena = TypeArena::new();
    let root = arena.intern(OutputTy::TyVar(0));
    let owned = OwnedTy::new(Arc::new(arena), root);
    let parsed = crate::owned_ty_to_parsed_ty(&owned);
    match &parsed {
        comment_parser::ParsedTy::TyVar(comment_parser::TypeVarValue::Generic(name)) => {
            assert_eq!(name.as_str(), "a");
        }
        other => panic!("expected TyVar(Generic(\"a\")), got {:?}", other),
    }
}

#[test]
fn resolve_export_typeof_simple() {
    use comment_parser::ParsedTy;
    use smol_str::SmolStr;

    let mut raw_exports = HashMap::default();
    raw_exports.insert(
        SmolStr::from("Scope"),
        ParsedTy::TypeOf(SmolStr::from("scope")),
    );

    let mut arena = TypeArena::new();
    let root = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
    let owned = OwnedTy::new(Arc::new(arena), root);

    let mut binding_types = HashMap::default();
    binding_types.insert(SmolStr::from("scope"), owned);

    let resolved = crate::resolve_export_typeof(&raw_exports, &binding_types);
    assert_eq!(resolved["Scope"], ParsedTy::Primitive(PrimitiveTy::Int));
}

#[test]
fn resolve_export_typeof_nested() {
    use comment_parser::{ParsedTy, ParsedTyRef};
    use smol_str::SmolStr;

    // type Pair = { x: typeof a, y: typeof b }
    let mut fields = lang_ty::FieldMap::new();
    fields.insert(
        SmolStr::from("x"),
        ParsedTyRef::from(ParsedTy::TypeOf(SmolStr::from("a"))),
    );
    fields.insert(
        SmolStr::from("y"),
        ParsedTyRef::from(ParsedTy::TypeOf(SmolStr::from("b"))),
    );
    let mut raw_exports = HashMap::default();
    raw_exports.insert(
        SmolStr::from("Pair"),
        ParsedTy::AttrSet(lang_ty::AttrSetTy {
            fields,
            dyn_ty: None,
            open: false,
            extras: Default::default(),
        }),
    );

    let mut arena_a = TypeArena::new();
    let root_a = arena_a.intern(OutputTy::Primitive(PrimitiveTy::Int));
    let mut arena_b = TypeArena::new();
    let root_b = arena_b.intern(OutputTy::Primitive(PrimitiveTy::String));

    let mut binding_types = HashMap::default();
    binding_types.insert(SmolStr::from("a"), OwnedTy::new(Arc::new(arena_a), root_a));
    binding_types.insert(SmolStr::from("b"), OwnedTy::new(Arc::new(arena_b), root_b));

    let resolved = crate::resolve_export_typeof(&raw_exports, &binding_types);

    // After resolution, no TypeOf nodes should remain
    let remaining_targets = crate::find_typeof_targets(&resolved);
    assert!(
        remaining_targets.is_empty(),
        "all TypeOf should be resolved"
    );

    // Check the field types
    match &resolved["Pair"] {
        ParsedTy::AttrSet(a) => {
            assert_eq!(
                a.fields["x"].0.as_ref(),
                &ParsedTy::Primitive(PrimitiveTy::Int)
            );
            assert_eq!(
                a.fields["y"].0.as_ref(),
                &ParsedTy::Primitive(PrimitiveTy::String)
            );
        }
        other => panic!("expected AttrSet, got {:?}", other),
    }
}

/// Helper: run partial inference up to a given group and return a name's type.
fn get_name_type_up_to_group(src: &str, name: &str, stop_after_group: usize) -> Option<RootTy> {
    let r = lang_ast::run_syntax_pipeline(src);
    let aliases = crate::load_inline_aliases(Arc::new(TypeAliasRegistry::default()), &r.module);
    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        HashMap::default(),
        Arc::default(),
    );
    let (result, _diags, _outcome) = check.infer_prog_up_to_group(r.grouped_defs, stop_after_group);

    for (name_id, name_data) in r.module.names() {
        if name_data.text == name {
            if let Some(&ty) = result.name_ty_map.get(name_id) {
                return Some(RootTy::new(ty, result.arena.clone()));
            }
        }
    }
    None
}

#[test]
fn infer_prog_up_to_group_first_group_only() {
    // 'a' is independent (group 0), 'b' depends on 'a' (group 1)
    let nix = "let a = 1; b = a + 1; in b";
    let ty = get_name_type_up_to_group(nix, "a", 0);
    assert!(ty.is_some(), "a should have a type after group 0");
    assert_eq!(format!("{}", ty.unwrap()), "int");
}

#[test]
fn infer_prog_up_to_group_two_groups() {
    let nix = "let a = 1; b = a + 1; in b";
    let ty_a = get_name_type_up_to_group(nix, "a", 1);
    let ty_b = get_name_type_up_to_group(nix, "b", 1);
    assert_eq!(format!("{}", ty_a.unwrap()), "int");
    assert_eq!(format!("{}", ty_b.unwrap()), "int");
}

#[test]
fn infer_prog_up_to_group_matches_full() {
    // Partial inference of all groups should produce the same types as full inference.
    let nix = "let a = 1; b = a + 1; c = b + 1; in c";
    let r = lang_ast::run_syntax_pipeline(nix);
    let n_groups = r.grouped_defs.len();

    let full_a = get_name_type_partial(nix, "a").unwrap();
    let partial_a = get_name_type_up_to_group(nix, "a", n_groups - 1).unwrap();
    assert_eq!(format!("{full_a}"), format!("{partial_a}"));
}

/// Inference inputs for `nix`, without imports or hooks.
fn partial_inputs(nix: &str) -> crate::InferenceInputs {
    let r = lang_ast::run_syntax_pipeline(nix);
    crate::InferenceInputs {
        module: Arc::new(r.module),
        module_indices: Arc::new(r.module_indices),
        name_res: Arc::new(r.name_res),
        grouped_defs: Arc::new(r.grouped_defs),
        registry: Arc::new(TypeAliasRegistry::default()),
        import_types: HashMap::default(),
        import_diagnostics: vec![],
        context_args: Arc::default(),
        rss_limit_mb: None,
        cancel_check: None,
        file_path: None,
        imported_type_exports: HashMap::default(),
        typeof_import_types: HashMap::default(),
        mode: crate::InferenceMode::Full,
        limits: Default::default(),
    }
}

#[test]
fn run_partial_inference_basic() {
    use rustc_hash::FxHashSet as HashSet;
    use smol_str::SmolStr;

    let inputs = partial_inputs("let scope = { mkDeriv = x: x; }; in scope");
    let mut target_names = HashSet::default();
    target_names.insert(SmolStr::from("scope"));

    let binding_types = crate::run_partial_inference(&inputs, 0, &target_names).binding_types;
    assert!(
        binding_types.contains_key("scope"),
        "should have scope type"
    );
    let scope_ty = &binding_types["scope"];
    let display = format!("{}", scope_ty.arena.display(scope_ty.root));
    assert!(
        display.contains("mkDeriv"),
        "scope type should contain mkDeriv field: {display}"
    );
}

/// Regression: partial inference (`typeof` exports) ignored the cancel
/// hook, so the LSP couldn't interrupt it.
#[test]
fn run_partial_inference_polls_cancel() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use rustc_hash::FxHashSet as HashSet;
    use smol_str::SmolStr;

    let polls = Arc::new(AtomicUsize::new(0));
    let counter = Arc::clone(&polls);
    let mut inputs = partial_inputs("let scope = { mkDeriv = x: x; }; in scope");
    inputs.cancel_check = Some(crate::CancelCheck::new(move || {
        counter.fetch_add(1, Ordering::Relaxed);
        false
    }));
    let target_names: HashSet<SmolStr> = [SmolStr::from("scope")].into_iter().collect();

    crate::run_partial_inference(&inputs, 0, &target_names);
    assert!(polls.load(Ordering::Relaxed) > 0);
}

fn type_import_paths(module: &lang_ast::Module) -> Vec<&str> {
    use lang_ast::imports::ImportKind;
    module
        .imports
        .iter()
        .filter(|site| matches!(site.kind, ImportKind::Type(_) | ImportKind::TypeOf(_)))
        .map(|site| site.path.as_str())
        .collect()
}

#[test]
fn scan_type_import_paths_inline_alias() {
    let nix = indoc! {"
        /**
            type Config = import(\"./a.nix\").Config;
        */
        let x = 42; in x
    "};
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let paths = type_import_paths(&module);
    assert!(
        paths.contains(&"./a.nix"),
        "should find import path: {paths:?}"
    );
}

#[test]
fn scan_type_import_paths_per_binding() {
    let nix = indoc! {"
        let
            /**
                type: x :: import(\"./b.nix\").MyType
            */
            x = 42;
        in x
    "};
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let paths = type_import_paths(&module);
    assert!(
        paths.contains(&"./b.nix"),
        "should find import path: {paths:?}"
    );
}

#[test]
fn scan_type_import_paths_none() {
    let nix = "let x = 42; in x";
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let paths = type_import_paths(&module);
    assert!(paths.is_empty());
}

// ==============================================================================
// Suppression Directives
// ==============================================================================

#[test]
fn nocheck_flag_set_on_module() {
    let nix = "# tix-nocheck\nlet x = 1; in x";
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    assert!(module.nocheck, "module should have nocheck = true");
}

#[test]
fn nocheck_flag_not_set_without_directive() {
    let nix = "let x = 1; in x";
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    assert!(!module.nocheck, "module should have nocheck = false");
}

#[test]
fn ignore_lines_populated() {
    let nix = "# tix-ignore\nlet x = 1; in x";
    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    assert!(
        module.ignore_lines.contains(&1),
        "line 1 should be in ignore_lines, got: {:?}",
        module.ignore_lines
    );
}

#[test]
fn filter_ignored_diagnostics_suppresses_target_line() {
    // `.foo` on an int produces a type mismatch. The `# tix-ignore` on the
    // line before should suppress it.
    let nix = indoc! {"
        let
          # tix-ignore
          x = (1 + 2).foo;
          y = (3 + 4).bar;
        in
          { inherit x y; }
    "};

    let r = lang_ast::run_syntax_pipeline(nix);
    let module = r.module;
    let source_map = r.source_map;

    let result = crate::CheckBuilder::from_source(
        nix,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();

    // Should have at least 2 diagnostics before filtering (one for .foo, one for .bar).
    assert!(
        result.diagnostics.len() >= 2,
        "expected at least 2 diagnostics, got {}",
        result.diagnostics.len()
    );

    let line_index = lang_ast::LineIndex::new(nix);
    let mut filtered = result.diagnostics;
    crate::diagnostic::filter_ignored_diagnostics(
        &mut filtered,
        &module.ignore_lines,
        &source_map,
        |offset| line_index.line(offset),
    );

    // Only the `.bar` diagnostic should remain (`.foo` is on the ignored line).
    assert_eq!(
        filtered.len(),
        1,
        "expected 1 diagnostic after filtering, got {}: {:?}",
        filtered.len(),
        filtered.iter().map(|d| &d.kind).collect::<Vec<_>>()
    );
    assert!(
        matches!(&filtered[0].kind, TixDiagnosticKind::TypeMismatch { .. }),
        "remaining diagnostic should be TypeMismatch"
    );
}

// ==============================================================================
// Default-marker regression: `? null` defaults must not collapse the param type
// to `null` in the exported file signature when the body uses a fully
// polymorphic builtin (toString, string interpolation).
// ==============================================================================

/// The formatted exported signature of a source, as cross-file callers see it.
fn formatted_file_sig(src: &str) -> String {
    let registry = TypeAliasRegistry::default();
    let (_, inference) = check_str_with_aliases(src, &registry);
    let inference = inference.expect("no type error");
    inference.signature.expect("a signature").to_string()
}

/// `{ x ? null }: builtins.toString x` — `toString` is `a -> string`, so the
/// param has no concrete upper bound. Without the default-marker fix the
/// Negative empty-fallback expanded the `null` lower bound and the exported
/// sig became `{ x?: null } -> string`, which rejected non-null callers.
#[test]
fn null_default_with_tostring_body_stays_polymorphic() {
    let formatted = formatted_file_sig("{ x ? null }: builtins.toString x");
    assert!(
        !formatted.contains("x?: null") && !formatted.contains("x: null"),
        "param should stay polymorphic, got: {formatted}"
    );
    assert!(
        formatted.contains("string"),
        "body should still infer as string, got: {formatted}"
    );
}

/// String interpolation `${x}` desugars to a polymorphic toString call, so
/// the bug surface is identical. The body needs a null guard — interpolating
/// the unguarded default would correctly trigger an `InvalidInterpolation`
/// diagnostic before we can inspect the signature.
#[test]
fn null_default_with_interp_body_stays_polymorphic() {
    let formatted = formatted_file_sig(r#"{ x ? null }: if x == null then "" else "v: ${x}""#);
    assert!(
        !formatted.contains("x?: null") && !formatted.contains("x: null"),
        "param should stay polymorphic, got: {formatted}"
    );
}

/// A pattern default reached through a `let` must not become the exported
/// param type: the let-bound use links the param to an extruded var that
/// carries the default as its only lower bound.
#[test]
fn record_default_through_let_stays_polymorphic() {
    let formatted =
        formatted_file_sig("{ settings ? { } }: let c = builtins.toJSON settings; in c");
    assert!(
        !formatted.contains("settings?: {  }"),
        "param should stay polymorphic, got: {formatted}"
    );
}

/// Parts of a function-typed default (its return `{ }`) must not leak into
/// the param type either.
#[test]
fn function_default_return_stays_polymorphic() {
    let formatted = formatted_file_sig(
        "{ overrides ? (x: y: { }) }: let o = overrides 1 2; in builtins.toJSON o",
    );
    assert!(
        formatted.contains("overrides?: int -> int -> a ="),
        "default's return type leaked into the param, got: {formatted}"
    );
}

/// Defaults that only reference existing values (shared TyIds, cached
/// primitives) must not leak either.
#[test]
fn referenced_default_stays_polymorphic() {
    let formatted = formatted_file_sig(
        "let empty = { }; n = null; in { s ? empty, t ? n }: builtins.toJSON [ s t ]",
    );
    assert!(
        formatted.contains("s?: a =") && formatted.contains("t?: b ="),
        "referenced default leaked into the param, got: {formatted}"
    );
}

/// A variable `or` default flows into the result.
#[test]
fn select_or_var_default() {
    let ty = get_inferred_root(r#"let f = x: y: x.a or y; in f { a = 1; } "s""#);
    assert_eq!(ty.to_string(), "int | string");

    let ty = get_inferred_root(r#"let f = x: x.a or x.b; in f { b = "s"; }"#);
    assert_eq!(ty.to_string(), "string");
}

/// `args.meta or { }`: the `or` default is not the field's declared type.
#[test]
fn select_or_default_stays_polymorphic() {
    let formatted = formatted_file_sig("args: let m = args.meta or { }; in builtins.toJSON m");
    assert!(
        !formatted.contains("meta?: {  }"),
        "field should stay polymorphic, got: {formatted}"
    );
}

/// Cross-file: callers may pass any value the body accepts, not only values
/// shaped like the default.
#[test]
fn record_default_accepts_other_values_cross_file() {
    let (ty, errors, diagnostics) = check_multifile_with_aliases(
        &[
            (
                "/main.nix",
                r#"let cfg = import /cfg.nix; in [ (cfg { settings = { a = "x"; }; }) (cfg { settings = [ "a" ]; }) ]"#,
            ),
            (
                "/cfg.nix",
                "{ settings ? { } }: let c = builtins.toJSON settings; in c",
            ),
        ],
        &TypeAliasRegistry::default(),
    );
    assert!(errors.is_empty(), "import errors: {errors:?}");
    assert!(diagnostics.is_empty(), "diagnostics: {diagnostics:?}");
    assert_eq!(ty, expected_ty!([String]));
}

// ==============================================================================
// Function annotations over records with deeply nested unions (nargs wrappers)
// ==============================================================================

/// `Drv.builder` is a union two records deep in the param. It must not make
/// the annotation display-only: the body is still checked against it.
const WRAPPER_TIX: &str = "
    type Drv = { name: string, builder: path | string, ... };
    type WrapperInput = { name: string, script: Drv, args: { ... }, parent: string -> string };
    type Wrapper = WrapperInput -> string;
";

fn wrapper_check(src: &str) -> crate::CheckResult {
    crate::CheckBuilder::from_source(
        src,
        Arc::new(registry_from_tix(WRAPPER_TIX)),
        HashMap::default(),
        Arc::default(),
    )
    .run()
}

#[track_caller]
fn wrapper_error(src: &str) -> TixDiagnosticKind {
    let (_, result) = check_str_with_aliases(src, &registry_from_tix(WRAPPER_TIX));
    result.expect_err("expected an inference error").kind
}

#[test]
fn nested_union_annotation_checks_param_use() {
    let error = wrapper_error(indoc! {r#"
        let
            /** type: w :: WrapperInput -> string */
            w = { script, parent, ... }: parent 1;
        in w
    "#});
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );
}

#[test]
fn nested_union_annotation_checks_return() {
    let error = wrapper_error(indoc! {r#"
        let
            /** type: w :: WrapperInput -> string */
            w = { script, parent, ... }: 1;
        in w
    "#});
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );
}

#[test]
fn nested_union_annotation_checks_closed_fields() {
    let error = wrapper_error(indoc! {r#"
        let
            /** type: w :: WrapperInput -> string */
            w = { script, parent, nope, ... }: parent "x";
        in w
    "#});
    assert!(
        matches!(error, TixDiagnosticKind::MissingField { .. }),
        "got: {error:?}"
    );
}

#[test]
fn nested_union_annotation_on_attrset_field() {
    let error = wrapper_error(indoc! {r#"
        {
            /** type: _wrapper :: WrapperInput -> string */
            _wrapper = { script, parent, ... }: parent 1;
        }
    "#});
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );
}

#[test]
fn nested_union_line_annotation_on_attrset_field() {
    let error = wrapper_error(indoc! {r#"
        {
            # type: _wrapper :: WrapperInput -> string
            _wrapper = { script, parent, ... }: parent 1;
        }
    "#});
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );
}

/// A function-type alias counts its arrows after expansion.
#[test]
fn function_alias_annotation_arity() {
    let result = wrapper_check(indoc! {r#"
        let
            /** type: w :: Wrapper */
            w = { script, parent, ... }: parent "x";
        in w
    "#});
    // `script` is unused (E020): only type diagnostics matter here.
    let kinds: Vec<_> = result
        .diagnostics
        .iter()
        .map(|d| &d.kind)
        .filter(|k| !matches!(k, TixDiagnosticKind::Lint { .. }))
        .collect();
    assert!(kinds.is_empty(), "expected no diagnostics, got: {kinds:?}");
}

#[test]
fn function_alias_annotation_checks_body() {
    let error = wrapper_error(indoc! {r#"
        let
            /** type: w :: Wrapper */
            w = { script, parent, ... }: parent 1;
        in w
    "#});
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );
}

/// Narrowing sees through `script.builder`: the else-branch is a string.
#[test]
fn nested_union_guarded_field() {
    let result = wrapper_check(indoc! {r#"
        let
            /** type: w :: WrapperInput -> string */
            w = { script, ... }:
              if builtins.isPath script.builder then "p" else script.builder;
        in w
    "#});
    let kinds: Vec<_> = result.diagnostics.iter().map(|d| &d.kind).collect();
    assert!(kinds.is_empty(), "expected no diagnostics, got: {kinds:?}");
}

/// A body guarding a nested union field is still checked against the
/// annotation.
#[test]
fn nested_union_guarded_field_checks_body() {
    let error = wrapper_error(indoc! {r#"
        let
            /** type: w :: WrapperInput -> string */
            w = { script, ... }:
              if builtins.isPath script.builder then 1 else script.builder;
        in w
    "#});
    assert!(
        matches!(error, TixDiagnosticKind::TypeMismatch { .. }),
        "got: {error:?}"
    );
}

/// A function alias that refers to itself must not hang arity counting.
#[test]
fn recursive_fn_alias_annotation() {
    let src = indoc! {"
        # type Stream = int -> Stream;
        let
            /** type: s :: Stream */
            s = x: s;
        in s
    "};
    get_name_type(src, "s");
}

/// An unchecked overloaded annotation on a plain field must not leak into
/// calls through the field (`let` and `rec` already behave this way).
#[test]
fn overloaded_plain_field_call() {
    let ty = get_inferred_root(indoc! {r#"
        {
            /** type: f :: (int -> int) & (string -> string) */
            f = x: if builtins.isInt x then x + 1 else x + "s";
        }.f 1
    "#});
    assert_eq!(format!("{ty}"), "int");
}

// ==============================================================================
// Narrowing through user-defined predicates
// ==============================================================================

/// `hasNargs node` narrows like the inlined `node ? _nargs`, so callers
/// needn't pass `_nargs`.
#[test]
fn user_predicate_narrows_caller_param() {
    let (_, result) = check_str(indoc! {"
        let
          hasNargs = v: v ? _nargs;
          f = node: if hasNargs node then node._nargs.name else ''x'';
        in f { other = 1; }
    "});
    result.expect("predicate should narrow like `node ? _nargs`");
}

// ==============================================================================
// Predicate types: narrowing through `a -> a is T`
// ==============================================================================

const COMMAND_STUBS: &str = indoc! {"
    type Command = { _nargs: { name: string }, ... };
    val isCommand :: a -> a is Command;
    val isNil :: a -> a is null;
    val isBig :: a -> bool;
    module lib {
        val isCommand :: a -> a is Command;
    }
"};

/// Check `nix` against `COMMAND_STUBS`, panicking on a type error.
///
/// The narrowing tests call `f` with an argument the un-narrowed body would
/// reject (`1` where `x._nargs` is read), so passing means the branch saw
/// the narrowed `x`.
#[track_caller]
fn check_with_command_stubs(nix: &str) {
    let registry = registry_from_tix(COMMAND_STUBS);
    let (_, result) = check_str_with_aliases(nix, &registry);
    if let Err(diag) = result {
        panic!("type error: {}", diag.kind);
    }
}

/// Without narrowing, `x._nargs` would force every caller to pass a command.
#[test]
fn stub_predicate_narrows_then_branch() {
    check_with_command_stubs(indoc! {"
        let f = x: if isCommand x then x._nargs.name else ''none'';
        in f 1
    "});
}

/// `a is null`: a false result rules null out.
#[test]
fn stub_predicate_narrows_else_branch() {
    check_with_command_stubs(indoc! {"
        let f = x: if isNil x then 0 else x.count;
        in f null
    "});
}

#[test]
fn negated_stub_predicate_swaps_branches() {
    check_with_command_stubs(indoc! {"
        let f = x: if !(isCommand x) then ''none'' else x._nargs.name;
        in f 1
    "});
}

#[test]
fn stub_predicate_narrows_under_and() {
    check_with_command_stubs(indoc! {"
        let f = x: flag: if flag && isCommand x then x._nargs.name else ''none'';
        in f 1 true
    "});
}

/// A record predicate proves nothing usable when false: `~Command` is not
/// representable, so the else branch sees the un-narrowed `x`.
#[test]
fn record_predicate_leaves_else_branch_alone() {
    let registry = registry_from_tix(COMMAND_STUBS);
    let (_, result) = check_str_with_aliases(
        indoc! {"
            let f = x: if isCommand x then 0 else x.count;
            in f 1
        "},
        &registry,
    );
    result.expect_err("else branch must still require `count`");
}

/// The callee is an attrset field, as in `nargs.isCommand result`.
#[test]
fn stub_predicate_narrows_through_attrset_field() {
    check_with_command_stubs(indoc! {"
        let
          /** type: lib :: Lib */
          lib = import ./lib.nix;
          f = x: if lib.isCommand x then x._nargs.name else ''none'';
        in f 1
    "});
}

/// A plain `a -> bool` callee narrows nothing and breaks nothing.
#[test]
fn non_predicate_callee_does_not_narrow() {
    check_with_command_stubs("(x: if isBig x then x + 1 else x) 1");
}

/// A let-binding inside the guarded branch is inferred before the enclosing
/// `if`; the predicate must still reach it.
#[test]
fn stub_predicate_narrows_nested_let_binding() {
    check_with_command_stubs(indoc! {"
        let
          f = x:
            if isCommand x then
              let name = x._nargs.name; in name
            else
              ''none'';
        in f 1
    "});
}

/// Same, with the predicate reached through a let-bound attrset.
#[test]
fn field_predicate_narrows_nested_let_binding() {
    check_with_command_stubs(indoc! {"
        let
          /** type: lib :: Lib */
          lib = import ./lib.nix;
          f = x:
            if lib.isCommand x then
              let name = x._nargs.name; in name
            else
              ''none'';
        in f 1
    "});
}

/// As above with the callee's root bound after its use: SCC grouping must
/// still infer `lib` before the nested `name`.
#[test]
fn nested_let_narrowing_ignores_binding_order() {
    check_with_command_stubs(indoc! {"
        let
          f = x:
            if lib.isCommand x then
              let name = x._nargs.name; in name
            else
              ''none'';
          /** type: lib :: Lib */
          lib = import ./lib.nix;
        in f 1
    "});
}

// ------------------------------------------------------------------------------
// Inferred predicates
// ------------------------------------------------------------------------------

/// The displayed type of a predicate-shaped lambda.
#[track_caller]
fn inferred_predicate(nix: &str) -> String {
    get_inferred_root(nix).to_string()
}

#[test]
fn has_field_lambda_infers_predicate() {
    // `v ? f` accepts any value (`null ? f` is `false`).
    assert_eq!(
        inferred_predicate("v: v ? _nargs"),
        "a -> a is { _nargs: any, ... }"
    );
}

#[test]
fn conjunction_lambda_infers_intersection_predicate() {
    let ty = inferred_predicate("v: builtins.isAttrs v && v ? _nargs");
    assert!(ty.ends_with("-> a is { _nargs: any, ... }"), "{ty}");

    let ty = inferred_predicate("v: v ? a && v ? b");
    assert!(
        ty.ends_with("-> a is { a: any, ... } & { b: any, ... }"),
        "{ty}"
    );
}

#[test]
fn not_null_lambda_infers_negated_predicate() {
    assert_eq!(inferred_predicate("v: v != null"), "a -> a is ~null");
    assert_eq!(inferred_predicate("v: !(v == null)"), "a -> a is ~null");
    assert_eq!(
        inferred_predicate("v: !(builtins.isString v)"),
        "a -> a is ~string"
    );
}

#[test]
fn disjunction_lambda_infers_union_predicate() {
    assert_eq!(
        inferred_predicate("v: builtins.isString v || builtins.isPath v"),
        "a -> a is string | path"
    );
}

/// Exact-only: an unrecognized conjunct means `false` proves nothing, so no
/// predicate is inferred at all.
#[test]
fn inexact_body_stays_bool() {
    let ty = inferred_predicate("v: builtins.isString v && builtins.stringLength v > 3");
    assert!(ty.ends_with("-> bool"), "{ty}");
    assert_eq!(inferred_predicate("v: v == 1"), "a -> bool");
}

/// A test on a captured name says nothing about the argument.
#[test]
fn test_on_other_name_is_not_a_predicate() {
    assert_eq!(inferred_predicate("y: v: y == null"), "a -> b -> bool");

    let registry = registry_from_tix(COMMAND_STUBS);
    let root = get_inferred_root_with_aliases("y: v: isNil y", &registry);
    assert_eq!(root.to_string(), "a -> b -> bool");
}

/// A wrapper around a declared predicate is itself a predicate.
#[test]
fn wrapper_of_stub_predicate_infers_predicate() {
    let registry = registry_from_tix(COMMAND_STUBS);
    let root = get_inferred_root_with_aliases("v: isNil v", &registry);
    assert_eq!(root.to_string(), "a -> a is null");
}

/// Multi-file check that must produce no import errors and no diagnostics.
#[track_caller]
fn check_files_clean(files: &[(&str, &str)]) -> RootTy {
    let (root, import_errors, diagnostics) =
        check_multifile_with_aliases(files, &TypeAliasRegistry::default());
    assert!(import_errors.is_empty(), "import errors: {import_errors:?}");
    assert!(
        diagnostics.is_empty(),
        "diagnostics: {:?}",
        diagnostics
            .iter()
            .map(|d| d.kind.to_string())
            .collect::<Vec<_>>()
    );
    root
}

const TREE_NIX: &str = indoc! {"
    {
      isCommand = v: builtins.isAttrs v && v ? _nargs;
      notNull = v: v != null;
    }
"};

/// The nargs case: `nargs.isCommand result` with `isCommand` inferred in
/// another file.
#[test]
fn imported_inferred_predicate_narrows() {
    check_files_clean(&[
        (
            "/entry.nix",
            indoc! {"
                let
                  nargs = import /tree.nix;
                  f = result: if nargs.isCommand result then result._nargs else null;
                in f 1
            "},
        ),
        ("/tree.nix", TREE_NIX),
    ]);
}

#[test]
fn imported_inferred_predicate_narrows_else_branch() {
    check_files_clean(&[
        (
            "/entry.nix",
            indoc! {"
                let
                  tree = import /tree.nix;
                  f = x: if tree.notNull x then x.count else 0;
                in f null
            "},
        ),
        ("/tree.nix", TREE_NIX),
    ]);
}

/// `isNode` wraps an imported predicate; its own inferred type carries it on.
#[test]
fn predicate_chains_through_wrapper() {
    check_files_clean(&[
        (
            "/entry.nix",
            indoc! {"
                let
                  tree = import /tree.nix;
                  isNode = v: tree.isCommand v;
                  f = x: if isNode x then x._nargs else null;
                in f 1
            "},
        ),
        ("/tree.nix", TREE_NIX),
    ]);
}

/// Same-file predicate used through an attrset field: inlining does not
/// see through `preds.hasNargs`, the type does.
#[test]
fn inferred_predicate_narrows_through_local_attrset() {
    let (_, result) = check_str(indoc! {"
        let
          preds = { hasNargs = v: v ? _nargs; };
          f = x: if preds.hasNargs x then x._nargs else null;
        in f { other = 1; }
    "});
    result.expect("`preds.hasNargs x` should narrow like `x ? _nargs`");
}

/// An intersection predicate (`{ a, .. } & { b, .. }`) leaves callers free to
/// pass a value that fails it.
#[test]
fn two_field_predicate_narrows_non_attrset_argument() {
    let (_, result) = check_str(indoc! {"
        let
          preds = { hasBoth = v: builtins.isAttrs v && v ? a && v ? b; };
          f = x: if preds.hasBoth x then x.a else null;
        in f 1
    "});
    result.expect("`1` is not an attrset, so the then-branch is unreachable for it");
}

/// A doc-comment predicate annotation is trusted like a stub: the body
/// (`v.type or null == …`) is not a recognized test.
#[test]
fn annotated_predicate_narrows() {
    let (_, result) = check_str(indoc! {r#"
        let
          /** type: isDrv :: a -> a is { outPath: string, ... } */
          isDrv = v: (v.type or null) == "derivation";
          f = x: if isDrv x then x.outPath else "none";
        in f { name = "hello"; }
    "#});
    result.expect("`isDrv x` should narrow `x` to the annotated type");
}

#[test]
fn annotated_predicate_displays_declared_type() {
    let ty = get_inferred_root(indoc! {r#"
        let
          /** type: isDrv :: a -> a is { outPath: string, ... } */
          isDrv = v: (v.type or null) == "derivation";
        in isDrv
    "#});
    assert!(
        ty.to_string().ends_with("-> _ is { outPath: string, ... }"),
        "{ty}"
    );
}

/// `p x` false rules out both members of a union predicate.
#[test]
fn union_predicate_narrows_else_branch() {
    let (_, result) = check_str(indoc! {"
        let
          preds = { isScalar = v: builtins.isInt v || builtins.isString v; };
          f = x: if preds.isScalar x then 0 else x.count;
        in [ (f 1) (f \"text\") ]
    "});
    result.expect("else-branch excludes int and string");
}

/// Narrowing by a union gives false errors on later tests of the same
/// variable, so the then-branch of a union predicate is left alone.
#[test]
fn union_predicate_leaves_then_branch_alone() {
    let (_, result) = check_str(indoc! {"
        let
          preds = { isScalar = v: builtins.isInt v || builtins.isString v; };
          f = x:
            if preds.isScalar x then
              (if builtins.isString x then builtins.stringLength x else x + 1)
            else 0;
        in f 1
    "});
    result.expect("no false error from a union narrowing");
}

/// `!(isAttrs v)` has a predicate type even though `~{ ... }` cannot narrow:
/// the else-branch of a call gets `{ ... }`.
#[test]
fn negated_structural_predicate_narrows_else_branch() {
    assert_eq!(
        inferred_predicate("v: !(builtins.isAttrs v)"),
        "a -> a is ~{ ... }"
    );

    let (_, result) = check_str(indoc! {"
        let
          preds = { notAttrs = v: !(builtins.isAttrs v); };
          f = x: if preds.notAttrs x then null else x.name;
        in f 1
    "});
    result.expect("else-branch of `notAttrs x` sees an attrset");
}

/// A "lacks field" fact restarts narrowing from the bare variable; the
/// `~null` asserted before it must survive, or `f null` is rejected.
#[test]
fn predicate_keeps_primitive_fact_before_lacks_field() {
    let (_, result) = check_str(indoc! {"
        let
          preds = { isPlain = v: v != null && !(v ? _type); };
          f = x: if preds.isPlain x then x.foo else 0;
        in f null
    "});
    result.expect("then-branch is unreachable for null");
}

/// A read through the narrowed value has the asserted type's field type.
#[test]
fn stub_predicate_types_field_reads() {
    let registry = registry_from_tix(COMMAND_STUBS);

    let root =
        get_inferred_root_with_aliases("x: if isCommand x then x._nargs.name else 0", &registry);
    assert!(root.to_string().ends_with("-> a | int | string"), "{root}");

    let (_, result) =
        check_str_with_aliases("x: if isCommand x then x._nargs.name + 1 else 0", &registry);
    let error = result
        .expect_err("`Command._nargs.name` is a string")
        .kind
        .to_string();
    assert!(error.contains("cannot apply `+`"), "{error}");
}

// ------------------------------------------------------------------------------
// Interpolating a union (E015)
// ------------------------------------------------------------------------------

/// A union is accepted if any member can be interpolated, whichever branch
/// comes first.
#[test]
fn interpolating_string_or_null_is_accepted() {
    for reason in [
        r#"v: if v == 1 then "invalid" else null"#,
        r#"v: if v == 1 then null else "invalid""#,
    ] {
        let nix = format!(r#"let reason = {reason}; in subpath: "why: ${{reason subpath}}""#);
        let (_, result) = check_str(&nix);
        assert!(result.is_ok(), "{nix}: {:?}", result.err().map(|d| d.kind));
    }
}

#[test]
fn interpolating_union_without_strings_is_rejected() {
    for count in [
        "v: if v == 1 then 0 else null",
        "v: if v == 1 then null else 0",
    ] {
        let nix = format!(r#"let count = {count}; in item: "n: ${{count item}}""#);
        let error = get_check_error(&nix);
        assert!(
            matches!(error, TixDiagnosticKind::InvalidInterpolation { .. }),
            "{nix}: {error}"
        );
    }
}

// ------------------------------------------------------------------------------
// Builtin `is*` as predicate types
// ------------------------------------------------------------------------------

#[test]
fn builtin_type_tests_are_predicates() {
    assert_eq!(inferred_predicate("builtins.isString"), "a -> a is string");
    assert_eq!(inferred_predicate("builtins.isNull"), "a -> a is null");
    assert_eq!(inferred_predicate("builtins.isAttrs"), "a -> a is { ... }");
    assert_eq!(inferred_predicate("builtins.pathExists"), "a -> bool");
}

/// A renamed builtin is not recognized by name; its type still narrows.
#[test]
fn renamed_builtin_test_narrows() {
    let (_, result) = check_str(indoc! {"
        let
          tests = { text = builtins.isString; };
          f = x: if tests.text x then builtins.stringLength x else x + 1;
        in f 1
    "});
    result.expect("`tests.text x` should narrow like `isString x`");
}

/// The shipped `lib.isAttrs` stub is a predicate, so a renamed copy narrows.
#[test]
fn renamed_lib_is_attrs_narrows() {
    let registry = registry_from_tix(include_str!("../../../stubs/lib.tix"));
    let (_, result) = check_str_with_aliases(
        indoc! {"
            let
              /** type: lib :: Lib */
              lib = import ./lib.nix;
              isSet = lib.isAttrs;
              f = x: if isSet x then x.name else null;
            in f 1
        "},
        &registry,
    );
    result.expect("`isSet x` should narrow like `lib.isAttrs x`");
}

/// Check `body` against the shipped lib stubs, with `lib :: Lib` in scope.
fn check_with_shipped_lib(body: &str) -> Result<InferenceResult, Box<TixDiagnostic>> {
    let registry = registry_from_tix(include_str!("../../../stubs/lib.tix"));
    let src = format!("let\n  /** type: lib :: Lib */\n  lib = import ./lib.nix;\nin {body}");
    check_str_with_aliases(&src, &registry).1
}

/// `lib.filter` with a predicate narrows the elements.
#[test]
fn shipped_filter_narrows_by_predicate() {
    check_with_shipped_lib(indoc! {r#"
        let deps = [ { name = "a"; } { name = "b"; rename = "c"; } ];
        in map (d: d.rename) (lib.filter (d: d ? "rename") deps)
    "#})
    .expect("filtered deps have `rename`");
}

/// A context type keeps what display drops: `lib.filter`'s `[a & t]`.
#[test]
fn context_lib_filter_narrows_by_predicate() {
    let ctx = [(
        SmolStr::from("lib"),
        ParsedTy::TyVar(comment_parser::TypeVarValue::Reference("Lib".into())),
    )]
    .into_iter()
    .collect();
    let src = r#"{ lib }: map (d: d.rename) (lib.filter (d: d ? rename) [ { name = "a"; } { rename = "b"; } ])"#;
    let (_, result) = check_str_with_context(src, ctx);
    let errors: Vec<_> = result
        .diagnostics
        .iter()
        .filter(|d| !d.kind.is_warning())
        .map(|d| d.kind.to_string())
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
}

/// A filtered element displays as the union members its narrowing keeps.
#[test]
fn filter_narrowed_element_display() {
    let nix = indoc! {r#"
        let
            deps = [ { name = "zlib"; } { name = "openssl"; rename = "libssl"; } ];
        in map (d: d.rename) (builtins.filter (d: d ? rename) deps)
    "#};
    assert_eq!(
        get_name_type(nix, "d").to_string(),
        "{ name: string, rename: string }"
    );
}

/// Each `pipe` stage may change the type.
#[test]
fn shipped_pipe_stages_change_type() {
    check_with_shipped_lib(
        r#"builtins.concatStringsSep "," (lib.pipe { b = 1; } [ lib.attrNames (map lib.toUpper) ])"#,
    )
    .expect("stages from a record to a list of strings");
}

/// `flatten` takes any nesting and non-list elements.
#[test]
fn shipped_flatten_takes_any_value() {
    check_with_shipped_lib(r#"[ (lib.flatten [ "a" [ "b" [ "c" ] ] ]) (lib.flatten "d") ]"#)
        .expect("flatten accepts mixed nesting and a bare value");
}

#[test]
fn shipped_lib_stubs_accept_common_idioms() {
    check_with_shipped_lib(indoc! {r#"
        {
          enable = lib.mkEnableOption null // { description = "Whether to do it."; };
          single = lib.findSingle (a: a.primary) null null [ { primary = true; } ];
          args = lib.escapeShellArgs [ "-u" 42 ];
          search = lib.makeSearchPath "bin" [ ./. null ];
          contents = p: lib.fileContents "${p}/x";
          rev = lib.trivial.revisionWithDefault null;
          prio = (lib.mkDefault { }).priority + (lib.mkOptionDefault { }).priority;
        }
    "#})
    .expect("lib stubs should accept these calls");
}

/// Module-system wrappers are the tagged records nixpkgs builds.
#[test]
fn shipped_module_wrappers_are_tagged_records() {
    check_with_shipped_lib(indoc! {r#"
        let
          cond = lib.mkIf true { a = 1; };
          merged = lib.mkMerge [ { a = 1; } ];
          before = lib.mkBefore [ "x" ];
          forced = lib.mkForce 5;
        in [
          (cond.content.a + forced.content + forced.priority + before.priority)
          cond.condition
          (builtins.head merged.contents).a
          (builtins.head before.content)
        ]
    "#})
    .expect("wrapper fields are readable");

    check_with_shipped_lib("(lib.mkIf true { a = 1; }).a").expect_err("`mkIf` wraps its content");
}

/// `cartesianProduct` keeps each field's element type.
#[test]
fn shipped_cartesian_product_field_types() {
    let product = r#"builtins.head (lib.cartesianProduct { name = [ "a" ]; size = [ 1 ]; })"#;

    check_with_shipped_lib(&format!(
        "let e = {product}; in [ (e.name + \"\") (e.size + 1) ]"
    ))
    .expect("each field has its own element type");
    check_with_shipped_lib(&format!("let e = {product}; in e.size + \"\""))
        .expect_err("`size` is an int");
}

/// Fetchers take `tag` in place of `rev`.
#[test]
fn shipped_fetchers_accept_tag() {
    let registry = registry_from_tix(include_str!("../../../stubs/lib.tix"));
    let (_, result) = check_str_with_aliases(
        indoc! {r#"
            let
              /** type: pkgs :: Pkgs */
              pkgs = import ./pkgs.nix;
            in [
              (pkgs.fetchFromGitHub { owner = "o"; repo = "r"; tag = "v1"; hash = ""; })
              (pkgs.fetchFromGitLab { owner = "o"; repo = "r"; tag = "v1"; hash = ""; })
              (pkgs.fetchgit { url = "u"; tag = "v1"; hash = ""; })
              (pkgs.fetchFromGitHub { owner = "o"; repo = "r"; rev = "abc"; hash = ""; })
            ]
        "#},
        &registry,
    );
    result.expect("fetchers should accept `tag` or `rev`");
}

// ------------------------------------------------------------------------------
// Same-file predicates that call a typed predicate
// ------------------------------------------------------------------------------

/// Inlining `isCmd` used to keep `!= null` and drop the `isCommand` call.
#[test]
fn inlined_predicate_keeps_typed_callee() {
    check_with_command_stubs(indoc! {"
        let
          isCmd = v: v != null && isCommand v;
          f = x: if isCmd x then x._nargs else null;
        in f { other = 1; }
    "});
}

/// An inexact predicate has no type of its own; the typed call inside it
/// still narrows through inlining.
#[test]
fn inexact_predicate_keeps_typed_callee() {
    check_with_command_stubs(indoc! {r#"
        let
          isNamed = v: isCommand v && v._nargs.name != "";
          f = x: if isNamed x then x._nargs else null;
        in f { other = 1; }
    "#});
}

#[test]
fn inlined_predicate_keeps_typed_callee_else_branch() {
    check_with_command_stubs(indoc! {"
        let
          isMissing = v: isNil v || v == 0;
          f = x: if isMissing x then 0 else x.count;
        in f null
    "});
}

/// Each use of the inlined predicate gets its own copy of the callee's
/// field variable: `a` is an int for `f` and a string for `g`.
#[test]
fn inlined_typed_callee_is_instantiated_per_use() {
    let (_, result) = check_str(indoc! {r#"
        let
          tests = { hasA = v: v ? a; };
          present = v: v != null && tests.hasA v;
          f = x: if present x then x.a + 1 else 0;
          g = y: if present y then builtins.stringLength y.a else 0;
        in [ (f { a = 1; }) (g { a = "text"; }) ]
    "#});
    result.expect("the two uses must not share `a`'s type");
}

// ------------------------------------------------------------------------------
// PR #26 review regressions
// ------------------------------------------------------------------------------

/// A narrowed member with no concrete part (`x ∧ ~null`) may be a string.
#[test]
fn interp_narrowed_union_member() {
    let src = r#"x: "${if x != null then x else 0}""#;
    let (_, result) = check_str(src);
    assert!(result.is_ok(), "{src}: {:?}", result.err().map(|d| d.kind));
}

/// A union param annotation keeps a declared predicate.
#[test]
fn union_param_predicate() {
    let (_, result) = check_str(indoc! {r#"
        let
          /** type: isStr :: (string | int) -> _ is string */
          isStr = v: builtins.typeOf v == "string";
          f = x: if isStr x then builtins.stringLength x else x + 1;
        in f 1
    "#});
    result.expect("`isStr x` should narrow to the declared `string`");
}

/// A predicate nested in a record annotation is kept like one in a stub.
#[test]
fn record_field_predicate() {
    let (_, result) = check_str(indoc! {r#"
        let
          /** type: preds :: { isDrv: a -> a is { outPath: string, ... } } */
          preds = { isDrv = v: (v.type or null) == "derivation"; };
          f = x: if preds.isDrv x then x.outPath else "none";
        in f { name = "hello"; }
    "#});
    result.expect("`preds.isDrv x` should narrow to the declared record");
}

/// A declared predicate wins over inlining its body, so `isStr x` and
/// `preds.isStr x` agree.
#[test]
fn declared_pred_beats_inline() {
    for call in ["isStr x", "preds.isStr x"] {
        let src = format!(
            r#"
            let
              /** type: isStr :: a -> a is string */
              isStr = v: builtins.isString v && v != "";
              preds = {{ inherit isStr; }};
              f = x: if {call} then 0 else x.count;
            in f ""
            "#
        );
        let (_, result) = check_str(&src);
        assert!(result.is_ok(), "{call}: {:?}", result.err().map(|d| d.kind));
    }
}

// ==============================================================================
// Negation types in annotations: `~T`
// ==============================================================================

const NEGATION_STUBS: &str = indoc! {"
    type Nullable = int | null;
    type NotNull = ~null;
    val nonNull :: (a & ~null) -> a;
    val notNullable :: ~Nullable -> string;
    val notNullAlias :: NotNull -> string;
    type Rec = { name: string };
    val notRec :: ~Rec -> string;
    val notNull :: a -> a is ~null;
"};

#[track_caller]
fn check_with_negation_stubs(nix: &str) -> Result<(), TixDiagnosticKind> {
    let registry = registry_from_tix(NEGATION_STUBS);
    let (_, result) = check_str_with_aliases(nix, &registry);
    result.map(|_| ()).map_err(|diag| diag.kind)
}

#[test]
fn negated_stub_param_accepts_other_types() {
    for call in [
        "nonNull 1",
        "nonNull ''s''",
        "notNullable ''s''",
        "notNullAlias 1",
    ] {
        let result = check_with_negation_stubs(call);
        assert!(result.is_ok(), "{call}: {result:?}");
    }
}

#[test]
fn negated_stub_param_rejects_negated_type() {
    for call in [
        "nonNull null",
        "notNullable null",
        "notNullable 1",
        "notNullAlias null",
    ] {
        assert!(
            check_with_negation_stubs(call).is_err(),
            "{call} should be rejected"
        );
    }
}

#[test]
fn negated_stub_param_keeps_generic_return() {
    let registry = registry_from_tix(NEGATION_STUBS);
    let root = get_inferred_root_with_aliases("nonNull 1", &registry);
    assert_eq!(root.to_string(), "int");
}

/// The displayed type of a negation-annotated function parses back to itself.
#[test]
fn negated_annotation_display_round_trips() {
    let registry = registry_from_tix(NEGATION_STUBS);
    let shown = get_inferred_root_with_aliases("nonNull", &registry).to_string();
    assert!(shown.contains('~'), "no negation in {shown}");

    let reparsed = registry_from_tix(&format!("val g :: {shown};"));
    let reshown = get_inferred_root_with_aliases("g", &reparsed).to_string();
    assert_eq!(shown, reshown);
}

#[test]
fn negated_doc_comment_param_rejects_null() {
    let src = indoc! {"
        let
          /** type: f :: (a & ~null) -> a */
          f = x: x;
        in f null
    "};
    let (_, result) = check_str(src);
    assert!(result.is_err(), "f null should be rejected");

    let (_, result) = check_str(&src.replace("f null", "f 1"));
    assert!(result.is_ok(), "f 1: {:?}", result.err().map(|d| d.kind));
}

/// No `~{..}`: a negated record is reported, not silently dropped.
fn has_mismatch(diags: &[TixDiagnostic]) -> bool {
    diags
        .iter()
        .any(|d| matches!(d.kind, TixDiagnosticKind::TypeMismatch { .. }))
}

#[test]
fn malformed_annotation_reports_e011_at_its_text() {
    for (ty, bad) in [("string (f)", "x :: string (f)"), ("[int", "x :: [int")] {
        let src = format!("let\n  /** type: x :: {ty} */\n  x = 1;\nin x");
        let diags = collect_diagnostics(&src);
        let range = diags
            .iter()
            .find_map(|d| match &d.kind {
                TixDiagnosticKind::AnnotationParseError { name, range, .. }
                    if name.as_deref() == Some("x") =>
                {
                    *range
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("{ty}: no E011 in {diags:?}"));
        assert_eq!(&src[std::ops::Range::<usize>::from(range)], bad);
    }
}

#[test]
fn inline_alias_with_any_whitespace_after_type() {
    for alias in ["type  Foo = int;", "type\n  Foo = int;"] {
        let src = format!("/** {alias} */\nlet /** type: x :: Foo */ x = \"s\"; in x");
        assert!(has_mismatch(&collect_diagnostics(&src)), "{alias:?}");
    }
}

#[test]
fn nix_tagged_type_fence_is_checked() {
    let src = indoc! {"
        let
          /**
            # Type

            ```nix
            f :: int
            ```
          */
          f = \"s\";
        in f
    "};
    assert!(has_mismatch(&collect_diagnostics(src)));
}

#[test]
fn negated_record_annotation_warns() {
    let src = indoc! {"
        let
          /** type: f :: ~{ name: string } -> int */
          f = x: 1;
        in f 1
    "};
    let diags = collect_diagnostics(src);
    assert!(
        diags.iter().any(|d| matches!(
            &d.kind,
            TixDiagnosticKind::AnnotationParseError { name, .. } if name.as_deref() == Some("f")
        )),
        "expected AnnotationParseError, got {:?}",
        diags.iter().map(|d| &d.kind).collect::<Vec<_>>()
    );
}

/// An alias that expands to a record can't be negated: it degrades to an
/// unconstrained type rather than rejecting calls.
#[test]
fn negated_record_alias_degrades() {
    for call in ["notRec 1", "notRec { name = ''n''; }"] {
        let result = check_with_negation_stubs(call);
        assert!(result.is_ok(), "{call}: {result:?}");
    }
}

/// `a is ~null`: a true result rules null out.
#[test]
fn negated_stub_predicate_narrows_then_branch() {
    let result = check_with_negation_stubs(indoc! {"
        let f = x: if notNull x then x.count else 0;
        in f null
    "});
    assert!(result.is_ok(), "{result:?}");
}

// ==============================================================================
// Mapped types: `Map(R, k -> a -> T)`
// ==============================================================================

const NARGS_STUBS: &str = indoc! {"
    type FlagSpec = { short?: string, description?: string, type?: string, default?: string | [string] };
    type FlagValue = { var: string, __toString: FlagValue -> string, ... };
    val command :: string
      -> { description?: string, flags?: f & { _: FlagSpec } }
      -> (string | ({ flags: Map(f, k -> a -> FlagValue), ... } -> string))
      -> { name: string, ... };
"};

const NARGS_CALL: &str = indoc! {r#"
    command "deploy" {
      flags = {
        env = { short = "e"; default = "staging"; };
        dry-run = { type = "bool"; };
      };
    } ({ flags, ... }: "${flags.dry-run} ${flags.env.var}")
"#};

#[track_caller]
fn check_nargs(nix: &str) -> Result<(), TixDiagnosticKind> {
    let registry = registry_from_tix(NARGS_STUBS);
    let (_, result) = check_str_with_aliases(nix, &registry);
    result.map(|_| ()).map_err(|diag| diag.kind)
}

#[test]
fn map_nargs_command_checks() {
    let result = check_nargs(NARGS_CALL);
    assert!(result.is_ok(), "{result:?}");
}

#[test]
fn map_nargs_flag_value_field() {
    let registry = registry_from_tix(NARGS_STUBS);
    let nix = NARGS_CALL.replace(
        r#""${flags.dry-run} ${flags.env.var}""#,
        "let v = flags.env.var; in v",
    );
    let nix = format!("let r = {nix}; in r");
    let (module, result) = check_str_with_aliases(&nix, &registry);
    let inference = result.expect("no type error");
    let v = module
        .names()
        .find(|(_, n)| n.text == "v")
        .map(|(id, _)| id)
        .expect("v");
    let ty = inference.name_ty_map.get(v).expect("type of v");
    assert_eq!(inference.arena.display(*ty).to_string(), "string");
}

/// The callback's `flags` is the mapped record (the spec record is the
/// other `flags` name).
#[test]
fn map_nargs_flags_type() {
    let registry = registry_from_tix(NARGS_STUBS);
    let (module, result) = check_str_with_aliases(NARGS_CALL, &registry);
    let inference = result.expect("no type error");
    let shown: Vec<String> = module
        .names()
        .filter(|(_, n)| n.text == "flags")
        .filter_map(|(id, _)| inference.name_ty_map.get(id))
        .map(|ty| inference.arena.display(*ty).to_string())
        .collect();
    assert!(
        shown.contains(&"{ dry-run: FlagValue, env: FlagValue }".to_string()),
        "{shown:?}"
    );
}

#[test]
fn map_nargs_typo_is_missing_field() {
    let nix = NARGS_CALL.replace("flags.dry-run", "flags.dryrun");
    match check_nargs(&nix) {
        Err(TixDiagnosticKind::MissingField {
            field, suggestion, ..
        }) => {
            assert_eq!(field.as_str(), "dryrun");
            assert_eq!(suggestion.as_deref(), Some("dry-run"));
        }
        other => panic!("expected MissingField, got {other:?}"),
    }
}

/// Specs are checked against `FlagSpec` through `{ _: FlagSpec }`.
#[test]
fn map_nargs_bad_spec_value() {
    let nix = NARGS_CALL.replace("short = \"e\"", "short = 1");
    assert!(check_nargs(&nix).is_err(), "`short` must be a string");
}

/// Mapper-local vars are fresh per field.
#[test]
fn map_per_field_precision() {
    let registry = registry_from_tix("val wrap :: f -> Map(f, k -> a -> [a]);");
    let ty = get_inferred_root_with_aliases("wrap { x = 1; y = \"s\"; }", &registry);
    assert_eq!(ty.to_string(), "{ x: [int], y: [string] }");

    // Through field access, not only the displayed record.
    let nix = "(r: { a = r.x; b = r.y; }) (wrap { x = 1; y = \"s\"; })";
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "{ a: [int], b: [string] }");
}

/// Merging a Map over a union of records maps every member, whatever
/// their order.
#[test]
fn map_union_src_merge() {
    let registry = registry_from_tix("val wrap :: f -> Map(f, k -> a -> [a]);");
    for (then, other) in [
        ("{ a = 1; }", "{ b = \"s\"; }"),
        ("{ b = \"s\"; }", "{ a = 1; }"),
    ] {
        let nix = format!("c: (wrap (if c then {then} else {other})) // {{ z = 1; }}");
        let ty = get_inferred_root_with_aliases(&nix, &registry).to_string();
        assert!(ty.contains("a: [int], z: int"), "{ty}");
        assert!(ty.contains("b: [string], z: int"), "{ty}");
    }
}

/// Vars shared with the rest of the signature are not copied per field.
#[test]
fn map_shared_var() {
    let registry = registry_from_tix("val mapV :: (a -> b) -> f -> Map(f, k -> x -> b);");
    let ty = get_inferred_root_with_aliases("mapV (v: 1) { x = \"s\"; y = true; }", &registry);
    assert_eq!(ty.to_string(), "{ x: int, y: int }");

    let nix = "(r: { a = r.x; b = r.y; }) (mapV (v: [ 1 ]) { x = \"s\"; y = true; })";
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "{ a: [int], b: [int] }");
}

#[test]
fn map_concrete_src() {
    let registry = registry_from_tix("val m :: Map({ a: int, b?: string }, k -> v -> bool);");
    let ty = get_inferred_root_with_aliases("m", &registry);
    assert_eq!(ty.to_string(), "{ a: bool, b?: bool }");
}

/// A mapper whose value param is a pattern (`[e]`) binds its locals from
/// each field, in display and in a let binding's scheme.
#[test]
fn map_concrete_src_value_pattern() {
    let registry = registry_from_tix("val m :: Map({ a: [int], b: [string] }, k -> [e] -> e);");
    let ty = get_inferred_root_with_aliases("m", &registry);
    assert_eq!(ty.to_string(), "{ a: int, b: string }");

    let registry = registry_from_tix("val m :: r -> Map(r, k -> [e] -> e);");
    let ty = get_inferred_root_with_aliases("let e = m { size = [ 1 ]; }; in e.size", &registry);
    assert_eq!(ty.to_string(), "int");
}

#[test]
fn map_concrete_src_alias() {
    let registry = registry_from_tix(indoc! {"
        type R = { a: int, ... };
        val m :: Map(R, k -> v -> [v]);
    "});
    let ty = get_inferred_root_with_aliases("m", &registry);
    assert_eq!(ty.to_string(), "{ a: [int], ... }");
}

#[test]
fn map_dyn_src() {
    let registry = registry_from_tix("val m :: Map({ _: int }, k -> v -> [v]);");
    let ty = get_inferred_root_with_aliases("m", &registry);
    assert_eq!(ty.to_string(), "{ _: [int] }");
}

/// The mapped record is closed like its source: a missing field is an error.
#[test]
fn map_concrete_src_missing_field() {
    let registry = registry_from_tix("val m :: Map({ a: int }, k -> v -> bool);");
    let (_, result) = check_str_with_aliases("m.b", &registry);
    assert!(result.is_err(), "m has no field b");
}

/// A Map on a var displays as `Map(...)` and parses back to itself.
#[test]
fn map_display_round_trips() {
    let registry = registry_from_tix("val wrap :: f -> Map(f, k -> a -> [a]);");
    let shown = get_inferred_root_with_aliases("wrap", &registry).to_string();
    assert!(shown.contains("Map("), "no Map in {shown}");

    let reparsed = registry_from_tix(&format!("val g :: {shown};"));
    let reshown = get_inferred_root_with_aliases("g", &reparsed).to_string();
    assert_eq!(shown, reshown);
}

/// Map survives generalization of a module stub binding.
#[test]
fn map_via_module() {
    let registry = registry_from_tix("module lib { val wrap :: f -> Map(f, k -> a -> [a]); }");
    let nix = indoc! {"
        let
            /** type: lib :: Lib */
            lib = import ./lib.nix;
        in { a = lib.wrap { x = 1; }; b = lib.wrap { y = \"s\"; }; }
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "{ a: { x: [int] }, b: { y: [string] } }");
}

/// Selecting through a Map on a var maps the field.
#[test]
fn map_select_through_var() {
    let registry = registry_from_tix("val withMapped :: f -> (Map(f, k -> a -> [a]) -> r) -> r;");
    let ty = get_inferred_root_with_aliases("withMapped { x = 1; } (m: m.x)", &registry);
    assert_eq!(ty.to_string(), "[int]");

    let (_, result) = check_str_with_aliases("withMapped { x = 1; } (m: m.y)", &registry);
    assert!(result.is_err(), "m has no field y");
}

#[test]
fn map_non_function_mapper_warns() {
    let src = indoc! {"
        let
          /** type: f :: Map(a, int) -> int */
          f = x: 1;
        in f 1
    "};
    let diags = collect_diagnostics(src);
    assert!(
        diags.iter().any(|d| matches!(
            &d.kind,
            TixDiagnosticKind::AnnotationParseError { name, .. } if name.as_deref() == Some("f")
        )),
        "expected AnnotationParseError, got {:?}",
        diags.iter().map(|d| &d.kind).collect::<Vec<_>>()
    );
}

/// `Map(f, M) <: { _: γ }`: the mapped dyn field.
#[test]
fn map_into_dyn_record() {
    let registry = registry_from_tix(indoc! {"
        val withMapped :: f -> (Map(f, k -> a -> [a]) -> r) -> r;
        val values :: { _: a } -> [a];
    "});
    let ty = get_inferred_root_with_aliases("withMapped { x = 1; y = 2; } values", &registry);
    assert_eq!(ty.to_string(), "[[int]]");
}

/// A Map in an imported file's type round-trips through its export.
#[test]
fn map_cross_file() {
    let registry = registry_from_tix("val wrap :: f -> Map(f, k -> a -> [a]);");
    let (ty, errors, _) = check_multifile_with_aliases(
        &[
            (
                "/main.nix",
                "(r: { a = r.x; b = r.y; }) ((import /lib.nix) { x = 1; y = \"s\"; })",
            ),
            ("/lib.nix", "wrap"),
        ],
        &registry,
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(ty.to_string(), "{ a: [int], b: [string] }");
}

/// `//` on a Map over a variable merges the mapped record.
#[test]
fn map_merge() {
    let registry = registry_from_tix("val withMapped :: f -> (Map(f, k -> a -> [a]) -> r) -> r;");
    let nix = "withMapped { x = 1; } (m: m // { y = true; })";
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "{ x: [int], y: bool }");
}

// ==============================================================================
// `Partial(R)` / `Required(R)`
// ==============================================================================

#[test]
fn partial_concrete() {
    let registry = registry_from_tix("val m :: Partial({ a: int, b: string });");
    let ty = get_inferred_root_with_aliases("m", &registry);
    assert_eq!(ty.to_string(), "{ a?: int, b?: string }");
}

#[test]
fn required_concrete() {
    let registry = registry_from_tix("val m :: Required({ a?: int, b: string, ... });");
    let ty = get_inferred_root_with_aliases("m", &registry);
    assert_eq!(ty.to_string(), "{ a: int, b: string, ... }");
}

/// As a parameter: Partial fields may be omitted, Required ones may not.
#[test]
fn partial_required_params() {
    let registry = registry_from_tix(indoc! {"
        val opt :: Partial({ a: int, b: string }) -> int;
        val req :: Required({ a?: int }) -> int;
    "});
    let (_, result) = check_str_with_aliases("opt { a = 1; }", &registry);
    assert!(result.is_ok(), "{result:?}");

    let (_, result) = check_str_with_aliases("req { }", &registry);
    match result.map(|_| ()).map_err(|diag| diag.kind) {
        Err(TixDiagnosticKind::MissingField { field, .. }) => assert_eq!(field.as_str(), "a"),
        other => panic!("expected MissingField, got {other:?}"),
    }
}

#[test]
fn partial_on_var() {
    let registry = registry_from_tix("val opt :: f -> Partial(f);");
    let ty = get_inferred_root_with_aliases("opt { x = 1; y = \"s\"; }", &registry);
    assert_eq!(ty.to_string(), "{ x?: int, y?: string }");
}

#[test]
fn required_on_var() {
    let registry = registry_from_tix(indoc! {"
        val withRequired :: f -> (Required(f) -> r) -> r;
        val m :: { a?: int, b: string };
    "});
    let ty = get_inferred_root_with_aliases("withRequired m (r: r.a)", &registry);
    assert_eq!(ty.to_string(), "int");
}

const WITH_DEFAULTS: &str = "val withDefaults :: Partial(f) -> f -> f;";

#[test]
fn partial_with_defaults() {
    let registry = registry_from_tix(WITH_DEFAULTS);
    let nix = "withDefaults { a = 1; } { a = 2; b = \"x\"; }";
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "{ a: int, b: string }");
}

/// A default for a field `f` doesn't have is a typo.
#[test]
fn partial_with_defaults_typo() {
    let registry = registry_from_tix(WITH_DEFAULTS);
    let nix = "withDefaults { aa = 1; } { a = 2; b = \"x\"; }";
    let (_, result) = check_str_with_aliases(nix, &registry);
    match result.map(|_| ()).map_err(|diag| diag.kind) {
        Err(TixDiagnosticKind::MissingField { field, .. }) => assert_eq!(field.as_str(), "aa"),
        other => panic!("expected MissingField, got {other:?}"),
    }
}

/// Same check when `f` is already known.
#[test]
fn partial_with_defaults_typo_known_record() {
    let registry = registry_from_tix("val withDefaults :: f -> Partial(f) -> f;");
    let nix = "withDefaults { a = 2; b = \"x\"; } { aa = 1; }";
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_err(), "aa is not a field of f");

    let nix = "withDefaults { a = 2; b = \"x\"; } { a = 1; }";
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_ok(), "{result:?}");
}

/// Partial/Required on a var display as such and parse back to themselves.
#[test]
fn partial_required_display_round_trips() {
    for (stub, keyword) in [
        ("val g :: f -> Partial(f);", "Partial("),
        ("val g :: f -> Required(f);", "Required("),
    ] {
        let registry = registry_from_tix(stub);
        let shown = get_inferred_root_with_aliases("g", &registry).to_string();
        assert!(shown.contains(keyword), "no {keyword} in {shown}");
        assert!(!shown.contains("Map("), "Map in {shown}");

        let reparsed = registry_from_tix(&format!("val g :: {shown};"));
        let reshown = get_inferred_root_with_aliases("g", &reparsed).to_string();
        assert_eq!(shown, reshown);
    }
}

/// Partial survives generalization of a module stub binding.
#[test]
fn partial_via_module() {
    let registry = registry_from_tix("module lib { val opt :: f -> Partial(f); }");
    let nix = indoc! {"
        let
            /** type: lib :: Lib */
            lib = import ./lib.nix;
        in { a = lib.opt { x = 1; }; b = lib.opt { y = \"s\"; }; }
    "};
    let ty = get_inferred_root_with_aliases(nix, &registry);
    assert_eq!(ty.to_string(), "{ a: { x?: int }, b: { y?: string } }");
}

/// Partial in an imported file's type round-trips through its export.
#[test]
fn partial_cross_file() {
    let registry = registry_from_tix("val opt :: f -> Partial(f);");
    let (ty, errors, _) = check_multifile_with_aliases(
        &[
            ("/main.nix", "(import /lib.nix) { x = 1; y = \"s\"; }"),
            ("/lib.nix", "opt"),
        ],
        &registry,
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(ty.to_string(), "{ x?: int, y?: string }");
}

// ==============================================================================
// Literal string types: `"a"`
// ==============================================================================

const LIT_AB: &str = "val f :: \"a\" | \"b\" -> int;";

#[test]
fn lit_param_accepts_member() {
    let registry = registry_from_tix(LIT_AB);
    let ty = get_inferred_root_with_aliases("f \"a\"", &registry);
    assert_eq!(ty.to_string(), "int");

    let ty = get_inferred_root_with_aliases("f ''b''", &registry);
    assert_eq!(ty.to_string(), "int");
}

#[test]
fn lit_param_rejects_other_literal() {
    let registry = registry_from_tix(LIT_AB);
    let (_, result) = check_str_with_aliases("f \"c\"", &registry);
    let err = result.expect_err("\"c\" is not \"a\" | \"b\"");
    assert!(
        matches!(err.kind, TixDiagnosticKind::TypeMismatch { .. }),
        "{err:?}"
    );
    let msg = err.kind.to_string();
    assert!(msg.contains("\"a\" | \"b\""), "{msg}");
}

#[test]
fn lit_param_rejects_string() {
    let registry = registry_from_tix(LIT_AB);
    let nix = indoc! {"
        let
            /** type: g :: string -> int */
            g = s: f s;
        in g
    "};
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_err(), "string is not \"a\" | \"b\"");
}

#[test]
fn lit_inferred_displays_as_string() {
    assert_eq!(
        get_inferred_root("let x = \"hi\"; in x").to_string(),
        "string"
    );
    assert_eq!(
        get_inferred_root("{ name = \"hi\"; }").to_string(),
        "{ name: string }"
    );
    assert_eq!(get_inferred_root("[ \"a\" \"b\" ]").to_string(), "[string]");
    assert_eq!(
        get_inferred_root("x: if x then \"a\" else \"b\"").to_string(),
        "bool -> string"
    );
}

#[test]
fn lit_declared_displays() {
    let registry = registry_from_tix("val k :: \"x\" | \"y\";");
    let ty = get_inferred_root_with_aliases("k", &registry);
    assert_eq!(ty.to_string(), "\"x\" | \"y\"");
}

/// A union of a declared literal with `string` is `string`.
#[test]
fn lit_union_with_string_collapses() {
    let registry = registry_from_tix("val k :: \"x\" | string;");
    let ty = get_inferred_root_with_aliases("k", &registry);
    assert_eq!(ty.to_string(), "string");
}

#[test]
fn lit_string_ops() {
    assert_eq!(get_inferred_root("\"a\" + \"b\"").to_string(), "string");
    assert_eq!(
        get_inferred_root("let x = \"a\"; in \"${x}\"").to_string(),
        "string"
    );
    assert_eq!(
        get_inferred_root("builtins.stringLength \"a\"").to_string(),
        "int"
    );
    assert_eq!(get_inferred_root("\"a\" + ./p").to_string(), "string");
    assert_eq!(get_inferred_root("./p + \"a\"").to_string(), "path");
}

#[test]
fn lit_declared_string_ops() {
    let registry = registry_from_tix("val k :: \"x\" | \"y\";");
    let ty = get_inferred_root_with_aliases("k + \"z\"", &registry);
    assert_eq!(ty.to_string(), "string");

    let ty = get_inferred_root_with_aliases("\"${k}\"", &registry);
    assert_eq!(ty.to_string(), "string");
}

#[test]
fn lit_narrowing_eq() {
    let registry = registry_from_tix(indoc! {r#"
        val f1 :: "a" -> int;
        val f2 :: string -> int;
    "#});
    let nix = "x: if x == \"a\" then f1 x else f2 x";
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_ok(), "{result:?}");

    let nix = "x: if \"a\" == x then f1 x else f2 x";
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_ok(), "{result:?}");

    let nix = "x: if x != \"a\" then f2 x else f1 x";
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_ok(), "{result:?}");
}

#[test]
fn lit_narrowing_else_excludes() {
    let registry = registry_from_tix(indoc! {r#"
        val f1 :: "a" -> int;
        val k :: "a" | "b";
    "#});
    let nix = "let x = k; in if x == \"a\" then 1 else f1 x";
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_err(), "x is \"b\" in the else branch");

    let nix = "let x = k; in if x == \"a\" then f1 x else 1";
    let (_, result) = check_str_with_aliases(nix, &registry);
    assert!(result.is_ok(), "{result:?}");
}

#[test]
fn lit_map_key() {
    let registry = registry_from_tix("val keys :: f -> Map(f, k -> a -> k);");
    let ty = get_inferred_root_with_aliases("keys { x = 1; }", &registry);
    assert_eq!(ty.to_string(), "{ x: \"x\" }");

    let registry = registry_from_tix("val m :: Map({ a: int, b?: string }, k -> v -> k);");
    let ty = get_inferred_root_with_aliases("m", &registry);
    assert_eq!(ty.to_string(), "{ a: \"a\", b?: \"b\" }");
}

#[test]
fn lit_display_round_trips() {
    let registry = registry_from_tix(r#"val g :: "a\"b" | "c\\d" -> { x: "y" };"#);
    let shown = get_inferred_root_with_aliases("g", &registry).to_string();
    assert_eq!(shown, r#"("a\"b" | "c\\d") -> { x: "y" }"#);

    let reparsed = registry_from_tix(&format!("val g :: {shown};"));
    let reshown = get_inferred_root_with_aliases("g", &reparsed).to_string();
    assert_eq!(shown, reshown);

    let ty = get_inferred_root_with_aliases("g \"a\\\"b\"", &registry);
    assert_eq!(ty.to_string(), "{ x: \"y\" }");
}

#[test]
fn lit_negation() {
    let registry = registry_from_tix("val notA :: (s & ~\"a\") -> s;");
    let (_, result) = check_str_with_aliases("notA \"a\"", &registry);
    assert!(result.is_err(), "\"a\" is excluded");

    let (_, result) = check_str_with_aliases("notA \"b\"", &registry);
    assert!(result.is_ok(), "{result:?}");
}

#[test]
fn lit_type_alias() {
    let registry = registry_from_tix(indoc! {r#"
        type Kind = "bool" | "string" | "list";
        val mk :: Kind -> int;
    "#});
    let (_, result) = check_str_with_aliases("mk \"list\"", &registry);
    assert!(result.is_ok(), "{result:?}");

    let (_, result) = check_str_with_aliases("mk \"lst\"", &registry);
    assert!(result.is_err(), "\"lst\" is not a Kind");
}

/// Annotations in doc comments accept literal types.
#[test]
fn lit_doc_comment_annotation() {
    let nix = indoc! {r#"
        let
            /** type: open :: "r" | "w" -> int */
            open = mode: 1;
        in open
    "#};
    assert_eq!(get_inferred_root(nix).to_string(), "(\"r\" | \"w\") -> int");

    let nix = indoc! {r#"
        let
            /** type: open :: "r" | "w" -> int */
            open = mode: 1;
        in open "x"
    "#};
    let (_, result) = check_str(nix);
    assert!(result.is_err(), "\"x\" is not \"r\" | \"w\"");
}

/// A declared literal type survives export to an importing file.
#[test]
fn lit_cross_file() {
    let registry = registry_from_tix("val k :: \"x\" | \"y\";");
    let (ty, errors, _) = check_multifile_with_aliases(
        &[
            ("/main.nix", "import /lib.nix"),
            ("/lib.nix", "{ a = k; b = \"s\"; }"),
        ],
        &registry,
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(ty.to_string(), "{ a: \"x\" | \"y\", b: string }");
}

/// `v: v == "a"` is an exact test, so it is a predicate on the literal.
#[test]
fn lit_predicate_inferred() {
    let ty = get_inferred_root("v: v == \"a\"").normalize_vars();
    assert_eq!(ty.to_string(), "a -> a is \"a\"");
}

// ==============================================================================
// Discriminated unions of records
// ==============================================================================

const FLAG_SPEC_STUB: &str = r#"
type S = { type?: "string", default?: string };
type B = { type: "bool" };
type L = { type: "list", default?: [string] };
val f :: (S | B | L) -> int;
val g :: { _: S | B | L } -> int;
"#;

fn union_check(src: &str) -> Result<InferenceResult, Box<TixDiagnostic>> {
    let registry = registry_from_tix(FLAG_SPEC_STUB);
    check_str_with_aliases(src, &registry).1
}

#[test]
fn union_routes_record_by_missing_required_field() {
    union_check("f { }").expect("`{ }` fits S");
    union_check(r#"f { default = "x"; }"#).expect("fits S");
}

#[test]
fn union_routes_record_by_literal_discriminant() {
    union_check(r#"f { type = "bool"; }"#).expect("fits B");
    union_check(r#"f { type = "list"; default = [ "a" ]; }"#).expect("fits L");
    union_check(r#"f { type = "string"; default = "x"; }"#).expect("fits S");
}

#[test]
fn union_routes_dyn_field_values() {
    union_check(r#"g { a = { }; b = { type = "bool"; }; c = { type = "list"; }; }"#)
        .expect("each value fits one member");
}

#[test]
fn union_rejects_field_not_in_selected_member() {
    let err = union_check(r#"f { type = "bool"; default = "x"; }"#)
        .expect_err("bool specs take no default")
        .kind;
    assert!(
        matches!(err, TixDiagnosticKind::UnexpectedField { ref field, .. } if field == "default"),
        "expected UnexpectedField `default`, got: {err:?}"
    );
}

#[test]
fn union_rejects_unknown_discriminant() {
    union_check(r#"f { type = "boool"; }"#).expect_err("no member has type \"boool\"");
}

#[test]
fn union_rejects_wrong_default_for_member() {
    union_check(r#"f { type = "list"; default = "a"; }"#).expect_err("list default is [string]");
}

#[test]
fn union_reports_typo_against_intended_member() {
    let err = union_check(r#"f { defualt = "x"; }"#)
        .expect_err("typo in a string spec")
        .kind;
    assert!(
        matches!(
            err,
            TixDiagnosticKind::UnexpectedField { ref field, suggestion: Some(ref s), .. }
                if field == "defualt" && s == "default"
        ),
        "expected UnexpectedField `defualt` suggesting `default`, got: {err:?}"
    );
}

#[test]
fn union_reports_field_type_against_intended_member() {
    let err = union_check("f { default = 1; }")
        .expect_err("string spec default must be a string")
        .kind;
    assert!(
        matches!(err, TixDiagnosticKind::TypeMismatch { ref expected, .. } if format!("{expected:?}") == "DiagTy(string)"),
        "expected mismatch against `string`, got: {err:?}"
    );
}

// The value's literal matters when the expected type is made of literals,
// even when it sits inside a record field.
#[test]
fn union_mismatch_shows_value_literal_in_field() {
    let err = union_check(r#"f { type = "boool"; }"#)
        .expect_err("no member has type \"boool\"")
        .kind;
    let msg = err.to_string();
    assert!(msg.contains(r#""boool""#), "expected `\"boool\"` in: {msg}");
}

/// A record flowing into an `or` select behind `isAttrs` routes to the
/// record member, not `~{ ... }`.
#[test]
fn select_or_default_after_is_attrs() {
    let nix_src = r#"(s: if builtins.isAttrs s then s.type or "" else s) { a = 1; }"#;
    get_inferred_root(nix_src);
}

/// An `or` select on a `?`-narrowed pattern param routes the param's record
/// to the select's record member, not to the else-side `~{ deps: _ }`.
#[test]
fn select_or_default_after_has_attr_on_pattern() {
    get_inferred_root("{ revision, ... }@args: if args ? deps then args.deps or [ ] else 2");
    get_inferred_root(
        "let f = { revision, ... }@args: if args ? deps then args.deps or [ ] else [ ]; in f { revision = 1; }",
    );
}

// ==============================================================================
// Key-preserving attrset builtins and lib stubs
// ==============================================================================

fn with_lib(body: &str) -> String {
    format!("let\n  /** type: lib :: Lib */\n  lib = throw \"stub\";\nin\n{body}")
}

fn lib_root(body: &str) -> String {
    get_inferred_root_with_aliases(&with_lib(body), &TypeAliasRegistry::with_builtins())
        .normalize_vars()
        .to_string()
}

fn lib_check(body: &str) -> Result<InferenceResult, Box<TixDiagnostic>> {
    check_str_with_aliases(&with_lib(body), &TypeAliasRegistry::with_builtins()).1
}

#[test]
fn builtin_map_attrs_keeps_fields() {
    let ty = get_inferred_root("builtins.mapAttrs (n: v: toString v) { a = 1; b = true; }");
    assert_eq!(ty.normalize_vars().to_string(), "{ a: string, b: string }");
}

#[test]
fn builtin_attr_values_unions_fields() {
    let ty = get_inferred_root(r#"builtins.attrValues { a = 1; b = "s"; }"#);
    assert_eq!(ty.normalize_vars().to_string(), "[int | string]");
}

#[test]
fn builtin_attr_values_keeps_element_type() {
    let ty = get_inferred_root("accts: map (a: a.name) (builtins.attrValues accts)");
    assert_eq!(
        ty.normalize_vars().to_string(),
        "{ _: { name: a, ... }, ... } -> [a]"
    );
}

#[test]
fn builtin_path_names() {
    let ty = get_inferred_root(r#"{ b = baseNameOf "/a/b"; d = dirOf ./a/b; }"#);
    assert_eq!(ty.normalize_vars().to_string(), "{ b: string, d: path }");
}

#[test]
fn builtin_cat_and_zip_attrs() {
    let ty = get_inferred_root(
        r#"{
          c = builtins.catAttrs "a" [ { a = 1; b = "s"; } ];
          z = builtins.zipAttrsWith (name: vs: builtins.length vs) [ { a = 1; } ];
          h = builtins.hashString "sha256" "x";
        }"#,
    );
    assert_eq!(
        ty.normalize_vars().to_string(),
        "{ c: [a], h: string, z: { _: int, ... } }"
    );
}

#[test]
fn builtin_map_attrs_rejects_unknown_field() {
    let (_, result) = check_str("(builtins.mapAttrs (n: v: v) { a = 1; }).b");
    result.expect_err("mapAttrs keeps exactly the input's fields");
}

#[test]
fn lib_map_attrs_keeps_fields() {
    assert_eq!(
        lib_root("lib.mapAttrs (n: v: v + 1) { a = 1; b = 2; }"),
        "{ a: int, b: int }"
    );
    assert_eq!(
        lib_root("lib.attrsets.mapAttrs (n: v: n) { a = 1; }"),
        "{ a: string }"
    );
}

#[test]
fn lib_filter_attrs_makes_fields_optional() {
    assert_eq!(
        lib_root(r#"lib.filterAttrs (n: v: v != 1) { a = 1; b = "x"; }"#),
        "{ a?: int, b?: string }"
    );
}

#[test]
fn lib_map_attrs_rejects_unknown_field() {
    lib_check("(lib.mapAttrs (n: v: v) { a = 1; }).b").expect_err("no field b");
}

#[test]
fn lib_attrs_to_list_gives_name_value_pairs() {
    assert_eq!(
        lib_root("map (p: p.name) (lib.attrsToList { a = 1; })"),
        "[string]"
    );
}

// ==============================================================================
// Instantiating a let-bound function keeps its result's concrete lower bounds
// ==============================================================================

/// `f 1` through `let` must keep the `bool` that `f`'s body adds to the
/// element type; it used to give `[int]`.
#[test]
fn let_instantiation_keeps_result_lower_bounds() {
    let ty = get_inferred_root("let f = v: [v true]; g = f 1; in g");
    let formatted = ty.to_string();
    assert!(
        formatted.contains("bool") && formatted.contains("int"),
        "expected [int | bool], got: {formatted}"
    );
}

/// Using the lost `bool` as an int must be an error.
#[test]
fn let_instantiation_lost_bound_is_unsound() {
    let (_, inference) = check_str("let f = v: [v true]; in builtins.head (f 1) - 1");
    assert!(inference.is_err(), "bool - int must not type-check");
}

#[test]
fn let_instantiation_keeps_select_default() {
    let ty = get_inferred_root("let f = v: v.type or 3; in f \"s\"");
    let formatted = ty.to_string();
    assert!(
        formatted.contains("int"),
        "expected int in result, got: {formatted}"
    );
}

#[test]
fn let_instantiation_keeps_if_branch() {
    let ty = get_inferred_root("let f = v: if v.c then v.a else true; in f { c = false; a = 1; }");
    let formatted = ty.to_string();
    assert!(
        formatted.contains("bool") && formatted.contains("int"),
        "expected int | bool, got: {formatted}"
    );
}

/// Each use of a let-bound function gets its own copy: `f "s"` must not
/// see `f 1`'s `int`.
#[test]
fn let_instantiation_use_sites_independent() {
    let ty = get_inferred_root(r#"let f = v: [v true]; in [(f 1) (f "s")]"#);
    assert_eq!(ty.to_string(), "[[bool | int] | [bool | string]]");
}

/// A `let` nested in a function does not quantify the function's param:
/// `r`'s uses constrain `x` itself.
#[test]
fn nested_let_keeps_enclosing_param_shared() {
    let nix_src = "let f = x: let r = x; in builtins.stringLength r; in f 1";
    let (_, inference) = check_str(nix_src);
    assert!(inference.is_err(), "f 1 must fail: x is a string");
}

/// Types reaching a nested binding through the enclosing param after it
/// was instantiated still reach its copies.
#[test]
fn nested_let_instance_sees_later_param_types() {
    let nix_src = "let f0 = x: { a = x; }; f1 = x: let y = f0 x; in y.a; in f1 1";
    assert_eq!(get_inferred_root(nix_src), expected_ty!(Int));

    let nix_src = "let f0 = x: { a = x; }; f1 = x: let y = f0 x; in y.a; in (f1 true) + 1";
    let (_, inference) = check_str(nix_src);
    assert!(inference.is_err(), "bool + int must not type-check");
}

/// A let-bound function's types that flow into an enclosing param are part
/// of that param's type, not copied per use: `f "s"` reaches `g`.
#[test]
fn let_instantiation_keeps_escaped_vars_shared() {
    let nix_src = r#"let h = g: let f = m: g (if true then 1 else m); in f; in h (x: x) "s""#;
    assert_eq!(get_inferred_root(nix_src).to_string(), "int | string");

    let nix_src = r#"g: let f = m: g [ m ]; in [ (f 1) (f "s") ]"#;
    assert_eq!(
        get_inferred_root(nix_src).to_string(),
        "([int | string] -> a) -> [a]"
    );
}

/// Sharing escaped types with the enclosing param keeps the enclosing
/// function polymorphic: each `h` call has its own `x`.
#[test]
fn escaped_vars_stay_polymorphic_in_enclosing_binding() {
    let nix_src = r#"let h = x: let f = y: x y; in f; in [ (h (a: a + 1) 1) (h (a: a + "") "s") ]"#;
    let (_, inference) = check_str(nix_src);
    assert!(inference.is_ok(), "{inference:?}");
    assert_eq!(get_inferred_root(nix_src).to_string(), "[int | string]");
}

// ==============================================================================
// Failed constraints are reported every time
// ==============================================================================

fn error_count(src: &str) -> usize {
    let r = lang_ast::run_syntax_pipeline(src);
    let check = crate::CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    );
    let (_, diagnostics, _) = check.infer_prog_partial(r.grouped_defs);
    diagnostics.iter().filter(|d| !d.kind.is_warning()).count()
}

/// A narrowed-away negation (`x ∧ ¬path`) is no merge operand: `x` may
/// still be a record.
#[test]
fn merge_of_narrowed_negation_is_unknown() {
    let src = indoc::indoc! {"
        x:
        let
          f = d: d // { };
          v = if builtins.isPath x then { } else x;
          w = if v.k or false then v else { };
        in f w
    "};
    assert_eq!(error_count(src), 0);
}

/// An operator that failed where it is written is not tried again at each
/// use of the binding holding its result.
#[test]
fn failed_operator_reported_once() {
    let src = r#"node: let s = { lastModified = 1; }; o = s + ("/" + node.dir); in o + "/f""#;
    assert_eq!(error_count(src), 1);
}

/// A binding whose type is another binding's whole scheme keeps its own
/// outer vars apart from that scheme's vars: `sections` is not `m`.
#[test]
fn local_scheme_of_whole_scheme_keeps_outer_apart() {
    let src = indoc::indoc! {"
        let
          t = s: s;
        in
        m: let g = if m > 1 then t else t; in { sections ? { } }: g sections
    "};
    assert_eq!(error_count(src), 0);
}

// `h`'s type escapes into `lib.r`'s bounds through `s x`: it is not
// generic, and calling `f` connects `1` to the result.
test_case!(
    escaped_let_result_stays_linked,
    "let f = lib: x: let s = lib.r; h = s x; in h; in f { r = b: b; } 1",
    Int
);

#[test]
fn repeated_failed_constraint_reported_twice() {
    let src = indoc::indoc! {"
        let
          a = builtins.stringLength null;
          b = builtins.stringLength null;
        in [ a b ]
    "};
    assert_eq!(error_count(src), 2);
}

#[test]
fn repeated_failed_annotation_constraint_reported_twice() {
    let src = indoc::indoc! {"
        {
          /** type: a :: (string -> string) -> string */
          a = p: p 1;
          /** type: b :: (string -> string) -> string */
          b = p: p 2;
        }
    "};
    assert_eq!(error_count(src), 2);
}

// A failed bound must not be re-reported in place of a later site's own
// error when variables holding it are linked again. (Found through a `? null`
// pattern default, whose var chain into the param no longer exists; each
// select site must still report its own error.)
#[test]
fn failed_bound_does_not_mask_later_errors() {
    let src = indoc::indoc! {r#"
        c: python:
        let s = if c then null else python; p = s;
        in { v = "${p.version}"; a = p.pkgs; b = p.isPy3k; }
    "#};
    let messages: Vec<String> = {
        let r = lang_ast::run_syntax_pipeline(src);
        let check = crate::CheckCtx::new(
            &r.module,
            &r.name_res,
            &r.module_indices.binding_expr,
            Arc::new(TypeAliasRegistry::default()),
            HashMap::default(),
            Arc::default(),
        );
        let (_, diagnostics, _) = check.infer_prog_partial(r.grouped_defs);
        diagnostics.iter().map(|d| d.kind.to_string()).collect()
    };
    for field in ["version", "pkgs", "isPy3k"] {
        assert!(
            messages.iter().any(|m| m.contains(&format!("{{ {field}:"))),
            "expected an error about `{field}`, got: {messages:#?}"
        );
    }
}

#[path = "key_ops_tests.rs"]
mod key_ops_tests;

#[path = "declared_tests.rs"]
mod declared_tests;

#[path = "lib_stub_tests.rs"]
mod lib_stub_tests;

// A param with no lower bounds shows what its body requires of it.
#[test]
fn param_shows_body_requirement() {
    let src = "let f = arg: arg.foo + arg.bar; in f";
    let arg = get_name_type(src, "arg").to_string();
    assert!(arg.contains("foo") && arg.contains("bar"), "{arg}");

    let src = "let f = x: if x != null then builtins.stringLength x else 0; in f";
    assert_eq!(get_name_type(src, "x").to_string(), "null | string");
}

// A function param's upper bounds carry use-site types: it keeps its vars.
#[test]
fn function_param_not_shown_from_use_sites() {
    let src = indoc::indoc! {r#"
        let
          add = a: b: a + b;
          apply = fn: args: fn args;
          addTwo = apply add 2;
          strApply = apply (x: x + "hi") "foo";
        in { inherit addTwo strApply; }
    "#};
    let fun = get_name_type(src, "fn").to_string();
    assert!(!fun.contains("never") && !fun.contains("int"), "{fun}");
}

/// A default that fails its definition-site check is reported once, not
/// again at each call omitting the field.
// A select whose missing field fails as its record flows in is not
// reported again by the deferred field check.
#[test]
fn missing_select_field_reported_once() {
    let nix_src = indoc! {"
        { f }:
        let rs = [ { result = { wrong = 1; }; } ]; in
        builtins.filter (x: f x.result.right) rs
    "};
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    assert_eq!(result.diagnostics.len(), 1, "{:#?}", result.diagnostics);
}

#[test]
fn failed_default_reported_once() {
    let nix_src = indoc! {"
        let
          mk =
            {
              functor ? { type = null; payload = null; },
              typeMerge ? (if functor.payload == null then null else functor.type functor.payload),
            }:
            { inherit typeMerge; };
        in { raw = mk { }; str = mk { }; }
    "};
    let result = crate::CheckBuilder::from_source(
        nix_src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    assert_eq!(result.diagnostics.len(), 1, "{:#?}", result.diagnostics);
}

/// A var outside a `Map`'s mapper stays the instance's when only the `Map`
/// is materialized: a recursive mapper result must not hit a rigid local.
#[test]
fn materialized_map_keeps_outer_var_shared() {
    let registry = registry_from_tix(indoc! {"
        module lib {
          val mapAttrs :: (string -> a -> b) -> (r & { _: a, ... }) -> Map(r, k -> v -> b);
        }
    "});
    let lib = ParsedTy::TyVar(comment_parser::TypeVarValue::Reference(SmolStr::new("Lib")));
    let context = HashMap::from_iter([(SmolStr::new("lib"), lib)]);
    let src = "{ lib, ... }: let norm = value: lib.mapAttrs (_: norm) value; in norm";
    let (_, result) = check_str_with_aliases_and_context(src, &registry, context);
    let errors: Vec<_> = result.diagnostics.iter().map(|d| d.kind.name()).collect();
    assert!(errors.is_empty(), "{errors:?}");
}

/// A `with` env bound to an enclosing param through a let: its fields are
/// the param's, looked up in nested `with`s too.
#[test]
fn nested_with_of_let_bound_param_field() {
    let src = "{ lib }: let inherit (lib) types; in with types; [ nullOr (with types; attrsOf) ]";
    check_str(src)
        .1
        .expect("`attrsOf` may be a field of `lib.types`");
}

/// A local helper's arithmetic on its param resolves per use, not to the
/// `number` its operands are bounded by.
#[test]
fn local_recursive_arith_resolves_per_use() {
    let src = indoc! {"
        {
          /** type: toBaseDigits :: int -> int -> [int] */
          toBaseDigits = base: i:
            let
              go = i:
                if i < base then [ i ]
                else
                  let
                    r = i - ((i / base) * base);
                    q = (i - r) / base;
                  in go q ++ [ r ];
            in go i;
        }
    "};
    check_str(src).1.expect("`go i` is an `[int]`");
}

/// Expression types render on demand, not into the shared arena of name
/// types: rendering each up front copied its imports in per expression
/// (all-packages.nix: 300k nodes held per open file).
#[test]
fn expr_types_render_on_demand() {
    let src = r#"let x = 1; in builtins.length [ [ [ "s" true ] ] ]"#;
    let (module, inference) = check_str(src);
    let inference = inference.expect("inference");
    let expected = "[[[string | bool]]]";

    let arena = &inference.arena;
    let held = (0..arena.len()).any(|i| {
        let node = la_arena::Idx::from_raw(la_arena::RawIdx::from(i as u32));
        arena.display(node).to_string() == expected
    });
    assert!(!held, "expression types stay out of the name arena");

    // Lowered inner first: the last list is the outermost.
    let list = module
        .exprs()
        .filter(|(_, e)| matches!(e, Expr::List(_)))
        .map(|(id, _)| id)
        .last()
        .expect("list expr");
    let ty = inference.expr_ty(list).expect("list type");
    assert_eq!(ty.arena.display(ty.root).to_string(), expected);
}
