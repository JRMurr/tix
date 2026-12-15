//! Export round-trip: a binding used locally (`let v = P; in use v`) types
//! like the same binding imported from a file exporting it
//! (`let v = import ./f1.nix; in use v`, `f1.nix` = `P`).

use hegel::generators;
use hegel::TestCase;

use super::programs::{program_with, Snippets};
use super::project::{file_name, FileOutcome, Project};

/// Uses of the binding `v`: plain, duplicated, wrapped, and applied (several
/// times at different types, to exercise generalization).
const USES: &[&str] = &[
    "v",
    "{ a = v; b = v; }",
    "[ v ]",
    "x: v",
    "v 1",
    "v \"s\"",
    "v null",
    "v { a = 1; }",
    "{ a = v 1; b = v \"s\"; }",
    "{ a = v; b = v 1; }",
    "v.f0",
    "v.f0 1",
    "x: v x",
    "builtins.isString v",
];

const LIB: usize = 1;

/// `(local, imported)` outcomes of checking `use` of `v` = `src`.
fn outcomes(src: &str, use_: &str) -> (FileOutcome, FileOutcome) {
    let local = format!("let v = ({src}); in {use_}");
    let local = Project::new(&[local]).check_file(0);

    let main = format!("let v = import ./{}; in {use_}", file_name(LIB));
    let imported = Project::new(&[main, src.to_string()]).check_file(0);
    (local, imported)
}

fn draw(tc: &TestCase, snippets: Snippets) -> (String, &'static str) {
    let src = program_with(tc, snippets);
    let use_ = tc.draw(generators::sampled_from(USES.to_vec()));
    (src, use_)
}

#[track_caller]
fn assert_same_type(src: &str, use_: &str) {
    let (local, imported) = outcomes(src, use_);
    let show = |sig: &Option<_>| sig.as_ref().map(ToString::to_string);
    assert_eq!(
        local.signature,
        imported.signature,
        "local {:?} vs imported {:?}\nv = {src}\nuse: {use_}",
        show(&local.signature),
        show(&imported.signature)
    );
}

#[hegel::test(test_cases = 200)]
fn import_preserves_type(tc: TestCase) {
    // Known: an exported narrowed param loses its var (`a -> a & string | null`
    // exports as `a -> string | null`), exported unresolved overloads lose
    // their constraint (`x: y: x + y`), and an imported `a -> [a | int]`
    // applied shows `[int]`, and a let-bound if/else keeps only its first
    // branch; see the ignored tests below.
    let (src, use_) = draw(&tc, Snippets::Plain);
    assert_same_type(&src, use_);
}

/// For an error-free `v`, a use is an error locally iff it is through
/// `import`.
#[hegel::test(test_cases = 200)]
fn import_preserves_errors(tc: TestCase) {
    // Known: a let-bound if/else keeps only its first branch, so applying
    // one of lambdas checks only the first; see the ignored test below.
    let (src, use_) = draw(&tc, Snippets::Plain);
    tc.assume(
        !Project::new(std::slice::from_ref(&src))
            .check_file(0)
            .has_error,
    );
    assert_same_errors(&src, use_);
}

#[track_caller]
fn assert_same_errors(src: &str, use_: &str) {
    let (local, imported) = outcomes(src, use_);
    assert_eq!(
        local.has_error, imported.has_error,
        "local error: {}, imported error: {}\nv = {src}\nuse: {use_}",
        local.has_error, imported.has_error
    );
}

// ------------------------------------------------------------------------------
// Known counterexamples
// ------------------------------------------------------------------------------

#[test]
#[ignore = "an imported narrowed param loses its var: `f 1` is `string | null`, locally `(int | a) & string | null`"]
fn narrowed_param_import() {
    assert_same_type("x: if builtins.isString x then x else null", "v 1");
}

#[test]
#[ignore = "an imported unresolved overload loses its constraint: `f 1` is `a -> b`, locally `number -> number`"]
fn overload_import() {
    assert_same_type("x: y: x + y", "v 1");
}

#[test]
#[ignore = "an imported `a -> [int | a]` applied to a string shows `[int]`, locally `[int | string]`"]
fn var_union_import() {
    assert_same_type("x: [ x 1 ]", "v \"s\"");
}

#[test]
#[ignore = "applying a let-bound if/else of lambdas checks only the first branch"]
fn lambda_union_import() {
    assert_same_errors("if true then (p: null) else (p: p.a)", "v \"s\"");
}

#[test]
#[ignore = "a let-bound if/else keeps only its first branch: `[[null]]`, imported `[null] | [[null]]`"]
fn if_union_import() {
    assert_same_type("if true then [ [ null ] ] else [ null ]", "v");
}
