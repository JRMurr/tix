//! Order independence: the file `Scheme` doesn't depend on the order of
//! let bindings, attrset fields, union/intersection members in annotations,
//! or the order files are checked in.

use hegel::generators;
use hegel::TestCase;
use lang_ty::hegel_gen::{printable_raw_tys, shuffle, shuffle_set_ops};
use lang_ty::raw_ty::{intern_raw, RawTy};
use lang_ty::TypeArena;

use super::programs::program;
use super::project::{file_name, Project};
use crate::signature_tests::try_signature_of;

const MAX_BINDINGS: usize = 4;
const MAX_FILES: usize = 4;
const TYPE_DEPTH: u32 = 3;

fn binding_name(i: usize) -> String {
    format!("b{i}")
}

/// The body of binding `i` of `n`: a closed program, or a use of other
/// bindings. A call under a lambda may use any binding (so groups are
/// mutually recursive); elsewhere only earlier ones, since a value cycle
/// (even under a lambda: `b0 = x: b1; b1 = [ b0 ];`) has an infinite type.
fn binding_body(tc: &TestCase, i: usize, n: usize) -> String {
    let any = || binding_name(tc.draw(generators::integers::<usize>().max_value(n - 1)));
    let shape = tc.draw(generators::integers::<u8>().max_value(8));
    if shape == 3 {
        return format!("(x: {} x)", any());
    }
    if i == 0 {
        return program(tc);
    }
    let earlier = || binding_name(tc.draw(generators::integers::<usize>().max_value(i - 1)));
    let other = earlier();
    match shape {
        0 => format!("[ {other} ]"),
        2 => format!("(x: {other})"),
        1 => format!("{{ inherit {other}; }}"),
        4 => format!("({other} 1)"),
        5 => format!("[ {other} {} ]", earlier()),
        _ => program(tc),
    }
}

/// `name = body;` definitions, in generated order.
fn bindings(tc: &TestCase) -> Vec<String> {
    let n = tc.draw(
        generators::integers::<usize>()
            .min_value(2)
            .max_value(MAX_BINDINGS),
    );
    (0..n)
        .map(|i| format!("{} = {};", binding_name(i), binding_body(tc, i, n)))
        .collect()
}

fn inherit_all(n: usize) -> String {
    let names: Vec<String> = (0..n).map(binding_name).collect();
    format!("{{ inherit {}; }}", names.join(" "))
}

fn well_typed(src: &str) -> bool {
    crate::tests::check_str(src).1.is_ok()
}

#[track_caller]
fn assert_same_signature(a: &str, b: &str) {
    let (sig_a, sig_b) = (try_signature_of(a), try_signature_of(b));
    let show = |sig: &Option<_>| sig.as_ref().map(ToString::to_string);
    assert_eq!(
        sig_a,
        sig_b,
        "{:?} vs {:?}\n{a}\nvs\n{b}",
        show(&sig_a),
        show(&sig_b)
    );
}

#[hegel::test(test_cases = 100)]
fn let_binding_order(tc: TestCase) {
    let defs = bindings(&tc);
    let mut permuted = defs.clone();
    shuffle(&tc, &mut permuted);

    let body = inherit_all(defs.len());
    let src = |defs: &[String]| format!("let {} in {body}", defs.join(" "));
    assert_same_signature(&src(&defs), &src(&permuted));
}

#[hegel::test(test_cases = 100)]
fn rec_attrset_field_order(tc: TestCase) {
    let defs = bindings(&tc);
    let mut permuted = defs.clone();
    shuffle(&tc, &mut permuted);

    let src = |defs: &[String]| format!("rec {{ {} }}", defs.join(" "));
    tc.assume(well_typed(&src(&defs)));
    assert_same_signature(&src(&defs), &src(&permuted));
}

/// Members of a union or intersection as printed: nested set ops of the
/// same kind are flattened (printing drops their parens).
fn flat_members(raw: &RawTy) -> Option<Vec<&RawTy>> {
    fn collect<'a>(raw: &'a RawTy, union: bool, out: &mut Vec<&'a RawTy>) {
        match raw {
            RawTy::Union(members) if union => members.iter().for_each(|m| collect(m, union, out)),
            RawTy::Intersection(members) if !union => {
                members.iter().for_each(|m| collect(m, union, out))
            }
            _ => out.push(raw),
        }
    }
    let union = match raw {
        RawTy::Union(_) => true,
        RawTy::Intersection(_) => false,
        _ => return None,
    };
    let mut out = Vec::new();
    collect(raw, union, &mut out);
    Some(out)
}

/// Whether any set op under `raw` has members satisfying `pred`.
fn any_set_op(raw: &RawTy, pred: &impl Fn(&RawTy, &[&RawTy]) -> bool) -> bool {
    let here = flat_members(raw).is_some_and(|members| pred(raw, &members));
    here || raw.children().into_iter().any(|c| any_set_op(c, pred))
}

/// A set operation of three or more members, one a negation.
fn has_negation_in_wide_set_op(raw: &RawTy) -> bool {
    any_set_op(raw, &|_, members| {
        members.len() > 2 && members.iter().any(|m| matches!(m, RawTy::Neg(_)))
    })
}

/// A union or intersection with a type variable member.
fn has_var_in_set_op(raw: &RawTy) -> bool {
    any_set_op(raw, &|_, members| {
        members.iter().any(|m| matches!(m, RawTy::TyVar(_)))
    })
}

/// A set-op member that annotation lowering turns into a fresh var: an
/// intersection holding `never` or a union holding `any`.
fn has_absorbed_member_in_set_op(raw: &RawTy) -> bool {
    let absorbed = |m: &RawTy| {
        let inner = flat_members(m).unwrap_or_default();
        match m {
            RawTy::Intersection(_) => inner.iter().any(|t| matches!(t, RawTy::Bottom)),
            RawTy::Union(_) => inner.iter().any(|t| matches!(t, RawTy::Top)),
            _ => false,
        }
    };
    any_set_op(raw, &|_, members| members.iter().any(|m| absorbed(m)))
}

/// An intersection of two or more records.
fn has_record_intersection(raw: &RawTy) -> bool {
    any_set_op(raw, &|op, members| {
        let records = members.iter().filter(|m| matches!(m, RawTy::AttrSet(..)));
        matches!(op, RawTy::Intersection(_)) && records.count() > 1
    })
}

/// A union inside a `Map` mapper.
fn has_union_in_mapper(raw: &RawTy) -> bool {
    if let RawTy::Map { mapper, .. } = raw {
        if mapper.any_node(&|ty| matches!(ty, RawTy::Union(_))) {
            return true;
        }
    }
    raw.children().into_iter().any(has_union_in_mapper)
}

/// A doc-comment annotation whose set-op members are permuted.
#[hegel::test(test_cases = 100)]
fn annotation_set_op_order(tc: TestCase) {
    let raw = tc.draw(printable_raw_tys(TYPE_DEPTH));
    // Known: with three or more members, whether a negation is absorbed
    // (`~"" & "a" & string`, `string | "a" | ~"a"`) depends on where it sits.
    tc.assume(!has_negation_in_wide_set_op(&raw));
    // Known: `{ f: null } & { f: a }` keeps `a` in one member order only.
    tc.assume(!has_record_intersection(&raw));
    // Known: simplification drops a type variable from a union or
    // intersection by position (`{ f: b | c }`), and a union in a `Map`
    // mapper loses members.
    tc.assume(!has_var_in_set_op(&raw) && !has_union_in_mapper(&raw));
    // Known: `never & T` and `any | T` lower to a var, which the above drops.
    tc.assume(!has_absorbed_member_in_set_op(&raw));
    let mut permuted = raw.clone();
    shuffle_set_ops(&tc, &mut permuted);

    let src = |raw| {
        let mut arena = TypeArena::new();
        let root = intern_raw(&mut arena, raw);
        format!(
            "let /** type: x :: {} */ x = throw \"x\"; in {{ inherit x; }}",
            arena.display(root)
        )
    };
    assert_same_signature(&src(&raw), &src(&permuted));
}

/// Which files a file may import.
#[derive(Clone, Copy)]
enum Imports {
    /// Only later files: no cycles.
    Later,
    /// Any other file: cycles are common.
    Any,
}

/// Files `f0..fn` importing each other per `imports`.
fn project(tc: &TestCase, imports: Imports) -> Vec<String> {
    let n = tc.draw(
        generators::integers::<usize>()
            .min_value(2)
            .max_value(MAX_FILES),
    );
    (0..n)
        .map(|i| {
            let first = match imports {
                Imports::Later => i + 1,
                Imports::Any => 0,
            };
            let deps: Vec<usize> = (first..n)
                .filter(|&j| j != i && tc.draw(generators::booleans()))
                .collect();
            file_source(tc, &deps)
        })
        .collect()
}

/// A file importing `deps` and using each one.
fn file_source(tc: &TestCase, deps: &[usize]) -> String {
    let own = program(tc);
    if deps.is_empty() {
        return own;
    }
    let imports: Vec<String> = deps
        .iter()
        .map(|&j| format!("d{j} = import ./{};", file_name(j)))
        .collect();
    let uses: Vec<String> = deps
        .iter()
        .map(
            |&j| match tc.draw(generators::integers::<u8>().max_value(2)) {
                0 => format!("u{j} = d{j};"),
                1 => format!("u{j} = [ d{j} ];"),
                _ => format!("u{j} = x: d{j};"),
            },
        )
        .collect();
    format!(
        "let {} in {{ own = ({own}); {} }}",
        imports.join(" "),
        uses.join(" ")
    )
}

#[track_caller]
fn assert_order_independent(tc: &TestCase, sources: &[String]) {
    let project = Project::new(sources);

    let forward: Vec<usize> = (0..sources.len()).collect();
    let mut permuted = forward.clone();
    shuffle(tc, &mut permuted);

    assert_eq!(
        project.signatures(&forward),
        project.signatures(&permuted),
        "order {permuted:?}\n{sources:#?}"
    );
}

#[hegel::test(test_cases = 50)]
fn file_check_order(tc: TestCase) {
    assert_order_independent(&tc, &project(&tc, Imports::Later));
}

/// Import cycles resolve the back edge to `any`; which edge is the back edge
/// must not depend on the order files are checked in.
#[hegel::test(test_cases = 50)]
#[ignore = "the coordinator breaks an import cycle at whichever file was demanded first"]
fn cyclic_file_check_order(tc: TestCase) {
    assert_order_independent(&tc, &project(&tc, Imports::Any));
}

// ------------------------------------------------------------------------------
// Known counterexamples
// ------------------------------------------------------------------------------

#[test]
fn intersection_factoring_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(
        &src("string & (int | bool) & (bool | string)"),
        &src("(int | bool) & (bool | string) & string"),
    );
}

#[test]
fn top_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(&src("a -> (a & any)"), &src("a -> (any & a)"));
}

#[test]
#[ignore = "`~\"\"` is absorbed in `~\"\" & \"a\" & string` but kept in `\"a\" & string & ~\"\"`"]
fn negated_literal_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(&src(r#"~"" & "a" & string"#), &src(r#""a" & string & ~"""#));
}

#[test]
fn complement_union_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(&src("~null | null | null"), &src("null | null | ~null"));
}

#[test]
#[ignore = "`never & null` lowers to a var, dropped from a union by position"]
fn absorbed_never_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in {{ inherit x; }}");
    assert_same_signature(
        &src("never & null | null & bool"),
        &src("null & bool | never & null"),
    );
}

#[test]
#[ignore = "`never & null` lowers to a var, dropped from a union by position"]
fn nested_absorbed_never_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in {{ inherit x; }}");
    assert_same_signature(
        &src("null & bool | null & any & never"),
        &src("never & any & null | bool & null"),
    );
}

#[test]
fn emptied_union_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in {{ inherit x; }}");
    assert_same_signature(
        &src("{ } & (null | bool) & Partial(b)"),
        &src("(bool | null) & Partial(b) & { }"),
    );
}

#[test]
fn var_union_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(&src("(b | c) -> b -> null"), &src("(c | b) -> b -> null"));
}

#[test]
#[ignore = "a union in a `Map` mapper body keeps one var: `i | b` and `b | i` differ"]
fn mapper_union_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(
        &src("Map(b, h -> i -> i | b)"),
        &src("Map(b, h -> i -> b | i)"),
    );
}

#[test]
fn key_op_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(
        &src(r#"Keys(b) | Pick(b, "d")"#),
        &src(r#"Pick(b, "d") | Keys(b)"#),
    );
}

#[test]
fn ill_typed_binding_order() {
    let src = |defs: &str| format!("let {defs} in {{ inherit b1 b2; }}");
    assert_same_signature(
        &src("b1 = [ b1 b2 ]; b2 = (x: b1 x);"),
        &src("b2 = (x: b1 x); b1 = [ b1 b2 ];"),
    );
}

/// An infinite type through a lambda's result is cut where traversal meets
/// it again, which depends on binding order.
#[test]
#[ignore = "an infinite value type through a lambda is cut at an order-dependent point"]
fn lambda_value_cycle_binding_order() {
    assert_same_signature(
        "rec { b0 = (x: b3); b1 = [ b0 ]; b2 = [ b0 b1 ]; b3 = [ b1 b2 ]; }",
        "rec { b1 = [ b0 ]; b2 = [ b0 b1 ]; b3 = [ b1 b2 ]; b0 = (x: b3); }",
    );
}

#[test]
fn value_cycle_binding_order() {
    assert_same_signature(
        "rec { b0 = [ b1 ]; b1 = [ b0 b2 ]; b2 = [ b0 b1 ]; }",
        "rec { b1 = [ b0 b2 ]; b2 = [ b0 b1 ]; b0 = [ b1 ]; }",
    );
}
