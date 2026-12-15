//! Order independence: the file `Signature` doesn't depend on the order of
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
/// bindings. Under a lambda any binding (so groups are mutually recursive);
/// elsewhere only earlier ones. Known: a value cycle (`b0 = [ b1 ]; b1 = [ b0 b2 ];
/// b2 = [ b0 b1 ];`) has an infinite type, truncated at an order-dependent point;
/// see the ignored test below.
fn binding_body(tc: &TestCase, i: usize, n: usize) -> String {
    let any = || binding_name(tc.draw(generators::integers::<usize>().max_value(n - 1)));
    let shape = tc.draw(generators::integers::<u8>().max_value(8));
    if let 2 | 3 = shape {
        let other = any();
        return match shape {
            2 => format!("(x: {other})"),
            _ => format!("(x: {other} x)"),
        };
    }
    if i == 0 {
        return program(tc);
    }
    let earlier = || binding_name(tc.draw(generators::integers::<usize>().max_value(i - 1)));
    let other = earlier();
    match shape {
        0 => format!("[ {other} ]"),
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
    // Known: after a type error the partial signature depends on order; see
    // the ignored test below.
    tc.assume(well_typed(&src(&defs)));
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

/// An intersection of three or more members, two of them unions.
fn has_factorable_intersection(raw: &RawTy) -> bool {
    any_set_op(raw, &|op, members| {
        let unions = members
            .iter()
            .filter(|m| matches!(m, RawTy::Union(_)))
            .count();
        matches!(op, RawTy::Intersection(_)) && members.len() > 2 && unions >= 2
    })
}

/// `any` or `never` directly in a union or intersection.
fn has_top_or_bottom_member(raw: &RawTy) -> bool {
    any_set_op(raw, &|_, members| {
        members
            .iter()
            .any(|m| matches!(m, RawTy::Top | RawTy::Bottom))
    })
}

/// A union or intersection of three or more members, one a negation.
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

/// A union or intersection with two key-operator or two `Map` members.
fn has_operator_members(raw: &RawTy) -> bool {
    any_set_op(raw, &|_, members| {
        let count = |pred: fn(&RawTy) -> bool| members.iter().filter(|m| pred(m)).count();
        count(|m| matches!(m, RawTy::KeyOp(_))) > 1 || count(|m| matches!(m, RawTy::Map { .. })) > 1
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
    // Known: factoring a member shared by two unions out of an intersection
    // drops the intersection's other members from the factored arm.
    tc.assume(!has_factorable_intersection(&raw));
    // Known: `never | a` and `any & a` simplify differently from `a | never`
    // and `a & any`.
    tc.assume(!has_top_or_bottom_member(&raw));
    // Known: with three or more members, whether a negation is absorbed
    // (`~"" & "a" & string`) or cancelled (`~null | null | null`) depends on
    // where it sits.
    tc.assume(!has_negation_in_wide_set_op(&raw));
    // Known: simplification drops a type variable from a union or
    // intersection by position (`(b | c) -> b -> null`), and a union in a
    // `Map` mapper loses members.
    tc.assume(!has_var_in_set_op(&raw) && !has_union_in_mapper(&raw));
    // Known: signature member order ignores a key operator's kind and keys
    // and a map's modifiers, so `Keys(a) | Pick(a, "d")` keeps input order.
    tc.assume(!has_operator_members(&raw));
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
#[ignore = "factoring `bool` out of an intersection keeps `string` only on one arm"]
fn intersection_factoring_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(
        &src("string & (int | bool) & (bool | string)"),
        &src("(int | bool) & (bool | string) & string"),
    );
}

#[test]
#[ignore = "`any & a` simplifies to a fresh var, `a & any` to `a`"]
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
#[ignore = "`~null | null | null` lowers to `null`, `null | null | ~null` to `any`"]
fn complement_union_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(&src("~null | null | null"), &src("null | null | ~null"));
}

#[test]
#[ignore = "simplification keeps the first var of a union param: `(b | c) -> b` and `(c | b) -> b` differ"]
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
#[ignore = "signature member order ignores key-operator kinds: `Keys(b) | Pick(b, \"d\")` keeps input order"]
fn key_op_member_order() {
    let src = |ty: &str| format!("let /** type: x :: {ty} */ x = throw \"x\"; in x");
    assert_same_signature(
        &src(r#"Keys(b) | Pick(b, "d")"#),
        &src(r#"Pick(b, "d") | Keys(b)"#),
    );
}

#[test]
#[ignore = "after a type error in a recursive group, the partial signature depends on binding order"]
fn ill_typed_binding_order() {
    let src = |defs: &str| format!("let {defs} in {{ inherit b1 b2; }}");
    assert_same_signature(
        &src("b1 = [ b1 b2 ]; b2 = (x: b1 x);"),
        &src("b2 = (x: b1 x); b1 = [ b1 b2 ];"),
    );
}

#[test]
#[ignore = "an infinite value type is truncated at a point that depends on binding order"]
fn value_cycle_binding_order() {
    assert_same_signature(
        "rec { b0 = [ b1 ]; b1 = [ b0 b2 ]; b2 = [ b0 b1 ]; }",
        "rec { b1 = [ b0 b2 ]; b2 = [ b0 b1 ]; b0 = [ b1 ]; }",
    );
}
