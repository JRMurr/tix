//! Inferred predicate types against syntactic narrowing.
//!
//! `if preds.p x` (narrowed through `p`'s inferred type) must accept every
//! program that `if <body of p> x` (narrowed syntactically) accepts.

use hegel::generators;
use hegel::TestCase;
use lang_ty::hegel_gen::shuffle;

use crate::tests::check_str;

const MAX_DEPTH: u8 = 2;

/// Leaf tests on a name; `{}` is the tested name.
// TODO: add field tests (`{} ? name`). A "lacks field" fact restarts
// narrowing from the bare variable, so the two paths keep different facts
// around one (see SESSION.md), and neither accepts a superset of the other.
const LEAF_TESTS: &[&str] = &[
    "builtins.isString {}",
    "builtins.isInt {}",
    "builtins.isBool {}",
    "builtins.isPath {}",
    "builtins.isAttrs {}",
    "builtins.isList {}",
    "{} == null",
];

/// Branch bodies, as `(then, else)`; they use `x` in ways narrowing matters.
const BRANCHES: &[(&str, &str)] = &[
    ("x", "x"),
    ("x.name", "null"),
    ("null", "x.name"),
    ("builtins.stringLength x", "0"),
    ("0", "builtins.stringLength x"),
    ("x + 1", "0"),
    ("x", "null"),
];

const ARGS: &[&str] = &[
    "1",
    "null",
    r#""text""#,
    "{ name = 1; }",
    "{ other = 1; }",
    "[ 1 ]",
];

/// A boolean combination of leaf tests on `name`, each used at most once.
///
/// A repeated test can contradict itself (`isInt x && !(isInt x)`). Both
/// paths then narrow to an uninhabited type, and which uses of it they accept
/// depends on how the intersection happens to be nested, not on predicates.
fn condition(tc: &TestCase, name: &str, unused: &mut Vec<&str>, depth: u8) -> String {
    let shape = match depth >= MAX_DEPTH {
        true => LEAF,
        false => tc.draw(generators::integers::<u8>().max_value(LEAF)),
    };

    let mut sub = || condition(tc, name, unused, depth + 1);
    match shape {
        AND => format!("({} && {})", sub(), sub()),
        OR => format!("({} || {})", sub(), sub()),
        NOT => format!("!({})", sub()),
        // MAX_DEPTH bounds a condition to fewer leaves than LEAF_TESTS has.
        _ => unused
            .pop()
            .expect("more leaf tests than leaves")
            .replace("{}", name),
    }
}

const AND: u8 = 0;
const OR: u8 = 1;
const NOT: u8 = 2;
const LEAF: u8 = 3;

#[hegel::test]
fn typed_narrowing_accepts_what_syntactic_does(tc: TestCase) {
    let (then_body, else_body) = tc.draw(generators::sampled_from(BRANCHES.to_vec()));
    let arg = tc.draw(generators::sampled_from(ARGS.to_vec()));
    let mut unused = LEAF_TESTS.to_vec();
    shuffle(&tc, &mut unused);
    let on_x = condition(&tc, "x", &mut unused, 0);
    let on_v = on_x.replace('x', "v");

    let syntactic = format!("let f = x: if {on_x} then {then_body} else {else_body}; in f {arg}");
    // A field of an attrset: same-file inlining does not see through it, so
    // only `p`'s inferred type can narrow.
    let typed = format!(
        "let preds = {{ p = v: {on_v}; }}; \
         f = x: if preds.p x then {then_body} else {else_body}; in f {arg}"
    );

    tc.assume(check_str(&syntactic).1.is_ok());

    if let Err(diagnostic) = check_str(&typed).1 {
        panic!(
            "typed narrowing rejected a program syntactic narrowing accepts\n\
             syntactic: {syntactic}\ntyped: {typed}\nerror: {}",
            diagnostic.kind
        );
    }
}

/// A guard on a field path narrows like the same guard on a name:
/// `x: if <c on x.a> then <b on x.a> …` in `f { a = arg; }` checks exactly
/// when `y: if <c on y> then <b on y> …` does in `f arg`.
#[hegel::test]
fn path_narrows_like_name(tc: TestCase) {
    let (then_body, else_body) = tc.draw(generators::sampled_from(BRANCHES.to_vec()));
    let arg = tc.draw(generators::sampled_from(ARGS.to_vec()));
    let mut unused = LEAF_TESTS.to_vec();
    shuffle(&tc, &mut unused);
    let on_x = condition(&tc, "x", &mut unused, 0);

    let program = |subject: &str, arg: &str| {
        let cond = on_x.replace('x', subject);
        let (then_body, else_body) = (
            then_body.replace('x', subject),
            else_body.replace('x', subject),
        );
        format!("let f = y: if {cond} then {then_body} else {else_body}; in f {arg}")
    };
    let by_name = program("y", arg);
    let by_path = program("y.a", &format!("{{ a = {arg}; }}"));

    let name_ok = check_str(&by_name).1.is_ok();
    let path_ok = check_str(&by_path).1.is_ok();
    assert_eq!(
        name_ok, path_ok,
        "name and path narrowing disagree\nname: {by_name}\npath: {by_path}"
    );
}
