//! Nix programs for the invariant properties: the typed generators of
//! `pbt::gen`, plus snippets whose types use narrowing, predicates, operator
//! overloads, defaults and row polymorphism.

use hegel::generators;
use hegel::TestCase;

use hegel::generators::Generator;

use crate::pbt::gen::combined;

/// Closed expressions whose types use narrowing or predicates.
const NARROWING_SNIPPETS: &[&str] = &[
    "x: if builtins.isString x then x else null",
    "x: if x == null then 0 else x",
    "x: if builtins.isInt x then x + 1 else x",
    "x: if builtins.isString x || builtins.isInt x then x else null",
    "x: if builtins.isAttrs x then x else { }",
    "x: if x ? a then x.a else 1",
    "x: builtins.isString x",
    "x: x == null",
];

/// Closed expressions with arithmetic on unknown operands: their overloads
/// stay unresolved in the exported type.
const OVERLOAD_SNIPPETS: &[&str] = &[
    "x: y: x + y",
    "{ a, b ? 1, ... }: a + b",
    "x: builtins.map (y: y + 1) x",
    "builtins.mapAttrs (n: v: v + 1)",
    "rec { f = n: if n == 0 then 1 else n * f (n - 1); g = f; }",
];

/// Closed expressions whose results union a param with a concrete type.
const VAR_UNION_SNIPPETS: &[&str] = &["x: [ x 1 ]", "x: y: if x then y else [ y ]"];

/// Closed expressions whose types reach past what `gen` produces, with
/// neither narrowing, overloads nor var unions.
const PLAIN_SNIPPETS: &[&str] = &[
    "x: y: x // y",
    "f: x: f (f x)",
    "x: x.a.b",
    "{ a, b ? null }: [ a b ]",
    "x: { inherit x; y = x; }",
];

const MAX_FIELDS: usize = 3;

/// Which snippets a program may use.
#[derive(Clone, Copy)]
pub(super) enum Snippets {
    All,
    /// No narrowing, unresolved overloads, var unions, or if/else unions (a
    /// let-bound if/else keeps only its first branch).
    Plain,
}

fn leaf(tc: &TestCase, snippets: Snippets) -> String {
    if tc.draw(generators::booleans()) {
        return match snippets {
            Snippets::All => tc.draw(combined()).1,
            Snippets::Plain => {
                tc.draw(combined().filter(|(ty, _)| !ty.contains_union_or_intersection()))
                    .1
            }
        };
    }
    let mut table = PLAIN_SNIPPETS.to_vec();
    if let Snippets::All = snippets {
        table.extend_from_slice(NARROWING_SNIPPETS);
        table.extend_from_slice(OVERLOAD_SNIPPETS);
        table.extend_from_slice(VAR_UNION_SNIPPETS);
    }
    tc.draw(generators::sampled_from(table)).to_string()
}

/// A leaf, or an attrset of leaves.
pub(super) fn program(tc: &TestCase) -> String {
    program_with(tc, Snippets::All)
}

pub(super) fn program_with(tc: &TestCase, snippets: Snippets) -> String {
    if tc.draw(generators::booleans()) {
        return leaf(tc, snippets);
    }
    let n = tc.draw(
        generators::integers::<usize>()
            .min_value(1)
            .max_value(MAX_FIELDS),
    );
    let fields: Vec<String> = (0..n)
        .map(|i| format!("f{i} = ({});", leaf(tc, snippets)))
        .collect();
    format!("{{ {} }}", fields.join(" "))
}
