// ==============================================================================
// Property-Based Tests for the Inference Budget
// ==============================================================================
//
// Abandoning a binding group types it `any`, keeping the bounds recorded so
// far. Those hold, so a budget may hide errors but never add one.

use std::collections::HashMap;
use std::sync::Arc;

use hegel::generators;
use hegel::TestCase;

use super::gen;
use crate::aliases::TypeAliasRegistry;
use crate::diagnostic::Severity;
use crate::{CheckBuilder, CheckResult, InferenceLimits};

const DEPTH: u32 = 3;
const MAX_BINDINGS: usize = 4;
const MAX_BUDGET: u64 = 400;

/// Bindings of generated expressions, and bindings using them.
fn program(tc: &TestCase) -> String {
    let n = tc.draw(
        generators::integers::<usize>()
            .min_value(1)
            .max_value(MAX_BINDINGS),
    );
    let mut src = String::from("let\n");
    for i in 0..n {
        let (_, text) = tc.draw(gen::nix_texts(DEPTH));
        src.push_str(&format!("  b{i} = {text};\n"));
    }
    let names: Vec<_> = (0..n).map(|i| format!("b{i}")).collect();
    src.push_str(&format!("  all = [ {} ];\n", names.join(" ")));
    src.push_str("  first = { x = b0; }.x;\n");
    src.push_str(&format!(
        "in {{ inherit all first {}; }}\n",
        names.join(" ")
    ));
    src
}

fn check(src: &str, binding_budget: u64) -> CheckResult {
    let limits = InferenceLimits {
        binding_budget,
        ..Default::default()
    };
    CheckBuilder::from_source(
        src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .limits(limits)
    .run()
}

fn errors(result: &CheckResult) -> Vec<String> {
    result
        .diagnostics
        .iter()
        .filter(|d| d.kind.severity() == Severity::Error)
        .map(|d| format!("{:?} {}", d.at_expr, d.kind.code()))
        .collect()
}

#[hegel::test(test_cases = 256)]
fn test_budget_adds_no_errors(tc: TestCase) {
    let src = program(&tc);
    let budget = tc.draw(generators::integers::<u64>().max_value(MAX_BUDGET));

    let full = errors(&check(&src, crate::DEFAULT_BINDING_BUDGET));
    let budgeted = check(&src, budget);

    for error in errors(&budgeted) {
        assert!(
            full.contains(&error),
            "{error} not in {full:?}\nsource: {src}"
        );
    }
    assert!(budgeted.inference.is_some(), "source: {src}");
}
