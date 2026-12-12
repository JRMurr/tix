// ==============================================================================
// Property-Based Tests for the Cancel Hook
// ==============================================================================
//
// A cancel hook that never fires must be invisible: inference with it gives
// the same types, diagnostics and outcome as inference without it, and the
// syntax pipeline the same result.

use std::collections::HashMap;
use std::sync::Arc;

use hegel::TestCase;

use super::gen;
use crate::aliases::TypeAliasRegistry;
use crate::{CancelCheck, CheckBuilder, CheckResult};

/// Nesting depth of generated expressions.
const DEPTH: u32 = 5;

fn check(src: &str, cancel: Option<CancelCheck>) -> CheckResult {
    CheckBuilder::from_source(
        src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .cancel_check(cancel)
    .run()
}

/// Display form of everything a caller can observe in a `CheckResult`.
fn render(result: &CheckResult) -> String {
    let inf = result.inference.as_ref().expect("inference result");
    let names = inf
        .name_ty_map
        .iter()
        .map(|(id, ty)| format!("{id:?}: {}", inf.arena.display(*ty)));
    let exprs = inf
        .expr_ty_map
        .iter()
        .map(|(id, ty)| format!("{id:?}: {}", inf.arena.display(*ty)));
    let sig = inf.file_sig_ty.map(|ty| inf.arena.display(ty).to_string());
    let lines: Vec<String> = names.chain(exprs).collect();

    format!(
        "{:?}\n{}\nsig: {sig:?}\n{:?}",
        result.outcome,
        lines.join("\n"),
        result.diagnostics,
    )
}

#[hegel::test(test_cases = 256)]
fn test_idle_cancel_is_noop(tc: TestCase) {
    let (_, src) = tc.draw(gen::nix_texts(DEPTH));

    let plain = check(&src, None);
    let hooked = check(&src, Some(CancelCheck::new(|| false)));

    assert_eq!(render(&plain), render(&hooked), "source: {src}");
}

#[hegel::test(test_cases = 256)]
fn test_idle_cancel_syntax_noop(tc: TestCase) {
    let (_, src) = tc.draw(gen::nix_texts(DEPTH));
    let root = || rnix::Root::parse(&src).tree();

    let plain = lang_ast::run_syntax_pipeline_on(root());
    let hooked = lang_ast::try_syntax_pipeline_on(root(), CancelCheck::new(|| false));

    assert_eq!(
        format!("{plain:?}"),
        format!("{:?}", hooked.unwrap()),
        "source: {src}"
    );
}
