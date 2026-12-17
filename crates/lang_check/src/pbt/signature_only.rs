// ==============================================================================
// Property-Based Tests for SignatureOnly inference
// ==============================================================================
//
// SignatureOnly skips name/expr canonicalization, so its signature and
// diagnostics must match Full inference exactly.

use std::sync::Arc;

use hegel::TestCase;

use super::gen;
use super::NixTextStr;
use crate::{CheckBuilder, CheckResult, InferenceMode};

fn check(text: &str, mode: InferenceMode) -> CheckResult {
    CheckBuilder::from_source(text, Arc::default(), Default::default(), Arc::default())
        .mode(mode)
        .run()
}

#[track_caller]
fn assert_same_signature(text: NixTextStr) {
    let full = check(&text, InferenceMode::Full);
    let sig_only = check(&text, InferenceMode::SignatureOnly);

    let full_sig = crate::extract_file_signature(&full).map(|s| s.scheme.ty().clone());
    let only_sig = crate::extract_file_signature(&sig_only).map(|s| s.scheme.ty().clone());
    match (&full_sig, &only_sig) {
        (Some(a), Some(b)) => assert!(
            a.structurally_eq(b),
            "source: {text}\nfull: {a}\nsignature-only: {b}"
        ),
        (None, None) => {}
        _ => panic!("source: {text}\nfull: {full_sig:?}\nsignature-only: {only_sig:?}"),
    }

    assert_eq!(full.diagnostics, sig_only.diagnostics, "source: {text}");
}

#[hegel::test(test_cases = 256)]
fn signature_only_matches_full(tc: TestCase) {
    let (_, text) = tc.draw(gen::combined());
    assert_same_signature(text);
}

#[hegel::test(test_cases = 128)]
fn signature_only_matches_full_type_directed(tc: TestCase) {
    let (_, text) = gen::nix_text_from_ty(&tc);
    assert_same_signature(text);
}

/// SignatureOnly must not canonicalize per-name/per-expr types.
#[test]
fn signature_only_skips_maps() {
    let result = check("let f = x: x; in f 1", InferenceMode::SignatureOnly);
    let inf = result.inference.expect("inference result");
    assert!(inf.name_ty_map.iter().next().is_none());
    assert!(inf.expr_ty_map.iter().next().is_none());
    assert!(inf.signature.is_some());
}

/// A local scheme reached through an instance with no materialized vars
/// is inlined into the export, which then holds no per-check scheme.
#[test]
fn signature_only_inlines_unmaterialized_local() {
    assert_same_signature("let a = { b = let c = [ (p: true) ]; in c; }.b; in a".into());
}
