// ==============================================================================
// Property-Based Tests for Signature stability across inferences
// ==============================================================================
//
// Salsa backdates `file_signature` when the new value `Eq`s the old one. Two
// inferences of the same source, or of a source whose export is untouched,
// must therefore yield equal `Signature`s with equal hashes.

use super::gen::combined;
use crate::signature_tests::{hash_of, try_signature_of};

/// Binding name for the unused padding; `gen` only draws `_pbt_` idents.
const PAD_NAME: &str = "__sig_pad";

#[hegel::test]
fn reinference_signature_stable(tc: hegel::TestCase) {
    let (_, src) = tc.draw(combined());
    let Some(first) = try_signature_of(&src) else {
        return;
    };
    let second = try_signature_of(&src).expect("second inference lost the signature");

    assert_eq!(first, second, "{first} vs {second}\n{src}");
    assert_eq!(hash_of(&first), hash_of(&second), "{src}");
}

/// An unused `let` in front shifts arena indices and inference var ids
/// without changing the exported type.
#[hegel::test]
fn unused_binding_keeps_signature(tc: hegel::TestCase) {
    let (_, src) = tc.draw(combined());
    let (_, pad) = tc.draw(combined());
    let padded = format!("let {PAD_NAME} = {pad}; in ({src})");

    let (Some(plain), Some(padded_sig)) = (try_signature_of(&src), try_signature_of(&padded))
    else {
        return;
    };

    assert_eq!(
        plain, padded_sig,
        "{plain} vs {padded_sig}\n{src}\nvs\n{padded}"
    );
    assert_eq!(hash_of(&plain), hash_of(&padded_sig), "{src}");
}
