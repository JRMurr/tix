// ==============================================================================
// Memory: only open files keep full check results
// ==============================================================================
//
// Acceptance tests for the salsa/snapshot LSP rearchitecture. A full check
// result holds a type for every expression in a file; keeping them for
// closed files or imports is what makes memory grow with the workspace.
// Observed through the `tix.debug.stats` command.

mod common;

use common::LspTestHarness;

/// Closing a file drops its full check result.
#[tokio::test]
async fn close_evicts_check_result() {
    let mut h = LspTestHarness::new(&[("main.nix", "let x = 1; in x")]).await;
    let main = h.workspace.path("main.nix");

    h.open_and_wait("main.nix").await;
    let stats = h.debug_stats().await.expect("tix.debug.stats");
    assert_eq!(stats.checked_files, vec![main.clone()]);

    h.close("main.nix").await;
    let stats = h.debug_stats().await.expect("tix.debug.stats");
    assert!(
        !stats.checked_files.contains(&main),
        "closed file still holds a full check result: {:?}",
        stats.checked_files,
    );

    h.shutdown().await;
}

/// Opening a file needs only its imports' exported types, not their full
/// check results.
#[tokio::test]
async fn imports_are_not_fully_checked() {
    let mut h = LspTestHarness::new(&[
        ("leaf.nix", "{ x = 1; }"),
        ("mid.nix", "import ./leaf.nix"),
        ("main.nix", "(import ./mid.nix).x + 1"),
    ])
    .await;
    let main = h.workspace.path("main.nix");

    h.open_and_wait("main.nix").await;
    let stats = h.debug_stats().await.expect("tix.debug.stats");
    assert_eq!(
        stats.checked_files,
        vec![main],
        "only the open file should be fully checked",
    );

    h.shutdown().await;
}
