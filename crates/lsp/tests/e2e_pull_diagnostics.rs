mod common;

use std::time::Duration;

use common::{ClientDiagnostics, LspTestHarness, TIMEOUT};
use indoc::indoc;
use lsp_types::*;

const REFRESH: &str = "workspace/diagnostic/refresh";

/// Long enough for the push debounce (50 ms) and a check to finish.
const QUIET: Duration = Duration::from_millis(500);

const UNRESOLVED: &str = "undefinedName";

async fn pull_harness(files: &[(&str, &str)]) -> LspTestHarness {
    LspTestHarness::with_diagnostics(files, ClientDiagnostics::Pull).await
}

fn full(report: DocumentDiagnosticReport) -> FullDocumentDiagnosticReport {
    match report {
        DocumentDiagnosticReport::Full(full) => full.full_document_diagnostic_report,
        DocumentDiagnosticReport::Unchanged(u) => panic!("expected full report, got {u:?}"),
    }
}

#[tokio::test]
async fn pull_returns_diagnostics_for_open_file() {
    let mut h = pull_harness(&[("main.nix", UNRESOLVED)]).await;
    h.open("main.nix").await;

    let report = h.pull_diagnostics("main.nix", None).await.expect("report");
    let report = full(report);

    assert!(report.result_id.is_some(), "full report carries a resultId");
    assert!(
        report.items.iter().any(|d| d.message.contains(UNRESOLVED)),
        "expected unresolved-name diagnostic, got {:?}",
        report.items
    );

    h.shutdown().await;
}

#[tokio::test]
async fn same_result_id_returns_unchanged() {
    let mut h = pull_harness(&[("main.nix", UNRESOLVED)]).await;
    h.open("main.nix").await;

    let first = full(h.pull_diagnostics("main.nix", None).await.expect("report"));
    let id = first.result_id.expect("resultId");

    let second = h
        .pull_diagnostics("main.nix", Some(&id))
        .await
        .expect("report");
    let DocumentDiagnosticReport::Unchanged(unchanged) = second else {
        panic!("expected unchanged, got {second:?}");
    };
    assert_eq!(unchanged.unchanged_document_diagnostic_report.result_id, id);

    h.shutdown().await;
}

#[tokio::test]
async fn editing_import_sends_refresh() {
    let mut h = pull_harness(&[
        ("lib.nix", "{ x = 1; }"),
        (
            "main.nix",
            indoc! {"
                let lib = import ./lib.nix;
                in lib.x + 1
            "},
        ),
    ])
    .await;
    h.open("lib.nix").await;
    h.open("main.nix").await;

    let before = full(h.pull_diagnostics("main.nix", None).await.expect("report"));
    assert!(before.items.is_empty(), "{:?}", before.items);
    let id = before.result_id.expect("resultId");

    // Drop the refresh caused by opening the second file.
    let _ = h.wait_for_server_request(REFRESH, QUIET).await;

    h.edit("lib.nix", "{ y = 1; }").await;
    assert!(
        h.wait_for_server_request(REFRESH, TIMEOUT).await,
        "editing an imported file must ask the client to re-pull"
    );

    let after = h
        .pull_diagnostics("main.nix", Some(&id))
        .await
        .expect("report");
    let after = full(after);
    assert!(
        !after.items.is_empty(),
        "main.nix should report the missing field after the edit"
    );
    assert_ne!(after.result_id.as_deref(), Some(id.as_str()));

    h.shutdown().await;
}

#[tokio::test]
async fn single_open_file_edit_sends_no_refresh() {
    let mut h = pull_harness(&[("main.nix", "1")]).await;
    h.open("main.nix").await;
    h.edit("main.nix", UNRESOLVED).await;

    assert!(!h.wait_for_server_request(REFRESH, QUIET).await);

    h.shutdown().await;
}

#[tokio::test]
async fn no_push_when_pull_is_active() {
    let mut h = pull_harness(&[("main.nix", UNRESOLVED)]).await;
    h.open("main.nix").await;
    let _ = h.pull_diagnostics("main.nix", None).await.expect("report");
    h.edit("main.nix", "1 + undefinedOther").await;
    h.close("main.nix").await;

    assert!(
        h.wait_for_diagnostics("main.nix", QUIET).await.is_none(),
        "pull clients must not get publishDiagnostics"
    );

    h.shutdown().await;
}

#[tokio::test]
async fn client_without_pull_gets_push() {
    let mut h =
        LspTestHarness::with_diagnostics(&[("main.nix", UNRESOLVED)], ClientDiagnostics::Push)
            .await;

    let diags = h
        .open_and_wait("main.nix")
        .await
        .expect("pushed diagnostics");
    assert!(diags
        .diagnostics
        .iter()
        .any(|d| d.message.contains(UNRESOLVED)));

    h.shutdown().await;
}
