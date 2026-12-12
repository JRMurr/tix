// ==============================================================================
// Cancellation and panic isolation of request handlers
// ==============================================================================
//
// Requests run against a database snapshot. An edit cancels the snapshot:
// retriable requests (hover, ...) re-run on the new text, others answer
// ContentModified. `$/cancelRequest` answers RequestCancelled. A panicking
// handler answers InternalError and the server keeps going.

mod common;

use common::{LspTestHarness, TIMEOUT};
use serde_json::{json, Value};
use tix_lsp::gate::HOLD_MARKER;

const CONTENT_MODIFIED: i64 = -32801;
const REQUEST_CANCELLED: i64 = -32800;
const INTERNAL_ERROR: i64 = -32603;

const PANIC_COMMAND: &str = "tix.debug.panic";
const HOLD_COMMAND: &str = "tix.debug.hold";
const MEMORY_COMMAND: &str = "tix.debug.memory";

/// A file whose inference the harness gate holds.
fn held_fixture() -> String {
    format!("{HOLD_MARKER}\nlet x = 1; in x\n")
}

/// A harness with held.nix open and its inference held.
async fn inferring_held_file() -> LspTestHarness {
    let mut h = LspTestHarness::new(&[("held.nix", &held_fixture())]).await;
    h.open("held.nix").await;
    h.wait_held(1).await;
    h
}

async fn response(rx: tokio::sync::oneshot::Receiver<Value>) -> Value {
    tokio::time::timeout(TIMEOUT, rx)
        .await
        .expect("response within TIMEOUT")
        .expect("connection open")
}

fn error_code(resp: &Value) -> Option<i64> {
    resp["error"]["code"].as_i64()
}

/// Feature code runs after the handler dropped its database handle: an
/// edit during held feature code applies at once, and the next request
/// sees the new text without waiting for the held one.
#[tokio::test]
async fn slow_feature_code_does_not_delay_edits() {
    let mut h = LspTestHarness::new(&[("main.nix", "let x = 1; in x")]).await;
    h.open_and_wait("main.nix").await;

    let uri = h.position("main.nix", 0, 0)["textDocument"]["uri"].clone();
    let params = json!({ "command": HOLD_COMMAND, "arguments": [uri] });
    let (_, hold_rx) = h.start_request("workspace/executeCommand", params);
    h.wait_held(1).await;

    h.edit("main.nix", "let x = \"s\"; in x").await;
    let (_, hover_rx) = h.start_request("textDocument/hover", h.position("main.nix", 0, 4));
    let hover = response(hover_rx).await;
    let contents = hover["result"]["contents"].to_string();
    assert!(
        contents.contains("string"),
        "hover should see the edited text, got: {hover}"
    );

    h.release();
    let resp = response(hold_rx).await;
    assert_eq!(error_code(&resp), None, "{resp}");

    h.shutdown().await;
}

/// A hover blocked on a held inference is retried on the edited text
/// instead of waiting for (or failing with) the stale inference.
#[tokio::test]
async fn edit_retries_cancelled_hover() {
    let mut h = inferring_held_file().await;

    let params = h.position("held.nix", 1, 4);
    let (_, rx) = h.start_request("textDocument/hover", params);
    h.edit("held.nix", "let x = \"s\"; in x").await;

    let resp = response(rx).await;
    assert_eq!(error_code(&resp), None, "{resp}");

    h.shutdown().await;
}

/// A non-retriable request whose snapshot an edit cancels answers
/// ContentModified.
#[tokio::test]
async fn edit_cancels_code_action_with_content_modified() {
    let mut h = inferring_held_file().await;

    let uri = h.position("held.nix", 0, 0)["textDocument"].clone();
    let params = json!({
        "textDocument": uri,
        "range": {
            "start": { "line": 0, "character": 0 },
            "end": { "line": 0, "character": 0 }
        },
        "context": { "diagnostics": [] }
    });
    // The request snapshots the held text before the edit is processed.
    let (_, rx) = h.start_request("textDocument/codeAction", params);
    h.edit("held.nix", "let x = 1; in x").await;

    let resp = response(rx).await;
    assert_eq!(error_code(&resp), Some(CONTENT_MODIFIED), "{resp}");

    h.shutdown().await;
}

/// `$/cancelRequest` answers RequestCancelled right away, even while the
/// handler is still blocked.
#[tokio::test]
async fn cancel_request_answers_request_cancelled() {
    let mut h = inferring_held_file().await;

    let params = h.position("held.nix", 1, 4);
    let (id, rx) = h.start_request("textDocument/hover", params);
    h.cancel_request(id);

    let resp = response(rx).await;
    assert_eq!(error_code(&resp), Some(REQUEST_CANCELLED), "{resp}");

    h.shutdown().await;
}

/// A panicking handler answers InternalError; later requests still work.
#[tokio::test]
async fn panicking_handler_does_not_kill_server() {
    let mut h = LspTestHarness::new(&[("main.nix", "let x = 1; in x")]).await;
    h.open_and_wait("main.nix").await;

    let params = json!({ "command": PANIC_COMMAND, "arguments": [] });
    let (_, rx) = h.start_request("workspace/executeCommand", params);
    let resp = response(rx).await;
    assert_eq!(error_code(&resp), Some(INTERNAL_ERROR), "{resp}");

    let hover = h.hover("main.nix", 0, 4).await.expect("hover after panic");
    let lsp_types::HoverContents::Markup(content) = hover.contents else {
        panic!("expected markup hover, got {:?}", hover.contents);
    };
    assert!(content.value.contains("int"), "{}", content.value);

    h.shutdown().await;
}

/// Regression: `tix.debug.memory` cancels running queries like an edit,
/// but nothing rescheduled the cancelled diagnostics job, so diagnostics
/// stayed stale until the next edit.
#[tokio::test]
async fn memory_report_reschedules_diagnostics() {
    let mut h = inferring_held_file().await;

    let params = json!({ "command": MEMORY_COMMAND, "arguments": [] });
    let (_, rx) = h.start_request("workspace/executeCommand", params);
    let resp = response(rx).await;
    assert_eq!(error_code(&resp), None, "{resp}");
    // The report cancelled the held run; only a rescheduled one publishes.
    h.release();

    let diags = h.wait_for_diagnostics("held.nix", TIMEOUT).await;
    assert!(diags.is_some(), "no diagnostics after the memory report");

    h.shutdown().await;
}
