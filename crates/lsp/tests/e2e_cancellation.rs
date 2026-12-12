// ==============================================================================
// Cancellation and panic isolation of request handlers
// ==============================================================================
//
// Requests run against a database snapshot. An edit cancels the snapshot:
// retriable requests (hover, ...) re-run on the new text, others answer
// ContentModified. `$/cancelRequest` answers RequestCancelled. A panicking
// handler answers InternalError and the server keeps going.

mod common;

use std::time::Duration;

use common::{LspTestHarness, TIMEOUT};
use serde_json::{json, Value};

/// Bindings in the slow-inference fixture: well past `TIMEOUT` to infer in
/// a debug build (same fixture as e2e_freshness).
const SLOW_FIXTURE_BINDINGS: usize = 120;

/// Fields of each binding's local polymorphic helper.
const HELPER_FIELDS: usize = 60;

/// Instantiations of each helper.
const HELPER_CALLS: usize = 40;

/// Time for the server to get from `didOpen` into inference of the slow
/// fixture.
const INFERENCE_START_GRACE: Duration = Duration::from_millis(500);

const CONTENT_MODIFIED: i64 = -32801;
const REQUEST_CANCELLED: i64 = -32800;
const INTERNAL_ERROR: i64 = -32603;

const PANIC_COMMAND: &str = "tix.debug.panic";

fn slow_fixture(bindings: usize) -> String {
    let fields: String = (0..HELPER_FIELDS)
        .map(|j| format!(" v{j} = [ y ]; w{j} = z: z y;"))
        .collect();
    let calls = " (g x).a".repeat(HELPER_CALLS);

    let mut src = String::from("let\n");
    for i in 0..bindings {
        src.push_str(&format!(
            "  f{i} = x: let g = y: {{ a = y;{fields} }}; in [{calls} ];\n"
        ));
    }
    let last = bindings - 1;
    src.push_str(&format!("in f{last} 1\n"));
    src
}

/// A harness with slow.nix open and its inference running.
async fn inferring_slow_file() -> LspTestHarness {
    let mut h = LspTestHarness::new(&[("slow.nix", &slow_fixture(SLOW_FIXTURE_BINDINGS))]).await;
    h.open("slow.nix").await;
    tokio::time::sleep(INFERENCE_START_GRACE).await;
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

const SLEEP_COMMAND: &str = "tix.debug.sleep";

/// How long the sleep command's feature phase takes.
const FEATURE_SLEEP: Duration = Duration::from_secs(3);

/// Time for the sleep command to snapshot the file and start sleeping.
const SNAPSHOT_GRACE: Duration = Duration::from_millis(300);

/// Feature code runs after the handler dropped its database handle: an
/// edit during slow feature code applies at once, and the next request
/// sees the new text without waiting for the slow one.
#[tokio::test]
async fn slow_feature_code_does_not_delay_edits() {
    let mut h = LspTestHarness::new(&[("main.nix", "let x = 1; in x")]).await;
    h.open_and_wait("main.nix").await;

    let uri = h.position("main.nix", 0, 0)["textDocument"]["uri"].clone();
    let params = json!({
        "command": SLEEP_COMMAND,
        "arguments": [uri, FEATURE_SLEEP.as_millis() as u64],
    });
    let (_, sleep_rx) = h.start_request("workspace/executeCommand", params);
    tokio::time::sleep(SNAPSHOT_GRACE).await;

    let start = std::time::Instant::now();
    h.edit("main.nix", "let x = \"s\"; in x").await;
    let hover = h.hover("main.nix", 0, 4).await.expect("hover on x");
    let elapsed = start.elapsed();

    assert!(
        elapsed < FEATURE_SLEEP / 2,
        "edit + hover took {elapsed:?}: blocked by the sleeping handler"
    );
    assert!(
        format!("{:?}", hover.contents).contains("string"),
        "hover should see the edited text, got: {:?}",
        hover.contents
    );

    let resp = response_within(sleep_rx, FEATURE_SLEEP + TIMEOUT).await;
    assert_eq!(error_code(&resp), None, "{resp}");

    h.shutdown().await;
}

async fn response_within(rx: tokio::sync::oneshot::Receiver<Value>, timeout: Duration) -> Value {
    tokio::time::timeout(timeout, rx)
        .await
        .expect("response within timeout")
        .expect("connection open")
}

/// A hover blocked on a slow inference is retried on the edited text
/// instead of waiting for (or failing with) the stale inference.
#[tokio::test]
async fn edit_retries_cancelled_hover() {
    let mut h = inferring_slow_file().await;

    let params = h.position("slow.nix", 0, 0);
    let (_, rx) = h.start_request("textDocument/hover", params);
    h.edit("slow.nix", "let x = 1; in x").await;

    let resp = response(rx).await;
    assert_eq!(error_code(&resp), None, "{resp}");

    h.shutdown().await;
}

/// A non-retriable request whose snapshot an edit cancels answers
/// ContentModified.
#[tokio::test]
async fn edit_cancels_code_action_with_content_modified() {
    let mut h = inferring_slow_file().await;

    let uri = h.position("slow.nix", 0, 0)["textDocument"].clone();
    let params = json!({
        "textDocument": uri,
        "range": {
            "start": { "line": 0, "character": 0 },
            "end": { "line": 0, "character": 0 }
        },
        "context": { "diagnostics": [] }
    });
    let (_, rx) = h.start_request("textDocument/codeAction", params);
    // Let the code action block on the running inference before editing.
    tokio::time::sleep(INFERENCE_START_GRACE).await;
    h.edit("slow.nix", "let x = 1; in x").await;

    let resp = response(rx).await;
    assert_eq!(error_code(&resp), Some(CONTENT_MODIFIED), "{resp}");

    h.shutdown().await;
}

/// `$/cancelRequest` answers RequestCancelled right away, even while the
/// handler is still blocked.
#[tokio::test]
async fn cancel_request_answers_request_cancelled() {
    let mut h = inferring_slow_file().await;

    let params = h.position("slow.nix", 0, 0);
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

/// Bindings for a fixture whose inference outlasts `INFERENCE_START_GRACE`
/// but finishes within `TIMEOUT` (~1.7 s optimized).
const MEDIUM_FIXTURE_BINDINGS: usize = 40;

const MEMORY_COMMAND: &str = "tix.debug.memory";

/// Regression: `tix.debug.memory` cancels running queries like an edit,
/// but nothing rescheduled the cancelled diagnostics job, so diagnostics
/// stayed stale until the next edit.
#[tokio::test]
async fn memory_report_reschedules_diagnostics() {
    let mut h = LspTestHarness::new(&[("slow.nix", &slow_fixture(MEDIUM_FIXTURE_BINDINGS))]).await;
    h.open("slow.nix").await;
    tokio::time::sleep(INFERENCE_START_GRACE).await;

    let params = json!({ "command": MEMORY_COMMAND, "arguments": [] });
    h.request("workspace/executeCommand", params)
        .await
        .expect("memory report");

    let diags = h.wait_for_diagnostics("slow.nix", TIMEOUT).await;
    assert!(diags.is_some(), "no diagnostics after the memory report");

    h.shutdown().await;
}
