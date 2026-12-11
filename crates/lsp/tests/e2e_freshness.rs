// ==============================================================================
// Freshness: diagnostics always reflect the latest inputs
// ==============================================================================
//
// Acceptance tests for the salsa/snapshot LSP rearchitecture. Each covers a
// way the server can show results computed from stale inputs: stale imports,
// unobserved on-disk changes, and stale in-flight inference.

mod common;

use common::{LspTestHarness, TIMEOUT};
use indoc::indoc;
use std::time::Duration;

/// Bindings in the slow-inference fixture. Inference time is linear in it;
/// 120 takes ~10s in a test build, well past `TIMEOUT`. A release build is
/// faster and would pass vacuously.
const SLOW_FIXTURE_BINDINGS: usize = 120;

/// Fields of each binding's local polymorphic helper.
const HELPER_FIELDS: usize = 60;

/// Instantiations of each helper.
const HELPER_CALLS: usize = 40;

/// Time for the server to get from `didOpen` into inference of the slow
/// fixture (parse + lower take milliseconds).
const INFERENCE_START_GRACE: Duration = Duration::from_millis(500);

/// A file whose inference is slow: each binding instantiates a large local
/// polymorphic helper many times, so inference is heavy per line.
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

/// Upper bound on a completion answered from the last complete check. Far
/// below the slow fixture's check time.
const STALE_COMPLETION_BUDGET: Duration = Duration::from_secs(2);

/// While the newest text's check is slow, completion answers from the last
/// complete check (mapped onto the newest tree) instead of waiting.
#[tokio::test]
async fn completion_uses_last_check_while_new_check_runs() {
    let fast = "let\n  foo = { bar = 1; };\nin foo.bar\n";
    let mut h = LspTestHarness::new(&[("main.nix", fast)]).await;
    h.open_and_wait("main.nix").await;

    // Same `foo`, plus the slow fixture's bindings; cursor after `foo.`.
    let slow = slow_fixture(SLOW_FIXTURE_BINDINGS);
    let slow_bindings: String = slow
        .lines()
        .filter(|l| l.starts_with("  f"))
        .map(|l| format!("{l}\n"))
        .collect();
    let last = SLOW_FIXTURE_BINDINGS - 1;
    let edited =
        format!("let\n  foo = {{ bar = 1; }};\n{slow_bindings}  slow = f{last} 1;\nin foo.\n");
    let line = (edited.lines().count() - 1) as u32;
    h.edit("main.nix", &edited).await;
    tokio::time::sleep(INFERENCE_START_GRACE).await;

    let start = std::time::Instant::now();
    let items = h
        .complete("main.nix", line, "in foo.".len() as u32)
        .await
        .expect("completion response");
    let elapsed = start.elapsed();

    assert!(
        elapsed < STALE_COMPLETION_BUDGET,
        "completion waited {elapsed:?} for the new check"
    );
    let labels: Vec<String> = match items {
        lsp_types::CompletionResponse::Array(items) => items,
        lsp_types::CompletionResponse::List(list) => list.items,
    }
    .into_iter()
    .map(|i| i.label)
    .collect();
    assert!(
        labels.iter().any(|l| l == "bar"),
        "expected `bar` from the last check, got: {labels:?}"
    );

    h.shutdown().await;
}

fn mentions(diags: &[lsp_types::Diagnostic], needle: &str) -> bool {
    diags.iter().any(|d| d.message.contains(needle))
}

/// Break an imported file's export, then revert it: the importer's error
/// must appear and then clear, without reopening anything.
#[tokio::test]
async fn importer_clears_after_import_reverted() {
    let mut h = LspTestHarness::new(&[
        ("lib.nix", "{ x = 1; }"),
        ("main.nix", "let lib = import ./lib.nix; in lib.x + 1"),
    ])
    .await;

    h.open_and_wait("lib.nix").await;
    let diags = h.open_and_wait("main.nix").await.unwrap();
    assert!(diags.diagnostics.is_empty(), "{:?}", diags.diagnostics);

    h.edit("lib.nix", "{ y = 1; }").await;
    let diags = h
        .wait_for_diagnostics("main.nix", TIMEOUT)
        .await
        .expect("main.nix diagnostics after breaking lib.nix");
    assert!(
        mentions(&diags.diagnostics, "x"),
        "expected missing-field error for `x`, got: {:?}",
        diags.diagnostics,
    );

    h.edit("lib.nix", "{ x = 1; }").await;
    let diags = h
        .wait_for_diagnostics("main.nix", TIMEOUT)
        .await
        .expect("main.nix diagnostics after reverting lib.nix");
    assert!(
        diags.diagnostics.is_empty(),
        "error should clear after revert, got: {:?}",
        diags.diagnostics,
    );

    h.shutdown().await;
}

/// main.nix (open) → mid.nix (never opened) → leaf.nix (open). Editing
/// leaf.nix's export must reach main.nix through the closed mid.nix.
#[tokio::test]
async fn edit_propagates_through_closed_import() {
    let mut h = LspTestHarness::new(&[
        ("leaf.nix", "{ x = 1; }"),
        ("mid.nix", "import ./leaf.nix"),
        ("main.nix", "(import ./mid.nix).x + 1"),
    ])
    .await;

    h.open_and_wait("leaf.nix").await;
    let diags = h.open_and_wait("main.nix").await.unwrap();
    assert!(diags.diagnostics.is_empty(), "{:?}", diags.diagnostics);

    h.edit("leaf.nix", "{ y = 1; }").await;
    let diags = h
        .wait_for_diagnostics("main.nix", TIMEOUT)
        .await
        .expect("main.nix should be re-checked when leaf.nix changes");
    assert!(
        mentions(&diags.diagnostics, "x"),
        "expected missing-field error for `x`, got: {:?}",
        diags.diagnostics,
    );

    h.shutdown().await;
}

/// A closed import changes on disk (e.g. `git checkout`). The editor's file
/// watcher reports it; the open importer must be re-checked.
#[tokio::test]
async fn watched_file_change_rechecks_importer() {
    let mut h = LspTestHarness::new(&[
        ("lib.nix", "{ x = 1; }"),
        ("main.nix", "let lib = import ./lib.nix; in lib.x + 1"),
    ])
    .await;

    let diags = h.open_and_wait("main.nix").await.unwrap();
    assert!(diags.diagnostics.is_empty(), "{:?}", diags.diagnostics);

    h.change_on_disk("lib.nix", "{ y = 1; }").await;
    let diags = h
        .wait_for_diagnostics("main.nix", TIMEOUT)
        .await
        .expect("main.nix should be re-checked after lib.nix changed on disk");
    assert!(
        mentions(&diags.diagnostics, "x"),
        "expected missing-field error for `x`, got: {:?}",
        diags.diagnostics,
    );

    h.shutdown().await;
}

/// An edit arriving during a slow inference must cancel it: diagnostics for
/// the new text arrive promptly instead of after the stale run finishes.
#[tokio::test]
async fn edit_cancels_slow_inference() {
    let mut h = LspTestHarness::new(&[("slow.nix", &slow_fixture(SLOW_FIXTURE_BINDINGS))]).await;

    h.open("slow.nix").await;
    // Let the server start inferring the slow text; an edit sent right away
    // would be coalesced with the open and the slow text never analyzed.
    tokio::time::sleep(INFERENCE_START_GRACE).await;
    h.edit("slow.nix", "let x = y; in x").await;

    let diags = h
        .wait_for_diagnostics("slow.nix", TIMEOUT)
        .await
        .expect("diagnostics for the edited text should not wait on the stale inference");
    assert!(
        mentions(&diags.diagnostics, "y"),
        "expected unresolved `y` from the latest text, got: {:?}",
        diags.diagnostics,
    );

    h.shutdown().await;
}

/// The plain single-file edit → revert cycle, with an unrelated error-free
/// edit in between, must always end on the reverted text's diagnostics.
#[tokio::test]
async fn edit_then_revert_restores_diagnostics() {
    let original = indoc! {"
        let x = 1;
        in x + 1
    "};
    let mut h = LspTestHarness::new(&[("test.nix", original)]).await;

    let diags = h.open_and_wait("test.nix").await.unwrap();
    assert!(diags.diagnostics.is_empty(), "{:?}", diags.diagnostics);

    h.edit("test.nix", "let x = 1;\nin x + z\n").await;
    let diags = h.wait_for_diagnostics("test.nix", TIMEOUT).await.unwrap();
    assert!(mentions(&diags.diagnostics, "z"), "{:?}", diags.diagnostics);

    h.edit("test.nix", original).await;
    let diags = h.wait_for_diagnostics("test.nix", TIMEOUT).await.unwrap();
    assert!(
        diags.diagnostics.is_empty(),
        "error should clear after revert, got: {:?}",
        diags.diagnostics,
    );

    h.shutdown().await;
}
