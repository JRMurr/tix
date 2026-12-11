mod common;

use common::LspTestHarness;
use indoc::indoc;
use lsp_types::*;

/// Dot completion shows attrset fields after analysis completes.
#[tokio::test]
async fn dot_completion_after_analysis() {
    let mut h = LspTestHarness::new(&[(
        "test.nix",
        indoc! {"
            let lib = { id = x: x; add = x: y: x + y; };
            in lib.
            #      ^1
        "},
    )])
    .await;

    h.open_and_wait("test.nix").await;

    let m = h.markers("test.nix");
    let completions = h
        .complete("test.nix", m[&1].line, m[&1].character)
        .await
        .expect("completion should return results");

    let items = match completions {
        CompletionResponse::Array(items) => items,
        CompletionResponse::List(list) => list.items,
    };

    let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
    assert!(
        labels.contains(&"id"),
        "should complete 'id', got: {labels:?}"
    );
    assert!(
        labels.contains(&"add"),
        "should complete 'add', got: {labels:?}"
    );

    h.shutdown().await;
}

/// Completion before analysis completes should still return something
/// (at minimum, a parse-only completion or no crash).
#[tokio::test]
async fn completion_before_analysis_no_crash() {
    let mut h = LspTestHarness::new(&[(
        "test.nix",
        indoc! {"
            let lib = { foo = 1; bar = 2; };
            in lib.
            #      ^1
        "},
    )])
    .await;

    h.open("test.nix").await;

    // Request completion immediately — don't wait for diagnostics.
    let m = h.markers("test.nix");
    let _completions = h.complete("test.nix", m[&1].line, m[&1].character).await;
    // We don't assert specific items here — the point is that it doesn't crash.

    h.shutdown().await;
}

/// Completion at a let-binding reference position should include bound names.
#[tokio::test]
async fn let_binding_completion() {
    let mut h = LspTestHarness::new(&[(
        "test.nix",
        indoc! {"
            let alpha = 1; beta = 2; gamma = 3;
            in a
            #   ^1
        "},
    )])
    .await;

    h.open_and_wait("test.nix").await;

    let m = h.markers("test.nix");
    let completions = h
        .complete("test.nix", m[&1].line, m[&1].character)
        .await
        .expect("completion should return results");

    let items = match completions {
        CompletionResponse::Array(items) => items,
        CompletionResponse::List(list) => list.items,
    };

    let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
    assert!(
        labels.contains(&"alpha"),
        "should complete 'alpha', got: {labels:?}"
    );

    h.shutdown().await;
}

/// Labels completed at marker 1 of `name`, after opening it.
async fn labels_at_marker(h: &mut LspTestHarness, name: &str) -> Vec<String> {
    h.open_and_wait(name).await;
    let m = h.markers(name);
    let completions = h
        .complete(name, m[&1].line, m[&1].character)
        .await
        .expect("completion should return results");
    let items = match completions {
        CompletionResponse::Array(items) => items,
        CompletionResponse::List(list) => list.items,
    };
    items.into_iter().map(|item| item.label).collect()
}

/// An imported value's type lives in the import's arena (`Extern`);
/// completion must follow it there.
#[tokio::test]
async fn completion_through_imports() {
    let mut h = LspTestHarness::new(&[
        ("a.nix", "{ val = 42; mk = { name, src }: name; }"),
        ("b.nix", "{ a = import ./a.nix; }"),
        (
            "dot.nix",
            indoc! {"
                let a = import ./a.nix;
                in a.
                #    ^1
            "},
        ),
        (
            "nested.nix",
            indoc! {"
                let b = import ./b.nix;
                in b.a.
                #      ^1
            "},
        ),
        (
            "with.nix",
            indoc! {"
                with import ./a.nix; v
                #                    ^1
            "},
        ),
        (
            "callsite.nix",
            indoc! {"
                let a = import ./a.nix;
                in a.mk { }
                #        ^1
            "},
        ),
    ])
    .await;

    for (file, expected) in [
        ("dot.nix", "val"),
        ("nested.nix", "val"),
        ("with.nix", "val"),
        ("callsite.nix", "src"),
    ] {
        let labels = labels_at_marker(&mut h, file).await;
        assert!(labels.iter().any(|l| l == expected), "{file}: {labels:?}");
    }

    h.shutdown().await;
}
