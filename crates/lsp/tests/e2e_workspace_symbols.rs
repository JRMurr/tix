mod common;

use common::LspTestHarness;
use indoc::indoc;

/// Workspace symbols search the project index, including files never
/// opened and files created on disk later (reported by the file watcher).
#[tokio::test]
async fn symbols_from_closed_and_created_project_files() {
    let mut h = LspTestHarness::new(&[
        ("tix.toml", "[project]\nincludes = [\"**/*.nix\"]\n"),
        ("user.nix", "let onlyInUser = 2; in onlyInUser"),
    ])
    .await;

    let found = h.workspace_symbols("onlyInUser").await.unwrap_or_default();
    assert!(
        found.iter().any(|s| s.name == "onlyInUser"),
        "expected symbol from never-opened user.nix, got: {found:?}"
    );

    h.create_on_disk("sub/extra.nix", "let createdLater = 1; in createdLater")
        .await;
    let found = h
        .workspace_symbols("createdLater")
        .await
        .unwrap_or_default();
    assert!(
        found.iter().any(|s| s.name == "createdLater"),
        "expected symbol from created sub/extra.nix, got: {found:?}"
    );

    h.shutdown().await;
}

/// Workspace symbols returns symbols from both open files.
#[tokio::test]
async fn symbols_across_files() {
    let mut h = LspTestHarness::new(&[
        (
            "a.nix",
            indoc! {"
                let alpha = 1; in alpha
            "},
        ),
        (
            "b.nix",
            indoc! {"
                let beta = 2; in beta
            "},
        ),
    ])
    .await;

    h.open_and_wait("a.nix").await;
    h.open_and_wait("b.nix").await;

    let symbols = h
        .workspace_symbols("")
        .await
        .expect("workspace_symbols should return results");

    let names: Vec<&str> = symbols.iter().map(|s| s.name.as_str()).collect();
    assert!(
        names.iter().any(|n| n.contains("alpha")),
        "should contain 'alpha' from a.nix, got: {names:?}"
    );
    assert!(
        names.iter().any(|n| n.contains("beta")),
        "should contain 'beta' from b.nix, got: {names:?}"
    );

    h.shutdown().await;
}

/// Workspace symbols query string filters results.
#[tokio::test]
async fn symbols_query_filter() {
    let mut h = LspTestHarness::new(&[(
        "test.nix",
        indoc! {"
            let
              fooBar = 1;
              bazQux = 2;
            in fooBar + bazQux
        "},
    )])
    .await;

    h.open_and_wait("test.nix").await;

    let symbols = h
        .workspace_symbols("foo")
        .await
        .expect("workspace_symbols should return results");

    let names: Vec<&str> = symbols.iter().map(|s| s.name.as_str()).collect();
    assert!(
        names.iter().any(|n| n.contains("fooBar")),
        "query 'foo' should match 'fooBar', got: {names:?}"
    );

    // "bazQux" should be filtered out by the query.
    assert!(
        !names.iter().any(|n| n.contains("bazQux")),
        "query 'foo' should not match 'bazQux', got: {names:?}"
    );

    h.shutdown().await;
}
