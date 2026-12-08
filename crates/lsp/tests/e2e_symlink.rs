// Regression tests for #23: when the client addresses files through a
// symlink (e.g. `/home -> /var/home`), every URI the server sends back must
// use the client's path, not the symlink-resolved one.

mod common;

use common::{LspTestHarness, TIMEOUT};
use indoc::indoc;
use tower_lsp::lsp_types::*;

fn location_uri(resp: &GotoDefinitionResponse) -> &Url {
    match resp {
        GotoDefinitionResponse::Scalar(loc) => &loc.uri,
        GotoDefinitionResponse::Array(locs) => &locs[0].uri,
        GotoDefinitionResponse::Link(links) => &links[0].target_uri,
    }
}

#[tokio::test]
async fn diagnostics_use_client_uri() {
    let mut h = LspTestHarness::with_symlinked_root(&[("a.nix", "1 + \"x\"")]).await;

    h.open("a.nix").await;
    let diags = h.wait_for_diagnostics("a.nix", TIMEOUT).await;

    assert!(
        diags.is_some(),
        "no diagnostics published for {}",
        h.uri("a.nix")
    );

    h.shutdown().await;
}

/// The target file was never opened, so only the workspace root tells the
/// server how the client spells its path.
#[tokio::test]
async fn goto_def_into_unopened_file_uses_client_uri() {
    let mut h = LspTestHarness::with_symlinked_root(&[
        ("a.nix", "{ x = 42; }"),
        (
            "b.nix",
            indoc! {"
                let a = import ./a.nix;
                in a.x
                #    ^1
            "},
        ),
    ])
    .await;

    h.open_and_wait("b.nix").await;

    let m = h.markers("b.nix");
    let result = h
        .goto_def("b.nix", m[&1].line, m[&1].character)
        .await
        .expect("goto_def should return a cross-file result");

    assert_eq!(location_uri(&result), &h.uri("a.nix"));

    h.shutdown().await;
}

#[tokio::test]
async fn references_use_client_uri() {
    let mut h = LspTestHarness::with_symlinked_root(&[
        (
            "lib.nix",
            indoc! {"
                { helper = x: x; }
                # ^1
            "},
        ),
        ("a.nix", "let lib = import ./lib.nix; in lib.helper 42"),
    ])
    .await;

    h.open_and_wait("lib.nix").await;
    h.open_and_wait("a.nix").await;

    let m = h.markers("lib.nix");
    let refs = h
        .references("lib.nix", m[&1].line, m[&1].character, true)
        .await
        .expect("references should return results");

    let expected = [h.uri("lib.nix"), h.uri("a.nix")];
    for loc in &refs {
        assert!(expected.contains(&loc.uri), "unexpected uri {}", loc.uri);
    }

    h.shutdown().await;
}

#[tokio::test]
async fn rename_uses_client_uri() {
    let mut h = LspTestHarness::with_symlinked_root(&[(
        "b.nix",
        indoc! {"
            let a = 1;
            #   ^1
            in a
        "},
    )])
    .await;

    h.open_and_wait("b.nix").await;

    let m = h.markers("b.nix");
    let edit = h
        .rename("b.nix", m[&1].line, m[&1].character, "lib")
        .await
        .expect("rename should return a WorkspaceEdit");

    let changes = edit.changes.expect("should have changes map");
    let uris: Vec<_> = changes.keys().collect();
    assert_eq!(uris, vec![&h.uri("b.nix")]);

    h.shutdown().await;
}

#[tokio::test]
async fn document_links_use_client_uri() {
    let mut h =
        LspTestHarness::with_symlinked_root(&[("a.nix", "42"), ("b.nix", "import ./a.nix")]).await;

    h.open_and_wait("b.nix").await;

    let links = h
        .document_links("b.nix")
        .await
        .expect("document_links should return results");

    let targets: Vec<_> = links.iter().filter_map(|l| l.target.as_ref()).collect();
    assert_eq!(targets, vec![&h.uri("a.nix")]);

    h.shutdown().await;
}

#[tokio::test]
async fn workspace_symbols_use_client_uri() {
    let mut h = LspTestHarness::with_symlinked_root(&[("a.nix", "let alpha = 1; in alpha")]).await;

    h.open_and_wait("a.nix").await;

    let symbols = h
        .workspace_symbols("alpha")
        .await
        .expect("workspace_symbols should return results");

    assert!(!symbols.is_empty());
    for sym in &symbols {
        assert_eq!(sym.location.uri, h.uri("a.nix"));
    }

    h.shutdown().await;
}
