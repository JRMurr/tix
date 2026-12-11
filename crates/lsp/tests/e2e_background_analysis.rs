mod common;

use common::LspTestHarness;
use indoc::indoc;
use lsp_types::*;

/// A never-opened file in the [project] includes globs still types its
/// importers: opening main.nix infers helpers.nix's signature on demand.
/// (The server no longer analyzes includes in the background.)
#[tokio::test]
async fn closed_include_types_importer() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {r#"
                [project]
                includes = ["lib/*.nix"]
            "#},
        ),
        ("lib/helpers.nix", "{ greet = \"hello\"; count = 42; }"),
        (
            "main.nix",
            indoc! {"
                let h = import ./lib/helpers.nix;
                in h.count
                #    ^1
            "},
        ),
    ])
    .await;

    h.open_and_wait("main.nix").await;

    let m = h.markers("main.nix");
    let hover = h.hover("main.nix", m[&1].line, m[&1].character).await;
    let hover_text = match hover {
        Some(Hover {
            contents: HoverContents::Markup(MarkupContent { value, .. }),
            ..
        }) => value,
        other => panic!("expected markup hover, got {other:?}"),
    };

    // h.count should be inferred as int (from helpers.nix's signature),
    // not ⊤ (which would show as ? or top).
    assert!(
        hover_text.contains("int"),
        "expected 'int' in hover for h.count, got: {hover_text}"
    );

    h.shutdown().await;
}
