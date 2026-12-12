// NixOS-style option keys backed by a context stub: completion resolve, hover
// docs, and `@source` navigation.

mod common;

use std::path::Path;

use common::LspTestHarness;
use indoc::indoc;
use lang_check::aliases::{TypeAliasRegistry, SOURCE_ROOTS_FILE};
use lsp_types::*;

const ENABLE_DOC: &str = "Whether to enable steam.";

/// `programs.steam.enable` is documented and has an `@source`;
/// `programs.steam.package` has neither.
const NIXOS_STUB: &str = indoc! {"
    type NixosConfig = {
      programs: {
        steam: {
          ## Whether to enable steam.
          @source nixpkgs:steam.nix:2:3
          enable: bool,
          package: string,
        },
      },
    };
    val config :: NixosConfig;
"};

/// Option declaration the `@source` points at (line 2, column 3).
const STEAM_NIX: &str = "{\n  options.programs.steam.enable = 1;\n}\n";

const CONTEXT_TOML: &str =
    "[context.nixos]\nincludes = [\"gaming.nix\"]\nstubs = [\"nixos.tix\"]\n";

const GAMING_NIX: &str = indoc! {"
    { pkgs, ... }:
    {
      programs.steam.enable = true;
    #                ^1
    }
"};

/// Harness with the stub as a local file and `nixpkgs` rooted at the workspace.
async fn harness(gaming_nix: &str) -> LspTestHarness {
    LspTestHarness::with_registry(
        &[
            ("tix.toml", CONTEXT_TOML),
            ("nixos.tix", NIXOS_STUB),
            ("steam.nix", STEAM_NIX),
            ("gaming.nix", gaming_nix),
        ],
        |root| {
            let mut registry = TypeAliasRegistry::new();
            registry.set_source_root("nixpkgs", root.to_path_buf());
            registry
        },
    )
    .await
}

fn first_location(result: GotoDefinitionResponse) -> Location {
    match result {
        GotoDefinitionResponse::Scalar(loc) => loc,
        GotoDefinitionResponse::Array(locs) => locs.into_iter().next().expect("a location"),
        GotoDefinitionResponse::Link(links) => {
            Location::new(links[0].target_uri.clone(), links[0].target_range)
        }
    }
}

fn assert_steam_option_decl(h: &LspTestHarness, loc: &Location) {
    assert_eq!(
        loc.uri.to_file_path().ok(),
        Some(h.workspace.path("steam.nix"))
    );
    assert_eq!(loc.range.start, Position::new(1, 2));
}

fn markdown(doc: &Documentation) -> &str {
    match doc {
        Documentation::MarkupContent(m) if m.kind == MarkupKind::Markdown => &m.value,
        other => panic!("expected markdown documentation, got {other:?}"),
    }
}

// =============================================================================
// completionItem/resolve
// =============================================================================

/// Completion items for `programs.steam.` carry `data`; resolving them fills
/// docs for documented fields and leaves the rest alone.
#[tokio::test]
async fn resolve_option_completion_docs() {
    let mut h = harness(indoc! {"
        { pkgs, ... }:
        {
          programs.steam.
        #                ^1
        }
    "})
    .await;
    h.open_and_wait("gaming.nix").await;

    let m = h.markers("gaming.nix");
    let items = match h
        .complete("gaming.nix", m[&1].line, m[&1].character)
        .await
        .expect("completion results")
    {
        CompletionResponse::Array(items) => items,
        CompletionResponse::List(list) => list.items,
    };
    let item = |label: &str| {
        let mut item = items
            .iter()
            .find(|i| i.label == label)
            .unwrap_or_else(|| panic!("missing {label}, got {items:?}"))
            .clone();
        assert!(item.data.is_some(), "{label} should carry resolve data");
        // Clients may drop eager docs; resolve must restore them from `data`.
        item.documentation = None;
        item
    };

    let enable = h
        .resolve_completion(&item("enable"))
        .await
        .expect("resolve enable");
    let doc = enable.documentation.as_ref().expect("enable docs");
    assert!(markdown(doc).contains(ENABLE_DOC), "got {doc:?}");

    let package = h
        .resolve_completion(&item("package"))
        .await
        .expect("resolve package");
    assert_eq!(package.documentation, None);

    h.shutdown().await;
}

/// An item without `data` round-trips through resolve unchanged.
#[tokio::test]
async fn resolve_item_without_data_unchanged() {
    let mut h = harness(GAMING_NIX).await;
    h.open_and_wait("gaming.nix").await;

    let item = CompletionItem {
        label: "foo".into(),
        kind: Some(CompletionItemKind::VARIABLE),
        detail: Some("int".into()),
        ..Default::default()
    };
    let resolved = h.resolve_completion(&item).await.expect("resolve");
    assert_eq!(resolved, item);

    h.shutdown().await;
}

// =============================================================================
// Hover and navigation on option keys
// =============================================================================

/// Hover on an option key shows its stub doc.
#[tokio::test]
async fn hover_option_key_shows_doc() {
    let mut h = harness(GAMING_NIX).await;
    h.open_and_wait("gaming.nix").await;

    let m = h.markers("gaming.nix");
    let hover = h
        .hover("gaming.nix", m[&1].line, m[&1].character)
        .await
        .expect("hover on option key");

    let HoverContents::Markup(content) = &hover.contents else {
        panic!("expected markup, got {:?}", hover.contents);
    };
    assert!(content.value.contains(ENABLE_DOC), "got {}", content.value);

    h.shutdown().await;
}

/// Go-to-type-definition on an option key jumps to its `@source`.
#[tokio::test]
async fn goto_type_def_option_source() {
    let mut h = harness(GAMING_NIX).await;
    h.open_and_wait("gaming.nix").await;

    let m = h.markers("gaming.nix");
    let result = h
        .goto_type_def("gaming.nix", m[&1].line, m[&1].character)
        .await
        .expect("goto_type_def on an option with @source");

    assert_steam_option_decl(&h, &first_location(result));

    h.shutdown().await;
}

/// `@nixos` loaded from a stubs dir resolves `@source` through the dir's
/// `source-roots.txt`.
#[tokio::test]
async fn goto_def_option_source_via_stubs_dir_roots() {
    const STUBS_DIR: &str = "stubs";

    let mut h = LspTestHarness::with_registry(
        &[
            (
                "tix.toml",
                "[context.nixos]\nincludes = [\"gaming.nix\"]\nstubs = [\"@nixos\"]\n",
            ),
            ("stubs/nixos.tix", NIXOS_STUB),
            ("steam.nix", STEAM_NIX),
            ("gaming.nix", GAMING_NIX),
        ],
        |root: &Path| {
            let stubs = root.join(STUBS_DIR);
            std::fs::write(
                stubs.join(SOURCE_ROOTS_FILE),
                format!("nixpkgs={}\n", root.display()),
            )
            .expect("write source roots");

            let mut registry = TypeAliasRegistry::new();
            registry.set_builtin_stubs_dir(stubs);
            registry
        },
    )
    .await;
    h.open_and_wait("gaming.nix").await;

    let m = h.markers("gaming.nix");
    let result = h
        .goto_def("gaming.nix", m[&1].line, m[&1].character)
        .await
        .expect("goto_def on an option with @source");

    assert_steam_option_decl(&h, &first_location(result));

    h.shutdown().await;
}
