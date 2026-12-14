// ==============================================================================
// E2E LSP tests against real generated NixOS stubs
// ==============================================================================
//
// Synthetic stubs miss regressions that only show with the generated ones
// (huge `NixosConfig`, `@source` into the nixpkgs store path). Building
// them takes minutes, so the test never builds: it runs when stubs exist
// (`TIX_BUILTIN_STUBS`, else the repo's `.stubs` link from `dev stubs`) and
// skips otherwise.

mod common;

use std::path::{Path, PathBuf};
use std::time::Duration;

use indoc::indoc;
use lang_check::aliases::TypeAliasRegistry;
use lsp_types::*;

use common::LspTestHarness;

/// Full NixOS stubs are slow to load, especially in debug builds.
const STUBS_TIMEOUT: Duration = Duration::from_secs(300);

const STUBS_ENV: &str = "TIX_BUILTIN_STUBS";
/// Link `dev stubs` builds at the repo root.
const STUBS_LINK: &str = ".stubs";
const NIXOS_STUBS_FILE: &str = "nixos.tix";
const SOURCE_ROOTS_FILE: &str = "source-roots.txt";
const NIXPKGS_ROOT: &str = "nixpkgs";

const STEAM_DOC: &str = "Whether to enable steam.";
const STEAM_SOURCE: &str = "nixos/modules/programs/steam.nix";

const TIX_TOML: &str = indoc! {r#"
    [context.nixos]
    includes = ["*.nix"]
    stubs = ["@nixos"]
"#};

const MODULE: &str = indoc! {"
    { pkgs, config, ... }:
    #       ^2
    {
      programs.steam.enable = true;
    #                ^1
      services.openssh.enable = true;
    }
"};

/// Option values aren't checked against `NixosConfig`, so the type error
/// comes from reading an option through `config`.
const BAD_MODULE: &str = indoc! {"
    { config, ... }:
    {
      services.foo = config.programs.steam.enable + 1;
    }
"};

const COMPLETE_MODULE: &str = indoc! {"
    { config, ... }: { programs.steam. }
    #                                 ^1
"};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

/// Generated stubs dir from `TIX_BUILTIN_STUBS`, else the repo's `.stubs`
/// link.
fn stubs_dir() -> Option<PathBuf> {
    if let Ok(dir) = std::env::var(STUBS_ENV) {
        return Some(PathBuf::from(dir));
    }

    let link = repo_root().join(STUBS_LINK);
    link.join(NIXOS_STUBS_FILE).is_file().then_some(link)
}

/// The `nixpkgs=` entry of the stubs' `source-roots.txt`.
fn nixpkgs_root(stubs: &Path) -> PathBuf {
    let roots = std::fs::read_to_string(stubs.join(SOURCE_ROOTS_FILE)).expect("source-roots.txt");
    let prefix = format!("{NIXPKGS_ROOT}=");
    let root = roots
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .expect("nixpkgs source root");
    PathBuf::from(root)
}

fn hover_text(hover: &Hover) -> &str {
    match &hover.contents {
        HoverContents::Markup(markup) => &markup.value,
        other => panic!("expected markup hover, got {other:?}"),
    }
}

fn doc_text(item: &CompletionItem) -> Option<&str> {
    match item.documentation.as_ref()? {
        Documentation::MarkupContent(markup) => Some(&markup.value),
        Documentation::String(s) => Some(s),
    }
}

fn single_location(resp: GotoDefinitionResponse) -> Location {
    match resp {
        GotoDefinitionResponse::Scalar(loc) => loc,
        GotoDefinitionResponse::Array(locs) if locs.len() == 1 => locs[0].clone(),
        other => panic!("expected one location, got {other:?}"),
    }
}

/// 0-based position of the `enable` option in nixpkgs' steam module.
fn steam_enable_source(nixpkgs: &Path) -> (PathBuf, Position) {
    let path = nixpkgs.join(STEAM_SOURCE);
    let text = std::fs::read_to_string(&path).expect("steam.nix in nixpkgs");
    let (line, col) = text
        .lines()
        .enumerate()
        .find_map(|(i, l)| l.find("enable = ").map(|c| (i, c)))
        .expect("`enable =` in steam.nix");
    (path, Position::new(line as u32, col as u32))
}

#[tokio::test]
async fn nixos_stubs_module() {
    let Some(stubs) = stubs_dir() else {
        eprintln!("skipping nixos_stubs_module: no {STUBS_ENV} or {STUBS_LINK} (run `dev stubs`)");
        return;
    };
    let nixpkgs = nixpkgs_root(&stubs);

    let mut h = LspTestHarness::with_registry(
        &[
            ("tix.toml", TIX_TOML),
            ("module.nix", MODULE),
            ("bad.nix", BAD_MODULE),
            ("complete.nix", COMPLETE_MODULE),
        ],
        |_| {
            let mut registry = TypeAliasRegistry::with_builtins();
            registry.set_builtin_stubs_dir(stubs.clone());
            registry
        },
    )
    .await;

    // Diagnostics: valid config has no errors or warnings. Its unused
    // formals still get hints.
    h.open("module.nix").await;
    let diags = h
        .wait_for_diagnostics("module.nix", STUBS_TIMEOUT)
        .await
        .expect("diagnostics for module.nix");
    let problems: Vec<_> = diags
        .diagnostics
        .iter()
        .filter(|d| d.severity != Some(DiagnosticSeverity::HINT))
        .collect();
    assert!(problems.is_empty(), "valid config: {problems:?}");

    let enable = h.markers("module.nix")[&1];

    // Hover: option type and its doc.
    let hover = h
        .hover("module.nix", enable.line, enable.character)
        .await
        .expect("hover on enable");
    let text = hover_text(&hover);
    assert!(text.contains("bool"), "hover lacks type: {text}");
    assert!(text.contains(STEAM_DOC), "hover lacks doc: {text}");

    // Go-to-definition: the option's `@source` in nixpkgs.
    let def = h
        .goto_def("module.nix", enable.line, enable.character)
        .await
        .expect("goto_def on enable");
    let loc = single_location(def);
    let (steam_path, steam_pos) = steam_enable_source(&nixpkgs);
    assert_eq!(loc.uri.to_file_path().ok(), Some(steam_path.clone()));
    assert_eq!(loc.range.start, steam_pos);

    // Go-to-type-definition: `bool` has no declaration, so it falls back
    // to the option's `@source`.
    let type_def = h
        .goto_type_def("module.nix", enable.line, enable.character)
        .await
        .expect("type def of enable");
    let loc = single_location(type_def);
    assert_eq!(loc.uri.to_file_path().ok(), Some(steam_path));
    assert_eq!(loc.range.start, steam_pos);

    // `config` is a `NixosConfig`, declared in the generated nixos.tix.
    let config = h.markers("module.nix")[&2];
    let type_def = h
        .goto_type_def("module.nix", config.line, config.character)
        .await
        .expect("type def of config");
    let loc = single_location(type_def);
    assert_eq!(
        loc.uri.to_file_path().ok(),
        Some(stubs.join(NIXOS_STUBS_FILE))
    );

    // Completion: option keys under `programs.steam.`, docs via resolve.
    h.open("complete.nix").await;
    h.wait_for_diagnostics("complete.nix", STUBS_TIMEOUT).await;
    let cursor = h.markers("complete.nix")[&1];
    let items = match h
        .complete("complete.nix", cursor.line, cursor.character)
        .await
        .expect("completion at programs.steam.")
    {
        CompletionResponse::Array(items) => items,
        CompletionResponse::List(list) => list.items,
    };
    let item = items
        .into_iter()
        .find(|i| i.label == "enable")
        .expect("`enable` in completions");

    let resolved = h
        .request(
            "completionItem/resolve",
            serde_json::to_value(&item).unwrap(),
        )
        .await
        .expect("completionItem/resolve");
    let resolved: CompletionItem = serde_json::from_value(resolved).unwrap();
    let doc = doc_text(&resolved).unwrap_or_default();
    assert!(doc.contains(STEAM_DOC), "resolved doc: {doc:?}");

    // Diagnostics: misusing an option's type is flagged.
    h.open("bad.nix").await;
    let diags = h
        .wait_for_diagnostics("bad.nix", STUBS_TIMEOUT)
        .await
        .expect("diagnostics for bad.nix");
    assert!(
        diags
            .diagnostics
            .iter()
            .any(|d| d.severity == Some(DiagnosticSeverity::ERROR)),
        "expected a type error: {:?}",
        diags.diagnostics
    );

    h.shutdown().await;
}
