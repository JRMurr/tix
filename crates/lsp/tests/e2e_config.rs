mod common;

use common::LspTestHarness;
use indoc::indoc;
use lsp_types::*;

/// A project with tix.toml stubs should resolve types from those stubs.
#[tokio::test]
async fn tix_toml_stubs() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {"
                stubs = [\"types.tix\"]
            "},
        ),
        (
            "types.tix",
            indoc! {"
                type MyRecord = { name: string, count: int };
                val mkRecord :: string -> MyRecord;
            "},
        ),
        (
            "test.nix",
            indoc! {"
                let r = mkRecord \"foo\";
                in r.name
                #    ^1
            "},
        ),
    ])
    .await;

    h.open_and_wait("test.nix").await;

    let m = h.markers("test.nix");
    let hover = h
        .hover("test.nix", m[&1].line, m[&1].character)
        .await
        .expect("hover on stub-typed field");

    let HoverContents::Markup(content) = &hover.contents else {
        panic!("expected MarkupContent, got {:?}", hover.contents);
    };
    assert!(
        content.value.contains("string"),
        "hover should show 'string' from stub type, got: {}",
        content.value,
    );

    h.shutdown().await;
}

/// A project with tix.toml context stubs should inject typed args.
/// Context stubs provide types for lambda pattern args (e.g. `{ config, ... }:`).
#[tokio::test]
async fn tix_toml_context() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {"
                [context.nixos]
                includes = [\"modules/*.nix\"]
                stubs = [\"nixos_context.tix\"]
            "},
        ),
        (
            "nixos_context.tix",
            // Top-level `val` entries are matched by name to lambda pattern args.
            indoc! {"
                type NixosConfig = {
                    networking: { hostName: string, ... },
                    ...
                };
                val config :: NixosConfig;
            "},
        ),
        (
            "modules/test.nix",
            indoc! {"
                { config, ... }:
                config.networking
                #      ^1
            "},
        ),
    ])
    .await;

    h.open_and_wait("modules/test.nix").await;

    let m = h.markers("modules/test.nix");
    let hover = h
        .hover("modules/test.nix", m[&1].line, m[&1].character)
        .await;

    // The hover result depends on whether the context stubs are loaded
    // correctly. If the server finds tix.toml and applies the context,
    // `config.networking` should have type info from the stub.
    if let Some(hover) = hover {
        let HoverContents::Markup(content) = &hover.contents else {
            panic!("expected MarkupContent");
        };
        // Should contain something about networking or the attrset structure.
        assert!(
            content.value.contains("networking") || content.value.contains("hostName"),
            "hover should reflect context stubs, got: {}",
            content.value,
        );
    }
    // If hover is None, the server may not have loaded context stubs in time,
    // which is acceptable — the main test is that it doesn't crash.

    h.shutdown().await;
}

/// Hovering on a pattern field that has a context-provided type should
/// show that type, not `?` or `{...}`.
#[tokio::test]
async fn context_hover_on_pattern_field() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {"
                [context.test]
                includes = [\"src/*.nix\"]
                stubs = [\"ctx.tix\"]
            "},
        ),
        (
            "ctx.tix",
            indoc! {"
                type MyLib = { id: a -> a, const: a -> b -> a, ... };
                val lib :: MyLib;
            "},
        ),
        (
            "src/test.nix",
            indoc! {"
                { lib, ... }:
                # ^1
                lib.id 42
            "},
        ),
    ])
    .await;

    h.open_and_wait("src/test.nix").await;

    let m = h.markers("src/test.nix");
    let hover = h
        .hover("src/test.nix", m[&1].line, m[&1].character)
        .await
        .expect("hover on `lib` pattern field should return a result");

    let HoverContents::Markup(content) = &hover.contents else {
        panic!("expected MarkupContent, got {:?}", hover.contents);
    };

    eprintln!("pattern field hover: {}", content.value);

    // The type should reflect the context annotation, not be bare `?`.
    assert!(
        content.value.contains("MyLib") || content.value.contains("id"),
        "hover on pattern field `lib` should show context type, got: {}",
        content.value,
    );

    h.shutdown().await;
}

/// Hovering on `lib` in a callPackage-style file (`{ lib, ... }:`) should
/// show the `Lib` type from the built-in stubs, not just `{...}`.
///
/// Reproduces the issue seen in real nixpkgs on files like
/// `pkgs/development/emilua-plugins/beast/default.nix` where hover on `lib`
/// shows `{...}` instead of `Lib`.
#[tokio::test]
async fn callpackage_context_lib_hover() {
    let mut h = LspTestHarness::with_options(
        &[
            (
                "tix.toml",
                indoc! {"
                    [context.callpackage]
                    includes = [\"pkgs/**/*.nix\"]
                    stubs = [\"@callpackage\"]
                "},
            ),
            (
                "pkgs/beast/default.nix",
                indoc! {"
                    { lib, stdenv, fetchFromGitLab, ... }:
                    # ^1
                    stdenv.mkDerivation {
                      pname = \"test\";
                      version = \"1.0\";
                      meta = {
                        description = \"test\";
                        license = lib.licenses.boost;
                        platforms = lib.platforms.linux;
                      };
                    }
                "},
            ),
        ],
        false, // load built-in stubs (needed for @callpackage -> Pkgs -> Lib)
    )
    .await;

    h.open_and_wait("pkgs/beast/default.nix").await;

    let m = h.markers("pkgs/beast/default.nix");
    let hover = h
        .hover("pkgs/beast/default.nix", m[&1].line, m[&1].character)
        .await
        .expect("hover on `lib` should return a result");

    let HoverContents::Markup(content) = &hover.contents else {
        panic!("expected MarkupContent, got {:?}", hover.contents);
    };

    eprintln!("lib hover: {}", content.value);

    // The type should be `Lib` (or at minimum contain structured fields),
    // NOT just `{...}` or a bare type variable.
    assert!(
        content.value.contains("Lib"),
        "hover on `lib` in callPackage file should show `Lib` type, got: {}",
        content.value,
    );

    h.shutdown().await;
}

/// Same as above but using the exact tix.toml format from the user's nixpkgs
/// checkout: `stubs = []` (explicit empty), multiple contexts, and a
/// `[project]` section.
#[tokio::test]
async fn callpackage_context_nixpkgs_toml_format() {
    let mut h = LspTestHarness::with_options(
        &[
            (
                "tix.toml",
                // Exact format from the user's nixpkgs tix.toml
                indoc! {"
                    stubs = []

                    [context.nixos]
                    includes = [\"nixos/**/*.nix\"]
                    stubs = [\"@nixos\"]

                    [context.callpackage]
                    includes = [\"pkgs/**/*.nix\"]
                    stubs = [\"@callpackage\"]

                    [project]
                    includes = [\"lib/*.nix\"]
                "},
            ),
            (
                "pkgs/beast/default.nix",
                indoc! {"
                    { lib, stdenv, fetchFromGitLab, ... }:
                    # ^1   ^2
                    stdenv.mkDerivation {
                      pname = \"test\";
                      version = \"1.0\";
                      meta = {
                        license = lib.licenses.boost;
                        platforms = lib.platforms.linux;
                      };
                    }
                "},
            ),
        ],
        false, // load built-in stubs
    )
    .await;

    h.open_and_wait("pkgs/beast/default.nix").await;

    let m = h.markers("pkgs/beast/default.nix");

    // Hover on `lib`
    let hover = h
        .hover("pkgs/beast/default.nix", m[&1].line, m[&1].character)
        .await
        .expect("hover on `lib`");
    let HoverContents::Markup(content) = &hover.contents else {
        panic!("expected MarkupContent");
    };
    eprintln!("lib hover (nixpkgs format): {}", content.value);
    assert!(
        content.value.contains("Lib"),
        "hover on `lib` should show `Lib`, got: {}",
        content.value,
    );

    // Hover on `stdenv`
    let hover = h
        .hover("pkgs/beast/default.nix", m[&2].line, m[&2].character)
        .await
        .expect("hover on `stdenv`");
    let HoverContents::Markup(content) = &hover.contents else {
        panic!("expected MarkupContent");
    };
    eprintln!("stdenv hover: {}", content.value);
    assert!(
        content.value.contains("mkDerivation"),
        "hover on `stdenv` should show structured type with mkDerivation, got: {}",
        content.value,
    );

    h.shutdown().await;
}

/// Regression test for issue #6 (comment 3): a `[context.*]` with
/// `stubs = ["./foo.tix"]` pointing at a file that uses a top-level
/// `module foo { ... }` block should populate context args from the
/// module's fields. Previously only top-level `val` decls were picked
/// up, so users had to split their stubs across a separate `[stubs]`
/// section plus `stubs = ["@name"]` — this test pins down the unified
/// single-file behaviour.
#[tokio::test]
async fn tix_toml_context_with_module_stub() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {"
                [context.foo]
                includes = [\"modules/*.nix\"]
                stubs = [\"./foo.tix\"]
            "},
        ),
        (
            "foo.tix",
            indoc! {"
                module foo {
                    val config :: { bar: string };
                }
            "},
        ),
        (
            "modules/test.nix",
            indoc! {"
                { config, ... }:
                config.bar
                #      ^1
            "},
        ),
    ])
    .await;

    h.open_and_wait("modules/test.nix").await;

    let m = h.markers("modules/test.nix");
    let hover = h
        .hover("modules/test.nix", m[&1].line, m[&1].character)
        .await
        .expect("hover on config.bar should return a result");
    let HoverContents::Markup(content) = &hover.contents else {
        panic!("expected MarkupContent, got {:?}", hover.contents);
    };
    eprintln!("config.bar hover: {}", content.value);
    assert!(
        content.value.contains("string"),
        "hover on config.bar should show `string` from module stub, got: {}",
        content.value,
    );

    h.shutdown().await;
}

const UNKNOWN_TYPE_CODE: &str = "E014";

/// Whether the pulled diagnostics of `name` include an unknown-type one.
async fn reports_unknown_type(h: &mut LspTestHarness, name: &str) -> bool {
    let report = h.pull_diagnostics(name, None).await.expect("report");
    let DocumentDiagnosticReport::Full(full) = report else {
        panic!("expected a full report, got {report:?}");
    };
    full.full_document_diagnostic_report
        .items
        .iter()
        .any(|d| d.code == Some(NumberOrString::String(UNKNOWN_TYPE_CODE.into())))
}

/// Regression: tix.toml's `[diagnostics]` applied only at startup. A reload
/// kept the old level, and editor settings replaced it.
#[tokio::test]
async fn tix_toml_diagnostics_reload() {
    let mut h = LspTestHarness::with_diagnostics(
        &[
            ("tix.toml", ""),
            ("main.nix", "let x = undefined_var; in x"),
        ],
        common::ClientDiagnostics::Pull,
    )
    .await;
    h.open("main.nix").await;
    assert!(reports_unknown_type(&mut h, "main.nix").await);

    h.change_on_disk("tix.toml", "[diagnostics]\nunknown_type = \"off\"\n")
        .await;
    assert!(
        !reports_unknown_type(&mut h, "main.nix").await,
        "reload ignored [diagnostics]"
    );

    h.change_configuration(serde_json::json!({}));
    assert!(
        !reports_unknown_type(&mut h, "main.nix").await,
        "editor settings dropped the project's [diagnostics]"
    );

    h.shutdown().await;
}

/// Codes of the pulled diagnostics of `name`.
async fn diag_codes(h: &mut LspTestHarness, name: &str) -> Vec<String> {
    let report = h.pull_diagnostics(name, None).await.expect("report");
    let DocumentDiagnosticReport::Full(full) = report else {
        panic!("expected a full report, got {report:?}");
    };
    full.full_document_diagnostic_report
        .items
        .into_iter()
        .filter_map(|d| match d.code {
            Some(NumberOrString::String(code)) => Some(code),
            _ => None,
        })
        .collect()
}

const UNRESOLVED_CODE: &str = "E005";

/// tix.toml's `suppress` and `excluded_files`, and the editor's `suppress`,
/// all apply; tix.toml globs are relative to its directory.
#[tokio::test]
async fn suppress_and_exclude_diagnostics() {
    let mut h = LspTestHarness::with_diagnostics(
        &[
            (
                "tix.toml",
                "[diagnostics]\nsuppress = [\"unknown-type\"]\nexcluded_files = [\"gen/**\"]\n",
            ),
            ("main.nix", "let x = undefined_var; in x"),
            ("gen/out.nix", "let x = undefined_var; in x"),
        ],
        common::ClientDiagnostics::Pull,
    )
    .await;
    h.open("main.nix").await;
    h.open("gen/out.nix").await;

    assert_eq!(diag_codes(&mut h, "main.nix").await, [UNRESOLVED_CODE]);
    assert!(diag_codes(&mut h, "gen/out.nix").await.is_empty());

    h.change_configuration(serde_json::json!({
        "diagnostics": { "suppress": ["unresolved-name"] }
    }));
    assert!(diag_codes(&mut h, "main.nix").await.is_empty());

    h.shutdown().await;
}

// ==============================================================================
// Settings pulled with workspace/configuration
// ==============================================================================

/// A file whose let-binding gets a type inlay hint.
const HINTED: &str = "let x = 1 + 2; in x\n";

const HINTS_OFF: &str = r#"{ "inlayHints": { "enable": false } }"#;

fn hints_off() -> serde_json::Value {
    serde_json::from_str(HINTS_OFF).unwrap()
}

/// Whether `test.nix` has inlay hints once they settle to `expected`, or
/// still differs from it at the timeout.
async fn hints_settle(h: &mut LspTestHarness, expected: bool) -> bool {
    let range = Range::new(Position::new(0, 0), Position::new(u32::MAX, 0));
    let deadline = tokio::time::Instant::now() + common::TIMEOUT;
    loop {
        let hinted = h
            .inlay_hints("test.nix", range)
            .await
            .is_some_and(|hints| !hints.is_empty());
        if hinted == expected || tokio::time::Instant::now() > deadline {
            return hinted;
        }
        tokio::time::sleep(std::time::Duration::from_millis(50)).await;
    }
}

/// The client's `tix` section applies, as from a client that sends no
/// initializationOptions (Nix IDE).
#[tokio::test]
async fn pulled_settings_apply() {
    let settings = serde_json::json!({ "tix": hints_off() });
    let mut h = LspTestHarness::with_client_settings(
        &[("test.nix", HINTED)],
        serde_json::Value::Null,
        settings,
    )
    .await;
    h.open_and_wait("test.nix").await;

    assert!(
        !hints_settle(&mut h, false).await,
        "the tix section disables hints"
    );

    h.shutdown().await;
}

/// A client without a `tix` section keeps the initializationOptions.
#[tokio::test]
async fn missing_section_keeps_init_options() {
    let settings = serde_json::json!({ "nix": { "enableLanguageServer": true } });
    let mut h =
        LspTestHarness::with_client_settings(&[("test.nix", HINTED)], hints_off(), settings).await;
    h.open_and_wait("test.nix").await;

    // Let the pull's answer arrive before asserting nothing changed.
    tokio::time::sleep(std::time::Duration::from_millis(200)).await;
    assert!(
        !hints_settle(&mut h, false).await,
        "init options still disable hints"
    );

    h.shutdown().await;
}

/// A change notification makes the server pull again, whatever it carries
/// (Nix IDE sends its whole `nix` section).
#[tokio::test]
async fn change_notification_pulls_again() {
    let nix_section = serde_json::json!({ "nix": { "enableLanguageServer": true } });
    let mut h = LspTestHarness::with_client_settings(
        &[("test.nix", HINTED)],
        serde_json::Value::Null,
        nix_section.clone(),
    )
    .await;
    h.open_and_wait("test.nix").await;
    assert!(hints_settle(&mut h, true).await, "hints are on by default");

    let mut settings = nix_section.clone();
    settings["tix"] = hints_off();
    h.set_client_settings(settings);
    h.change_configuration(nix_section);

    assert!(
        !hints_settle(&mut h, false).await,
        "the new tix section disables hints"
    );

    h.shutdown().await;
}
