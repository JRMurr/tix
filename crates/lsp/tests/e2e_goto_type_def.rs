mod common;

use common::LspTestHarness;
use indoc::indoc;
use lsp_types::*;

/// Go-to-type-definition on a name with a Named alias type should jump to the
/// `.tix` file where the alias is declared.
#[tokio::test]
async fn goto_type_def_named_alias() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {r#"
                stubs = ["types.tix"]
            "#},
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
                in r
                #  ^1
            "},
        ),
    ])
    .await;

    h.open_and_wait("test.nix").await;

    let m = h.markers("test.nix");

    let result = h
        .goto_type_def("test.nix", m[&1].line, m[&1].character)
        .await
        .expect("goto_type_def should return a result");

    let loc = match result {
        GotoDefinitionResponse::Scalar(loc) => loc,
        GotoDefinitionResponse::Array(locs) => locs.into_iter().next().unwrap(),
        GotoDefinitionResponse::Link(links) => {
            Location::new(links[0].target_uri.clone(), links[0].target_range)
        }
    };

    // The target URI should be the types.tix file.
    let types_uri = Url::from_file_path(h.workspace.path("types.tix")).unwrap();
    assert_eq!(
        loc.uri, types_uri,
        "goto_type_def should point to the .tix file"
    );

    // The range should cover the `type MyRecord = ...;` declaration.
    // Just verify it starts at line 0 (the type alias is on the first line).
    assert_eq!(
        loc.range.start.line, 0,
        "type alias should be on line 0 of types.tix"
    );

    h.shutdown().await;
}

/// When two stub files both define `module pkgs`, typeDefinition should return
/// locations from both files so the user can pick which one to jump to.
#[tokio::test]
async fn goto_type_def_multiple_stubs() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {r#"
                stubs = ["a.tix", "b.tix"]
            "#},
        ),
        (
            "a.tix",
            indoc! {"
                module pkgs {
                    val hello :: string;
                }
            "},
        ),
        (
            "b.tix",
            indoc! {"
                module pkgs {
                    val gcc :: string;
                }
            "},
        ),
        (
            "test.nix",
            indoc! {"
                let
                    /** type: pkgs :: Pkgs */
                    pkgs = { hello = \"hi\"; gcc = \"gcc\"; };
                in pkgs
                #  ^1
            "},
        ),
    ])
    .await;

    h.open_and_wait("test.nix").await;

    let m = h.markers("test.nix");

    let result = h
        .goto_type_def("test.nix", m[&1].line, m[&1].character)
        .await
        .expect("goto_type_def should return a result");

    let locs = match result {
        GotoDefinitionResponse::Array(locs) => locs,
        other => panic!("expected Array response, got {other:?}"),
    };

    assert_eq!(
        locs.len(),
        2,
        "should return locations from both stub files"
    );

    let uri_a = Url::from_file_path(h.workspace.path("a.tix")).unwrap();
    let uri_b = Url::from_file_path(h.workspace.path("b.tix")).unwrap();
    assert_eq!(locs[0].uri, uri_a);
    assert_eq!(locs[1].uri, uri_b);

    // Range should cover only the header line (`module pkgs {`), not the
    // entire block. Both stubs have the module on line 0.
    for loc in &locs {
        assert_eq!(loc.range.start.line, 0);
        assert_eq!(
            loc.range.end.line, 0,
            "range should not extend past the header line"
        );
    }

    h.shutdown().await;
}

/// Go-to-type-definition on a plain int should return None (no alias).
#[tokio::test]
async fn goto_type_def_plain_type_returns_null() {
    let mut h = LspTestHarness::new(&[(
        "test.nix",
        indoc! {"
            let x = 42; in x
            #              ^1
        "},
    )])
    .await;

    h.open_and_wait("test.nix").await;

    let m = h.markers("test.nix");

    let result = h
        .goto_type_def("test.nix", m[&1].line, m[&1].character)
        .await;

    assert!(
        result.is_none(),
        "plain int should not have a type definition"
    );

    h.shutdown().await;
}

/// Regression: context stubs recorded no declaration locations, so a
/// module's `config` had no type definition.
#[tokio::test]
async fn goto_type_def_context_arg() {
    let mut h = LspTestHarness::new(&[
        (
            "tix.toml",
            indoc! {r#"
                [context.nixos]
                includes = ["module.nix"]
                stubs = ["nixos.tix"]
            "#},
        ),
        (
            "nixos.tix",
            indoc! {"
                type NixosConfig = { networking: { hostName: string } };
                val config :: NixosConfig;
            "},
        ),
        (
            "module.nix",
            indoc! {"
                { config, ... }:
                # ^1
                { networking.hostName = \"box\"; }
            "},
        ),
    ])
    .await;

    h.open_and_wait("module.nix").await;

    let m = h.markers("module.nix");
    let result = h
        .goto_type_def("module.nix", m[&1].line, m[&1].character)
        .await
        .expect("type def of config");

    let GotoDefinitionResponse::Array(locs) = result else {
        panic!("expected an array, got {result:?}");
    };
    let stub_uri = Url::from_file_path(h.workspace.path("nixos.tix")).unwrap();
    assert_eq!(locs.len(), 1, "{locs:?}");
    assert_eq!(locs[0].uri, stub_uri);
    assert_eq!(locs[0].range.start.line, 0);

    h.shutdown().await;
}
