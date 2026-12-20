mod common;

use common::LspTestHarness;
use indoc::indoc;
use lang_check::aliases::TypeAliasRegistry;
use lsp_types::SemanticTokensResult;
use serde_json::{json, Value};

const STUBS: &str = indoc! {r#"
    type Embedded(lang) = string;
    type Bash = Embedded("bash");
    val writeShellScript :: string -> Bash -> int;
"#};

fn registry() -> TypeAliasRegistry {
    let mut registry = TypeAliasRegistry::new();
    let file = comment_parser::parse_tix_file(STUBS).expect("parse stubs");
    registry.load_tix_file(&file);
    registry
}

async fn harness(src: &str, init_options: Value) -> LspTestHarness {
    let mut h =
        LspTestHarness::with_init_options(&[("test.nix", src)], registry(), init_options).await;
    h.open_and_wait("test.nix").await;
    h
}

fn range(start: (u32, u32), end: (u32, u32)) -> Value {
    json!({
        "start": { "line": start.0, "character": start.1 },
        "end": { "line": end.0, "character": end.1 },
    })
}

#[tokio::test]
async fn capability_is_advertised() {
    let mut h = harness("1", Value::Null).await;
    assert_eq!(
        h.init_result["capabilities"]["experimental"]["tixEmbeddedRegions"],
        json!({ "highlightLanguages": ["bash", "python", "lua", "fish"] })
    );
    h.shutdown().await;
}

#[tokio::test]
async fn regions_with_parts_and_holes() {
    let src = indoc! {r#"
        x: writeShellScript "n" ''
          make ''${x}
          ${x} done
        ''
    "#};
    let mut h = harness(src, Value::Null).await;

    let regions = h.embedded_regions("test.nix").await;
    assert_eq!(
        regions,
        json!([{
            "lang": "bash",
            "range": range((0, 24), (3, 2)),
            "parts": [
                { "range": range((1, 2), (1, 7)), "text": "make " },
                { "range": range((1, 7), (1, 10)), "text": "$" },
                { "range": range((1, 10), (2, 0)), "text": "{x}\n" },
                { "range": range((2, 6), (3, 0)), "text": " done\n" },
            ],
            "holes": [range((2, 2), (2, 6))],
        }])
    );
    h.shutdown().await;
}

/// Start columns of the tokens on the first line.
async fn token_columns(h: &mut LspTestHarness) -> Vec<u32> {
    let Some(SemanticTokensResult::Tokens(tokens)) = h.semantic_tokens("test.nix").await else {
        panic!("no semantic tokens");
    };
    let mut col = 0;
    tokens
        .data
        .iter()
        .take_while(|t| t.delta_line == 0)
        .map(|t| {
            col += t.delta_start;
            col
        })
        .collect()
}

const SCRIPT: &str = r#"writeShellScript "n" ''echo hi''"#;

#[tokio::test]
async fn tokens_mode_highlights_embedded_code() {
    let mut h = harness(SCRIPT, Value::Null).await;
    // `"n"`, then `''`, `echo` (a function), ` hi` (plain code), `''`.
    assert_eq!(token_columns(&mut h).await, [17, 18, 19, 21, 23, 27, 30]);
    h.shutdown().await;
}

#[tokio::test]
async fn client_mode_leaves_embedded_code_to_the_client() {
    let mut h = harness(SCRIPT, json!({ "embeddedHighlight": "client" })).await;
    // Only the delimiters of the embedded code.
    assert_eq!(token_columns(&mut h).await, [17, 18, 19, 21, 30]);
    h.shutdown().await;
}

#[tokio::test]
async fn no_regions_without_embedded_types() {
    let mut h = harness(r#"builtins.toString ''echo''"#, Value::Null).await;
    assert_eq!(h.embedded_regions("test.nix").await, json!([]));
    h.shutdown().await;
}
