// ==============================================================================
// textDocument/semanticTokens/full — syntax-aware token coloring
// ==============================================================================
//
// Walks all rnix syntax tokens and classifies each one using the Tix type
// information (name resolution, name kinds) for richer highlighting than
// plain TextMate grammars can provide.

use lang_ast::nameres::ResolveResult;
use lang_ast::{AstPtr, Expr, NameKind};
use lsp_types::*;
use rowan::ast::AstNode;
use rowan::TextRange;
use rustc_hash::FxHashSet as HashSet;

use crate::config::EmbeddedHighlight;
use crate::embedded::highlight::{highlight, Kind};
use crate::state::FileSnapshot;

// ==============================================================================
// Legend: token types and modifiers
// ==============================================================================

const TOKEN_TYPES: &[SemanticTokenType] = &[
    SemanticTokenType::VARIABLE,  // 0
    SemanticTokenType::PARAMETER, // 1
    SemanticTokenType::PROPERTY,  // 2
    SemanticTokenType::FUNCTION,  // 3
    SemanticTokenType::KEYWORD,   // 4
    SemanticTokenType::STRING,    // 5
    SemanticTokenType::NUMBER,    // 6
    SemanticTokenType::COMMENT,   // 7
    SemanticTokenType::OPERATOR,  // 8
    SemanticTokenType::TYPE,      // 9
    // Embedded code no other type covers: code, not the enclosing string.
    SemanticTokenType::new("embedded"), // 10
];

const TOKEN_MODIFIERS: &[SemanticTokenModifier] = &[
    SemanticTokenModifier::DEFINITION,      // bit 0
    SemanticTokenModifier::DEFAULT_LIBRARY, // bit 1
];

const MOD_DEFINITION: u32 = 1 << 0;
const MOD_DEFAULT_LIBRARY: u32 = 1 << 1;

pub fn legend() -> SemanticTokensLegend {
    SemanticTokensLegend {
        token_types: TOKEN_TYPES.to_vec(),
        token_modifiers: TOKEN_MODIFIERS.to_vec(),
    }
}

pub fn semantic_tokens(
    analysis: &FileSnapshot,
    root: &rnix::Root,
    embedded: EmbeddedHighlight,
) -> Vec<SemanticToken> {
    let mut raw_tokens = Vec::new();
    let regions = embedded_tokens(analysis, root, embedded, &mut raw_tokens);

    // Walk all tokens in the syntax tree in source order.
    for token in root.syntax().descendants_with_tokens() {
        let token = match token.into_token() {
            Some(t) => t,
            None => continue,
        };

        // Content of a string whose code is highlighted elsewhere.
        if token.kind() == rnix::SyntaxKind::TOKEN_STRING_CONTENT
            && token
                .parent()
                .is_some_and(|s| regions.contains(&s.text_range()))
        {
            continue;
        }

        let (token_type, token_modifiers) = match classify_token(analysis, root, &token) {
            Some(classification) => classification,
            None => continue,
        };

        let range = analysis.syntax.line_index.range(token.text_range());

        // For multi-line tokens the LSP spec says `length` covers only the
        // portion on the starting line. Single-line: simple end - start.
        // Multi-line: measure from the token start to the first newline.
        let length = if range.start.line == range.end.line {
            range.end.character - range.start.character
        } else {
            let text = token.text();
            let newline = text.find('\n').unwrap_or(text.len()) as u32;
            let start: u32 = token.text_range().start().into();
            let line_end = analysis.syntax.line_index.position(start + newline);
            line_end.character - range.start.character
        };

        raw_tokens.push(RawToken {
            line: range.start.line,
            start: range.start.character,
            length,
            token_type,
            token_modifiers,
        });
    }

    // Embedded tokens came first; order them in.
    raw_tokens.sort_by_key(|t| (t.line, t.start));

    // Delta-encode: each token's position is relative to the previous one.
    let mut result = Vec::with_capacity(raw_tokens.len());
    let mut prev_line = 0u32;
    let mut prev_start = 0u32;

    for tok in &raw_tokens {
        let delta_line = tok.line - prev_line;
        let delta_start = if delta_line == 0 {
            tok.start - prev_start
        } else {
            tok.start
        };

        result.push(SemanticToken {
            delta_line,
            delta_start,
            length: tok.length,
            token_type: tok.token_type,
            token_modifiers_bitset: tok.token_modifiers,
        });

        prev_line = tok.line;
        prev_start = tok.start;
    }

    result
}

/// Tokens of embedded code, pushed to `out`. Returns the literals whose
/// string tokens they replace: every region for the client to highlight,
/// those with a grammar for the server to.
fn embedded_tokens(
    analysis: &FileSnapshot,
    root: &rnix::Root,
    mode: EmbeddedHighlight,
    out: &mut Vec<RawToken>,
) -> HashSet<TextRange> {
    if mode == EmbeddedHighlight::Off {
        return HashSet::default();
    }
    let regions = crate::embedded::regions(analysis, root);
    if mode == EmbeddedHighlight::Client {
        return regions.iter().map(|r| r.range).collect();
    }

    let text = root.syntax().to_string();
    let mut replaced = HashSet::default();
    for region in &regions {
        let Some(spans) = highlight(region) else {
            continue;
        };
        replaced.insert(region.range);
        for (range, kind) in spans {
            push_lines(analysis, &text, range, kind_token_type(kind), out);
        }
    }
    replaced
}

/// `range` as one token per line it spans (clients needn't support
/// multiline tokens).
fn push_lines(
    analysis: &FileSnapshot,
    text: &str,
    range: TextRange,
    token_type: u32,
    out: &mut Vec<RawToken>,
) {
    let mut start = range.start();
    for line in text[range].split_inclusive('\n') {
        let content = line.trim_end_matches('\n');
        let span = TextRange::at(start, rowan::TextSize::of(content));
        start += rowan::TextSize::of(line);
        if span.is_empty() {
            continue;
        }

        let lsp = analysis.syntax.line_index.range(span);
        out.push(RawToken {
            line: lsp.start.line,
            start: lsp.start.character,
            length: lsp.end.character - lsp.start.character,
            token_type,
            token_modifiers: 0,
        });
    }
}

fn kind_token_type(kind: Kind) -> u32 {
    match kind {
        Kind::Variable => 0,
        Kind::Property => 2,
        Kind::Function => 3,
        Kind::Keyword => 4,
        Kind::String => 5,
        Kind::Number => 6,
        Kind::Comment => 7,
        Kind::Operator => 8,
        Kind::Type => 9,
        Kind::Plain => 10,
    }
}

struct RawToken {
    line: u32,
    start: u32,
    length: u32,
    token_type: u32,
    token_modifiers: u32,
}

/// Classify a single syntax token. Returns (token_type_index, modifier_bitset)
/// or None if the token should be skipped (whitespace, delimiters, etc.).
fn classify_token(
    analysis: &FileSnapshot,
    root: &rnix::Root,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Option<(u32, u32)> {
    use rnix::SyntaxKind;

    match token.kind() {
        // Keywords.
        SyntaxKind::TOKEN_LET
        | SyntaxKind::TOKEN_IN
        | SyntaxKind::TOKEN_IF
        | SyntaxKind::TOKEN_THEN
        | SyntaxKind::TOKEN_ELSE
        | SyntaxKind::TOKEN_WITH
        | SyntaxKind::TOKEN_REC
        | SyntaxKind::TOKEN_INHERIT
        | SyntaxKind::TOKEN_ASSERT => Some((4, 0)),

        // Strings and paths.
        SyntaxKind::TOKEN_STRING_CONTENT
        | SyntaxKind::TOKEN_STRING_START
        | SyntaxKind::TOKEN_STRING_END
        | SyntaxKind::TOKEN_PATH
        | SyntaxKind::TOKEN_URI => Some((5, 0)),

        // Numbers.
        SyntaxKind::TOKEN_INTEGER | SyntaxKind::TOKEN_FLOAT => Some((6, 0)),

        // Comments.
        SyntaxKind::TOKEN_COMMENT => Some((7, 0)),

        // Operators.
        SyntaxKind::TOKEN_ADD
        | SyntaxKind::TOKEN_SUB
        | SyntaxKind::TOKEN_MUL
        | SyntaxKind::TOKEN_DIV
        | SyntaxKind::TOKEN_CONCAT
        | SyntaxKind::TOKEN_UPDATE
        | SyntaxKind::TOKEN_AND_AND
        | SyntaxKind::TOKEN_OR_OR
        | SyntaxKind::TOKEN_EQUAL
        | SyntaxKind::TOKEN_NOT_EQUAL
        | SyntaxKind::TOKEN_LESS
        | SyntaxKind::TOKEN_LESS_OR_EQ
        | SyntaxKind::TOKEN_MORE
        | SyntaxKind::TOKEN_MORE_OR_EQ
        | SyntaxKind::TOKEN_IMPLICATION
        | SyntaxKind::TOKEN_INVERT => Some((8, 0)),

        // Identifiers — classify using AST information.
        SyntaxKind::TOKEN_IDENT => classify_ident(analysis, root, token),

        _ => None,
    }
}

/// Classify an identifier token using the source map and name resolution.
fn classify_ident(
    analysis: &FileSnapshot,
    _root: &rnix::Root,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Option<(u32, u32)> {
    let text = token.text();

    // Keyword-like identifiers.
    match text {
        "true" | "false" | "null" => return Some((4, 0)),
        _ => {}
    }

    // Walk up from the token to find a source map entry.
    let mut node = token.parent()?;
    loop {
        let ptr = AstPtr::new(&node);

        // Definition site: name node.
        if let Some(name_id) = analysis.syntax.source_map.name_for_node(ptr) {
            let kind = analysis.syntax.module[name_id].kind;
            let type_idx = name_kind_to_token_type(kind);
            return Some((type_idx, MOD_DEFINITION));
        }

        // Expression site.
        if let Some(expr_id) = analysis.syntax.source_map.expr_for_node(ptr) {
            if matches!(&analysis.syntax.module[expr_id], Expr::Reference(_)) {
                if let Some(resolved) = analysis.syntax.name_res.get(expr_id) {
                    return Some(match resolved {
                        ResolveResult::Builtin(_) => (3, MOD_DEFAULT_LIBRARY),
                        ResolveResult::Definition(name_id) => {
                            let kind = analysis.syntax.module[*name_id].kind;
                            (name_kind_to_token_type(kind), 0)
                        }
                        ResolveResult::WithExprs(..) => (0, 0), // VARIABLE
                    });
                }
            }
            // Non-reference expression — stop walking.
            return None;
        }

        node = node.parent()?;
    }
}

/// Map a NameKind to a semantic token type index.
fn name_kind_to_token_type(kind: NameKind) -> u32 {
    match kind {
        NameKind::LetIn => 0,                               // VARIABLE
        NameKind::PlainAttrset | NameKind::RecAttrset => 2, // PROPERTY
        NameKind::Param => 1,                               // PARAMETER
        NameKind::PatField => 1,                            // PARAMETER
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_util::TestAnalysis;

    /// Get semantic tokens for a source string. Returns the raw tokens with
    /// absolute positions (not delta-encoded) for easier assertions.
    fn get_tokens(src: &str) -> Vec<(u32, u32, u32, u32, u32)> {
        tokens_in(TestAnalysis::new(src), EmbeddedHighlight::Off)
    }

    fn tokens_in(t: TestAnalysis, mode: EmbeddedHighlight) -> Vec<(u32, u32, u32, u32, u32)> {
        let analysis = t.snapshot();

        let tokens = semantic_tokens(&analysis, &t.root, mode);

        // Convert delta-encoded tokens back to absolute positions.
        let mut result = Vec::new();
        let mut line = 0u32;
        let mut start = 0u32;
        for tok in &tokens {
            line += tok.delta_line;
            if tok.delta_line > 0 {
                start = tok.delta_start;
            } else {
                start += tok.delta_start;
            }
            result.push((
                line,
                start,
                tok.length,
                tok.token_type,
                tok.token_modifiers_bitset,
            ));
        }
        result
    }

    const EMBEDDED_STUBS: &str = r#"
        type Embedded(lang) = string;
        type Bash = Embedded("bash");
        type Cobol = Embedded("cobol");
        val run :: Bash -> int;
        val runCobol :: Cobol -> int;
    "#;

    /// Tokens of `src` (one line) in `mode`, as (column, text, type).
    fn embedded_tokens_of(src: &str, mode: EmbeddedHighlight) -> Vec<(u32, String, u32)> {
        let mut registry = lang_check::aliases::TypeAliasRegistry::default();
        let file = comment_parser::parse_tix_file(EMBEDDED_STUBS).expect("parse stubs");
        registry.load_tix_file(&file);
        let t = TestAnalysis::with_registry(src, registry);
        tokens_in(t, mode)
            .into_iter()
            .map(|(_, col, len, ty, _)| {
                let text = src[col as usize..(col + len) as usize].to_owned();
                (col, text, ty)
            })
            .collect()
    }

    const STRING: u32 = 5;
    const FUNCTION: u32 = 3;
    const EMBEDDED: u32 = 10;

    #[cfg(feature = "embedded-bash")]
    #[test]
    fn embedded_code_highlighted_in_tokens_mode() {
        let tokens = embedded_tokens_of("run ''echo hi''", EmbeddedHighlight::Tokens);
        assert!(
            tokens.contains(&(6, "echo".to_owned(), FUNCTION)),
            "{tokens:?}"
        );
        assert!(
            tokens.contains(&(10, " hi".to_owned(), EMBEDDED)),
            "{tokens:?}"
        );
        // The delimiters stay a string.
        assert!(tokens.contains(&(4, "''".to_owned(), STRING)), "{tokens:?}");
        assert!(
            tokens.contains(&(13, "''".to_owned(), STRING)),
            "{tokens:?}"
        );
    }

    #[test]
    fn client_mode_leaves_embedded_code_untokenized() {
        let tokens = embedded_tokens_of("run ''echo hi''", EmbeddedHighlight::Client);
        assert!(
            tokens.iter().all(|(col, _, _)| !(6..13).contains(col)),
            "{tokens:?}"
        );
        assert!(tokens.contains(&(4, "''".to_owned(), STRING)), "{tokens:?}");
    }

    #[test]
    fn off_mode_and_unknown_languages_are_strings() {
        let content = (6, "echo hi".to_owned(), STRING);
        let off = embedded_tokens_of("run ''echo hi''", EmbeddedHighlight::Off);
        assert!(off.contains(&content), "{off:?}");

        let cobol = embedded_tokens_of("runCobol ''MOVE A''", EmbeddedHighlight::Tokens);
        assert!(
            cobol.contains(&(11, "MOVE A".to_owned(), STRING)),
            "{cobol:?}"
        );
    }

    #[cfg(feature = "embedded-bash")]
    #[test]
    fn interpolations_in_embedded_code_stay_nix() {
        let src = r#"x: run "echo ${x} ${run "ls"}""#;
        let tokens = embedded_tokens_of(src, EmbeddedHighlight::Tokens);
        // `x` is a parameter; the inner string is highlighted as its own region.
        assert!(tokens.contains(&(15, "x".to_owned(), 1)), "{tokens:?}");
        assert!(
            tokens.contains(&(25, "ls".to_owned(), FUNCTION)),
            "{tokens:?}"
        );
    }

    #[test]
    fn let_in_basic() {
        let src = "let x = 1; in x";
        let tokens = get_tokens(src);

        // Find specific tokens by their text position.
        // "let" at (0,0) should be KEYWORD (4)
        assert!(
            tokens.iter().any(|t| t.0 == 0 && t.1 == 0 && t.3 == 4),
            "let should be KEYWORD: {tokens:?}"
        );
        // "x" at (0,4) should be VARIABLE+DEFINITION (0, mod 1)
        assert!(
            tokens
                .iter()
                .any(|t| t.0 == 0 && t.1 == 4 && t.3 == 0 && t.4 == MOD_DEFINITION),
            "x def should be VARIABLE+DEFINITION: {tokens:?}"
        );
        // "1" at (0,8) should be NUMBER (6)
        assert!(
            tokens.iter().any(|t| t.0 == 0 && t.1 == 8 && t.3 == 6),
            "1 should be NUMBER: {tokens:?}"
        );
        // "in" at (0,11) should be KEYWORD (4)
        assert!(
            tokens.iter().any(|t| t.0 == 0 && t.1 == 11 && t.3 == 4),
            "in should be KEYWORD: {tokens:?}"
        );
        // "x" at (0,14) should be VARIABLE (0, no mod)
        assert!(
            tokens
                .iter()
                .any(|t| t.0 == 0 && t.1 == 14 && t.3 == 0 && t.4 == 0),
            "x ref should be VARIABLE (no mod): {tokens:?}"
        );
    }

    #[test]
    fn keyword_literals() {
        let src = "[ true false null ]";
        let tokens = get_tokens(src);
        // All three should be KEYWORD (4).
        let keyword_count = tokens.iter().filter(|t| t.3 == 4).count();
        assert_eq!(
            keyword_count, 3,
            "true/false/null should be keywords: {tokens:?}"
        );
    }

    #[test]
    fn string_tokens() {
        let src = r#""hello""#;
        let tokens = get_tokens(src);
        // Should have STRING tokens (5).
        assert!(
            tokens.iter().any(|t| t.3 == 5),
            "string content should be STRING: {tokens:?}"
        );
    }

    #[test]
    fn attrset_field_is_property() {
        let src = "{ a = 1; }";
        let tokens = get_tokens(src);
        // "a" should be PROPERTY+DEFINITION (2, mod 1)
        assert!(
            tokens.iter().any(|t| t.3 == 2 && t.4 == MOD_DEFINITION),
            "attrset field should be PROPERTY+DEFINITION: {tokens:?}"
        );
    }

    #[test]
    fn lambda_param_is_parameter() {
        let src = "x: x";
        let tokens = get_tokens(src);
        // First "x" should be PARAMETER+DEFINITION (1, mod 1).
        assert!(
            tokens.iter().any(|t| t.3 == 1 && t.4 == MOD_DEFINITION),
            "lambda param should be PARAMETER+DEFINITION: {tokens:?}"
        );
        // Second "x" should be PARAMETER (1, mod 0).
        assert!(
            tokens.iter().any(|t| t.3 == 1 && t.4 == 0),
            "param reference should be PARAMETER: {tokens:?}"
        );
    }

    #[test]
    fn multiline_delta_encoding() {
        let src = "let\n  x = 1;\nin x";
        let tokens = get_tokens(src);
        // Verify there are tokens on different lines.
        let lines: Vec<u32> = tokens.iter().map(|t| t.0).collect();
        assert!(
            lines.iter().any(|&l| l > 0),
            "should have tokens on multiple lines: {lines:?}"
        );
    }

    #[test]
    fn multiline_string_no_overflow() {
        // Multi-line strings produce a token where end.character < start.character
        // (the end is on a later line with a smaller column). This must not panic
        // with a subtraction overflow.
        let src = "''\n  hello\n  world\n''";
        let tokens = get_tokens(src);
        // Should produce at least one STRING token (5) without panicking.
        assert!(
            tokens.iter().any(|t| t.3 == 5),
            "multiline string should produce STRING tokens: {tokens:?}"
        );
        // The length of each token should not exceed the source line's length.
        let lines: Vec<&str> = src.lines().collect();
        for tok in &tokens {
            let line_len = lines.get(tok.0 as usize).map_or(0, |l| l.len() as u32);
            assert!(
                tok.1 + tok.2 <= line_len,
                "token at ({},{}) with length {} exceeds line length {}: {tokens:?}",
                tok.0,
                tok.1,
                tok.2,
                line_len
            );
        }
    }

    #[test]
    fn multiline_comment_length() {
        let src = "/* line one\n   line two */ 42";
        let tokens = get_tokens(src);
        // The comment starts at column 0 on line 0. Its length should cover
        // only up to the first newline (11 chars: "/* line one").
        let comment = tokens
            .iter()
            .find(|t| t.3 == 7)
            .expect("should have a COMMENT token");
        assert_eq!(comment.0, 0, "comment should start on line 0: {tokens:?}");
        assert_eq!(
            comment.2, 11,
            "multi-line comment length should be chars to first newline: {tokens:?}"
        );
    }

    #[test]
    fn multiline_comment_length_is_utf16() {
        // Bytes to the newline: 3 + 6 + 4 = 13; UTF-16 units: 3 + 5 + 2 = 10.
        let src = "/* héllo😀\n */ 42";
        let tokens = get_tokens(src);
        let comment = tokens
            .iter()
            .find(|t| t.3 == 7)
            .expect("should have a COMMENT token");
        assert_eq!(comment.2, 10, "length in UTF-16 units: {tokens:?}");
    }

    #[test]
    fn builtin_is_function_default_library() {
        let src = "import ./foo.nix";
        let tokens = get_tokens(src);
        // "import" should be FUNCTION+DEFAULT_LIBRARY (3, mod 2).
        assert!(
            tokens
                .iter()
                .any(|t| t.3 == 3 && t.4 == MOD_DEFAULT_LIBRARY),
            "import should be FUNCTION+DEFAULT_LIBRARY: {tokens:?}"
        );
    }
}
