// ==============================================================================
// rnix parse errors -> LowerDiagnostic::SyntaxError
// ==============================================================================

use rnix::parser::ParseError;
use rnix::{SyntaxKind, TextRange, TextSize};

use crate::LowerDiagnostic;

/// Wanted-token lists longer than this are left out of the message.
const MAX_LISTED_KINDS: usize = 3;

/// Unexpected source longer than this (or multi-line) isn't quoted.
const MAX_QUOTED_LEN: usize = 20;

/// The parse errors of `parse` as diagnostics. Errors without a location
/// (end of file, recursion limit) point at the end of the text. Repeats
/// (rnix often reports one end of file several times) are dropped.
pub fn syntax_errors(parse: &rnix::Parse<rnix::Root>) -> Vec<LowerDiagnostic> {
    if parse.errors().is_empty() {
        return vec![];
    }

    let text = parse.syntax().text().to_string();
    let eof = TextRange::empty(TextSize::of(text.as_str()));

    let mut diags: Vec<LowerDiagnostic> = parse
        .errors()
        .iter()
        .map(|err| {
            let (range, message) = describe(err, &text, eof);
            LowerDiagnostic::SyntaxError { message, range }
        })
        .collect();
    diags.dedup();
    diags
}

fn describe(err: &ParseError, text: &str, eof: TextRange) -> (TextRange, String) {
    let unexpected = |range: TextRange| {
        let found = &text[range];
        if found.len() > MAX_QUOTED_LEN || found.contains('\n') {
            return "unexpected input".to_string();
        }
        format!("unexpected `{found}`")
    };

    match err {
        ParseError::Unexpected(range)
        | ParseError::UnexpectedExtra(range)
        | ParseError::UnexpectedDoubleBind(range) => (*range, unexpected(*range)),
        ParseError::UnexpectedWanted(_, range, wanted) => (
            *range,
            format!("{}{}", unexpected(*range), expected(wanted)),
        ),
        ParseError::UnexpectedEOF => (eof, "unexpected end of file".into()),
        ParseError::UnexpectedEOFWanted(wanted) => {
            (eof, format!("unexpected end of file{}", expected(wanted)))
        }
        ParseError::DuplicatedArgs(range, ident) => {
            (*range, format!("argument `{ident}` is duplicated"))
        }
        ParseError::RecursionLimitExceeded => (eof, "nesting too deep to parse".into()),
        // `ParseError` is non-exhaustive.
        other => (eof, other.to_string()),
    }
}

/// `, expected a or b` for a short wanted list, else nothing.
fn expected(wanted: &[SyntaxKind]) -> String {
    if wanted.is_empty() || wanted.len() > MAX_LISTED_KINDS {
        return String::new();
    }

    let names: Vec<String> = wanted.iter().map(|k| kind_name(*k)).collect();
    format!(", expected {}", names.join(" or "))
}

/// `TOKEN_SEMICOLON` -> `semicolon`.
fn kind_name(kind: SyntaxKind) -> String {
    let debug = format!("{kind:?}");
    let bare = debug
        .trim_start_matches("TOKEN_")
        .trim_start_matches("NODE_");
    bare.to_lowercase().replace('_', " ")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn errors(src: &str) -> Vec<(TextRange, String)> {
        syntax_errors(&rnix::Root::parse(src))
            .into_iter()
            .map(|d| match d {
                LowerDiagnostic::SyntaxError { message, range } => (range, message),
                other => panic!("not a syntax error: {other:?}"),
            })
            .collect()
    }

    #[test]
    fn valid_source_has_none() {
        assert!(errors("let x = 1; in x").is_empty());
    }

    #[test]
    fn missing_binding_value() {
        let src = "let x = 1; y = ; in x";
        let semicolon = TextSize::from(src.find(" ;").unwrap() as u32 + 1);

        let errs = errors(src);
        assert!(!errs.is_empty());
        assert_eq!(errs[0].0.start(), semicolon, "{errs:?}");
    }

    #[test]
    fn repeats_dropped() {
        let errs = errors("let x = 1; y = ; in x");
        let mut unique = errs.clone();
        unique.dedup();
        assert_eq!(errs, unique);
    }

    #[test]
    fn long_input_not_quoted() {
        let errs = errors("{ a = 1 b = 2 c = 3 d = 4 e = 5 f = 6; }");
        assert_eq!(errs.len(), 1, "{errs:?}");
        assert_eq!(errs[0].1, "unexpected input, expected semicolon");
    }

    #[test]
    fn eof_points_at_end() {
        let src = "let x = 1;";
        let errs = errors(src);
        assert!(!errs.is_empty());
        assert_eq!(errs[0].0, TextRange::empty(TextSize::of(src)), "{errs:?}");
    }
}
