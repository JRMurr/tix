// =============================================================================
// Doc comment annotations
// =============================================================================
//
// A doc comment may carry:
//   - `type: name :: T` lines, bare or in a ``` fence (tix-native)
//   - a `# Type` heading followed by a ``` fence of `name :: T` lines
//     (nixpkgs / typednix convention)
//   - inline aliases: the whole comment is `type Name = T;` declarations
//   - `context: name`
//
// Blocks are found line by line here; each `name :: T` is parsed on its own,
// so one malformed line is reported without dropping its siblings.

use pest::Parser;
use smol_str::SmolStr;

use crate::collect::collect_type_line;
use crate::{
    parse_tix_file, CollectError, CommentParser, ParsedTy, Rule, TixDeclaration, TixError, TypeDecl,
};

const TYPE_TRIGGER: &str = "type:";
const TYPE_HEADING: &str = "Type";
const ALIAS_KEYWORD: &str = "type";
const CONTEXT_PREFIX: &str = "context:";
const FENCE: &str = "```";

/// Where a block of `name :: T` lines came from. A `# Type` heading is the
/// nixdoc convention, whose types are often not tix syntax: lines that don't
/// parse are skipped silently.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Trigger,
    Nixdoc,
}

/// Everything a doc comment declares.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct DocAnnotations {
    pub decls: Vec<TypeDecl>,
    pub aliases: Vec<(SmolStr, ParsedTy)>,
    pub context: Option<SmolStr>,
    pub errors: Vec<DocError>,
}

/// A malformed annotation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocError {
    /// The declared name, when the line got that far.
    pub name: Option<SmolStr>,
    pub message: String,
    /// Byte offsets in the doc text.
    pub span: (usize, usize),
}

impl From<DocError> for CollectError {
    fn from(err: DocError) -> Self {
        CollectError::with_span(err.message, err.span.0, err.span.1)
    }
}

impl DocAnnotations {
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
            && self.aliases.is_empty()
            && self.context.is_none()
            && self.errors.is_empty()
    }
}

pub fn parse_doc(doc: &str) -> DocAnnotations {
    let mut out = DocAnnotations {
        context: parse_context(doc),
        ..Default::default()
    };

    if is_inline_alias(doc) {
        parse_aliases(doc, &mut out);
        return out;
    }

    let lines = split_lines(doc);
    let mut i = 0;
    while i < lines.len() {
        i = scan_line(&lines, i, &mut out);
    }
    out
}

/// Whether `text` starts with `type`, whitespace and an uppercase name: an
/// inline alias declaration rather than a `type:` annotation.
pub fn is_inline_alias(text: &str) -> bool {
    let Some(rest) = text.trim_start().strip_prefix(ALIAS_KEYWORD) else {
        return false;
    };
    rest.starts_with(char::is_whitespace)
        && rest
            .trim_start()
            .starts_with(|c: char| c.is_ascii_uppercase())
}

fn parse_context(doc: &str) -> Option<SmolStr> {
    let rest = doc.trim_start().strip_prefix(CONTEXT_PREFIX)?;
    rest.split_whitespace().next().map(SmolStr::from)
}

fn parse_aliases(doc: &str, out: &mut DocAnnotations) {
    let trimmed = doc.trim();
    let offset = doc.len() - doc.trim_start().len();

    let file = match parse_tix_file(trimmed) {
        Ok(file) => file,
        Err(err) => {
            out.errors.push(tix_error(err, offset, trimmed.len()));
            return;
        }
    };

    for decl in file.declarations {
        if let TixDeclaration::TypeAlias { name, body, .. } = decl {
            out.aliases.push((name, body));
        }
    }
}

fn tix_error(err: TixError, offset: usize, len: usize) -> DocError {
    let (message, span) = match err {
        TixError::Parse(e) => {
            let span = match e.location {
                pest::error::InputLocation::Pos(pos) => (pos, len),
                pest::error::InputLocation::Span(span) => span,
            };
            (e.variant.message().into_owned(), Some(span))
        }
        TixError::Collect(e) => (e.message, e.span),
    };
    let (start, end) = span.unwrap_or((0, len));
    DocError {
        name: None,
        message,
        span: (offset + start, offset + end),
    }
}

// -----------------------------------------------------------------------------
// Line scanning
// -----------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Line<'a> {
    /// Text without its margin (indentation, a javadoc `*`).
    text: &'a str,
    start: usize,
}

impl Line<'_> {
    fn end(&self) -> usize {
        self.start + self.text.len()
    }

    fn is_blank(&self) -> bool {
        self.text.trim().is_empty()
    }

    fn is_fence(&self) -> bool {
        self.text.starts_with(FENCE)
    }
}

fn split_lines(doc: &str) -> Vec<Line<'_>> {
    let mut lines = Vec::new();
    let mut start = 0;
    for raw in doc.split('\n') {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        let text = strip_margin(line);
        lines.push(Line {
            text: text.trim_end(),
            start: start + (line.len() - text.len()),
        });
        start += raw.len() + 1;
    }
    lines
}

fn strip_margin(line: &str) -> &str {
    let line = line.trim_start();
    match line.strip_prefix('*') {
        Some(rest) if rest.is_empty() || rest.starts_with(char::is_whitespace) => rest.trim_start(),
        _ => line,
    }
}

/// Scan from line `i`; returns the next line to scan.
fn scan_line(lines: &[Line], i: usize, out: &mut DocAnnotations) -> usize {
    let line = lines[i];

    if is_heading(line.text) {
        return match next_nonblank(lines, i + 1) {
            Some(open) if lines[open].is_fence() => fenced(lines, open, Origin::Nixdoc, out),
            _ => i + 1,
        };
    }

    let Some(rest) = line.text.strip_prefix(TYPE_TRIGGER) else {
        return i + 1;
    };

    let inline = rest.trim_start();
    if !inline.is_empty() {
        let first = Line {
            text: inline,
            start: line.end() - inline.len(),
        };
        if first.is_fence() {
            return fenced(lines, i, Origin::Trigger, out);
        }
        decl(first, out);
        return unfenced(lines, i + 1, out);
    }

    let Some(open) = next_nonblank(lines, i + 1) else {
        return lines.len();
    };
    if lines[open].is_fence() {
        return fenced(lines, open, Origin::Trigger, out);
    }
    decl(lines[open], out);
    unfenced(lines, open + 1, out)
}

fn is_heading(text: &str) -> bool {
    text.strip_prefix('#')
        .is_some_and(|rest| rest.trim() == TYPE_HEADING)
}

fn next_nonblank(lines: &[Line], from: usize) -> Option<usize> {
    (from..lines.len()).find(|&i| !lines[i].is_blank())
}

/// Further `name :: T` lines after an unfenced block's first; stops at the
/// first other non-blank line.
fn unfenced(lines: &[Line], from: usize, out: &mut DocAnnotations) -> usize {
    let mut i = from;
    while let Some(next) = next_nonblank(lines, i) {
        if !looks_like_decl(lines[next].text) {
            return next;
        }
        decl(lines[next], out);
        i = next + 1;
    }
    lines.len()
}

/// A fenced block opening at line `open`. A line that doesn't start a
/// `name ::` declaration continues the previous one.
fn fenced(lines: &[Line], open: usize, origin: Origin, out: &mut DocAnnotations) -> usize {
    let mut entry: Option<(String, usize, usize)> = None;
    let flush = |entry: &mut Option<(String, usize, usize)>, out: &mut DocAnnotations| {
        if let Some((text, start, end)) = entry.take() {
            parse_entry(&text, start, end, origin, out);
        }
    };

    for (i, line) in lines.iter().enumerate().skip(open + 1) {
        if line.is_fence() {
            flush(&mut entry, out);
            return i + 1;
        }
        if line.is_blank() {
            continue;
        }

        match &mut entry {
            Some((text, _, end)) if !looks_like_decl(line.text) => {
                text.push(' ');
                text.push_str(line.text);
                *end = line.end();
            }
            _ => {
                flush(&mut entry, out);
                entry = Some((line.text.to_owned(), line.start, line.end()));
            }
        }
    }

    flush(&mut entry, out);
    if origin == Origin::Nixdoc {
        return lines.len();
    }

    let fence = lines[open];
    out.errors.push(DocError {
        name: None,
        message: "unclosed ``` fence".into(),
        span: (fence.start, fence.end()),
    });
    lines.len()
}

fn looks_like_decl(text: &str) -> bool {
    declared_name(text).is_some()
}

/// The `name` of a line starting `name ::`.
fn declared_name(text: &str) -> Option<&str> {
    let ident_len = text
        .find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '-')))
        .unwrap_or(text.len());
    let rest = text[ident_len..].trim_start();
    (ident_len > 0 && rest.starts_with("::")).then(|| &text[..ident_len])
}

fn decl(line: Line, out: &mut DocAnnotations) {
    parse_entry(line.text, line.start, line.end(), Origin::Trigger, out);
}

fn parse_entry(text: &str, start: usize, end: usize, origin: Origin, out: &mut DocAnnotations) {
    match parse_type_line(text) {
        Ok(decl) => out.decls.push(decl),
        Err(_) if origin == Origin::Nixdoc => {}
        Err(message) => out.errors.push(DocError {
            name: declared_name(text).map(SmolStr::from),
            message,
            span: (start, end),
        }),
    }
}

fn parse_type_line(text: &str) -> Result<TypeDecl, String> {
    let mut pairs = CommentParser::parse(Rule::type_line, text)
        .map_err(|e| format!("expected `name :: type`: {}", e.variant.message()))?;
    let pair = pairs.next().expect("type_line matched");
    collect_type_line(pair).map_err(|e| e.message)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(doc: &str) -> Vec<String> {
        let parsed = parse_doc(doc);
        assert!(parsed.errors.is_empty(), "{doc:?}: {:?}", parsed.errors);
        parsed
            .decls
            .iter()
            .map(|d| d.identifier.to_string())
            .collect()
    }

    #[test]
    fn unfenced_lines_follow_trigger() {
        assert_eq!(names("type:\n  f :: int\n  g :: string\nprose"), ["f", "g"]);
        assert_eq!(names(" type: f :: int\n\n g :: int "), ["f", "g"]);
    }

    #[test]
    fn prose_after_unfenced_block_ends_it() {
        assert_eq!(names("type: f :: int\nThe f value."), ["f"]);
    }

    #[test]
    fn fenced_continuation_lines_join() {
        assert_eq!(names("type:\n```\nf :: {\n  a: int,\n} -> int\n```"), ["f"]);
    }

    #[test]
    fn javadoc_margin_is_stripped() {
        assert_eq!(names("\n * type: f :: int\n "), ["f"]);
    }

    #[test]
    fn trigger_mid_sentence_is_prose() {
        assert!(parse_doc("the return type: a string").is_empty());
    }

    #[test]
    fn unclosed_fence_is_an_error() {
        let parsed = parse_doc("type:\n```\nf :: int\n");
        assert_eq!(parsed.decls.len(), 1);
        assert_eq!(parsed.errors.len(), 1);
    }

    #[test]
    fn error_span_points_at_line() {
        let doc = "type:\n  x :: [int\n";
        let parsed = parse_doc(doc);
        let (start, end) = parsed.errors[0].span;
        assert_eq!(&doc[start..end], "x :: [int");
    }

    #[test]
    fn nixdoc_type_block_skips_bad_lines_silently() {
        let doc = "# Type\n\n```\nf :: int\nattrVals :: [String] -> AttrSet -> [Any]\ng :: [String] -> { [String] :: a } -> [a]\n```\n";
        let parsed = parse_doc(doc);
        let names: Vec<_> = parsed.decls.iter().map(|d| d.identifier.as_str()).collect();
        assert_eq!(names, ["f", "attrVals"]);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    }

    #[test]
    fn nixdoc_unclosed_fence_is_silent() {
        let parsed = parse_doc("# Type\n```\nf :: int\n");
        assert_eq!(parsed.decls.len(), 1);
        assert!(parsed.errors.is_empty());
    }

    #[test]
    fn malformed_alias_is_an_error() {
        let parsed = parse_doc("type Foo = ;");
        assert!(parsed.aliases.is_empty());
        assert_eq!(parsed.errors.len(), 1);
    }

    #[test]
    fn several_aliases() {
        let parsed = parse_doc("type A = int;\ntype B = A;");
        let names: Vec<_> = parsed.aliases.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["A", "B"]);
    }
}
