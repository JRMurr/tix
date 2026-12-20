// ==============================================================================
// Nix string literals decoded, with a map back to the source
// ==============================================================================
//
// Follows Nix's lexer (`src/libexpr/parser/lexer.cc`) and
// `ParserState::stripIndentation`: an indented string is a list of tokens,
// runs of plain characters (which carry indentation) and escapes (which
// don't), and interpolations. Indentation is stripped per character across
// tokens; a whitespace-only last line is dropped when the last element is a
// token.

use rnix::ast::{AstToken, InterpolPart, Str};
use rnix::SyntaxKind;
use rowan::ast::AstNode;
use rowan::{TextRange, TextSize};

/// A string literal's value as a sequence of decoded text and holes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decoded {
    pub pieces: Vec<Piece>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Piece {
    Text(Part),
    /// An interpolation, `${` to `}`.
    Hole(TextRange),
}

/// Decoded text of a source range: the source slice itself, or the value of
/// a single escape (whose range is then mapped as a whole).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    pub range: TextRange,
    pub text: String,
}

#[cfg(test)]
impl Decoded {
    pub fn parts(&self) -> impl Iterator<Item = &Part> {
        self.pieces.iter().filter_map(|p| match p {
            Piece::Text(part) => Some(part),
            Piece::Hole(_) => None,
        })
    }

    pub fn holes(&self) -> impl Iterator<Item = TextRange> + '_ {
        self.pieces.iter().filter_map(|p| match p {
            Piece::Hole(range) => Some(*range),
            Piece::Text(_) => None,
        })
    }
}

/// A decoded unit or a hole, before units are merged into parts.
enum Raw {
    Unit(Unit),
    Hole(TextRange),
}

/// One output character (or escape) and where it came from.
#[derive(Debug, Clone)]
struct Unit {
    range: TextRange,
    text: String,
    verbatim: bool,
}

/// A lexer token of an indented string.
struct Token {
    units: Vec<Unit>,
    /// Plain characters; escapes have none (Nix's `hasIndentation`).
    indented: bool,
}

enum Element {
    Token(Token),
    Hole(TextRange),
}

const SPACE: char = ' ';
const NEWLINE: char = '\n';

pub fn decode(s: &Str) -> Decoded {
    let multiline = s
        .syntax()
        .first_token()
        .is_some_and(|t| t.kind() == SyntaxKind::TOKEN_STRING_START && t.text() == "''");

    let units = if multiline {
        strip_indentation(indented_elements(s))
    } else {
        plain_elements(s)
    };
    Decoded {
        pieces: coalesce(units),
    }
}

// ------------------------------------------------------------------------------
// Lexing
// ------------------------------------------------------------------------------

fn indented_elements(s: &Str) -> Vec<Element> {
    let mut elements = Vec::new();

    for (i, part) in s.parts().enumerate() {
        let token = match part {
            InterpolPart::Interpolation(interpol) => {
                elements.push(Element::Hole(interpol.syntax().text_range()));
                continue;
            }
            InterpolPart::Literal(token) => token,
        };

        let mut text = token.syntax().text();
        let mut start = token.syntax().text_range().start();

        // `''` takes a whitespace-only first line with it.
        if i == 0 {
            let spaces = text.len() - text.trim_start_matches(SPACE).len();
            if text[spaces..].starts_with(NEWLINE) {
                let skip = spaces + 1;
                text = &text[skip..];
                start += TextSize::from(skip as u32);
            }
        }

        lex_indented(text, start, &mut elements);
    }

    elements
}

/// Nix's `<IND_STRING>` rules over one content token.
fn lex_indented(text: &str, start: TextSize, out: &mut Vec<Element>) {
    let at = |i: usize, len: usize| {
        TextRange::at(start + TextSize::from(i as u32), TextSize::from(len as u32))
    };
    let escape = |i: usize, len: usize, value: &str| {
        Element::Token(Token {
            units: vec![Unit {
                range: at(i, len),
                text: value.to_owned(),
                verbatim: false,
            }],
            indented: false,
        })
    };

    let mut i = 0;
    while i < text.len() {
        let rest = &text[i..];

        if rest.starts_with("''$") {
            out.push(escape(i, 3, "$"));
            i += 3;
            continue;
        }
        if rest.starts_with("'''") {
            out.push(escape(i, 3, "''"));
            i += 3;
            continue;
        }
        if let Some(c) = rest.strip_prefix("''\\").and_then(|r| r.chars().next()) {
            let len = 3 + c.len_utf8();
            out.push(escape(i, len, &unescape_char(c).to_string()));
            i += len;
            continue;
        }

        let run = plain_run(rest);
        if run == 0 {
            // A lone `$` or `'`: its own token, without indentation.
            let c = rest.chars().next().expect("non-empty");
            out.push(Element::Token(Token {
                units: vec![Unit {
                    range: at(i, c.len_utf8()),
                    text: c.to_string(),
                    verbatim: true,
                }],
                indented: false,
            }));
            i += c.len_utf8();
            continue;
        }

        let units = rest[..run]
            .char_indices()
            .map(|(j, c)| Unit {
                range: at(i + j, c.len_utf8()),
                text: c.to_string(),
                verbatim: true,
            })
            .collect();
        out.push(Element::Token(Token {
            units,
            indented: true,
        }));
        i += run;
    }
}

/// Byte length of the longest `IND_STR_CHAR+` prefix: `[^$']`, `$[^{']`,
/// `'[^'$]`.
fn plain_run(text: &str) -> usize {
    let mut chars = text.char_indices().peekable();
    let mut end = 0;

    while let Some((i, c)) = chars.next() {
        let pair = matches!(c, '$' | '\'');
        if !pair {
            end = i + c.len_utf8();
            continue;
        }

        let Some(&(j, next)) = chars.peek() else {
            break;
        };
        let allowed = match c {
            '$' => next != '{' && next != '\'',
            _ => next != '\'' && next != '$',
        };
        if !allowed {
            break;
        }
        chars.next();
        end = j + next.len_utf8();
    }

    end
}

fn unescape_char(c: char) -> char {
    match c {
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        c => c,
    }
}

/// A `"…"` string: Nix's `unescapeStr` per content token.
fn plain_elements(s: &Str) -> Vec<Raw> {
    let mut out = Vec::new();

    for part in s.parts() {
        let token = match part {
            InterpolPart::Interpolation(interpol) => {
                out.push(Raw::Hole(interpol.syntax().text_range()));
                continue;
            }
            InterpolPart::Literal(token) => token,
        };

        let text = token.syntax().text();
        let start = token.syntax().text_range().start();
        let at = |i: usize, len: usize| {
            TextRange::at(start + TextSize::from(i as u32), TextSize::from(len as u32))
        };

        let mut chars = text.char_indices().peekable();
        while let Some((i, c)) = chars.next() {
            let unit = match c {
                '\\' => match chars.next() {
                    Some((_, e)) => Unit {
                        range: at(i, 1 + e.len_utf8()),
                        text: unescape_char(e).to_string(),
                        verbatim: false,
                    },
                    None => break,
                },
                // CR and CR/LF become LF.
                '\r' => {
                    let crlf = chars.next_if(|&(_, n)| n == NEWLINE).is_some();
                    Unit {
                        range: at(i, if crlf { 2 } else { 1 }),
                        text: NEWLINE.to_string(),
                        verbatim: false,
                    }
                }
                c => Unit {
                    range: at(i, c.len_utf8()),
                    text: c.to_string(),
                    verbatim: true,
                },
            };
            out.push(Raw::Unit(unit));
        }
    }

    out
}

// ------------------------------------------------------------------------------
// Indentation
// ------------------------------------------------------------------------------

fn strip_indentation(elements: Vec<Element>) -> Vec<Raw> {
    let min_indent = min_indent(&elements);

    let mut out = Vec::new();
    let mut at_line_start = true;
    let mut dropped = 0;
    let count = elements.len();

    for (i, element) in elements.into_iter().enumerate() {
        let token = match element {
            Element::Hole(range) => {
                at_line_start = false;
                dropped = 0;
                out.push(Raw::Hole(range));
                continue;
            }
            Element::Token(token) => token,
        };

        let mut kept = Vec::new();
        for unit in token.units {
            let mut keep = true;
            for c in unit.text.chars() {
                if !at_line_start {
                    at_line_start = c == NEWLINE;
                    continue;
                }
                match c {
                    SPACE => {
                        keep = dropped >= min_indent;
                        dropped += 1;
                    }
                    NEWLINE => dropped = 0,
                    _ => {
                        at_line_start = false;
                        dropped = 0;
                    }
                }
            }
            if keep {
                kept.push(unit);
            }
        }

        // Drop a last line of only spaces.
        let last = i + 1 == count;
        if last {
            if let Some(nl) = kept.iter().rposition(|u| u.text.ends_with(NEWLINE)) {
                if kept[nl + 1..]
                    .iter()
                    .all(|u| u.text.chars().all(|c| c == SPACE))
                {
                    kept.truncate(nl + 1);
                }
            }
        }

        out.extend(kept.into_iter().map(Raw::Unit));
    }

    out
}

/// Least indentation of a line with content; whitespace-only lines don't
/// count. Escapes and holes end a line's leading whitespace.
fn min_indent(elements: &[Element]) -> usize {
    let mut min = usize::MAX;
    let mut at_line_start = true;
    let mut indent = 0;

    for element in elements {
        let token = match element {
            Element::Token(t) if t.indented => t,
            _ => {
                if at_line_start {
                    at_line_start = false;
                    min = min.min(indent);
                }
                continue;
            }
        };

        for unit in &token.units {
            for c in unit.text.chars() {
                if !at_line_start {
                    if c == NEWLINE {
                        at_line_start = true;
                        indent = 0;
                    }
                    continue;
                }
                match c {
                    SPACE => indent += 1,
                    NEWLINE => indent = 0,
                    _ => {
                        at_line_start = false;
                        min = min.min(indent);
                    }
                }
            }
        }
    }

    min
}

// ------------------------------------------------------------------------------
// Parts
// ------------------------------------------------------------------------------

/// Merge adjacent verbatim units into one part; escapes stay alone.
fn coalesce(raw: Vec<Raw>) -> Vec<Piece> {
    let mut out: Vec<Piece> = Vec::new();
    let mut last_verbatim = false;

    for piece in raw {
        let unit = match piece {
            Raw::Hole(range) => {
                out.push(Piece::Hole(range));
                last_verbatim = false;
                continue;
            }
            Raw::Unit(unit) => unit,
        };

        let extends = unit.verbatim && last_verbatim;
        last_verbatim = unit.verbatim;
        if let (true, Some(Piece::Text(prev))) = (extends, out.last_mut()) {
            if prev.range.end() == unit.range.start() {
                prev.range = prev.range.cover(unit.range);
                prev.text.push_str(&unit.text);
                continue;
            }
        }

        out.push(Piece::Text(Part {
            range: unit.range,
            text: unit.text,
        }));
    }

    out
}

#[cfg(test)]
mod tests;
