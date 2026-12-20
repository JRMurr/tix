// ==============================================================================
// Highlighting embedded code with tree-sitter (`embedded-*` features)
// ==============================================================================
//
// A region's decoded text becomes a virtual document, its holes stand-in
// identifiers; tree-sitter highlights that, and spans map back to the
// source. A span over an escape covers the escape; spans over holes are
// dropped (the hole is Nix, highlighted as such).

use std::ops::Range;

use rowan::{TextRange, TextSize};

use super::decode::Piece;
use super::Region;

/// What a span of embedded code is, as a semantic token.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
// Only grammars make spans.
#[cfg_attr(not(feature = "highlight"), allow(dead_code))]
pub enum Kind {
    Keyword,
    String,
    Comment,
    Number,
    Function,
    Variable,
    Property,
    Operator,
    Type,
    /// Code no capture names: shown as code, not as the enclosing string.
    Plain,
}

/// Stands in for an interpolation: an identifier in every supported
/// language, so the code around it parses.
const HOLE_PLACEHOLDER: &str = "__tix__";

/// The languages tix has grammars for, by `Embedded` name.
pub fn languages() -> &'static [&'static str] {
    &[
        #[cfg(feature = "embedded-bash")]
        "bash",
        #[cfg(feature = "embedded-python")]
        "python",
        #[cfg(feature = "embedded-lua")]
        "lua",
        #[cfg(feature = "embedded-fish")]
        "fish",
    ]
}

/// The region's code as source spans, in order and without overlap. `None`
/// for a language without a grammar.
pub fn highlight(region: &Region) -> Option<Vec<(TextRange, Kind)>> {
    let doc = Virtual::of(region);
    let spans = grammar::spans(&region.lang, &doc.text)?;
    Some(
        spans
            .into_iter()
            .flat_map(|(range, kind)| doc.source(range).map(move |r| (r, kind)))
            .collect(),
    )
}

/// A region's decoded text, with where each piece came from.
struct Virtual {
    text: String,
    segments: Vec<Segment>,
}

struct Segment {
    virt: Range<usize>,
    source: Option<TextRange>,
}

impl Virtual {
    fn of(region: &Region) -> Self {
        let mut text = String::new();
        let mut segments = Vec::new();

        for piece in &region.decoded.pieces {
            let start = text.len();
            let source = match piece {
                Piece::Text(part) => {
                    text.push_str(&part.text);
                    Some(part.range)
                }
                Piece::Hole(_) => {
                    text.push_str(HOLE_PLACEHOLDER);
                    None
                }
            };
            segments.push(Segment {
                virt: start..text.len(),
                source,
            });
        }

        Self { text, segments }
    }

    /// The source ranges under `virt`. A verbatim part maps byte for byte;
    /// an escape maps as a whole.
    fn source(&self, virt: Range<usize>) -> impl Iterator<Item = TextRange> + '_ {
        // Segments are in order: skip those ending before `virt`, stop at
        // the first starting after it.
        let first = self
            .segments
            .partition_point(|seg| seg.virt.end <= virt.start);
        let overlapping = self.segments[first..]
            .iter()
            .take_while(move |seg| seg.virt.start < virt.end);
        overlapping.filter_map(move |seg| {
            let source = seg.source?;
            let start = virt.start.max(seg.virt.start);
            let end = virt.end.min(seg.virt.end);
            if start >= end {
                return None;
            }

            let verbatim = usize::from(source.len()) == seg.virt.len();
            if !verbatim {
                return Some(source);
            }
            let offset = |i: usize| source.start() + TextSize::from((i - seg.virt.start) as u32);
            Some(TextRange::new(offset(start), offset(end)))
        })
    }
}

#[cfg(feature = "highlight")]
mod grammar {
    use std::cell::RefCell;
    use std::ops::Range;
    use std::sync::OnceLock;

    use tree_sitter_highlight::{HighlightConfiguration, HighlightEvent, Highlighter};

    use super::Kind;

    /// Capture names tix recognizes, most specific first where they share
    /// a prefix, and the kind each stands for.
    const CAPTURES: &[(&str, Kind)] = &[
        ("keyword", Kind::Keyword),
        // Older capture names (Lua's query).
        ("conditional", Kind::Keyword),
        ("repeat", Kind::Keyword),
        ("boolean", Kind::Keyword),
        ("field", Kind::Property),
        ("parameter", Kind::Variable),
        ("method", Kind::Function),
        ("string", Kind::String),
        ("comment", Kind::Comment),
        ("number", Kind::Number),
        ("function", Kind::Function),
        ("constructor", Kind::Type),
        ("type", Kind::Type),
        ("variable", Kind::Variable),
        ("property", Kind::Property),
        ("operator", Kind::Operator),
        ("constant.builtin", Kind::Keyword),
        ("constant", Kind::Variable),
    ];

    thread_local! {
        static HIGHLIGHTER: RefCell<Highlighter> = RefCell::new(Highlighter::new());
    }

    fn config(lang: &str) -> Option<&'static HighlightConfiguration> {
        match lang {
            #[cfg(feature = "embedded-bash")]
            "bash" => {
                static BASH: OnceLock<HighlightConfiguration> = OnceLock::new();
                Some(BASH.get_or_init(|| {
                    configure(
                        tree_sitter_bash::LANGUAGE.into(),
                        "bash",
                        tree_sitter_bash::HIGHLIGHT_QUERY,
                    )
                }))
            }
            #[cfg(feature = "embedded-python")]
            "python" => {
                static PYTHON: OnceLock<HighlightConfiguration> = OnceLock::new();
                Some(PYTHON.get_or_init(|| {
                    configure(
                        tree_sitter_python::LANGUAGE.into(),
                        "python",
                        tree_sitter_python::HIGHLIGHTS_QUERY,
                    )
                }))
            }
            #[cfg(feature = "embedded-lua")]
            "lua" => {
                static LUA: OnceLock<HighlightConfiguration> = OnceLock::new();
                Some(LUA.get_or_init(|| {
                    configure(
                        tree_sitter_lua::LANGUAGE.into(),
                        "lua",
                        tree_sitter_lua::HIGHLIGHTS_QUERY,
                    )
                }))
            }
            #[cfg(feature = "embedded-fish")]
            "fish" => {
                static FISH: OnceLock<HighlightConfiguration> = OnceLock::new();
                Some(FISH.get_or_init(|| {
                    configure(
                        tree_sitter_fish::language(),
                        "fish",
                        tree_sitter_fish::HIGHLIGHTS_QUERY,
                    )
                }))
            }
            _ => None,
        }
    }

    fn configure(
        language: tree_sitter::Language,
        name: &str,
        query: &str,
    ) -> HighlightConfiguration {
        let mut config = HighlightConfiguration::new(language, name, query, "", "")
            .expect("shipped highlight query compiles");
        let names: Vec<&str> = CAPTURES.iter().map(|(n, _)| *n).collect();
        config.configure(&names);
        config
    }

    /// `text`'s spans in `lang`, covering all of it.
    pub fn spans(lang: &str, text: &str) -> Option<Vec<(Range<usize>, Kind)>> {
        let config = config(lang)?;

        HIGHLIGHTER.with_borrow_mut(|highlighter| {
            let events = highlighter
                .highlight(config, text.as_bytes(), None, None, |_| None)
                .ok()?;

            let mut stack: Vec<Kind> = Vec::new();
            let mut out = Vec::new();
            for event in events {
                match event.ok()? {
                    HighlightEvent::HighlightStart(h) => stack.push(CAPTURES[h.0].1),
                    HighlightEvent::HighlightEnd => {
                        stack.pop();
                    }
                    HighlightEvent::Source { start, end } => {
                        let kind = stack.last().copied().unwrap_or(Kind::Plain);
                        out.push((start..end, kind));
                    }
                }
            }
            Some(out)
        })
    }
}

#[cfg(not(feature = "highlight"))]
mod grammar {
    use std::ops::Range;

    use super::Kind;

    pub fn spans(_lang: &str, _text: &str) -> Option<Vec<(Range<usize>, Kind)>> {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::embedded::decode::decode;

    fn region(src: &str, lang: &str) -> Region {
        let root = rnix::Root::parse(src).tree();
        let s = rowan::ast::AstNode::syntax(&root)
            .descendants()
            .find_map(<rnix::ast::Str as rowan::ast::AstNode>::cast)
            .unwrap();
        Region {
            lang: lang.into(),
            range: rowan::ast::AstNode::syntax(&s).text_range(),
            decoded: decode(&s),
        }
    }

    /// The source text of each span not shown plainly, with its kind.
    #[cfg(feature = "highlight")]
    fn shown(src: &str, lang: &str) -> Vec<(String, Kind)> {
        highlight(&region(src, lang))
            .unwrap()
            .into_iter()
            .filter(|(r, k)| *k != Kind::Plain && !src[*r].trim().is_empty())
            .map(|(r, k)| (src[r].to_owned(), k))
            .collect()
    }

    #[cfg(feature = "embedded-bash")]
    #[test]
    fn bash_spans_map_to_source() {
        let src = "''\n  # build\n  make -j ''${N} ${x}\n''";
        assert_eq!(
            shown(src, "bash"),
            [
                ("# build".to_owned(), Kind::Comment),
                ("make".to_owned(), Kind::Function),
                ("-j".to_owned(), Kind::Variable),
                // `''$` is the `$` of `${N}`, an expansion (no capture).
                ("N".to_owned(), Kind::Property),
            ]
        );
    }

    #[cfg(feature = "embedded-bash")]
    #[test]
    fn spans_skip_holes_and_cover_parts() {
        let src = "''\n  echo ${x} done\n''";
        let r = region(src, "bash");
        let spans = highlight(&r).unwrap();
        let hole = r.decoded.holes().next().unwrap();
        assert!(spans
            .iter()
            .all(|(s, _)| s.intersect(hole).is_none_or(|i| i.is_empty())));

        let covered: usize = spans.iter().map(|(s, _)| usize::from(s.len())).sum();
        let parts: usize = r.decoded.parts().map(|p| usize::from(p.range.len())).sum();
        assert_eq!(covered, parts);
    }

    #[cfg(feature = "embedded-lua")]
    #[test]
    fn lua_spans() {
        let src = "''\n  -- set\n  vim.o.number = true\n''";
        let shown = shown(src, "lua");
        assert!(
            shown.contains(&("-- set".to_owned(), Kind::Comment)),
            "{shown:?}"
        );
        assert!(
            shown.contains(&("true".to_owned(), Kind::Keyword)),
            "{shown:?}"
        );
    }

    #[cfg(feature = "embedded-fish")]
    #[test]
    fn fish_spans() {
        let src = "''\n  # editor\n  set -gx EDITOR nvim\n''";
        let shown = shown(src, "fish");
        assert!(
            shown.contains(&("# editor".to_owned(), Kind::Comment)),
            "{shown:?}"
        );
        assert!(
            shown.contains(&("set".to_owned(), Kind::Function)),
            "{shown:?}"
        );
    }

    #[test]
    fn unknown_language_has_no_spans() {
        assert_eq!(highlight(&region("''x''", "cobol")), None);
    }
}
