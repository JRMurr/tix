use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use rnix::{
    ast::{self, AstToken},
    match_ast, NodeOrToken, Root, SyntaxNode, WalkEvent,
};
use rowan::ast::AstNode;

use std::sync::Arc;

use comment_parser::{parse_doc, DocAnnotations, ParsedTy};
use rnix::{TextRange, TextSize};
use smol_str::SmolStr;

use crate::cancel::Poller;
use crate::imports::{AnnotationAnchor, ImportSite};
use crate::{AstPtr, DocComment, DocComments, LowerDiagnostic};

/// A doc comment's text and its byte offset in the source.
fn doc_text(comment: &rnix::ast::Comment) -> Option<(DocComment, TextSize)> {
    let full = comment.syntax().text();
    let start = comment.syntax().text_range().start();
    let inner = comment.text();
    let inner_offset = inner.as_ptr() as usize - full.as_ptr() as usize;

    // Block doc-comment: /** type: name :: Type */
    if full.starts_with("/**") {
        let doc = inner.strip_prefix('*')?;
        return Some((doc.into(), start + TextSize::from(inner_offset as u32 + 1)));
    }

    // Line comment with a type annotation (`# type: pkgs :: Pkgs`) or an
    // inline alias (`# type Foo = ...;`). The text keeps its leading space.
    let trimmed = inner.trim_start();
    if trimmed.starts_with(TYPE_TRIGGER) || comment_parser::is_inline_alias(trimmed) {
        return Some((inner.into(), start + TextSize::from(inner_offset as u32)));
    }
    None
}

const TYPE_TRIGGER: &str = "type:";

/// Doc comments attached to one node.
#[derive(Default, Debug, Clone)]
pub(crate) struct NodeDocs {
    pub texts: DocComments,
    /// Parsed annotations of the texts that have any.
    pub annotations: Vec<Arc<DocAnnotations>>,
}

impl NodeDocs {
    /// The type declared for `name`.
    pub fn decl_for(&self, name: &str) -> Option<&ParsedTy> {
        self.annotations
            .iter()
            .flat_map(|a| &a.decls)
            .find(|decl| decl.identifier == name)
            .map(|decl| &decl.type_expr)
    }

    pub fn context(&self) -> Option<&SmolStr> {
        self.annotations.iter().find_map(|a| a.context.as_ref())
    }

    /// Files the declarations refer to.
    pub fn type_imports(&self, anchor: AnnotationAnchor, out: &mut Vec<ImportSite>) {
        for decl in self.annotations.iter().flat_map(|a| &a.decls) {
            crate::imports::type_imports(&decl.type_expr, anchor, out);
        }
    }
}

#[derive(Default, Debug)]
pub struct DocCommentCtx {
    /// For each node's pointer, store *all* doc comments that were associated with it.
    /// Sometimes people gather multiple lines of doc comments, or just a single.
    docs_for_node: HashMap<AstPtr, NodeDocs>,

    /// Inline type aliases of every doc comment, in source order.
    pub(crate) aliases: Vec<(SmolStr, ParsedTy)>,

    /// Malformed annotations.
    pub(crate) diagnostics: Vec<LowerDiagnostic>,
}

impl DocCommentCtx {
    pub(crate) fn get_docs(&self, ptr: &AstPtr) -> Option<&NodeDocs> {
        self.docs_for_node.get(ptr)
    }

    pub(crate) fn get_docs_for_syntax(&self, node: &SyntaxNode) -> Option<&NodeDocs> {
        self.get_docs(&AstPtr::new(node))
    }

    /// Parse one doc comment; keep what it declares.
    fn parse(
        &mut self,
        text: DocComment,
        offset: TextSize,
    ) -> (DocComment, Option<Arc<DocAnnotations>>) {
        let mut parsed = parse_doc(&text);
        if parsed.is_empty() {
            return (text, None);
        }

        for error in parsed.errors.drain(..) {
            let (start, end) = error.span;
            let range = TextRange::new(
                offset + TextSize::from(start as u32),
                offset + TextSize::from(end as u32),
            );
            self.diagnostics.push(LowerDiagnostic::AnnotationError {
                name: error.name,
                message: error.message,
                range,
            });
        }
        self.aliases.append(&mut parsed.aliases);
        (text, Some(Arc::new(parsed)))
    }
}

/// First pass: walk all tokens in the file, and figure out which doc comments
/// should be attached to which node. Every doc comment is parsed here, once.
pub(crate) fn gather_doc_comments(root: &Root, poller: &mut Poller) -> DocCommentCtx {
    let mut out = DocCommentCtx::default();

    let mut pending = NodeDocs::default();
    for event in root.syntax().preorder_with_tokens() {
        if poller.tick() {
            break;
        }

        match event {
            WalkEvent::Enter(NodeOrToken::Token(ref token)) => {
                match_ast! { match token {
                        ast::Comment(it) => {
                            if let Some((text, offset)) = doc_text(&it) {
                                let (text, parsed) = out.parse(text, offset);
                                pending.texts.push(text);
                                pending.annotations.extend(parsed);
                            }
                        },
                        _ => {}
                    }
                }
            }
            WalkEvent::Enter(NodeOrToken::Node(node)) => {
                if pending.texts.is_empty() {
                    continue;
                }

                let ptr = match_ast! {
                    match node {
                        ast::Expr(e) => Some(AstPtr::new(e.syntax())),
                        ast::AttrpathValue(e) => Some(AstPtr::new(e.syntax())),
                        ast::PatEntry(e) => Some(AstPtr::new(e.syntax())),
                        // TODO: probably should handle inherit here as well
                        _ => None,
                    }
                };

                if let Some(ptr) = ptr {
                    let docs = out.docs_for_node.entry(ptr).or_default();
                    docs.texts.append(&mut pending.texts);
                    docs.annotations.append(&mut pending.annotations);
                }
            }
            WalkEvent::Leave(_) => {}
        }
    }

    out
}

// ==============================================================================
// Suppression Directives
// ==============================================================================
//
// `# tix-nocheck` — suppress all diagnostics for the entire file.
// `# tix-ignore`  — suppress diagnostics on the next line.

/// Convert a byte offset to a 0-indexed line number.
pub fn line_of_offset(source: &str, byte_offset: usize) -> u32 {
    source[..byte_offset.min(source.len())]
        .bytes()
        .filter(|&b| b == b'\n')
        .count() as u32
}

/// Returns `true` if the file contains a `# tix-nocheck` comment anywhere.
pub(crate) fn has_nocheck_directive(root: &Root, poller: &mut Poller) -> bool {
    for event in root.syntax().preorder_with_tokens() {
        if poller.tick() {
            break;
        }

        if let WalkEvent::Enter(NodeOrToken::Token(ref token)) = event {
            match_ast! { match token {
                ast::Comment(it) => {
                    let trimmed = it.text().trim();
                    if trimmed == "tix-nocheck" {
                        return true;
                    }
                },
                _ => {}
            }}
        }
    }
    false
}

/// Leading lines searched for the `@generated` marker.
const GENERATED_SCAN_LINES: usize = 5;

const GENERATED_MARKER: &str = "@generated";

/// Whether a `#` comment among the first lines, before any code, carries
/// the `@generated` marker (`# This file was @generated by crate2nix`).
pub(crate) fn has_generated_marker(source: &str) -> bool {
    for line in source.lines().take(GENERATED_SCAN_LINES) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let Some(comment) = line.strip_prefix('#') else {
            return false;
        };
        let marked = comment.match_indices(GENERATED_MARKER).any(|(at, _)| {
            let next = comment[at + GENERATED_MARKER.len()..].chars().next();
            next.is_none_or(|c| !c.is_alphanumeric())
        });
        if marked {
            return true;
        }
    }
    false
}

/// Collect 0-indexed line numbers whose diagnostics should be suppressed.
///
/// For each `# tix-ignore` comment on line N, the *next* line (N+1) is added
/// to the returned set.
pub(crate) fn gather_ignore_lines(root: &Root, source: &str, poller: &mut Poller) -> HashSet<u32> {
    let mut ignored = HashSet::default();
    for event in root.syntax().preorder_with_tokens() {
        if poller.tick() {
            break;
        }

        if let WalkEvent::Enter(NodeOrToken::Token(ref token)) = event {
            match_ast! { match token {
                ast::Comment(it) => {
                    let trimmed = it.text().trim();
                    if trimmed == "tix-ignore" {
                        let offset: usize = it.syntax().text_range().start().into();
                        let line = line_of_offset(source, offset);
                        ignored.insert(line + 1);
                    }
                },
                _ => {}
            }}
        }
    }
    ignored
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(src: &str) -> Root {
        rnix::Root::parse(src).tree()
    }

    // =========================================================================
    // @generated

    #[test]
    fn generated_marker_in_header() {
        let src = "\n# This file was @generated by crate2nix 0.15.0 with the command:\n{ }: 1";
        assert!(has_generated_marker(src));
    }

    #[test]
    fn generated_marker_ignores_code_and_strings() {
        assert!(!has_generated_marker("{ x = \"@generated\"; }"));
        assert!(!has_generated_marker("1\n# @generated\n"));
        assert!(!has_generated_marker("# @generatedness\n1"));
    }

    #[test]
    fn generated_marker_only_in_leading_lines() {
        let late = format!("{}# @generated\n1", "#\n".repeat(GENERATED_SCAN_LINES));
        assert!(!has_generated_marker(&late));
    }

    // tix-nocheck
    // =========================================================================

    #[test]
    fn nocheck_detected_at_top() {
        let root = parse("# tix-nocheck\n42");
        assert!(has_nocheck_directive(&root, &mut Poller::default()));
    }

    #[test]
    fn nocheck_detected_in_middle() {
        let root = parse("let x = 1;\n# tix-nocheck\nin x");
        assert!(has_nocheck_directive(&root, &mut Poller::default()));
    }

    #[test]
    fn nocheck_not_present() {
        let root = parse("let x = 1; in x");
        assert!(!has_nocheck_directive(&root, &mut Poller::default()));
    }

    #[test]
    fn nocheck_not_triggered_by_partial_match() {
        // "tix-nocheck-extra" should not match
        let root = parse("# tix-nocheck-extra\n42");
        assert!(!has_nocheck_directive(&root, &mut Poller::default()));
    }

    #[test]
    fn nocheck_with_extra_whitespace() {
        let root = parse("#   tix-nocheck  \n42");
        assert!(has_nocheck_directive(&root, &mut Poller::default()));
    }

    // =========================================================================
    // tix-ignore
    // =========================================================================

    #[test]
    fn ignore_collects_next_line() {
        let src = "# tix-ignore\n1 + \"a\"\n";
        let root = parse(src);
        let lines = gather_ignore_lines(&root, src, &mut Poller::default());
        assert_eq!(lines, HashSet::from_iter([1]));
    }

    #[test]
    fn ignore_multiple_lines() {
        let src = "# tix-ignore\nfoo\nbar\n# tix-ignore\nbaz\n";
        let root = parse(src);
        let lines = gather_ignore_lines(&root, src, &mut Poller::default());
        assert_eq!(lines, HashSet::from_iter([1, 4]));
    }

    #[test]
    fn ignore_empty_when_no_directives() {
        let src = "let x = 1; in x";
        let root = parse(src);
        let lines = gather_ignore_lines(&root, src, &mut Poller::default());
        assert!(lines.is_empty());
    }

    #[test]
    fn ignore_not_triggered_by_partial_match() {
        let src = "# tix-ignore-all\nfoo\n";
        let root = parse(src);
        let lines = gather_ignore_lines(&root, src, &mut Poller::default());
        assert!(lines.is_empty());
    }

    #[test]
    fn ignore_with_extra_whitespace() {
        let src = "#   tix-ignore  \nfoo\n";
        let root = parse(src);
        let lines = gather_ignore_lines(&root, src, &mut Poller::default());
        assert_eq!(lines, HashSet::from_iter([1]));
    }

    // =========================================================================
    // line_of_offset
    // =========================================================================

    #[test]
    fn line_of_offset_first_line() {
        assert_eq!(line_of_offset("hello\nworld", 3), 0);
    }

    #[test]
    fn line_of_offset_second_line() {
        assert_eq!(line_of_offset("hello\nworld", 6), 1);
    }

    #[test]
    fn line_of_offset_at_newline() {
        assert_eq!(line_of_offset("hello\nworld", 5), 0);
    }
}
