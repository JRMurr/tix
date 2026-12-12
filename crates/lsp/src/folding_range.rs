// ==============================================================================
// textDocument/foldingRange — collapsible regions from the syntax tree
// ==============================================================================
//
// Attrsets, lists, `let` blocks, lambdas, strings and comments that span
// more than one line. At most one range per start line: the outermost.

use std::collections::HashSet;

use lsp_types::{FoldingRange, FoldingRangeKind};
use rnix::{SyntaxElement, SyntaxKind};
use rowan::ast::AstNode;

use crate::state::FileSnapshot;

pub fn folding_ranges(analysis: &FileSnapshot, root: &rnix::Root) -> Vec<FoldingRange> {
    let mut ranges = Vec::new();
    let mut starts = HashSet::new();

    // Preorder, so an outer construct claims a start line before inner ones.
    for elem in root.syntax().descendants_with_tokens() {
        let Some(kind) = fold_kind(&elem) else {
            continue;
        };

        let range = analysis.syntax.line_index.range(elem.text_range());
        if range.start.line == range.end.line || !starts.insert(range.start.line) {
            continue;
        }

        ranges.push(FoldingRange {
            start_line: range.start.line,
            start_character: Some(range.start.character),
            end_line: range.end.line,
            end_character: Some(range.end.character),
            kind,
            collapsed_text: None,
        });
    }

    ranges
}

/// `Some(kind)` if the element folds.
fn fold_kind(elem: &SyntaxElement) -> Option<Option<FoldingRangeKind>> {
    match elem.kind() {
        SyntaxKind::TOKEN_COMMENT => Some(Some(FoldingRangeKind::Comment)),
        SyntaxKind::NODE_ATTR_SET
        | SyntaxKind::NODE_LIST
        | SyntaxKind::NODE_LET_IN
        | SyntaxKind::NODE_LAMBDA
        | SyntaxKind::NODE_STRING => Some(None),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_util::TestAnalysis;
    use indoc::indoc;
    use lsp_types::FoldingRangeKind;

    /// (start line, end line, kind) per range.
    fn folds(src: &str) -> Vec<(u32, u32, Option<FoldingRangeKind>)> {
        let t = TestAnalysis::new(src);
        folding_ranges(&t.snapshot(), &t.root)
            .into_iter()
            .map(|r| (r.start_line, r.end_line, r.kind))
            .collect()
    }

    #[test]
    fn single_line_constructs_have_no_ranges() {
        assert!(folds("let x = { a = [ 1 ]; }; in y: x /* c */").is_empty());
    }

    #[test]
    fn attrset_and_list() {
        let src = indoc! {"
            {
              a = 1;
              b = [
                2
              ];
            }
        "};
        assert_eq!(folds(src), vec![(0, 5, None), (2, 4, None)]);
    }

    #[test]
    fn let_block() {
        let src = indoc! {"
            let
              x = 1;
            in x
        "};
        assert_eq!(folds(src), vec![(0, 2, None)]);
    }

    #[test]
    fn lambda_with_multi_line_body() {
        let src = indoc! {"
            x:
              x + 1
        "};
        assert_eq!(folds(src), vec![(0, 1, None)]);
    }

    #[test]
    fn curried_lambda_and_body_share_start_line() {
        let src = indoc! {"
            a: b: {
              c = a;
            }
        "};
        assert_eq!(folds(src), vec![(0, 2, None)]);
    }

    #[test]
    fn multi_line_string() {
        let src = indoc! {"
            [ 1
              ''
                text
              ''
            ]
        "};
        assert_eq!(folds(src), vec![(0, 4, None), (1, 3, None)]);
    }

    #[test]
    fn block_comment_is_comment_kind() {
        let src = indoc! {"
            /*
              doc
            */
            1
        "};
        assert_eq!(folds(src), vec![(0, 2, Some(FoldingRangeKind::Comment))]);
    }
}
