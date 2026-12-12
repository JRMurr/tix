mod common;

use common::LspTestHarness;
use indoc::indoc;
use lsp_types::FoldingRangeKind;

/// Multi-line attrsets and block comments fold; one-line constructs don't.
#[tokio::test]
async fn folds_multi_line_constructs() {
    let mut h = LspTestHarness::new(&[(
        "test.nix",
        indoc! {"
            /*
              doc
            */
            {
              a = [ 1 ];
            }
        "},
    )])
    .await;

    h.open_and_wait("test.nix").await;

    let ranges = h
        .folding_ranges("test.nix")
        .await
        .expect("folding_ranges should return results");

    let folds: Vec<_> = ranges
        .into_iter()
        .map(|r| (r.start_line, r.end_line, r.kind))
        .collect();
    assert_eq!(
        folds,
        vec![(0, 2, Some(FoldingRangeKind::Comment)), (3, 5, None)]
    );

    h.shutdown().await;
}
