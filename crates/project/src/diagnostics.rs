// ==============================================================================
// Diagnostic finalization shared by `tix check`, `tix inspect` and the LSP
// ==============================================================================

use std::path::Path;

use lang_ast::ModuleSourceMap;
use lang_check::diagnostic::{filter_ignored_diagnostics, Severity, TixDiagnostic};
use rustc_hash::FxHashSet;

use crate::config::DiagnosticFilter;

/// Whether hint-severity diagnostics survive: editors show them, the CLI
/// doesn't.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hints {
    Keep,
    Drop,
}

/// A checked file's suppression inputs.
pub struct DiagnosticSite<'a> {
    pub path: &'a Path,
    pub source_map: &'a ModuleSourceMap,
    /// `# tix-nocheck`: drop everything.
    pub nocheck: bool,
    /// 0-indexed lines silenced by `# tix-ignore`.
    pub ignore_lines: &'a FxHashSet<u32>,
}

/// Apply `filter`, `hints`, `# tix-nocheck` and `# tix-ignore` to a file's
/// diagnostics. `line_of` maps a byte offset to its 0-indexed line.
pub fn finalize_diagnostics(
    diags: &mut Vec<TixDiagnostic>,
    site: &DiagnosticSite,
    filter: &DiagnosticFilter,
    hints: Hints,
    line_of: impl Fn(u32) -> u32,
) {
    if site.nocheck {
        diags.clear();
        return;
    }

    filter.apply(site.path, diags);
    if hints == Hints::Drop {
        diags.retain(|d| d.kind.severity() != Severity::Hint);
    }
    filter_ignored_diagnostics(diags, site.ignore_lines, site.source_map, line_of);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_check::aliases::TypeAliasRegistry;
    use std::sync::Arc;

    /// Finalized diagnostic codes of `src`, checked as `/p/f.nix`.
    fn finalized(src: &str, filter: &DiagnosticFilter, hints: Hints) -> Vec<&'static str> {
        let syntax = lang_ast::run_syntax_pipeline(src);
        let mut diags = lang_check::CheckBuilder::from_source(
            src,
            Arc::new(TypeAliasRegistry::default()),
            Default::default(),
            Arc::default(),
        )
        .run()
        .diagnostics;

        let line_index = lang_ast::LineIndex::new(src);
        let site = DiagnosticSite {
            path: Path::new("/p/f.nix"),
            source_map: &syntax.source_map,
            nocheck: syntax.module.nocheck,
            ignore_lines: &syntax.module.ignore_lines,
        };
        finalize_diagnostics(&mut diags, &site, filter, hints, |offset| {
            line_index.line(offset)
        });
        diags.iter().map(|d| d.kind.code()).collect()
    }

    fn no_filter() -> DiagnosticFilter {
        DiagnosticFilter::new(&[], &[])
    }

    const TWO_MISMATCHES: &str = "{\n  x = (1 + 2).foo;\n  y = (3 + 4).bar;\n}\n";

    #[test]
    fn keeps_unsuppressed() {
        assert_eq!(
            finalized(TWO_MISMATCHES, &no_filter(), Hints::Drop).len(),
            2
        );
    }

    #[test]
    fn tix_ignore_drops_next_line() {
        let src = "{\n  # tix-ignore\n  x = (1 + 2).foo;\n  y = (3 + 4).bar;\n}\n";
        assert_eq!(finalized(src, &no_filter(), Hints::Drop).len(), 1);
    }

    #[test]
    fn nocheck_drops_all() {
        let src = format!("# tix-nocheck\n{TWO_MISMATCHES}");
        assert!(finalized(&src, &no_filter(), Hints::Drop).is_empty());
    }

    #[test]
    fn filter_drops_suppressed_codes_and_excluded_files() {
        let codes = finalized(TWO_MISMATCHES, &no_filter(), Hints::Drop);
        let by_code = DiagnosticFilter::new(&[codes[0].to_string()], &[]);
        assert!(finalized(TWO_MISMATCHES, &by_code, Hints::Drop).is_empty());

        let by_file = DiagnosticFilter::new(&[], &["/p/*.nix".to_string()]);
        assert!(finalized(TWO_MISMATCHES, &by_file, Hints::Drop).is_empty());
    }
}
