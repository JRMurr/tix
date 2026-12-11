// ==============================================================================
// Caller-supplied cancellation for inference
// ==============================================================================
//
// Inference polls the hook in `constrain` (every `RSS_CHECK_INTERVAL` ops),
// between SCC groups and bindings, and during canonicalization. A hook may
// return `true` to stop inference cooperatively (result: `Cancelled`) or
// panic to unwind (e.g. salsa's `unwind_if_revision_cancelled`). Inference
// holds no locks across poll points, so unwinding is safe.

use std::sync::Arc;

/// Cancellation hook. Returns `true` when inference should stop.
#[derive(Clone)]
pub struct CancelCheck(Arc<dyn Fn() -> bool + Send + Sync>);

impl CancelCheck {
    pub fn new(f: impl Fn() -> bool + Send + Sync + 'static) -> Self {
        Self(Arc::new(f))
    }

    pub fn is_cancelled(&self) -> bool {
        (self.0)()
    }
}

impl std::fmt::Debug for CancelCheck {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CancelCheck")
    }
}

/// How an inference run ended.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InferOutcome {
    #[default]
    Complete,
    /// Aborted under memory pressure (RSS limit). Partial results are usable.
    BailedOut,
    /// Stopped by the cancel hook. Results are incomplete; callers discard them.
    Cancelled,
}

impl crate::InferenceResult {
    /// Result with no types. Returned for cancelled runs.
    pub(crate) fn empty() -> Self {
        Self {
            arena: Arc::new(lang_ty::TypeArena::new()),
            name_ty_map: la_arena::ArenaMap::default(),
            expr_ty_map: la_arena::ArenaMap::default(),
            file_sig_ty: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    use super::{CancelCheck, InferOutcome};
    use crate::aliases::TypeAliasRegistry;
    use crate::diagnostic::TixDiagnosticKind;
    use crate::{CheckBuilder, CheckResult};

    /// Nesting depth of `slow_fixture`. Each level roughly doubles the work.
    const SLOW_DEPTH: usize = 12;

    /// Polls before the hook fires.
    const POLLS_BEFORE_CANCEL: usize = 3;

    /// Nested let-polymorphic wrappers whose attrset types grow with depth.
    /// Mirrors `slow_fixture` in `lsp/tests/e2e_freshness.rs`.
    fn slow_fixture(depth: usize) -> String {
        let mut src = String::from("let\n  f0 = x: { a = x; b = x; };\n");
        for i in 1..depth {
            let prev = i - 1;
            src.push_str(&format!(
                "  f{i} = x: let y = f{prev} x; in {{ a = y.a; b = y.b; c{i} = y; }} // y;\n"
            ));
        }
        let last = depth - 1;
        src.push_str(&format!("in f{last} 1\n"));
        src
    }

    fn run(src: &str, cancel: Option<CancelCheck>) -> (CheckResult, Duration) {
        let t0 = Instant::now();
        let result = CheckBuilder::from_source(
            src,
            Arc::new(TypeAliasRegistry::default()),
            HashMap::default(),
            Arc::default(),
        )
        .cancel_check(cancel)
        .run();
        (result, t0.elapsed())
    }

    /// Hook that fires on its `n`th poll and counts all polls.
    fn fire_after(n: usize) -> (CancelCheck, Arc<AtomicUsize>) {
        let polls = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&polls);
        let hook = CancelCheck::new(move || counter.fetch_add(1, Ordering::Relaxed) + 1 >= n);
        (hook, polls)
    }

    #[test]
    fn cancel_stops_slow_inference() {
        let src = slow_fixture(SLOW_DEPTH);
        let (full, full_time) = run(&src, None);
        assert_eq!(full.outcome, InferOutcome::Complete);

        let (hook, polls) = fire_after(POLLS_BEFORE_CANCEL);
        let (cancelled, cancel_time) = run(&src, Some(hook));

        assert_eq!(cancelled.outcome, InferOutcome::Cancelled);
        assert!(
            cancel_time * 10 < full_time,
            "cancel took {cancel_time:?}, full run {full_time:?}"
        );
        // The hook must not be polled again once it fired.
        assert_eq!(polls.load(Ordering::Relaxed), POLLS_BEFORE_CANCEL);
    }

    /// `constrain` itself polls the hook, so a single long constraint
    /// cascade (no SCC-group or binding boundaries) can be interrupted.
    #[test]
    fn constrain_polls_cancel() {
        let r = lang_ast::run_syntax_pipeline("1");
        let (hook, polls) = fire_after(1);
        let mut ctx = crate::CheckCtx::new(
            &r.module,
            &r.name_res,
            &r.module_indices.binding_expr,
            Arc::new(TypeAliasRegistry::default()),
            HashMap::default(),
            Arc::default(),
        )
        .with_cancel_check(hook);

        for _ in 0..crate::CheckCtx::RSS_CHECK_INTERVAL {
            let (sub, sup) = (ctx.new_var(), ctx.new_var());
            ctx.constrain(sub, sup).unwrap();
        }

        assert_eq!(polls.load(Ordering::Relaxed), 1);
        assert!(ctx.cancelled);
    }

    #[test]
    fn cancel_emits_no_abort_diag() {
        let r = lang_ast::run_syntax_pipeline(&slow_fixture(4));
        let inputs = crate::InferenceInputs {
            module: Arc::new(r.module),
            module_indices: Arc::new(r.module_indices),
            name_res: Arc::new(r.name_res),
            grouped_defs: Arc::new(r.grouped_defs),
            registry: Arc::new(TypeAliasRegistry::default()),
            import_types: HashMap::default(),
            import_diagnostics: vec![],
            context_args: Arc::default(),
            rss_limit_mb: None,
            cancel_check: Some(CancelCheck::new(|| true)),
            file_path: None,
            imported_type_exports: HashMap::default(),
            typeof_import_types: HashMap::default(),
            file_base_dir: None,
            mode: crate::InferenceMode::Full,
        };
        let result = crate::run_inference(&inputs);

        assert_eq!(result.outcome, InferOutcome::Cancelled);
        let aborted = result
            .diagnostics
            .iter()
            .any(|d| matches!(d.kind, TixDiagnosticKind::InferenceAborted { .. }));
        assert!(!aborted);
    }
}
