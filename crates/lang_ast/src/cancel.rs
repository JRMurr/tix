// ==============================================================================
// Caller-supplied cancellation
// ==============================================================================
//
// The syntax pipeline and inference poll a hook. A hook may return `true` to
// stop cooperatively or panic to unwind (e.g. salsa's
// `unwind_if_revision_cancelled`). Neither holds locks across poll points,
// so unwinding is safe.
//
// The syntax pipeline polls in its comment walks, per lowered expression,
// and between phases. rnix's parse can't be interrupted.

use std::sync::Arc;

/// Cancellation hook. Returns `true` when work should stop.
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

/// The syntax pipeline was stopped by its cancel hook.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cancelled;

/// Units of work (tokens, expressions) between polls of the hook.
const POLL_INTERVAL: u32 = 1024;

/// Polls an optional hook every `POLL_INTERVAL` ticks. Once it fired, every
/// tick reports cancellation without polling again.
#[derive(Default)]
pub(crate) struct Poller {
    hook: Option<CancelCheck>,
    ticks: u32,
    fired: bool,
}

impl Poller {
    pub(crate) fn new(hook: CancelCheck) -> Self {
        Self {
            hook: Some(hook),
            ..Self::default()
        }
    }

    /// Counts one unit of work. `true` once cancelled.
    pub(crate) fn tick(&mut self) -> bool {
        self.ticks = self.ticks.wrapping_add(1);
        if self.ticks.is_multiple_of(POLL_INTERVAL) {
            return self.poll();
        }
        self.fired
    }

    /// Polls now, at a phase boundary. `true` once cancelled.
    pub(crate) fn poll(&mut self) -> bool {
        if self.fired {
            return true;
        }
        self.fired = self.hook.as_ref().is_some_and(CancelCheck::is_cancelled);
        self.fired
    }

    /// [`Self::poll`] as a `Result`, for `?` between phases.
    pub(crate) fn check(&mut self) -> Result<(), Cancelled> {
        match self.poll() {
            true => Err(Cancelled),
            false => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::{Duration, Instant};

    use super::*;
    use crate::{run_syntax_pipeline_on, try_syntax_pipeline_on, SyntaxResult};

    /// Elements of the large generated list. Lowering it takes well over
    /// `POLL_INTERVAL` expressions.
    const LIST_LEN: usize = 20_000;

    /// Comment lines in the comment-only fixture.
    const COMMENT_LINES: usize = 20_000;

    /// Hook that fires on its `n`th poll and counts all polls.
    fn fire_after(n: usize) -> (CancelCheck, Arc<AtomicUsize>) {
        let polls = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&polls);
        let hook = CancelCheck::new(move || counter.fetch_add(1, Ordering::Relaxed) + 1 >= n);
        (hook, polls)
    }

    fn big_list() -> String {
        let items = "{ a = 1; b = x: x; } ".repeat(LIST_LEN);
        format!("[ {items}]")
    }

    fn timed(src: &str, hook: Option<CancelCheck>) -> (Result<SyntaxResult, Cancelled>, Duration) {
        let root = rnix::Root::parse(src).tree();
        let t0 = Instant::now();
        let result = match hook {
            Some(hook) => try_syntax_pipeline_on(root, hook),
            None => Ok(run_syntax_pipeline_on(root)),
        };
        (result, t0.elapsed())
    }

    #[test]
    fn hook_stops_lowering() {
        let src = big_list();
        let (full, full_time) = timed(&src, None);
        assert!(full.is_ok());

        let (hook, polls) = fire_after(2);
        let (cancelled, cancel_time) = timed(&src, Some(hook));

        assert_eq!(cancelled.err(), Some(Cancelled));
        // Not polled again once it fired.
        assert_eq!(polls.load(Ordering::Relaxed), 2);
        assert!(
            cancel_time * 4 < full_time,
            "cancel took {cancel_time:?}, full run {full_time:?}"
        );
    }

    /// The comment walks poll too, so a comment-heavy file with little to
    /// lower can be cancelled.
    #[test]
    fn comment_walks_poll() {
        let src = format!("{}1", "# note\n".repeat(COMMENT_LINES));
        let (hook, polls) = fire_after(usize::MAX);

        let (result, _) = timed(&src, Some(hook));

        assert!(result.is_ok());
        let walked = polls.load(Ordering::Relaxed) * POLL_INTERVAL as usize;
        assert!(walked >= COMMENT_LINES, "{walked} ticks polled");
    }

    #[test]
    fn idle_hook_changes_nothing() {
        let src = big_list();
        let (plain, _) = timed(&src, None);
        let (hooked, _) = timed(&src, Some(CancelCheck::new(|| false)));

        assert_eq!(
            format!("{:?}", plain.unwrap()),
            format!("{:?}", hooked.unwrap())
        );
    }
}
