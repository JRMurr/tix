// ==============================================================================
// Budget — when one file's inference gives up
// ==============================================================================
//
// Inference stops early on memory pressure (an RSS limit) or when the caller
// cancels. Once either trips, it stays tripped: constrain() returns Ok(())
// immediately, infer_expr short-circuits to a fresh variable, and extrude
// returns the original type as-is.

use crate::{infer::rss_mb, CancelCheck};

#[derive(Debug, Clone, Default)]
pub(crate) struct Budget {
    /// Operation counter for periodic RSS checks. Incremented in
    /// constrain() (the main hotspot for cascading work). Checked every
    /// `RSS_CHECK_INTERVAL` operations to avoid excessive procfs reads.
    op_counter: u32,

    /// Set once the budget trips (RSS limit, cancellation, or forced).
    bailed_out: bool,

    /// Optional RSS limit in MB, so the process degrades gracefully
    /// instead of being OOM-killed.
    rss_limit_mb: Option<f64>,

    /// Caller-supplied cancellation hook, polled alongside the RSS check.
    cancel_check: Option<CancelCheck>,

    /// Set when `cancel_check` fires. Implies `bailed_out`, so every
    /// short-circuit path also applies to cancellation.
    cancelled: bool,
}

impl Budget {
    /// How often (in constrain ops) to check RSS. `/proc/self/statm` is a
    /// procfs read so we don't want to do it on every constrain call.
    pub(crate) const RSS_CHECK_INTERVAL: u32 = 4096;

    pub(crate) fn set_rss_limit(&mut self, limit_mb: f64) {
        self.rss_limit_mb = Some(limit_mb);
    }

    pub(crate) fn set_cancel_check(&mut self, check: CancelCheck) {
        self.cancel_check = Some(check);
    }

    pub(crate) fn cancel_check(&self) -> Option<&CancelCheck> {
        self.cancel_check.as_ref()
    }

    /// Whether the budget has tripped. O(1); doesn't poll.
    pub(crate) fn bailed_out(&self) -> bool {
        self.bailed_out
    }

    pub(crate) fn cancelled(&self) -> bool {
        self.cancelled
    }

    /// Trip the budget without a limit being hit.
    pub(crate) fn force_bail(&mut self) {
        self.bailed_out = true;
    }

    pub(crate) fn ops(&self) -> u32 {
        self.op_counter
    }

    /// Count one constrain operation; every `RSS_CHECK_INTERVAL`th polls the
    /// limits. Whether the budget tripped at this poll.
    pub(crate) fn tick(&mut self) -> bool {
        self.op_counter = self.op_counter.wrapping_add(1);
        self.op_counter.is_multiple_of(Self::RSS_CHECK_INTERVAL) && self.should_bail()
    }

    /// Poll cancellation, and the RSS limit at check intervals. Caches a
    /// positive result, so later checks are O(1).
    pub(crate) fn should_bail(&mut self) -> bool {
        if self.bailed_out {
            return true;
        }
        if self
            .cancel_check
            .as_ref()
            .is_some_and(CancelCheck::is_cancelled)
        {
            log::info!("inference cancelled");
            self.cancelled = true;
            self.bailed_out = true;
            return true;
        }
        if let Some(limit) = self.rss_limit_mb {
            if self.op_counter.is_multiple_of(Self::RSS_CHECK_INTERVAL) {
                let rss = rss_mb();
                if rss > limit {
                    log::warn!(
                        "RSS limit exceeded during inference: {:.0}MB > {:.0}MB limit, bailing out",
                        rss,
                        limit,
                    );
                    self.bailed_out = true;
                    return true;
                }
            }
        }
        false
    }

    /// Trip the budget if RSS is over the limit now, whatever the op count.
    /// Canonicalization can easily double RSS (it creates OutputTy for every
    /// expression), so it is checked before it starts.
    pub(crate) fn check_rss_before_canonicalization(&mut self) {
        if self.bailed_out {
            return;
        }
        let Some(limit) = self.rss_limit_mb else {
            return;
        };
        let rss = rss_mb();
        if rss > limit {
            log::warn!(
                "memory pressure before canonicalization: {:.0}MB RSS > {:.0}MB limit, \
                 skipping expr canonicalization",
                rss,
                limit,
            );
            self.bailed_out = true;
        }
    }
}
