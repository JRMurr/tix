// ==============================================================================
// Budget — when one file's inference gives up
// ==============================================================================
//
// Inference stops early on memory pressure (an RSS limit) or when the caller
// cancels. Once either trips, it stays tripped: constrain() returns Ok(())
// immediately, infer_expr short-circuits to a fresh variable, and extrude
// returns the original type as-is.
//
// One SCC group stops the same way when its work passes the group limit:
// its bindings are abandoned (typed `any`) and the next group starts afresh.
// Work is constrain steps plus set-operation members (`TypeTable::work`):
// deterministic, unlike time.

use crate::{infer::rss_mb, CancelCheck};

#[derive(Debug, Clone)]
pub(crate) struct Budget {
    /// Operation counter for periodic RSS checks. Incremented in
    /// constrain() (the main hotspot for cascading work). Checked every
    /// `RSS_CHECK_INTERVAL` operations to avoid excessive procfs reads.
    op_counter: u64,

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

    /// Work one SCC group may spend.
    group_limit: u64,

    /// Work counted when the current group started; `None` between groups.
    group_start: Option<u64>,

    /// The current group passed `group_limit`.
    abandoned: bool,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            op_counter: 0,
            bailed_out: false,
            rss_limit_mb: None,
            cancel_check: None,
            cancelled: false,
            group_limit: crate::DEFAULT_BINDING_BUDGET,
            group_start: None,
            abandoned: false,
        }
    }
}

impl Budget {
    /// How often (in constrain ops) to check RSS. `/proc/self/statm` is a
    /// procfs read so we don't want to do it on every constrain call.
    pub(crate) const RSS_CHECK_INTERVAL: u64 = 4096;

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

    pub(crate) fn ops(&self) -> u64 {
        self.op_counter
    }

    pub(crate) fn set_group_limit(&mut self, limit: u64) {
        self.group_limit = limit;
    }

    /// Whether inference short-circuits: bailed out, or the current group
    /// is abandoned. O(1); doesn't poll.
    pub(crate) fn stopped(&self) -> bool {
        self.bailed_out || self.abandoned
    }

    /// Like `stopped`, but polls cancellation and the RSS limit.
    pub(crate) fn halted(&mut self) -> bool {
        self.abandoned || self.should_bail()
    }

    /// Start counting a group's work; `work` is `TypeTable::work`.
    pub(crate) fn begin_group(&mut self, work: u64) {
        self.group_start = Some(self.op_counter + work);
        self.abandoned = false;
    }

    /// Stop counting. Whether the group was abandoned.
    pub(crate) fn end_group(&mut self) -> bool {
        self.group_start = None;
        std::mem::take(&mut self.abandoned)
    }

    /// Count one constrain operation; every `RSS_CHECK_INTERVAL`th polls the
    /// limits, and the group limit is checked against `work`
    /// (`TypeTable::work`). Whether the budget tripped.
    pub(crate) fn tick(&mut self, work: u64) -> bool {
        self.op_counter += 1;
        if let Some(start) = self.group_start {
            if self.op_counter + work - start > self.group_limit {
                self.abandoned = true;
                return true;
            }
        }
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

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::sync::Arc;

    use crate::aliases::TypeAliasRegistry;
    use crate::diagnostic::TixDiagnosticKind;
    use crate::{CheckBuilder, CheckResult, InferenceLimits};

    /// Records in `heavy`: its work grows with them, `light`'s doesn't.
    const RECORDS: usize = 200;

    /// Above `light` and `use`, below `heavy`.
    const LOW_BUDGET: u64 = 150;

    /// `heavy` lacks field `b`: `use` is a missing-field error unless
    /// `heavy` is abandoned.
    fn program() -> String {
        let records: String = (0..RECORDS).map(|i| format!(" {{ a = {i}; }}")).collect();
        format!(
            "let\n  light = 1;\n  heavy = [{records} ];\n  \
             use = (builtins.head heavy).b + light;\nin {{ inherit light heavy use; }}"
        )
    }

    fn check(src: &str, binding_budget: u64) -> CheckResult {
        let limits = InferenceLimits {
            binding_budget,
            ..Default::default()
        };
        CheckBuilder::from_source(
            src,
            Arc::new(TypeAliasRegistry::default()),
            HashMap::default(),
            Arc::default(),
        )
        .limits(limits)
        .run()
    }

    fn abandoned(result: &CheckResult) -> Vec<String> {
        result
            .diagnostics
            .iter()
            .filter_map(|d| match &d.kind {
                TixDiagnosticKind::BudgetExceeded { names } => Some(names.join(",")),
                _ => None,
            })
            .collect()
    }

    fn codes(result: &CheckResult) -> Vec<&'static str> {
        result.diagnostics.iter().map(|d| d.kind.code()).collect()
    }

    fn binding(result: &CheckResult, src: &str, name: &str) -> String {
        let module = lang_ast::run_syntax_pipeline(src).module;
        let (id, _) = module
            .names()
            .find(|(_, n)| n.text == name)
            .expect("binding exists");
        let inference = result.inference.as_ref().expect("inferred");
        let ty = inference.ty_for_name(id).expect("typed");
        inference.arena.display(ty).to_string()
    }

    #[test]
    fn over_budget_binding_is_any() {
        let src = program();
        let result = check(&src, LOW_BUDGET);

        assert_eq!(abandoned(&result), ["heavy"]);
        assert_eq!(codes(&result), ["E027"]);
        assert_eq!(binding(&result, &src, "heavy"), "a");
        assert_eq!(binding(&result, &src, "light"), "int");
    }

    #[test]
    fn default_budget_infers_everything() {
        let src = program();
        let result = check(&src, crate::DEFAULT_BINDING_BUDGET);

        assert!(abandoned(&result).is_empty());
        assert_eq!(codes(&result), ["E002"]);
    }

    /// Mutually recursive bindings are abandoned together.
    #[test]
    fn group_is_abandoned_together() {
        let records: String = (0..RECORDS).map(|i| format!(" {{ a = {i}; }}")).collect();
        let src = format!("rec {{ f = [ g{records} ]; g = [ f ]; }}");
        let result = check(&src, LOW_BUDGET);

        let mut names: Vec<_> = abandoned(&result)
            .iter()
            .flat_map(|n| n.split(',').map(str::to_owned).collect::<Vec<_>>())
            .collect();
        names.sort();
        assert_eq!(names, ["f", "g"]);
        assert_eq!(abandoned(&result).len(), 1, "one diagnostic per group");
    }

    #[test]
    fn small_program_fits_low_budget() {
        let src = "let light = 1; f = x: x + light; in f 2";
        let result = check(src, LOW_BUDGET);

        assert!(result.diagnostics.is_empty(), "{:?}", codes(&result));
    }
}
