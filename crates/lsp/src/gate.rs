// ==============================================================================
// Test gate: hold work in progress until a test releases it
// ==============================================================================
//
// Lets e2e tests of cancellation and freshness pin the server in a known
// state instead of racing a slow fixture against sleeps. With a gate
// installed (`server::run_gated`), inference of any file whose text
// contains `HOLD_MARKER` blocks at its start, still polling salsa
// cancellation so an edit unwinds it. `tix.debug.hold` blocks a feature
// phase the same way.

use std::time::{Duration, Instant};

use parking_lot::{Condvar, Mutex};

/// Inference of a file containing this text is held by an installed gate.
pub const HOLD_MARKER: &str = "# tix:hold";

/// A file containing this text is held at `phase`'s first cancel poll.
pub const fn poll_marker(phase: crate::db::CancelPhase) -> &'static str {
    match phase {
        crate::db::CancelPhase::Lowering => "# tix:gate-lowering",
        crate::db::CancelPhase::Inference => "# tix:gate-inference",
    }
}

/// Interval at which a held thread polls for cancellation.
const POLL_INTERVAL: Duration = Duration::from_millis(5);

#[derive(Default)]
pub struct Gate {
    state: Mutex<State>,
    changed: Condvar,
}

#[derive(Default)]
struct State {
    /// Holds entered so far, released or not.
    held: usize,
    released: bool,
}

impl Gate {
    /// Blocks until [`Self::release`], calling `poll` (which may unwind)
    /// every `POLL_INTERVAL`.
    pub fn hold(&self, poll: impl Fn()) {
        self.state.lock().held += 1;
        self.changed.notify_all();

        loop {
            poll();
            let mut state = self.state.lock();
            if state.released {
                return;
            }
            self.changed.wait_for(&mut state, POLL_INTERVAL);
        }
    }

    /// Lets current and future holds through.
    pub fn release(&self) {
        self.state.lock().released = true;
        self.changed.notify_all();
    }

    /// Waits until `count` holds were entered. `false` on timeout.
    pub fn wait_held(&self, count: usize, timeout: Duration) -> bool {
        let deadline = Instant::now() + timeout;
        let mut state = self.state.lock();
        while state.held < count {
            if self.changed.wait_until(&mut state, deadline).timed_out() {
                return state.held >= count;
            }
        }
        true
    }
}
