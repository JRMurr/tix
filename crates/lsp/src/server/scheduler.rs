// ==============================================================================
// Worker pool and panic guard for request handlers and diagnostics
// ==============================================================================
//
// Two lanes: `Latency` jobs (hover, completion, ...) and `Normal` jobs
// (diagnostics, references, ...). One worker serves only the latency lane,
// so interactive requests never queue behind a slow check; the others take
// latency jobs first, then normal ones. Workers get big stacks for deep
// import chains and recursive inference.

use std::panic::{catch_unwind, AssertUnwindSafe};

use crossbeam_channel::{select, unbounded, Receiver, Sender};

type Job = Box<dyn FnOnce() + Send>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lane {
    Latency,
    Normal,
}

pub struct Pool {
    latency: Sender<Job>,
    normal: Sender<Job>,
}

impl Pool {
    /// `normal_workers` threads serve both lanes, plus one latency-only thread.
    pub fn new(normal_workers: usize) -> Self {
        let (latency, latency_rx) = unbounded::<Job>();
        let (normal, normal_rx) = unbounded::<Job>();

        spawn_worker("tix-latency".into(), latency_rx.clone(), None);
        for i in 0..normal_workers.max(1) {
            spawn_worker(
                format!("tix-worker-{i}"),
                latency_rx.clone(),
                Some(normal_rx.clone()),
            );
        }

        Self { latency, normal }
    }

    pub fn spawn(&self, lane: Lane, job: impl FnOnce() + Send + 'static) {
        let queue = match lane {
            Lane::Latency => &self.latency,
            Lane::Normal => &self.normal,
        };
        // Workers only exit once the pool is dropped.
        queue.send(Box::new(job)).expect("worker pool is alive");
    }

    pub fn background(&self) -> Background {
        Background(Spawner::Pool(self.normal.clone()))
    }
}

/// Queues work from a handler onto the normal lane.
#[derive(Clone)]
pub struct Background(Spawner);

#[derive(Clone)]
enum Spawner {
    Pool(Sender<Job>),
    /// Runs jobs on the caller's thread, for deterministic handler tests.
    #[cfg(test)]
    Inline,
}

impl Background {
    #[cfg(test)]
    pub fn inline() -> Self {
        Background(Spawner::Inline)
    }

    /// Cancellation ends `job` quietly; a panic is logged.
    pub fn spawn(&self, job: impl FnOnce() + Send + 'static) {
        let job = move || {
            if let Err(Failure::Panicked(message)) = guarded(job) {
                log::error!("background job panicked: {message}");
            }
        };
        match &self.0 {
            // Workers only exit once the pool is dropped.
            Spawner::Pool(queue) => queue.send(Box::new(job)).expect("worker pool is alive"),
            #[cfg(test)]
            Spawner::Inline => job(),
        }
    }
}

fn spawn_worker(name: String, latency: Receiver<Job>, normal: Option<Receiver<Job>>) {
    std::thread::Builder::new()
        .name(name)
        .stack_size(lang_ty::stack::WORKER_STACK_SIZE)
        .spawn(move || worker_loop(latency, normal))
        .expect("spawn worker thread");
}

fn worker_loop(latency: Receiver<Job>, normal: Option<Receiver<Job>>) {
    loop {
        if let Ok(job) = latency.try_recv() {
            job();
            continue;
        }

        let next = match &normal {
            Some(normal) => select! {
                recv(latency) -> job => job,
                recv(normal) -> job => job,
            },
            None => latency.recv(),
        };

        // Disconnected: the pool was dropped.
        let Ok(job) = next else {
            return;
        };
        job();
    }
}

/// Why a guarded job produced no value.
#[derive(Debug)]
pub enum Failure {
    /// A database write cancelled the job's snapshot.
    Cancelled,
    Panicked(String),
}

/// Run `f`, turning salsa cancellation and panics into a [`Failure`].
pub fn guarded<T>(f: impl FnOnce() -> T) -> Result<T, Failure> {
    let payload = match catch_unwind(AssertUnwindSafe(f)) {
        Ok(value) => return Ok(value),
        Err(payload) => payload,
    };

    if payload.is::<salsa::Cancelled>() {
        return Err(Failure::Cancelled);
    }

    let message = payload
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "non-string panic payload".to_string());
    Err(Failure::Panicked(message))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    const RECV_TIMEOUT: Duration = Duration::from_secs(5);

    #[test]
    fn guarded_passes_value_through() {
        assert!(matches!(guarded(|| 42), Ok(42)));
    }

    #[test]
    fn guarded_reports_cancellation() {
        let result =
            guarded(|| std::panic::resume_unwind(Box::new(salsa::Cancelled::PendingWrite)));
        assert!(matches!(result, Err(Failure::Cancelled)), "{result:?}");
    }

    #[test]
    fn guarded_reports_panic_message() {
        let result: Result<(), _> = guarded(|| panic!("handler bug {}", 7));
        match result {
            Err(Failure::Panicked(msg)) => assert_eq!(msg, "handler bug 7"),
            other => panic!("expected Panicked, got {other:?}"),
        }
    }

    #[test]
    fn latency_lane_runs_while_normal_workers_are_busy() {
        let pool = Pool::new(1);
        let (block_tx, block_rx) = unbounded::<()>();
        let (done_tx, done_rx) = unbounded::<Lane>();

        // Occupy the only normal worker.
        pool.spawn(Lane::Normal, move || {
            let _ = block_rx.recv();
        });
        let tx = done_tx.clone();
        pool.spawn(Lane::Latency, move || tx.send(Lane::Latency).unwrap());

        assert_eq!(done_rx.recv_timeout(RECV_TIMEOUT), Ok(Lane::Latency));
        drop(block_tx);
    }

    /// A panicking or cancelled background job leaves its worker serving.
    #[test]
    fn background_job_failure_keeps_worker() {
        let pool = Pool::new(1);
        let background = pool.background();
        let (done_tx, done_rx) = unbounded::<()>();

        background.spawn(|| panic!("job bug"));
        background.spawn(|| std::panic::resume_unwind(Box::new(salsa::Cancelled::PendingWrite)));
        background.spawn(move || done_tx.send(()).unwrap());

        assert_eq!(done_rx.recv_timeout(RECV_TIMEOUT), Ok(()));
    }
}
