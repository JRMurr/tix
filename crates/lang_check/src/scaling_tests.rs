// ==============================================================================
// Scaling guard: mapped-type programs must check in roughly linear time
// ==============================================================================
//
// Each scenario from `stress_programs` is checked at size N and 8N. Linear
// work grows ~8x, quadratic ~64x; the bound sits between so machine speed
// and test-runner load don't matter, only the shape of the growth. A
// scenario known to be quadratic is held to quadratic instead, so it can't
// get worse unnoticed.

use std::time::{Duration, Instant};

use crate::aliases::TypeAliasRegistry;
use crate::stress_programs::{Growth, Scenario, SCENARIOS, STUB};
use crate::tests::registry_from_tix;

/// The large run is `SCALE` times the scenario's base size.
const SCALE: usize = 8;
/// Largest allowed `time(SCALE * n) / time(n)`: linear is `SCALE`, quadratic
/// `SCALE²`. Twice the shape leaves room for noise and log factors.
fn max_growth(growth: Growth) -> f64 {
    let scale = SCALE as f64;
    match growth {
        Growth::Linear => 2.0 * scale,
        Growth::Quadratic => 2.0 * scale * scale,
    }
}
/// Runs per size; the fastest counts, to shed scheduling noise.
const RUNS: usize = 3;
/// Below this the large run is too quick for the ratio to mean anything.
const MIN_MEASURABLE: Duration = Duration::from_millis(5);

fn fastest_check(src: &str, registry: &TypeAliasRegistry) -> Duration {
    (0..RUNS)
        .map(|_| {
            let start = Instant::now();
            let result = crate::check_source_with_aliases(src, registry);
            let elapsed = start.elapsed();
            if let Err(err) = result {
                panic!("stress program failed to check: {err:?}\n{src}");
            }
            elapsed
        })
        .min()
        .expect("RUNS > 0")
}

fn growth(scenario: &Scenario, registry: &TypeAliasRegistry) -> (Duration, Duration) {
    let small = fastest_check(&(scenario.build)(scenario.base), registry);
    let large = fastest_check(&(scenario.build)(scenario.base * SCALE), registry);
    (small, large)
}

#[test]
fn mapped_type_programs_scale_linearly() {
    let registry = registry_from_tix(STUB);
    let mut too_slow = Vec::new();

    for scenario in SCENARIOS {
        let (small, large) = growth(scenario, &registry);
        if large < MIN_MEASURABLE {
            continue;
        }

        let ratio = large.as_secs_f64() / small.as_secs_f64().max(f64::EPSILON);
        let limit = max_growth(scenario.growth);
        if ratio > limit {
            too_slow.push(format!(
                "{}: {small:?} -> {large:?} ({ratio:.1}x, limit {limit}x)",
                scenario.name
            ));
        }
    }

    assert!(
        too_slow.is_empty(),
        "growth past the known shape at {}x size:\n{}",
        SCALE,
        too_slow.join("\n")
    );
}
