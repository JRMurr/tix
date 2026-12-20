// ==============================================================================
// Scaling guard: finding and highlighting embedded code must stay linear
// ==============================================================================
//
// Each scenario is measured at size N and 8N on an already inferred file:
// `regions` plus `semantic_tokens`, the work embedded code adds to a request.
// Linear work grows ~8x, quadratic ~64x; the bound sits between, so machine
// speed and load don't matter, only the shape of the growth (as in
// lang_check's `scaling_tests`).

use std::fmt::Write as _;
use std::time::{Duration, Instant};

use indoc::indoc;
use lang_check::aliases::TypeAliasRegistry;

use super::regions;
use crate::config::EmbeddedHighlight;
use crate::semantic_tokens::semantic_tokens;
use crate::state::FileSnapshot;
use crate::test_util::{ContextTestSetup, TestAnalysis};

const STUBS: &str = indoc! {r#"
    type Embedded(lang) = string;
    type Bash = Embedded("bash");
    val writeShellScript :: string -> Bash -> int;
    val mkDerivation :: { name: string, buildPhase?: Bash, ... } -> int;
"#};

const MODULE_STUBS: &str = indoc! {r#"
    type Embedded(lang) = string;
    type Bash = Embedded("bash");
    val config :: { systemd: { services: { _: { script: Bash, ... } }, ... }, ... };
    val lib :: { mkIf: bool -> a -> a, ... };
"#};

/// The large run is `SCALE` times the scenario's base size.
const SCALE: usize = 8;
/// Largest allowed `time(SCALE * n) / time(n)`: twice linear.
const MAX_GROWTH: f64 = 2.0 * SCALE as f64;
/// Runs per size; the fastest counts, to shed scheduling noise.
const RUNS: usize = 3;
/// Below this the large run is too quick for the ratio to mean anything.
const MIN_MEASURABLE: Duration = Duration::from_millis(5);

/// Where a scenario's source is checked.
enum Context {
    /// A plain file, with `STUBS` as globals.
    Plain,
    /// A NixOS module, with `MODULE_STUBS` as its context.
    Module,
}

struct Scenario {
    name: &'static str,
    context: Context,
    base: usize,
    build: fn(usize) -> String,
}

const SCENARIOS: &[Scenario] = &[
    Scenario {
        name: "derivations",
        context: Context::Plain,
        base: 40,
        build: derivations,
    },
    Scenario {
        name: "long_script",
        context: Context::Plain,
        base: 400,
        build: long_script,
    },
    Scenario {
        name: "let_bound_strings",
        context: Context::Plain,
        base: 80,
        build: let_bound_strings,
    },
    Scenario {
        name: "shared_string",
        context: Context::Plain,
        base: 320,
        build: shared_string,
    },
    Scenario {
        name: "concatenation",
        context: Context::Plain,
        base: 160,
        build: concatenation,
    },
    Scenario {
        name: "module_options",
        context: Context::Module,
        base: 80,
        build: module_options,
    },
];

/// `n` derivations, each with a two-line build phase.
fn derivations(n: usize) -> String {
    let mut src = String::from("[\n");
    for i in 0..n {
        writeln!(
            src,
            "  (mkDerivation {{ name = \"d{i}\"; buildPhase = ''\n    make -j4 target{i}\n    install -m 755 out{i} $out\n  ''; }})"
        )
        .unwrap();
    }
    src + "]\n"
}

/// One script of `n` lines.
fn long_script(n: usize) -> String {
    let mut src = String::from("writeShellScript \"long\" ''\n");
    for i in 0..n {
        writeln!(
            src,
            "  if [ -f file{i} ]; then echo \"found {i}\" | grep -q x; fi"
        )
        .unwrap();
    }
    src + "''\n"
}

/// `n` let-bound strings, each used once.
fn let_bound_strings(n: usize) -> String {
    let mut src = String::from("let\n");
    for i in 0..n {
        writeln!(src, "  s{i} = ''echo {i}'';").unwrap();
    }
    src.push_str("in [\n");
    for i in 0..n {
        writeln!(src, "  (writeShellScript \"s{i}\" s{i})").unwrap();
    }
    src + "]\n"
}

/// One let-bound string, used `n` times.
fn shared_string(n: usize) -> String {
    let mut src = String::from("let script = ''echo shared''; in [\n");
    for i in 0..n {
        writeln!(src, "  (writeShellScript \"s{i}\" script)").unwrap();
    }
    src + "]\n"
}

/// A build phase of `n` concatenated pieces.
fn concatenation(n: usize) -> String {
    let pieces: Vec<String> = (0..n).map(|i| format!("''echo {i}''")).collect();
    format!(
        "mkDerivation {{ name = \"c\"; buildPhase = {}; }}\n",
        pieces.join(" + ")
    )
}

/// A module defining `n` service scripts, half of them under `mkIf`.
fn module_options(n: usize) -> String {
    let mut src = String::from("{ lib, ... }:\n{\n");
    for i in 0..n {
        let script = format!("''echo service {i}''");
        let value = if i % 2 == 0 {
            script
        } else {
            format!("lib.mkIf true {script}")
        };
        writeln!(src, "  systemd.services.s{i}.script = {value};").unwrap();
    }
    src + "}\n"
}

/// Fastest time to find the regions and compute the tokens.
fn fastest(snap: &FileSnapshot, root: &rnix::Root) -> Duration {
    (0..RUNS)
        .map(|_| {
            let start = Instant::now();
            std::hint::black_box(regions(snap, root));
            std::hint::black_box(semantic_tokens(snap, root, EmbeddedHighlight::Tokens));
            start.elapsed()
        })
        .min()
        .expect("RUNS > 0")
}

fn time(scenario: &Scenario, size: usize) -> Duration {
    let src = (scenario.build)(size);
    match scenario.context {
        Context::Plain => {
            let t = TestAnalysis::with_registry(&src, registry());
            fastest(&t.snapshot(), &t.root)
        }
        Context::Module => {
            let ctx = ContextTestSetup::new(&src, MODULE_STUBS);
            fastest(&ctx.snapshot(), &ctx.root())
        }
    }
}

fn registry() -> TypeAliasRegistry {
    let mut registry = TypeAliasRegistry::default();
    let file = comment_parser::parse_tix_file(STUBS).expect("parse stubs");
    registry.load_tix_file(&file);
    registry
}

#[test]
fn embedded_code_scales_linearly() {
    let mut too_slow = Vec::new();

    for scenario in SCENARIOS {
        let small = time(scenario, scenario.base);
        let large = time(scenario, scenario.base * SCALE);
        let ratio = large.as_secs_f64() / small.as_secs_f64().max(f64::EPSILON);
        if large < MIN_MEASURABLE {
            continue;
        }
        if ratio > MAX_GROWTH {
            too_slow.push(format!(
                "{}: {small:?} -> {large:?} ({ratio:.1}x, limit {MAX_GROWTH}x)",
                scenario.name
            ));
        }
    }

    assert!(
        too_slow.is_empty(),
        "growth past linear at {SCALE}x size:\n{}",
        too_slow.join("\n")
    );
}
