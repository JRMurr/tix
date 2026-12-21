//! Synthetic programs that lean on mapped types (`Map`, `Partial`, `Pick`,
//! `Omit`, `Keys`, `Record`) and parameterized aliases, or have the shape of
//! big generated files, at a chosen size.
//! Shared by the scaling guard test (`tests.rs`) and the divan benches
//! (`benches/pipeline.rs`, included by path), so both measure the same code.

/// Stub declaring the generic helpers the programs call.
pub const STUB: &str = r#"
type Flag(t) = { value: t, description?: string };
type Flags(r) = Map(r, k -> a -> Flag(a));
val withDefaults :: (r & { ... }) -> Partial(r) -> r;
val flagsOf :: r -> Flags(r);
val pickAB :: (r & { a: int, b: int, ... }) -> Pick(r, "a" | "b");
val dropA :: r -> Omit(r, "a");
val names :: r -> [Keys(r)];
val wrapAll :: r -> Map(r, k -> a -> [a]);
val flag :: t -> Flag(t);
"#;

/// Deepest `wrapAll` nesting `nested_on_param` builds.
const MAX_NESTING: usize = 60;

/// A program and the name it's reported under.
pub struct Scenario {
    pub name: &'static str,
    /// Size for the small run: cheap-per-item programs need more items for
    /// superlinear growth to show over fixed costs.
    pub base: usize,
    pub build: fn(usize) -> String,
    /// How check time grows with the size today.
    pub growth: Growth,
}

/// Shape of a scenario's check time in its size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Growth {
    Linear,
    /// A known slow path, kept from getting worse.
    Quadratic,
}

/// Base size for most scenarios.
const BASE: usize = 60;
/// Base size for scenarios whose items are a single small expression.
const CHEAP_BASE: usize = 1000;
/// Base size for `many_generic_arith`: big enough to show a quadratic, small
/// enough for a debug build.
const ARITH_BASE: usize = 500;
/// Base size for `crate2nix`, whose items each cost the whole record.
const CRATE2NIX_BASE: usize = 30;

/// Every scenario. `build(n)` grows linearly in `n`.
pub const SCENARIOS: &[Scenario] = &[
    Scenario {
        name: "many_lambdas",
        base: CHEAP_BASE,
        growth: Growth::Linear,
        build: |n| list(n, |i| format!("(x: x + {i})")),
    },
    Scenario {
        name: "wide_map",
        base: BASE,
        growth: Growth::Linear,
        build: |n| format!("flagsOf {}", record(n)),
    },
    Scenario {
        name: "wide_partial",
        base: BASE,
        growth: Growth::Linear,
        build: |n| format!("withDefaults {} {{ f0 = 2; }}", record(n)),
    },
    Scenario {
        name: "wide_keys",
        base: BASE,
        growth: Growth::Linear,
        build: |n| format!("names {}", record(n)),
    },
    Scenario {
        name: "wide_omit",
        base: BASE,
        growth: Growth::Linear,
        build: |n| format!("dropA ({} // {{ a = 1; }})", record(n)),
    },
    Scenario {
        name: "many_map_calls",
        base: BASE,
        growth: Growth::Linear,
        build: |n| list(n, |i| format!(r#"(flagsOf {{ x{i} = {i}; y = "s"; }})"#)),
    },
    Scenario {
        name: "many_pick_calls",
        base: BASE,
        growth: Growth::Linear,
        build: |n| {
            list(n, |i| {
                format!("(pickAB {{ a = {i}; b = 2; c{i} = true; }})")
            })
        },
    },
    Scenario {
        name: "many_map_attrs",
        base: BASE,
        growth: Growth::Linear,
        build: |n| {
            list(n, |i| {
                format!("(builtins.mapAttrs (k: v: v + 1) {{ a{i} = {i}; b = 2; }})")
            })
        },
    },
    Scenario {
        name: "many_list_to_attrs",
        base: BASE,
        growth: Growth::Linear,
        build: |n| {
            list(n, |i| {
                format!(r#"(builtins.listToAttrs [ {{ name = "n{i}"; value = {i}; }} ])"#)
            })
        },
    },
    // Each binding carries its unresolved `+`/`*` to later groups.
    Scenario {
        name: "many_generic_arith",
        base: ARITH_BASE,
        growth: Growth::Linear,
        build: |n| {
            let body = "{ a, b }: let s = a + b * 2; in if a == 0 then s else s + 1";
            attrs(n, |_| body.to_string())
        },
    },
    Scenario {
        name: "many_alias_apps",
        base: BASE,
        growth: Growth::Linear,
        build: |n| list(n, |i| format!("(flag {{ v{i} = {i}; }})")),
    },
    Scenario {
        name: "nested_on_param",
        base: BASE,
        growth: Growth::Linear,
        build: |n| {
            let depth = n.min(MAX_NESTING);
            format!("r: {}r{}", "wrapAll (".repeat(depth), ")".repeat(depth))
        },
    },
    Scenario {
        name: "poly_wrappers",
        base: BASE,
        growth: Growth::Linear,
        build: |n| {
            let wrappers: String = (0..n)
                .map(|i| format!("w{i} = x: flagsOf (withDefaults x {{ }}); "))
                .collect();
            format!(
                "let {wrappers}in {}",
                list(n, |i| format!("(w{i} {{ a = {i}; }})"))
            )
        },
    },
    Scenario {
        name: "many_let_names",
        base: CHEAP_BASE,
        growth: Growth::Linear,
        build: |n| {
            let bindings: String = (0..n).map(|i| format!("x{i} = {i}; ")).collect();
            format!("let {bindings}in {}", list(n, |i| format!("x{i}")))
        },
    },
    Scenario {
        name: "poly_reuse",
        base: CHEAP_BASE,
        growth: Growth::Linear,
        build: |n| format!("let f = x: x; in {}", attrs(n, |i| format!("f {i}"))),
    },
    Scenario {
        name: "poly_reuse_curried",
        base: CHEAP_BASE,
        growth: Growth::Linear,
        build: |n| {
            format!(
                "let f = x: y: x; in {}",
                attrs(n, |i| format!("f {i} \"s\""))
            )
        },
    },
    Scenario {
        name: "poly_record_selects",
        base: BASE,
        growth: Growth::Linear,
        build: |n| {
            let fields: String = (0..n).map(|i| format!("f{i} = x: x; ")).collect();
            format!(
                "let lib = {{ add = a: b: a + b; {fields}}}; in {}",
                list(n, |i| format!("(lib.f{i} {i})"))
            )
        },
    },
    Scenario {
        name: "wide_param_selects",
        base: CHEAP_BASE,
        growth: Growth::Linear,
        build: |n| {
            let fields: String = (0..n).map(|i| format!("f{i} = lib.x{i}; ")).collect();
            format!("{{ lib }}: {{ {fields}}}")
        },
    },
    // Each `buildCrate` call re-checks the `crateConfigs ? crates` default
    // against the whole `crates` record: quadratic.
    Scenario {
        name: "crate2nix",
        base: CRATE2NIX_BASE,
        growth: Growth::Quadratic,
        build: crate2nix,
    },
];

/// The shape of crate2nix's `Cargo.nix`: a `crates` record of `n` crates,
/// helpers whose `crateConfigs ? crates` default the `n` calls omit, and
/// `crates."name"` selects.
fn crate2nix(n: usize) -> String {
    let crates: String = (0..n)
        .map(|i| {
            let dep = (i + 1) % n;
            format!(
                r#"    "c{i}" = rec {{
      crateName = "c{i}";
      version = "0.{i}.0";
      edition = "2021";
      dependencies = [ {{ name = "c{dep}"; packageId = "c{dep}"; }} ];
      features = {{ "default" = [ "std" ]; "std" = [ ]; }};
    }};
"#
            )
        })
        .collect();
    let members = attrs(n, |i| format!(r#"buildCrate {{ packageId = "c{i}"; }}"#));
    let versions = list(n, |i| format!(r#"crates."c{i}".version"#));

    format!(
        r#"rec {{
  crates = {{
{crates}  }};
  mergePackageFeatures = {{ crateConfigs ? crates, packageId, features ? [ "default" ], featuresByPackageId ? {{ }} }}:
    let
      crateConfig = crateConfigs."${{packageId}}" or (throw "missing ${{packageId}}");
      deps = map (d: d.packageId) (crateConfig.dependencies or [ ]);
      cache = featuresByPackageId // {{ "${{packageId}}" = features; }};
    in
    builtins.foldl' (acc: dep:
      if acc ? ${{dep}} then acc
      else mergePackageFeatures {{ inherit crateConfigs; packageId = dep; featuresByPackageId = acc; }}
    ) cache deps;
  buildCrate = {{ packageId, crateConfigs ? crates }}:
    let crateConfig = crateConfigs.${{packageId}}; in {{
      name = crateConfig.crateName;
      inherit (crateConfig) version edition;
      features = mergePackageFeatures {{ inherit packageId; }};
    }};
  workspaceMembers = {members};
  versions = {versions};
}}"#
    )
}

/// `{ f0 = 1; ... }` with `n` fields.
fn record(n: usize) -> String {
    let fields: String = (0..n).map(|i| format!("f{i} = 1; ")).collect();
    format!("{{ {fields}}}")
}

/// `[ item(0) ... item(n-1) ]`.
fn list(n: usize, item: impl Fn(usize) -> String) -> String {
    let items: Vec<String> = (0..n).map(item).collect();
    format!("[ {} ]", items.join(" "))
}

/// `{ a0 = value(0); ... }` with `n` fields.
fn attrs(n: usize, value: impl Fn(usize) -> String) -> String {
    let fields: String = (0..n).map(|i| format!("a{i} = {}; ", value(i))).collect();
    format!("{{ {fields}}}")
}
