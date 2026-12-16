// ==============================================================================
// Nix File Classification
// ==============================================================================
//
// Classifies a Nix file by its structural signals (AST-only, no type inference).
// Recognizes NixOS modules, Home Manager modules, callPackage derivations,
// overlays, flakes, libraries, and plain expressions.
//
// Lives in lang_ast so both CLI and LSP can use it without depending on
// lang_check.

use rustc_hash::FxHashSet as HashSet;

use smol_str::SmolStr;

use crate::{BindingValue, Bindings, Expr, ExprId, Module, NameResolution};

// ==============================================================================
// Public Types
// ==============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NixFileKind {
    NixosModule,
    HomeManagerModule,
    /// A nix-darwin module. No built-in context: gets none.
    DarwinModule,
    /// A module of a system the file itself doesn't reveal.
    Module,
    CallPackage,
    Overlay,
    Library,
    Flake,
    PlainExpression,
}

impl std::fmt::Display for NixFileKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NixFileKind::NixosModule => write!(f, "NixOS module"),
            NixFileKind::HomeManagerModule => write!(f, "Home Manager module"),
            NixFileKind::DarwinModule => write!(f, "nix-darwin module"),
            NixFileKind::Module => write!(f, "module (system unknown)"),
            NixFileKind::CallPackage => write!(f, "callPackage"),
            NixFileKind::Overlay => write!(f, "overlay"),
            NixFileKind::Library => write!(f, "library"),
            NixFileKind::Flake => write!(f, "flake"),
            NixFileKind::PlainExpression => write!(f, "plain expression"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Classification {
    pub kind: NixFileKind,
    pub confidence: f32,
    /// Set when a `/** context: X */` doc comment overrides classification.
    pub explicit_context: Option<SmolStr>,
    /// Human-readable explanation of why this classification was chosen.
    pub reason: String,
    /// For a module: the systems with an option it sets (all if it sets
    /// none). Empty for other kinds.
    pub fits: Vec<ModuleSystem>,
}

// ==============================================================================
// Classification Algorithm
// ==============================================================================

/// Classify a Nix file by analyzing its AST structure.
///
/// Only depends on the parsed Module and NameResolution — no type inference
/// needed. Checks for explicit `/** context: X */` annotations first, then
/// scores based on lambda parameter names, body references, and attrset keys.
pub fn classify_nix_file(module: &Module, _name_res: &NameResolution) -> Classification {
    // Step 1: Check doc comments for explicit `/** context: X */`.
    if let Some(classification) = check_explicit_context(module) {
        return classification;
    }

    let entry = module.entry_expr;

    // Step 2: Analyze entry expression shape.
    match &module[entry] {
        // Pattern lambda: { config, lib, pkgs, ... }: body
        Expr::Lambda {
            pat: Some(pat),
            body,
            ..
        } => classify_pattern_lambda(module, pat, *body),

        // Two nested plain lambdas: final: prev: { ... } → overlay
        Expr::Lambda {
            param: Some(_),
            pat: None,
            body: inner_body,
        } => {
            if let Expr::Lambda {
                param: Some(_),
                pat: None,
                body: inner_inner_body,
            } = &module[*inner_body]
            {
                // Two nested plain lambdas — strong overlay signal.
                // Check if body references suggest overlay patterns.
                let body_refs = collect_body_references(module, *inner_inner_body);
                let mut overlay_score: f32 = 8.0;

                // Overlay bodies often reference the `prev` parameter.
                if body_refs.contains("prev") || body_refs.contains("super") {
                    overlay_score += 2.0;
                }

                Classification {
                    kind: NixFileKind::Overlay,
                    confidence: overlay_score / (overlay_score + 1.0),
                    explicit_context: None,
                    reason: "two nested plain lambdas (overlay pattern)".into(),
                    fits: Vec::new(),
                }
            } else {
                // Single plain lambda — likely a library function.
                Classification {
                    kind: NixFileKind::Library,
                    confidence: 0.4,
                    explicit_context: None,
                    reason: "single plain lambda".into(),
                    fits: Vec::new(),
                }
            }
        }

        // Bare attrset — could be a flake or plain expression.
        Expr::AttrSet { bindings, .. } => classify_bare_attrset(module, bindings),

        // Anything else (let-in, literal, etc.) → plain expression.
        _ => Classification {
            kind: NixFileKind::PlainExpression,
            confidence: 0.8,
            explicit_context: None,
            reason: "not a lambda or attrset".into(),
            fits: Vec::new(),
        },
    }
}

// ==============================================================================
// Explicit Context Override
// ==============================================================================

/// Check doc comments for `/** context: X */` annotations.
fn check_explicit_context(module: &Module) -> Option<Classification> {
    let ctx_name = module.annotations.context(module.entry_expr)?;
    let kind = match ctx_name.as_str() {
        "nixos" => NixFileKind::NixosModule,
        "home-manager" => NixFileKind::HomeManagerModule,
        "callpackage" | "callPackage" => NixFileKind::CallPackage,
        "overlay" => NixFileKind::Overlay,
        "library" => NixFileKind::Library,
        "flake" => NixFileKind::Flake,
        _ => NixFileKind::PlainExpression,
    };
    Some(Classification {
        kind,
        confidence: 1.0,
        explicit_context: Some(ctx_name.clone()),
        reason: format!("explicit /** context: {ctx_name} */ annotation"),
        fits: Vec::new(),
    })
}

// ==============================================================================
// Pattern Lambda Classification
// ==============================================================================

/// A module system with its own option tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ModuleSystem {
    Nixos,
    HomeManager,
    Darwin,
}

impl ModuleSystem {
    pub const ALL: [ModuleSystem; 3] = [
        ModuleSystem::Nixos,
        ModuleSystem::HomeManager,
        ModuleSystem::Darwin,
    ];

    pub fn kind(self) -> NixFileKind {
        match self {
            ModuleSystem::Nixos => NixFileKind::NixosModule,
            ModuleSystem::HomeManager => NixFileKind::HomeManagerModule,
            ModuleSystem::Darwin => NixFileKind::DarwinModule,
        }
    }

    /// The system's top-level options.
    fn top_level(self) -> &'static [&'static str] {
        match self {
            ModuleSystem::Nixos => NIXOS_TOP_LEVEL,
            ModuleSystem::HomeManager => HM_TOP_LEVEL,
            ModuleSystem::Darwin => DARWIN_TOP_LEVEL,
        }
    }
}

const NIXOS_TOP_LEVEL: &[&str] = &[
    "_module",
    "appstream",
    "assertions",
    "boot",
    "console",
    "containers",
    "docker-containers",
    "documentation",
    "dysnomia",
    "ec2",
    "environment",
    "fileSystems",
    "fonts",
    "gtk",
    "hardware",
    "i18n",
    "ids",
    "image",
    "isoImage",
    "jobs",
    "krb5",
    "lib",
    "location",
    "meta",
    "networking",
    "nix",
    "nixpkgs",
    "oci",
    "power",
    "powerManagement",
    "programs",
    "qt",
    "sdImage",
    "security",
    "services",
    "sound",
    "specialisation",
    "swapDevices",
    "system",
    "systemd",
    "time",
    "users",
    "virtualisation",
    "warnings",
    "xdg",
    "zramSwap",
];

const HM_TOP_LEVEL: &[&str] = &[
    "_module",
    "accounts",
    "assertions",
    "dbus",
    "dconf",
    "editorconfig",
    "fonts",
    "gtk",
    "home",
    "i18n",
    "launchd",
    "lib",
    "manual",
    "meta",
    "mozilla",
    "news",
    "nix",
    "nixGL",
    "nixpkgs",
    "pam",
    "programs",
    "qt",
    "services",
    "specialisation",
    "submoduleSupport",
    "systemd",
    "targets",
    "uninstall",
    "warnings",
    "wayland",
    "xdg",
    "xfconf",
    "xresources",
    "xsession",
];

const DARWIN_TOP_LEVEL: &[&str] = &[
    "_module",
    "assertions",
    "documentation",
    "environment",
    "fonts",
    "homebrew",
    "launchd",
    "lib",
    "meta",
    "networking",
    "nix",
    "nixpkgs",
    "power",
    "programs",
    "security",
    "services",
    "system",
    "time",
    "users",
    "warnings",
];

/// Top-level options that also name common non-module attributes: setting
/// one doesn't make an attrset a module.
const AMBIGUOUS_TOP_LEVEL: &[&str] = &["image", "lib", "meta", "nix", "nixpkgs", "system", "time"];

/// Option paths (`top` or `top.sub`) only one system defines.
const SYSTEM_ONLY_PATHS: &[(&str, ModuleSystem)] = &[
    ("boot", ModuleSystem::Nixos),
    ("console", ModuleSystem::Nixos),
    ("fileSystems", ModuleSystem::Nixos),
    ("hardware", ModuleSystem::Nixos),
    ("isoImage", ModuleSystem::Nixos),
    ("powerManagement", ModuleSystem::Nixos),
    ("sdImage", ModuleSystem::Nixos),
    ("sound", ModuleSystem::Nixos),
    ("swapDevices", ModuleSystem::Nixos),
    ("virtualisation", ModuleSystem::Nixos),
    ("zramSwap", ModuleSystem::Nixos),
    ("networking.firewall", ModuleSystem::Nixos),
    ("networking.networkmanager", ModuleSystem::Nixos),
    ("services.xserver", ModuleSystem::Nixos),
    ("systemd.network", ModuleSystem::Nixos),
    ("systemd.services", ModuleSystem::Nixos),
    ("systemd.sockets", ModuleSystem::Nixos),
    ("systemd.timers", ModuleSystem::Nixos),
    ("systemd.tmpfiles", ModuleSystem::Nixos),
    ("accounts", ModuleSystem::HomeManager),
    ("dbus", ModuleSystem::HomeManager),
    ("dconf", ModuleSystem::HomeManager),
    ("home", ModuleSystem::HomeManager),
    ("mozilla", ModuleSystem::HomeManager),
    ("nixGL", ModuleSystem::HomeManager),
    ("pam", ModuleSystem::HomeManager),
    ("submoduleSupport", ModuleSystem::HomeManager),
    ("targets", ModuleSystem::HomeManager),
    ("xfconf", ModuleSystem::HomeManager),
    ("xresources", ModuleSystem::HomeManager),
    ("xsession", ModuleSystem::HomeManager),
    ("launchd.agents", ModuleSystem::HomeManager),
    ("programs.home-manager", ModuleSystem::HomeManager),
    ("xdg.cacheFile", ModuleSystem::HomeManager),
    ("xdg.configFile", ModuleSystem::HomeManager),
    ("xdg.dataFile", ModuleSystem::HomeManager),
    ("xdg.stateFile", ModuleSystem::HomeManager),
    ("homebrew", ModuleSystem::Darwin),
    ("launchd.daemons", ModuleSystem::Darwin),
    ("launchd.user", ModuleSystem::Darwin),
    ("system.defaults", ModuleSystem::Darwin),
    ("system.keyboard", ModuleSystem::Darwin),
    ("system.primaryUser", ModuleSystem::Darwin),
    ("system.startup", ModuleSystem::Darwin),
];

/// Module attrs that aren't options.
const MODULE_STRUCTURE_KEYS: &[&str] = &[
    "_class",
    "_file",
    "config",
    "disabledModules",
    "freeformType",
    "imports",
    "key",
    "options",
];

/// Keys that make the returned attrset a module in the full form.
const MODULE_FORM_KEYS: &[&str] = &["config", "imports", "options"];

/// Module params only Home Manager passes.
const HM_PARAMS: &[&str] = &["osConfig"];

/// A module whose content names options of one system.
const CONFIDENCE_SYSTEM: f32 = 0.9;
/// A module whose content names no system-only option.
const CONFIDENCE_MODULE: f32 = 0.6;

/// Classify a pattern lambda: a module if it has a module's shape, else a
/// callPackage function or a library.
fn classify_pattern_lambda(module: &Module, pat: &crate::Pat, body: ExprId) -> Classification {
    let param_names: HashSet<SmolStr> = pat
        .fields
        .iter()
        .filter_map(|(name_id, _)| name_id.map(|id| module[id].text.clone()))
        .collect();

    let config_paths = collect_config_paths(module, body);
    if is_module(module, pat, body, &config_paths) {
        return classify_module(module, body, &param_names, &config_paths);
    }

    let body_refs = collect_body_references(module, body);
    score_callpackage(&param_names, &body_refs)
}

/// Whether a pattern lambda is a module: it takes the module args (`...`,
/// `config` without a default) and returns the full form or sets options.
fn is_module(
    module: &Module,
    pat: &crate::Pat,
    body: ExprId,
    config_paths: &HashSet<SmolStr>,
) -> bool {
    if !pat.ellipsis {
        return false;
    }

    let config_has_default = pat.fields.iter().any(|(name_id, default)| {
        default.is_some() && name_id.is_some_and(|id| module[id].text == "config")
    });
    if config_has_default {
        return false;
    }

    let body_keys = collect_body_attrset_keys(module, body);
    if MODULE_FORM_KEYS.iter().any(|k| body_keys.contains(*k)) {
        return true;
    }

    config_paths.iter().any(|path| {
        let top = path.split('.').next().unwrap_or(path);
        !AMBIGUOUS_TOP_LEVEL.contains(&top)
            && ModuleSystem::ALL
                .iter()
                .any(|sys| sys.top_level().contains(&top))
    })
}

/// Pick the module's system from options only one system has.
fn classify_module(
    module: &Module,
    body: ExprId,
    param_names: &HashSet<SmolStr>,
    config_paths: &HashSet<SmolStr>,
) -> Classification {
    let read_paths = collect_config_reads(module, body);

    let mut systems: Vec<ModuleSystem> = config_paths
        .iter()
        .chain(read_paths.iter())
        .filter_map(|path| system_only(path))
        .collect();
    if HM_PARAMS.iter().any(|p| param_names.contains(*p)) {
        systems.push(ModuleSystem::HomeManager);
    }
    systems.sort_by_key(|s| *s as u8);
    systems.dedup();

    let fits = fitting_systems(config_paths);

    if let [system] = systems[..] {
        return Classification {
            kind: system.kind(),
            confidence: CONFIDENCE_SYSTEM,
            explicit_context: None,
            reason: format!("module setting or reading {system:?}-only options"),
            fits,
        };
    }

    Classification {
        kind: NixFileKind::Module,
        confidence: CONFIDENCE_MODULE,
        explicit_context: None,
        reason: "module naming no system-only option".into(),
        fits,
    }
}

/// The system an option path belongs to alone, if any.
fn system_only(path: &str) -> Option<ModuleSystem> {
    let top = path.split('.').next().unwrap_or(path);
    SYSTEM_ONLY_PATHS
        .iter()
        .find(|(p, _)| *p == path || *p == top)
        .map(|(_, sys)| *sys)
}

/// Systems with an option the module sets; every system if it sets none.
fn fitting_systems(config_paths: &HashSet<SmolStr>) -> Vec<ModuleSystem> {
    let tops: HashSet<&str> = config_paths
        .iter()
        .map(|p| p.split('.').next().unwrap_or(p))
        .collect();
    if tops.is_empty() {
        return ModuleSystem::ALL.to_vec();
    }

    ModuleSystem::ALL
        .into_iter()
        .filter(|sys| tops.iter().any(|t| sys.top_level().contains(t)))
        .collect()
}

/// Score a non-module pattern lambda as callPackage by its params and the
/// builders it calls.
fn score_callpackage(
    param_names: &HashSet<SmolStr>,
    body_refs: &HashSet<SmolStr>,
) -> Classification {
    const W_PARAM_STDENV: f32 = 6.0;
    const W_PARAM_FETCHERS: f32 = 3.0;
    const W_BODY_MKDERIVATION: f32 = 5.0;
    const W_BODY_LANG_BUILDERS: f32 = 4.0;

    let signals = [
        (param_names.contains("stdenv"), W_PARAM_STDENV),
        (
            param_names.contains("fetchFromGitHub") || param_names.contains("fetchurl"),
            W_PARAM_FETCHERS,
        ),
        (body_refs.contains("mkDerivation"), W_BODY_MKDERIVATION),
        (
            body_refs.contains("buildPythonPackage")
                || body_refs.contains("buildGoModule")
                || body_refs.contains("buildRustPackage"),
            W_BODY_LANG_BUILDERS,
        ),
    ];
    let score: f32 = signals
        .iter()
        .filter(|(fires, _)| *fires)
        .map(|(_, w)| w)
        .sum();

    if score <= 0.0 {
        return Classification {
            kind: NixFileKind::Library,
            confidence: 0.3,
            explicit_context: None,
            reason: "pattern lambda with no strong classification signals".into(),
            fits: Vec::new(),
        };
    }

    Classification {
        kind: NixFileKind::CallPackage,
        confidence: score / (score + 1.0),
        explicit_context: None,
        reason: format!("callpackage score {score:.0}"),
        fits: Vec::new(),
    }
}

// ==============================================================================
// Bare Attrset Classification
// ==============================================================================

/// Classify a bare attrset (not inside a lambda).
fn classify_bare_attrset(module: &Module, bindings: &Bindings) -> Classification {
    let keys: HashSet<SmolStr> = bindings
        .statics
        .iter()
        .map(|(name_id, _)| module[*name_id].text.clone())
        .collect();

    // Flake detection: must have both `inputs` and `outputs`.
    if keys.contains("inputs") && keys.contains("outputs") {
        return Classification {
            kind: NixFileKind::Flake,
            confidence: 0.95,
            explicit_context: None,
            reason: "bare attrset with `inputs` and `outputs` keys".into(),
            fits: Vec::new(),
        };
    }

    Classification {
        kind: NixFileKind::PlainExpression,
        confidence: 0.7,
        explicit_context: None,
        reason: "bare attrset without flake keys".into(),
        fits: Vec::new(),
    }
}

// ==============================================================================
// Helpers: Body Analysis
// ==============================================================================

/// Collect reference names and select-chain leaf names from a body expression.
/// Stops at nested Lambda boundaries to avoid inner-scope pollution.
fn collect_body_references(module: &Module, body: ExprId) -> HashSet<SmolStr> {
    let mut refs = HashSet::default();
    let mut stack = vec![body];

    while let Some(expr_id) = stack.pop() {
        match &module[expr_id] {
            // Don't descend into nested lambdas.
            Expr::Lambda { .. } => continue,

            Expr::Reference(name) => {
                refs.insert(name.clone());
            }

            // For select chains like `stdenv.mkDerivation`, collect the leaf name.
            Expr::Select { set, attrpath, .. } => {
                // Collect the leaf attribute name(s).
                for &attr_expr in attrpath.iter() {
                    if let Expr::Literal(crate::Literal::String(s)) = &module[attr_expr] {
                        refs.insert(s.clone());
                    }
                }
                // Also walk the set expression (to pick up the base reference).
                stack.push(*set);
                // Walk default_expr if present.
                if let Expr::Select {
                    default_expr: Some(def),
                    ..
                } = &module[expr_id]
                {
                    stack.push(*def);
                }
                continue; // Already handled children manually.
            }

            other => {
                other.walk_child_exprs(|child| stack.push(child));
            }
        }
    }

    refs
}

/// Collect top-level attrset keys from the body expression.
/// If body is a let-in, looks at the inner body. If body is an attrset,
/// collects its static key names.
fn collect_body_attrset_keys(module: &Module, body: ExprId) -> HashSet<SmolStr> {
    let mut keys = HashSet::default();
    let target = unwrap_let_in(module, body);

    if let Expr::AttrSet { bindings, .. } = &module[target] {
        for (name_id, _) in bindings.statics.iter() {
            keys.insert(module[*name_id].text.clone());
        }
    }

    keys
}

/// Unwrap nested let-in, `with` and `assert` to find the inner body.
fn unwrap_let_in(module: &Module, expr: ExprId) -> ExprId {
    let mut current = expr;
    loop {
        match &module[current] {
            Expr::LetIn { body, .. } | Expr::With { body, .. } | Expr::Assert { body, .. } => {
                current = *body
            }
            _ => return current,
        }
    }
}

/// Option paths a module sets, as `top` and `top.sub`: the keys of its
/// `config` attr, or of the returned set itself in the shorthand form.
/// Looks through `mkIf`/`mkMerge`-style applications, lists, `if` and `//`.
fn collect_config_paths(module: &Module, body: ExprId) -> HashSet<SmolStr> {
    let mut paths = HashSet::default();
    let target = unwrap_let_in(module, body);

    let root = match &module[target] {
        Expr::AttrSet { bindings, .. } => {
            let config = bindings
                .statics
                .iter()
                .find_map(|(name_id, value)| match value {
                    BindingValue::Expr(e) if module[*name_id].text == "config" => Some(*e),
                    _ => None,
                });
            let full_form = bindings
                .statics
                .iter()
                .any(|(name_id, _)| MODULE_FORM_KEYS.contains(&module[*name_id].text.as_str()));
            match (config, full_form) {
                (Some(config), _) => config,
                (None, true) => return paths,
                (None, false) => target,
            }
        }
        _ => target,
    };

    for set in config_sets(module, root) {
        for (top, value) in static_bindings(module, set) {
            if MODULE_STRUCTURE_KEYS.contains(&top.as_str()) {
                continue;
            }
            paths.insert(top.clone());

            let Some(value) = value else { continue };
            for sub_set in config_sets(module, value) {
                for (sub, _) in static_bindings(module, sub_set) {
                    paths.insert(SmolStr::from(format!("{top}.{sub}")));
                }
            }
        }
    }

    paths
}

/// The attrsets a config value merges: looks through let-in, applications
/// (their last arg), lists, `if` branches and `//`.
fn config_sets(module: &Module, expr: ExprId) -> Vec<ExprId> {
    let mut sets = Vec::new();
    let mut stack = vec![expr];

    while let Some(expr) = stack.pop() {
        match &module[expr] {
            Expr::AttrSet { .. } => sets.push(expr),
            Expr::LetIn { body, .. } | Expr::With { body, .. } | Expr::Assert { body, .. } => {
                stack.push(*body)
            }
            Expr::Apply { arg, .. } => stack.push(*arg),
            Expr::List(items) => stack.extend(items.iter().copied()),
            Expr::IfThenElse {
                then_body,
                else_body,
                ..
            } => stack.extend([*then_body, *else_body]),
            Expr::BinOp { lhs, rhs, .. } => stack.extend([*lhs, *rhs]),
            _ => {}
        }
    }

    sets
}

/// An attrset's static keys with their value expressions.
fn static_bindings(module: &Module, set: ExprId) -> Vec<(SmolStr, Option<ExprId>)> {
    let Expr::AttrSet { bindings, .. } = &module[set] else {
        return Vec::new();
    };

    bindings
        .statics
        .iter()
        .map(|(name_id, value)| {
            let value = match value {
                BindingValue::Expr(e) => Some(*e),
                _ => None,
            };
            (module[*name_id].text.clone(), value)
        })
        .collect()
}

/// Option paths read as `config.top.sub` (or `config.top`) anywhere in the body.
fn collect_config_reads(module: &Module, body: ExprId) -> HashSet<SmolStr> {
    let mut paths = HashSet::default();
    let mut stack = vec![body];

    while let Some(expr) = stack.pop() {
        let current = &module[expr];
        current.walk_child_exprs(|child| stack.push(child));

        let Expr::Select { set, attrpath, .. } = current else {
            continue;
        };
        if !matches!(&module[*set], Expr::Reference(name) if name == "config") {
            continue;
        }

        let segments: Vec<&SmolStr> = attrpath
            .iter()
            .take(2)
            .map_while(|attr| match &module[*attr] {
                Expr::Literal(crate::Literal::String(s)) => Some(s),
                _ => None,
            })
            .collect();
        if let Some(top) = segments.first() {
            paths.insert((*top).clone());
        }
        if let [top, sub] = segments[..] {
            paths.insert(SmolStr::from(format!("{top}.{sub}")));
        }
    }

    paths
}

// ==============================================================================
// Tests
// ==============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    /// Helper: parse Nix source and classify it.
    fn classify(source: &str) -> Classification {
        let r = crate::run_syntax_pipeline(source);
        classify_nix_file(&r.module, &r.name_res)
    }

    #[test]
    fn classify_nixos_module() {
        let c = classify(
            r#"{ config, lib, pkgs, ... }: {
                options.services.foo.enable = true;
                config.boot.kernelModules = [ "foo" ];
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::NixosModule);
        assert!(c.confidence > 0.5, "confidence={}", c.confidence);
    }

    #[test]
    fn classify_callpackage() {
        let c = classify(
            r#"{ stdenv, fetchFromGitHub, ... }:
            stdenv.mkDerivation {
                pname = "foo";
                src = fetchFromGitHub { owner = "x"; repo = "y"; };
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::CallPackage);
        assert!(c.confidence > 0.5, "confidence={}", c.confidence);
    }

    #[test]
    fn classify_overlay() {
        let c = classify(
            r#"final: prev: {
                foo = prev.bar;
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::Overlay);
        assert!(c.confidence > 0.5, "confidence={}", c.confidence);
    }

    #[test]
    fn classify_hm_module() {
        let c = classify(
            r#"{ config, lib, pkgs, osConfig, ... }: {
                home.packages = [];
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::HomeManagerModule);
        assert!(c.confidence > 0.5, "confidence={}", c.confidence);
    }

    #[test]
    fn classify_flake() {
        let c = classify(
            r#"{
                inputs = { nixpkgs.url = "github:NixOS/nixpkgs"; };
                outputs = { self, nixpkgs }: {};
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::Flake);
        assert!(c.confidence > 0.9, "confidence={}", c.confidence);
    }

    #[test]
    fn classify_plain_expression() {
        let c = classify("let x = 1; in x");
        assert_eq!(c.kind, NixFileKind::PlainExpression);
    }

    #[test]
    fn classify_explicit_context_overrides() {
        let c = classify(
            r#"/** context: nixos */
            { pkgs, ... }: pkgs"#,
        );
        assert_eq!(c.kind, NixFileKind::NixosModule);
        assert_eq!(c.confidence, 1.0);
        assert_eq!(c.explicit_context, Some(SmolStr::from("nixos")));
    }

    #[test]
    fn explicit_context_ignores_rest_of_doc() {
        let c = classify(
            r#"/** context: nixos
              Configures foo. */
            { pkgs, ... }: pkgs"#,
        );
        assert_eq!(c.kind, NixFileKind::NixosModule);
        assert_eq!(c.explicit_context, Some(SmolStr::from("nixos")));
    }

    #[test]
    fn classify_ambiguous_low_confidence() {
        // { lib, ... }: { ... } — could be anything.
        let c = classify("{ lib, ... }: { }");
        // Should classify as Library (no strong signals) with low confidence.
        assert!(
            c.confidence < 0.5,
            "ambiguous file should have low confidence: {} (kind={:?})",
            c.confidence,
            c.kind
        );
    }

    #[test]
    fn classify_nixos_module_with_mkoption() {
        let c = classify(
            r#"{ config, lib, pkgs, ... }: {
                options.services.myservice = {
                    enable = lib.mkEnableOption "myservice";
                    port = lib.mkOption {};
                };
                config.systemd.services.myservice = {};
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::NixosModule);
        assert!(c.confidence > 0.6, "confidence={}", c.confidence);
    }

    #[test]
    fn classify_callpackage_with_build_helpers() {
        let c = classify(
            r#"{ lib, buildPythonPackage, fetchFromGitHub, ... }:
            buildPythonPackage {
                pname = "mypackage";
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::CallPackage);
        assert!(c.confidence > 0.5, "confidence={}", c.confidence);
    }

    #[test]
    fn classify_nixos_module_with_mkif() {
        let c = classify(
            r#"{ config, lib, pkgs, ... }:
            let cfg = config.services.foo;
            in {
                config = lib.mkIf cfg.enable {
                    systemd.services.foo = {};
                };
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::NixosModule);
    }

    #[test]
    fn option_only_module_has_no_system() {
        let c = classify(
            r#"{ config, lib, ... }: {
                options.services.foo.enable = lib.mkEnableOption "foo";
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::Module);
    }

    #[test]
    fn home_namespace_is_home_manager() {
        let c = classify(
            r#"{ config, lib, pkgs, ... }:
            let cfg = config.programs.foo;
            in {
                options.programs.foo.enable = lib.mkEnableOption "foo";
                config = lib.mkIf cfg.enable {
                    home.packages = [ pkgs.foo ];
                };
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::HomeManagerModule);
    }

    #[test]
    fn xdg_config_file_is_home_manager() {
        let c = classify(
            r#"{ config, lib, ... }: {
                config = lib.mkMerge [
                    { programs.foo.enable = true; }
                    (lib.mkIf true { xdg.configFile."foo".text = ""; })
                ];
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::HomeManagerModule);
    }

    #[test]
    fn darwin_namespaces_are_darwin() {
        let c = classify(
            r#"{ config, lib, ... }: {
                system.defaults.dock.autohide = true;
                launchd.daemons.foo.serviceConfig = { };
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::DarwinModule);
    }

    #[test]
    fn custom_system_module_has_no_system() {
        // devenv: `packages`, `enterShell` aren't NixOS options.
        let c = classify(
            r#"{ config, lib, pkgs, ... }:
            let cfg = config.languages.foo;
            in {
                options.languages.foo.enable = lib.mkEnableOption "foo";
                config = lib.mkIf cfg.enable {
                    packages = [ pkgs.foo ];
                    enterShell = "foo";
                };
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::Module);
    }

    #[test]
    fn imports_only_module_has_no_system() {
        let c = classify("{ lib, ... }: { imports = [ ./a.nix ]; }");
        assert_eq!(c.kind, NixFileKind::Module);
    }

    #[test]
    fn config_param_with_default_is_not_module() {
        // A mock nixpkgs: modules never default `config`.
        let c = classify("{ config ? { }, ... }: { lib = { }; pkgs = { }; }");
        assert_ne!(c.kind, NixFileKind::NixosModule);
        assert_ne!(c.kind, NixFileKind::Module);
    }

    #[test]
    fn module_factory_is_not_module() {
        // `importApply` args wrapping a module.
        let c = classify(
            r#"{ name ? "foo", package ? null, config ? null }@args:
            { lib, ... }: { options.foo = lib.mkOption { }; }"#,
        );
        assert_ne!(c.kind, NixFileKind::NixosModule);
        assert_ne!(c.kind, NixFileKind::Module);
    }

    #[test]
    fn config_param_alone_is_not_module() {
        let c = classify("{ config, lib, ... }: lib.optional config.foo 1");
        assert_ne!(c.kind, NixFileKind::NixosModule);
        assert_ne!(c.kind, NixFileKind::Module);
    }

    #[test]
    fn module_under_with_is_module() {
        let c = classify(
            r#"{ config, lib, ... }:
            with lib;
            let cfg = config.hardware.foo;
            in {
                options.hardware.foo.enable = mkEnableOption "foo";
            }"#,
        );
        assert_eq!(c.kind, NixFileKind::NixosModule);
    }
}
