// ==============================================================================
// tix.toml Project Configuration
// ==============================================================================
//
// Discovers and loads `tix.toml` files. Provides per-file context resolution
// for NixOS/Home Manager module typing.

use indexmap::IndexMap;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

use comment_parser::ParsedTy;
use lang_check::aliases::TypeAliasRegistry;
use serde::Deserialize;
use smol_str::SmolStr;

pub use crate::gitignore::GitignoreMode;
use crate::gitignore::{self, EntryKind, GitIgnores};

/// Top-level `tix.toml` configuration.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct ProjectConfig {
    /// Stub configuration: either a plain array of paths (`stubs = ["./stubs"]`)
    /// or a table with `paths` and/or `generate` keys.
    #[serde(default)]
    pub stubs: StubsConfig,

    /// Named contexts mapping file globs to module arg types, in declaration
    /// order: when several match a file, the first wins.
    #[serde(default)]
    pub context: IndexMap<String, ContextConfig>,

    /// Project-wide analysis configuration.
    #[serde(default)]
    pub project: Option<ProjectSection>,

    /// Diagnostic severity overrides.
    #[serde(default)]
    pub diagnostics: Option<DiagnosticsProjectConfig>,

    /// Limits on inference work.
    #[serde(default)]
    pub inference: InferenceSection,
}

/// The `[inference]` section of `tix.toml`.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct InferenceSection {
    /// Infer files marked `@generated` too (default: skip them).
    #[serde(default)]
    pub check_generated: bool,

    /// Work one binding group may spend before it is abandoned as `any`.
    #[serde(default)]
    pub binding_budget: Option<u64>,
}

impl InferenceSection {
    pub fn limits(&self) -> lang_check::InferenceLimits {
        let generated = match self.check_generated {
            true => lang_check::GeneratedFiles::Check,
            false => lang_check::GeneratedFiles::Skip,
        };
        lang_check::InferenceLimits {
            generated,
            binding_budget: self
                .binding_budget
                .unwrap_or(lang_check::DEFAULT_BINDING_BUDGET),
        }
    }
}

// ==============================================================================
// Stubs Configuration
// ==============================================================================

/// The `stubs` field in tix.toml supports two formats:
///
/// 1. Array of paths (backward-compatible):
///    ```toml
///    stubs = ["./my-stubs/"]
///    ```
///
/// 2. Table with optional `paths` and `generate` keys:
///    ```toml
///    [stubs]
///    paths = ["./my-stubs/"]
///    [stubs.generate]
///    nixpkgs = "/nix/store/...-nixpkgs-src"
///    ```
#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
pub enum StubsConfig {
    Paths(Vec<String>),
    Table {
        #[serde(default)]
        paths: Vec<String>,
        #[serde(default)]
        generate: Option<StubsGenerateConfig>,
    },
}

impl Default for StubsConfig {
    fn default() -> Self {
        StubsConfig::Paths(Vec::new())
    }
}

impl StubsConfig {
    /// Get the list of stub file/directory paths.
    pub fn paths(&self) -> &[String] {
        match self {
            StubsConfig::Paths(paths) => paths,
            StubsConfig::Table { paths, .. } => paths,
        }
    }

    /// Get the runtime generation config, if configured.
    pub fn generate(&self) -> Option<&StubsGenerateConfig> {
        match self {
            StubsConfig::Paths(_) => None,
            StubsConfig::Table { generate, .. } => generate.as_ref(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.paths().is_empty() && self.generate().is_none()
    }
}

/// A Nix source reference: either a direct store path or a Nix expression
/// that evaluates to one.
#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
pub enum NixSource {
    Path(String),
    Expr { expr: String },
}

/// A reference to a Nix module — either a `.nix` file on disk (path
/// relative to the tix.toml directory) or an expression evaluating to
/// a module value (attrset or function). Unlike `NixSource`, these do
/// **not** resolve to store paths; they are spliced into a Nix list
/// passed to `evalModules` directly.
#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
pub enum ModuleSource {
    /// Relative path to a `.nix` file.
    Path(String),
    /// Nix expression evaluating to a module.
    Expr { expr: String },
}

/// Configuration for runtime stub generation via Nix.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct StubsGenerateConfig {
    pub nixpkgs: Option<NixSource>,
    #[serde(default, rename = "home-manager")]
    pub home_manager: Option<NixSource>,

    /// Extra NixOS modules appended to the options-schema eval. Their
    /// declared `options.*` entries appear in the generated `nixos.tix`
    /// alongside the upstream NixOS schema.
    #[serde(default, rename = "nixos-modules")]
    pub nixos_modules: Vec<ModuleSource>,

    /// Extra Home Manager modules appended to the HM options eval.
    #[serde(default, rename = "home-manager-modules")]
    pub home_manager_modules: Vec<ModuleSource>,

    /// Arbitrary user-defined module systems, keyed by name. Each
    /// generates a `<name>.tix` file that `@<name>` resolves to when
    /// referenced from a `[context.*]` stubs list.
    #[serde(default)]
    pub systems: HashMap<String, CustomSystem>,
}

/// Configuration for a single custom module system (e.g. flake-parts,
/// devenv). Users supply a Nix expression that evaluates to an options
/// tree, plus the module arg names to emit as context args.
#[derive(Debug, Clone, Deserialize)]
pub struct CustomSystem {
    /// Nix expression producing an `evalModules`-style options attrset.
    pub options_expr: String,

    /// Module arg names emitted as `val` declarations in the generated
    /// stub. Types are assigned by name, not position: `config` → the
    /// options tree (`<Name>Config`), `lib` → `Lib`, `pkgs` → `Pkgs`,
    /// anything else → `{ ... }`. Order doesn't matter. Defaults to
    /// `["config"]` if empty.
    ///
    /// For precise types on args beyond the known names (e.g.
    /// flake-parts `withSystem`), layer a hand-written `.tix` after
    /// the generated entry in `[context.*].stubs`: later entries
    /// override earlier ones on name collisions.
    #[serde(default)]
    pub context_args: Vec<String>,
}

/// Configurable severity level for optional diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DiagnosticLevel {
    Off,
    Hint,
    Warning,
    Error,
}

/// The `[diagnostics]` section of `tix.toml`.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct DiagnosticsProjectConfig {
    /// Severity for unknown-type (`?`) diagnostics: "off", "hint", "warning", "error".
    #[serde(default)]
    pub unknown_type: Option<DiagnosticLevel>,

    /// Diagnostic codes (`E005`) or names (`unresolved-name`) to drop.
    #[serde(default)]
    pub suppress: Vec<String>,

    /// Globs (relative to the tix.toml directory) of files that get no
    /// diagnostics.
    #[serde(default)]
    pub excluded_files: Vec<String>,
}

/// Which diagnostics to drop: by code and by file. File globs match
/// absolute paths (see [`rooted`]).
#[derive(Debug)]
pub struct DiagnosticFilter {
    codes: HashSet<&'static str>,
    files: globset::GlobSet,
}

impl DiagnosticFilter {
    /// `suppress` holds codes or names; unknown ones are logged and ignored.
    pub fn new(suppress: &[String], excluded_files: &[String]) -> Self {
        let codes = suppress
            .iter()
            .filter_map(|entry| {
                let code = lang_check::diagnostic::resolve_code(entry);
                if code.is_none() {
                    log::warn!("Unknown diagnostic '{entry}' in suppress list");
                }
                code
            })
            .collect();

        Self {
            codes,
            files: glob_set(excluded_files),
        }
    }

    /// tix.toml's `[diagnostics]` filter, its globs anchored at `config_dir`.
    pub fn from_project(config: &ProjectConfig, config_dir: &Path) -> Self {
        let Some(section) = &config.diagnostics else {
            return Self::new(&[], &[]);
        };
        let dir = config_dir
            .canonicalize()
            .unwrap_or(config_dir.to_path_buf());
        let files: Vec<String> = section
            .excluded_files
            .iter()
            .map(|p| rooted(Some(&dir), p))
            .collect();
        Self::new(&section.suppress, &files)
    }

    /// Drop the diagnostics of `path` this filter excludes or suppresses.
    pub fn apply(&self, path: &Path, diags: &mut Vec<lang_check::diagnostic::TixDiagnostic>) {
        if self.excludes(path) {
            diags.clear();
            return;
        }
        diags.retain(|d| !self.suppresses(d.kind.code()));
    }

    pub fn suppresses(&self, code: &str) -> bool {
        self.codes.contains(code)
    }

    pub fn excludes(&self, path: &Path) -> bool {
        self.files.is_match(path)
    }
}

/// Anchor a relative glob at `base`, so it matches absolute paths. With no
/// base, it matches at any depth.
pub fn rooted(base: Option<&Path>, pattern: &str) -> String {
    if pattern.starts_with('/') {
        return pattern.to_string();
    }

    match base {
        Some(base) => {
            let base = globset::escape(&base.to_string_lossy());
            format!("{}/{pattern}", base.trim_end_matches('/'))
        }
        None => format!("**/{pattern}"),
    }
}

/// The `[project]` section of `tix.toml`.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct ProjectSection {
    /// Glob patterns for the files `tix check` checks. They do not affect
    /// LSP types or diagnostics.
    /// Patterns are relative to the tix.toml directory.
    ///
    /// Example: `includes = ["lib/*.nix", "pkgs/**/*.nix"]`
    #[serde(default)]
    pub includes: Vec<String>,

    /// Glob patterns for files/directories to exclude from checking.
    /// Excluded files are fully skipped from discovery. If an included file
    /// imports an excluded file, the excluded file is still parsed and inferred
    /// (so types flow through) but its diagnostics are suppressed.
    ///
    /// Example: `excludes = ["result", "vendor/**"]`
    #[serde(default)]
    pub excludes: Vec<String>,

    /// Whether discovery skips gitignored files (default: true).
    #[serde(default)]
    pub gitignore: GitignoreMode,
}

/// A single context definition within `tix.toml`.
#[derive(Debug, Clone, Deserialize)]
pub struct ContextConfig {
    /// Glob patterns for files this context applies to.
    pub includes: Vec<String>,

    /// Glob patterns for files to exclude even if `includes` matches.
    #[serde(default)]
    pub excludes: Vec<String>,

    /// Stub entries: `@nixos` for built-in, `./path.tix` for user files.
    #[serde(default)]
    pub stubs: Vec<String>,
}

/// Walk up from `start_dir` looking for `tix.toml`. Returns the first match.
pub fn find_config(start_dir: &Path) -> Option<PathBuf> {
    let mut dir = start_dir;
    loop {
        let candidate = dir.join("tix.toml");
        if candidate.is_file() {
            return Some(candidate);
        }
        dir = dir.parent()?;
    }
}

/// Read and parse a `tix.toml` file.
pub fn load_config(path: &Path) -> Result<ProjectConfig, Box<dyn std::error::Error>> {
    let contents = std::fs::read_to_string(path)?;
    let config: ProjectConfig = toml::from_str(&contents)?;
    Ok(config)
}

/// Load a single stub entry. `@`-prefixed entries resolve to built-in context
/// stubs (returned as `Arc` for cheap sharing); all others are treated as
/// file/directory paths relative to `config_dir`.
fn load_stub_entry(
    entry: &str,
    config_dir: &Path,
    registry: &mut TypeAliasRegistry,
) -> Result<Arc<HashMap<SmolStr, ParsedTy>>, Box<dyn std::error::Error>> {
    let result = if let Some(name) = entry.strip_prefix('@') {
        // `@name` resolves via built-in context sources (e.g. @nixos,
        // @home-manager) first, then falls back to a registered capitalized
        // alias (e.g. @foo → `Foo` alias from a `module foo { ... }` stub).
        registry
            .load_context_by_name(name)
            .transpose()?
            .ok_or_else(|| -> Box<dyn std::error::Error> {
                let capitalized = lang_check::aliases::capitalize(name);
                format!(
                    "Context '@{name}' not found: no built-in source and no '{capitalized}' alias is registered. \
                     Add a stub file to [stubs] paths, or declare `module {name} {{ ... }}` in a stub."
                ).into()
            })?
    } else {
        let path = config_dir.join(entry);
        let source = std::fs::read_to_string(&path)
            .map_err(|e| format!("Failed to read {}: {e}", path.display()))?;
        registry
            .load_context_stubs_with_path(&source, &path)
            .map(Arc::new)?
    };

    // Warn on silent misconfiguration: a stub file with only type aliases
    // (no top-level `val` or `module` blocks) produces no context args.
    // `load_stub_entry` runs on every config load, so dedupe the warning by entry name to avoid log spam.
    if result.is_empty() && warn_empty_context_once(entry) {
        log::warn!(
            "Context stub '{entry}' loaded 0 context args. Add top-level `val` declarations \
             or a `module` block whose fields become context args."
        );
    }
    Ok(result)
}

/// Returns `true` the first time `entry` is seen, `false` on subsequent
/// calls. Used to log the empty-context warning at most once per entry.
fn warn_empty_context_once(entry: &str) -> bool {
    static WARNED: OnceLock<Mutex<HashSet<SmolStr>>> = OnceLock::new();
    let mut set = WARNED
        .get_or_init(|| Mutex::new(HashSet::default()))
        .lock()
        .unwrap();
    set.insert(entry.into())
}

/// A `[context.*]` entry's compiled globs.
#[derive(Debug)]
pub struct ContextMatcher {
    pub name: String,
    includes: globset::GlobSet,
    excludes: globset::GlobSet,
}

impl ContextMatcher {
    /// Compile every context's globs, in declaration order.
    pub fn compile(config: &ProjectConfig) -> Vec<Self> {
        config
            .context
            .iter()
            .map(|(name, ctx)| Self {
                name: name.clone(),
                includes: glob_set(&ctx.includes),
                excludes: glob_set(&ctx.excludes),
            })
            .collect()
    }

    /// Whether `file_path` (absolute or relative to `config_dir`) belongs to
    /// this context.
    pub fn matches(&self, file_path: &Path, config_dir: &Path) -> bool {
        let relative = file_path.strip_prefix(config_dir).unwrap_or(file_path);
        self.includes.is_match(relative) && !self.excludes.is_match(relative)
    }
}

/// The first context matching `file_path`: when several match, the first
/// declared wins.
pub fn matcher_for_file<'a>(
    file_path: &Path,
    config_dir: &Path,
    matchers: &'a [ContextMatcher],
) -> Option<&'a ContextMatcher> {
    matchers.iter().find(|m| m.matches(file_path, config_dir))
}

/// A `[context.*]` entry with its stubs loaded and its globs compiled, so
/// matching a file against it needs no registry mutation.
#[derive(Debug)]
pub struct LoadedContext {
    pub matcher: ContextMatcher,
    pub args: Arc<HashMap<SmolStr, ParsedTy>>,
}

/// Whether `[stubs.generate]` output is still being built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StubGeneration {
    /// Generated `<name>.tix` files may not exist yet.
    Pending,
    /// Generation finished, failed, or never ran.
    Settled,
}

/// Load every context's stubs up front. A failing single-stub context yields
/// no args; a failing entry of a multi-stub context is skipped. Failures go
/// to `warn`, except an `@<name>` of a `[stubs.generate.systems.<name>]`
/// still `Pending`, which is logged at info.
///
/// A single-stub context shares the registry's cached map; a multi-stub one
/// merges its entries, later overriding earlier on name collisions: users
/// rely on this to refine opaque types from a generated stub (e.g.
/// `["@flake-parts", "./extras.tix"]`).
pub fn load_contexts(
    config: &ProjectConfig,
    config_dir: &Path,
    registry: &mut TypeAliasRegistry,
    generation: StubGeneration,
    warn: &mut dyn FnMut(String),
) -> Vec<LoadedContext> {
    let matchers = ContextMatcher::compile(config);
    let pending = |entry: &str| {
        generation == StubGeneration::Pending
            && entry.strip_prefix('@').is_some_and(|name| {
                config
                    .stubs
                    .generate()
                    .is_some_and(|g| g.systems.contains_key(name))
            })
    };
    config
        .context
        .values()
        .zip(matchers)
        .map(|(ctx, matcher)| {
            let args = load_context_args(&matcher.name, ctx, config_dir, registry, &pending, warn);
            LoadedContext { matcher, args }
        })
        .collect()
}

fn load_context_args(
    name: &str,
    ctx: &ContextConfig,
    config_dir: &Path,
    registry: &mut TypeAliasRegistry,
    pending: &dyn Fn(&str) -> bool,
    warn: &mut dyn FnMut(String),
) -> Arc<HashMap<SmolStr, ParsedTy>> {
    let mut merged = HashMap::default();
    for entry in &ctx.stubs {
        match load_stub_entry(entry, config_dir, registry) {
            Ok(args) if ctx.stubs.len() == 1 => return args,
            Ok(args) => merged.extend(args.iter().map(|(k, v)| (k.clone(), v.clone()))),
            Err(_) if pending(entry) => {
                log::info!("Context '{name}' stub '{entry}' pending stub generation")
            }
            Err(e) => warn(format!(
                "Failed to load context '{name}' stub '{entry}': {e}"
            )),
        }
    }
    Arc::new(merged)
}

/// Compile patterns, skipping invalid ones. `*` does not cross `/`.
pub fn glob_set(patterns: &[String]) -> globset::GlobSet {
    let mut builder = globset::GlobSetBuilder::new();
    for pattern in patterns {
        if let Ok(glob) = globset::GlobBuilder::new(pattern)
            .literal_separator(true)
            .build()
        {
            builder.add(glob);
        }
    }
    builder
        .build()
        .unwrap_or_else(|_| globset::GlobSet::empty())
}

/// The first loaded context whose globs match `file_path`.
pub fn context_for_file<'a>(
    file_path: &Path,
    config_dir: &Path,
    contexts: &'a [LoadedContext],
) -> Option<&'a LoadedContext> {
    contexts
        .iter()
        .find(|ctx| ctx.matcher.matches(file_path, config_dir))
}

/// Expand the `[project] includes` glob patterns into concrete file paths.
///
/// Patterns are relative to `config_dir` (the directory containing tix.toml).
/// Returns deduplicated paths. Uses a recursive directory walk + globset
/// matching (no extra `glob` crate dependency).
pub fn resolve_include_globs(config: &ProjectConfig, config_dir: &Path) -> Vec<PathBuf> {
    ProjectMatcher::new(config, config_dir)
        .map(|m| m.walk())
        .unwrap_or_default()
}

/// Compiled `[project]` includes/excludes, rooted at the tix.toml directory.
#[derive(Debug)]
pub struct ProjectMatcher {
    root: PathBuf,
    includes: globset::GlobSet,
    gitignore: GitignoreMode,
    excludes: Option<globset::GlobSet>,
    /// Literal leading directories of each include pattern: the walk never
    /// leaves them.
    bases: Vec<(PathBuf, Reach)>,
}

/// Which directories an include pattern can match files in, relative to its
/// literal base directory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// Only the base itself (`lib/*.nix`).
    Base,
    /// The base and anything below it (`lib/**/*.nix`, `lib/*/x.nix`).
    Below,
}

impl ProjectMatcher {
    /// `None` when the config has no `[project] includes`.
    pub fn new(config: &ProjectConfig, config_dir: &Path) -> Option<Self> {
        let section = match config.project {
            Some(ref p) if !p.includes.is_empty() => p,
            _ => return None,
        };

        // Build a combined GlobSet from all patterns.
        let mut builder = globset::GlobSetBuilder::new();
        for pattern in &section.includes {
            match globset::GlobBuilder::new(pattern)
                .literal_separator(true)
                .build()
            {
                Ok(glob) => {
                    builder.add(glob);
                }
                Err(e) => {
                    log::warn!("Invalid includes glob pattern '{pattern}': {e}");
                }
            }
        }
        let includes = match builder.build() {
            Ok(gs) => gs,
            Err(e) => {
                log::warn!("Failed to build glob set: {e}");
                return None;
            }
        };

        // Build an exclude GlobSet from `[project] exclude` patterns so that
        // excluded files (e.g. `**/Cargo.nix`) are never returned even when
        // matched by `analyze` globs.
        let excludes = if !section.excludes.is_empty() {
            let mut exc_builder = globset::GlobSetBuilder::new();
            for pattern in &section.excludes {
                if let Ok(glob) = globset::GlobBuilder::new(pattern)
                    .literal_separator(true)
                    .build()
                {
                    exc_builder.add(glob);
                }
            }
            exc_builder.build().ok()
        } else {
            None
        };

        Some(Self {
            root: config_dir.to_path_buf(),
            includes,
            excludes,
            gitignore: section.gitignore,
            bases: section.includes.iter().map(|p| literal_base(p)).collect(),
        })
    }

    /// Walk the config directory recursively, collecting matching .nix files
    /// (canonicalized).
    pub fn walk(&self) -> Vec<PathBuf> {
        let mut paths = Vec::new();
        let mut seen = std::collections::HashSet::default();
        let mut ignores = GitIgnores::at(&self.root, self.gitignore);
        walk_dir_matching(self, &self.root, &mut ignores, &mut seen, &mut paths);
        paths
    }

    /// Whether some include pattern could match a file under the directory
    /// `relative` (relative to the root).
    pub fn may_contain(&self, relative: &Path) -> bool {
        self.bases.iter().any(|(base, reach)| {
            base.starts_with(relative) || (*reach == Reach::Below && relative.starts_with(base))
        })
    }

    /// Whether the walk would yield `path` if it were a .nix file on disk:
    /// included, and neither it nor a directory between it and the root is
    /// excluded or gitignored. Only the existence check is left to the caller.
    pub fn matches(&self, path: &Path) -> bool {
        if path.extension().is_none_or(|e| e != "nix") {
            return false;
        }
        let root = self
            .root
            .canonicalize()
            .unwrap_or_else(|_| self.root.clone());
        let Some((base, relative)) = [root.as_path(), self.root.as_path()]
            .into_iter()
            .find_map(|base| Some((base, path.strip_prefix(base).ok()?)))
        else {
            return false;
        };

        if let Some(ref excludes) = self.excludes {
            let mut prefix = PathBuf::new();
            for component in relative.components() {
                prefix.push(component);
                if excludes.is_match(&prefix) {
                    return false;
                }
            }
        }
        self.includes.is_match(relative) && !gitignore::is_ignored(base, relative, self.gitignore)
    }
}

/// Directory components of `pattern` before the first glob metacharacter,
/// and whether matches can lie below them. The last component is a file
/// pattern; with `literal_separator`, it never crosses a `/`, except a
/// trailing `**`, which matches at any depth.
fn literal_base(pattern: &str) -> (PathBuf, Reach) {
    const GLOB_META: &[char] = &['*', '?', '[', '{'];
    const GLOBSTAR: &str = "**";
    let parts: Vec<&str> = pattern.split('/').collect();
    let dirs = &parts[..parts.len().saturating_sub(1)];
    let literal = dirs.iter().take_while(|c| !c.contains(GLOB_META)).count();
    let reach = if literal == dirs.len() && parts.last() != Some(&GLOBSTAR) {
        Reach::Base
    } else {
        Reach::Below
    };
    (dirs[..literal].iter().collect(), reach)
}

/// Recursively walk `dir`, matching files against the matcher's globs using
/// paths relative to its root, and skipping gitignored entries. Directory
/// symlinks are not followed (circular ones would loop); file symlinks are.
fn walk_dir_matching(
    matcher: &ProjectMatcher,
    dir: &Path,
    ignores: &mut GitIgnores,
    seen: &mut std::collections::HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) {
    let root = &matcher.root;
    let glob_set = &matcher.includes;
    let exclude_set = &matcher.excludes;
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return,
    };

    for entry in entries.flatten() {
        let path = entry.path();
        // `file_type` does not follow symlinks.
        let is_real_dir = entry.file_type().is_ok_and(|t| t.is_dir());
        if is_real_dir {
            // Skip excluded directories.
            if let Some(ref gs) = exclude_set {
                let relative = path.strip_prefix(root).unwrap_or(&path);
                if gs.is_match(relative) {
                    continue;
                }
            }
            if !matcher.may_contain(path.strip_prefix(root).unwrap_or(&path)) {
                continue;
            }
            if ignores.ignores(&path, EntryKind::Dir) {
                continue;
            }
            let entered = ignores.enter(&path);
            walk_dir_matching(matcher, &path, ignores, seen, out);
            if entered {
                ignores.leave();
            }
        } else if path.is_file() && path.extension().is_some_and(|e| e == "nix") {
            let relative = path.strip_prefix(root).unwrap_or(&path);
            // Skip excluded files.
            if let Some(ref gs) = exclude_set {
                if gs.is_match(relative) {
                    continue;
                }
            }
            if glob_set.is_match(relative) && !ignores.ignores(&path, EntryKind::File) {
                // Canonicalize so background-queue paths match uri_to_path()
                // (which also canonicalizes). Without this, symlinked dirs
                // like /etc/nixos → /home/user/config produce different URIs
                // for background vs user-triggered analysis, causing stale
                // diagnostics that are never cleared.
                let canonical = path.canonicalize().unwrap_or(path);
                if seen.insert(canonical.clone()) {
                    out.push(canonical);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn config_with_includes(patterns: Vec<&str>) -> ProjectConfig {
        ProjectConfig {
            project: Some(ProjectSection {
                includes: patterns.into_iter().map(String::from).collect(),
                ..Default::default()
            }),
            ..Default::default()
        }
    }

    #[test]
    fn walk_skips_dirs_no_include_can_reach() {
        let config = config_with_includes(vec!["lib/**/*.nix", "pkgs/top/*.nix", "x.nix"]);
        let m = ProjectMatcher::new(&config, Path::new("/proj")).unwrap();

        for reachable in ["lib", "lib/a/b", "pkgs", "pkgs/top"] {
            assert!(m.may_contain(Path::new(reachable)), "{reachable}");
        }
        for pruned in ["nixos", "pkgs/other", "pkgs/top/deeper", "libx"] {
            assert!(!m.may_contain(Path::new(pruned)), "{pruned}");
        }

        let anywhere = config_with_includes(vec!["**/*.nix"]);
        let m = ProjectMatcher::new(&anywhere, Path::new("/proj")).unwrap();
        assert!(m.may_contain(Path::new("deep/dir")));
    }

    /// Regression: a trailing `**` matches files at any depth, so the walk
    /// must descend below the base.
    #[test]
    fn walk_follows_trailing_globstar() {
        let dir = tempfile::tempdir().unwrap();
        let deep = dir.path().join("lib/a");
        std::fs::create_dir_all(&deep).unwrap();
        std::fs::write(deep.join("b.nix"), "1").unwrap();

        for pattern in ["lib/**", "**"] {
            let config = config_with_includes(vec![pattern]);
            let paths = resolve_include_globs(&config, dir.path());
            assert_eq!(paths.len(), 1, "{pattern}: {paths:?}");
        }
    }

    /// Regression: circular directory symlinks made the walk loop (two
    /// self-links give 2^40 paths before the kernel's symlink limit).
    #[test]
    fn walk_skips_circular_dir_symlinks() {
        const WALK_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(10);

        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("a.nix"), "1").unwrap();
        std::os::unix::fs::symlink(dir.path(), dir.path().join("loop1")).unwrap();
        std::os::unix::fs::symlink(dir.path(), dir.path().join("loop2")).unwrap();

        let config = config_with_includes(vec!["**/*.nix"]);
        let root = dir.path().to_path_buf();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = tx.send(resolve_include_globs(&config, &root));
        });

        let paths = rx
            .recv_timeout(WALK_TIMEOUT)
            .expect("walk should terminate");
        assert_eq!(paths.len(), 1, "{paths:?}");
    }

    #[test]
    fn empty_includes_returns_empty() {
        let config = ProjectConfig::default();
        let dir = tempfile::tempdir().unwrap();
        let result = resolve_include_globs(&config, dir.path());
        assert!(result.is_empty());
    }

    #[test]
    fn single_glob_matches_files() {
        let dir = tempfile::tempdir().unwrap();
        let lib_dir = dir.path().join("lib");
        std::fs::create_dir(&lib_dir).unwrap();
        std::fs::write(lib_dir.join("strings.nix"), "42").unwrap();
        std::fs::write(lib_dir.join("lists.nix"), "42").unwrap();
        // Non-.nix file should not match.
        std::fs::write(lib_dir.join("README.md"), "hello").unwrap();

        let config = config_with_includes(vec!["lib/*.nix"]);
        let result = resolve_include_globs(&config, dir.path());
        assert_eq!(result.len(), 2, "should match both .nix files");
    }

    #[test]
    fn single_glob_does_not_cross_directories() {
        let dir = tempfile::tempdir().unwrap();
        let lib_dir = dir.path().join("lib");
        let sub_dir = lib_dir.join("sub");
        std::fs::create_dir_all(&sub_dir).unwrap();
        std::fs::write(lib_dir.join("top.nix"), "42").unwrap();
        std::fs::write(sub_dir.join("deep.nix"), "42").unwrap();

        // lib/*.nix should NOT match lib/sub/deep.nix.
        let config = config_with_includes(vec!["lib/*.nix"]);
        let result = resolve_include_globs(&config, dir.path());
        assert_eq!(result.len(), 1, "should only match top-level lib/ files");
        assert!(result[0].ends_with("top.nix"));
    }

    #[test]
    fn includes_respects_project_excludes() {
        let dir = tempfile::tempdir().unwrap();
        let lib_dir = dir.path().join("lib");
        std::fs::create_dir(&lib_dir).unwrap();
        std::fs::write(lib_dir.join("strings.nix"), "42").unwrap();
        std::fs::write(lib_dir.join("Cargo.nix"), "42").unwrap();
        std::fs::write(dir.path().join("default.nix"), "42").unwrap();
        std::fs::write(dir.path().join("Cargo.nix"), "42").unwrap();

        let config = ProjectConfig {
            project: Some(ProjectSection {
                includes: vec!["**/*.nix".to_string()],
                excludes: vec!["**/Cargo.nix".to_string()],
                ..Default::default()
            }),
            ..Default::default()
        };
        let result = resolve_include_globs(&config, dir.path());
        // Cargo.nix files should be excluded even though **/*.nix matches them.
        assert_eq!(result.len(), 2, "should exclude both Cargo.nix files");
        assert!(
            result.iter().all(|p| !p.ends_with("Cargo.nix")),
            "no Cargo.nix should be in the results: {:?}",
            result
        );
    }

    /// Write `contents` to `root/relative`, creating its directories.
    fn write_file(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, contents).unwrap();
    }

    fn relative_paths(root: &Path, paths: &[PathBuf]) -> Vec<String> {
        let root = root.canonicalize().unwrap();
        let mut names: Vec<String> = paths
            .iter()
            .map(|p| p.strip_prefix(&root).unwrap().display().to_string())
            .collect();
        names.sort();
        names
    }

    /// Regression: a gitignored scratch dir holding a worktree of the repo
    /// was walked, doubling the project files.
    #[test]
    fn walk_skips_gitignored_paths() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write_file(root, ".gitignore", "scratch/\n");
        write_file(root, "a.nix", "1");
        write_file(root, "scratch/worktree/a.nix", "1");
        write_file(root, "lib/.gitignore", "generated.nix\n");
        write_file(root, "lib/strings.nix", "1");
        write_file(root, "lib/generated.nix", "1");

        let config = config_with_includes(vec!["**/*.nix"]);
        let paths = resolve_include_globs(&config, root);
        assert_eq!(relative_paths(root, &paths), ["a.nix", "lib/strings.nix"]);
    }

    /// A tix.toml below the repository root still gets the root's rules.
    #[test]
    fn walk_reads_gitignore_above_root() {
        let dir = tempfile::tempdir().unwrap();
        let repo = dir.path();
        std::fs::create_dir(repo.join(".git")).unwrap();
        write_file(repo, ".gitignore", "nix/scratch/\n");
        write_file(repo, "nix/a.nix", "1");
        write_file(repo, "nix/scratch/b.nix", "1");

        let project = repo.join("nix");
        let config = config_with_includes(vec!["**/*.nix"]);
        let paths = resolve_include_globs(&config, &project);
        assert_eq!(relative_paths(&project, &paths), ["a.nix"]);
    }

    /// `gitignore = false` walks gitignored paths again.
    #[test]
    fn gitignore_off_keeps_ignored_paths() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        write_file(&root, ".gitignore", "scratch/\n");
        write_file(&root, "a.nix", "1");
        write_file(&root, "scratch/b.nix", "1");

        let config: ProjectConfig = toml::from_str(
            r#"
[project]
includes = ["**/*.nix"]
gitignore = false
"#,
        )
        .unwrap();
        let m = ProjectMatcher::new(&config, &root).unwrap();
        assert_eq!(relative_paths(&root, &m.walk()), ["a.nix", "scratch/b.nix"]);
        assert!(m.matches(&root.join("scratch/b.nix")));
    }

    /// The watcher path check must agree with the walk, also for files that
    /// no longer exist.
    #[test]
    fn matches_skips_gitignored_paths() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        write_file(&root, ".gitignore", "scratch/\n");
        write_file(&root, "lib/.gitignore", "generated.nix\n");

        let config = config_with_includes(vec!["**/*.nix"]);
        let m = ProjectMatcher::new(&config, &root).unwrap();
        assert!(m.matches(&root.join("a.nix")));
        assert!(m.matches(&root.join("lib/strings.nix")));
        assert!(!m.matches(&root.join("scratch/worktree/a.nix")));
        assert!(!m.matches(&root.join("lib/generated.nix")));
    }

    #[test]
    fn double_star_matches_deep_files() {
        let dir = tempfile::tempdir().unwrap();
        let lib_dir = dir.path().join("lib");
        let sub_dir = lib_dir.join("sub");
        std::fs::create_dir_all(&sub_dir).unwrap();
        std::fs::write(lib_dir.join("top.nix"), "42").unwrap();
        std::fs::write(sub_dir.join("deep.nix"), "42").unwrap();

        let config = config_with_includes(vec!["lib/**/*.nix"]);
        let result = resolve_include_globs(&config, dir.path());
        assert_eq!(result.len(), 2, "** should match files at any depth");
    }

    #[test]
    fn invalid_pattern_is_skipped() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("test.nix"), "42").unwrap();

        // An invalid glob pattern should be skipped (logged as warning),
        // not crash.
        let config = config_with_includes(vec!["[invalid"]);
        let result = resolve_include_globs(&config, dir.path());
        assert!(
            result.is_empty(),
            "invalid pattern should not match anything"
        );
    }

    #[test]
    fn context_exclude_defaults_to_empty() {
        let toml_str = r#"
            [context.nixos]
            includes = ["modules/**/*.nix"]
            stubs = ["@nixos"]
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        assert!(config.context["nixos"].excludes.is_empty());
    }

    #[test]
    fn context_exclude_parses_when_present() {
        let toml_str = r#"
            [context.nixos]
            includes = ["common/**/*.nix", "hosts/**/*.nix"]
            excludes = ["common/homemanager/**/*.nix", "common/default.nix"]
            stubs = ["@nixos"]
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        assert_eq!(
            config.context["nixos"].excludes,
            vec!["common/homemanager/**/*.nix", "common/default.nix"]
        );
    }

    #[test]
    fn resolve_context_respects_exclude() {
        let toml_str = r#"
            [context.nixos]
            includes = ["common/**/*.nix"]
            excludes = ["common/homemanager/**/*.nix"]
            stubs = ["@nixos"]

            [context.home]
            includes = ["common/homemanager/**/*.nix"]
            stubs = ["@home-manager"]
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let contexts = load_test_contexts(&config);

        // A file in common/ should match nixos context.
        let direct = Path::new("common/programs.nix");
        let args = &context_for_file(direct, Path::new("."), &contexts)
            .expect("should match")
            .args;
        assert!(
            args.contains_key("modulesPath"),
            "common/programs.nix should match nixos context, got keys: {:?}",
            args.keys().collect::<Vec<_>>()
        );

        // A file in common/homemanager/ should NOT match nixos (excluded),
        // but should fall through to the home-manager context.
        let nested = Path::new("common/homemanager/default.nix");
        let args = &context_for_file(nested, Path::new("."), &contexts)
            .expect("should match")
            .args;
        assert!(
            args.contains_key("osConfig"),
            "common/homemanager/default.nix should match home-manager context (has osConfig), got keys: {:?}",
            args.keys().collect::<Vec<_>>()
        );
    }

    fn load_test_contexts(config: &ProjectConfig) -> Vec<LoadedContext> {
        let mut registry = lang_check::aliases::TypeAliasRegistry::with_builtins();
        load_contexts(
            config,
            Path::new("."),
            &mut registry,
            StubGeneration::Settled,
            &mut |w| panic!("unexpected warning: {w}"),
        )
    }

    /// tix.toml with several contexts matching every file: the first declared
    /// (`zeta`, home-manager) must win regardless of name or hash order.
    const OVERLAPPING_CONTEXTS_TOML: &str = r#"
        [context.zeta]
        includes = ["**/*.nix"]
        stubs = ["@home-manager"]

        [context.a0]
        includes = ["**/*.nix"]
        stubs = ["@nixos"]

        [context.a1]
        includes = ["**/*.nix"]
        stubs = ["@nixos"]

        [context.a2]
        includes = ["**/*.nix"]
        stubs = ["@nixos"]

        [context.a3]
        includes = ["**/*.nix"]
        stubs = ["@nixos"]

        [context.a4]
        includes = ["**/*.nix"]
        stubs = ["@nixos"]

        [context.a5]
        includes = ["**/*.nix"]
        stubs = ["@nixos"]
    "#;

    #[test]
    fn context_first_declared_wins() {
        let config: ProjectConfig = toml::from_str(OVERLAPPING_CONTEXTS_TOML).expect("parse error");
        let file = Path::new("modules/foo.nix");
        let root = Path::new(".");

        let names: Vec<_> = config.context.keys().map(String::as_str).collect();
        assert_eq!(names, ["zeta", "a0", "a1", "a2", "a3", "a4", "a5"]);

        let contexts = load_test_contexts(&config);
        let ctx = context_for_file(file, root, &contexts).expect("should match");
        assert_eq!(ctx.matcher.name, "zeta");
        assert!(
            ctx.args.contains_key("osConfig"),
            "context_for_file picked a non-first context"
        );
    }

    #[test]
    fn diagnostics_section_parses() {
        let toml_str = r#"
            [diagnostics]
            unknown_type = "warning"
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let diag = config
            .diagnostics
            .expect("diagnostics section should exist");
        assert_eq!(
            diag.unknown_type,
            Some(crate::config::DiagnosticLevel::Warning)
        );
    }

    #[test]
    fn diagnostics_suppress_and_excluded_files_parse() {
        let toml_str = r#"
            [diagnostics]
            suppress = ["unused-binding", "E013"]
            excluded_files = ["generated/**"]
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let diag = config.diagnostics.expect("diagnostics section");
        assert_eq!(diag.suppress, ["unused-binding", "E013"]);
        assert_eq!(diag.excluded_files, ["generated/**"]);
    }

    #[test]
    fn diagnostic_filter_matches_codes_names_and_files() {
        let dir = Path::new("/proj");
        let filter = DiagnosticFilter::new(
            &["unresolved-name".into(), "E006".into()],
            &[rooted(Some(dir), "gen/**")],
        );
        assert!(filter.suppresses("E005"));
        assert!(filter.suppresses("E006"));
        assert!(!filter.suppresses("E001"));
        assert!(filter.excludes(Path::new("/proj/gen/a/b.nix")));
        assert!(!filter.excludes(Path::new("/proj/src/gen/b.nix")));
        assert!(!filter.excludes(Path::new("/proj/main.nix")));
    }

    #[test]
    fn inference_section_parses() {
        let toml = "[inference]\ncheck_generated = true\nbinding_budget = 500";
        let config: ProjectConfig = toml::from_str(toml).expect("parse error");
        let limits = config.inference.limits();
        assert_eq!(limits.generated, lang_check::GeneratedFiles::Check);
        assert_eq!(limits.binding_budget, 500);
    }

    #[test]
    fn inference_section_defaults() {
        let config: ProjectConfig = toml::from_str("").expect("parse error");
        assert_eq!(
            config.inference.limits(),
            lang_check::InferenceLimits::default()
        );
    }

    #[test]
    fn diagnostics_section_defaults_to_none() {
        let config: ProjectConfig = toml::from_str("").expect("parse error");
        assert!(config.diagnostics.is_none());
    }

    /// Regression test: symlinked directories should produce canonical paths
    /// so that background analysis diagnostics match uri_to_path() paths.
    /// Without canonicalization, stale timeout diagnostics persist because
    /// the editor sees two different URIs for the same file.
    #[cfg(unix)]
    #[test]
    fn symlinked_dir_returns_canonical_paths() {
        let dir = tempfile::tempdir().unwrap();
        // Create actual directory with a .nix file.
        let real_dir = dir.path().join("real");
        std::fs::create_dir(&real_dir).unwrap();
        std::fs::write(real_dir.join("config.nix"), "42").unwrap();
        // Create a symlink pointing to the real directory.
        let link = dir.path().join("link");
        std::os::unix::fs::symlink(&real_dir, &link).unwrap();

        let config = config_with_includes(vec!["*.nix"]);
        // Resolve starting from the symlink path.
        let result = resolve_include_globs(&config, &link);
        assert_eq!(result.len(), 1);
        // The returned path should be canonical (through real_dir, not link).
        let canonical_real = real_dir.canonicalize().unwrap();
        assert_eq!(
            result[0],
            canonical_real.join("config.nix"),
            "paths should be canonicalized to match uri_to_path()"
        );
    }

    #[test]
    fn diagnostics_section_off() {
        let toml_str = r#"
            [diagnostics]
            unknown_type = "off"
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let diag = config
            .diagnostics
            .expect("diagnostics section should exist");
        assert_eq!(diag.unknown_type, Some(crate::config::DiagnosticLevel::Off));
    }

    // =========================================================================
    // StubsConfig parsing tests
    // =========================================================================

    #[test]
    fn stubs_array_backward_compat() {
        let toml_str = r#"stubs = ["./stubs", "./extra.tix"]"#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        assert_eq!(config.stubs.paths(), &["./stubs", "./extra.tix"]);
        assert!(config.stubs.generate().is_none());
    }

    #[test]
    fn stubs_table_with_paths_and_generate() {
        let toml_str = r#"
            [stubs]
            paths = ["./my-stubs/"]

            [stubs.generate]
            nixpkgs = "/nix/store/abc-nixpkgs-src"
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        assert_eq!(config.stubs.paths(), &["./my-stubs/"]);
        let gen = config.stubs.generate().expect("generate should be present");
        assert!(
            matches!(&gen.nixpkgs, Some(NixSource::Path(p)) if p == "/nix/store/abc-nixpkgs-src")
        );
        assert!(gen.home_manager.is_none());
    }

    #[test]
    fn stubs_generate_with_expr() {
        let toml_str = r#"
            [stubs.generate]
            nixpkgs = { expr = "(builtins.getFlake (toString ./.)).inputs.nixpkgs" }
            home-manager = { expr = "(builtins.getFlake (toString ./.)).inputs.home-manager" }
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        assert!(config.stubs.paths().is_empty());
        let gen = config.stubs.generate().expect("generate should be present");
        assert!(
            matches!(&gen.nixpkgs, Some(NixSource::Expr { expr }) if expr.contains("getFlake"))
        );
        assert!(
            matches!(&gen.home_manager, Some(NixSource::Expr { expr }) if expr.contains("home-manager"))
        );
    }

    #[test]
    fn stubs_generate_only_nixpkgs() {
        let toml_str = r#"
            [stubs.generate]
            nixpkgs = "/nix/store/abc-nixpkgs-src"
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let gen = config.stubs.generate().expect("generate should be present");
        assert!(gen.nixpkgs.is_some());
        assert!(gen.home_manager.is_none());
    }

    #[test]
    fn stubs_empty_default() {
        let config: ProjectConfig = toml::from_str("").expect("parse error");
        assert!(config.stubs.paths().is_empty());
        assert!(config.stubs.generate().is_none());
        assert!(config.stubs.is_empty());
    }

    #[test]
    fn stubs_generate_with_nixos_modules() {
        let toml_str = r#"
            [stubs.generate]
            nixpkgs = "/nix/store/abc-nixpkgs-src"
            nixos-modules = [
              "./modules/myproj.nix",
              { expr = "(builtins.getFlake (toString ./.)).nixosModules.default" },
            ]
            home-manager-modules = ["./hm/custom.nix"]
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let gen = config.stubs.generate().expect("generate should be present");

        assert_eq!(gen.nixos_modules.len(), 2);
        assert!(matches!(
            &gen.nixos_modules[0],
            ModuleSource::Path(p) if p == "./modules/myproj.nix"
        ));
        assert!(matches!(
            &gen.nixos_modules[1],
            ModuleSource::Expr { expr } if expr.contains("nixosModules.default")
        ));

        assert_eq!(gen.home_manager_modules.len(), 1);
        assert!(matches!(
            &gen.home_manager_modules[0],
            ModuleSource::Path(p) if p == "./hm/custom.nix"
        ));
    }

    #[test]
    fn stubs_generate_modules_default_empty() {
        let toml_str = r#"
            [stubs.generate]
            nixpkgs = "/nix/store/abc"
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let gen = config.stubs.generate().expect("generate should be present");
        assert!(gen.nixos_modules.is_empty());
        assert!(gen.home_manager_modules.is_empty());
        assert!(gen.systems.is_empty());
    }

    #[test]
    fn stubs_generate_custom_systems() {
        let toml_str = r#"
            [stubs.generate]
            nixpkgs = "/nix/store/abc"

            [stubs.generate.systems.flake-parts]
            options_expr = "(builtins.getFlake (toString ./.)).inputs.flake-parts.lib.evalFlakeModule {} {}"
            context_args = ["config", "inputs", "self"]

            [stubs.generate.systems.devenv]
            options_expr = "(import ./devenv-opts.nix)"
        "#;
        let config: ProjectConfig = toml::from_str(toml_str).expect("parse error");
        let gen = config.stubs.generate().expect("generate should be present");

        assert_eq!(gen.systems.len(), 2);

        let fp = gen.systems.get("flake-parts").expect("flake-parts");
        assert!(fp.options_expr.contains("evalFlakeModule"));
        assert_eq!(fp.context_args, vec!["config", "inputs", "self"]);

        let de = gen.systems.get("devenv").expect("devenv");
        assert!(de.options_expr.contains("devenv-opts"));
        assert!(de.context_args.is_empty()); // default
    }

    const CUSTOM_SYSTEM_CONTEXT_TOML: &str = r#"
        [stubs.generate.systems.demo]
        options_expr = "{}"

        [context.demo]
        includes = ["mod.nix"]
        stubs = ["@demo"]
    "#;

    fn context_warnings(generation: StubGeneration) -> Vec<String> {
        let config: ProjectConfig = toml::from_str(CUSTOM_SYSTEM_CONTEXT_TOML).unwrap();
        let mut registry = lang_check::aliases::TypeAliasRegistry::with_builtins();
        let mut warnings = Vec::new();
        load_contexts(
            &config,
            Path::new("."),
            &mut registry,
            generation,
            &mut |w| warnings.push(w),
        );
        warnings
    }

    /// `@demo` comes from `[stubs.generate.systems.demo]`; missing while
    /// generation runs is expected.
    #[test]
    fn generated_context_pending_no_warning() {
        assert_eq!(
            context_warnings(StubGeneration::Pending),
            Vec::<String>::new()
        );
    }

    #[test]
    fn generated_context_settled_missing_warns() {
        let warnings = context_warnings(StubGeneration::Settled);
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(warnings[0].contains("@demo"), "{warnings:?}");
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use hegel::generators;
    use hegel::TestCase;

    const DIRS: &[&str] = &["a", "b"];
    const FILES: &[&str] = &["x.nix", "y.nix"];
    const RULES: &[&str] = &["a/", "/b", "x.nix", "!x.nix", "b/*.nix", "*", "!a/", "a"];
    const MAX_DEPTH: usize = 3;
    const MAX_FILES: usize = 12;
    const MAX_GITIGNORES: usize = 4;
    const MAX_RULES: usize = 3;

    fn dir_path(tc: &TestCase) -> PathBuf {
        let depth = tc.draw(generators::integers::<usize>().max_value(MAX_DEPTH));
        (0..depth)
            .map(|_| tc.draw(generators::sampled_from(DIRS.to_vec())))
            .collect()
    }

    /// The walk yields exactly the .nix files on disk that `matches` accepts.
    #[hegel::test]
    fn walk_agrees_with_matches(tc: TestCase) {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();

        let n_files = tc.draw(generators::integers::<usize>().max_value(MAX_FILES));
        let mut files = HashSet::default();
        for _ in 0..n_files {
            let file = dir_path(&tc).join(tc.draw(generators::sampled_from(FILES.to_vec())));
            let path = root.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, "1").unwrap();
            files.insert(path);
        }

        let n_gitignores = tc.draw(generators::integers::<usize>().max_value(MAX_GITIGNORES));
        for _ in 0..n_gitignores {
            let rules: Vec<&str> = tc.draw(
                generators::vecs(generators::sampled_from(RULES.to_vec())).max_size(MAX_RULES),
            );
            let dir = root.join(dir_path(&tc));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join(".gitignore"), rules.join("\n")).unwrap();
        }

        let config = ProjectConfig {
            project: Some(ProjectSection {
                includes: vec!["**/*.nix".to_string()],
                ..Default::default()
            }),
            ..Default::default()
        };
        let matcher = ProjectMatcher::new(&config, &root).unwrap();
        let walked: HashSet<PathBuf> = matcher.walk().into_iter().collect();
        let matched: HashSet<PathBuf> = files.into_iter().filter(|f| matcher.matches(f)).collect();
        assert_eq!(walked, matched);
    }
}
