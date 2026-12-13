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

/// Resolve context args for a file based on `tix.toml` context definitions.
///
/// When a context has a single stub entry, the returned `Arc` shares the
/// cached allocation from the registry — no deep clone of potentially large
/// context maps (e.g. 24K entries for pkgs.tix).
pub fn resolve_context_for_file(
    file_path: &Path,
    config: &ProjectConfig,
    config_dir: &Path,
    registry: &mut TypeAliasRegistry,
) -> Result<Arc<HashMap<SmolStr, ParsedTy>>, Box<dyn std::error::Error>> {
    let relative = file_path.strip_prefix(config_dir).unwrap_or(file_path);

    for ctx in config.context.values() {
        let matched = ctx.includes.iter().any(|pattern| {
            globset::GlobBuilder::new(pattern)
                .literal_separator(true)
                .build()
                .ok()
                .and_then(|g| g.compile_matcher().is_match(relative).then_some(()))
                .is_some()
        });

        let excluded = matched
            && ctx.excludes.iter().any(|pattern| {
                globset::GlobBuilder::new(pattern)
                    .literal_separator(true)
                    .build()
                    .ok()
                    .and_then(|g| g.compile_matcher().is_match(relative).then_some(()))
                    .is_some()
            });

        if matched && !excluded {
            // Fast path: single stub entry — return the Arc directly without
            // allocating a merge HashMap.
            if ctx.stubs.len() == 1 {
                return load_stub_entry(&ctx.stubs[0], config_dir, registry);
            }

            // Multi-stub: merge all entries into a new HashMap. Later
            // entries override earlier ones on name collisions — users
            // rely on this to refine opaque types from a generated stub
            // (e.g. `["@flake-parts", "./extras.tix"]` to give precise
            // types to args the generator doesn't know about).
            let mut merged = HashMap::default();
            for stub_entry in &ctx.stubs {
                match load_stub_entry(stub_entry, config_dir, registry) {
                    Ok(args) => merged.extend(args.iter().map(|(k, v)| (k.clone(), v.clone()))),
                    Err(e) => log::warn!("Failed to load context stub '{stub_entry}': {e}"),
                }
            }
            return Ok(Arc::new(merged));
        }
    }

    Ok(Arc::default())
}

/// A `[context.*]` entry with its stubs loaded and its globs compiled, so
/// matching a file against it needs no registry mutation.
#[derive(Debug)]
pub struct LoadedContext {
    includes: globset::GlobSet,
    excludes: globset::GlobSet,
    pub args: Arc<HashMap<SmolStr, ParsedTy>>,
}

/// Load every context's stubs up front. Mirrors the per-file stub loading of
/// [`resolve_context_for_file`]: a failing single-stub context yields no args,
/// a failing entry of a multi-stub context is skipped.
pub fn load_contexts(
    config: &ProjectConfig,
    config_dir: &Path,
    registry: &mut TypeAliasRegistry,
) -> Vec<LoadedContext> {
    config
        .context
        .iter()
        .map(|(name, ctx)| {
            let mut merged = HashMap::default();
            for entry in &ctx.stubs {
                match load_stub_entry(entry, config_dir, registry) {
                    Ok(args) if ctx.stubs.len() == 1 => {
                        return context_globs(ctx, args);
                    }
                    Ok(args) => merged.extend(args.iter().map(|(k, v)| (k.clone(), v.clone()))),
                    Err(e) => log::warn!("Failed to load context '{name}' stub '{entry}': {e}"),
                }
            }
            context_globs(ctx, Arc::new(merged))
        })
        .collect()
}

fn context_globs(ctx: &ContextConfig, args: Arc<HashMap<SmolStr, ParsedTy>>) -> LoadedContext {
    LoadedContext {
        includes: glob_set(&ctx.includes),
        excludes: glob_set(&ctx.excludes),
        args,
    }
}

/// Compile patterns, skipping invalid ones (as `resolve_context_for_file` does).
fn glob_set(patterns: &[String]) -> globset::GlobSet {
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

/// The first loaded context whose globs match `file_path`. Pure: same order
/// and matching rules as [`resolve_context_for_file`].
pub fn context_for_file<'a>(
    file_path: &Path,
    config_dir: &Path,
    contexts: &'a [LoadedContext],
) -> Option<&'a LoadedContext> {
    let relative = file_path.strip_prefix(config_dir).unwrap_or(file_path);
    contexts
        .iter()
        .find(|ctx| ctx.includes.is_match(relative) && !ctx.excludes.is_match(relative))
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
            bases: section.includes.iter().map(|p| literal_base(p)).collect(),
        })
    }

    /// Walk the config directory recursively, collecting matching .nix files
    /// (canonicalized).
    pub fn walk(&self) -> Vec<PathBuf> {
        let mut paths = Vec::new();
        let mut seen = std::collections::HashSet::default();
        walk_dir_matching(self, &self.root, &mut seen, &mut paths);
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
    /// excluded. Only the existence check is left to the caller.
    pub fn matches(&self, path: &Path) -> bool {
        if path.extension().is_none_or(|e| e != "nix") {
            return false;
        }
        let root = self
            .root
            .canonicalize()
            .unwrap_or_else(|_| self.root.clone());
        let Some(relative) = path
            .strip_prefix(&root)
            .ok()
            .or_else(|| path.strip_prefix(&self.root).ok())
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
        self.includes.is_match(relative)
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
/// paths relative to its root. Directory symlinks are not followed (circular
/// ones would loop); file symlinks are.
fn walk_dir_matching(
    matcher: &ProjectMatcher,
    dir: &Path,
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
            walk_dir_matching(matcher, &path, seen, out);
        } else if path.is_file() && path.extension().is_some_and(|e| e == "nix") {
            let relative = path.strip_prefix(root).unwrap_or(&path);
            // Skip excluded files.
            if let Some(ref gs) = exclude_set {
                if gs.is_match(relative) {
                    continue;
                }
            }
            if glob_set.is_match(relative) {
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
        let mut registry = lang_check::aliases::TypeAliasRegistry::with_builtins();

        // A file in common/ should match nixos context.
        let direct = Path::new("common/programs.nix");
        let args = resolve_context_for_file(direct, &config, Path::new("."), &mut registry)
            .expect("resolve error");
        assert!(
            args.contains_key("modulesPath"),
            "common/programs.nix should match nixos context, got keys: {:?}",
            args.keys().collect::<Vec<_>>()
        );

        // A file in common/homemanager/ should NOT match nixos (excluded),
        // but should fall through to the home-manager context.
        let nested = Path::new("common/homemanager/default.nix");
        let args = resolve_context_for_file(nested, &config, Path::new("."), &mut registry)
            .expect("resolve error");
        assert!(
            args.contains_key("osConfig"),
            "common/homemanager/default.nix should match home-manager context (has osConfig), got keys: {:?}",
            args.keys().collect::<Vec<_>>()
        );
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
        let mut registry = lang_check::aliases::TypeAliasRegistry::with_builtins();
        let file = Path::new("modules/foo.nix");
        let root = Path::new(".");

        let names: Vec<_> = config.context.keys().map(String::as_str).collect();
        assert_eq!(names, ["zeta", "a0", "a1", "a2", "a3", "a4", "a5"]);

        let args =
            resolve_context_for_file(file, &config, root, &mut registry).expect("resolve error");
        assert!(
            args.contains_key("osConfig"),
            "resolve picked a non-first context"
        );

        let contexts = load_contexts(&config, root, &mut registry);
        let ctx = context_for_file(file, root, &contexts).expect("should match");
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
}
