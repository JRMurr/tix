// ==============================================================================
// tix.toml Configuration
// ==============================================================================
//
// Re-exports shared tix.toml types from `tix_lsp::project_config` and adds
// CLI-specific file discovery logic (used by `tix check`).
//
// Example tix.toml:
//
// ```toml
// stubs = ["./stubs"]
//
// [context.nixos]
// includes = ["modules/**/*.nix", "nixos/**/*.nix"]
// stubs = ["@nixos"]
//
// [context.home]
// includes = ["home/**/*.nix"]
// stubs = ["@home-manager", "./stubs/home-extra.tix"]
// ```

use std::path::{Path, PathBuf};

// Re-export shared types so the rest of the CLI can use `config::TixConfig`, etc.
pub use tix_lsp::project_config::{find_config, load_config, resolve_context_for_file};

/// Type alias: the CLI historically called this `TixConfig` while the LSP
/// uses `ProjectConfig`. Same struct — tix.toml representation.
pub type TixConfig = tix_lsp::project_config::ProjectConfig;

// ==============================================================================
// File Discovery
// ==============================================================================

/// Hardcoded directory names to always skip during recursive walks.
/// These are skipped even when no `.gitignore` is present.
const SKIP_DIRS: &[&str] = &["node_modules", "result", ".direnv", "target"];

/// Discover `.nix` files to check under `root`.
///
/// If `[project] includes` globs are configured, only files matching those
/// patterns or a `[context.*]`'s globs are returned. Otherwise falls back to
/// walking all `.nix` files with exclude patterns, `.gitignore` rules, and
/// hardcoded ignores.
pub fn discover_all_nix_files(root: &Path, config: &TixConfig) -> Vec<PathBuf> {
    let exclude_set = build_exclude_set(config);

    // If [project] includes is specified, use those globs instead of walking
    // everything. This reduces checked files dramatically for projects that
    // only want a subset analyzed (e.g. 40 → 7 files).
    let mut files = tix_lsp::project_config::resolve_include_globs(config, root);
    if files.is_empty() {
        return walk_nix_files(root, &exclude_set);
    }

    // A context declares files tix knows how to type: check them too.
    if !config.context.is_empty() {
        let contexts = CompiledContexts::new(config);
        files.extend(
            walk_nix_files(root, &exclude_set)
                .into_iter()
                .filter(|f| contexts.find_matching(f, root).is_some()),
        );
        files.sort();
        files.dedup();
    }

    files
}

/// Build a GlobSet from the `[project] exclude` patterns.
fn build_exclude_set(config: &TixConfig) -> Option<globset::GlobSet> {
    let patterns: Vec<&str> = config
        .project
        .as_ref()
        .map(|p| p.excludes.iter().map(|s| s.as_str()).collect())
        .unwrap_or_default();

    if patterns.is_empty() {
        return None;
    }

    let mut builder = globset::GlobSetBuilder::new();
    for pattern in patterns {
        if let Ok(glob) = globset::GlobBuilder::new(pattern)
            .literal_separator(true)
            .build()
        {
            builder.add(glob);
        }
    }
    builder.build().ok()
}

/// Walk `root` collecting `.nix` files, respecting `.gitignore` rules.
///
/// Uses the `ignore` crate which handles `.gitignore`, `.git/info/exclude`,
/// and global gitignore automatically. Also applies hardcoded `SKIP_DIRS`
/// and any `[project] excludes` patterns from the config.
fn walk_nix_files(root: &Path, exclude_set: &Option<globset::GlobSet>) -> Vec<PathBuf> {
    use ignore::WalkBuilder;

    let mut builder = WalkBuilder::new(root);
    // Follow symlinks so that nixpkgs-test's symlinked work directory
    // (temp dir with symlinks into the nix store) is walked correctly.
    builder.follow_links(true);
    // Respect .gitignore (enabled by default, but be explicit).
    builder.git_ignore(true);
    builder.git_global(true);
    builder.git_exclude(true);
    // Don't need hidden files (dotfiles), but do need to enter dirs to find
    // .gitignore files — the ignore crate handles this correctly with
    // hidden(true) filtering only non-git-related hidden entries.
    builder.hidden(true);
    // Sort for deterministic output.
    builder.sort_by_file_name(|a, b| a.cmp(b));

    // Add hardcoded skip dirs as custom ignore rules.
    let mut overrides = ignore::overrides::OverrideBuilder::new(root);
    for dir in SKIP_DIRS {
        // The `!` prefix means "exclude" in override syntax.
        let _ = overrides.add(&format!("!{dir}/"));
    }
    if let Ok(built) = overrides.build() {
        builder.overrides(built);
    }

    let mut paths = Vec::new();
    for entry in builder.build().flatten() {
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        if path.extension().is_some_and(|e| e == "nix") {
            // Apply [project] excludes on top.
            if let Some(ref gs) = exclude_set {
                let relative = path.strip_prefix(root).unwrap_or(path);
                if gs.is_match(relative) {
                    continue;
                }
            }
            paths.push(path.to_path_buf());
        }
    }
    paths
}

/// Pre-compiled context glob patterns for efficient per-file matching.
/// Build once via `CompiledContexts::new()`, then call `find_matching()`
/// per file — avoids recompiling glob patterns on every call.
pub struct CompiledContexts {
    /// (context_name, includes_set, excludes_set)
    contexts: Vec<(String, globset::GlobSet, globset::GlobSet)>,
}

impl CompiledContexts {
    pub fn new(config: &TixConfig) -> Self {
        let contexts = config
            .context
            .iter()
            .map(|(name, ctx)| {
                let includes = compile_glob_set(&ctx.includes);
                let excludes = compile_glob_set(&ctx.excludes);
                (name.clone(), includes, excludes)
            })
            .collect();
        Self { contexts }
    }

    /// Check if a file path matches any context. Returns the context name
    /// if matched, or None.
    pub fn find_matching<'a>(&'a self, file_path: &Path, config_dir: &Path) -> Option<&'a str> {
        let relative = file_path.strip_prefix(config_dir).unwrap_or(file_path);
        for (name, includes, excludes) in &self.contexts {
            if includes.is_match(relative) && !excludes.is_match(relative) {
                return Some(name.as_str());
            }
        }
        None
    }
}

fn compile_glob_set(patterns: &[String]) -> globset::GlobSet {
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

#[cfg(test)]
mod tests {
    use super::*;
    use lang_check::aliases::TypeAliasRegistry;

    #[test]
    fn parse_minimal_config() {
        let toml_str = r#"
            stubs = ["./stubs"]
        "#;
        let config: TixConfig = toml::from_str(toml_str).expect("parse error");
        assert_eq!(config.stubs.paths(), &["./stubs"]);
        assert!(config.context.is_empty());
    }

    #[test]
    fn parse_config_with_contexts() {
        let toml_str = r#"
            stubs = ["./stubs"]

            [context.nixos]
            includes = ["modules/**/*.nix"]
            stubs = ["@nixos"]

            [context.home]
            includes = ["home/**/*.nix"]
            stubs = ["@home-manager", "./stubs/home.tix"]
        "#;
        let config: TixConfig = toml::from_str(toml_str).expect("parse error");
        assert_eq!(config.context.len(), 2);

        let nixos = &config.context["nixos"];
        assert_eq!(nixos.includes, vec!["modules/**/*.nix"]);
        assert_eq!(nixos.stubs, vec!["@nixos"]);

        let home = &config.context["home"];
        assert_eq!(home.includes, vec!["home/**/*.nix"]);
        assert_eq!(home.stubs, vec!["@home-manager", "./stubs/home.tix"]);
    }

    #[test]
    fn compiled_contexts_first_declared_wins() {
        let toml_str = r#"
            [context.zeta]
            includes = ["**/*.nix"]
            [context.a0]
            includes = ["**/*.nix"]
            [context.a1]
            includes = ["**/*.nix"]
            [context.a2]
            includes = ["**/*.nix"]
            [context.a3]
            includes = ["**/*.nix"]
            [context.a4]
            includes = ["**/*.nix"]
        "#;
        let config: TixConfig = toml::from_str(toml_str).expect("parse error");
        let contexts = CompiledContexts::new(&config);

        let name = contexts.find_matching(Path::new("modules/foo.nix"), Path::new("."));
        assert_eq!(name, Some("zeta"));
    }

    #[test]
    fn parse_empty_config() {
        let config: TixConfig = toml::from_str("").expect("parse error");
        assert!(config.stubs.is_empty());
        assert!(config.context.is_empty());
    }

    #[test]
    fn parse_config_with_project_section() {
        let toml_str = r#"
            stubs = ["./stubs"]
            [project]
            includes = ["lib/*.nix"]
            excludes = ["vendor/**", "result"]

            [context.nixos]
            includes = ["modules/**/*.nix"]
            stubs = ["@nixos"]
        "#;
        let config: TixConfig = toml::from_str(toml_str).expect("parse error");
        let project = config.project.as_ref().unwrap();
        assert_eq!(project.includes, vec!["lib/*.nix"]);
        assert_eq!(project.excludes, vec!["vendor/**", "result"]);
    }

    #[test]
    fn discover_nix_files_respects_excludes() {
        let dir = tempfile::tempdir().expect("create temp dir");
        let root = dir.path();

        // Create directory structure.
        std::fs::create_dir_all(root.join("modules")).unwrap();
        std::fs::create_dir_all(root.join("vendor/dep")).unwrap();
        std::fs::write(root.join("modules/foo.nix"), "42").unwrap();
        std::fs::write(root.join("vendor/dep/bar.nix"), "42").unwrap();
        std::fs::write(root.join("top.nix"), "42").unwrap();

        let config: TixConfig = toml::from_str(
            r#"
            [project]
            excludes = ["vendor/**"]
            "#,
        )
        .unwrap();

        let files = discover_all_nix_files(root, &config);
        let names: Vec<_> = files.iter().map(|p| p.file_name().unwrap()).collect();
        assert!(names.contains(&std::ffi::OsStr::new("foo.nix")));
        assert!(names.contains(&std::ffi::OsStr::new("top.nix")));
        assert!(
            !names.contains(&std::ffi::OsStr::new("bar.nix")),
            "vendor files should be excluded"
        );
    }

    #[test]
    fn discover_skips_hardcoded_dirs() {
        let dir = tempfile::tempdir().expect("create temp dir");
        let root = dir.path();

        std::fs::create_dir_all(root.join(".git")).unwrap();
        std::fs::create_dir_all(root.join("node_modules")).unwrap();
        std::fs::write(root.join(".git/config.nix"), "42").unwrap();
        std::fs::write(root.join("node_modules/pkg.nix"), "42").unwrap();
        std::fs::write(root.join("top.nix"), "42").unwrap();

        let config = TixConfig::default();
        let files = discover_all_nix_files(root, &config);
        assert_eq!(files.len(), 1);
        assert!(files[0].ends_with("top.nix"));
    }

    /// Regression: `discover_all_nix_files` should use `[project] includes` globs
    /// when configured, returning only matching files instead of walking everything.
    #[test]
    fn discover_respects_includes_globs() {
        let dir = tempfile::tempdir().expect("create temp dir");
        let root = dir.path();

        // Create directory structure with files inside and outside the includes pattern.
        std::fs::create_dir_all(root.join("nix")).unwrap();
        std::fs::create_dir_all(root.join("test/import")).unwrap();
        std::fs::write(root.join("nix/foo.nix"), "42").unwrap();
        std::fs::write(root.join("nix/bar.nix"), "42").unwrap();
        std::fs::write(root.join("test/import/lib.nix"), "42").unwrap();
        std::fs::write(root.join("untracked.nix"), "42").unwrap();

        let config: TixConfig = toml::from_str(
            r#"
            [project]
            includes = ["nix/*.nix", "test/import/lib.nix"]
            "#,
        )
        .unwrap();

        let files = discover_all_nix_files(root, &config);
        let names: Vec<_> = files
            .iter()
            .map(|p| p.strip_prefix(root).unwrap().to_str().unwrap())
            .collect();

        assert!(names.contains(&"nix/foo.nix"), "should include nix/foo.nix");
        assert!(names.contains(&"nix/bar.nix"), "should include nix/bar.nix");
        assert!(
            names.contains(&"test/import/lib.nix"),
            "should include test/import/lib.nix"
        );
        assert!(
            !names.iter().any(|n| n.contains("untracked")),
            "should NOT include untracked.nix outside includes globs, got: {names:?}"
        );
    }

    /// A context declares files tix knows how to type, so `tix check` checks
    /// them even when `[project] includes` doesn't list them.
    #[test]
    fn discover_adds_context_files_to_includes() {
        let dir = tempfile::tempdir().expect("create temp dir");
        let root = dir.path();

        std::fs::create_dir_all(root.join("lib")).unwrap();
        std::fs::create_dir_all(root.join("cmds/vendor")).unwrap();
        std::fs::write(root.join("lib/a.nix"), "42").unwrap();
        std::fs::write(root.join("cmds/build.nix"), "42").unwrap();
        std::fs::write(root.join("cmds/skip.nix"), "42").unwrap();
        std::fs::write(root.join("cmds/vendor/x.nix"), "42").unwrap();
        std::fs::write(root.join("other.nix"), "42").unwrap();

        let config: TixConfig = toml::from_str(
            r#"
            [project]
            includes = ["lib/*.nix"]
            excludes = ["cmds/vendor/**"]

            [context.cmds]
            includes = ["cmds/**/*.nix", "lib/*.nix"]
            excludes = ["cmds/skip.nix"]
            "#,
        )
        .unwrap();

        let files = discover_all_nix_files(root, &config);
        let names: Vec<_> = files
            .iter()
            .map(|p| p.strip_prefix(root).unwrap().to_str().unwrap())
            .collect();

        assert_eq!(names, ["cmds/build.nix", "lib/a.nix"]);
    }

    #[test]
    fn find_matching_context_respects_exclude() {
        let config: TixConfig = toml::from_str(
            r#"
            [context.nixos]
            includes = ["common/**/*.nix"]
            excludes = ["common/homemanager/**/*.nix"]
            stubs = ["@nixos"]

            [context.home]
            includes = ["common/homemanager/**/*.nix"]
            stubs = ["@home-manager"]
            "#,
        )
        .expect("parse error");

        let compiled = CompiledContexts::new(&config);

        // A file in common/ matches nixos context (not excluded).
        let result = compiled.find_matching(Path::new("common/programs.nix"), Path::new("."));
        assert_eq!(result, Some("nixos"));

        // A file in common/homemanager/ is excluded from nixos, falls through to home.
        let result =
            compiled.find_matching(Path::new("common/homemanager/default.nix"), Path::new("."));
        assert_eq!(result, Some("home"));
    }

    /// `discover_all_nix_files` should skip directories listed in `.gitignore`.
    /// This prevents scanning into large cached/vendored directories (e.g.
    /// `.repo-check-cache/`) that happen to contain `.nix` files.
    #[test]
    fn discover_skips_gitignored_dirs() {
        let dir = tempfile::tempdir().expect("create temp dir");
        let root = dir.path();

        // Initialize a git repo so .gitignore is recognized.
        // Skip if git is not available (e.g. in Nix build sandbox).
        let git_init = std::process::Command::new("git")
            .args(["init"])
            .current_dir(root)
            .output();
        match git_init {
            Ok(o) if o.status.success() => {}
            _ => {
                eprintln!("skipping: git not available");
                return;
            }
        }

        // Create a .gitignore that ignores a cache directory.
        std::fs::write(root.join(".gitignore"), "cache-dir/\n").unwrap();

        std::fs::create_dir_all(root.join("cache-dir/nested")).unwrap();
        std::fs::write(root.join("cache-dir/nested/deep.nix"), "42").unwrap();
        std::fs::write(root.join("top.nix"), "42").unwrap();

        let config = TixConfig::default();
        let files = discover_all_nix_files(root, &config);
        let names: Vec<_> = files
            .iter()
            .map(|p| p.file_name().unwrap().to_str().unwrap())
            .collect();

        assert!(names.contains(&"top.nix"), "should find top.nix");
        assert!(
            !names.contains(&"deep.nix"),
            "should NOT find gitignored cache-dir/nested/deep.nix, got: {names:?}"
        );
    }

    /// Regression: `walk_nix_files` must follow symlinks so that nixpkgs-test's
    /// symlinked work directory (temp dir with symlinks into the nix store) is
    /// walked correctly. Without `follow_links(true)`, only top-level file
    /// symlinks are found and directory symlinks are skipped entirely.
    #[test]
    fn discover_follows_symlinks_into_dirs() {
        let dir = tempfile::tempdir().expect("create temp dir");
        let root = dir.path();

        // Create a "real" directory with .nix files (simulates nix store).
        let real_dir = root.join("real");
        std::fs::create_dir_all(real_dir.join("sub")).unwrap();
        std::fs::write(real_dir.join("top.nix"), "42").unwrap();
        std::fs::write(real_dir.join("sub/nested.nix"), "42").unwrap();

        // Create a "work" directory with symlinks (simulates nixpkgs-test).
        let work_dir = root.join("work");
        std::fs::create_dir(&work_dir).unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(real_dir.join("top.nix"), work_dir.join("top.nix")).unwrap();
            std::os::unix::fs::symlink(real_dir.join("sub"), work_dir.join("sub")).unwrap();
        }
        #[cfg(not(unix))]
        {
            eprintln!("skipping: symlink test requires unix");
            return;
        }

        let config = TixConfig::default();
        let files = discover_all_nix_files(&work_dir, &config);
        let names: Vec<_> = files
            .iter()
            .map(|p| p.file_name().unwrap().to_str().unwrap())
            .collect();

        assert!(names.contains(&"top.nix"), "should find symlinked file");
        assert!(
            names.contains(&"nested.nix"),
            "should follow symlinked dir and find nested.nix, got: {names:?}"
        );
    }

    // Regression: `common/*.nix` was matching `common/homemanager/default.nix`
    // because globset defaults to `literal_separator: false`, allowing `*` to
    // cross `/` boundaries. This caused files in subdirectories to match a
    // parent-only glob, picking up the wrong context stubs.
    #[test]
    fn star_glob_does_not_cross_path_separators() {
        let config: TixConfig = toml::from_str(
            r#"
            [context.nixos]
            includes = ["common/*.nix"]
            stubs = ["@nixos"]

            [context.home]
            includes = ["common/homemanager/**/*.nix"]
            stubs = ["@home-manager"]
            "#,
        )
        .expect("parse error");

        let mut registry = TypeAliasRegistry::with_builtins();

        // A file directly in common/ should match the nixos context.
        let direct = Path::new("common/programs.nix");
        let args = resolve_context_for_file(direct, &config, Path::new("."), &mut registry)
            .expect("resolve error");
        assert!(
            args.contains_key("modulesPath"),
            "common/programs.nix should match nixos context (has modulesPath), got keys: {:?}",
            args.keys().collect::<Vec<_>>()
        );

        // A file in a subdirectory should NOT match `common/*.nix` — it should
        // fall through to the `common/homemanager/**/*.nix` glob instead.
        let nested = Path::new("common/homemanager/default.nix");
        let args = resolve_context_for_file(nested, &config, Path::new("."), &mut registry)
            .expect("resolve error");
        assert!(
            args.contains_key("osConfig"),
            "common/homemanager/default.nix should match home-manager context (has osConfig), got keys: {:?}",
            args.keys().collect::<Vec<_>>()
        );
    }
}
