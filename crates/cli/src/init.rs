// ==============================================================================
// `tix init` — Scaffold a tix.toml from project structure
// ==============================================================================
//
// Scans a project directory for .nix files, classifies each one using the
// AST-level classifier (lang_ast::classify), groups by kind and directory,
// and generates a tix.toml configuration file.

use std::collections::HashMap;
use std::error::Error;
use std::path::{Path, PathBuf};

use lang_ast::classify::{classify_nix_file, Classification, ModuleSystem, NixFileKind};

use crate::config::{self, TixConfig};

/// Entry point for `tix init`.
pub fn run_init(path: PathBuf, yes: bool, dry_run: bool) -> Result<(), Box<dyn Error>> {
    // Step 1: Find project root (walk up for flake.nix or .git, fallback to cwd).
    let project_root = find_project_root(&path);
    let toml_path = project_root.join("tix.toml");

    // Step 2: Check if tix.toml already exists.
    if toml_path.exists() && !yes && !dry_run {
        return Err(format!(
            "{} already exists. Use --yes to overwrite.",
            toml_path.display()
        )
        .into());
    }

    // Step 3: Discover and classify all .nix files.
    eprintln!("Scanning {}...", project_root.display());
    let classifications = classify_project(&project_root);

    if classifications.is_empty() {
        eprintln!("No .nix files found in {}", project_root.display());
        return Ok(());
    }

    // Step 4: Group by NixFileKind.
    let mut by_kind: HashMap<NixFileKind, Vec<(PathBuf, Classification)>> = HashMap::new();
    for (path, classification) in &classifications {
        by_kind
            .entry(classification.kind)
            .or_default()
            .push((path.clone(), classification.clone()));
    }

    // Step 5: Print summary.
    eprintln!("Found {} .nix files:", classifications.len());
    let kind_order = [
        NixFileKind::NixosModule,
        NixFileKind::HomeManagerModule,
        NixFileKind::DarwinModule,
        NixFileKind::Module,
        NixFileKind::CallPackage,
        NixFileKind::Overlay,
        NixFileKind::Library,
        NixFileKind::Flake,
        NixFileKind::PlainExpression,
    ];
    for kind in &kind_order {
        if let Some(files) = by_kind.get(kind) {
            let dirs = collect_unique_dirs(files);
            let dir_str = if dirs.is_empty() {
                String::new()
            } else {
                format!("  ({})", dirs.join(", "))
            };
            eprintln!("  {:24}{:>3}{}", format!("{}:", kind), files.len(), dir_str);
        }
    }

    // Step 6: Generate tix.toml content.
    let toml_content = generate_toml(&by_kind, &project_root);

    // Step 7: Write or print.
    if dry_run {
        println!("{toml_content}");
    } else {
        std::fs::write(&toml_path, &toml_content)?;
        eprintln!("\nWrote {}", toml_path.display());
    }

    Ok(())
}

// ==============================================================================
// Helpers
// ==============================================================================

/// Discover and classify every .nix file under `project_root`, by path
/// relative to it. Modules whose content names no system get one from
/// their path or the repo, when the module fits it.
fn classify_project(project_root: &Path) -> Vec<(PathBuf, Classification)> {
    let empty_config = TixConfig::default();
    let nix_files = config::discover_all_nix_files(project_root, &empty_config);

    let mut classifications = Vec::new();
    for file_path in &nix_files {
        let relative = file_path
            .strip_prefix(project_root)
            .unwrap_or(file_path)
            .to_path_buf();

        match classify_file(file_path) {
            Some(c) => classifications.push((relative, c)),
            None => eprintln!("  warning: failed to parse {}", relative.display()),
        }
    }

    let repo_system = flake_system(project_root).or_else(|| majority_system(&classifications));
    for (relative, c) in &mut classifications {
        if c.kind == NixFileKind::Module {
            resolve_system(c, relative, repo_system);
        }
    }

    classifications
}

/// Share of modules that must name a system in their content for the
/// repo's majority to count.
const MAJORITY_MIN_SHARE: f32 = 0.1;
/// Share of those that must agree on one system.
const MAJORITY_AGREEMENT: f32 = 0.9;

/// The system most modules whose content names one agree on, if enough do.
fn majority_system(classifications: &[(PathBuf, Classification)]) -> Option<ModuleSystem> {
    let modules = classifications
        .iter()
        .filter(|(_, c)| c.kind == NixFileKind::Module || system_of(c.kind).is_some())
        .count();

    let mut counts: HashMap<ModuleSystem, usize> = HashMap::new();
    for (_, c) in classifications {
        if let Some(system) = system_of(c.kind) {
            *counts.entry(system).or_default() += 1;
        }
    }

    let named: usize = counts.values().sum();
    let (system, top) = counts.into_iter().max_by_key(|(_, n)| *n)?;

    let enough = named as f32 >= modules as f32 * MAJORITY_MIN_SHARE;
    let agreed = top as f32 >= named as f32 * MAJORITY_AGREEMENT;
    (enough && agreed).then_some(system)
}

fn system_of(kind: NixFileKind) -> Option<ModuleSystem> {
    ModuleSystem::ALL.into_iter().find(|sys| sys.kind() == kind)
}

/// Give a module of unknown system the one its path names, else the repo's,
/// if it fits that system's options.
fn resolve_system(c: &mut Classification, relative: &Path, repo_system: Option<ModuleSystem>) {
    let candidates = [(path_system(relative), "path"), (repo_system, "repo")];
    let Some((system, source)) = candidates
        .into_iter()
        .find_map(|(sys, source)| sys.map(|sys| (sys, source)))
    else {
        return;
    };
    if !c.fits.contains(&system) {
        return;
    }

    c.kind = system.kind();
    c.reason = format!("{}; {system:?} by {source}", c.reason);
}

/// Path components naming a module system, e.g. stylix's `hm.nix`, sops-nix's
/// `modules/home-manager/`.
const PATH_SYSTEMS: &[(&str, ModuleSystem)] = &[
    ("darwin", ModuleSystem::Darwin),
    ("hm", ModuleSystem::HomeManager),
    ("home-manager", ModuleSystem::HomeManager),
    ("nix-darwin", ModuleSystem::Darwin),
    ("nixos", ModuleSystem::Nixos),
];

/// The system the path's nearest component names: file stem, then
/// directories upward.
fn path_system(relative: &Path) -> Option<ModuleSystem> {
    let stem = relative.file_stem().and_then(|s| s.to_str());
    let dirs = relative
        .parent()
        .into_iter()
        .flat_map(|p| p.components().rev())
        .filter_map(|c| c.as_os_str().to_str());

    stem.into_iter().chain(dirs).find_map(|name| {
        PATH_SYSTEMS
            .iter()
            .find(|(n, _)| *n == name)
            .map(|(_, sys)| *sys)
    })
}

/// Flake outputs naming each system's modules or configurations.
const FLAKE_OUTPUT_SYSTEMS: &[(&str, ModuleSystem)] = &[
    ("darwinConfigurations", ModuleSystem::Darwin),
    ("darwinModule", ModuleSystem::Darwin),
    ("homeConfigurations", ModuleSystem::HomeManager),
    ("homeManagerModule", ModuleSystem::HomeManager),
    ("homeModules", ModuleSystem::HomeManager),
    ("nixosConfigurations", ModuleSystem::Nixos),
    ("nixosModule", ModuleSystem::Nixos),
];

/// The one system the repo's flake outputs (or a NixOS `configuration.nix`)
/// name; None if they name none or several.
fn flake_system(project_root: &Path) -> Option<ModuleSystem> {
    let Ok(flake) = std::fs::read_to_string(project_root.join("flake.nix")) else {
        let has_configuration = project_root.join("configuration.nix").exists();
        return has_configuration.then_some(ModuleSystem::Nixos);
    };

    let mut systems: Vec<ModuleSystem> = FLAKE_OUTPUT_SYSTEMS
        .iter()
        .filter(|(output, _)| flake.contains(output))
        .map(|(_, sys)| *sys)
        .collect();
    systems.sort_by_key(|s| *s as u8);
    systems.dedup();

    match systems[..] {
        [system] => Some(system),
        _ => None,
    }
}

/// Classify a single file, returning None if parsing fails.
fn classify_file(file_path: &Path) -> Option<Classification> {
    let contents = std::fs::read_to_string(file_path).ok()?;
    let r = lang_ast::run_syntax_pipeline_for_file(file_path, &contents);
    Some(classify_nix_file(&r.module, &r.name_res))
}

/// Find the project root by walking up from `start` looking for flake.nix or .git.
fn find_project_root(start: &Path) -> PathBuf {
    let start = std::fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
    let start = if start.is_file() {
        start.parent().unwrap_or(&start).to_path_buf()
    } else {
        start
    };

    let mut dir = start.as_path();
    loop {
        if dir.join("flake.nix").exists() || dir.join(".git").exists() {
            return dir.to_path_buf();
        }
        match dir.parent() {
            Some(parent) => dir = parent,
            None => return start,
        }
    }
}

/// Collect unique parent directories from a list of classified files.
fn collect_unique_dirs(files: &[(PathBuf, Classification)]) -> Vec<String> {
    let mut dirs: Vec<String> = files
        .iter()
        .filter_map(|(p, _)| {
            p.parent()
                .filter(|d| !d.as_os_str().is_empty())
                .map(|d| d.display().to_string())
        })
        .collect::<std::collections::HashSet<_>>()
        .into_iter()
        .collect();
    dirs.sort();
    dirs
}

/// Result of `derive_glob_patterns`: inclusion patterns + exclusion patterns.
#[derive(Debug, PartialEq, Eq)]
struct GlobResult {
    paths: Vec<String>,
    excludes: Vec<String>,
}

/// Derive glob patterns from a list of files of one kind.
///
/// `all_files` contains every classified file across all kinds — used to detect
/// mixed-kind directories where a recursive `dir/**/*.nix` glob would be wrong
/// (it would match files belonging to other kinds).
///
/// Rules:
/// - Only emit `dir/**/*.nix` when 2+ files share a parent AND no file from
///   another kind exists anywhere under `dir/`.
/// - For mixed directories, try glob + exclude patterns if that's more concise
///   than listing every this-kind file individually.
/// - After generating patterns, remove any subsumed by a parent glob.
fn derive_glob_patterns(
    files: &[(PathBuf, Classification)],
    all_files: &[(PathBuf, Classification)],
) -> GlobResult {
    let this_kind = files.first().map(|(_, c)| c.kind);

    // Paths from other kinds, used for conflict detection.
    let other_kind_paths: Vec<&Path> = all_files
        .iter()
        .filter(|(_, c)| Some(c.kind) != this_kind)
        .map(|(p, _)| p.as_path())
        .collect();

    // This-kind paths as a set, for checking subdir purity in compress_excludes.
    let this_kind_set: std::collections::HashSet<&Path> =
        files.iter().map(|(p, _)| p.as_path()).collect();

    // Group by parent directory.
    let mut by_dir: HashMap<PathBuf, Vec<PathBuf>> = HashMap::new();
    for (path, _) in files {
        let dir = path.parent().unwrap_or(Path::new(".")).to_path_buf();
        by_dir.entry(dir).or_default().push(path.clone());
    }

    let mut patterns = Vec::new();
    let mut excludes = Vec::new();

    for (dir, dir_files) in &by_dir {
        if dir.as_os_str().is_empty() || dir == Path::new(".") {
            for f in dir_files {
                patterns.push(f.display().to_string());
            }
        } else if dir_files.len() >= 2 {
            // Check whether any file from another kind lives under this directory.
            let dir_prefix = format!("{}/", dir.display());
            let other_files_under_dir: Vec<&Path> = other_kind_paths
                .iter()
                .filter(|p| p.to_str().is_some_and(|s| s.starts_with(&dir_prefix)))
                .copied()
                .collect();

            if other_files_under_dir.is_empty() {
                // Pure directory — safe to use recursive glob.
                patterns.push(format!("{}/**/*.nix", dir.display()));
            } else {
                // Mixed directory: try glob + exclude if more concise.
                let dir_excludes = compress_excludes(&other_files_under_dir, &this_kind_set, dir);
                let this_kind_count = dir_files.len();

                // Conciseness heuristic: glob + excludes wins when
                // 1 (the glob) + |excludes| < |this_kind_files|.
                if 1 + dir_excludes.len() < this_kind_count {
                    patterns.push(format!("{}/**/*.nix", dir.display()));
                    excludes.extend(dir_excludes);
                } else {
                    for f in dir_files {
                        patterns.push(f.display().to_string());
                    }
                }
            }
        } else {
            for f in dir_files {
                patterns.push(f.display().to_string());
            }
        }
    }

    patterns.sort();
    patterns.dedup();
    excludes.sort();
    excludes.dedup();

    // Remove patterns subsumed by a broader recursive glob (e.g.
    // `dir/sub/**/*.nix` under `dir/**/*.nix`).
    remove_subsumed(&mut patterns);

    // -------------------------------------------------------------------------
    // Hierarchical merge pass: collapse sibling dir/**/*.nix globs into a
    // broader parent/**/*.nix glob when doing so is more concise.
    //
    // For example, if we have:
    //   modules/networking/**/*.nix
    //   modules/services/**/*.nix
    //   modules/hardware/e.nix        (individual file)
    //
    // And no other-kind files exist under modules/, we can replace all three
    // with just modules/**/*.nix.
    //
    // When some subdirectories under the parent contain other-kind files, we
    // can still merge if glob + excludes is more concise than the originals.
    // -------------------------------------------------------------------------
    merge_sibling_globs(&mut patterns, &mut excludes, &other_kind_paths);

    // -------------------------------------------------------------------------
    // Filename-specific merge pass: when many individual files share the same
    // filename across different subdirectories (e.g. packages/*/package.nix),
    // merge into a filename-specific glob like packages/**/package.nix.
    //
    // This handles the common case where each subdirectory has both a
    // `package.nix` (CallPackage) and `default.nix` (Library) — the wildcard
    // `/**/*.nix` glob can't distinguish them, but `/**/package.nix` can.
    // -------------------------------------------------------------------------
    merge_by_filename(&mut patterns, &mut excludes, &other_kind_paths);

    GlobResult {
        paths: patterns,
        excludes,
    }
}

/// Try to merge sibling `dir/**/*.nix` globs (and individual files) into a
/// broader `parent/**/*.nix` glob. Iterates until no more merges are possible,
/// handling multi-level directory trees.
fn merge_sibling_globs(
    patterns: &mut Vec<String>,
    excludes: &mut Vec<String>,
    other_kind_paths: &[&Path],
) {
    loop {
        // First, promote lone child globs to their parent level when safe.
        // This enables multi-level merging: a/c/z/**/*.nix → a/c/**/*.nix,
        // which can then merge with a/b/**/*.nix → a/**/*.nix.
        let promoted = try_promote_pass(patterns, other_kind_paths);

        let merged = try_merge_pass(patterns, excludes, other_kind_paths);
        if !merged && !promoted {
            break;
        }
        // After merging, clean up: remove patterns subsumed by a new parent glob.
        remove_subsumed(patterns);
    }
}

/// Promote lone child globs to their parent directory when safe.
///
/// If `dir/sub/**/*.nix` is the only pattern under `dir/` and no other-kind
/// files exist under `dir/` outside of `sub/`, promote to `dir/**/*.nix`.
fn try_promote_pass(patterns: &mut [String], other_kind_paths: &[&Path]) -> bool {
    // Build a set for O(1) existence checks.
    let pattern_set: std::collections::HashSet<&str> =
        patterns.iter().map(String::as_str).collect();
    // Only consider recursive globs for promotion.
    let mut by_parent: HashMap<PathBuf, Vec<usize>> = HashMap::new();
    for (i, pattern) in patterns.iter().enumerate() {
        if let Some(dir) = pattern.strip_suffix("/**/*.nix") {
            if let Some(parent) = Path::new(dir).parent() {
                if !parent.as_os_str().is_empty() && parent != Path::new(".") {
                    by_parent.entry(parent.to_path_buf()).or_default().push(i);
                }
            }
        }
    }

    let mut any_promoted = false;

    for (parent, indices) in &by_parent {
        // Only promote when there's exactly one child glob under this parent.
        if indices.len() != 1 {
            continue;
        }

        let parent_glob = format!("{}/**/*.nix", parent.display());
        if pattern_set.contains(parent_glob.as_str()) {
            continue;
        }

        // Check that no other-kind files exist under parent.
        let parent_prefix = format!("{}/", parent.display());
        let has_conflicts = other_kind_paths
            .iter()
            .any(|p| p.to_str().is_some_and(|s| s.starts_with(&parent_prefix)));

        if !has_conflicts {
            patterns[indices[0]] = parent_glob;
            any_promoted = true;
            // One promotion per pass to keep indices valid.
            break;
        }
    }

    any_promoted
}

/// One pass of sibling merging. Returns true if any merge happened.
fn try_merge_pass(
    patterns: &mut Vec<String>,
    excludes: &mut Vec<String>,
    other_kind_paths: &[&Path],
) -> bool {
    // Build a set for O(1) existence checks.
    let pattern_set: std::collections::HashSet<&str> =
        patterns.iter().map(String::as_str).collect();
    // Group current patterns by what their "parent directory" would be if merged.
    // For "dir/**/*.nix" → parent is dir's parent.
    // For "dir/file.nix" → parent is dir.
    let mut by_parent: HashMap<PathBuf, Vec<usize>> = HashMap::new();
    for (i, pattern) in patterns.iter().enumerate() {
        if let Some(parent) = merge_parent(pattern) {
            if !parent.as_os_str().is_empty() && parent != Path::new(".") {
                by_parent.entry(parent).or_default().push(i);
            }
        }
    }

    let mut any_merged = false;

    for (parent, indices) in &by_parent {
        // Need 2+ patterns under the same parent to consider merging.
        if indices.len() < 2 {
            continue;
        }

        let parent_glob = format!("{}/**/*.nix", parent.display());

        // If this parent glob already exists, skip.
        if pattern_set.contains(parent_glob.as_str()) {
            continue;
        }

        // Check what other-kind files exist under this parent.
        let parent_prefix = format!("{}/", parent.display());
        let others_under_parent: Vec<&Path> = other_kind_paths
            .iter()
            .filter(|p| p.to_str().is_some_and(|s| s.starts_with(&parent_prefix)))
            .copied()
            .collect();

        // Compute what new excludes would be needed: other-kind files under
        // parent that aren't already covered by existing excludes.
        let new_excludes: Vec<String> = others_under_parent
            .iter()
            .filter(|p| !is_covered_by_excludes(p, excludes))
            .map(|p| p.display().to_string())
            .collect();

        // Conciseness check: 1 parent glob + new excludes vs current pattern count.
        let current_count = indices.len();
        let merged_count = 1 + new_excludes.len();

        if merged_count < current_count {
            // Merge: replace all child patterns with the parent glob.
            let remove_set: std::collections::HashSet<usize> = indices.iter().copied().collect();
            let mut idx = 0;
            patterns.retain(|_| {
                let keep = !remove_set.contains(&idx);
                idx += 1;
                keep
            });
            patterns.push(parent_glob);
            excludes.extend(new_excludes);
            patterns.sort();
            patterns.dedup();
            excludes.sort();
            excludes.dedup();
            any_merged = true;
            // Only one merge per pass to avoid index invalidation.
            break;
        }
    }

    any_merged
}

/// Get the parent directory for merging purposes.
/// - `dir/**/*.nix` → dir's parent
/// - `dir/file.nix` → dir (the file's parent directory)
fn merge_parent(pattern: &str) -> Option<PathBuf> {
    if let Some(dir) = pattern.strip_suffix("/**/*.nix") {
        Path::new(dir).parent().map(|p| p.to_path_buf())
    } else {
        Path::new(pattern).parent().map(|p| p.to_path_buf())
    }
}

/// Check if a file path is already covered by an existing exclude pattern.
fn is_covered_by_excludes(path: &Path, excludes: &[String]) -> bool {
    let path_str = path.to_str().unwrap_or("");
    excludes.iter().any(|exc| {
        if let Some(dir) = exc.strip_suffix("/**/*.nix") {
            let prefix = format!("{dir}/");
            path_str.starts_with(&prefix) || path_str == dir
        } else {
            path_str == exc
        }
    })
}

/// Merge individual files that share the same filename across sibling
/// directories into a filename-specific glob like `ancestor/**/name.nix`.
///
/// For example, `packages/foo/package.nix` + `packages/bar/package.nix` +
/// `packages/baz/package.nix` becomes `packages/**/package.nix` (with excludes
/// for any other-kind files that share the same name).
fn merge_by_filename(
    patterns: &mut Vec<String>,
    excludes: &mut Vec<String>,
    other_kind_paths: &[&Path],
) {
    loop {
        if !try_filename_merge_pass(patterns, excludes, other_kind_paths) {
            break;
        }
    }
}

/// One pass of filename-based merging. Returns true if any merge happened.
fn try_filename_merge_pass(
    patterns: &mut Vec<String>,
    excludes: &mut Vec<String>,
    other_kind_paths: &[&Path],
) -> bool {
    // Collect individual file patterns (not globs) that are nested 2+ levels.
    // Group by (grandparent_directory, filename).
    let mut by_key: HashMap<(PathBuf, String), Vec<usize>> = HashMap::new();
    for (i, pattern) in patterns.iter().enumerate() {
        if pattern.contains("**") {
            continue;
        }
        let p = Path::new(pattern);
        let filename = match p.file_name().and_then(|f| f.to_str()) {
            Some(f) => f.to_string(),
            None => continue,
        };
        let parent = match p.parent() {
            Some(d) if !d.as_os_str().is_empty() && d != Path::new(".") => d,
            _ => continue,
        };
        let grandparent = match parent.parent() {
            Some(gp) if !gp.as_os_str().is_empty() && gp != Path::new(".") => gp.to_path_buf(),
            _ => continue,
        };
        by_key.entry((grandparent, filename)).or_default().push(i);
    }

    for ((ancestor, filename), indices) in &by_key {
        if indices.len() < 2 {
            continue;
        }

        let glob_pattern = format!("{}/**/{}", ancestor.display(), filename);

        // Count false positives: other-kind files with the same filename under ancestor.
        let ancestor_prefix = format!("{}/", ancestor.display());
        let false_positives: Vec<String> = other_kind_paths
            .iter()
            .filter(|p| {
                p.file_name().and_then(|f| f.to_str()) == Some(filename)
                    && p.to_str().is_some_and(|s| s.starts_with(&ancestor_prefix))
                    && !is_covered_by_excludes(p, excludes)
            })
            .map(|p| p.display().to_string())
            .collect();

        // Conciseness check: 1 glob + false_positive_excludes < current pattern count.
        let merged_count = 1 + false_positives.len();
        let current_count = indices.len();
        if merged_count < current_count {
            let mut sorted_indices = indices.clone();
            sorted_indices.sort_unstable();
            for &i in sorted_indices.iter().rev() {
                patterns.remove(i);
            }
            patterns.push(glob_pattern);
            excludes.extend(false_positives);
            patterns.sort();
            patterns.dedup();
            excludes.sort();
            excludes.dedup();
            return true; // One merge per pass for index safety.
        }
    }

    false
}

/// Remove patterns subsumed by a broader recursive glob in the same set.
fn remove_subsumed(patterns: &mut Vec<String>) {
    let glob_dirs: Vec<String> = patterns
        .iter()
        .filter_map(|p| p.strip_suffix("/**/*.nix").map(|d| d.to_string()))
        .collect();

    patterns.retain(|pattern| {
        let pattern_dir = if let Some(dir) = pattern.strip_suffix("/**/*.nix") {
            dir
        } else if let Some(parent) = Path::new(pattern).parent() {
            parent.to_str().unwrap_or("")
        } else {
            return true;
        };

        !glob_dirs.iter().any(|glob_dir| {
            pattern_dir != glob_dir.as_str() && pattern_dir.starts_with(&format!("{glob_dir}/"))
        })
    });
}

/// Compress a set of other-kind files into exclude patterns.
///
/// Groups files by their parent directory. When 2+ other-kind files share a
/// subdirectory AND no this-kind files exist under that subdirectory, emit a
/// single `subdir/**/*.nix` exclude glob. Otherwise, list individual files.
fn compress_excludes(
    other_files: &[&Path],
    this_kind_set: &std::collections::HashSet<&Path>,
    parent_dir: &Path,
) -> Vec<String> {
    // Group other-kind files by their immediate parent directory.
    let mut by_subdir: HashMap<PathBuf, Vec<&Path>> = HashMap::new();
    for &file in other_files {
        let file_parent = file.parent().unwrap_or(Path::new(".")).to_path_buf();
        by_subdir.entry(file_parent).or_default().push(file);
    }

    let mut excludes = Vec::new();
    let mut subsumed: std::collections::HashSet<&Path> = std::collections::HashSet::new();

    // First pass: identify subdirectories that can be glob-excluded.
    for (subdir, subdir_files) in &by_subdir {
        // Only compress to a subdir glob if it's a proper subdirectory (not parent_dir itself)
        // and has 2+ files.
        if subdir == parent_dir || subdir_files.len() < 2 {
            continue;
        }

        // Check that no this-kind files exist under this subdirectory.
        let subdir_prefix = format!("{}/", subdir.display());
        let has_this_kind_in_subdir = this_kind_set.iter().any(|p| {
            p.to_str()
                .is_some_and(|s| s.starts_with(&subdir_prefix) || *p == subdir.as_path())
        });

        if !has_this_kind_in_subdir {
            excludes.push(format!("{}/**/*.nix", subdir.display()));
            // Mark these files as subsumed so we don't list them individually.
            for &f in subdir_files {
                subsumed.insert(f);
            }
        }
    }

    // Second pass: list remaining files individually.
    for &file in other_files {
        if subsumed.contains(file) {
            continue;
        }
        // Also skip files whose parent is subsumed by a subdir glob.
        let file_parent = file.parent().unwrap_or(Path::new("."));
        let parent_subsumed = excludes.iter().any(|exc| {
            exc.strip_suffix("/**/*.nix").is_some_and(|exc_dir| {
                let exc_prefix = format!("{exc_dir}/");
                file_parent
                    .to_str()
                    .is_some_and(|s| s.starts_with(&exc_prefix))
            })
        });
        if !parent_subsumed {
            excludes.push(file.display().to_string());
        }
    }

    excludes
}

/// Generate the tix.toml content from classified files.
fn generate_toml(
    by_kind: &HashMap<NixFileKind, Vec<(PathBuf, Classification)>>,
    project_root: &Path,
) -> String {
    // Flatten all files for cross-kind conflict detection in derive_glob_patterns.
    let all_files: Vec<(PathBuf, Classification)> = by_kind
        .values()
        .flat_map(|files| files.iter().cloned())
        .collect();

    let mut sections = Vec::new();

    // Header comment.
    sections.push("# tix.toml — generated by `tix init`\n".to_string());

    // Track patterns used by context sections so we can omit them from comments.
    let mut used_patterns: std::collections::HashSet<String> = std::collections::HashSet::new();

    // Track which @-stubs were referenced (for conditional home-manager in stubs.generate).
    let mut has_hm_context = false;

    // Context sections (nixos, home-manager, callpackage).
    let context_kinds = [
        (NixFileKind::NixosModule, "nixos", "@nixos"),
        (
            NixFileKind::HomeManagerModule,
            "home-manager",
            "@home-manager",
        ),
        (NixFileKind::CallPackage, "callpackage", "@callpackage"),
    ];
    for (kind, name, stub) in &context_kinds {
        if let Some(files) = by_kind.get(kind) {
            let result = derive_glob_patterns(files, &all_files);
            if !result.paths.is_empty() {
                used_patterns.extend(result.paths.iter().cloned());
                if *stub == "@home-manager" {
                    has_hm_context = true;
                }
                let mut section = format!(
                    "[context.{name}]\nincludes = [{}]\n",
                    format_string_array(&result.paths),
                );
                if !result.excludes.is_empty() {
                    section.push_str(&format!(
                        "excludes = [{}]\n",
                        format_string_array(&result.excludes),
                    ));
                }
                section.push_str(&format!("stubs = [\"{stub}\"]\n"));
                sections.push(section);
            }
        }
    }

    // Stubs generation section — auto-detect from flake.lock.
    match detect_flake_inputs(project_root) {
        Some(flake) => {
            let mut section = format!(
                "[stubs.generate]\nnixpkgs = {{ expr = \"(builtins.getFlake (toString ./.)).inputs.{}\" }}\n",
                flake.nixpkgs_input,
            );
            if has_hm_context {
                if let Some(hm_input) = &flake.home_manager_input {
                    section.push_str(&format!(
                        "home-manager = {{ expr = \"(builtins.getFlake (toString ./.)).inputs.{}\" }}\n",
                        hm_input,
                    ));
                }
            }
            sections.push(section);
        }
        None => {
            sections.push(
                "# Tip: add [stubs.generate] to enable richer type information from nixpkgs.\n\
                 # See: https://jrmurr.github.io/tix/configuration.html#runtime-stub-generation\n\
                 # [stubs.generate]\n\
                 # nixpkgs = \"/path/to/nixpkgs\"\n\
                 # nixpkgs = { expr = \"(<import pinned_nixpkgs>).path\" }\n"
                    .to_string(),
            );
        }
    }

    // Collect patterns for non-context files (overlay, library, flake, plain expression)
    // to include in [project] includes for LSP background analysis.
    let mut all_include_patterns: Vec<String> = used_patterns.iter().cloned().collect();
    for kind in [
        NixFileKind::DarwinModule,
        NixFileKind::Module,
        NixFileKind::Overlay,
        NixFileKind::Library,
        NixFileKind::Flake,
        NixFileKind::PlainExpression,
    ] {
        if let Some(files) = by_kind.get(&kind) {
            let result = derive_glob_patterns(files, &all_files);
            for p in result.paths {
                if !all_include_patterns.contains(&p) {
                    all_include_patterns.push(p);
                }
            }
        }
    }
    // Remove individual files already covered by a recursive glob from the same
    // or parent directory (e.g. "test/basic.nix" is subsumed by "test/**/*.nix").
    let recursive_globs: Vec<String> = all_include_patterns
        .iter()
        .filter_map(|p| p.strip_suffix("/**/*.nix").map(|s| s.to_string()))
        .collect();
    all_include_patterns.retain(|p| {
        if p.ends_with("/**/*.nix") {
            return true;
        }
        let parent = Path::new(p)
            .parent()
            .and_then(|pp| pp.to_str())
            .unwrap_or("");
        !recursive_globs
            .iter()
            .any(|g| parent == g.as_str() || parent.starts_with(&format!("{g}/")))
    });
    remove_subsumed(&mut all_include_patterns);
    all_include_patterns.sort();

    // Project section.
    let mut project_section = "[project]\n".to_string();
    if !all_include_patterns.is_empty() {
        project_section.push_str(&format!(
            "includes = [{}]\n",
            format_string_array(&all_include_patterns),
        ));
    }
    project_section.push_str("excludes = [\"result\", \".direnv\"]\n");
    sections.push(project_section);

    sections.join("\n")
}

// ==============================================================================
// Flake input detection
// ==============================================================================

/// Detected flake inputs relevant for `[stubs.generate]`.
struct FlakeInputs {
    /// The input name for nixpkgs (e.g. "nixpkgs", "nixpkgs-unstable").
    nixpkgs_input: String,
    /// The input name for home-manager, if present.
    home_manager_input: Option<String>,
}

/// Parse `flake.lock` in the project root and detect nixpkgs/home-manager inputs.
///
/// Returns `None` if there is no `flake.lock` or it doesn't contain a nixpkgs input.
fn detect_flake_inputs(project_root: &Path) -> Option<FlakeInputs> {
    let lock_path = project_root.join("flake.lock");
    let content = std::fs::read_to_string(lock_path).ok()?;
    let lock: serde_json::Value = serde_json::from_str(&content).ok()?;

    let nodes = lock.get("nodes")?.as_object()?;
    let root_node = nodes.get("root")?;
    let root_inputs = root_node.get("inputs")?.as_object()?;

    let mut nixpkgs_input = None;
    let mut home_manager_input = None;

    for (input_name, node_key) in root_inputs {
        // The value in root.inputs can be a string (node key) or an array
        // (for inputs that follow another input). We only care about strings.
        let Some(node_key_str) = node_key.as_str() else {
            continue;
        };
        let node = nodes.get(node_key_str)?;
        let original = node.get("original")?.as_object()?;

        let repo = original.get("repo").and_then(|v| v.as_str());

        match repo {
            Some("nixpkgs") if nixpkgs_input.is_none() => {
                nixpkgs_input = Some(input_name.clone());
            }
            Some("home-manager") => {
                let owner = original.get("owner").and_then(|v| v.as_str());
                if owner == Some("nix-community") {
                    home_manager_input = Some(input_name.clone());
                }
            }
            _ => {}
        }
    }

    Some(FlakeInputs {
        nixpkgs_input: nixpkgs_input?,
        home_manager_input,
    })
}

/// Format a list of strings as a TOML inline array.
fn format_string_array(items: &[String]) -> String {
    items
        .iter()
        .map(|s| format!("\"{s}\""))
        .collect::<Vec<_>>()
        .join(", ")
}

// ==============================================================================
// Tests
// ==============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn find_project_root_with_flake() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::write(root.join("flake.nix"), "{}").unwrap();
        std::fs::create_dir_all(root.join("modules/sub")).unwrap();

        let found = find_project_root(&root.join("modules/sub"));
        assert_eq!(found, std::fs::canonicalize(root).unwrap());
    }

    #[test]
    fn find_project_root_with_git() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".git")).unwrap();
        std::fs::create_dir_all(root.join("src")).unwrap();

        let found = find_project_root(&root.join("src"));
        assert_eq!(found, std::fs::canonicalize(root).unwrap());
    }

    #[test]
    fn derive_globs_groups_by_directory() {
        let files = vec![
            (PathBuf::from("modules/a.nix"), dummy_classification()),
            (PathBuf::from("modules/b.nix"), dummy_classification()),
        ];
        let result = derive_glob_patterns(&files, &files);
        assert_eq!(result.paths, vec!["modules/**/*.nix"]);
        assert!(result.excludes.is_empty());
    }

    #[test]
    fn derive_globs_single_file_listed() {
        let files = vec![(PathBuf::from("pkgs/foo.nix"), dummy_classification())];
        let result = derive_glob_patterns(&files, &files);
        assert_eq!(result.paths, vec!["pkgs/foo.nix"]);
        assert!(result.excludes.is_empty());
    }

    #[test]
    fn init_dry_run_generates_toml() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();

        // Create a NixOS-looking module.
        std::fs::create_dir_all(root.join("modules")).unwrap();
        std::fs::create_dir_all(root.join(".git")).unwrap();
        std::fs::write(
            root.join("modules/foo.nix"),
            "{ config, lib, pkgs, ... }: { options.x = lib.mkOption {}; }",
        )
        .unwrap();

        // Create a callPackage file.
        std::fs::create_dir_all(root.join("pkgs")).unwrap();
        std::fs::write(
            root.join("pkgs/bar.nix"),
            "{ stdenv, fetchFromGitHub, ... }: stdenv.mkDerivation { pname = \"bar\"; }",
        )
        .unwrap();

        let result = run_init(root.to_path_buf(), false, true);
        assert!(result.is_ok(), "init --dry-run failed: {:?}", result.err());
    }

    #[test]
    fn init_errors_if_toml_exists() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".git")).unwrap();
        std::fs::write(root.join("tix.toml"), "# existing").unwrap();

        let result = run_init(root.to_path_buf(), false, false);
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("already exists"));
    }

    #[test]
    fn init_dry_run_allows_existing_toml() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join(".git")).unwrap();
        std::fs::write(root.join("tix.toml"), "# existing").unwrap();
        std::fs::write(
            root.join("foo.nix"),
            "{ config, lib, pkgs, ... }: { options.x = lib.mkOption {}; }",
        )
        .unwrap();

        let result = run_init(root.to_path_buf(), false, true);
        assert!(
            result.is_ok(),
            "init --dry-run should ignore existing tix.toml: {:?}",
            result.err()
        );
    }

    #[test]
    fn derive_globs_removes_paths_subsumed_by_recursive_glob() {
        // Simulates a layout like:
        //   common/homemanager/a.nix        (triggers common/homemanager/**/*.nix)
        //   common/homemanager/b.nix
        //   common/homemanager/claude/default.nix   (subsumed by the glob above)
        //   common/homemanager/fish/default.nix     (subsumed)
        //   common/homemanager/git/default.nix      (subsumed)
        //
        // The initial pass creates common/homemanager/**/*.nix (subsumes child dirs).
        // Then hierarchical promotion lifts it to common/**/*.nix since there are
        // no other-kind files under common/.
        let files = vec![
            (
                PathBuf::from("common/homemanager/a.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("common/homemanager/b.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("common/homemanager/claude/default.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("common/homemanager/fish/default.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("common/homemanager/git/default.nix"),
                dummy_classification(),
            ),
        ];
        let result = derive_glob_patterns(&files, &files);
        assert_eq!(result.paths, vec!["common/**/*.nix"]);
        assert!(result.excludes.is_empty());
    }

    #[test]
    fn derive_globs_removes_child_globs_subsumed_by_parent() {
        // If common/**/*.nix exists, common/homemanager/**/*.nix is redundant.
        let files = vec![
            (PathBuf::from("common/a.nix"), dummy_classification()),
            (PathBuf::from("common/b.nix"), dummy_classification()),
            (
                PathBuf::from("common/homemanager/a.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("common/homemanager/b.nix"),
                dummy_classification(),
            ),
        ];
        let result = derive_glob_patterns(&files, &files);
        assert_eq!(result.paths, vec!["common/**/*.nix"]);
        assert!(result.excludes.is_empty());
    }

    #[test]
    fn derive_globs_mixed_dir_lists_individual_files() {
        // common/ has files of two different kinds — don't emit common/**/*.nix
        // for either kind since it would match the other kind's files too.
        let nixos_files = vec![
            (PathBuf::from("common/a.nix"), dummy_classification()),
            (PathBuf::from("common/b.nix"), dummy_classification()),
        ];
        let library_files = [(
            PathBuf::from("common/c.nix"),
            classification(NixFileKind::Library),
        )];
        let all_files: Vec<_> = nixos_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&nixos_files, &all_files);
        assert_eq!(
            result.paths,
            vec!["common/a.nix", "common/b.nix"],
            "mixed dir should list individual files, not a recursive glob"
        );
        assert!(result.excludes.is_empty());
    }

    #[test]
    fn derive_globs_mixed_dir_child_still_globs_if_pure() {
        // common/ is mixed, but common/homemanager/ is all one kind.
        let nixos_files = vec![
            (PathBuf::from("common/a.nix"), dummy_classification()),
            (
                PathBuf::from("common/homemanager/a.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("common/homemanager/b.nix"),
                dummy_classification(),
            ),
        ];
        let library_files = [(
            PathBuf::from("common/c.nix"),
            classification(NixFileKind::Library),
        )];
        let all_files: Vec<_> = nixos_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&nixos_files, &all_files);
        assert_eq!(
            result.paths,
            vec!["common/a.nix", "common/homemanager/**/*.nix"],
        );
        assert!(result.excludes.is_empty());
    }

    #[test]
    fn generate_toml_no_duplicate_globs_in_comments() {
        // If pkgs/**/*.nix appears in callpackage context, it shouldn't also
        // appear in the library comment.
        let mut by_kind: HashMap<NixFileKind, Vec<(PathBuf, Classification)>> = HashMap::new();
        by_kind.insert(
            NixFileKind::CallPackage,
            vec![
                (
                    PathBuf::from("pkgs/a.nix"),
                    classification(NixFileKind::CallPackage),
                ),
                (
                    PathBuf::from("pkgs/b.nix"),
                    classification(NixFileKind::CallPackage),
                ),
            ],
        );
        by_kind.insert(
            NixFileKind::Library,
            vec![(
                PathBuf::from("pkgs/c.nix"),
                classification(NixFileKind::Library),
            )],
        );

        let toml = generate_toml(&by_kind, Path::new("/tmp"));
        // The library comment should list pkgs/c.nix individually, not pkgs/**/*.nix.
        assert!(
            !toml.contains("# library files (no context needed): pkgs/**/*.nix"),
            "library comment should not duplicate callpackage glob.\nGot:\n{toml}"
        );
    }

    // When a directory has many this-kind files and few other-kind files,
    // using a dir glob + exclude patterns is more concise than listing
    // every this-kind file individually.
    #[test]
    fn derive_globs_mixed_dir_uses_exclude_when_concise() {
        // 10 nixos files + 2 library files in the same dir → dir/**/*.nix + 2 excludes
        let mut nixos_files: Vec<(PathBuf, Classification)> = (0..10)
            .map(|i| {
                (
                    PathBuf::from(format!("common/nixos{i}.nix")),
                    dummy_classification(),
                )
            })
            .collect();
        // Also add files in a subdirectory to trigger recursive glob.
        nixos_files.push((
            PathBuf::from("common/sub/extra.nix"),
            dummy_classification(),
        ));

        let library_files = [
            (
                PathBuf::from("common/lib1.nix"),
                classification(NixFileKind::Library),
            ),
            (
                PathBuf::from("common/lib2.nix"),
                classification(NixFileKind::Library),
            ),
        ];

        let all_files: Vec<_> = nixos_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&nixos_files, &all_files);
        // Should use a glob + excludes instead of listing 11 individual files.
        assert!(
            result.paths.iter().any(|p| p.contains("**/*.nix")),
            "should use recursive glob, got: {:?}",
            result.paths
        );
        assert!(
            !result.excludes.is_empty(),
            "should have exclude patterns for the library files"
        );
    }

    // When there are few this-kind files relative to excludes, individual
    // listing is more concise.
    #[test]
    fn derive_globs_mixed_dir_lists_individually_when_not_concise() {
        let nixos_files = vec![
            (PathBuf::from("common/a.nix"), dummy_classification()),
            (PathBuf::from("common/b.nix"), dummy_classification()),
        ];
        let library_files = [
            (
                PathBuf::from("common/c.nix"),
                classification(NixFileKind::Library),
            ),
            (
                PathBuf::from("common/d.nix"),
                classification(NixFileKind::Library),
            ),
        ];
        let all_files: Vec<_> = nixos_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&nixos_files, &all_files);
        // 2 this-kind, 2 other-kind → individual listing (1 + 2 excludes = 3 > 2 files)
        assert!(
            result.excludes.is_empty(),
            "should not have excludes when individual listing is more concise, got: {:?}",
            result.excludes
        );
        assert_eq!(
            result.paths,
            vec!["common/a.nix", "common/b.nix"],
            "should list files individually"
        );
    }

    // When all other-kind files are in a subdirectory, compress them into a
    // single subdir/**/*.nix exclude pattern.
    #[test]
    fn derive_globs_compresses_subdir_excludes() {
        let mut nixos_files: Vec<(PathBuf, Classification)> = (0..5)
            .map(|i| {
                (
                    PathBuf::from(format!("common/nixos{i}.nix")),
                    dummy_classification(),
                )
            })
            .collect();
        nixos_files.push((
            PathBuf::from("common/sub/extra.nix"),
            dummy_classification(),
        ));

        // 3 library files all in common/hm/ subdirectory.
        let library_files: Vec<(PathBuf, Classification)> = (0..3)
            .map(|i| {
                (
                    PathBuf::from(format!("common/hm/lib{i}.nix")),
                    classification(NixFileKind::Library),
                )
            })
            .collect();

        let all_files: Vec<_> = nixos_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&nixos_files, &all_files);
        assert!(
            result.excludes.iter().any(|e| e == "common/hm/**/*.nix"),
            "should compress subdir into glob exclude, got excludes: {:?}",
            result.excludes
        );
    }

    // =========================================================================
    // Hierarchical merging tests
    // =========================================================================

    /// Sibling directory globs merge into a parent glob when all are pure.
    #[test]
    fn merge_sibling_globs_pure_directories() {
        // Three sibling directories, all nixos.
        let files = vec![
            (
                PathBuf::from("modules/networking/a.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/networking/b.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/services/c.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/services/d.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/hardware/e.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/hardware/f.nix"),
                dummy_classification(),
            ),
        ];
        let result = derive_glob_patterns(&files, &files);
        assert_eq!(
            result.paths,
            vec!["modules/**/*.nix"],
            "sibling pure-kind globs should merge into parent glob"
        );
        assert!(result.excludes.is_empty());
    }

    /// Sibling globs merge with excludes when some subdirectories are other-kind.
    #[test]
    fn merge_sibling_globs_with_excludes() {
        let nixos_files = vec![
            (
                PathBuf::from("modules/networking/a.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/networking/b.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/services/c.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/services/d.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/hardware/e.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/hardware/f.nix"),
                dummy_classification(),
            ),
        ];
        // One other-kind file under modules/hm/.
        let library_files = [(
            PathBuf::from("modules/hm/lib.nix"),
            classification(NixFileKind::Library),
        )];
        let all_files: Vec<_> = nixos_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&nixos_files, &all_files);
        assert_eq!(
            result.paths,
            vec!["modules/**/*.nix"],
            "should merge into parent glob with excludes"
        );
        assert!(
            result.excludes.contains(&"modules/hm/lib.nix".to_string()),
            "should exclude the other-kind file, got: {:?}",
            result.excludes
        );
    }

    /// Don't merge when excludes would make the result longer.
    #[test]
    fn merge_sibling_globs_skipped_when_not_concise() {
        let nixos_files = vec![
            (
                PathBuf::from("modules/networking/a.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/networking/b.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/services/c.nix"),
                dummy_classification(),
            ),
            (
                PathBuf::from("modules/services/d.nix"),
                dummy_classification(),
            ),
        ];
        // Many other-kind files — too many excludes to be worth merging.
        let library_files: Vec<_> = (0..10)
            .map(|i| {
                (
                    PathBuf::from(format!("modules/lib/f{i}.nix")),
                    classification(NixFileKind::Library),
                )
            })
            .collect();
        let all_files: Vec<_> = nixos_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&nixos_files, &all_files);
        // 2 child globs vs 1 parent + 10 excludes → keep children.
        assert!(
            !result.paths.contains(&"modules/**/*.nix".to_string()),
            "should not merge when excludes make it longer, got: {:?}",
            result.paths
        );
        assert_eq!(
            result.paths,
            vec!["modules/networking/**/*.nix", "modules/services/**/*.nix",]
        );
    }

    /// Multi-level merging: child merges first, then parent merges.
    #[test]
    fn merge_multi_level() {
        // a/b/x/*.nix, a/b/y/*.nix → a/b/**/*.nix
        // a/c/z/*.nix (2 files)    → a/c/**/*.nix (via subdir subsumption)
        // Then a/b/**/*.nix + a/c/**/*.nix → a/**/*.nix
        let files = vec![
            (PathBuf::from("a/b/x/1.nix"), dummy_classification()),
            (PathBuf::from("a/b/x/2.nix"), dummy_classification()),
            (PathBuf::from("a/b/y/3.nix"), dummy_classification()),
            (PathBuf::from("a/b/y/4.nix"), dummy_classification()),
            (PathBuf::from("a/c/z/5.nix"), dummy_classification()),
            (PathBuf::from("a/c/z/6.nix"), dummy_classification()),
        ];
        let result = derive_glob_patterns(&files, &files);
        assert_eq!(
            result.paths,
            vec!["a/**/*.nix"],
            "multi-level merging should collapse to top-level glob"
        );
        assert!(result.excludes.is_empty());
    }

    /// Many individual files sharing the same filename across sibling dirs
    /// should merge into a filename-specific glob like `packages/**/package.nix`.
    #[test]
    fn merge_by_filename_across_sibling_dirs() {
        // Simulates the llm-agents-nix layout:
        //   packages/foo/package.nix   (CallPackage)
        //   packages/foo/default.nix   (Library)
        //   packages/bar/package.nix   (CallPackage)
        //   packages/bar/default.nix   (Library)
        //   packages/baz/package.nix   (CallPackage)
        //   packages/baz/default.nix   (Library)
        let callpackage_files: Vec<(PathBuf, Classification)> = ["foo", "bar", "baz"]
            .iter()
            .map(|name| {
                (
                    PathBuf::from(format!("packages/{name}/package.nix")),
                    classification(NixFileKind::CallPackage),
                )
            })
            .collect();

        let library_files: Vec<(PathBuf, Classification)> = ["foo", "bar", "baz"]
            .iter()
            .map(|name| {
                (
                    PathBuf::from(format!("packages/{name}/default.nix")),
                    classification(NixFileKind::Library),
                )
            })
            .collect();

        let all_files: Vec<_> = callpackage_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&callpackage_files, &all_files);
        assert_eq!(
            result.paths,
            vec!["packages/**/package.nix"],
            "should merge into filename-specific glob, got: {:?}",
            result.paths
        );
        assert!(result.excludes.is_empty());
    }

    /// Filename merge with a false positive (same filename, different kind)
    /// should use the glob + exclude.
    #[test]
    fn merge_by_filename_with_false_positive_excludes() {
        let callpackage_files: Vec<(PathBuf, Classification)> = ["foo", "bar", "baz", "qux"]
            .iter()
            .map(|name| {
                (
                    PathBuf::from(format!("packages/{name}/package.nix")),
                    classification(NixFileKind::CallPackage),
                )
            })
            .collect();

        let library_files: Vec<(PathBuf, Classification)> = ["foo", "bar", "baz", "qux"]
            .iter()
            .map(|name| {
                (
                    PathBuf::from(format!("packages/{name}/default.nix")),
                    classification(NixFileKind::Library),
                )
            })
            .chain(std::iter::once((
                // This package.nix is Library, not CallPackage — a false positive.
                PathBuf::from("packages/special/package.nix"),
                classification(NixFileKind::Library),
            )))
            .collect();

        let all_files: Vec<_> = callpackage_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&callpackage_files, &all_files);
        assert_eq!(
            result.paths,
            vec!["packages/**/package.nix"],
            "should use filename-specific glob, got: {:?}",
            result.paths
        );
        assert_eq!(
            result.excludes,
            vec!["packages/special/package.nix"],
            "should exclude the false-positive file"
        );
    }

    /// Filename merge shouldn't happen when there are too few files to make it worthwhile.
    #[test]
    fn merge_by_filename_skipped_when_not_concise() {
        // Only 2 callpackage files, but 2 false positives — not worth it.
        let callpackage_files = vec![
            (
                PathBuf::from("packages/foo/package.nix"),
                classification(NixFileKind::CallPackage),
            ),
            (
                PathBuf::from("packages/bar/package.nix"),
                classification(NixFileKind::CallPackage),
            ),
        ];
        let library_files = [
            (
                PathBuf::from("packages/foo/default.nix"),
                classification(NixFileKind::Library),
            ),
            (
                PathBuf::from("packages/bar/default.nix"),
                classification(NixFileKind::Library),
            ),
            (
                PathBuf::from("packages/special1/package.nix"),
                classification(NixFileKind::Library),
            ),
            (
                PathBuf::from("packages/special2/package.nix"),
                classification(NixFileKind::Library),
            ),
        ];
        let all_files: Vec<_> = callpackage_files
            .iter()
            .chain(library_files.iter())
            .cloned()
            .collect();

        let result = derive_glob_patterns(&callpackage_files, &all_files);
        // 1 glob + 2 excludes = 3, vs 2 individual files. Not concise.
        assert_eq!(
            result.paths,
            vec!["packages/bar/package.nix", "packages/foo/package.nix",],
            "should keep individual files when merge is not concise"
        );
        assert!(result.excludes.is_empty());
    }

    // ======================================================================
    // Flake input detection tests
    // ======================================================================

    /// Helper to write a minimal flake.lock with the given root inputs.
    /// Each input is (input_name, node_key, owner, repo).
    fn write_flake_lock(root: &Path, inputs: &[(&str, &str, &str, &str)]) {
        let mut nodes = serde_json::Map::new();

        let mut root_inputs = serde_json::Map::new();
        for (input_name, node_key, owner, repo) in inputs {
            root_inputs.insert(
                input_name.to_string(),
                serde_json::Value::String(node_key.to_string()),
            );
            nodes.insert(
                node_key.to_string(),
                serde_json::json!({
                    "locked": { "type": "github" },
                    "original": { "owner": owner, "repo": repo, "type": "github" }
                }),
            );
        }

        nodes.insert(
            "root".to_string(),
            serde_json::json!({ "inputs": root_inputs }),
        );

        let lock = serde_json::json!({ "nodes": nodes, "root": "root", "version": 7 });
        std::fs::write(root.join("flake.lock"), lock.to_string()).unwrap();
    }

    #[test]
    fn detect_flake_inputs_nixpkgs_only() {
        let dir = tempfile::tempdir().unwrap();
        write_flake_lock(dir.path(), &[("nixpkgs", "nixpkgs", "nixos", "nixpkgs")]);

        let result = detect_flake_inputs(dir.path()).expect("should detect nixpkgs");
        assert_eq!(result.nixpkgs_input, "nixpkgs");
        assert!(result.home_manager_input.is_none());
    }

    #[test]
    fn detect_flake_inputs_with_home_manager() {
        let dir = tempfile::tempdir().unwrap();
        write_flake_lock(
            dir.path(),
            &[
                ("nixpkgs", "nixpkgs", "nixos", "nixpkgs"),
                (
                    "home-manager",
                    "home-manager",
                    "nix-community",
                    "home-manager",
                ),
            ],
        );

        let result = detect_flake_inputs(dir.path()).expect("should detect both");
        assert_eq!(result.nixpkgs_input, "nixpkgs");
        assert_eq!(result.home_manager_input.as_deref(), Some("home-manager"));
    }

    #[test]
    fn detect_flake_inputs_custom_nixpkgs_name() {
        let dir = tempfile::tempdir().unwrap();
        write_flake_lock(
            dir.path(),
            &[("nixpkgs-unstable", "nixpkgs-unstable", "nixos", "nixpkgs")],
        );

        let result = detect_flake_inputs(dir.path()).expect("should detect renamed nixpkgs");
        assert_eq!(result.nixpkgs_input, "nixpkgs-unstable");
    }

    #[test]
    fn detect_flake_inputs_skips_follows_input() {
        let dir = tempfile::tempdir().unwrap();

        // "a-follows" sorts before "nixpkgs" in any key order serde_json uses.
        let lock = serde_json::json!({
            "nodes": {
                "root": { "inputs": {
                    "a-follows": ["nixpkgs"],
                    "nixpkgs": "nixpkgs",
                } },
                "nixpkgs": {
                    "locked": { "type": "github" },
                    "original": { "owner": "nixos", "repo": "nixpkgs", "type": "github" }
                }
            },
            "root": "root",
            "version": 7
        });
        std::fs::write(dir.path().join("flake.lock"), lock.to_string()).unwrap();

        let result = detect_flake_inputs(dir.path()).expect("should skip follows input");
        assert_eq!(result.nixpkgs_input, "nixpkgs");
    }

    #[test]
    fn detect_flake_inputs_no_lock() {
        let dir = tempfile::tempdir().unwrap();
        assert!(detect_flake_inputs(dir.path()).is_none());
    }

    #[test]
    fn generate_toml_emits_stubs_generate_for_flake() {
        let dir = tempfile::tempdir().unwrap();
        write_flake_lock(dir.path(), &[("nixpkgs", "nixpkgs", "nixos", "nixpkgs")]);

        // Even with no context kinds, nixpkgs stubs.generate should be emitted.
        let by_kind = HashMap::new();
        let toml = generate_toml(&by_kind, dir.path());

        assert!(
            toml.contains("[stubs.generate]"),
            "should contain stubs.generate section"
        );
        assert!(
            toml.contains("(builtins.getFlake (toString ./.)).inputs.nixpkgs"),
            "should reference nixpkgs input"
        );
    }

    #[test]
    fn generate_toml_includes_hm_only_when_context_and_input() {
        let dir = tempfile::tempdir().unwrap();
        write_flake_lock(
            dir.path(),
            &[
                ("nixpkgs", "nixpkgs", "nixos", "nixpkgs"),
                (
                    "home-manager",
                    "home-manager",
                    "nix-community",
                    "home-manager",
                ),
            ],
        );

        // With home-manager context.
        let mut by_kind = HashMap::new();
        by_kind.insert(
            NixFileKind::HomeManagerModule,
            vec![(
                PathBuf::from("home/foo.nix"),
                classification(NixFileKind::HomeManagerModule),
            )],
        );
        let toml = generate_toml(&by_kind, dir.path());
        assert!(
            toml.contains("home-manager"),
            "should include home-manager in stubs.generate when context exists"
        );

        // Without home-manager context — hm line should be absent even though input exists.
        let by_kind_no_hm = HashMap::new();
        let toml_no_hm = generate_toml(&by_kind_no_hm, dir.path());
        assert!(
            !toml_no_hm.contains("home-manager"),
            "should not include home-manager without HM context"
        );
    }

    #[test]
    fn generate_toml_no_flake_emits_comment() {
        let dir = tempfile::tempdir().unwrap();
        // No flake.lock.

        let by_kind = HashMap::new();
        let toml = generate_toml(&by_kind, dir.path());

        assert!(
            toml.contains("# [stubs.generate]"),
            "should contain commented-out stubs.generate hint"
        );
        assert!(
            toml.contains("# nixpkgs = \"/path/to/nixpkgs\""),
            "should contain path example"
        );
        assert!(
            toml.contains("(<import pinned_nixpkgs>)"),
            "should contain expr example"
        );
    }

    #[test]
    fn generate_toml_project_includes_all_files() {
        let dir = tempfile::tempdir().unwrap();

        let mut by_kind = HashMap::new();
        // Context files (nixos).
        by_kind.insert(
            NixFileKind::NixosModule,
            vec![
                (
                    PathBuf::from("modules/a.nix"),
                    classification(NixFileKind::NixosModule),
                ),
                (
                    PathBuf::from("modules/b.nix"),
                    classification(NixFileKind::NixosModule),
                ),
            ],
        );
        // Non-context files (library).
        by_kind.insert(
            NixFileKind::Library,
            vec![(
                PathBuf::from("lib/utils.nix"),
                classification(NixFileKind::Library),
            )],
        );

        let toml = generate_toml(&by_kind, dir.path());

        // [project] includes should cover both context and non-context files.
        // Extract the [project] section specifically.
        let project_section = toml
            .split("[project]")
            .nth(1)
            .expect("should have [project] section");
        assert!(
            project_section.contains("includes = ["),
            "should have project includes: {toml}"
        );
        assert!(
            project_section.contains("modules/**/*.nix"),
            "should include context patterns in project includes: {toml}"
        );
        assert!(
            project_section.contains("lib/utils.nix"),
            "should include library patterns in project includes: {toml}"
        );
    }

    #[test]
    fn generate_toml_project_includes_plain_expressions() {
        let dir = tempfile::tempdir().unwrap();

        let mut by_kind = HashMap::new();
        by_kind.insert(
            NixFileKind::PlainExpression,
            vec![(
                PathBuf::from("test/foo.nix"),
                classification(NixFileKind::PlainExpression),
            )],
        );

        let toml = generate_toml(&by_kind, dir.path());

        assert!(
            toml.contains("includes = ["),
            "should have project includes: {toml}"
        );
        assert!(
            toml.contains("test/foo.nix"),
            "should include plain expression files: {toml}"
        );
    }

    /// Classify every file of a repo given as (path, contents), by path.
    fn classify_repo(files: &[(&str, &str)]) -> HashMap<String, NixFileKind> {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        for (path, contents) in files {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, contents).unwrap();
        }

        classify_project(root)
            .into_iter()
            .map(|(path, c)| (path.display().to_string(), c.kind))
            .collect()
    }

    const GENERIC_MODULE: &str = r#"{ config, lib, ... }: {
        options.services.foo.enable = lib.mkEnableOption "foo";
        config = lib.mkIf config.services.foo.enable {
            programs.bar.enable = true;
        };
    }"#;

    #[test]
    fn darwin_repo_modules_get_no_nixos_context() {
        let kinds = classify_repo(&[
            (
                "flake.nix",
                "{ outputs = _: { darwinModules.default = ./modules; }; }",
            ),
            ("modules/foo.nix", GENERIC_MODULE),
        ]);
        assert_eq!(kinds["modules/foo.nix"], NixFileKind::DarwinModule);
    }

    #[test]
    fn nixos_repo_modules_get_nixos_context() {
        let kinds = classify_repo(&[
            (
                "flake.nix",
                "{ outputs = _: { nixosModules.default = ./modules; }; }",
            ),
            ("modules/foo.nix", GENERIC_MODULE),
        ]);
        assert_eq!(kinds["modules/foo.nix"], NixFileKind::NixosModule);
    }

    #[test]
    fn custom_system_modules_get_no_context() {
        // devenv: its own module system, no NixOS outputs.
        let kinds = classify_repo(&[
            (
                "flake.nix",
                "{ outputs = _: { flakeModules.default = ./modules; }; }",
            ),
            (
                "src/modules/languages/foo.nix",
                r#"{ config, lib, pkgs, ... }: {
                    options.languages.foo.enable = lib.mkEnableOption "foo";
                    config = lib.mkIf config.languages.foo.enable {
                        packages = [ pkgs.foo ];
                        services.foo.enable = true;
                    };
                }"#,
            ),
        ]);
        assert_eq!(kinds["src/modules/languages/foo.nix"], NixFileKind::Module);
    }

    #[test]
    fn repo_default_skips_modules_setting_no_option_of_it() {
        // disko's own submodules in a repo exporting NixOS modules.
        let kinds = classify_repo(&[
            (
                "flake.nix",
                "{ outputs = _: { nixosModules.default = ./module.nix; }; }",
            ),
            (
                "lib/types/disk.nix",
                r#"{ config, lib, ... }: {
                    options.device = lib.mkOption { };
                    config._meta = { };
                }"#,
            ),
        ]);
        assert_eq!(kinds["lib/types/disk.nix"], NixFileKind::Module);
    }

    #[test]
    fn file_name_picks_system_in_mixed_repo() {
        // stylix: `hm.nix` / `nixos.nix` per target.
        let kinds = classify_repo(&[
            (
                "flake.nix",
                "{ outputs = _: { nixosModules.a = 1; homeModules.a = 1; darwinModules.a = 1; }; }",
            ),
            ("modules/qt/hm.nix", GENERIC_MODULE),
            ("modules/qt/nixos.nix", GENERIC_MODULE),
            ("modules/qt/darwin.nix", GENERIC_MODULE),
            ("modules/home-manager/sops.nix", GENERIC_MODULE),
            ("modules/qt/meta.nix", GENERIC_MODULE),
        ]);
        assert_eq!(kinds["modules/qt/hm.nix"], NixFileKind::HomeManagerModule);
        assert_eq!(kinds["modules/qt/nixos.nix"], NixFileKind::NixosModule);
        assert_eq!(kinds["modules/qt/darwin.nix"], NixFileKind::DarwinModule);
        assert_eq!(
            kinds["modules/home-manager/sops.nix"],
            NixFileKind::HomeManagerModule
        );
        assert_eq!(kinds["modules/qt/meta.nix"], NixFileKind::Module);
    }

    #[test]
    fn hm_options_beat_nixos_repo_default() {
        let kinds = classify_repo(&[
            (
                "flake.nix",
                "{ outputs = _: { nixosModules.default = ./modules; }; }",
            ),
            (
                "modules/qt.nix",
                r#"{ config, lib, ... }: {
                    config = lib.mkIf config.qt.enable { home.packages = [ ]; };
                }"#,
            ),
        ]);
        assert_eq!(kinds["modules/qt.nix"], NixFileKind::HomeManagerModule);
    }

    #[test]
    fn config_param_file_in_nixos_repo_is_not_module() {
        // nixvim tests/nixpkgs-mock.nix
        let kinds = classify_repo(&[
            (
                "flake.nix",
                "{ outputs = _: { nixosModules.default = ./modules; }; }",
            ),
            (
                "tests/nixpkgs-mock.nix",
                "{ config ? { }, ... }: { lib = { }; }",
            ),
        ]);
        assert_ne!(kinds["tests/nixpkgs-mock.nix"], NixFileKind::NixosModule);
    }

    const HM_MODULE: &str = r#"{ config, lib, ... }: {
        config = lib.mkIf config.programs.foo.enable { home.packages = [ ]; };
    }"#;

    #[test]
    fn repo_majority_names_system() {
        // home-manager: its flake exports only integration modules.
        let mut files: Vec<(String, &str)> = (0..9)
            .map(|i| (format!("modules/programs/p{i}.nix"), HM_MODULE))
            .collect();
        files.push(("nixos/default.nix".into(), GENERIC_MODULE));
        files.push(("tests/modules/foo.nix".into(), GENERIC_MODULE));
        let files: Vec<(&str, &str)> = files.iter().map(|(p, c)| (p.as_str(), *c)).collect();

        let kinds = classify_repo(&files);
        assert_eq!(
            kinds["tests/modules/foo.nix"],
            NixFileKind::HomeManagerModule
        );
        assert_eq!(kinds["nixos/default.nix"], NixFileKind::NixosModule);
    }

    #[test]
    fn repo_minority_names_no_system() {
        let mut files: Vec<(String, &str)> = (0..20)
            .map(|i| (format!("src/modules/m{i}.nix"), GENERIC_MODULE))
            .collect();
        files.push(("src/modules/machines/recovery.nix".into(), HM_MODULE));
        let files: Vec<(&str, &str)> = files.iter().map(|(p, c)| (p.as_str(), *c)).collect();

        let kinds = classify_repo(&files);
        assert_eq!(kinds["src/modules/m0.nix"], NixFileKind::Module);
    }

    #[test]
    fn generate_toml_has_no_context_for_unknown_systems() {
        let dir = tempfile::tempdir().unwrap();
        let mut by_kind = HashMap::new();
        for kind in [NixFileKind::DarwinModule, NixFileKind::Module] {
            by_kind.insert(
                kind,
                vec![(
                    PathBuf::from(format!("{kind:?}/a.nix")),
                    classification(kind),
                )],
            );
        }

        let toml = generate_toml(&by_kind, dir.path());
        assert!(!toml.contains("[context."), "{toml}");
        assert!(toml.contains("DarwinModule/a.nix"), "{toml}");
        assert!(toml.contains("Module/a.nix"), "{toml}");
    }

    fn dummy_classification() -> Classification {
        Classification {
            kind: NixFileKind::NixosModule,
            confidence: 0.8,
            explicit_context: None,
            reason: "test".into(),
            fits: Vec::new(),
        }
    }

    fn classification(kind: NixFileKind) -> Classification {
        Classification {
            kind,
            confidence: 0.8,
            explicit_context: None,
            reason: "test".into(),
            fits: Vec::new(),
        }
    }
}
