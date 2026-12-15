//! `.gitignore` rules for the project walk.
//!
//! Reads `.gitignore` files only: not `.git/info/exclude` or the global
//! excludes file.

use std::path::Path;

use ignore::gitignore::Gitignore;
use ignore::Match;
use serde::Deserialize;

const GITIGNORE: &str = ".gitignore";

/// Entries marking a repository root (`.git` is a file in a worktree).
/// `.gitignore` files above it don't apply to it.
const REPO_MARKERS: &[&str] = &[".git", ".jj"];

/// Whether the project walk skips gitignored paths: `[project] gitignore`
/// in tix.toml, a bool.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Deserialize)]
#[serde(from = "bool")]
pub enum GitignoreMode {
    #[default]
    Respect,
    Off,
}

impl From<bool> for GitignoreMode {
    fn from(respect: bool) -> Self {
        if respect {
            Self::Respect
        } else {
            Self::Off
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntryKind {
    File,
    Dir,
}

/// The `.gitignore` files in effect in a directory, shallowest first.
pub(crate) struct GitIgnores {
    rules: Vec<Gitignore>,
    mode: GitignoreMode,
}

impl GitIgnores {
    /// The rules in effect in `dir`: its `.gitignore` and those of its
    /// ancestors up to the enclosing repository root. Outside a repository,
    /// only `dir`'s own. With `GitignoreMode::Off`, none.
    pub(crate) fn at(dir: &Path, mode: GitignoreMode) -> Self {
        let mut ignores = Self {
            rules: Vec::new(),
            mode,
        };

        if let Some(repo) = dir.ancestors().find(|d| is_repo_root(d)) {
            let mut above: Vec<&Path> = dir
                .ancestors()
                .skip(1)
                .take_while(|d| d.starts_with(repo))
                .collect();
            above.reverse();
            for ancestor in above {
                ignores.enter(ancestor);
            }
        }

        ignores.enter(dir);
        ignores
    }

    /// Add `dir`'s `.gitignore`, if it has one. Returns whether it did.
    pub(crate) fn enter(&mut self, dir: &Path) -> bool {
        if self.mode == GitignoreMode::Off {
            return false;
        }

        let file = dir.join(GITIGNORE);
        if !file.is_file() {
            return false;
        }

        let (rules, err) = Gitignore::new(&file);
        if let Some(err) = err {
            log::warn!("{}: {err}", file.display());
        }
        self.rules.push(rules);
        true
    }

    /// Drop the `.gitignore` the last successful `enter` added.
    pub(crate) fn leave(&mut self) {
        self.rules.pop();
    }

    /// Whether the rules ignore `path` itself; its parent directories are not
    /// checked. Deeper files take precedence, as in git.
    pub(crate) fn ignores(&self, path: &Path, kind: EntryKind) -> bool {
        let is_dir = kind == EntryKind::Dir;
        for rules in self.rules.iter().rev() {
            match rules.matched(path, is_dir) {
                Match::Ignore(_) => return true,
                Match::Whitelist(_) => return false,
                Match::None => {}
            }
        }
        false
    }
}

/// Whether git ignores the file `relative` (to `base`), or a directory
/// between it and `base`. The file need not exist.
pub(crate) fn is_ignored(base: &Path, relative: &Path, mode: GitignoreMode) -> bool {
    let mut ignores = GitIgnores::at(base, mode);
    let mut path = base.to_path_buf();
    let mut components = relative.components().peekable();

    while let Some(component) = components.next() {
        path.push(component);
        let kind = match components.peek() {
            Some(_) => EntryKind::Dir,
            None => EntryKind::File,
        };
        if ignores.ignores(&path, kind) {
            return true;
        }
        if kind == EntryKind::Dir {
            ignores.enter(&path);
        }
    }

    false
}

fn is_repo_root(dir: &Path) -> bool {
    REPO_MARKERS.iter().any(|marker| dir.join(marker).exists())
}
