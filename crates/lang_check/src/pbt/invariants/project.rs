//! A temporary multi-file project checked by `InferenceCoordinator`, the
//! engine behind `tix check`/`tix inspect`.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use lang_ty::Scheme;
use tempfile::TempDir;

use crate::aliases::TypeAliasRegistry;
use crate::coordinator::{InferenceCoordinator, SyntaxProvider};
use crate::diagnostic::Severity;
use crate::SyntaxBundle;

/// What checking one file gives.
#[derive(Debug, PartialEq)]
pub(super) struct FileOutcome {
    pub signature: Option<Arc<Scheme>>,
    pub has_error: bool,
}

pub(super) struct Project {
    _dir: TempDir,
    paths: Vec<PathBuf>,
}

/// Name of file `i`, for `import ./<name>` in sources.
pub(super) fn file_name(i: usize) -> String {
    format!("f{i}.nix")
}

impl Project {
    /// Files `f0.nix`, `f1.nix`, ... with `sources` in order.
    pub fn new(sources: &[String]) -> Self {
        let dir = tempfile::tempdir().expect("tempdir");
        let paths = sources
            .iter()
            .enumerate()
            .map(|(i, src)| {
                let path = dir.path().join(file_name(i));
                std::fs::write(&path, src).expect("write source");
                path.canonicalize().expect("canonicalize")
            })
            .collect();
        Self { _dir: dir, paths }
    }

    /// Signatures of every file, demanded in `order` on a fresh
    /// coordinator; indexed by file.
    pub fn signatures(&self, order: &[usize]) -> Vec<Option<Arc<Scheme>>> {
        let coordinator = InferenceCoordinator::new();
        let mut signatures = vec![None; self.paths.len()];
        for &i in order {
            let result = coordinator
                .demand_file(&self.paths[i], &Provider)
                .expect("file infers");
            signatures[i] = result.signature.map(|sig| Scheme::new(sig.scheme.ty()));
        }
        signatures
    }

    /// Check file `i` (and, through it, its imports) on a fresh coordinator.
    /// Imports are inlined in the signature, so it compares with one of a
    /// file that defines the same things locally.
    pub fn check_file(&self, i: usize) -> FileOutcome {
        let result = InferenceCoordinator::new()
            .demand_file(&self.paths[i], &Provider)
            .expect("file infers");
        let has_error = result
            .check_result
            .diagnostics
            .iter()
            .any(|d| d.kind.severity() == Severity::Error);
        FileOutcome {
            signature: result
                .signature
                .map(|sig| Scheme::new(&super::inlined(&sig.scheme.ty().render()))),
            has_error,
        }
    }
}

struct Provider;

impl SyntaxProvider for Provider {
    fn syntax_for_file(&self, path: &Path) -> Option<SyntaxBundle> {
        let contents = std::fs::read_to_string(path).ok()?;
        let r = lang_ast::run_syntax_pipeline_for_file(path, &contents);
        Some(SyntaxBundle::new(
            path,
            r,
            Arc::new(TypeAliasRegistry::default()),
            Arc::default(),
        ))
    }
}
