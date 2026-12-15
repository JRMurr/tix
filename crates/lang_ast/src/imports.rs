// ==============================================================================
// Import sites: every file a module refers to
// ==============================================================================
//
// Recorded once at lowering. Paths are kept as written; resolving them
// against the file's directory (and checking that `import` isn't shadowed)
// is up to the consumer, which has the file system and name resolution.

use la_arena::Arena;
use smol_str::SmolStr;

use comment_parser::ParsedTy;

use crate::{Expr, ExprId, Literal, Module, NameId};

const IMPORT: &str = "import";
const BUILTINS: &str = "builtins";
const CALL_PACKAGE: &str = "callPackage";

/// A file path a module refers to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportSite {
    /// The path as written: `./x.nix`, `../dir`, `<nixpkgs>`.
    pub path: SmolStr,
    pub kind: ImportKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportKind {
    /// `import ./x` or `builtins.import ./x`.
    Import {
        apply: ExprId,
        callee: ExprId,
        arg: ExprId,
    },
    /// `callPackage ./x args`: the outer and inner applications.
    CallPackage {
        outer: ExprId,
        inner: ExprId,
        arg: ExprId,
    },
    /// `import("./x").T` in an annotation.
    Type(AnnotationAnchor),
    /// `typeof import("./x")` in an annotation.
    TypeOf(AnnotationAnchor),
}

/// What an annotation is written on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnnotationAnchor {
    Name(NameId),
    Expr(ExprId),
    /// An inline alias: file-scoped.
    File,
}

/// How an import's callee is spelled. Name resolution decides whether it
/// is the builtin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportCallee {
    /// `import`
    Bare(ExprId),
    /// `builtins.import`: the `builtins` reference.
    Qualified(ExprId),
}

impl ImportKind {
    /// The callee of an `import` site.
    pub fn import_callee(&self, module: &Module) -> Option<ImportCallee> {
        let ImportKind::Import { callee, .. } = *self else {
            return None;
        };
        match &module[callee] {
            Expr::Select { set, .. } => Some(ImportCallee::Qualified(*set)),
            _ => Some(ImportCallee::Bare(callee)),
        }
    }
}

/// `import`, `builtins.import` and `callPackage` sites with a literal path.
pub(crate) fn value_imports(exprs: &Arena<Expr>) -> Vec<ImportSite> {
    let mut sites = Vec::new();

    for (apply, expr) in exprs.iter() {
        let Expr::Apply { fun, arg } = *expr else {
            continue;
        };

        if let Some(path) = path_literal(exprs, arg) {
            if is_import(exprs, fun) {
                sites.push(ImportSite {
                    path,
                    kind: ImportKind::Import {
                        apply,
                        callee: fun,
                        arg,
                    },
                });
            }
        }

        let Expr::Apply {
            fun: callee,
            arg: path_arg,
        } = exprs[fun]
        else {
            continue;
        };
        if !is_callpackage(exprs, callee) {
            continue;
        }
        let Some(path) = path_literal(exprs, path_arg) else {
            continue;
        };
        sites.push(ImportSite {
            path,
            kind: ImportKind::CallPackage {
                outer: apply,
                inner: fun,
                arg: path_arg,
            },
        });
    }

    sites
}

/// `import("p").T` and `typeof import("p")` in `ty`.
pub(crate) fn type_imports(ty: &ParsedTy, anchor: AnnotationAnchor, out: &mut Vec<ImportSite>) {
    ty.visit(&mut |node| {
        let (path, kind) = match node {
            ParsedTy::ImportType(path, _) => (path, ImportKind::Type(anchor)),
            ParsedTy::TypeOfImport(path) => (path, ImportKind::TypeOf(anchor)),
            _ => return,
        };
        out.push(ImportSite {
            path: path.into(),
            kind,
        });
    });
}

fn path_literal(exprs: &Arena<Expr>, expr: ExprId) -> Option<SmolStr> {
    match &exprs[expr] {
        Expr::Literal(Literal::Path(path)) => Some(path.into()),
        _ => None,
    }
}

/// `import` or `builtins.import`.
fn is_import(exprs: &Arena<Expr>, callee: ExprId) -> bool {
    match &exprs[callee] {
        Expr::Reference(name) => name == IMPORT,
        Expr::Select {
            set,
            attrpath,
            default_expr: None,
        } => {
            matches!(&exprs[*set], Expr::Reference(name) if name == BUILTINS)
                && matches!(&**attrpath, [attr] if is_string(exprs, *attr, IMPORT))
        }
        _ => false,
    }
}

/// `callPackage` or `<expr>.callPackage`. Not `callPackageWith`, whose
/// arguments differ.
fn is_callpackage(exprs: &Arena<Expr>, callee: ExprId) -> bool {
    match &exprs[callee] {
        Expr::Reference(name) => name == CALL_PACKAGE,
        Expr::Select { attrpath, .. } => attrpath
            .last()
            .is_some_and(|&last| is_string(exprs, last, CALL_PACKAGE)),
        _ => false,
    }
}

fn is_string(exprs: &Arena<Expr>, expr: ExprId, text: &str) -> bool {
    matches!(&exprs[expr], Expr::Literal(Literal::String(s)) if s == text)
}
