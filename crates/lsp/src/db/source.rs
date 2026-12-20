// ==============================================================================
// Syntax queries: parse, lower, imports, context args
// ==============================================================================

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::{Arc, LazyLock};

use comment_parser::ParsedTy;
use lang_ast::{CancelCheck, NameResolution};
use lang_ast::{
    ExprId, GroupedDefs, LowerDiagnostic, Module, ModuleIndices, ModuleScopes, ModuleSourceMap,
    NameId,
};
use lang_check::imports::{import_table, ImportTable};
use rustc_hash::FxHashMap as HashMap;
use smol_str::SmolStr;

use super::inputs::{Config, SourceFile};
use super::Db;
use crate::convert::LineIndex;

/// A parsed file. Holds the green tree (`Send`); call [`Parsed::tree`] for
/// an `rnix::Root` at the use site.
#[derive(Clone)]
pub struct Parsed(rnix::Parse<rnix::Root>);

impl Parsed {
    pub fn tree(&self) -> rnix::Root {
        self.0.tree()
    }

    /// The underlying parse (cheap to clone: shares the green tree).
    pub fn parse(&self) -> &rnix::Parse<rnix::Root> {
        &self.0
    }
}

/// Missing files parse as empty text. At most 128 trees stay memoized;
/// evicted ones are re-parsed on demand.
#[salsa::tracked(returns(ref), no_eq, lru = 128)]
pub fn parse(db: &dyn Db, file: SourceFile) -> Parsed {
    let text = file.text(db).unwrap_or_default();
    Parsed(rnix::Root::parse(&text))
}

/// Whether the file exists. Separate from `text` so text edits don't
/// invalidate readers that only care about existence.
#[salsa::tracked]
pub fn file_exists(db: &dyn Db, file: SourceFile) -> bool {
    file.text(db).is_some()
}

#[salsa::tracked(returns(ref), no_eq)]
pub fn line_index(db: &dyn Db, file: SourceFile) -> LineIndex {
    LineIndex::new(file.text(db).unwrap_or_default())
}

/// Position-independent lowering output. Compared by value, so edits that
/// don't change the AST (whitespace, comments) stop here.
/// Fields are `Arc`s so handler snapshots share them instead of copying.
#[derive(Debug, PartialEq, Eq)]
pub struct ModuleData {
    pub module: Arc<Module>,
    pub indices: Arc<ModuleIndices>,
    pub name_res: Arc<NameResolution>,
    pub grouped_defs: Arc<GroupedDefs>,
    pub scopes: Arc<ModuleScopes>,
}

/// Lowering output split into separately tracked fields: readers of
/// `module` are only invalidated when it changes, while `source_map`
/// (byte offsets, which shift on nearly every edit) is never compared.
#[salsa::tracked]
pub struct Syntax<'db> {
    #[tracked]
    #[returns(ref)]
    pub module: Arc<ModuleData>,

    #[tracked]
    #[no_eq]
    #[returns(ref)]
    pub source_map: Arc<ModuleSourceMap>,

    /// Lint findings: byte ranges, so never compared, like `source_map`.
    #[tracked]
    #[no_eq]
    #[returns(ref)]
    pub lints: Arc<Vec<LowerDiagnostic>>,
}

#[salsa::tracked]
pub fn syntax(db: &dyn Db, file: SourceFile) -> Syntax<'_> {
    let _span =
        tracing::info_span!("syntax", file = %lang_ast::display_path(file.path(db))).entered();
    let cancel = super::file_cancel_check(db, file, super::CancelPhase::Lowering);
    let mut result = lower(parse(db, file).parse(), cancel);
    let lints = std::mem::take(&mut result.lints);
    let (module, source_map) = split(result);
    Syntax::new(db, Arc::new(module), Arc::new(source_map), Arc::new(lints))
}

/// Syntax pipeline on `parse`, polling the cancel hook `cancel`, so a
/// pending write needn't wait for a big file's lowering.
fn lower(parse: &rnix::Parse<rnix::Root>, cancel: CancelCheck) -> lang_ast::SyntaxResult {
    match lang_ast::try_syntax_pipeline_on(parse, cancel) {
        Ok(result) => result,
        Err(lang_ast::Cancelled) => unreachable!("the database's cancel hook unwinds"),
    }
}

/// Syntax built outside salsa, so nothing stays memoized.
pub struct UntrackedSyntax {
    pub parsed: rnix::Parse<rnix::Root>,
    pub module: ModuleData,
    pub source_map: ModuleSourceMap,
}

pub fn syntax_untracked(db: &dyn Db, text: &str) -> UntrackedSyntax {
    let parsed = rnix::Root::parse(text);
    let (module, source_map) = split(lower(&parsed, db.cancel_check()));
    UntrackedSyntax {
        parsed,
        module,
        source_map,
    }
}

/// A file's module, for queries that read many files once: the import
/// closure (`file_signature`) and the project index (`imports`). Open files
/// use the memoized [`syntax`]; closed files are lowered outside salsa and
/// freed after `f`, because memoized syntax for thousands of files would
/// stay resident (salsa's LRU only evicts at the next revision).
pub fn with_module<R>(db: &dyn Db, file: SourceFile, f: impl FnOnce(&ModuleData) -> R) -> R {
    if file.open(db) {
        return f(module_data(db, file));
    }

    let text = file.text(db).unwrap_or_default();
    f(&syntax_untracked(db, &text).module)
}

fn split(r: lang_ast::SyntaxResult) -> (ModuleData, ModuleSourceMap) {
    let module = ModuleData {
        module: Arc::new(r.module),
        indices: Arc::new(r.module_indices),
        name_res: Arc::new(r.name_res),
        grouped_defs: Arc::new(r.grouped_defs),
        scopes: Arc::new(r.scopes),
    };
    (module, r.source_map)
}

/// Shorthand for the module half of [`syntax`].
pub fn module_data(db: &dyn Db, file: SourceFile) -> &Arc<ModuleData> {
    syntax(db, file).module(db)
}

/// Directory that relative imports of `file` resolve against.
pub fn base_dir(db: &dyn Db, file: SourceFile) -> PathBuf {
    file.path(db)
        .parent()
        .unwrap_or(Path::new("/"))
        .to_path_buf()
}

/// Resolved import paths of a file. Path resolution only: no types.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct FileImports {
    /// Every import site resolved to its canonical target.
    pub table: Arc<ImportTable>,
    /// Import sub-expressions (Apply, callee, Literal) → target path.
    pub targets: HashMap<ExprId, PathBuf>,
    /// Names bound to an import → target path (Select-through-import nav).
    pub name_to_import: HashMap<NameId, PathBuf>,
    /// Distinct value-import target paths, sorted.
    pub paths: Vec<PathBuf>,
    /// Whether the file's type exports need inference (`typeof` targets),
    /// which depends on its value imports.
    pub exports_infer: bool,
}

#[salsa::tracked(returns(ref))]
pub fn imports(db: &dyn Db, file: SourceFile) -> Arc<FileImports> {
    with_module(db, file, |data| file_imports(db, file, data))
}

pub fn file_imports(db: &dyn Db, file: SourceFile, data: &ModuleData) -> Arc<FileImports> {
    let dir = base_dir(db, file);
    let table = import_table(&data.module, &data.name_res, &dir);
    let targets = table.nav_targets();
    let name_to_import =
        crate::state::build_name_to_import(&data.module, &targets, &data.grouped_defs, Some(&dir));
    let paths: BTreeSet<PathBuf> = table.values.iter().map(|v| v.target.clone()).collect();
    let exports = lang_check::extract_type_exports(&data.module);

    Arc::new(FileImports {
        table: Arc::new(table),
        targets,
        name_to_import,
        paths: paths.into_iter().collect(),
        exports_infer: !lang_check::find_typeof_targets(&exports).is_empty(),
    })
}

/// The import table of `file`, whose module is `data`. Open files share
/// the memoized [`imports`]; closed ones (import closure members) resolve
/// it from `data` rather than lower the file a second time.
pub fn import_table_of(db: &dyn Db, file: SourceFile, data: &ModuleData) -> Arc<ImportTable> {
    if file.open(db) {
        return Arc::clone(&imports(db, file).table);
    }
    Arc::new(import_table(
        &data.module,
        &data.name_res,
        &base_dir(db, file),
    ))
}

/// Context args (tix.toml `[context.*]`) for a file. Compared by pointer:
/// the maps are shared with the preloaded config and only change with it.
#[derive(Clone, Debug)]
pub struct ContextArgs(pub Arc<HashMap<SmolStr, ParsedTy>>);

impl Default for ContextArgs {
    /// One shared empty map, so files without a context compare equal.
    fn default() -> Self {
        static EMPTY: LazyLock<Arc<HashMap<SmolStr, ParsedTy>>> = LazyLock::new(Arc::default);
        Self(Arc::clone(&EMPTY))
    }
}

impl PartialEq for ContextArgs {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for ContextArgs {}

#[salsa::tracked(returns(ref))]
pub fn context_args(db: &dyn Db, file: SourceFile) -> ContextArgs {
    let contexts = Config::get(db).contexts(db);
    let Some(dir) = &contexts.config_dir else {
        return ContextArgs::default();
    };

    tix_project::config::context_for_file(file.path(db), dir, &contexts.contexts)
        .map(|ctx| ContextArgs(Arc::clone(&ctx.args)))
        .unwrap_or_default()
}
