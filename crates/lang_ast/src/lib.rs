// A lot of the code in this module is based on
// https://github.com/oxalica/nil/tree/main/crates/ide/src/def

mod ast_utils;
mod cancel;
pub mod classify;
mod comment;
pub mod imports;
mod line_index;
pub mod lint;
mod lower;
pub mod nameres;
pub mod narrow;
mod syntax_error;
pub use lang_ty::stack;

#[cfg(any(test, feature = "test_support"))]
pub mod tests;

use std::{fmt, ops, path::Path, sync::LazyLock};

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use cancel::Poller;
pub use cancel::{CancelCheck, Cancelled};
pub use comment::line_of_offset;
use comment::{
    gather_doc_comments, gather_ignore_lines, has_generated_marker, has_nocheck_directive,
};
use comment_parser::ParsedTy;
use derive_more::From;
use la_arena::{Arena, ArenaMap, Idx as Id};
pub use line_index::LineIndex;
use lower::lower;
pub use nameres::{
    compute_group_def, compute_name_resolution, compute_scopes, GroupedDefs, ModuleScopes,
    NameResolution,
};
use rnix::{NixLanguage, TextRange};
use rowan::ast::AstNode;
use smol_str::SmolStr;
use tracing::instrument;

/// CWD captured once at startup, used to shorten absolute paths in log output.
static CWD: LazyLock<Option<std::path::PathBuf>> = LazyLock::new(|| std::env::current_dir().ok());

/// Return a display-friendly path: strip the CWD prefix when possible,
/// otherwise return the full path. Used in tracing span fields.
pub fn display_path(p: &Path) -> String {
    if let Some(cwd) = CWD.as_deref() {
        if let Ok(rel) = p.strip_prefix(cwd) {
            return rel.display().to_string();
        }
    }
    p.display().to_string()
}

// ==============================================================================
// Syntax pipeline: parse → lower → nameres → SCC grouping
// ==============================================================================

/// Parse Nix source and lower to the Tix AST with source maps.
#[instrument(level = "info", skip_all, name = "parse+lower")]
pub fn parse_and_lower(contents: &str) -> (Module, ModuleSourceMap) {
    lower_parsed(&rnix::Root::parse(contents))
}

/// Lower an already-parsed tree to the Tix AST with source maps.
pub fn lower_parsed(parse: &rnix::Parse<rnix::Root>) -> (Module, ModuleSourceMap) {
    lower_polled(parse, &mut Poller::default())
}

/// Lowering that ticks `poller`. Once it fired, the walks stop early and
/// the result is partial: callers check the poller.
fn lower_polled(parse: &rnix::Parse<rnix::Root>, poller: &mut Poller) -> (Module, ModuleSourceMap) {
    let root = parse.tree();
    let nocheck = has_nocheck_directive(&root, poller);
    let source_text = root.syntax().text().to_string();
    let ignore_lines = gather_ignore_lines(&root, &source_text, poller);
    let generated = has_generated_marker(&source_text);

    let docs = gather_doc_comments(&root, poller);

    let (mut module, source_map) = lower(root, docs, poller);
    module.nocheck = nocheck;
    module.generated = generated;
    module.ignore_lines = ignore_lines;
    module
        .lower_diagnostics
        .extend(syntax_error::syntax_errors(parse));

    (module, source_map)
}

/// Pre-built indices over a Module's structure.
///
/// These avoid repeated O(all_exprs) linear scans in LSP handlers that need
/// to map names to their binding expressions or owning lambdas.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleIndices {
    /// Name → its binding value expression (for LetIn/AttrSet bindings).
    pub binding_expr: HashMap<NameId, ExprId>,
    /// Param/PatField name → the Lambda ExprId that owns it.
    pub param_to_lambda: HashMap<NameId, ExprId>,
}

/// Build pre-computed indices for a Module (binding expressions, param-to-lambda mappings).
#[instrument(level = "info", skip_all, name = "module_indices")]
pub fn compute_module_indices(module: &Module) -> ModuleIndices {
    let mut binding_expr = HashMap::default();
    let mut param_to_lambda = HashMap::default();

    for (expr_id, expr) in module.exprs() {
        match expr {
            Expr::LetIn { bindings, .. } | Expr::AttrSet { bindings, .. } => {
                for &(name_id, ref value) in bindings.statics.iter() {
                    match value {
                        BindingValue::Expr(e) | BindingValue::InheritFrom(e) => {
                            binding_expr.insert(name_id, *e);
                        }
                        // Plain `inherit x` — the value comes from the
                        // enclosing scope, not a local expression.
                        BindingValue::Inherit(_) => {}
                    }
                }
            }
            Expr::Lambda { param, pat, .. } => {
                if let Some(name_id) = param {
                    param_to_lambda.insert(*name_id, expr_id);
                }
                if let Some(pat) = pat {
                    for &(opt_name, _) in pat.fields.iter() {
                        if let Some(name_id) = opt_name {
                            param_to_lambda.insert(name_id, expr_id);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    ModuleIndices {
        binding_expr,
        param_to_lambda,
    }
}

/// All results from the syntax pipeline for a single file.
/// Produced by [`run_syntax_pipeline`].
#[derive(Debug, Clone)]
pub struct SyntaxResult {
    pub module: Module,
    pub source_map: ModuleSourceMap,
    pub module_indices: ModuleIndices,
    pub scopes: ModuleScopes,
    pub name_res: NameResolution,
    pub grouped_defs: GroupedDefs,
    /// Lint findings. Kept out of `module` because their byte ranges shift
    /// on every edit, and `module` is compared to skip re-inference.
    pub lints: Vec<LowerDiagnostic>,
}

/// Run the full syntax pipeline: parse → lower → module indices → scopes →
/// name resolution → SCC grouping.
pub fn run_syntax_pipeline(contents: &str) -> SyntaxResult {
    run_syntax_pipeline_on(&rnix::Root::parse(contents))
}

/// Like [`run_syntax_pipeline`], for an already-parsed tree.
pub fn run_syntax_pipeline_on(parse: &rnix::Parse<rnix::Root>) -> SyntaxResult {
    try_pipeline(parse, Poller::default()).expect(NO_HOOK)
}

/// Like [`run_syntax_pipeline_on`], stopping once `cancel` fires.
pub fn try_syntax_pipeline_on(
    parse: &rnix::Parse<rnix::Root>,
    cancel: CancelCheck,
) -> Result<SyntaxResult, Cancelled> {
    try_pipeline(parse, Poller::new(cancel))
}

const NO_HOOK: &str = "only a cancel hook cancels";

fn try_pipeline(
    parse: &rnix::Parse<rnix::Root>,
    mut poller: Poller,
) -> Result<SyntaxResult, Cancelled> {
    let lowered = lower_polled(parse, &mut poller);
    poller.check()?;
    syntax_pipeline_from_lowered(&parse.tree(), lowered, &mut poller)
}

fn syntax_pipeline_from_lowered(
    root: &rnix::Root,
    (module, source_map): (Module, ModuleSourceMap),
    poller: &mut Poller,
) -> Result<SyntaxResult, Cancelled> {
    let module_indices = compute_module_indices(&module);
    poller.check()?;

    let scopes = compute_scopes(&module);
    poller.check()?;

    let name_res = compute_name_resolution(&module, &scopes);
    poller.check()?;

    let grouped_defs = compute_group_def(&module, &name_res, &module_indices);
    poller.check()?;

    let lints = lint::lints(root, &module, &source_map, &name_res);

    Ok(SyntaxResult {
        module,
        source_map,
        module_indices,
        scopes,
        name_res,
        grouped_defs,
        lints,
    })
}

/// Like [`run_syntax_pipeline`], but wraps all work in a tracing span tagged
/// with the file path so sub-spans (`parse+lower`, `module_indices`, etc.)
/// appear nested under the file.
pub fn run_syntax_pipeline_for_file(path: &Path, contents: &str) -> SyntaxResult {
    let _span = tracing::info_span!("syntax_pipeline", file = %display_path(path)).entered();
    run_syntax_pipeline(contents)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Name {
    pub text: SmolStr,
    pub kind: NameKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NameKind {
    LetIn,
    PlainAttrset,
    RecAttrset,
    Param,
    PatField,
}

impl NameKind {
    pub fn is_definition(self) -> bool {
        !matches!(self, Self::PlainAttrset)
    }
}

// TODO: @OPTIMIZATION look into using a custom Id type.
pub type ExprId = Id<Expr>;
pub type NameId = Id<Name>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    exprs: Arena<Expr>,
    names: Arena<Name>,
    pub entry_expr: ExprId,
    pub type_dec_map: ModuleTypeDecMap,
    /// Doc-comment annotations, parsed once at lowering.
    pub annotations: ModuleAnnotations,
    /// Every file the module refers to, by expression or annotation.
    pub imports: Vec<imports::ImportSite>,
    /// Diagnostics emitted during AST lowering (e.g. duplicate keys).
    pub lower_diagnostics: Vec<LowerDiagnostic>,
    /// `true` when the file contains a `# tix-nocheck` comment — all diagnostics suppressed.
    pub nocheck: bool,
    /// `true` when a leading comment carries `@generated` (see
    /// `has_generated_marker`).
    pub generated: bool,
    /// 0-indexed line numbers where diagnostics should be suppressed (`# tix-ignore`).
    pub ignore_lines: HashSet<u32>,
}

impl Module {
    pub fn exprs(&self) -> impl ExactSizeIterator<Item = (ExprId, &Expr)> {
        self.exprs.iter()
    }

    pub fn names(&self) -> impl ExactSizeIterator<Item = (NameId, &Name)> {
        self.names.iter()
    }
}

impl ops::Index<ExprId> for Module {
    type Output = Expr;
    fn index(&self, index: ExprId) -> &Self::Output {
        &self.exprs[index]
    }
}

impl ops::Index<NameId> for Module {
    type Output = Name;
    fn index(&self, index: NameId) -> &Self::Output {
        &self.names[index]
    }
}

pub type AstPtr = rowan::ast::SyntaxNodePtr<NixLanguage>;

/// A diagnostic emitted during AST lowering (before type inference).
/// Uses raw `AstPtr` spans since `ExprId`s may not be available yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LowerDiagnostic {
    /// Two bindings in the same attrset/let-block use the same key.
    /// Nix allows this (the second silently overwrites the first),
    /// but it is almost always a mistake.
    DuplicateKey {
        key: SmolStr,
        first: AstPtr,
        second: AstPtr,
    },
    /// rnix failed to parse the source; the tree holds error recovery.
    SyntaxError { message: String, range: TextRange },
    /// A static lint finding.
    Lint { lint: lint::Lint, range: TextRange },
    /// A doc-comment annotation failed to parse.
    AnnotationError {
        /// The annotated name, when the annotation got that far.
        name: Option<SmolStr>,
        message: String,
        range: TextRange,
    },
}

pub type DocComment = String; // TODO: real type

pub type DocComments = Vec<DocComment>;

/// What a module's doc comments declare.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct ModuleAnnotations {
    /// `type: name :: T` declared for a name.
    pub(crate) names: ArenaMap<NameId, ParsedTy>,
    /// `context: name` on an expression.
    pub(crate) contexts: ArenaMap<ExprId, SmolStr>,
    /// Inline aliases (`/** type Pair = { fst: a, snd: b }; */`,
    /// `# type Nullable = a | null;`), in source order. File-scoped: loaded
    /// into the alias registry before inference, and exported to importers.
    pub aliases: Vec<(SmolStr, ParsedTy)>,
}

impl ModuleAnnotations {
    /// The type declared for `name`.
    pub fn name_ty(&self, name: NameId) -> Option<&ParsedTy> {
        self.names.get(name)
    }

    /// Every name's declared type.
    pub fn name_tys(&self) -> impl Iterator<Item = (NameId, &ParsedTy)> {
        self.names.iter()
    }

    /// The context named on `expr`.
    pub fn context(&self, expr: ExprId) -> Option<&SmolStr> {
        self.contexts.get(expr)
    }
}

#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct ModuleTypeDecMap {
    expr_map: ArenaMap<ExprId, DocComments>,
    name_map: ArenaMap<NameId, DocComments>,
}

impl ModuleTypeDecMap {
    pub fn docs_for_expr(&self, expr_id: ExprId) -> Option<&DocComments> {
        self.expr_map.get(expr_id)
    }

    pub fn insert_expr(&mut self, expr_id: ExprId, comments: DocComments) {
        self.expr_map.insert(expr_id, comments);
    }

    pub fn docs_for_name(&self, name_id: NameId) -> Option<&DocComments> {
        self.name_map.get(name_id)
    }

    pub fn insert_name(&mut self, name_id: NameId, comments: DocComments) {
        self.name_map.insert(name_id, comments);
    }

    /// Iterate over per-expression doc comments.
    pub fn expr_docs(&self) -> impl Iterator<Item = (ExprId, &DocComments)> {
        self.expr_map.iter()
    }

    /// Iterate over per-name doc comments.
    pub fn name_docs(&self) -> impl Iterator<Item = (NameId, &DocComments)> {
        self.name_map.iter()
    }
}

#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct ModuleSourceMap {
    expr_map: HashMap<AstPtr, ExprId>,
    expr_map_rev: ArenaMap<ExprId, AstPtr>,
    name_map: HashMap<AstPtr, NameId>,
    name_map_rev: ArenaMap<NameId, AstPtr>, // TODO: nil has this a Vec<AstPtr>, will probably matter later
}

impl ModuleSourceMap {
    pub fn shrink_to_fit(&mut self) {
        self.expr_map.shrink_to_fit();
        self.expr_map_rev.shrink_to_fit();
        self.name_map.shrink_to_fit();
        self.name_map_rev.shrink_to_fit();
    }

    pub fn expr_for_node(&self, node: AstPtr) -> Option<ExprId> {
        self.expr_map.get(&node).copied()
    }

    pub fn node_for_expr(&self, expr_id: ExprId) -> Option<AstPtr> {
        self.expr_map_rev.get(expr_id).cloned()
    }

    pub fn name_for_node(&self, node: AstPtr) -> Option<NameId> {
        self.name_map.get(&node).copied()
    }

    pub fn nodes_for_name(&self, name_id: NameId) -> impl Iterator<Item = AstPtr> + '_ {
        self.name_map_rev.get(name_id).into_iter().cloned()
    }

    pub fn insert_expr(&mut self, expr: ExprId, ptr: AstPtr) {
        self.expr_map.insert(ptr, expr);
        self.expr_map_rev.insert(expr, ptr);
    }

    pub fn insert_name(&mut self, name: NameId, ptr: AstPtr) {
        self.name_map.insert(ptr, name);
        self.name_map_rev.insert(name, ptr);
    }
}

type NixPath = String; // TODO: real type

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Literal {
    Float(ordered_float::OrderedFloat<f64>),
    Integer(i64),
    String(SmolStr),
    Path(NixPath),
    Uri, // TODO:
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pat {
    pub fields: Box<[(Option<NameId>, Option<ExprId>)]>,
    pub ellipsis: bool,
}
pub type Attrpath = Box<[ExprId]>;

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Expr {
    Missing, // for an invalid parsed expression. Allows us to parse as much as we can and leave "holes"
    Apply {
        fun: ExprId,
        arg: ExprId,
    },
    IfThenElse {
        cond: ExprId,
        then_body: ExprId,
        else_body: ExprId,
    },
    Literal(Literal),
    Lambda {
        // at least one of these should be set, if both are they should be the same "type"
        param: Option<NameId>,
        pat: Option<Pat>,
        body: ExprId,
    },
    LetIn {
        bindings: Bindings,
        body: ExprId,
    },
    List(Box<[ExprId]>),
    BinOp {
        lhs: ExprId,
        rhs: ExprId,
        op: BinOP,
    },
    AttrSet {
        is_rec: bool,
        bindings: Bindings,
    },
    UnaryOp {
        op: rnix::ast::UnaryOpKind,
        expr: ExprId,
    },
    Reference(SmolStr),
    Select {
        set: ExprId,
        attrpath: Attrpath,
        default_expr: Option<ExprId>,
    },
    HasAttr {
        set: ExprId,
        attrpath: Attrpath,
    },
    With {
        env: ExprId,
        body: ExprId,
    },
    Assert {
        cond: ExprId,
        body: ExprId,
    },
    StringInterpolation(Box<[InterpolPart<SmolStr>]>),
    PathInterpolation(Box<[InterpolPart<SmolStr>]>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OverloadBinOp {
    Add,
    Sub,
    Mul,
    Div,
}

// used mostly in pbt for file generation
impl From<OverloadBinOp> for String {
    fn from(value: OverloadBinOp) -> Self {
        let v = match value {
            OverloadBinOp::Add => "+",
            OverloadBinOp::Sub => "-",
            OverloadBinOp::Mul => "*",
            OverloadBinOp::Div => "/",
        };

        v.to_string()
    }
}

impl fmt::Display for OverloadBinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OverloadBinOp::Add => write!(f, "+"),
            OverloadBinOp::Sub => write!(f, "-"),
            OverloadBinOp::Mul => write!(f, "*"),
            OverloadBinOp::Div => write!(f, "/"),
        }
    }
}

impl OverloadBinOp {
    pub fn is_add(&self) -> bool {
        matches!(self, OverloadBinOp::Add)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoolBinOp {
    And,
    Implication,
    Or,
}

// used mostly in pbt for file generation
impl From<BoolBinOp> for String {
    fn from(value: BoolBinOp) -> Self {
        match value {
            BoolBinOp::And => "&&".to_string(),
            BoolBinOp::Implication => "->".to_string(),
            BoolBinOp::Or => "||".to_string(),
        }
    }
}

/// Bin ops like equality or less than that operate on expressions but return a bool
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprBinOp {
    Less,
    LessOrEq,
    More,
    MoreOrEq,
    NotEqual,
    Equal,
}

#[derive(Debug, From, Clone, Copy, PartialEq, Eq)]
#[from(forward)]
pub enum NormalBinOp {
    Expr(ExprBinOp),
    Bool(BoolBinOp),
    ListConcat,
    AttrUpdate,
}

#[derive(Debug, From, Clone, Copy, PartialEq, Eq)]
pub enum BinOP {
    Overload(OverloadBinOp),
    #[from(NormalBinOp, ExprBinOp, BoolBinOp)]
    Normal(NormalBinOp),
}

impl From<rnix::ast::BinOpKind> for BinOP {
    fn from(value: rnix::ast::BinOpKind) -> Self {
        match value {
            rnix::ast::BinOpKind::Concat => BinOP::Normal(NormalBinOp::ListConcat),
            rnix::ast::BinOpKind::Update => BinOP::Normal(NormalBinOp::AttrUpdate),

            rnix::ast::BinOpKind::Add => BinOP::Overload(OverloadBinOp::Add),
            rnix::ast::BinOpKind::Sub => BinOP::Overload(OverloadBinOp::Sub),
            rnix::ast::BinOpKind::Mul => BinOP::Overload(OverloadBinOp::Mul),
            rnix::ast::BinOpKind::Div => BinOP::Overload(OverloadBinOp::Div),

            rnix::ast::BinOpKind::And => BinOP::Normal(NormalBinOp::Bool(BoolBinOp::And)),
            rnix::ast::BinOpKind::Or => BinOP::Normal(NormalBinOp::Bool(BoolBinOp::Or)),
            rnix::ast::BinOpKind::Implication => {
                BinOP::Normal(NormalBinOp::Bool(BoolBinOp::Implication))
            }

            rnix::ast::BinOpKind::Equal => BinOP::Normal(NormalBinOp::Expr(ExprBinOp::Equal)),
            rnix::ast::BinOpKind::Less => BinOP::Normal(NormalBinOp::Expr(ExprBinOp::Less)),
            rnix::ast::BinOpKind::LessOrEq => BinOP::Normal(NormalBinOp::Expr(ExprBinOp::LessOrEq)),
            rnix::ast::BinOpKind::More => BinOP::Normal(NormalBinOp::Expr(ExprBinOp::More)),
            rnix::ast::BinOpKind::MoreOrEq => BinOP::Normal(NormalBinOp::Expr(ExprBinOp::MoreOrEq)),
            rnix::ast::BinOpKind::NotEqual => BinOP::Normal(NormalBinOp::Expr(ExprBinOp::NotEqual)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bindings {
    pub statics: Box<[(NameId, BindingValue)]>,
    pub inherit_froms: Box<[ExprId]>,
    pub dynamics: Box<[(ExprId, ExprId)]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BindingValue {
    Expr(ExprId),
    Inherit(ExprId),
    // This is a "fake" select expression, it should not be walked during tree traversal
    InheritFrom(ExprId),
}

impl Bindings {
    pub fn walk_child_exprs(&self, mut f: impl FnMut(ExprId)) {
        for (_, value) in self.statics.iter() {
            match value {
                BindingValue::Inherit(e) | BindingValue::Expr(e) => f(*e),
                BindingValue::InheritFrom(_) => {}
            }
        }
        for &e in self.inherit_froms.iter() {
            f(e);
        }
        for &(k, v) in self.dynamics.iter() {
            f(k);
            f(v);
        }
    }
}

impl Expr {
    pub fn walk_child_exprs(&self, mut f: impl FnMut(ExprId)) {
        match self {
            Self::Missing | Self::Reference(_) | Self::Literal(_) => {}
            Self::Lambda {
                pat,
                body,
                param: _,
            } => {
                if let Some(p) = pat {
                    p.fields
                        .iter()
                        .filter_map(|&(_, default_expr)| default_expr)
                        .for_each(&mut f);
                }
                f(*body);
            }
            Self::UnaryOp { expr, op: _ } => f(*expr),
            Self::Assert { body: a, cond: b }
            | Self::With { env: a, body: b }
            | Self::BinOp {
                lhs: a,
                rhs: b,
                op: _,
            }
            | Self::Apply { fun: a, arg: b } => {
                f(*a);
                f(*b);
            }
            Self::IfThenElse {
                cond,
                then_body,
                else_body,
            } => {
                f(*cond);
                f(*then_body);
                f(*else_body);
            }
            Self::HasAttr { set, attrpath } => {
                f(*set);
                attrpath.iter().copied().for_each(f);
            }
            Self::Select {
                set,
                attrpath,
                default_expr,
            } => {
                f(*set);
                attrpath.iter().copied().for_each(&mut f);
                if let &Some(e) = default_expr {
                    f(e);
                }
            }
            Self::List(xs) => {
                xs.iter().copied().for_each(f);
            }
            Self::LetIn { bindings, body } => {
                bindings.walk_child_exprs(&mut f);
                f(*body);
            }
            Self::AttrSet {
                is_rec: _,
                bindings,
            } => {
                bindings.walk_child_exprs(f);
            }
            Self::StringInterpolation(parts) | Self::PathInterpolation(parts) => {
                for part in parts.iter() {
                    if let InterpolPart::Interpol(e) = part {
                        f(*e)
                    }
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InterpolPart<T> {
    Literal(T),
    Interpol(ExprId),
}
