pub mod aliases;
mod annotations;
mod budget;
mod builtins;
mod cancel;
use budget::Budget;
pub use cancel::{CancelCheck, InferOutcome};
pub(crate) mod collect;
mod constrain;
pub mod coordinator;
pub mod diagnostic;
pub mod file_graph;
pub mod imports;
mod infer;
mod limits;
pub use infer::rss_mb;
pub use limits::{GeneratedFiles, InferenceLimits, DEFAULT_BINDING_BUDGET};
pub(crate) mod infer_expr;
mod key_ops;
mod mapped;
mod narrow;
mod nf;
mod operators;
mod predicate;
mod solve;
pub(crate) mod storage;
pub(crate) mod type_table;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod pbt;

#[cfg(test)]
mod multi_file_tests;

#[cfg(test)]
mod signature_tests;

#[cfg(test)]
mod solve_tests;

#[cfg(test)]
mod alias_app_tests;

#[cfg(test)]
mod narrow_tests;

#[cfg(test)]
mod operator_tests;

#[cfg(test)]
mod stress_programs;

#[cfg(test)]
mod scaling_tests;

use aliases::TypeAliasRegistry;
use comment_parser::{ParsedTy, TypeVarValue};
use derive_more::Debug;
use diagnostic::TixDiagnostic;
use infer_expr::{PendingHasField, PendingMerge, PendingOverload, PendingWithFallback};
use la_arena::ArenaMap;
use lang_ast::{Expr, ExprId, Module, NameId, NameResolution, OverloadBinOp};
use lang_ty::{OutputTy, OwnedTy, PrimitiveTy, Ty, TyRef, TypeArena};
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use std::sync::Arc;
use thiserror::Error;
use tracing::instrument;
use type_table::TypeTable;

/// Extract type alias declarations from a Module's doc comments.
/// Returns a map of alias name → ParsedTy body. These are the types that
/// other files can import via `import("./path.nix").TypeName`.
pub fn extract_type_exports(module: &lang_ast::Module) -> HashMap<smol_str::SmolStr, ParsedTy> {
    module.annotations.aliases.iter().cloned().collect()
}

/// For exported type aliases that contain `typeof varname`, return the
/// set of binding names whose types need to be inferred.
pub fn find_typeof_targets(
    exports: &HashMap<smol_str::SmolStr, ParsedTy>,
) -> HashSet<smol_str::SmolStr> {
    let mut targets = HashSet::default();
    for body in exports.values() {
        collect_typeof_names(body, &mut targets);
    }
    targets
}

fn collect_typeof_names(ty: &ParsedTy, out: &mut HashSet<smol_str::SmolStr>) {
    match ty {
        ParsedTy::TypeOf(name) => {
            out.insert(name.clone());
        }
        ParsedTy::Param(inner)
        | ParsedTy::Return(inner)
        | ParsedTy::Pred(inner)
        | ParsedTy::Neg(inner)
        | ParsedTy::FieldAccess(inner, _) => {
            collect_typeof_names(&inner.0, out);
        }
        ParsedTy::Lambda { param, body }
        | ParsedTy::Map {
            src: param,
            mapper: body,
            ..
        } => {
            collect_typeof_names(&param.0, out);
            collect_typeof_names(&body.0, out);
        }
        ParsedTy::List(inner) => {
            collect_typeof_names(&inner.0, out);
        }
        ParsedTy::KeyOp(op) => {
            for arg in op.args().chain(op.key_set()) {
                collect_typeof_names(&arg.0, out);
            }
        }
        ParsedTy::AttrSet(attr) => {
            for val in attr.fields.values() {
                collect_typeof_names(&val.0, out);
            }
            if let Some(dyn_ty) = &attr.dyn_ty {
                collect_typeof_names(&dyn_ty.0, out);
            }
        }
        ParsedTy::Union(members) | ParsedTy::Intersection(members) => {
            for m in members {
                collect_typeof_names(&m.0, out);
            }
        }
        ParsedTy::Abs { .. } | ParsedTy::App { .. } => {
            ty.for_each_child(&mut |child| collect_typeof_names(child, out));
        }
        // Leaf variants: Primitive, TyVar, Top, Bottom, ImportType, TypeOfImport
        _ => {}
    }
}

/// Given a binding name and grouped defs, find the SCC group index
/// that contains the binding. Returns None if not found.
pub fn find_scc_group_for_name(
    module: &lang_ast::Module,
    groups: &lang_ast::GroupedDefs,
    name: &str,
) -> Option<usize> {
    for (i, group) in groups.iter().enumerate() {
        for def in group {
            if module[def.name()].text.as_str() == name {
                return Some(i);
            }
        }
    }
    None
}

/// Convert an `OwnedTy` (OutputTy in a TypeArena) to a `ParsedTy`.
///
/// This conversion is lossy: `Named` wrappers are discarded, `Neg` types
/// become `Top`, and type variable indices map to letter names (0→"a", etc.).
/// Sufficient for concrete types like attrset shapes.
pub fn owned_ty_to_parsed_ty(owned: &OwnedTy) -> ParsedTy {
    output_ty_to_parsed_ty(&owned.arena, owned.root)
}

fn output_ty_to_parsed_ty(arena: &lang_ty::TypeArena, ty_ref: TyRef) -> ParsedTy {
    use comment_parser::ParsedTyRef;

    match arena.get(ty_ref) {
        OutputTy::Primitive(p) => ParsedTy::Primitive(*p),
        OutputTy::Op(op) => {
            ParsedTy::Op(op.map(|&arg| ParsedTyRef::from(output_ty_to_parsed_ty(arena, arg))))
        }
        OutputTy::StrLit(text) => ParsedTy::StrLit(text.clone()),
        OutputTy::TyVar(n) => {
            // Map variable index to a letter name: 0→"a", 1→"b", ...
            let letter = (b'a' + (*n as u8 % 26)) as char;
            ParsedTy::TyVar(TypeVarValue::Generic(smol_str::SmolStr::from(
                letter.to_string(),
            )))
        }
        OutputTy::List(inner) => {
            ParsedTy::List(ParsedTyRef::from(output_ty_to_parsed_ty(arena, *inner)))
        }
        OutputTy::Lambda { param, body } => ParsedTy::Lambda {
            param: ParsedTyRef::from(output_ty_to_parsed_ty(arena, *param)),
            body: ParsedTyRef::from(output_ty_to_parsed_ty(arena, *body)),
        },
        OutputTy::AttrSet(attr) => {
            let fields = attr
                .fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        ParsedTyRef::from(output_ty_to_parsed_ty(arena, *v)),
                    )
                })
                .collect();
            let dyn_ty = attr
                .dyn_ty
                .map(|d| ParsedTyRef::from(output_ty_to_parsed_ty(arena, d)));
            let defaults = attr
                .defaults()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        ParsedTyRef::from(output_ty_to_parsed_ty(arena, *v)),
                    )
                })
                .collect();
            ParsedTy::AttrSet(lang_ty::AttrSetTy {
                fields,
                dyn_ty,
                open: attr.open,
                extras: lang_ty::Extras::new(attr.optional_fields().clone(), defaults),
            })
        }
        OutputTy::Union(members) => ParsedTy::Union(
            members
                .iter()
                .map(|m| ParsedTyRef::from(output_ty_to_parsed_ty(arena, *m)))
                .collect(),
        ),
        OutputTy::Intersection(members) => ParsedTy::Intersection(
            members
                .iter()
                .map(|m| ParsedTyRef::from(output_ty_to_parsed_ty(arena, *m)))
                .collect(),
        ),
        OutputTy::Named(_, inner) => output_ty_to_parsed_ty(arena, *inner),
        // The alias by name: its expansion is the enclosing one.
        OutputTy::Rec(name) => ParsedTy::TyVar(TypeVarValue::Reference(name.clone())),
        OutputTy::Neg(inner) => {
            ParsedTy::Neg(ParsedTyRef::from(output_ty_to_parsed_ty(arena, *inner)))
        }
        OutputTy::Pred(asserted) => {
            ParsedTy::Pred(ParsedTyRef::from(output_ty_to_parsed_ty(arena, *asserted)))
        }
        OutputTy::Map { src, mapper, mods } => ParsedTy::Map {
            src: ParsedTyRef::from(output_ty_to_parsed_ty(arena, *src)),
            mapper: ParsedTyRef::from(output_ty_to_parsed_ty(arena, *mapper)),
            mods: *mods,
        },
        OutputTy::KeyOp(op) => ParsedTy::KeyOp(op.map_both(
            |&arg| ParsedTyRef::from(output_ty_to_parsed_ty(arena, arg)),
            |keys| {
                let lits = keys.iter().map(|key| ParsedTy::StrLit(key.clone()).into());
                ParsedTyRef::from(ParsedTy::Union(lits.collect()))
            },
        )),
        OutputTy::Top => ParsedTy::Top,
        OutputTy::Bottom => ParsedTy::Bottom,
    }
}

/// Substitute `TypeOf(name)` nodes in exported `ParsedTy` trees with the
/// actual inferred types from `binding_types`. Unresolved `TypeOf` nodes
/// (name not in binding_types) are left as-is.
pub fn resolve_export_typeof(
    raw_exports: &HashMap<smol_str::SmolStr, ParsedTy>,
    binding_types: &HashMap<smol_str::SmolStr, OwnedTy>,
) -> HashMap<smol_str::SmolStr, ParsedTy> {
    raw_exports
        .iter()
        .map(|(name, body)| {
            (
                name.clone(),
                resolve_typeof_in_parsed_ty(body, binding_types),
            )
        })
        .collect()
}

fn resolve_typeof_in_parsed_ty(
    ty: &ParsedTy,
    binding_types: &HashMap<smol_str::SmolStr, OwnedTy>,
) -> ParsedTy {
    use comment_parser::ParsedTyRef;

    match ty {
        ParsedTy::TypeOf(name) => {
            if let Some(owned) = binding_types.get(name.as_str()) {
                owned_ty_to_parsed_ty(owned)
            } else {
                ty.clone()
            }
        }
        ParsedTy::Param(inner) => ParsedTy::Param(ParsedTyRef::from(resolve_typeof_in_parsed_ty(
            &inner.0,
            binding_types,
        ))),
        ParsedTy::Return(inner) => ParsedTy::Return(ParsedTyRef::from(
            resolve_typeof_in_parsed_ty(&inner.0, binding_types),
        )),
        ParsedTy::Pred(inner) => ParsedTy::Pred(ParsedTyRef::from(resolve_typeof_in_parsed_ty(
            &inner.0,
            binding_types,
        ))),
        ParsedTy::Neg(inner) => ParsedTy::Neg(ParsedTyRef::from(resolve_typeof_in_parsed_ty(
            &inner.0,
            binding_types,
        ))),
        ParsedTy::FieldAccess(inner, field) => ParsedTy::FieldAccess(
            ParsedTyRef::from(resolve_typeof_in_parsed_ty(&inner.0, binding_types)),
            field.clone(),
        ),
        ParsedTy::Lambda { param, body } => ParsedTy::Lambda {
            param: ParsedTyRef::from(resolve_typeof_in_parsed_ty(&param.0, binding_types)),
            body: ParsedTyRef::from(resolve_typeof_in_parsed_ty(&body.0, binding_types)),
        },
        ParsedTy::Map { src, mapper, mods } => ParsedTy::Map {
            src: ParsedTyRef::from(resolve_typeof_in_parsed_ty(&src.0, binding_types)),
            mapper: ParsedTyRef::from(resolve_typeof_in_parsed_ty(&mapper.0, binding_types)),
            mods: *mods,
        },
        ParsedTy::KeyOp(op) => {
            let resolve = |arg: &ParsedTyRef| {
                ParsedTyRef::from(resolve_typeof_in_parsed_ty(&arg.0, binding_types))
            };
            ParsedTy::KeyOp(op.map_both(resolve, resolve))
        }
        ParsedTy::List(inner) => ParsedTy::List(ParsedTyRef::from(resolve_typeof_in_parsed_ty(
            &inner.0,
            binding_types,
        ))),
        ParsedTy::AttrSet(attr) => {
            let fields = attr
                .fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        ParsedTyRef::from(resolve_typeof_in_parsed_ty(&v.0, binding_types)),
                    )
                })
                .collect();
            let dyn_ty = attr
                .dyn_ty
                .as_ref()
                .map(|d| ParsedTyRef::from(resolve_typeof_in_parsed_ty(&d.0, binding_types)));
            let defaults = attr
                .defaults()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        ParsedTyRef::from(resolve_typeof_in_parsed_ty(&v.0, binding_types)),
                    )
                })
                .collect();
            ParsedTy::AttrSet(lang_ty::AttrSetTy {
                fields,
                dyn_ty,
                open: attr.open,
                extras: lang_ty::Extras::new(attr.optional_fields().clone(), defaults),
            })
        }
        ParsedTy::Union(members) => ParsedTy::Union(
            members
                .iter()
                .map(|m| ParsedTyRef::from(resolve_typeof_in_parsed_ty(&m.0, binding_types)))
                .collect(),
        ),
        ParsedTy::Intersection(members) => ParsedTy::Intersection(
            members
                .iter()
                .map(|m| ParsedTyRef::from(resolve_typeof_in_parsed_ty(&m.0, binding_types)))
                .collect(),
        ),
        // Leaf variants that don't contain TypeOf: pass through unchanged
        _ => ty.clone(),
    }
}

/// Types of `typeof` targets from partial inference, and how it ended.
pub struct PartialInference {
    pub binding_types: HashMap<smol_str::SmolStr, OwnedTy>,
    pub outcome: InferOutcome,
}

/// Run partial inference on SCC groups 0..=`stop_after_group` and return the
/// inferred types for `target_names` as portable `OwnedTy` values.
///
/// Used by the coordinator to get binding types for `typeof` references in
/// type exports without running full file inference.
pub fn run_partial_inference(
    inputs: &InferenceInputs,
    stop_after_group: usize,
    target_names: &HashSet<smol_str::SmolStr>,
) -> PartialInference {
    let aliases = load_inline_aliases(Arc::clone(&inputs.registry), &inputs.module);

    let mut check = CheckCtx::new(
        &inputs.module,
        &inputs.name_res,
        &inputs.module_indices.binding_expr,
        aliases,
        inputs.import_types.clone(),
        Arc::clone(&inputs.context_args),
    );
    if let Some(limit) = inputs.rss_limit_mb {
        check = check.with_rss_limit(limit);
    }
    if let Some(cancel) = inputs.cancel_check.clone() {
        check = check.with_cancel_check(cancel);
    }
    check.budget.set_group_limit(inputs.limits.binding_budget);

    let (result, _diagnostics, outcome) =
        check.infer_prog_up_to_group((*inputs.grouped_defs).clone(), stop_after_group);

    let mut binding_types = HashMap::default();
    for (name_id, &ty_ref) in result.name_ty_map.iter() {
        let name_text = inputs.module[name_id].text.clone();
        if target_names.contains(name_text.as_str()) {
            binding_types.insert(
                name_text,
                OwnedTy::new(result.arena.clone(), ty_ref).compact(),
            );
        }
    }
    PartialInference {
        binding_types,
        outcome,
    }
}

/// Load inline type aliases from doc comments, applying CoW on the registry.
/// Most files have no inline aliases, so the Arc is shared without cloning.
fn load_inline_aliases(
    aliases: Arc<TypeAliasRegistry>,
    module: &lang_ast::Module,
) -> Arc<TypeAliasRegistry> {
    let inline = &module.annotations.aliases;
    if inline.is_empty() {
        return aliases;
    }

    let mut cloned = (*aliases).clone();
    for (name, body) in inline {
        cloned.load_inline_alias(name.clone(), body.clone());
    }
    Arc::new(cloned)
}

/// Type-check Nix source from scratch (parses, lowers, resolves, infers).
/// Convenience for tests and simple callers.
pub fn check_source(src: &str) -> Result<InferenceResult, Box<TixDiagnostic>> {
    check_source_with_aliases(src, &TypeAliasRegistry::default())
}

/// Type-check Nix source with a pre-loaded type alias registry.
pub fn check_source_with_aliases(
    src: &str,
    aliases: &TypeAliasRegistry,
) -> Result<InferenceResult, Box<TixDiagnostic>> {
    let r = lang_ast::run_syntax_pipeline(src);
    let aliases = load_inline_aliases(Arc::new(aliases.clone()), &r.module);

    let check = CheckCtx::new(
        &r.module,
        &r.name_res,
        &r.module_indices.binding_expr,
        aliases,
        HashMap::default(),
        Arc::default(),
    );
    check.infer_prog(r.grouped_defs)
}

/// Tracks whether a type position is covariant (output/positive) or
/// contravariant (input/negative). Using an enum instead of `bool` prevents
/// silent sign-flip bugs where `polarity` is accidentally passed instead of
/// `!polarity`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Polarity {
    /// Output/covariant position — variables expand to union of lower bounds.
    Positive,
    /// Input/contravariant position — variables expand to intersection of upper bounds.
    Negative,
}

impl Polarity {
    pub fn flip(self) -> Self {
        match self {
            Polarity::Positive => Polarity::Negative,
            Polarity::Negative => Polarity::Positive,
        }
    }

    pub fn is_positive(self) -> bool {
        matches!(self, Polarity::Positive)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Copy, Hash)]
#[debug("TyId({_0:?})")]
pub struct TyId(u32);

impl From<u32> for TyId {
    #[inline]
    fn from(value: u32) -> Self {
        TyId(value)
    }
}

impl From<&u32> for TyId {
    #[inline]
    fn from(value: &u32) -> Self {
        TyId(*value)
    }
}

impl From<usize> for TyId {
    #[inline]
    fn from(value: usize) -> Self {
        u32::try_from(value).expect("TyId overflow").into()
    }
}

impl From<TyId> for usize {
    #[inline]
    fn from(value: TyId) -> Self {
        value.0 as usize
    }
}

/// A lambda pattern default `{ x ? d }` awaiting its definition-site check.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PendingDefault {
    /// The field's type variable.
    field: TyId,
    default: TyId,
    /// The default expression, where a mismatch is reported.
    at: ExprId,
}

/// A generalized local binding's canonical type, and the variables of the
/// enclosing scope it shares (not instantiated per use).
#[derive(Debug, Clone)]
pub(crate) struct LocalScheme {
    pub(crate) ty: lang_ty::SchemeRef,
    pub(crate) outer: std::sync::Arc<[(u32, TyId)]>,
    /// Comparisons `lhs < rhs` of its operand nodes, checked per instance,
    /// and where each was written.
    pub(crate) compares: std::sync::Arc<[(lang_ty::SRef, lang_ty::SRef, ExprId)]>,
    /// Unresolved operator results and what each must be (`Merge(a, b)` and
    /// `{ z: c, ... }` for `(a // b).z`), constrained per instance.
    pub(crate) op_bounds: std::sync::Arc<[(lang_ty::SRef, lang_ty::SRef)]>,
}

/// A generalized name's type: variables at or above `level` (the level its
/// SCC group was inferred at) are quantified; lower ones belong to enclosing
/// scopes still being inferred and are shared by every instance.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PolyTy {
    pub ty: TyId,
    pub level: u32,
    /// Storage length when the group finished: later slots are not part of
    /// the scheme.
    pub end: usize,
}

#[derive(Debug, Clone)]
pub struct InferenceResult {
    /// Display types of names (and declared types).
    pub arena: Arc<TypeArena>,
    pub name_ty_map: ArenaMap<NameId, TyRef>,
    pub exprs: ExprTypes,
    /// Types names declare by doc-comment annotation.
    pub declared_ty_map: ArenaMap<NameId, TyRef>,
    /// The entry expression's type as importers see it. `None` when
    /// inference bailed out.
    pub signature: Option<lang_ty::Owned<lang_ty::SNode>>,
    /// Type slots inference allocated: a cost measure for tests.
    pub type_slots: usize,
}

impl PartialEq for InferenceResult {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.arena, &other.arena)
            && self.name_ty_map == other.name_ty_map
            && self.exprs == other.exprs
    }
}
impl Eq for InferenceResult {}

impl InferenceResult {
    pub fn ty_for_name(&self, name: NameId) -> Option<TyRef> {
        self.name_ty_map.get(name).copied()
    }

    /// `expr`'s display type.
    pub fn expr_ty(&self, expr: ExprId) -> Option<OwnedTy> {
        self.exprs.get(expr)
    }
}

/// Expression types, canonical, rendered for display on demand. Rendering
/// copies imports in, per instance: rendering every expression up front
/// held most of a large file's result (all-packages.nix: 300k nodes).
#[derive(Debug, Clone, Default)]
pub struct ExprTypes {
    arena: Arc<lang_ty::SArena>,
    tys: ArenaMap<ExprId, lang_ty::SRef>,
    /// Rendered with its vars numbered from 0.
    entry: Option<ExprId>,
}

impl PartialEq for ExprTypes {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.arena, &other.arena) && self.tys == other.tys
    }
}
impl Eq for ExprTypes {}

impl ExprTypes {
    pub(crate) fn new(
        arena: Arc<lang_ty::SArena>,
        tys: ArenaMap<ExprId, lang_ty::SRef>,
        entry: ExprId,
    ) -> Self {
        Self {
            arena,
            tys,
            entry: Some(entry),
        }
    }

    /// `expr`'s type, rendered.
    pub fn get(&self, expr: ExprId) -> Option<OwnedTy> {
        let ty = *self.tys.get(expr)?;
        let mut renderer = lang_ty::Renderer::new(&self.arena);
        let mut root = renderer.render(&self.arena, ty);
        let mut arena = renderer.finish();
        if self.entry == Some(expr) {
            root = arena.normalize_vars(root);
        }
        Some(OwnedTy::new(Arc::new(arena), root))
    }

    /// Every expression's type, each rendered.
    pub fn iter(&self) -> impl Iterator<Item = (ExprId, OwnedTy)> + '_ {
        self.tys
            .iter()
            .filter_map(|(expr, _)| Some((expr, self.get(expr)?)))
    }

    pub fn is_empty(&self) -> bool {
        self.tys.iter().next().is_none()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum InferenceError {
    #[error("Type mismatch: {:?} is not a subtype of {:?}", .0.0, .0.1)]
    TypeMismatch(Box<(Ty<TyId>, Ty<TyId>)>),

    #[error("Missing field: {field:?}")]
    MissingField {
        field: smol_str::SmolStr,
        available: Vec<smol_str::SmolStr>,
    },

    /// A closed attrset type was given a field it doesn't declare.
    #[error("Unexpected field: {field:?}")]
    UnexpectedField {
        field: smol_str::SmolStr,
        expected: Vec<smol_str::SmolStr>,
    },

    #[error("Can not do binary operation ({:?}) ({:?}) ({:?})", .0.0, .0.1, .0.2)]
    InvalidBinOp(Box<(OverloadBinOp, Ty<TyId>, Ty<TyId>)>),

    #[error("Can not do attrset merge on ({:?}) ({:?})", .0.0, .0.1)]
    InvalidAttrMerge(Box<(Ty<TyId>, Ty<TyId>)>),
}

/// A diagnostic payload paired with the expression where it occurred.
/// Used for both errors and warnings via type aliases below.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Located<T> {
    pub payload: T,
    /// The expression that was being inferred when the diagnostic occurred.
    pub at_expr: ExprId,
}

impl<T: std::fmt::Display> std::fmt::Display for Located<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.payload)
    }
}

impl<T: std::error::Error + 'static> std::error::Error for Located<T> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.payload)
    }
}

pub type LocatedError = Located<InferenceError>;
pub type LocatedWarning = Located<Warning>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Warning {
    UnresolvedName(smol_str::SmolStr),
    /// Doc comment annotation has a different number of arrows than the
    /// function's visible lambda parameters. The annotation is likely wrong
    /// (e.g. `foo :: string -> string` on a two-argument function).
    AnnotationArityMismatch {
        name: smol_str::SmolStr,
        annotation_arity: usize,
        expression_arity: usize,
    },
    /// Annotation present but body not verified against it. The declared
    /// type is trusted for callers.
    AnnotationUnchecked {
        name: smol_str::SmolStr,
        reason: smol_str::SmolStr,
    },
    /// Doc comment type annotation failed to parse.
    AnnotationParseError {
        name: smol_str::SmolStr,
        error: smol_str::SmolStr,
    },
    /// An SCC group passed the inference budget: its bindings are `any`.
    BudgetExceeded {
        names: Vec<smol_str::SmolStr>,
    },
}

impl std::fmt::Display for Warning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Warning::UnresolvedName(name) => write!(f, "Unresolved name: {name}"),
            Warning::AnnotationArityMismatch {
                name,
                annotation_arity,
                expression_arity,
            } => write!(
                f,
                "annotation for `{name}` has arity {annotation_arity} but expression has {expression_arity} parameters; skipping"
            ),
            Warning::AnnotationUnchecked { name, reason } => {
                write!(f, "annotation for `{name}` accepted but not verified: {reason}")
            }
            Warning::AnnotationParseError { name, error } => {
                write!(f, "type annotation for `{name}` failed to parse: {error}")
            }
            Warning::BudgetExceeded { names } => {
                write!(f, "inference budget exceeded for {}", names.join(", "))
            }
        }
    }
}

/// Partial inference results plus all collected diagnostics.
/// Allows the LSP to report diagnostics even when inference fails partway.
#[derive(Debug, Clone)]
pub struct CheckResult {
    /// If inference succeeded, contains the full result. If it failed, this is
    /// None (future: partial results from error recovery).
    pub inference: Option<InferenceResult>,
    /// Display-ready diagnostics (errors + warnings) with human-readable type
    /// names via OutputTy.
    pub diagnostics: Vec<TixDiagnostic>,
    /// How inference ended: complete, bailed out (RSS limit), or cancelled.
    pub outcome: InferOutcome,
}

impl CheckResult {
    /// Result for a file left uninferred: no types, no diagnostics, and an
    /// unconstrained variable (`any`, like an annotation's) for importers.
    /// `⊤` would reject every use.
    fn skipped() -> Self {
        let mut arena = lang_ty::NodeArena::new();
        let any = arena.intern(lang_ty::SNode::TyVar(0));
        let inference = InferenceResult {
            signature: Some(lang_ty::Owned::new(Arc::new(arena), any)),
            ..InferenceResult::empty()
        };
        Self {
            inference: Some(inference),
            diagnostics: Vec::new(),
            outcome: InferOutcome::Complete,
        }
    }
}

// ==============================================================================
// Cross-file inference types
// ==============================================================================

/// The externally-visible type of a Nix file: its root expression's OutputTy.
/// Stored in the `InferenceCoordinator` cache so that importers can resolve
/// cross-file types without re-inferring the dependency.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileSignature {
    pub scheme: Arc<lang_ty::Scheme>,
}

/// Pre-import syntax data: everything needed for inference except resolved
/// import types (which the coordinator provides from its cache). Produced by
/// a `SyntaxProvider` implementation (CLI or LSP).
#[derive(Clone)]
pub struct SyntaxBundle {
    pub path: std::path::PathBuf,
    pub module: Module,
    pub module_indices: lang_ast::ModuleIndices,
    pub name_res: NameResolution,
    pub grouped_defs: lang_ast::GroupedDefs,
    /// The module's imports resolved against `path`'s directory.
    pub imports: imports::ImportTable,
    pub registry: Arc<TypeAliasRegistry>,
    pub context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,
}

impl SyntaxBundle {
    /// Bundle the syntax of the file at `path`, resolving its imports.
    pub fn new(
        path: &std::path::Path,
        syntax: lang_ast::SyntaxResult,
        registry: Arc<TypeAliasRegistry>,
        context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,
    ) -> Self {
        let base_dir = path.parent().unwrap_or(std::path::Path::new("/"));
        let imports = imports::import_table(&syntax.module, &syntax.name_res, base_dir);
        Self {
            path: path.to_path_buf(),
            module: syntax.module,
            module_indices: syntax.module_indices,
            name_res: syntax.name_res,
            grouped_defs: syntax.grouped_defs,
            imports,
            registry,
            context_args,
        }
    }
}

/// How much of the inferred type graph to canonicalize into `OutputTy`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InferenceMode {
    /// Canonicalize every name and expression (hover, inlay hints, inspect).
    #[default]
    Full,
    /// Canonicalize only the file signature. `name_ty_map`
    /// and `exprs` stay empty. For importers and batch checking, which
    /// need only the exported type and diagnostics.
    SignatureOnly,
}

// ==============================================================================
// InferenceInputs: precomputed data for running inference
// ==============================================================================

/// Type exports of other files by the path annotations name them with (as
/// written), shared with the files' own export maps.
pub type ImportedTypeExports =
    HashMap<smol_str::SmolStr, Arc<HashMap<smol_str::SmolStr, ParsedTy>>>;

/// Root types of other files for `typeof import(...)`, by the path as
/// written.
pub type TypeofImportTypes = HashMap<smol_str::SmolStr, Arc<lang_ty::Scheme>>;

/// Everything needed to run type inference after the syntax phase (parse, lower,
/// nameres, SCC grouping). This bundle is `Send + Sync` so inference can run on
/// a thread pool.
///
/// Used by the CLI's parallel multi-file check.
pub struct InferenceInputs {
    // Shared, not owned: a large file's lowered module is ~100 MB, and
    // callers (the LSP) keep their own.
    pub module: Arc<Module>,
    pub module_indices: Arc<lang_ast::ModuleIndices>,
    pub name_res: Arc<NameResolution>,
    pub grouped_defs: Arc<lang_ast::GroupedDefs>,
    pub registry: Arc<TypeAliasRegistry>,
    pub import_types: HashMap<ExprId, lang_ty::SchemeRef>,
    pub import_diagnostics: Vec<TixDiagnostic>,
    pub context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,
    /// RSS limit in MB. When process RSS exceeds this, inference bails out
    /// with partial results instead of running unbounded. `None` means no
    /// RSS-based limit (CLI default). RSS is process-wide, so concurrent
    /// inferences count against the same limit.
    pub rss_limit_mb: Option<f64>,
    /// Polled during inference; when it fires the result is `Cancelled`.
    pub cancel_check: Option<CancelCheck>,
    /// File path for tracing span context. `None` is fine — the span field
    /// will just be omitted.
    pub file_path: Option<std::path::PathBuf>,
    /// Type exports of the files annotations import (`import("x").T`).
    pub imported_type_exports: ImportedTypeExports,
    /// Inferred root types of the files annotations name with
    /// `typeof import("x")`.
    pub typeof_import_types: TypeofImportTypes,
    pub mode: InferenceMode,
    pub limits: InferenceLimits,
}

/// Run type inference using precomputed syntax data. Does not need the
/// database. Consolidates the bail-out diagnostic logic shared by CLI and LSP.
#[instrument(level = "info", skip_all, name = "run_inference", fields(file = inputs.file_path.as_deref().map(lang_ast::display_path).unwrap_or_default().as_str()))]
pub fn run_inference(inputs: &InferenceInputs) -> CheckResult {
    let mut check_result = CheckBuilder::from_inputs(inputs).run();

    // Merge import diagnostics.
    check_result
        .diagnostics
        .extend(inputs.import_diagnostics.clone());

    // If inference bailed out (RSS limit), add diagnostic. Cancelled results
    // are discarded by callers, so they get none.
    if check_result.outcome == InferOutcome::BailedOut {
        let missing_bindings: Vec<smol_str::SmolStr> = inputs
            .module
            .names()
            .filter(|(_, name)| {
                matches!(
                    name.kind,
                    lang_ast::NameKind::LetIn
                        | lang_ast::NameKind::RecAttrset
                        | lang_ast::NameKind::PlainAttrset
                )
            })
            .filter(|(id, _)| {
                check_result
                    .inference
                    .as_ref()
                    .is_none_or(|inf| inf.name_ty_map.get(*id).is_none())
            })
            .map(|(_, name)| name.text.clone())
            .collect();
        check_result.diagnostics.push(TixDiagnostic {
            at_expr: inputs.module.entry_expr,
            kind: diagnostic::TixDiagnosticKind::InferenceAborted { missing_bindings },
        });
    }

    check_result
}

/// The file's `FileSignature`, if inference produced one.
///
/// `tix check` caches it in `InferenceCoordinator`.
pub fn extract_file_signature(check_result: &CheckResult) -> Option<FileSignature> {
    let signature = check_result.inference.as_ref()?.signature.clone()?;
    Some(FileSignature {
        scheme: lang_ty::Scheme::wrap(signature),
    })
}

// ==============================================================================
// CheckBuilder: extensible entry point for error-collecting type inference
// ==============================================================================
//
// Replaces `check_file_collecting`, `check_file_collecting_with_cancel`, and
// `check_with_precomputed` with a single builder type. Adding a new option
// (e.g. ExprCanonMode) only requires adding one field + one setter method.

/// Builder for error-collecting type inference. Always returns partial results
/// — even when errors occur, bindings inferred before the error have types
/// available (e.g. for LSP hover).
pub struct CheckBuilder {
    module: Arc<Module>,
    name_res: Arc<NameResolution>,
    indices: Arc<lang_ast::ModuleIndices>,
    grouped_defs: Arc<lang_ast::GroupedDefs>,
    aliases: Arc<TypeAliasRegistry>,
    import_types: HashMap<ExprId, lang_ty::SchemeRef>,
    context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,
    rss_limit_mb: Option<f64>,
    cancel_check: Option<CancelCheck>,
    imported_type_exports: ImportedTypeExports,
    typeof_import_types: TypeofImportTypes,
    mode: InferenceMode,
    limits: InferenceLimits,
}

impl CheckBuilder {
    /// Create a builder from Nix source text. Runs the full syntax pipeline.
    /// Convenience for tests and simple callers.
    pub fn from_source(
        src: &str,
        aliases: Arc<TypeAliasRegistry>,
        import_types: HashMap<ExprId, lang_ty::SchemeRef>,
        context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,
    ) -> Self {
        let r = lang_ast::run_syntax_pipeline(src);
        Self {
            module: Arc::new(r.module),
            name_res: Arc::new(r.name_res),
            indices: Arc::new(r.module_indices),
            grouped_defs: Arc::new(r.grouped_defs),
            aliases,
            import_types,
            context_args,
            rss_limit_mb: None,
            cancel_check: None,
            imported_type_exports: HashMap::default(),
            typeof_import_types: HashMap::default(),
            mode: InferenceMode::Full,
            limits: InferenceLimits::default(),
        }
    }

    /// Create a builder from precomputed syntax pipeline results.
    pub fn from_precomputed(
        module: Module,
        name_res: NameResolution,
        indices: lang_ast::ModuleIndices,
        grouped_defs: lang_ast::GroupedDefs,
        aliases: Arc<TypeAliasRegistry>,
        import_types: HashMap<ExprId, lang_ty::SchemeRef>,
        context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,
    ) -> Self {
        Self {
            module: Arc::new(module),
            name_res: Arc::new(name_res),
            indices: Arc::new(indices),
            grouped_defs: Arc::new(grouped_defs),
            aliases,
            import_types,
            context_args,
            rss_limit_mb: None,
            cancel_check: None,
            imported_type_exports: HashMap::default(),
            typeof_import_types: HashMap::default(),
            mode: InferenceMode::Full,
            limits: InferenceLimits::default(),
        }
    }

    /// Create a builder from an `InferenceInputs` bundle (used by
    /// `run_inference`).
    pub fn from_inputs(inputs: &InferenceInputs) -> Self {
        Self {
            module: Arc::clone(&inputs.module),
            name_res: Arc::clone(&inputs.name_res),
            indices: Arc::clone(&inputs.module_indices),
            grouped_defs: Arc::clone(&inputs.grouped_defs),
            aliases: Arc::clone(&inputs.registry),
            import_types: inputs.import_types.clone(),
            context_args: Arc::clone(&inputs.context_args),
            rss_limit_mb: inputs.rss_limit_mb,
            cancel_check: inputs.cancel_check.clone(),
            imported_type_exports: inputs.imported_type_exports.clone(),
            typeof_import_types: inputs.typeof_import_types.clone(),
            mode: inputs.mode,
            limits: inputs.limits,
        }
    }

    /// Set an RSS limit in MB for memory-pressure early exit.
    pub fn rss_limit(mut self, limit_mb: Option<f64>) -> Self {
        self.rss_limit_mb = limit_mb;
        self
    }

    pub fn limits(mut self, limits: InferenceLimits) -> Self {
        self.limits = limits;
        self
    }

    /// Choose how much of the result to canonicalize.
    pub fn mode(mut self, mode: InferenceMode) -> Self {
        self.mode = mode;
        self
    }

    /// Set the resolved cross-file type references of annotations.
    pub fn type_imports(mut self, imports: coordinator::TypeImportResolution) -> Self {
        self.imported_type_exports = imports.imported_type_exports;
        self.typeof_import_types = imports.typeof_import_types;
        self
    }

    /// Set a hook polled during inference; when it fires, inference stops
    /// with `InferOutcome::Cancelled`.
    pub fn cancel_check(mut self, check: Option<CancelCheck>) -> Self {
        self.cancel_check = check;
        self
    }

    /// Run type inference and return collected results + diagnostics.
    pub fn run(self) -> CheckResult {
        if self.limits.skips(&self.module) {
            return CheckResult::skipped();
        }

        let aliases = load_inline_aliases(self.aliases, &self.module);

        let mut check = CheckCtx::new(
            &self.module,
            &self.name_res,
            &self.indices.binding_expr,
            aliases,
            self.import_types,
            self.context_args,
        );
        if let Some(limit) = self.rss_limit_mb {
            check = check.with_rss_limit(limit);
        }
        if let Some(cancel) = self.cancel_check {
            check = check.with_cancel_check(cancel);
        }
        check.budget.set_group_limit(self.limits.binding_budget);
        if !self.imported_type_exports.is_empty() {
            check = check.with_imported_type_exports(self.imported_type_exports);
        }
        if !self.typeof_import_types.is_empty() {
            check = check.with_typeof_import_types(self.typeof_import_types);
        }
        let (inference, mut diagnostics, outcome) =
            check.infer_prog_with_mode(Arc::unwrap_or_clone(self.grouped_defs), self.mode);

        let lower_diags = diagnostic::lower_diagnostics_to_tix(
            &self.module.lower_diagnostics,
            self.module.entry_expr,
        );
        diagnostics.extend(lower_diags);

        CheckResult {
            inference: Some(inference),
            diagnostics,
            outcome,
        }
    }
}

/// A pending constraint that couldn't be resolved immediately because one or
/// both operand types are still unknown.
#[derive(Debug, Clone)]
pub enum PendingConstraint {
    Overload(PendingOverload),
    Merge(PendingMerge),
    HasField(PendingHasField),
    /// Multi-`with` fallback: at least one of the `with` environments must
    /// contain the requested field. Emitted when a name resolves through
    /// multiple nested `with` scopes.
    WithFallback(PendingWithFallback),
}

/// Constraints whose resolution is deferred until operand types are known.
#[derive(Debug, Clone, Default)]
pub struct DeferredConstraints {
    /// Active pending constraints for the current SCC group.
    pub active: Vec<PendingConstraint>,
    /// Overloads carried over from previous groups, keyed by the name they
    /// were generalized with. During extrusion, only overloads for the name
    /// being instantiated are re-instantiated — changing growth from O(3^N)
    /// to O(N).
    pub carried: FxHashMap<lang_ast::NameId, Vec<PendingOverload>>,
    /// Results of the operators (`+ - * /`, `//`) left unresolved in each
    /// name's group: their upper bounds ride the name's local scheme.
    pub op_results: FxHashMap<lang_ast::NameId, Vec<TyId>>,
}

/// Inputs from outside the file: imported files' types and the context
/// args from `tix.toml`.
#[derive(Debug, Clone, Default)]
struct FileInputs {
    /// Pre-computed types for resolved import expressions. When an Apply ExprId
    /// is in this map, its type comes from the imported file's root expression
    /// rather than from the generic `import :: a -> b` builtin signature.
    import_types: HashMap<ExprId, lang_ty::SchemeRef>,

    /// Context argument types for the root lambda (from `tix.toml` context
    /// configuration). Maps parameter names (e.g. "config", "lib", "pkgs") to
    /// their declared types. Applied only to the module's entry expression
    /// when it's a lambda with a pattern parameter.
    context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,

    /// Type exports of other files (`/** type Foo = ...; */` doc comments),
    /// for `import("./path.nix").TypeName` in annotations.
    imported_type_exports: ImportedTypeExports,

    /// Inferred root types of other files, for `typeof import("path")`.
    typeof_import_types: TypeofImportTypes,
}

/// Types recorded during inference for display only: they never feed back
/// into inference.
#[derive(Debug, Clone, Default)]
struct DisplayRecord {
    /// Early-canonicalized types for names, captured at generalization time
    /// before use-site extrusions contaminate polymorphic variables with
    /// concrete bounds.
    /// Arc so lambda pattern fields can share the function's arena instead of
    /// deep-copying it per field.
    early_canonical: ArenaMap<NameId, (Arc<lang_ty::SArena>, lang_ty::SRef)>,

    /// DSU shared by the `early_canonical` snapshots, synced per use.
    early_equiv: collect::EquivDsu,

    /// References to generalized names that inference skipped because a
    /// select copied only one field of the scheme, with the type they
    /// display (hover, completion after `lib.`).
    scheme_refs: FxHashMap<ExprId, TyId>,

    /// Per generalized name, one unconstrained copy of its scheme, shown by
    /// its `scheme_refs`. The scheme itself also carries every use's bounds.
    scheme_shown: FxHashMap<NameId, TyId>,

    /// One unconstrained `builtins` record, the base of what the
    /// `builtins` references a select skipped show (see `scheme_refs`).
    builtins_shown: Option<lang_ty::AttrSetTy<TyId>>,

    /// Interned doc-comment annotations of names.
    declared: FxHashMap<NameId, TyId>,

    /// Names of groups that passed the inference budget: shown as `any`.
    abandoned: FxHashSet<NameId>,
}

/// Read-only view of the file being checked. Borrowed apart from the
/// mutable inference state.
#[derive(Debug, Clone, Copy)]
struct Syntax<'db> {
    module: &'db Module,
    name_res: &'db NameResolution,

    /// Maps names to their binding expressions (RHS of `let x = expr`,
    /// `inherit (env) x`, etc.). Used by narrowing analysis to trace
    /// through local aliases to recognize builtin calls like
    /// `let isString = builtins.isString`.
    binding_exprs: &'db HashMap<NameId, ExprId>,
}

/// Diagnostics produced during inference besides the error it aborts with.
#[derive(Debug, Clone, Default)]
struct Diagnostics {
    /// Warnings accumulated during inference (e.g. unresolved names).
    warnings: Vec<LocatedWarning>,

    /// Errors from lambda pattern/body inference where we chose to continue
    /// with a best-effort type rather than abort. Collected alongside the
    /// normal errors at the end of inference.
    deferred_errors: Vec<LocatedError>,

    /// `(record, field)` for each record found missing a required field.
    missing_fields: FxHashSet<(TyId, smol_str::SmolStr)>,
}

/// Pattern defaults (`{ x ? d }`) and their definition-site checks.
#[derive(Debug, Clone, Default)]
struct Defaults {
    /// Pattern defaults to check against their field once the lambda body
    /// is inferred (see `check_defaults`).
    pending: Vec<PendingDefault>,

    /// Defaults whose definition-site check failed. Call sites omitting the
    /// field skip them: the error is the definition's, already reported.
    failed: FxHashSet<TyId>,
}

/// Reusable buffers, cleared per use and kept allocated.
#[derive(Debug, Clone, Default)]
struct Scratch {
    /// For `extrude`: original var to its copy.
    extrude: FxHashMap<TyId, TyId>,

    /// For `lower_escaped`: its work stack and the concrete types it has
    /// visited.
    escape: (Vec<TyId>, FxHashSet<TyId>),
}

/// Identity of an alias being interned: a registry alias by name, or an
/// `import("./x.nix").T` export by file and name.

#[derive(Debug, Clone)]
pub struct CheckCtx<'db> {
    syntax: Syntax<'db>,

    /// The expression currently being inferred. Updated at the top of
    /// `infer_expr` so that errors from `constrain()` or sub-calls are
    /// attributed to the correct source location.
    current_expr: ExprId,

    diags: Diagnostics,

    types: TypeTable,

    /// Maps generalized names to their polymorphic schemes.
    poly_type_env: ArenaMap<NameId, PolyTy>,

    /// Generalized local bindings canonicalized once: references are lazy
    /// instances of these, like imports. `None` for a type without vars:
    /// nothing to instantiate.
    local_schemes: FxHashMap<NameId, Option<LocalScheme>>,

    /// Operator nodes of instances whose operand vars were just
    /// materialized, to defer (`materialize`).
    ops_reached: Vec<lang_ty::Frozen>,

    /// DSU shared by `local_schemes`' canonicalizations.
    scheme_equiv: collect::EquivDsu,

    /// Final level of each lambda param slot (see `record_param_levels`).
    param_levels: FxHashMap<TyId, u32>,

    /// Constraints whose resolution is deferred until operand types are known.
    deferred: DeferredConstraints,

    defaults: Defaults,

    scratch: Scratch,

    /// What hover and the collector show for names and skipped references.
    display: DisplayRecord,

    /// How much the collector canonicalizes. `SignatureOnly` reads no
    /// `early_canonical`, so inference skips building it.
    mode: InferenceMode,

    /// Type alias registry loaded from .tix declaration files.
    /// Wrapped in Arc for copy-on-write: most files share the registry
    /// without cloning; Arc::make_mut clones only when mutation is needed
    /// (inline aliases or context loading).
    type_aliases: Arc<TypeAliasRegistry>,

    /// What this file's inference knows of other files and its context.
    inputs: FileInputs,

    /// Type narrowing overrides for the current branch scope.
    ///
    /// When inside an if-then-else branch where the condition narrows a
    /// variable's type (e.g. `if x == null`), this maps the variable's NameId
    /// to a branch-local TyId. Consulted in `infer_reference` before the
    /// normal name resolution path. Pushed/popped around branch inference.
    narrow_overrides: FxHashMap<NameId, TyId>,

    /// Facts about field paths in the current branch (`x.a != null`).
    /// A select through `x.a` intersects its value with each.
    narrow_paths: Vec<narrow::PathFact>,

    /// Names whose type annotations and context args were pre-applied before
    /// SCC groups (in `pre_apply_entry_lambda_annotations`). These names
    /// should be skipped during Lambda inference in `infer_root` to avoid
    /// double-applying the annotation.
    pre_annotated_params: FxHashSet<NameId>,

    /// When inference gives up: RSS limit and cancellation.
    budget: Budget,

    /// Tracks which expressions have already been inferred. Prevents O(N²)
    /// re-evaluation of shared sub-expressions — e.g. `inherit (from) f1..fN`
    /// where `from` is referenced by N Select expressions.
    inferred_exprs: FxHashSet<ExprId>,
}

/// Nixpkgs doc comments conventionally use uppercase primitive names
/// (`String`, `Bool`, `Int`, etc.) while Tix's grammar only recognizes
/// lowercase. Map the common uppercase variants to their primitive type
/// so annotations like `foo :: String -> Bool` work without requiring
/// explicit type aliases in stubs.
fn uppercase_primitive_alias(name: &str) -> Option<PrimitiveTy> {
    match name {
        "String" => Some(PrimitiveTy::String),
        "Bool" => Some(PrimitiveTy::Bool),
        "Int" => Some(PrimitiveTy::Int),
        "Float" => Some(PrimitiveTy::Float),
        "Path" => Some(PrimitiveTy::Path),
        "Null" => Some(PrimitiveTy::Null),
        "Number" => Some(PrimitiveTy::Number),
        _ => None,
    }
}

impl<'db> CheckCtx<'db> {
    pub fn new(
        module: &'db Module,
        name_res: &'db NameResolution,
        binding_exprs: &'db HashMap<NameId, ExprId>,
        type_aliases: Arc<TypeAliasRegistry>,
        import_types: HashMap<ExprId, lang_ty::SchemeRef>,
        context_args: Arc<HashMap<smol_str::SmolStr, ParsedTy>>,
    ) -> Self {
        Self {
            syntax: Syntax {
                module,
                name_res,
                binding_exprs,
            },
            current_expr: module.entry_expr,
            diags: Diagnostics::default(),
            types: TypeTable::with_capacity(module.names().len() + module.exprs().len()),
            poly_type_env: ArenaMap::new(),
            local_schemes: FxHashMap::default(),
            scheme_equiv: collect::EquivDsu::default(),
            ops_reached: Vec::new(),
            param_levels: FxHashMap::default(),
            display: DisplayRecord::default(),
            deferred: DeferredConstraints::default(),
            defaults: Defaults::default(),
            scratch: Scratch::default(),
            mode: InferenceMode::Full,
            type_aliases,
            inputs: FileInputs {
                import_types,
                context_args,
                ..Default::default()
            },
            narrow_overrides: FxHashMap::default(),
            narrow_paths: Vec::new(),
            pre_annotated_params: FxHashSet::default(),
            budget: Budget::default(),
            inferred_exprs: FxHashSet::default(),
        }
    }

    /// Set imported type exports for cross-file type import resolution.
    pub fn with_imported_type_exports(mut self, exports: ImportedTypeExports) -> Self {
        self.inputs.imported_type_exports = exports;
        self
    }

    /// Set inferred file types for resolving `typeof import("path")`.
    pub fn with_typeof_import_types(mut self, types: TypeofImportTypes) -> Self {
        self.inputs.typeof_import_types = types;
        self
    }

    /// Set an RSS limit in MB. When RSS exceeds this threshold, inference
    /// bails out with partial results. Used by the LSP to bound memory.
    pub fn with_rss_limit(mut self, limit_mb: f64) -> Self {
        self.budget.set_rss_limit(limit_mb);
        self
    }

    /// Set a cancellation hook, polled wherever the RSS limit is checked.
    pub fn with_cancel_check(mut self, check: CancelCheck) -> Self {
        self.budget.set_cancel_check(check);
        self
    }

    /// Allocate a fresh type variable at the current level.
    fn new_var(&mut self) -> TyId {
        self.types.new_var()
    }

    /// Allocate a concrete type and return its TyId.
    fn alloc_concrete(&mut self, ty: Ty<TyId>) -> TyId {
        self.types.alloc_concrete(ty)
    }

    /// Allocate a primitive type, deduplicating via cache.
    fn alloc_prim(&mut self, prim: PrimitiveTy) -> TyId {
        self.types.alloc_prim(prim)
    }

    /// Infer a default-value expression (`{ x ? d }`, `s.a or d`) and return
    /// a var whose lower bounds are all marked as default values, so the
    /// Negative empty-fallback in canonicalization does not mistake the
    /// default for a declared parameter type.
    ///
    /// Types allocated while inferring `d` are marked directly. Types it
    /// only references (`{ x ? empty }`, cached primitives) are shared with
    /// other uses, so the returned var gets marked shallow copies instead.
    /// Variables without lower bounds (`x: y: x.a or y`) flow in as they
    /// are: they hold nothing to mark yet.
    fn infer_default(&mut self, e: ExprId) -> Result<TyId, LocatedError> {
        let start = self.types.storage.len();

        self.types.default_depth += 1;
        let result = self.infer_expr(e);
        self.types.default_depth -= 1;
        let default_ty = result?;

        let end = self.types.storage.len();
        for raw in start..end {
            let id = TyId(raw as u32);
            if self.types.is_var(id) {
                continue;
            }
            self.types.storage.mark_default_value(id);
        }

        let source = self.new_var();
        let (concrete, open) = self.lower_closure(default_ty);
        for var in open {
            self.constrain_at(var, source)?;
        }
        for lower in concrete {
            let marked = if self.types.storage.is_default_value(lower) {
                lower
            } else {
                let copy = self.types.concrete_ref(lower).clone();
                let copy = self.types.storage.new_concrete(copy);
                self.types.storage.mark_default_value(copy);
                self.types.storage.copy_value_lit_mark(lower, copy);
                copy
            };
            self.constrain_at(marked, source)?;
        }

        Ok(source)
    }

    /// Concrete types reachable from `ty` through variable lower bounds
    /// (`ty` itself if concrete), and the reached variables that have no
    /// lower bounds.
    fn lower_closure(&self, ty: TyId) -> (Vec<TyId>, Vec<TyId>) {
        let mut seen = FxHashSet::default();
        let mut stack = vec![ty];
        let mut concrete = Vec::new();
        let mut open = Vec::new();

        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }

            let Some(var) = self.types.storage.get_var(id) else {
                concrete.push(id);
                continue;
            };

            if var.lower_bounds.is_empty() {
                open.push(id);
                continue;
            }
            stack.extend(var.lower_bounds.iter().copied());
        }

        (concrete, open)
    }

    /// Count the number of visible nested lambda parameters in an expression.
    /// For `x: y: body`, this returns 2. For a non-lambda, returns 0.
    fn expr_lambda_arity(&self, expr: ExprId) -> usize {
        match &self.syntax.module[expr] {
            Expr::Lambda { body, .. } => {
                lang_ast::stack::with_stack(|| 1 + self.expr_lambda_arity(*body))
            }
            _ => 0,
        }
    }

    /// Get the pre-allocated TyId for a name (used during inference of the name's
    /// own definition, before it has been generalized).
    fn ty_for_name_direct(&self, name: NameId) -> TyId {
        let id: TyId = u32::from(name.into_raw()).into();
        debug_assert!(
            usize::from(id) < self.types.storage.len(),
            "ty_for_name_direct: TyId {id:?} out of bounds (storage has {} entries)",
            self.types.storage.len()
        );
        id
    }

    /// Get the pre-allocated TyId for an expression.
    fn ty_for_expr(&self, i: ExprId) -> TyId {
        let idx = self.syntax.module.names().len() as u32 + u32::from(i.into_raw());
        let id: TyId = idx.into();
        debug_assert!(
            usize::from(id) < self.types.storage.len(),
            "ty_for_expr: TyId {id:?} out of bounds (storage has {} entries)",
            self.types.storage.len()
        );
        id
    }

    /// True iff `ty` is a name or expression slot of this module.
    fn is_module_slot(&self, ty: TyId) -> bool {
        let slots = self.syntax.module.names().len() + self.syntax.module.exprs().len();
        usize::from(ty) < slots
    }

    /// Reverse of `ty_for_expr`: given a TyId, return the ExprId it was
    /// pre-allocated for, or None if the TyId is outside the expression range
    /// (i.e. it's a name slot or a dynamically created type).
    fn expr_for_ty(&self, ty: TyId) -> Option<ExprId> {
        let raw = ty.0;
        let names_len = self.syntax.module.names().len() as u32;
        let exprs_len = self.syntax.module.exprs().len() as u32;
        if raw >= names_len && raw < names_len + exprs_len {
            Some(ExprId::from_raw((raw - names_len).into()))
        } else {
            None
        }
    }

    /// Wrap a bare `InferenceError` with the current expression location.
    fn locate_err(&self, err: InferenceError) -> LocatedError {
        Located {
            payload: err,
            at_expr: self.current_expr,
        }
    }

    /// Record a warning at the current expression.
    fn emit_warning(&mut self, warning: Warning) {
        self.diags.warnings.push(Located {
            payload: warning,
            at_expr: self.current_expr,
        });
    }
}
