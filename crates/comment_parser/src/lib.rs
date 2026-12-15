mod alias_app;
pub use alias_app::{AppError, HeadLookup, MAPPER_ALIAS_PARAMS};
mod collect;
mod collect_shared;
pub mod compiled;
mod doc;
pub mod tix_collect;
pub mod tix_parser;
mod type_expr_collect;
pub use doc::{is_inline_alias, parse_doc, DocAnnotations, DocError};

use std::borrow::Cow;
use std::fmt;
use std::sync::Arc;

/// Directory names inside a stubs root that should be skipped during recursive
/// loading. These contain on-demand context stubs loaded by `load_context_by_name`
/// when a file matches a `[context.*]` section in `tix.toml`.
pub const SKIP_STUB_DIRS: &[&str] = &["contexts", "generated"];

use derive_more::Debug;
use lang_ty::{AttrSetTy, KeyOp, MapMods, PrimitiveTy};

use pest_derive::Parser;
use smol_str::SmolStr;

#[derive(Parser)]
#[grammar = "comment.pest"]
#[grammar = "type_expr.pest"]
pub struct CommentParser;

// =============================================================================
// Stub collection error type
// =============================================================================
//
// Errors that occur during collection (walking the pest parse tree to produce
// structured types). These are distinct from *parse* errors -- the grammar
// accepted the input, but the collector encountered an unexpected rule or
// structural invariant violation. In practice this means a bug in the grammar
// or a new rule that the collector doesn't handle yet.

/// An error encountered while collecting types from a parsed `.tix` file or
/// doc comment. Carries a human-readable message and, where available, the
/// byte span in the source that triggered the error.
#[derive(Clone, PartialEq, Eq)]
pub struct CollectError {
    pub message: String,
    /// Byte offset range in the original source, if available.
    pub span: Option<(usize, usize)>,
}

impl CollectError {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            span: None,
        }
    }

    pub fn with_span(message: impl Into<String>, start: usize, end: usize) -> Self {
        Self {
            message: message.into(),
            span: Some((start, end)),
        }
    }
}

impl fmt::Debug for CollectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some((start, end)) = self.span {
            write!(f, "CollectError({}, {}..{})", self.message, start, end)
        } else {
            write!(f, "CollectError({})", self.message)
        }
    }
}

impl fmt::Display for CollectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some((start, end)) = self.span {
            write!(f, "{} (at bytes {}..{})", self.message, start, end)
        } else {
            write!(f, "{}", self.message)
        }
    }
}

impl std::error::Error for CollectError {}

/// Combined error type for `.tix` file processing, covering both the pest
/// parsing phase and the collection phase.
#[derive(Debug)]
pub enum TixError {
    /// The pest grammar rejected the input.
    Parse(Box<pest::error::Error<tix_parser::Rule>>),
    /// The parse tree was structurally invalid during collection.
    Collect(CollectError),
}

impl fmt::Display for TixError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TixError::Parse(e) => write!(f, "{e}"),
            TixError::Collect(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for TixError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            TixError::Parse(e) => Some(e.as_ref()),
            TixError::Collect(e) => Some(e),
        }
    }
}

impl From<CollectError> for TixError {
    fn from(e: CollectError) -> Self {
        TixError::Collect(e)
    }
}

impl From<Box<pest::error::Error<tix_parser::Rule>>> for TixError {
    fn from(e: Box<pest::error::Error<tix_parser::Rule>>) -> Self {
        TixError::Parse(e)
    }
}

/// The `name :: T` declarations of a doc comment; the first error if any
/// line is malformed.
pub fn parse_and_collect(source: &str) -> Result<Vec<TypeDecl>, CollectError> {
    let parsed = parse_doc(source);
    match parsed.errors.into_iter().next() {
        Some(err) => Err(err.into()),
        None => Ok(parsed.decls),
    }
}

/// The context name of a `context: <name>` doc comment.
pub fn parse_context_annotation(doc: &str) -> Option<SmolStr> {
    parse_doc(doc).context
}

// =============================================================================
// .tix declaration file types and parsing
// =============================================================================

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct TixDeclFile {
    pub declarations: Vec<TixDeclaration>,
    /// Field-level doc comments collected during parsing, with dotted paths
    /// from the parent type alias (e.g. `["NixosConfig", "services", "enable"]`).
    pub field_docs: Vec<FieldDoc>,
    /// Field-level `@source` annotations collected during parsing, with dotted
    /// paths from the parent type alias. Used for go-to-definition on NixOS
    /// config fields and similar context-provided attrset keys.
    pub field_sources: Vec<FieldSource>,
}

/// A doc comment attached to a field inside a type alias body.
#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct FieldDoc {
    /// Path from the root type alias to the field (e.g. `["NixosConfig", "services", "enable"]`).
    pub path: Vec<SmolStr>,
    pub doc: SmolStr,
}

/// An `@source` annotation attached to a field inside a type alias body.
#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct FieldSource {
    /// Path from the root type alias to the field (e.g. `["NixosConfig", "services", "enable"]`).
    pub path: Vec<SmolStr>,
    pub source: SourceLocation,
}

/// Original source location of a declaration, extracted from `@source` annotations.
/// Resolved to an absolute path at jump time using configured source roots.
#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct SourceLocation {
    /// Source identifier, e.g. `"nixpkgs"` or `"home-manager"`.
    pub source_id: SmolStr,
    /// Relative path within the source root, e.g. `"lib/trivial.nix"`.
    pub relative_path: SmolStr,
    pub line: u32,
    pub column: u32,
}

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub enum TixDeclaration {
    TypeAlias {
        name: SmolStr,
        body: ParsedTy,
        doc: Option<SmolStr>,
        /// Byte span `(start, end)` of the type alias declaration in the source file.
        span: (usize, usize),
        /// Original source location from `@source` annotation.
        source: Option<SourceLocation>,
    },
    ValDecl {
        name: SmolStr,
        ty: ParsedTy,
        doc: Option<SmolStr>,
        /// Byte span `(start, end)` of the val declaration in the source file.
        /// Used for source-annotated diagnostics in verify-stubs.
        span: (usize, usize),
        /// Original source location from `@source` annotation.
        source: Option<SourceLocation>,
    },
    Module {
        name: SmolStr,
        declarations: Vec<TixDeclaration>,
        doc: Option<SmolStr>,
        /// Byte span `(start, end)` of the module declaration in the source file.
        span: (usize, usize),
        /// Original source location from `@source` annotation.
        source: Option<SourceLocation>,
    },
}

/// The first alias of an inline `type Name = ...;` doc comment.
pub fn parse_inline_type_alias(source: &str) -> Option<(SmolStr, ParsedTy)> {
    if !is_inline_alias(source) {
        return None;
    }
    parse_doc(source).aliases.into_iter().next()
}

pub fn parse_tix_file(source: &str) -> Result<TixDeclFile, TixError> {
    use pest::Parser;
    let pairs = tix_parser::TixDeclParser::parse(tix_parser::Rule::tix_file, source)
        .map_err(|e| TixError::Parse(Box::new(e)))?;
    tix_collect::collect_tix_file(pairs).map_err(TixError::Collect)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub identifier: SmolStr,
    pub type_expr: ParsedTy,
}

pub use lang_ty::PRED_ANON_SUBJECT;

// =============================================================================
// Parsed type representation
// =============================================================================
//
// Standalone enum for types parsed from doc comment annotations. Includes all
// seven variants (the five from Ty<R> plus Union and Intersection) so that
// comment annotations can express the full type language. This mirrors OutputTy
// conceptually but uses TypeVarValue for type variables (named generics and
// references) instead of numeric IDs.

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParsedTyRef(pub Arc<ParsedTy>);

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq, Hash)]
pub enum ParsedTy {
    TyVar(TypeVarValue),
    #[debug("{_0:?}")]
    Primitive(PrimitiveTy),
    /// Literal string type `"a"`: only the string `a`.
    #[debug("StrLit({_0:?})")]
    StrLit(SmolStr),
    #[debug("List({_0:?})")]
    List(ParsedTyRef),
    #[debug("Lambda({param:?} -> {body:?})")]
    Lambda {
        param: ParsedTyRef,
        body: ParsedTyRef,
    },
    #[debug("{_0:?}")]
    AttrSet(AttrSetTy<ParsedTyRef>),
    #[debug("Union({_0:?})")]
    Union(Vec<ParsedTyRef>),
    #[debug("Intersection({_0:?})")]
    Intersection(Vec<ParsedTyRef>),
    /// Predicate: the body of `a -> a is T`. A `bool` that is `true` iff the
    /// enclosing lambda's argument is a `T`.
    #[debug("Pred({_0:?})")]
    Pred(ParsedTyRef),
    /// Negation `~T`. Only on atoms: no `~{..}`, `~[..]` or `~(a -> b)`.
    #[debug("Neg({_0:?})")]
    Neg(ParsedTyRef),
    /// The top type (⊤) — supertype of all types. Written `any` in `.tix` files.
    Top,
    /// The bottom type (⊥) — subtype of all types. Written `never` in `.tix` files.
    Bottom,

    // -------------------------------------------------------------------------
    // Type-level operators (resolved during inference, not during parsing)
    // -------------------------------------------------------------------------
    /// `typeof varname` — resolved to the inferred type of a local binding.
    #[debug("TypeOf({_0})")]
    TypeOf(SmolStr),
    /// `typeof import("./path.nix")` — resolved to the inferred root type of another file.
    #[debug("TypeOfImport({_0})")]
    TypeOfImport(String),
    /// `import("./path.nix").TypeName` — resolved to a declared type alias from another file.
    #[debug("ImportType({_0}, {_1})")]
    ImportType(String, SmolStr),
    /// `Param(T)` — extract the parameter type from a function type.
    #[debug("Param({_0:?})")]
    Param(ParsedTyRef),
    /// `Return(T)` — extract the return type from a function type.
    #[debug("Return({_0:?})")]
    Return(ParsedTyRef),
    /// `T.key` — extract the type of a field from an attrset type.
    #[debug("FieldAccess({_0:?}, {_1})")]
    FieldAccess(ParsedTyRef, SmolStr),
    /// `Map(src, k -> a -> T)` — `src`'s fields, each mapped through `mapper`.
    /// `Partial(src)`/`Required(src)` have an identity mapper and `mods`.
    #[debug("Map({src:?}, {mapper:?}, {mods:?})")]
    Map {
        src: ParsedTyRef,
        mapper: ParsedTyRef,
        mods: MapMods,
    },
    /// Body of a parameterized alias `type Pair(a, b) = ...`. Only at the
    /// top of an alias body; `params` are bound in `body`.
    #[debug("Abs({params:?}, {body:?})")]
    Abs {
        params: Vec<SmolStr>,
        body: ParsedTyRef,
    },
    /// `Pair(int, string)`: a parameterized alias applied to arguments.
    /// `head` is a `Reference` or an `ImportType`.
    #[debug("App({head:?}, {args:?})")]
    App {
        head: ParsedTyRef,
        args: Vec<ParsedTyRef>,
    },
    /// `Keys(R)`, `Pick(R, K)`, `Omit(R, K)`, `Record(K, T)`. `K` of
    /// `Pick`/`Omit` is a type here, a literal key set once interned.
    #[debug("{_0:?}")]
    KeyOp(KeyOp<ParsedTyRef, ParsedTyRef>),
}

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq, Hash)]
pub enum TypeVarValue {
    Generic(SmolStr),   // A generic with a given identifier
    Reference(SmolStr), // A reference to a different Type, should be resolved during checking
}

impl From<ParsedTy> for ParsedTyRef {
    fn from(value: ParsedTy) -> Self {
        ParsedTyRef(Arc::new(value))
    }
}

impl ParsedTy {
    /// Visit every node.
    pub fn visit(&self, visit: &mut impl FnMut(&ParsedTy)) {
        visit(self);
        match self {
            ParsedTy::Param(inner)
            | ParsedTy::Return(inner)
            | ParsedTy::Pred(inner)
            | ParsedTy::Neg(inner)
            | ParsedTy::FieldAccess(inner, _)
            | ParsedTy::List(inner) => inner.0.visit(visit),
            ParsedTy::Lambda { param, body }
            | ParsedTy::Map {
                src: param,
                mapper: body,
                ..
            } => {
                param.0.visit(visit);
                body.0.visit(visit);
            }
            ParsedTy::KeyOp(op) => {
                for arg in op.args().chain(op.key_set()) {
                    arg.0.visit(visit);
                }
            }
            ParsedTy::AttrSet(attr) => {
                for val in attr.fields.values() {
                    val.0.visit(visit);
                }
                if let Some(dyn_ty) = &attr.dyn_ty {
                    dyn_ty.0.visit(visit);
                }
            }
            ParsedTy::Union(members) | ParsedTy::Intersection(members) => {
                for m in members {
                    m.0.visit(visit);
                }
            }
            ParsedTy::Abs { .. } | ParsedTy::App { .. } => {
                self.for_each_child(&mut |child| child.visit(visit));
            }
            ParsedTy::TyVar(_)
            | ParsedTy::Primitive(_)
            | ParsedTy::StrLit(_)
            | ParsedTy::Top
            | ParsedTy::Bottom
            | ParsedTy::TypeOf(_)
            | ParsedTy::TypeOfImport(_)
            | ParsedTy::ImportType(..) => {}
        }
    }

    /// Collect all free type variables in this type.
    pub fn free_vars(&self) -> std::collections::HashSet<TypeVarValue> {
        let mut set = std::collections::HashSet::new();
        self.collect_free_vars(&mut set);
        set
    }

    fn collect_free_vars(&self, set: &mut std::collections::HashSet<TypeVarValue>) {
        match self {
            ParsedTy::TyVar(var) => {
                set.insert(var.clone());
            }
            ParsedTy::Primitive(_) | ParsedTy::StrLit(_) | ParsedTy::Top | ParsedTy::Bottom => {}
            ParsedTy::List(inner) => inner.0.collect_free_vars(set),
            ParsedTy::Lambda { param, body } => {
                param.0.collect_free_vars(set);
                body.0.collect_free_vars(set);
            }
            ParsedTy::AttrSet(attr) => {
                for v in attr.fields.values() {
                    v.0.collect_free_vars(set);
                }
                if let Some(dyn_ty) = &attr.dyn_ty {
                    dyn_ty.0.collect_free_vars(set);
                }
            }
            ParsedTy::Union(members) | ParsedTy::Intersection(members) => {
                for m in members {
                    m.0.collect_free_vars(set);
                }
            }
            // Type-level operators: TypeOf/TypeOfImport/ImportType resolve to
            // inferred types at check time, not parsed type variables.
            // Param/Return/FieldAccess recurse into their inner types.
            ParsedTy::TypeOf(_) | ParsedTy::TypeOfImport(_) | ParsedTy::ImportType(_, _) => {}
            ParsedTy::Param(inner)
            | ParsedTy::Return(inner)
            | ParsedTy::Pred(inner)
            | ParsedTy::Neg(inner) => {
                inner.0.collect_free_vars(set);
            }
            ParsedTy::FieldAccess(inner, _) => {
                inner.0.collect_free_vars(set);
            }
            ParsedTy::Map { src, mapper, .. } => {
                src.0.collect_free_vars(set);
                mapper.0.collect_free_vars(set);
            }
            ParsedTy::Abs { params, body } => {
                let mut body_vars = body.0.free_vars();
                for param in params {
                    body_vars.remove(&TypeVarValue::Generic(param.clone()));
                }
                set.extend(body_vars);
            }
            ParsedTy::App { head, args } => {
                head.0.collect_free_vars(set);
                args.iter().for_each(|arg| arg.0.collect_free_vars(set));
            }
            ParsedTy::KeyOp(op) => {
                op.args().for_each(|arg| arg.0.collect_free_vars(set));
                if let Some(keys) = op.key_set() {
                    keys.0.collect_free_vars(set);
                }
            }
        }
    }

    /// Rename all `Generic` type variables by appending a suffix.
    /// Each `val` declaration in a `.tix` module should have independently
    /// scoped type variables — `a` in `val id :: a -> a` must be independent
    /// from `a` in `val warn :: string -> a -> a`. This method renames
    /// generics so they don't collide when multiple `val` types are combined
    /// into a single module attrset.
    pub fn rename_generics(&self, suffix: &str) -> ParsedTy {
        match self {
            ParsedTy::TyVar(TypeVarValue::Generic(name)) => ParsedTy::TyVar(TypeVarValue::Generic(
                SmolStr::from(format!("{name}${suffix}")),
            )),
            ParsedTy::TyVar(_)
            | ParsedTy::Primitive(_)
            | ParsedTy::StrLit(_)
            | ParsedTy::Top
            | ParsedTy::Bottom => self.clone(),
            ParsedTy::List(inner) => {
                ParsedTy::List(ParsedTyRef::from(inner.0.rename_generics(suffix)))
            }
            ParsedTy::Lambda { param, body } => ParsedTy::Lambda {
                param: ParsedTyRef::from(param.0.rename_generics(suffix)),
                body: ParsedTyRef::from(body.0.rename_generics(suffix)),
            },
            ParsedTy::AttrSet(attr) => {
                let fields = attr
                    .fields
                    .iter()
                    .map(|(k, v)| (k.clone(), ParsedTyRef::from(v.0.rename_generics(suffix))))
                    .collect();
                let dyn_ty = attr
                    .dyn_ty
                    .as_ref()
                    .map(|d| ParsedTyRef::from(d.0.rename_generics(suffix)));
                let defaults = attr
                    .defaults()
                    .map(|(k, v)| (k.clone(), ParsedTyRef::from(v.0.rename_generics(suffix))))
                    .collect();
                ParsedTy::AttrSet(AttrSetTy {
                    fields,
                    dyn_ty,
                    open: attr.open,
                    extras: lang_ty::Extras::new(attr.optional_fields().clone(), defaults),
                })
            }
            ParsedTy::Union(members) => ParsedTy::Union(
                members
                    .iter()
                    .map(|m| ParsedTyRef::from(m.0.rename_generics(suffix)))
                    .collect(),
            ),
            ParsedTy::Intersection(members) => ParsedTy::Intersection(
                members
                    .iter()
                    .map(|m| ParsedTyRef::from(m.0.rename_generics(suffix)))
                    .collect(),
            ),
            // Type-level operators: pass through opaque references, recurse into inner types
            ParsedTy::TypeOf(_) | ParsedTy::TypeOfImport(_) | ParsedTy::ImportType(_, _) => {
                self.clone()
            }
            ParsedTy::Param(inner) => {
                ParsedTy::Param(ParsedTyRef::from(inner.0.rename_generics(suffix)))
            }
            ParsedTy::Return(inner) => {
                ParsedTy::Return(ParsedTyRef::from(inner.0.rename_generics(suffix)))
            }
            ParsedTy::Pred(inner) => {
                ParsedTy::Pred(ParsedTyRef::from(inner.0.rename_generics(suffix)))
            }
            ParsedTy::Neg(inner) => {
                ParsedTy::Neg(ParsedTyRef::from(inner.0.rename_generics(suffix)))
            }
            ParsedTy::FieldAccess(inner, key) => ParsedTy::FieldAccess(
                ParsedTyRef::from(inner.0.rename_generics(suffix)),
                key.clone(),
            ),
            ParsedTy::Map { src, mapper, mods } => ParsedTy::Map {
                src: ParsedTyRef::from(src.0.rename_generics(suffix)),
                mapper: ParsedTyRef::from(mapper.0.rename_generics(suffix)),
                mods: *mods,
            },
            // Renaming params with their occurrences keeps the binding.
            ParsedTy::Abs { params, body } => ParsedTy::Abs {
                params: params
                    .iter()
                    .map(|param| SmolStr::from(format!("{param}${suffix}")))
                    .collect(),
                body: ParsedTyRef::from(body.0.rename_generics(suffix)),
            },
            ParsedTy::App { .. } => {
                self.map_children(&mut |child| child.0.rename_generics(suffix).into())
            }
            ParsedTy::KeyOp(op) => {
                let rename = |arg: &ParsedTyRef| ParsedTyRef::from(arg.0.rename_generics(suffix));
                ParsedTy::KeyOp(op.map_both(rename, rename))
            }
        }
    }

    /// Returns true if this type contains any `Union` nodes. Used to detect
    /// annotations that require narrowing support (e.g. `string | [string]`
    /// as a function parameter) and skip them rather than producing false
    /// type errors.
    pub fn contains_union(&self) -> bool {
        match self {
            ParsedTy::Union(_) => true,
            ParsedTy::TyVar(_)
            | ParsedTy::Primitive(_)
            | ParsedTy::StrLit(_)
            | ParsedTy::Top
            | ParsedTy::Bottom => false,
            // A predicate is a bool for checking; its asserted type is never constrained.
            ParsedTy::Pred(_) => false,
            ParsedTy::List(inner) => inner.0.contains_union(),
            ParsedTy::Lambda { param, body } => param.0.contains_union() || body.0.contains_union(),
            ParsedTy::AttrSet(attr) => {
                attr.fields.values().any(|v| v.0.contains_union())
                    || attr.dyn_ty.as_ref().is_some_and(|d| d.0.contains_union())
            }
            ParsedTy::Intersection(members) => members.iter().any(|m| m.0.contains_union()),
            ParsedTy::TypeOf(_) | ParsedTy::TypeOfImport(_) | ParsedTy::ImportType(_, _) => false,
            ParsedTy::Param(inner) | ParsedTy::Return(inner) | ParsedTy::Neg(inner) => {
                inner.0.contains_union()
            }
            ParsedTy::FieldAccess(inner, _) => inner.0.contains_union(),
            ParsedTy::Map { src, mapper, .. } => {
                src.0.contains_union() || mapper.0.contains_union()
            }
            ParsedTy::Abs { body, .. } => body.0.contains_union(),
            ParsedTy::App { args, .. } => args.iter().any(|arg| arg.0.contains_union()),
            // `Pick`/`Omit` keys are a set of names, not a value type.
            ParsedTy::KeyOp(op) => op.args().any(|arg| arg.0.contains_union()),
        }
    }

    /// Follow alias references and applications until a non-alias type (or
    /// an unknown alias). Depth-guarded against cyclic aliases.
    pub fn resolve_alias<'s, 'a: 's, F>(&'s self, lookup: &F) -> Cow<'s, ParsedTy>
    where
        F: Fn(&str) -> Option<&'a ParsedTy>,
    {
        let mut ty = Cow::Borrowed(self);
        for _ in 0..ALIAS_DEPTH_LIMIT {
            if let Some(expanded) = ty.expand_app(lookup) {
                ty = Cow::Owned(expanded);
                continue;
            }
            let ParsedTy::TyVar(TypeVarValue::Reference(name)) = &*ty else {
                return ty;
            };
            match lookup(name) {
                // A parameterized alias needs arguments.
                Some(body) if body.alias_params().is_empty() => ty = Cow::Borrowed(body),
                _ => return ty,
            }
        }
        ty
    }

    /// Number of arrows on the function spine, expanding aliases at each level
    /// (so `Wrapper = Input -> string` has arity 1). A recursive alias such as
    /// `Stream = int -> Stream` stops after `ALIAS_DEPTH_LIMIT` arrows.
    pub fn arity_resolving<'a, F>(&self, lookup: &F) -> usize
    where
        F: Fn(&str) -> Option<&'a ParsedTy>,
    {
        let mut arity = 0;
        let mut ty = self.resolve_alias(lookup).into_owned();
        while let ParsedTy::Lambda { body, .. } = ty {
            arity += 1;
            if arity == ALIAS_DEPTH_LIMIT {
                break;
            }
            ty = body.0.resolve_alias(lookup).into_owned();
        }
        arity
    }

    /// Whether a function annotation has a union the body might branch on:
    /// in a return position, inside a param, or in a direct field of a record
    /// param. Unions deeper inside a record param's record fields (e.g.
    /// `{ script: Derivation }` with `Derivation.builder: path | string`)
    /// don't count, so such annotations are still checked against the body.
    pub fn has_branchable_union<'a, F>(&self, lookup: &F) -> bool
    where
        F: Fn(&str) -> Option<&'a ParsedTy>,
    {
        let mut ty = self.clone();
        for _ in 0..ALIAS_DEPTH_LIMIT {
            let ParsedTy::Lambda { param, body } = ty.resolve_alias(lookup).into_owned() else {
                return ty.contains_union_resolving(lookup);
            };
            if param_has_union(&param.0, lookup) {
                return true;
            }
            ty = (*body.0).clone();
        }

        // Recursive function alias (`Stream = int -> Stream`): no union found
        // on the first `ALIAS_DEPTH_LIMIT` arrows.
        false
    }

    /// Like `contains_union`, but expands alias references via a lookup closure.
    /// This catches unions hidden behind type aliases (e.g. `Nullable = int | null`).
    pub fn contains_union_resolving<'a, F>(&self, lookup: &F) -> bool
    where
        F: Fn(&str) -> Option<&'a ParsedTy>,
    {
        self.contains_resolving(lookup, &|ty| matches!(ty, ParsedTy::Union(_)), 0)
    }

    /// Whether a predicate (`_ is T`) appears anywhere, expanding aliases.
    pub fn contains_pred_resolving<'a, F>(&self, lookup: &F) -> bool
    where
        F: Fn(&str) -> Option<&'a ParsedTy>,
    {
        self.contains_resolving(lookup, &|ty| matches!(ty, ParsedTy::Pred(_)), 0)
    }

    /// Whether some node matches `target`, expanding aliases. A predicate's
    /// asserted type is not searched. Depth-guarded against cyclic aliases.
    fn contains_resolving<'a, F, T>(&self, lookup: &F, target: &T, depth: usize) -> bool
    where
        F: Fn(&str) -> Option<&'a ParsedTy>,
        T: Fn(&ParsedTy) -> bool,
    {
        if depth > ALIAS_DEPTH_LIMIT {
            return false;
        }
        if target(self) {
            return true;
        }

        let search = |ty: &ParsedTyRef| ty.0.contains_resolving(lookup, target, depth);
        match self {
            ParsedTy::TyVar(TypeVarValue::Reference(name)) => {
                lookup(name).is_some_and(|body| body.contains_resolving(lookup, target, depth + 1))
            }
            ParsedTy::App { args, .. } => match self.expand_app(lookup) {
                Some(expanded) => expanded.contains_resolving(lookup, target, depth + 1),
                None => args.iter().any(search),
            },
            ParsedTy::Abs { body, .. } => search(body),
            ParsedTy::TyVar(TypeVarValue::Generic(_))
            | ParsedTy::Primitive(_)
            | ParsedTy::StrLit(_)
            | ParsedTy::Top
            | ParsedTy::Bottom
            | ParsedTy::Pred(_)
            | ParsedTy::TypeOf(_)
            | ParsedTy::TypeOfImport(_)
            | ParsedTy::ImportType(_, _) => false,
            ParsedTy::List(inner)
            | ParsedTy::Param(inner)
            | ParsedTy::Return(inner)
            | ParsedTy::Neg(inner)
            | ParsedTy::FieldAccess(inner, _) => search(inner),
            ParsedTy::Lambda { param, body } => search(param) || search(body),
            ParsedTy::Map { src, mapper, .. } => search(src) || search(mapper),
            ParsedTy::KeyOp(op) => op.args().any(search),
            ParsedTy::AttrSet(attr) => {
                attr.fields.values().any(search) || attr.dyn_ty.as_ref().is_some_and(search)
            }
            ParsedTy::Union(members) | ParsedTy::Intersection(members) => {
                members.iter().any(search)
            }
        }
    }

    /// Returns true if this type is an intersection where every member is a
    /// lambda. Such annotations declare overloaded function types that can't
    /// be verified against a single lambda body with bidirectional constraints.
    pub fn is_intersection_of_lambdas(&self) -> bool {
        match self {
            ParsedTy::Intersection(members) => members
                .iter()
                .all(|m| matches!(&*m.0, ParsedTy::Lambda { .. })),
            _ => false,
        }
    }
}

/// Max alias expansions when resolving a reference chain.
const ALIAS_DEPTH_LIMIT: usize = 20;

/// See [`ParsedTy::has_branchable_union`]: a union anywhere in the param,
/// except inside a record nested in a record param.
fn param_has_union<'a, F>(param: &ParsedTy, lookup: &F) -> bool
where
    F: Fn(&str) -> Option<&'a ParsedTy>,
{
    let ParsedTy::AttrSet(attr) = &*param.resolve_alias(lookup) else {
        return param.contains_union_resolving(lookup);
    };

    attr.fields
        .values()
        .chain(attr.dyn_ty.as_ref())
        .any(|field| match &*field.0.resolve_alias(lookup) {
            ParsedTy::AttrSet(_) => false,
            _ => field.0.contains_union_resolving(lookup),
        })
}

// TODO: Structurally duplicated from `arc_ty!` in `lang_ty`. If more variants
// are added, consider extracting a shared `impl_ty_macro!` helper.
#[macro_export]
macro_rules! known_ty {
    // -- Match on known primitives -----------------------------------------
    (null) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::Null)
    };
    (bool) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::Bool)
    };
    (int) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::Int)
    };
    (number) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::Number)
    };
    (float) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::Float)
    };
    (string) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::String)
    };
    (path) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::Path)
    };
    (uri) => {
        $crate::ParsedTy::Primitive(::lang_ty::PrimitiveTy::Uri)
    };
    // -- TyVar syntax: (# "a") for generic type variables ------------------
    (# $e:expr) => {
        $crate::ParsedTy::TyVar($crate::TypeVarValue::Generic(($e).into()))
    };

    (($($inner:tt)*)) => { $crate::known_ty!($($inner)*) };
    ([$($inner:tt)*]) => { $crate::ParsedTy::List($crate::ParsedTyRef::from($crate::known_ty!($($inner)*)))};

    // -- Union: union!(ty1, ty2, ...) --------------------------------------
    (union!($($member:tt),+ $(,)?)) => {{
        $crate::ParsedTy::Union(vec![
            $($crate::ParsedTyRef::from($crate::known_ty!($member)),)+
        ])
    }};

    // -- Negation: neg!(ty) -------------------------------------------------
    (neg!($inner:tt)) => {
        $crate::ParsedTy::Neg($crate::ParsedTyRef::from($crate::known_ty!($inner)))
    };

    // -- Intersection: isect!(ty1, ty2, ...) --------------------------------
    (isect!($($member:tt),+ $(,)?)) => {{
        $crate::ParsedTy::Intersection(vec![
            $($crate::ParsedTyRef::from($crate::known_ty!($member)),)+
        ])
    }};

    // -- Closed attrset: { "key": ty, ... } ---------------------------------
    ({ $($key:literal : $ty:tt),* $(,)? }) => {{
        $crate::ParsedTy::AttrSet(::lang_ty::AttrSetTy {
            fields: [
                $((::smol_str::SmolStr::from($key), $crate::ParsedTyRef::from($crate::known_ty!($ty))),)*
            ].into_iter().collect(),
            dyn_ty: None,
            open: false,
            extras: Default::default(),
        })
    }};

    // -- Open attrset: { "key": ty, ... ; ... } ----------------------------
    ({ $($key:literal : $ty:tt),* $(,)?; ... }) => {{
        $crate::ParsedTy::AttrSet(::lang_ty::AttrSetTy {
            fields: [
                $((::smol_str::SmolStr::from($key), $crate::ParsedTyRef::from($crate::known_ty!($ty))),)*
            ].into_iter().collect(),
            dyn_ty: None,
            open: true,
            extras: Default::default(),
        })
    }};

    // -- Dyn attrset: dyn_attrset!(dyn_ty) --------------------------------
    (dyn_attrset!($dyn_ty:tt)) => {{
        $crate::ParsedTy::AttrSet(::lang_ty::AttrSetTy {
            fields: std::collections::BTreeMap::new(),
            dyn_ty: Some($crate::ParsedTyRef::from($crate::known_ty!($dyn_ty))),
            open: false,
            extras: Default::default(),
        })
    }};

    // -- Lambda: arg -> ret ------------------------------------------------
    ($arg:tt -> $($ret:tt)*) => {
        $crate::ParsedTy::Lambda {
            param: $crate::ParsedTyRef::from($crate::known_ty!($arg)),
            body: $crate::ParsedTyRef::from($crate::known_ty!($($ret)*)),
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn context_annotation_valid() {
        assert_eq!(
            parse_context_annotation("context: nixos"),
            Some(SmolStr::from("nixos"))
        );
    }

    #[test]
    fn context_annotation_with_whitespace() {
        assert_eq!(
            parse_context_annotation("  context:   home-manager  "),
            Some(SmolStr::from("home-manager"))
        );
    }

    #[test]
    fn context_annotation_no_prefix() {
        assert_eq!(parse_context_annotation("type: x :: int"), None);
    }

    #[test]
    fn context_annotation_empty_name() {
        assert_eq!(parse_context_annotation("context:   "), None);
    }

    #[test]
    fn context_annotation_bare_prefix() {
        assert_eq!(parse_context_annotation("context:"), None);
    }

    #[test]
    fn inline_alias_basic() {
        let result = parse_inline_type_alias("type Pair = { fst: a, snd: b };");
        assert!(result.is_some());
        let (name, body) = result.unwrap();
        assert_eq!(name.as_str(), "Pair");
        assert!(matches!(body, ParsedTy::AttrSet(_)));
    }

    #[test]
    fn inline_alias_with_whitespace() {
        let result = parse_inline_type_alias("  type Nullable = a | null;  ");
        assert!(result.is_some());
        let (name, _) = result.unwrap();
        assert_eq!(name.as_str(), "Nullable");
    }

    #[test]
    fn inline_alias_not_a_binding_annotation() {
        // "type:" (colon) is a binding annotation, not an alias
        assert!(parse_inline_type_alias("type: x :: int").is_none());
    }

    #[test]
    fn inline_alias_lowercase_rejected() {
        // Lowercase after "type " is a generic var, not an alias name
        assert!(parse_inline_type_alias("type foo = int;").is_none());
    }

    #[test]
    fn inline_alias_not_a_comment() {
        // Regular text that doesn't start with "type "
        assert!(parse_inline_type_alias("hello world").is_none());
    }

    #[test]
    fn context_annotation_ignores_rest_of_doc() {
        for doc in [
            "context: nixos\nNixOS module for foo",
            "context: nixos module",
        ] {
            assert_eq!(
                parse_context_annotation(doc),
                Some("nixos".into()),
                "{doc:?}"
            );
        }
    }

    #[test]
    fn inline_alias_any_whitespace_after_type() {
        for doc in ["type  Foo = int;", "type\n  Foo = int;", "type\tFoo = int;"] {
            let (name, _) = parse_inline_type_alias(doc).expect(doc);
            assert_eq!(name, "Foo", "{doc:?}");
        }
    }

    #[test]
    fn malformed_type_line_is_an_error() {
        for doc in [
            "type: x :: string (f)",
            "type: x :: [int",
            "type: f :: Map(f) -> int",
            "type: f :: int # note",
        ] {
            assert!(parse_and_collect(doc).is_err(), "{doc:?}");
        }
    }

    #[test]
    fn tagged_type_fence_is_parsed() {
        let doc = "# Type\n\n```nix\nf :: int\n```\n";
        let decls = parse_and_collect(doc).expect("parses");
        assert_eq!(decls.len(), 1);
        assert_eq!(decls[0].identifier, "f");
    }

    #[test]
    fn bad_fenced_line_keeps_valid_siblings() {
        let doc = "type:\n```\nf :: int\ng :: Int-\n```";
        let parsed = parse_doc(doc);
        assert_eq!(parsed.decls.len(), 1);
        assert_eq!(parsed.decls[0].identifier, "f");
        assert_eq!(parsed.errors.len(), 1);
    }
}

// =============================================================================
// Conformance tests: collect.rs ↔ tix_collect.rs
// =============================================================================
//
// Both parsers share type expression syntax but use different pest grammars.
// These tests verify that identical type expression strings produce the same
// `ParsedTy` through both paths, catching accidental divergence when one
// file is updated without the other.

#[cfg(test)]
mod conformance_tests {
    use super::*;

    /// Parse a type expression through the doc comment parser (collect.rs).
    /// Wraps the expression in a `type: x :: <expr>` doc comment.
    fn parse_via_comment(expr: &str) -> ParsedTy {
        let comment = format!("type: x :: {expr}");
        let decls = parse_and_collect(&comment).expect("comment parse error");
        assert_eq!(decls.len(), 1, "expected exactly one decl for: {expr}");
        decls.into_iter().next().unwrap().type_expr
    }

    /// Parse a type expression through the .tix parser (tix_collect.rs).
    /// Wraps the expression in a `val x :: <expr>;` declaration.
    fn parse_via_tix(expr: &str) -> ParsedTy {
        let tix = format!("val x :: {expr};");
        let file = parse_tix_file(&tix).unwrap_or_else(|e| {
            panic!("tix parse error for '{expr}': {e}");
        });
        assert_eq!(
            file.declarations.len(),
            1,
            "expected exactly one decl for: {expr}"
        );
        match file.declarations.into_iter().next().unwrap() {
            TixDeclaration::ValDecl { ty, .. } => ty,
            other => panic!("expected ValDecl, got: {other:?}"),
        }
    }

    /// Assert both parsers produce the same ParsedTy for the given expression.
    fn assert_conformance(expr: &str) {
        let comment_ty = parse_via_comment(expr);
        let tix_ty = parse_via_tix(expr);
        assert_eq!(
            comment_ty, tix_ty,
            "parsers diverged for: {expr}\n  comment: {comment_ty:?}\n  tix:     {tix_ty:?}"
        );
    }

    #[test]
    fn primitives() {
        for prim in ["int", "string", "bool", "float", "path", "null", "number"] {
            assert_conformance(prim);
        }
    }

    #[test]
    fn generic_vars() {
        assert_conformance("a");
        assert_conformance("b");
    }

    #[test]
    fn type_references() {
        assert_conformance("Derivation");
        assert_conformance("Lib");
    }

    #[test]
    fn list_types() {
        assert_conformance("[int]");
        assert_conformance("[a]");
        assert_conformance("[[string]]");
    }

    #[test]
    fn lambda_types() {
        assert_conformance("a -> b");
        assert_conformance("int -> string -> bool");
        assert_conformance("(a -> b) -> a -> b");
    }

    #[test]
    fn union_types() {
        assert_conformance("int | string");
        assert_conformance("int | string | null");
    }

    #[test]
    fn intersection_types() {
        assert_conformance("a & b");
        assert_conformance("a & b & c");
    }

    #[test]
    fn attrset_closed() {
        assert_conformance("{ name: string, age: int }");
    }

    #[test]
    fn attrset_open() {
        assert_conformance("{ name: string, ... }");
    }

    #[test]
    fn attrset_dyn() {
        assert_conformance("{ _: int }");
    }

    #[test]
    fn attrset_only_open() {
        assert_conformance("{ ... }");
    }

    #[test]
    fn complex_combinations() {
        assert_conformance("{ name: string, ... } -> Derivation");
        assert_conformance("[a] -> (a -> b) -> [b]");
        assert_conformance("int | string -> bool");
        assert_conformance("int & bool | string");
        assert_conformance("(int -> int) | (string -> string)");
        assert_conformance("{ _: int | null }");
    }

    /// Type variables whose names start with a keyword prefix must parse as
    /// generic variables, not be consumed by keyword rules.
    #[test]
    fn keyword_prefix_vars_are_generic() {
        // Each of these starts with a keyword but is a longer identifier.
        // They must all parse as generic type variables, not fail or
        // partially match.
        let keyword_prefix_vars = [
            "intersperse",
            "nullable",
            "strings",
            "floating",
            "booleans",
            "pathlib",
            "anyways",
            "neverland",
            "numberline",
        ];

        for var in &keyword_prefix_vars {
            assert_conformance(var);
        }
    }

    // ---- Type-level operators ----

    #[test]
    fn typeof_local_var() {
        assert_conformance("typeof foo");
        assert_conformance("typeof myVar");
    }

    #[test]
    fn typeof_import() {
        assert_conformance(r#"typeof import("./foo.nix")"#);
        assert_conformance(r#"typeof import("../lib/bar.nix")"#);
    }

    #[test]
    fn import_type() {
        assert_conformance(r#"import("./foo.nix").Config"#);
        assert_conformance(r#"import("../lib.nix").Scope"#);
    }

    #[test]
    fn param_return() {
        assert_conformance("Param(int -> string)");
        assert_conformance("Return(int -> string)");
        assert_conformance("Param(Foo)");
        assert_conformance("Return(a -> b -> c)");
    }

    #[test]
    fn field_access() {
        assert_conformance("Config.name");
        assert_conformance("Config.meta.name");
        assert_conformance("Foo.bar.baz");
    }

    #[test]
    fn composed_operators() {
        assert_conformance("Param(typeof foo)");
        assert_conformance(r#"Return(typeof import("./a.nix"))"#);
        assert_conformance(r#"import("./a.nix").Scope.lib"#);
        assert_conformance("Param(Return(Foo))");
    }

    #[test]
    fn typeof_keyword_prefix_is_generic() {
        // "typeofsomething" should parse as a generic_ident, not typeof
        assert_conformance("typeofsomething");
    }

    #[test]
    fn param_return_keyword_prefix_is_user_type() {
        // "Parameter" should parse as a user_type reference, not Param
        assert_conformance("Parameter");
        assert_conformance("Returns");
    }

    // ---- Map ----

    #[test]
    fn map() {
        for expr in [
            "Map(f, k -> a -> [a])",
            "Map({ a: int, b?: string }, k -> v -> bool)",
            "Map(f, k -> a -> FlagValue)",
            "Map(Foo, Mapper)",
            "f -> Map(f, k -> x -> b)",
            "{ flags: Map(f, k -> a -> int), ... }",
            "Map(Map(f, k -> a -> [a]), k -> a -> a)",
        ] {
            assert_conformance(expr);
        }
    }

    #[test]
    fn map_structure() {
        assert_eq!(
            parse_via_tix("Map(f, k -> a -> [a])"),
            ParsedTy::Map {
                src: known_ty!(# "f").into(),
                mapper: known_ty!((# "k") -> (# "a") -> [(# "a")]).into(),
                mods: MapMods::Keep,
            },
        );
    }

    #[test]
    fn map_keyword_prefix_is_user_type() {
        assert_conformance("Mapping");
        assert_eq!(
            parse_via_tix("Mapping"),
            ParsedTy::TyVar(TypeVarValue::Reference("Mapping".into())),
        );
    }

    /// No shorthand for a constant mapper: it must be `k -> a -> T`.
    #[test]
    fn map_non_function_mapper_rejected() {
        for expr in ["Map(f, int)", "Map(f, a -> int)", "Map(f, { a: int })"] {
            assert!(
                parse_tix_file(&format!("val x :: {expr};")).is_err(),
                "tix accepted {expr}"
            );
            assert!(
                parse_and_collect(&format!("type: x :: {expr}")).is_err(),
                "doc comment accepted {expr}"
            );
        }
    }

    // ---- Partial / Required ----

    #[test]
    fn partial_required() {
        for expr in [
            "Partial(f)",
            "Required(f)",
            "Partial({ a: int, b?: string })",
            "Required(Foo)",
            "Partial(f) -> f -> f",
            "Partial(Required(f))",
            "Map(Partial(f), k -> a -> [a])",
        ] {
            assert_conformance(expr);
        }
    }

    #[test]
    fn partial_required_mods() {
        for (expr, expected) in [
            ("Partial(f)", MapMods::AllOptional),
            ("Required(f)", MapMods::AllRequired),
            ("Map(f, k -> a -> a)", MapMods::Keep),
        ] {
            let ParsedTy::Map { src, mods, .. } = parse_via_tix(expr) else {
                panic!("{expr} is not a Map");
            };
            assert_eq!(src, known_ty!(# "f").into());
            assert_eq!(mods, expected, "{expr}");
        }
    }

    #[test]
    fn partial_required_keyword_prefix_is_user_type() {
        for name in ["Partials", "Required_", "RequiredFields"] {
            assert_conformance(name);
            assert_eq!(
                parse_via_tix(name),
                ParsedTy::TyVar(TypeVarValue::Reference(name.into())),
            );
        }
    }

    #[test]
    fn partial_required_one_argument() {
        for expr in ["Partial(f, g)", "Required()"] {
            assert!(
                parse_tix_file(&format!("val x :: {expr};")).is_err(),
                "tix accepted {expr}"
            );
        }
    }

    // ---- Keys / Pick / Omit / Record ----

    #[test]
    fn key_ops() {
        for expr in [
            "Keys(r)",
            "r -> [Keys(r)]",
            r#"Pick(r, "a" | "b")"#,
            r#"Omit({ a: int, ... }, "a")"#,
            "Omit(r, Secret)",
            r#"Pick(r, Keys({ a: int }))"#,
            "Record(k, a)",
            r#"Record("a" | "b", [int])"#,
            "Record(string, a)",
            "~Keys(r)",
        ] {
            assert_conformance(expr);
        }
    }

    #[test]
    fn key_ops_structure() {
        let r = || ParsedTyRef::from(known_ty!(# "r"));
        let lit = |text: &str| ParsedTyRef::from(ParsedTy::StrLit(text.into()));
        assert_eq!(parse_via_tix("Keys(r)"), ParsedTy::KeyOp(KeyOp::Keys(r())));
        assert_eq!(
            parse_via_tix(r#"Omit(r, "a")"#),
            ParsedTy::KeyOp(KeyOp::Omit(r(), lit("a")))
        );
        assert_eq!(
            parse_via_tix(r#"Record("a", r)"#),
            ParsedTy::KeyOp(KeyOp::Record {
                keys: lit("a"),
                value: r()
            })
        );
    }

    #[test]
    fn key_ops_keyword_prefix_is_user_type() {
        for name in ["Keyset", "Picker", "Omitted", "Records", "Record"] {
            assert_conformance(name);
            assert_eq!(
                parse_via_tix(name),
                ParsedTy::TyVar(TypeVarValue::Reference(name.into())),
            );
        }
    }

    #[test]
    fn key_ops_arity() {
        for expr in [
            "Keys(r, s)",
            "Pick(r)",
            "Record(k)",
            "Param(a, b)",
            "Omit(r, \"a\", \"b\")",
        ] {
            assert!(
                parse_tix_file(&format!("val x :: {expr};")).is_err(),
                "tix accepted {expr}"
            );
        }
    }

    #[test]
    fn key_ops_bad_arguments_rejected() {
        for expr in [
            "Pick(r, string)",
            "Omit(r, k)",
            "Pick(r, { a: int })",
            r#"Pick(r, "a" | int)"#,
            "Record({ a: int }, int)",
            "Record(int, int)",
            "~Pick(r, \"a\")",
        ] {
            assert!(
                parse_tix_file(&format!("val x :: {expr};")).is_err(),
                "tix accepted {expr}"
            );
            assert!(
                parse_and_collect(&format!("type: x :: {expr}")).is_err(),
                "doc comment accepted {expr}"
            );
        }
    }

    // ---- Parameterized aliases ----

    fn reference(name: &str) -> ParsedTyRef {
        ParsedTy::TyVar(TypeVarValue::Reference(name.into())).into()
    }

    #[test]
    fn alias_application() {
        for expr in [
            "Overridable(int)",
            "Pair(int, [a])",
            "Overridable(a -> b) -> Pair(Foo, { x: int })",
            "Map(f, Wrap)",
            "[Overridable(Overridable(int))]",
            "import(\"./a.nix\").Endo(int)",
        ] {
            assert_conformance(expr);
        }
    }

    #[test]
    fn alias_application_structure() {
        assert_eq!(
            parse_via_tix("Pair(int, [a])"),
            ParsedTy::App {
                head: reference("Pair"),
                args: vec![known_ty!(int).into(), known_ty!([(# "a")]).into()],
            },
        );
        assert_eq!(
            parse_via_tix("import(\"./a.nix\").Endo(int)"),
            ParsedTy::App {
                head: ParsedTy::ImportType("./a.nix".into(), "Endo".into()).into(),
                args: vec![known_ty!(int).into()],
            },
        );
    }

    #[test]
    fn parameterized_alias_declaration() {
        let file = parse_tix_file("type Overridable(t) = t | (t -> t);").expect("parse");
        let TixDeclaration::TypeAlias { name, body, .. } = &file.declarations[0] else {
            panic!("not an alias: {:?}", file.declarations[0]);
        };
        assert_eq!(name, "Overridable");
        assert_eq!(
            *body,
            ParsedTy::Abs {
                params: vec!["t".into()],
                body: known_ty!(union!((# "t"), ((# "t") -> (# "t")))).into(),
            },
        );
    }

    #[test]
    fn inline_parameterized_alias() {
        let (name, body) = parse_inline_type_alias("type Endo(t) = t -> t;").expect("alias");
        assert_eq!(name, "Endo");
        assert!(matches!(body, ParsedTy::Abs { .. }), "{body:?}");
    }

    #[test]
    fn parameterized_alias_rejects_bad_params() {
        for decl in [
            "type Pair(a, a) = [a];",
            "type Empty() = int;",
            "type Upper(T) = T;",
        ] {
            assert!(parse_tix_file(decl).is_err(), "accepted {decl}");
        }
    }

    // ---- Negation ----

    #[test]
    fn negation() {
        for expr in [
            "~int",
            "~null",
            "~a",
            "~Foo",
            "a & ~null",
            "~(int | null)",
            "~~a",
            "~Config.name",
            "(a & ~string) -> a",
            "a -> a is ~null",
        ] {
            assert_conformance(expr);
        }
    }

    #[test]
    fn negation_binds_tighter_than_set_ops_and_arrows() {
        assert_eq!(
            parse_via_tix("a & ~null"),
            known_ty!(isect!((# "a"), (neg!(null)))),
        );
        assert_eq!(
            parse_via_tix("~int | string"),
            known_ty!(union!((neg!(int)), string)),
        );
        assert_eq!(parse_via_tix("~int -> int"), known_ty!((neg!(int)) -> int),);
    }

    #[test]
    fn negation_of_field_access() {
        assert_eq!(
            parse_via_tix("~Config.name"),
            ParsedTy::Neg(
                ParsedTy::FieldAccess(
                    ParsedTy::TyVar(TypeVarValue::Reference("Config".into())).into(),
                    "name".into(),
                )
                .into()
            ),
        );
    }

    #[test]
    fn double_negation_cancels() {
        assert_eq!(parse_via_tix("~~a"), known_ty!(# "a"));
        assert_eq!(parse_via_tix("~(~int)"), known_ty!(int));
    }

    #[test]
    fn negated_union_is_kept_for_de_morgan() {
        assert_eq!(
            parse_via_tix("~(int | null)"),
            known_ty!(neg!((union!(int, null)))),
        );
    }

    /// No `~{..}`, `~[..]` or `~(a -> b)`: negation is only on atoms.
    #[test]
    fn negated_constructor_rejected() {
        for expr in [
            "~{ name: string }",
            "~[int]",
            "~(int -> int)",
            "~(int | [a])",
        ] {
            assert!(
                parse_tix_file(&format!("val x :: {expr};")).is_err(),
                "tix accepted {expr}"
            );
            assert!(
                parse_and_collect(&format!("type: x :: {expr}")).is_err(),
                "doc comment accepted {expr}"
            );
        }
    }

    // ---- Literal string types ----

    #[test]
    fn str_lit() {
        for expr in [
            r#""a""#,
            r#""a" | "b""#,
            r#""bool" | "string" -> int"#,
            r#"{ kind: "x", "quoted.key": "v" }"#,
            r#"a & ~"a""#,
            r#"["a"]"#,
            r#""a\"b""#,
            r#""c\\d""#,
            r#""""#,
        ] {
            assert_conformance(expr);
        }
    }

    #[test]
    fn str_lit_structure() {
        assert_eq!(parse_via_tix(r#""a""#), ParsedTy::StrLit("a".into()));
        assert_eq!(
            parse_via_tix(r#""a\"b\\c""#),
            ParsedTy::StrLit(r#"a"b\c"#.into())
        );
        assert_eq!(
            parse_via_tix(r#"~"a""#),
            ParsedTy::Neg(ParsedTy::StrLit("a".into()).into())
        );
        assert_eq!(
            parse_via_tix(r#""a" | string"#),
            ParsedTy::Union(vec![
                ParsedTy::StrLit("a".into()).into(),
                known_ty!(string).into(),
            ])
        );
    }

    /// Quoted field names and import paths still parse as before.
    #[test]
    fn str_lit_does_not_shadow_quoted_strings() {
        let ParsedTy::AttrSet(attr) = parse_via_tix(r#"{ "a.b": int }"#) else {
            panic!("expected attrset");
        };
        assert!(attr.fields.contains_key("a.b"));
        assert_eq!(
            parse_via_tix(r#"import("./a.nix").T"#),
            ParsedTy::ImportType("./a.nix".into(), "T".into())
        );
    }
}
