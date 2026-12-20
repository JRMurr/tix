// ==============================================================================
// Shared type-collection helpers
// ==============================================================================
//
// Pure functions used by both `collect.rs` (doc comment parser) and
// `tix_collect.rs` (.tix file parser). These don't depend on pest's
// grammar-specific `Rule` enums, so they can be shared without macros.

use lang_ty::{KeyOp, MapMods, PrimitiveTy};
use smol_str::SmolStr;

use crate::{
    CollectError, FieldDoc, FieldSource, ParsedTy, ParsedTyRef, SourceLocation, TypeVarValue,
};

/// Strip surrounding double quotes from a string literal.
pub fn unquote_string_literal(s: &str) -> String {
    s.trim_matches('"').to_string()
}

/// The text of a quoted literal type (`"a\"b"` → `a"b`). The grammar only
/// admits `\"` and `\\` escapes.
pub fn unescape_str_lit(quoted: &str) -> SmolStr {
    let body = &quoted[1..quoted.len() - 1];
    let mut text = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        let c = if c == '\\' {
            chars.next().unwrap_or(c)
        } else {
            c
        };
        text.push(c);
    }
    text.into()
}

/// Parse a source location string like `nixpkgs:lib/trivial.nix:61:8`.
/// Splits from the right on `:` to extract line/column, then splits the
/// remaining prefix on the first `:` to separate source_id from relative_path.
pub(crate) fn parse_source_loc(s: &str) -> Option<SourceLocation> {
    // Split from right: last segment is column, second-to-last is line.
    let last_colon = s.rfind(':')?;
    let column: u32 = s[last_colon + 1..].parse().ok()?;
    let rest = &s[..last_colon];
    let second_colon = rest.rfind(':')?;
    let line: u32 = rest[second_colon + 1..].parse().ok()?;
    let id_and_path = &rest[..second_colon];

    // Split source_id from relative_path on the first `:`.
    let (source_id, relative_path) = id_and_path.split_once(':')?;
    if source_id.is_empty() || relative_path.is_empty() {
        return None;
    }
    Some(SourceLocation {
        source_id: SmolStr::from(source_id),
        relative_path: SmolStr::from(relative_path),
        line,
        column,
    })
}

/// Mutable state threaded through type-expression collection: field-level doc
/// comments and `@source` annotations are parsed inside attrsets but need to
/// be reported at the file level, with their full nesting path.
pub(crate) struct CollectCtx {
    pub(crate) field_docs: Vec<FieldDoc>,
    pub(crate) field_sources: Vec<FieldSource>,
    /// Current nesting path within a type alias body (e.g. `["NixosConfig", "services"]`).
    field_path: Vec<SmolStr>,
    /// Params of the parameterized alias whose body is being collected.
    alias_params: Vec<SmolStr>,
}

impl CollectCtx {
    pub(crate) fn new() -> Self {
        Self {
            field_docs: Vec::new(),
            field_sources: Vec::new(),
            field_path: Vec::new(),
            alias_params: Vec::new(),
        }
    }

    pub(crate) fn set_alias_params(&mut self, params: Vec<SmolStr>) {
        self.alias_params = params;
    }

    pub(crate) fn alias_params(&self) -> &[SmolStr] {
        &self.alias_params
    }

    pub(crate) fn push_field_doc(&mut self, field_name: SmolStr, doc: SmolStr) {
        let mut full_path = self.field_path.clone();
        full_path.push(field_name);
        self.field_docs.push(FieldDoc {
            path: full_path,
            doc,
        });
    }

    pub(crate) fn push_field_source(&mut self, field_name: SmolStr, source: SourceLocation) {
        let mut full_path = self.field_path.clone();
        full_path.push(field_name);
        self.field_sources.push(FieldSource {
            path: full_path,
            source,
        });
    }

    pub(crate) fn set_path(&mut self, path: Vec<SmolStr>) {
        self.field_path = path;
    }

    pub(crate) fn path(&self) -> &[SmolStr] {
        &self.field_path
    }
}

/// Normalize a collected member list into a single type:
/// - 0 members → error with `kind_name`
/// - 1 member → unwrap to avoid a spurious wrapper
/// - 2+ members → call `wrap` to produce Union or Intersection
pub fn normalize_set_type(
    mut members: Vec<ParsedTyRef>,
    kind_name: &str,
    wrap: fn(Vec<ParsedTyRef>) -> ParsedTy,
) -> Result<ParsedTy, CollectError> {
    match members.len() {
        0 => Err(CollectError::new(format!(
            "{kind_name} type must have at least one member",
        ))),
        1 => {
            let single = members.pop().expect("len checked above");
            Ok((*single.0).clone())
        }
        _ => Ok(wrap(members)),
    }
}

/// Negate `ty` (`~ty`), cancelling a double negation.
///
/// Negation is only on atoms: there is no `~{..}`, `~[..]` or `~(a -> b)`.
/// Aliases and type operators are checked when interned.
pub fn negate(ty: ParsedTy) -> Result<ParsedTy, CollectError> {
    if let ParsedTy::Neg(inner) = ty {
        return Ok((*inner.0).clone());
    }
    if !is_negatable(&ty) {
        return Err(CollectError::new(
            "only primitives, type variables and aliases can be negated",
        ));
    }

    Ok(ParsedTy::Neg(ty.into()))
}

fn is_negatable(ty: &ParsedTy) -> bool {
    match ty {
        ParsedTy::List(_)
        | ParsedTy::Lambda { .. }
        | ParsedTy::AttrSet(_)
        | ParsedTy::Pred(_)
        | ParsedTy::Map { .. }
        | ParsedTy::Abs { .. }
        | ParsedTy::Op(_)
        | ParsedTy::KeyOp(KeyOp::Pick(..) | KeyOp::Omit(..) | KeyOp::Record { .. }) => false,
        ParsedTy::Union(members) | ParsedTy::Intersection(members) => {
            members.iter().all(|m| is_negatable(&m.0))
        }
        ParsedTy::TyVar(_)
        | ParsedTy::Primitive(_)
        | ParsedTy::StrLit(_)
        | ParsedTy::Neg(_)
        | ParsedTy::Top
        | ParsedTy::Bottom
        | ParsedTy::TypeOf(_)
        | ParsedTy::TypeOfImport(_)
        | ParsedTy::ImportType(..)
        | ParsedTy::Param(_)
        | ParsedTy::Return(_)
        | ParsedTy::FieldAccess(..)
        | ParsedTy::App { .. }
        | ParsedTy::KeyOp(KeyOp::Keys(_)) => true,
    }
}

/// `keyword(first, second)` for a two-argument key operator: `Pick(R, K)`,
/// `Omit(R, K)` or `Record(K, T)`.
///
/// `alias_params` are the params of an enclosing parameterized alias: one may
/// stand for the key set, filled in with literals when the alias is applied.
pub fn key_op(
    keyword: &str,
    first: ParsedTy,
    second: ParsedTy,
    alias_params: &[SmolStr],
) -> Result<ParsedTy, CollectError> {
    let op = match keyword {
        "Pick" | "Omit" => {
            if !is_key_set(&second, alias_params) {
                return Err(CollectError::new(format!(
                    "the second argument of {keyword} must be literal strings like `\"a\" | \"b\"`"
                )));
            }
            let (src, keys) = (first.into(), second.into());
            if keyword == "Pick" {
                KeyOp::Pick(src, keys)
            } else {
                KeyOp::Omit(src, keys)
            }
        }
        "Record" => {
            if !is_key_type(&first) {
                return Err(CollectError::new(
                    "the first argument of Record must be a string type like `\"a\" | \"b\"`",
                ));
            }
            KeyOp::Record {
                keys: first.into(),
                value: second.into(),
            }
        }
        _ => {
            return Err(CollectError::new(format!(
                "unknown key operator: {keyword}"
            )))
        }
    };
    Ok(ParsedTy::KeyOp(op))
}

/// Whether `ty` can be a literal key set. Aliases and `Keys(..)` are checked
/// when interned.
fn is_key_set(ty: &ParsedTy, alias_params: &[SmolStr]) -> bool {
    match ty {
        ParsedTy::TyVar(TypeVarValue::Generic(name)) => alias_params.contains(name),
        ParsedTy::StrLit(_)
        | ParsedTy::TyVar(TypeVarValue::Reference(_))
        | ParsedTy::ImportType(..)
        | ParsedTy::App { .. }
        | ParsedTy::KeyOp(KeyOp::Keys(_)) => true,
        ParsedTy::Union(members) => members.iter().all(|m| is_key_set(&m.0, alias_params)),
        _ => false,
    }
}

/// Whether `ty` can be a string type: the keys of `Record`.
fn is_key_type(ty: &ParsedTy) -> bool {
    match ty {
        ParsedTy::Primitive(PrimitiveTy::String) | ParsedTy::TyVar(_) => true,
        ParsedTy::Union(members) => members.iter().all(|m| is_key_type(&m.0)),
        ParsedTy::Primitive(_)
        | ParsedTy::List(_)
        | ParsedTy::Lambda { .. }
        | ParsedTy::AttrSet(_)
        | ParsedTy::Pred(_)
        | ParsedTy::Map { .. }
        | ParsedTy::KeyOp(KeyOp::Pick(..) | KeyOp::Omit(..) | KeyOp::Record { .. }) => false,
        _ => true,
    }
}

/// `Map(src, mapper)`. The mapper must be a function type `k -> a -> T`
/// (`k` receives the key, `a` the field's type); there is no shorthand for a
/// constant. Aliases and type operators are checked when interned.
pub fn map_type(src: ParsedTy, mapper: ParsedTy) -> Result<ParsedTy, CollectError> {
    if !is_mapper(&mapper, MAPPER_ARITY) {
        return Err(CollectError::new(
            "the second argument of Map must be a function type `k -> a -> T`",
        ));
    }

    Ok(ParsedTy::Map {
        src: src.into(),
        mapper: mapper.into(),
        mods: MapMods::Keep,
    })
}

/// `Partial(src)`/`Required(src)`: `src` through the identity mapper, with
/// `mods` applied to its named fields.
pub fn modify_fields(src: ParsedTy, mods: MapMods) -> ParsedTy {
    // Names no annotation can spell, so they are local to this mapper.
    let var = |name: &str| ParsedTy::TyVar(TypeVarValue::Generic(name.into()));
    let mapper = ParsedTy::Lambda {
        param: var("%key").into(),
        body: ParsedTy::Lambda {
            param: var("%value").into(),
            body: var("%value").into(),
        }
        .into(),
    };

    ParsedTy::Map {
        src: src.into(),
        mapper: mapper.into(),
        mods,
    }
}

/// Arrows in a mapper: key, then field type.
const MAPPER_ARITY: usize = 2;

/// Whether `ty` can be a function with `arity` more arrows. Aliases and type
/// operators are unknown here, so they pass.
fn is_mapper(ty: &ParsedTy, arity: usize) -> bool {
    if arity == 0 {
        return true;
    }

    match ty {
        ParsedTy::Lambda { body, .. } => is_mapper(&body.0, arity - 1),
        ParsedTy::TyVar(TypeVarValue::Reference(_))
        | ParsedTy::TypeOf(_)
        | ParsedTy::TypeOfImport(_)
        | ParsedTy::ImportType(..)
        | ParsedTy::Param(_)
        | ParsedTy::Return(_)
        | ParsedTy::FieldAccess(..)
        | ParsedTy::App { .. } => true,
        _ => false,
    }
}
