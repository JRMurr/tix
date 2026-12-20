// =============================================================================
// Parameterized aliases: `type Pair(a, b) = ...` and `Pair(int, string)`
// =============================================================================

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use smol_str::SmolStr;

use crate::{ParsedTy, ParsedTyRef, TypeVarValue};
use lang_ty::KeyOp;

/// Distinguishes the body generics of each instantiation, so an argument's
/// generics are never captured by the body's.
static INSTANCE: AtomicUsize = AtomicUsize::new(0);

impl ParsedTy {
    /// An alias body's params: empty unless it is an `Abs`.
    pub fn alias_params(&self) -> &[SmolStr] {
        match self {
            ParsedTy::Abs { params, .. } => params,
            _ => &[],
        }
    }

    /// This alias body applied to `args`: the body with each param replaced
    /// by its argument and its other generics renamed apart. `None` unless
    /// `self` is an `Abs` taking `args.len()` params.
    pub fn instantiate_abs(&self, args: &[ParsedTyRef]) -> Option<ParsedTy> {
        let ParsedTy::Abs { params, body } = self else {
            return None;
        };
        if params.len() != args.len() {
            return None;
        }

        let suffix = format!("%{}", INSTANCE.fetch_add(1, Ordering::Relaxed));
        let subst = params
            .iter()
            .zip(args)
            .map(|(param, arg)| (SmolStr::from(format!("{param}${suffix}")), arg.clone()))
            .collect();
        Some(body.0.rename_generics(&suffix).substitute(&subst))
    }

    /// `App(Reference(name), args)` expanded through `lookup`. `None` for
    /// anything else, an unknown alias or an arity mismatch.
    pub fn expand_app<'a, F>(&self, lookup: &F) -> Option<ParsedTy>
    where
        F: Fn(&str) -> Option<&'a ParsedTy>,
    {
        let ParsedTy::App { head, args } = self else {
            return None;
        };
        let ParsedTy::TyVar(TypeVarValue::Reference(name)) = &*head.0 else {
            return None;
        };
        lookup(name)?.instantiate_abs(args)
    }

    /// Replace generics per `subst`.
    fn substitute(&self, subst: &HashMap<SmolStr, ParsedTyRef>) -> ParsedTy {
        match self {
            ParsedTy::TyVar(TypeVarValue::Generic(name)) => match subst.get(name) {
                Some(arg) => (*arg.0).clone(),
                None => self.clone(),
            },
            _ => self.map_children(&mut |child| child.0.substitute(subst).into()),
        }
    }

    /// A copy with `f` applied to each direct child.
    pub fn map_children(&self, f: &mut impl FnMut(&ParsedTyRef) -> ParsedTyRef) -> ParsedTy {
        match self {
            ParsedTy::TyVar(_)
            | ParsedTy::Primitive(_)
            | ParsedTy::StrLit(_)
            | ParsedTy::Top
            | ParsedTy::Bottom
            | ParsedTy::TypeOf(_)
            | ParsedTy::TypeOfImport(_)
            | ParsedTy::ImportType(..) => self.clone(),
            ParsedTy::List(inner) => ParsedTy::List(f(inner)),
            ParsedTy::Pred(inner) => ParsedTy::Pred(f(inner)),
            ParsedTy::Neg(inner) => ParsedTy::Neg(f(inner)),
            ParsedTy::Param(inner) => ParsedTy::Param(f(inner)),
            ParsedTy::Return(inner) => ParsedTy::Return(f(inner)),
            ParsedTy::FieldAccess(inner, key) => ParsedTy::FieldAccess(f(inner), key.clone()),
            ParsedTy::Lambda { param, body } => ParsedTy::Lambda {
                param: f(param),
                body: f(body),
            },
            ParsedTy::AttrSet(attr) => ParsedTy::AttrSet(lang_ty::AttrSetTy {
                fields: attr.fields.iter().map(|(k, v)| (k.clone(), f(v))).collect(),
                dyn_ty: attr.dyn_ty.as_ref().map(&mut *f),
                open: attr.open,
                extras: lang_ty::Extras::new(
                    attr.optional_fields().clone(),
                    attr.defaults().map(|(k, v)| (k.clone(), f(v))).collect(),
                ),
            }),
            ParsedTy::Union(members) => ParsedTy::Union(members.iter().map(f).collect()),
            ParsedTy::Intersection(members) => {
                ParsedTy::Intersection(members.iter().map(f).collect())
            }
            ParsedTy::Map { src, mapper, mods } => ParsedTy::Map {
                src: f(src),
                mapper: f(mapper),
                mods: *mods,
            },
            ParsedTy::Abs { params, body } => ParsedTy::Abs {
                params: params.clone(),
                body: f(body),
            },
            ParsedTy::App { head, args } => ParsedTy::App {
                head: f(head),
                args: args.iter().map(&mut *f).collect(),
            },
            ParsedTy::KeyOp(op) => ParsedTy::KeyOp(match op {
                KeyOp::Keys(src) => KeyOp::Keys(f(src)),
                KeyOp::Pick(src, keys) => KeyOp::Pick(f(src), f(keys)),
                KeyOp::Omit(src, keys) => KeyOp::Omit(f(src), f(keys)),
                KeyOp::Record { keys, value } => KeyOp::Record {
                    keys: f(keys),
                    value: f(value),
                },
            }),
            ParsedTy::Op(op) => ParsedTy::Op(op.map(|arg| f(arg))),
        }
    }

    /// Whether `self` names a type without variables or type operators, so
    /// it can be shown as written.
    pub fn is_ground(&self) -> bool {
        match self {
            ParsedTy::TyVar(TypeVarValue::Generic(_))
            | ParsedTy::TypeOf(_)
            | ParsedTy::TypeOfImport(_)
            | ParsedTy::ImportType(..)
            | ParsedTy::Param(_)
            | ParsedTy::Return(_)
            | ParsedTy::FieldAccess(..)
            | ParsedTy::Abs { .. } => false,
            _ => {
                let mut ground = true;
                self.for_each_child(&mut |child| ground &= child.is_ground());
                ground
            }
        }
    }

    /// Visit each direct child.
    pub fn for_each_child(&self, f: &mut impl FnMut(&ParsedTy)) {
        self.map_children(&mut |child| {
            f(&child.0);
            child.clone()
        });
    }
}

/// A malformed alias application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AppError {
    /// `Endo(int, int)`, a bare `Endo`, or `Num(int)` for a plain alias.
    Arity {
        alias: SmolStr,
        expected: usize,
        got: usize,
    },
    /// `Nope(int)` with no alias `Nope`.
    Unknown(SmolStr),
}

impl std::fmt::Display for AppError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AppError::Arity {
                alias,
                expected: 0,
                got,
            } => write!(f, "`{alias}` takes no type arguments, got {got}"),
            AppError::Arity {
                alias,
                expected: 1,
                got,
            } => write!(f, "`{alias}` takes 1 type argument, got {got}"),
            AppError::Arity {
                alias,
                expected,
                got,
            } => write!(f, "`{alias}` takes {expected} type arguments, got {got}"),
            AppError::Unknown(alias) => write!(f, "unknown type alias `{alias}`"),
        }
    }
}

/// How an alias head (`Reference` or `ImportType`) resolves.
pub enum HeadLookup<'a> {
    Alias(&'a ParsedTy),
    Unknown,
    /// Not checkable here (e.g. an import whose exports aren't loaded).
    Unchecked,
}

/// Params of an alias usable as a `Map` mapper: key, then field type.
pub const MAPPER_ALIAS_PARAMS: usize = 2;

impl ParsedTy {
    /// Malformed alias applications in `self`: arity mismatches, applied
    /// unknown aliases, and parameterized aliases used without arguments
    /// (except a two-param alias as a `Map` mapper).
    pub fn app_errors<'a>(&self, lookup: &impl Fn(&ParsedTy) -> HeadLookup<'a>) -> Vec<AppError> {
        let mut errors = Vec::new();
        self.collect_app_errors(lookup, &mut errors);
        errors
    }

    fn collect_app_errors<'a>(
        &self,
        lookup: &impl Fn(&ParsedTy) -> HeadLookup<'a>,
        errors: &mut Vec<AppError>,
    ) {
        match self {
            ParsedTy::App { head, args } => {
                match lookup(&head.0) {
                    HeadLookup::Alias(body) if body.alias_params().len() != args.len() => {
                        errors.push(arity_error(&head.0, body, args.len()));
                    }
                    HeadLookup::Unknown => errors.push(AppError::Unknown(head_name(&head.0))),
                    HeadLookup::Alias(_) | HeadLookup::Unchecked => {}
                }
                args.iter()
                    .for_each(|arg| arg.0.collect_app_errors(lookup, errors));
            }
            ParsedTy::TyVar(TypeVarValue::Reference(_)) | ParsedTy::ImportType(..) => {
                if let HeadLookup::Alias(body) = lookup(self) {
                    if !body.alias_params().is_empty() {
                        errors.push(arity_error(self, body, 0));
                    }
                }
            }
            ParsedTy::Map { src, mapper, .. } => {
                src.0.collect_app_errors(lookup, errors);
                let is_alias_mapper = matches!(
                    lookup(&mapper.0),
                    HeadLookup::Alias(body) if body.alias_params().len() == MAPPER_ALIAS_PARAMS
                );
                if !is_alias_mapper {
                    mapper.0.collect_app_errors(lookup, errors);
                }
            }
            _ => self.for_each_child(&mut |child| child.collect_app_errors(lookup, errors)),
        }
    }
}

fn head_name(head: &ParsedTy) -> SmolStr {
    match head {
        ParsedTy::TyVar(TypeVarValue::Reference(name)) | ParsedTy::ImportType(_, name) => {
            name.clone()
        }
        other => SmolStr::from(format!("{other:?}")),
    }
}

fn arity_error(head: &ParsedTy, body: &ParsedTy, got: usize) -> AppError {
    AppError::Arity {
        alias: head_name(head),
        expected: body.alias_params().len(),
        got,
    }
}

#[cfg(test)]
mod tests {
    use crate::{known_ty, parse_tix_file, ParsedTy, ParsedTyRef, TixDeclaration, TypeVarValue};

    fn alias_body(decl: &str) -> ParsedTy {
        let file = parse_tix_file(decl).expect("parse");
        match file.declarations.into_iter().next() {
            Some(TixDeclaration::TypeAlias { body, .. }) => body,
            other => panic!("not an alias: {other:?}"),
        }
    }

    #[test]
    fn instantiate_substitutes_params() {
        let body = alias_body("type Overridable(t) = t | (t -> t);");
        let applied = body.instantiate_abs(&[known_ty!(int).into()]);
        assert_eq!(applied, Some(known_ty!(union!(int, (int -> int)))),);
    }

    #[test]
    fn instantiate_checks_arity() {
        let body = alias_body("type Overridable(t) = t | (t -> t);");
        assert_eq!(body.instantiate_abs(&[]), None);
        assert_eq!(alias_body("type Num = int;").instantiate_abs(&[]), None);
    }

    /// The argument's `a` stays distinct from the body's own `a`.
    #[test]
    fn instantiate_avoids_capture() {
        let body = alias_body("type Tagged(t) = { tag: a, value: t };");
        let arg: ParsedTyRef = ParsedTy::TyVar(TypeVarValue::Generic("a".into())).into();
        let Some(ParsedTy::AttrSet(attr)) = body.instantiate_abs(std::slice::from_ref(&arg)) else {
            panic!("not a record");
        };
        assert_eq!(attr.fields["value"], arg);
        assert_ne!(attr.fields["tag"], arg);
    }
}
