// ==============================================================================
// Builtin Types
// ==============================================================================
//
// Builtins are declared in `builtins.tix` and interned like any stub `val`:
// each reference gets fresh type variables, so every use is an independent
// instance.

use std::collections::BTreeMap;
use std::sync::LazyLock;

use comment_parser::{ParsedTy, TixDeclaration, TypeVarValue};
use lang_ty::{AttrSetTy, PrimitiveTy, Ty};
use rustc_hash::FxHashMap as HashMap;
use smol_str::SmolStr;

use super::{CheckCtx, TyId};
use crate::annotations::AliasInternState;
use crate::mapped::parsed_mapper_locals;

const BUILTINS_TIX: &str = include_str!("builtins.tix");
/// `builtins.tix` parsed by `build.rs`: decoding takes ~35µs, parsing ~1ms.
const BUILTINS_TIXB: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/builtins.tixb"));

/// A builtin's declared type, with its generics found once so that each
/// instantiation is a single walk.
struct Scheme {
    ty: ParsedTy,
    /// Fresh per instance.
    vars: Vec<TypeVarValue>,
    /// Mapper locals: fresh per mapped field.
    locals: Vec<TypeVarValue>,
}

impl Scheme {
    fn new(ty: ParsedTy) -> Self {
        let locals = parsed_mapper_locals(&ty);
        let vars = ty
            .free_vars()
            .into_iter()
            .filter(|var| matches!(var, TypeVarValue::Generic(_)) && !locals.contains(var))
            .collect();
        Self { ty, vars, locals }
    }
}

/// Each builtin's scheme, decoded once per process.
static BUILTINS: LazyLock<BTreeMap<SmolStr, Scheme>> = LazyLock::new(|| {
    let file = comment_parser::compiled::decode(BUILTINS_TIXB, BUILTINS_TIX)
        .expect("build.rs encodes builtins.tix with this parser");
    file.declarations
        .into_iter()
        .filter_map(|decl| match decl {
            TixDeclaration::ValDecl { name, ty, .. } => Some((name, Scheme::new(ty))),
            _ => None,
        })
        .collect()
});

impl CheckCtx<'_> {
    /// A fresh instance of the named builtin's type.
    pub(crate) fn synthesize_builtin(&mut self, name: &str) -> TyId {
        match name {
            // Language keywords — resolved as builtins so they bypass `with` scopes.
            "true" | "false" => self.alloc_prim(PrimitiveTy::Bool),
            "null" => self.alloc_prim(PrimitiveTy::Null),
            "builtins" => self.synth_builtins_attrset(),
            // Unknown builtins get a fresh type variable — graceful degradation.
            _ => self.builtins_field(name).unwrap_or_else(|| self.new_var()),
        }
    }

    /// `builtins.<name>`'s type, if `name` is a modeled builtin.
    pub(crate) fn builtins_field(&mut self, name: &str) -> Option<TyId> {
        let scheme = BUILTINS.get(name)?;
        Some(self.instantiate_builtin(scheme))
    }

    fn instantiate_builtin(&mut self, scheme: &Scheme) -> TyId {
        let mut subs = HashMap::default();
        for var in &scheme.vars {
            subs.insert(var.clone(), self.new_var());
        }
        for var in &scheme.locals {
            subs.insert(var.clone(), self.new_mapper_local());
        }
        let st = &mut AliasInternState::default();
        self.intern_parsed_ty(&scheme.ty, &subs, st, &mut HashMap::default())
    }

    /// Synthesize the `builtins` attrset containing all known builtins as fields.
    pub(crate) fn synth_builtins_attrset(&mut self) -> TyId {
        let record = self.synth_builtins_record();
        self.alloc_concrete(Ty::AttrSet(record))
    }

    pub(crate) fn synth_builtins_record(&mut self) -> AttrSetTy<TyId> {
        let fields = BUILTINS
            .iter()
            .map(|(name, scheme)| (name.clone(), self.instantiate_builtin(scheme)))
            .collect();
        // open: true — builtins we don't model yet are still accessible
        // (as fresh vars via dyn_ty).
        let dyn_var = self.new_var();
        AttrSetTy {
            fields,
            dyn_ty: Some(dyn_var),
            open: true,
            extras: Default::default(),
        }
    }
}
