// ==============================================================================
// Type display, with truncation
// ==============================================================================
//
// An `Extern` is displayed as the node it points to, in a scope of its own:
// its variables are named apart from the owning type's, except those its
// args substitute, which display as the arg for the occurrence's polarity.
// `Extern`s of one slot share a scope.

use rustc_hash::FxHashMap;

use crate::arc_ty::{
    needs_parens_in_intersection_member, needs_parens_in_lambda_param, needs_parens_in_neg,
    needs_parens_in_pred, needs_parens_in_union_member, quote_str_lit, tyvar_name, DisplayConfig,
    ExternTy, PRED_ANON_SUBJECT, UNKNOWN_TYVAR,
};
use crate::arena::{TyRef, TypeArena};
use crate::{OutputTy, PrimitiveTy};

/// Which side of `<:` an occurrence is on: picks an `Extern` arg.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pol {
    Pos,
    Neg,
}

impl Pol {
    fn flip(self) -> Self {
        match self {
            Pol::Pos => Pol::Neg,
            Pol::Neg => Pol::Pos,
        }
    }
}

/// An arena being displayed, and the `Extern` it is the inside of.
struct Scope<'a, 'p> {
    arena: &'a TypeArena,
    id: u32,
    ext: Option<(&'a ExternTy, &'p Scope<'a, 'p>)>,
}

const ROOT_SCOPE: u32 = 0;

impl<'a, 'p> Scope<'a, 'p> {
    /// The node `ty` stands for, through `Extern`s and substituted vars.
    fn shown(&self, ty: TyRef, pol: Pol) -> &'a OutputTy {
        match &self.arena[ty] {
            OutputTy::Extern(ext) => {
                let inner = Scope {
                    arena: ext.ty.arena(),
                    id: ROOT_SCOPE,
                    ext: Some((ext, self)),
                };
                inner.shown(ext.ty.node, pol)
            }
            OutputTy::TyVar(var) => match self.arg(*var, pol) {
                Some((parent, arg)) => parent.shown(arg, pol),
                None => &self.arena[ty],
            },
            node => node,
        }
    }

    /// The arg substituted for `var`, in the scope around this one.
    fn arg(&self, var: u32, pol: Pol) -> Option<(&'p Scope<'a, 'p>, TyRef)> {
        let (ext, parent) = self.ext?;
        let arg = ext.arg(var)?;
        let ty = match pol {
            Pol::Pos => arg.pos,
            Pol::Neg => arg.neg,
        };
        Some((parent, ty))
    }
}

/// One past the largest variable of `ty`'s own.
fn span(arena: &TypeArena, ty: TyRef) -> u32 {
    let vars = arena.local_free_type_vars(ty);
    vars.iter().max().map_or(0, |&max| max.saturating_add(1))
}

/// Names for the variables of `Extern` scopes: each scope, at its first
/// displayed variable, takes the range its `Extern`'s variables span, after
/// the owning type's and earlier scopes'.
#[derive(Default)]
struct Names {
    /// First name past the ranges taken.
    next: Option<u32>,
    scopes: FxHashMap<(u32, u32), u32>,
    scope_count: u32,
    /// Each scope's range: first name and length.
    ranges: FxHashMap<u32, (u32, u32)>,
    /// Names of variables past their scope's range (another `Extern` of
    /// the slot reached them).
    vars: FxHashMap<(u32, u32), u32>,
}

pub(crate) struct Writer<'c> {
    config: &'c DisplayConfig,
    out: String,
    budget_exceeded: bool,
    names: Names,
    root: TyRef,
}

impl<'c> Writer<'c> {
    pub(crate) fn render(arena: &TypeArena, ty: TyRef, config: &'c DisplayConfig) -> String {
        let mut writer = Writer {
            config,
            out: String::new(),
            budget_exceeded: false,
            names: Names::default(),
            root: ty,
        };
        let scope = Scope {
            arena,
            id: ROOT_SCOPE,
            ext: None,
        };
        writer.write(&scope, ty, Pol::Pos, 0);
        writer.out
    }

    fn at_depth_limit(&self, depth: usize) -> bool {
        self.config.max_depth > 0 && depth >= self.config.max_depth
    }

    fn push(&mut self, s: &str) {
        if self.budget_exceeded {
            return;
        }
        let max = self.config.max_chars;
        if max > 0 && self.out.len() + s.len() > max {
            // Floor the byte budget to a char boundary — slicing mid-codepoint
            // panics.
            let mut remaining = max.saturating_sub(self.out.len());
            while remaining > 0 && !s.is_char_boundary(remaining) {
                remaining -= 1;
            }
            self.out.push_str(&s[..remaining]);
            self.out.push_str("...");
            self.budget_exceeded = true;
            return;
        }
        self.out.push_str(s);
    }

    /// The name of `var` in `scope`.
    fn var_name(&mut self, scope: &Scope, var: u32) -> String {
        let Some((ext, _)) = scope.ext else {
            return tyvar_name(var);
        };
        if var == UNKNOWN_TYVAR {
            return tyvar_name(var);
        }

        let root_arena = root_arena(scope);
        let root = self.root;
        let next = self
            .names
            .next
            .get_or_insert_with(|| span(root_arena, root));
        let (base, len) = *self.names.ranges.entry(scope.id).or_insert_with(|| {
            let len = span(ext.ty.arena(), ext.ty.node);
            let base = *next;
            *next = next.saturating_add(len);
            (base, len)
        });
        if var < len {
            return tyvar_name(base.saturating_add(var));
        }
        let name = *self.names.vars.entry((scope.id, var)).or_insert_with(|| {
            let name = *next;
            *next = next.saturating_add(1);
            name
        });
        tyvar_name(name)
    }

    /// The naming scope of an `Extern` inside `parent`: shared per slot.
    fn scope_id(&mut self, parent: u32, ext: &ExternTy) -> u32 {
        let names = &mut self.names;
        let mut fresh = || {
            names.scope_count += 1;
            names.scope_count
        };
        if ext.slot == ExternTy::OWN_SLOT {
            return fresh();
        }
        if let Some(&id) = names.scopes.get(&(parent, ext.slot)) {
            return id;
        }
        let id = fresh();
        names.scopes.insert((parent, ext.slot), id);
        id
    }

    /// `_`, or the name of the variable `param` is.
    fn pred_subject(&mut self, scope: &Scope, param: TyRef, pol: Pol) -> String {
        match &scope.arena[param] {
            OutputTy::TyVar(var) => match scope.arg(*var, pol) {
                Some((parent, arg)) => self.pred_subject(parent, arg, pol),
                None => self.var_name(scope, *var),
            },
            OutputTy::Extern(ext) => {
                let id = self.scope_id(scope.id, ext);
                let inner = Scope {
                    arena: ext.ty.arena(),
                    id,
                    ext: Some((ext, scope)),
                };
                self.pred_subject(&inner, ext.ty.node, pol)
            }
            _ => PRED_ANON_SUBJECT.to_string(),
        }
    }

    /// `ty`, in parens when `parens` holds for the node it stands for.
    fn write_wrapped(
        &mut self,
        scope: &Scope,
        ty: TyRef,
        pol: Pol,
        depth: usize,
        parens: fn(&OutputTy) -> bool,
    ) {
        if !parens(scope.shown(ty, pol)) {
            self.write(scope, ty, pol, depth);
            return;
        }
        self.push("(");
        self.write(scope, ty, pol, depth);
        self.push(")");
    }

    fn write(&mut self, scope: &Scope, ty: TyRef, pol: Pol, depth: usize) {
        if self.budget_exceeded {
            return;
        }
        crate::stack::with_stack(|| self.write_node(scope, ty, pol, depth));
    }

    fn write_node(&mut self, scope: &Scope, ty: TyRef, pol: Pol, depth: usize) {
        let arena = scope.arena;
        match &arena[ty] {
            OutputTy::Extern(ext) => {
                let id = self.scope_id(scope.id, ext);
                let inner = Scope {
                    arena: ext.ty.arena(),
                    id,
                    ext: Some((ext, scope)),
                };
                self.write(&inner, ext.ty.node, pol, depth);
            }
            OutputTy::TyVar(var) => match scope.arg(*var, pol) {
                Some((parent, arg)) => self.write(parent, arg, pol, depth),
                None => {
                    let name = self.var_name(scope, *var);
                    self.push(&name);
                }
            },
            OutputTy::Primitive(p) => self.push(&p.to_string()),
            OutputTy::StrLit(text) => self.push(&quote_str_lit(text)),
            OutputTy::Rec(name) => self.push(name),
            OutputTy::Bottom => self.push("never"),
            OutputTy::Top => self.push("any"),
            OutputTy::Named(name, _) => self.push(name),
            // Outside a lambda body a predicate is just a bool.
            OutputTy::Pred(_) => self.push(&PrimitiveTy::Bool.to_string()),
            OutputTy::List(inner) => {
                if self.at_depth_limit(depth) {
                    self.push("[...]");
                    return;
                }
                self.push("[");
                self.write(scope, *inner, pol, depth + 1);
                self.push("]");
            }
            OutputTy::Lambda { param, body } => {
                if self.at_depth_limit(depth) {
                    self.push("... -> ...");
                    return;
                }
                let (param, body) = (*param, *body);
                self.write_wrapped(
                    scope,
                    param,
                    pol.flip(),
                    depth + 1,
                    needs_parens_in_lambda_param,
                );
                self.push(" -> ");

                let OutputTy::Pred(asserted) = arena[body] else {
                    self.write(scope, body, pol, depth + 1);
                    return;
                };
                let subject = self.pred_subject(scope, param, pol.flip());
                self.push(&format!("{subject} is "));
                self.write_wrapped(scope, asserted, pol, depth + 1, needs_parens_in_pred);
            }
            OutputTy::Map { src, mapper, mods } => {
                let keyword = mods.keyword().unwrap_or("Map");
                if self.at_depth_limit(depth) {
                    self.push(&format!("{keyword}(...)"));
                    return;
                }
                self.push(&format!("{keyword}("));
                self.write(scope, *src, pol, depth + 1);
                // `Partial`/`Required` have an implied identity mapper.
                if mods.keyword().is_none() {
                    self.push(", ");
                    self.write(scope, *mapper, pol, depth + 1);
                }
                self.push(")");
            }
            OutputTy::KeyOp(op) => {
                let keyword = op.keyword();
                if self.at_depth_limit(depth) {
                    self.push(&format!("{keyword}(...)"));
                    return;
                }
                self.push(&format!("{keyword}("));
                for (i, &arg) in op.args().enumerate() {
                    if i > 0 {
                        self.push(", ");
                    }
                    self.write(scope, arg, pol, depth + 1);
                }
                if let Some(keys) = op.key_set() {
                    self.push(&format!(", {}", crate::display_key_set(keys)));
                }
                self.push(")");
            }
            OutputTy::AttrSet(attr) => {
                let extra = attr.dyn_ty.is_some() as usize + attr.open as usize;
                if self.at_depth_limit(depth) {
                    let total = attr.fields.len() + extra;
                    self.push(&format!("{{ ... {total} fields ... }}"));
                    return;
                }
                self.push("{ ");
                let max_fields = self.config.max_fields;
                for (count, (k, &v)) in attr.fields.iter().enumerate() {
                    if self.budget_exceeded {
                        return;
                    }
                    if max_fields > 0 && count >= max_fields {
                        let remaining = attr.fields.len() - count + extra;
                        self.push(&format!("... ({remaining} more)"));
                        self.push(" }");
                        return;
                    }
                    if count > 0 {
                        self.push(", ");
                    }
                    let opt = if attr.is_optional(k) { "?" } else { "" };
                    self.push(&format!("{k}{opt}: "));
                    self.write(scope, v, pol, depth + 1);
                    // A default flows into its field, like an argument.
                    if let Some(default) = attr.shown_default(k) {
                        self.push(" = ");
                        self.write(scope, default, pol.flip(), depth + 1);
                    }
                }
                let mut first = attr.fields.is_empty();
                if let Some(dyn_ty) = attr.dyn_ty {
                    if !first {
                        self.push(", ");
                    }
                    first = false;
                    self.push("_: ");
                    self.write(scope, dyn_ty, pol, depth + 1);
                }
                if attr.open {
                    if !first {
                        self.push(", ");
                    }
                    self.push("...");
                }
                self.push(" }");
            }
            OutputTy::Union(members) => {
                self.write_members(scope, members, " | ", pol, depth, |node| {
                    needs_parens_in_union_member(node)
                });
            }
            OutputTy::Intersection(members) => {
                self.write_members(scope, members, " & ", pol, depth, |node| {
                    needs_parens_in_intersection_member(node)
                });
            }
            OutputTy::Neg(inner) => {
                self.push("~");
                self.write_wrapped(scope, *inner, pol.flip(), depth, needs_parens_in_neg);
            }
        }
    }

    fn write_members(
        &mut self,
        scope: &Scope,
        members: &[TyRef],
        separator: &str,
        pol: Pol,
        depth: usize,
        parens: fn(&OutputTy) -> bool,
    ) {
        if self.at_depth_limit(depth) {
            self.push("...");
            return;
        }
        let max_members = self.config.max_members;
        for (i, &m) in members.iter().enumerate() {
            if self.budget_exceeded {
                return;
            }
            if max_members > 0 && i >= max_members {
                let remaining = members.len() - i;
                self.push(&format!("{separator}... ({remaining} more)"));
                return;
            }
            if i > 0 {
                self.push(separator);
            }
            self.write_wrapped(scope, m, pol, depth + 1, parens);
        }
    }
}

/// The arena of the outermost scope.
fn root_arena<'a>(scope: &Scope<'a, '_>) -> &'a TypeArena {
    match scope.ext {
        Some((_, parent)) => root_arena(parent),
        None => scope.arena,
    }
}
