// ==============================================================================
// Type display, with truncation
// ==============================================================================
//
// An `Import` is displayed as the node it points to, in a scope of its own:
// its variables are named apart from the owning type's. `Import`s of one
// slot share a scope.

use rustc_hash::FxHashMap;

use crate::arc_ty::{
    needs_parens_in_intersection_member, needs_parens_in_lambda_param, needs_parens_in_neg,
    needs_parens_in_pred, needs_parens_in_union_member, quote_str_lit, tyvar_name, DisplayConfig,
    OWN_SLOT, PRED_ANON_SUBJECT, UNKNOWN_TYVAR,
};
use crate::arena::{TyRef, TypeArena};
use crate::{OutputTy, PrimitiveTy};

/// An arena being displayed: the root's, or an `Import`'s target's.
#[derive(Clone, Copy)]
struct Scope<'a> {
    arena: &'a TypeArena,
    /// `ROOT_SCOPE`, or the `Import` occurrence's.
    id: u32,
    /// The imported node, for an `Import`'s scope.
    node: TyRef,
}

const ROOT_SCOPE: u32 = 0;

impl<'a> Scope<'a> {
    /// The node `ty` stands for, through `Import`s.
    fn shown(&self, ty: TyRef) -> &'a OutputTy {
        match &self.arena[ty] {
            OutputTy::Import(target, _) => Scope::import(target, 0).shown(target.node),
            node => node,
        }
    }

    fn import(target: &'a crate::SchemeRef, id: u32) -> Self {
        Scope {
            arena: target.arena(),
            id,
            node: target.node,
        }
    }
}

/// One past the largest variable of `ty`'s own.
fn span(arena: &TypeArena, ty: TyRef) -> u32 {
    let vars = arena.local_free_type_vars(ty);
    vars.iter().max().map_or(0, |&max| max.saturating_add(1))
}

/// Names for the variables of `Import` scopes: each scope, at its first
/// displayed variable, takes the range its node's variables span, after
/// the owning type's and earlier scopes'.
#[derive(Default)]
struct Names {
    /// First name past the ranges taken.
    next: Option<u32>,
    scope_count: u32,
    /// Scopes by enclosing scope and slot.
    slots: FxHashMap<(u32, u32), u32>,
    /// Each scope's range: first name and length.
    ranges: FxHashMap<u32, (u32, u32)>,
    /// Names of variables past their scope's range (another `Import` of
    /// the slot reached them).
    vars: FxHashMap<(u32, u32), u32>,
}

pub(crate) struct Writer<'a, 'c> {
    config: &'c DisplayConfig,
    out: String,
    budget_exceeded: bool,
    names: Names,
    root: Scope<'a>,
}

impl<'a, 'c> Writer<'a, 'c> {
    pub(crate) fn render(arena: &'a TypeArena, ty: TyRef, config: &'c DisplayConfig) -> String {
        let root = Scope {
            arena,
            id: ROOT_SCOPE,
            node: ty,
        };
        let mut writer = Writer {
            config,
            out: String::new(),
            budget_exceeded: false,
            names: Names::default(),
            root,
        };
        writer.write(root, ty, 0);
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
    fn var_name(&mut self, scope: Scope, var: u32) -> String {
        if scope.id == ROOT_SCOPE || var == UNKNOWN_TYVAR {
            return tyvar_name(var);
        }
        let root = self.root;
        let next = self
            .names
            .next
            .get_or_insert_with(|| span(root.arena, root.node));
        let (base, len) = *self.names.ranges.entry(scope.id).or_insert_with(|| {
            let len = span(scope.arena, scope.node);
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

    /// The scope of an `Import` in `parent`: shared per slot.
    fn import_scope(&mut self, parent: u32, target: &'a crate::SchemeRef, slot: u32) -> Scope<'a> {
        let names = &mut self.names;
        let fresh = names.scope_count + 1;
        if slot != OWN_SLOT {
            if let Some(&id) = names.slots.get(&(parent, slot)) {
                return Scope::import(target, id);
            }
            names.slots.insert((parent, slot), fresh);
        }
        names.scope_count = fresh;
        Scope::import(target, fresh)
    }

    /// `_`, or the name of the variable `param` is.
    fn pred_subject(&mut self, scope: Scope<'a>, param: TyRef) -> String {
        match &scope.arena[param] {
            OutputTy::TyVar(var) => self.var_name(scope, *var),
            OutputTy::Import(target, slot) => {
                let inner = self.import_scope(scope.id, target, *slot);
                self.pred_subject(inner, target.node)
            }
            _ => PRED_ANON_SUBJECT.to_string(),
        }
    }

    /// `ty`, in parens when `parens` holds for the node it stands for.
    fn write_wrapped(
        &mut self,
        scope: Scope<'a>,
        ty: TyRef,
        depth: usize,
        parens: fn(&OutputTy) -> bool,
    ) {
        if !parens(scope.shown(ty)) {
            self.write(scope, ty, depth);
            return;
        }
        self.push("(");
        self.write(scope, ty, depth);
        self.push(")");
    }

    fn write(&mut self, scope: Scope<'a>, ty: TyRef, depth: usize) {
        if self.budget_exceeded {
            return;
        }
        crate::stack::with_stack(|| self.write_node(scope, ty, depth));
    }

    fn write_node(&mut self, scope: Scope<'a>, ty: TyRef, depth: usize) {
        let arena = scope.arena;
        match &arena[ty] {
            OutputTy::Import(target, slot) => {
                let inner = self.import_scope(scope.id, target, *slot);
                self.write(inner, target.node, depth);
            }
            OutputTy::TyVar(var) => {
                let name = self.var_name(scope, *var);
                self.push(&name);
            }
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
                self.write(scope, *inner, depth + 1);
                self.push("]");
            }
            OutputTy::Lambda { param, body } => {
                if self.at_depth_limit(depth) {
                    self.push("... -> ...");
                    return;
                }
                let (param, body) = (*param, *body);
                self.write_wrapped(scope, param, depth + 1, needs_parens_in_lambda_param);
                self.push(" -> ");

                let OutputTy::Pred(asserted) = arena[body] else {
                    self.write(scope, body, depth + 1);
                    return;
                };
                let subject = self.pred_subject(scope, param);
                self.push(&format!("{subject} is "));
                self.write_wrapped(scope, asserted, depth + 1, needs_parens_in_pred);
            }
            OutputTy::Map { src, mapper, mods } => {
                let keyword = mods.keyword().unwrap_or("Map");
                if self.at_depth_limit(depth) {
                    self.push(&format!("{keyword}(...)"));
                    return;
                }
                self.push(&format!("{keyword}("));
                self.write(scope, *src, depth + 1);
                // `Partial`/`Required` have an implied identity mapper.
                if mods.keyword().is_none() {
                    self.push(", ");
                    self.write(scope, *mapper, depth + 1);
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
                    self.write(scope, arg, depth + 1);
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
                    self.write(scope, v, depth + 1);
                    // A default flows into its field, like an argument.
                    if let Some(default) = attr.shown_default(k) {
                        self.push(" = ");
                        self.write(scope, default, depth + 1);
                    }
                }
                let mut first = attr.fields.is_empty();
                if let Some(dyn_ty) = attr.dyn_ty {
                    if !first {
                        self.push(", ");
                    }
                    first = false;
                    self.push("_: ");
                    self.write(scope, dyn_ty, depth + 1);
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
                self.write_members(scope, members, " | ", depth, |node| {
                    needs_parens_in_union_member(node)
                });
            }
            OutputTy::Intersection(members) => {
                self.write_members(scope, members, " & ", depth, |node| {
                    needs_parens_in_intersection_member(node)
                });
            }
            OutputTy::Neg(inner) => {
                self.push("~");
                self.write_wrapped(scope, *inner, depth, needs_parens_in_neg);
            }
        }
    }

    fn write_members(
        &mut self,
        scope: Scope<'a>,
        members: &[TyRef],
        separator: &str,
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
            self.write_wrapped(scope, m, depth + 1, parens);
        }
    }
}
