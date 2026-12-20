use std::collections::BTreeMap;

use la_arena::Arena;
use rnix::ast::{self, AstToken, HasEntry};
use rowan::ast::AstNode;
use smol_str::SmolStr;

use super::{
    ast_utils::{get_str_literal, name_kind_of_set, name_of_ident, AttrKind},
    AstPtr, Attrpath, BindingValue, Bindings, Expr, ExprId, InterpolPart, Literal, LowerDiagnostic,
    Module, ModuleSourceMap, Name, NameId, NameKind,
};
use crate::{
    cancel::Poller,
    comment::{DocCommentCtx, NodeDocs},
    imports::{self, AnnotationAnchor, ImportSite},
    ModuleAnnotations, ModuleTypeDecMap, Pat,
};

struct LowerCtx<'p> {
    poller: &'p mut Poller,
    exprs: Arena<Expr>,
    names: Arena<Name>,
    source_map: ModuleSourceMap,
    doc_comments: DocCommentCtx,
    type_dec_map: ModuleTypeDecMap, // should this just be a part of the source map?
    annotations: ModuleAnnotations,
    /// Annotation type imports, from the docs of lowered nodes.
    type_imports: Vec<ImportSite>,
    diagnostics: Vec<LowerDiagnostic>,
}

/// Ticks `poller` per expression; once it fired, the rest lowers to
/// `Missing`.
pub fn lower(
    root: rnix::Root,
    doc_comments: DocCommentCtx,
    poller: &mut Poller,
) -> (Module, ModuleSourceMap) {
    let mut ctx = LowerCtx {
        poller,
        exprs: Arena::new(),
        names: Arena::new(),
        source_map: ModuleSourceMap::default(),
        type_dec_map: ModuleTypeDecMap::default(),
        annotations: ModuleAnnotations::default(),
        type_imports: Vec::new(),
        doc_comments,
        diagnostics: Vec::new(),
    };

    let entry = ctx.lower_expr_opt(root.expr());

    let mut diagnostics = std::mem::take(&mut ctx.doc_comments.diagnostics);
    diagnostics.append(&mut ctx.diagnostics);
    ctx.annotations.aliases = std::mem::take(&mut ctx.doc_comments.aliases);

    let mut imports = imports::value_imports(&ctx.exprs);
    for (_, alias) in &ctx.annotations.aliases {
        imports::type_imports(alias, AnnotationAnchor::File, &mut imports);
    }
    imports.append(&mut ctx.type_imports);

    let module = Module {
        exprs: ctx.exprs,
        names: ctx.names,
        entry_expr: entry,
        type_dec_map: ctx.type_dec_map,
        annotations: ctx.annotations,
        imports,
        lower_diagnostics: diagnostics,
        nocheck: false,
        generated: false,
        ignore_lines: Default::default(),
    };
    (module, ctx.source_map)
}

impl LowerCtx<'_> {
    fn alloc_expr(&mut self, expr: Expr, ptr: AstPtr) -> ExprId {
        let id = self.exprs.alloc(expr);
        self.source_map.insert_expr(id, ptr);
        if let Some(docs) = self.doc_comments.get_docs(&ptr) {
            if let Some(context) = docs.context() {
                self.annotations.contexts.insert(id, context.clone());
            }
            docs.type_imports(AnnotationAnchor::Expr(id), &mut self.type_imports);
            self.type_dec_map.insert_expr(id, docs.texts.clone());
        }
        id
    }

    fn alloc_name(
        &mut self,
        text: SmolStr,
        kind: NameKind,
        ptr: AstPtr,
        doc_comments: Option<NodeDocs>,
    ) -> NameId {
        let declared = doc_comments
            .as_ref()
            .and_then(|docs| docs.decl_for(&text))
            .cloned();
        let id = self.names.alloc(Name { text, kind });
        if let Some(ty) = declared {
            self.annotations.names.insert(id, ty);
        }

        self.source_map.insert_name(id, ptr);
        if let Some(docs) = doc_comments {
            docs.type_imports(AnnotationAnchor::Name(id), &mut self.type_imports);
            self.type_dec_map.insert_name(id, docs.texts);
        }
        id
    }

    fn lower_expr_opt(&mut self, expr: Option<ast::Expr>) -> ExprId {
        if let Some(expr) = expr {
            return self.lower_expr(expr);
        }
        // Synthetic syntax has no corresponding text.
        self.exprs.alloc(Expr::Missing)
    }

    fn lower_expr(&mut self, rnix_expr: ast::Expr) -> ExprId {
        if self.poller.tick() {
            return self.exprs.alloc(Expr::Missing);
        }
        crate::stack::with_stack(|| self.lower_expr_inner(rnix_expr))
    }

    fn lower_expr_inner(&mut self, rnix_expr: ast::Expr) -> ExprId {
        let ptr = AstPtr::new(rnix_expr.syntax());

        let expr: Expr = match &rnix_expr {
            ast::Expr::Apply(apply) => {
                let fun = self.lower_expr_opt(apply.lambda());
                let arg = self.lower_expr_opt(apply.argument());
                Expr::Apply { fun, arg }
            }
            ast::Expr::IfElse(if_else) => {
                let cond = self.lower_expr_opt(if_else.condition());
                let then_body = self.lower_expr_opt(if_else.body());
                let else_body = self.lower_expr_opt(if_else.else_body());

                Expr::IfThenElse {
                    cond,
                    then_body,
                    else_body,
                }
            }
            ast::Expr::Select(select) => {
                let set = self.lower_expr_opt(select.expr());
                let attrpath = self.lower_attrpath_opt(select.attrpath());
                let default_expr = select.default_expr().map(|e| self.lower_expr(e));

                Expr::Select {
                    set,
                    attrpath,
                    default_expr,
                }
            }
            ast::Expr::With(with) => {
                let env = self.lower_expr_opt(with.namespace());
                let body = self.lower_expr_opt(with.body());
                Expr::With { env, body }
            }
            ast::Expr::HasAttr(has_attr) => {
                let set = self.lower_expr_opt(has_attr.expr());
                let attrpath = self.lower_attrpath_opt(has_attr.attrpath());

                Expr::HasAttr { set, attrpath }
            }
            ast::Expr::Str(s) => return self.lower_string(s),
            ast::Expr::Path(path) => return self.lower_path(path),
            ast::Expr::Literal(literal) => {
                let lit = match literal.kind() {
                    ast::LiteralKind::Float(float) => match float.value() {
                        Ok(val) => Literal::Float(ordered_float::OrderedFloat(val)),
                        Err(_) => return self.exprs.alloc(Expr::Missing),
                    },
                    ast::LiteralKind::Integer(integer) => match integer.value() {
                        Ok(val) => Literal::Integer(val),
                        Err(_) => return self.exprs.alloc(Expr::Missing),
                    },
                    ast::LiteralKind::Uri(_uri) => Literal::Uri,
                };

                Expr::Literal(lit)
            }
            ast::Expr::Lambda(lambda) => return self.lower_lambda(lambda, ptr),
            ast::Expr::LetIn(let_in) => {
                let bindings = MergingSet::desugar(self, NameKind::LetIn, let_in).finish(self);
                let body = self.lower_expr_opt(let_in.body());
                Expr::LetIn { bindings, body }
            }
            ast::Expr::List(list) => {
                let elems = list.items().map(|elem| self.lower_expr(elem));

                Expr::List(elems.collect())
            }
            ast::Expr::BinOp(bin_op) => {
                let lhs = self.lower_expr_opt(bin_op.lhs());

                let op = match bin_op.operator() {
                    Some(op) => op.into(),
                    None => return self.exprs.alloc(Expr::Missing),
                };

                let rhs = self.lower_expr_opt(bin_op.rhs());

                Expr::BinOp { lhs, rhs, op }
            }
            ast::Expr::Paren(paren) => return self.lower_expr_opt(paren.expr()),
            ast::Expr::AttrSet(attr_set) => {
                let bindings =
                    MergingSet::desugar(self, name_kind_of_set(attr_set), attr_set).finish(self);

                Expr::AttrSet {
                    is_rec: attr_set.rec_token().is_some(),
                    bindings,
                }
            }
            ast::Expr::UnaryOp(unary_op) => {
                let op = match unary_op.operator() {
                    Some(op) => op,
                    None => return self.exprs.alloc(Expr::Missing),
                };

                let expr = self.lower_expr_opt(unary_op.expr());

                Expr::UnaryOp { op, expr }
            }
            ast::Expr::Ident(ident) => match name_of_ident(ident) {
                Some(name) => Expr::Reference(name),
                None => Expr::Missing,
            },
            ast::Expr::Assert(assert) => {
                let cond = self.lower_expr_opt(assert.condition());
                let body = self.lower_expr_opt(assert.body());

                Expr::Assert { cond, body }
            }
            ast::Expr::Error(_error) => Expr::Missing,
            ast::Expr::Root(root) => {
                return self.lower_expr_opt(root.expr());
            }
            // `let { body = ...; }` is deprecated Nix syntax. Treat as missing
            // rather than crashing the tool.
            ast::Expr::LegacyLet(_legacy_let) => Expr::Missing,
        };

        self.alloc_expr(expr, ptr)
    }

    fn lower_attrpath_opt(&mut self, attrpath: Option<ast::Attrpath>) -> Attrpath {
        attrpath
            .into_iter()
            .flat_map(|attrpath| attrpath.attrs())
            .map(|attr| match attr {
                ast::Attr::Dynamic(d) => self.lower_expr_opt(d.expr()),
                ast::Attr::Ident(ident) => {
                    let ptr = AstPtr::new(ident.syntax());
                    match name_of_ident(&ident) {
                        Some(name) => self.alloc_expr(Expr::Literal(Literal::String(name)), ptr),
                        None => self.exprs.alloc(Expr::Missing),
                    }
                }
                ast::Attr::Str(s) => self.lower_string(&s),
            })
            .collect()
    }

    fn lower_string(&mut self, s: &rnix::ast::Str) -> ExprId {
        let ptr = AstPtr::new(s.syntax());

        let expr = if let Some(lit) = get_str_literal(s) {
            Expr::Literal(Literal::String(lit.into()))
        } else {
            let parts = s.normalized_parts();
            Expr::StringInterpolation(self.lower_string_interpolation(parts))
        };
        self.alloc_expr(expr, ptr)
    }

    fn lower_string_interpolation(
        &mut self,
        parts: Vec<rnix::ast::InterpolPart<String>>,
    ) -> Box<[InterpolPart<SmolStr>]> {
        parts
            .into_iter()
            .map(|p| match p {
                ast::InterpolPart::Literal(lit) => InterpolPart::Literal(lit.into()),
                ast::InterpolPart::Interpolation(interpol) => {
                    InterpolPart::Interpol(self.lower_expr_opt(interpol.expr()))
                }
            })
            .collect()
    }

    fn lower_path(&mut self, path: &ast::Path) -> ExprId {
        let ptr = AstPtr::new(path.syntax());

        // Check if the path has any interpolation parts. rnix's Path::parts()
        // returns InterpolPart<PathContent> where literal segments are PathContent
        // tokens (via .syntax().text() → &str) and interpolations are Interpol nodes.
        let has_interpolation = path
            .parts()
            .any(|p| matches!(p, ast::InterpolPart::Interpolation(_)));

        if !has_interpolation {
            let expr = Expr::Literal(Literal::Path(path.syntax().to_string()));
            return self.alloc_expr(expr, ptr);
        }

        // Lower each part: literal path segments become Literal, interpolations
        // get their sub-expressions lowered so they participate in type checking.
        let parts: Box<[InterpolPart<SmolStr>]> = path
            .parts()
            .map(|p| match p {
                ast::InterpolPart::Literal(content) => {
                    InterpolPart::Literal(content.syntax().text().into())
                }
                ast::InterpolPart::Interpolation(interpol) => {
                    InterpolPart::Interpol(self.lower_expr_opt(interpol.expr()))
                }
            })
            .collect();

        self.alloc_expr(Expr::PathInterpolation(parts), ptr)
    }

    fn lower_lambda(&mut self, lam: &ast::Lambda, ptr: AstPtr) -> ExprId {
        // let mut param_locs = HashMap::new();
        let lower_name = |this: &mut Self, node: ast::Ident, kind: NameKind| -> NameId {
            let ptr = AstPtr::new(node.syntax());
            let text = name_of_ident(&node).unwrap_or_default();
            this.alloc_name(text, kind, ptr, None) // TODO: doc comments?
        };

        let (param, pat) = lam.param().map_or((None, None), |param| match param {
            ast::Param::IdentParam(ident_param) => {
                let param = ident_param
                    .ident()
                    .map(|i| lower_name(self, i, NameKind::Param));
                (param, None)
            }
            ast::Param::Pattern(pattern) => {
                let param = pattern
                    .pat_bind()
                    .and_then(|ident_param| ident_param.ident())
                    .map(|i| lower_name(self, i, NameKind::Param));

                let fields = pattern
                    .pat_entries()
                    .map(|entry| {
                        let docs = self
                            .doc_comments
                            .get_docs_for_syntax(entry.syntax())
                            .cloned();
                        let name = entry.ident().map(|i| {
                            let ptr = AstPtr::new(i.syntax());
                            let text = name_of_ident(&i).unwrap_or_default();
                            self.alloc_name(text, NameKind::PatField, ptr, docs)
                        });
                        let default_expr = entry.default().map(|e| self.lower_expr(e));

                        (name, default_expr)
                    })
                    .collect();

                let pat = Pat {
                    fields,
                    ellipsis: pattern.ellipsis_token().is_some(),
                };

                (param, Some(pat))
            }
        });
        let body = self.lower_expr_opt(lam.body());
        self.alloc_expr(Expr::Lambda { param, pat, body }, ptr)
    }
}

#[derive(Debug)]
#[allow(dead_code)]
struct MergingSet {
    ptr: AstPtr,
    name_kind: NameKind,
    statics: BTreeMap<SmolStr, MergingEntry>,
    inherit_froms: Vec<ExprId>,
    dynamics: Vec<(ExprId, ExprId)>,
}

#[derive(Debug)]
struct MergingEntry {
    /// The key of this entry.
    /// Used for tracking source map.
    name: NameId,
    /// The RHS if it is implicit or explicit set.
    /// We stores both `set` and `value` components to prevent information loss
    /// when handling duplicated keys.
    set: Option<MergingSet>,
    /// The RHS if it is not merge-able.
    /// The source location is for error reporting.
    value: Option<(AstPtr, BindingValue)>,
}

#[derive(Debug, Clone)]
pub enum BindingValueKind {
    Expr(Option<ast::Expr>),
}

impl MergingSet {
    fn new(name_kind: NameKind, ptr: AstPtr) -> Self {
        Self {
            ptr,
            name_kind,
            statics: BTreeMap::new(),
            inherit_froms: Vec::new(),
            dynamics: Vec::new(),
        }
    }

    fn desugar(ctx: &mut LowerCtx, name_kind: NameKind, node: &impl HasEntry) -> Self {
        let ptr = AstPtr::new(node.syntax());
        let mut this = Self::new(name_kind, ptr);
        this.merge_bindings(ctx, node);
        this
    }

    fn merge_bindings(&mut self, ctx: &mut LowerCtx, node: &impl HasEntry) {
        for entry in node.entries() {
            match entry {
                ast::Entry::AttrpathValue(apv) => self.merge_attrpath_val(ctx, apv),
                ast::Entry::Inherit(inherit) => self.merge_inherit(ctx, inherit),
            }
        }
    }

    fn merge_attrpath_val(&mut self, ctx: &mut LowerCtx, apv: rnix::ast::AttrpathValue) {
        let doc_comments = ctx.doc_comments.get_docs_for_syntax(apv.syntax()).cloned();

        let value = BindingValueKind::Expr(apv.value());

        let attr_path = if let Some(apv) = apv.attrpath() {
            apv
        } else {
            return self.push_dynamic(ctx, None, value);
        };

        let attrs: Vec<ast::Attr> = attr_path.attrs().collect();

        if attrs.is_empty() {
            return self.push_dynamic(ctx, None, value);
        }

        self.merge_nested_attr_value(ctx, &attrs, value, doc_comments);
    }

    /// Recursively walk a multi-segment attribute path like `a.b.c = val`,
    /// creating implicit nested attrsets for intermediate segments.
    fn merge_nested_attr_value(
        &mut self,
        ctx: &mut LowerCtx,
        attrs: &[ast::Attr],
        value: BindingValueKind,
        doc_comments: Option<NodeDocs>,
    ) {
        let (first, rest) = attrs.split_first().expect("attrs must be non-empty");

        // Base case: single attribute — use the normal merge path.
        if rest.is_empty() {
            return self.merge_attr_value(ctx, first.clone(), value, doc_comments);
        }

        // Intermediate segment: create or reuse an implicit nested set.
        let attr_ptr = AstPtr::new(first.syntax());
        match AttrKind::of(first.clone()) {
            AttrKind::Static(key) => {
                let key = key.unwrap_or_default();
                let nested = self.get_or_create_nested_static(ctx, key, attr_ptr);
                nested.merge_nested_attr_value(ctx, rest, value, doc_comments);
            }
            AttrKind::Dynamic(key_expr) => {
                // Dynamic intermediate key: `${expr}.b.c = val` becomes a dynamic
                // entry whose value is the nested attrset `{ b.c = val; }`.
                let mut nested = MergingSet::new(NameKind::PlainAttrset, attr_ptr);
                nested.merge_nested_attr_value(ctx, rest, value, doc_comments);
                let nested_expr = nested.finish_expr(ctx);
                let key_expr = ctx.lower_expr_opt(key_expr);
                self.dynamics.push((key_expr, nested_expr));
            }
        }
    }

    /// Look up or create an implicit nested `MergingSet` for a static key.
    fn get_or_create_nested_static(
        &mut self,
        ctx: &mut LowerCtx,
        key: SmolStr,
        attr_ptr: AstPtr,
    ) -> &mut MergingSet {
        let name_kind = self.name_kind;
        let entry = self
            .statics
            .entry(key.clone())
            .or_insert_with(|| MergingEntry {
                name: ctx.alloc_name(key, name_kind, attr_ptr, None),
                set: Some(MergingSet::new(NameKind::PlainAttrset, attr_ptr)),
                value: None,
            });

        // If the entry exists but has no nested set yet, create one.
        if entry.set.is_none() {
            entry.set = Some(MergingSet::new(NameKind::PlainAttrset, attr_ptr));
        }

        entry.set.as_mut().unwrap()
    }

    fn merge_inherit(&mut self, ctx: &mut LowerCtx, inherit: ast::Inherit) {
        let from_expr = inherit.from().map(|e| {
            let expr = ctx.lower_expr_opt(e.expr());
            // let idx = self.inherit_froms.len();
            self.inherit_froms.push(expr);
            expr
        });

        if inherit.attrs().next().is_none() {
            // `inherit (expr);` with no attrs is valid but useless Nix syntax.
            return;
        }

        for attr in inherit.attrs() {
            let attr_ptr = AstPtr::new(attr.syntax());
            let key = match AttrKind::of(attr) {
                AttrKind::Static(key) => key.unwrap_or_default(),
                // `inherit ${expr}` or `inherit (expr) ${expr}` is invalid.
                AttrKind::Dynamic(expr) => {
                    // ctx.diagnostic(Diagnostic::new(
                    //     attr_ptr.text_range(),
                    //     DiagnosticKind::InvalidDynamic,
                    // ));
                    self.push_dynamic(ctx, None, BindingValueKind::Expr(expr));
                    continue;
                }
            };

            let value = match from_expr {
                Some(set_expr) => {
                    // let inherit
                    let attrpath =
                        [ctx.alloc_expr(Expr::Literal(Literal::String(key.clone())), attr_ptr)]
                            .into();
                    let select_expr = ctx.alloc_expr(
                        Expr::Select {
                            set: set_expr,
                            attrpath,
                            default_expr: None,
                        },
                        attr_ptr,
                    );

                    BindingValue::InheritFrom(select_expr)
                }
                None => {
                    let ref_expr = ctx.alloc_expr(Expr::Reference(key.clone()), attr_ptr);
                    BindingValue::Inherit(ref_expr)
                }
            };
            // TODO: track doc_comments here
            self.merge_static_value(ctx, key, attr_ptr, value, None);
        }
    }

    fn merge_static_value(
        &mut self,
        ctx: &mut LowerCtx,
        key: SmolStr,
        attr_ptr: AstPtr,
        value: BindingValue,
        doc_comments: Option<NodeDocs>,
    ) {
        use std::collections::btree_map::Entry;
        match self.statics.entry(key.clone()) {
            Entry::Occupied(mut ent) => {
                // The same key appears twice in this attrset/let-block. Nix allows
                // this (second value wins), but it is almost always a mistake.
                let first_ptr = ctx
                    .source_map
                    .name_map_rev
                    .get(ent.get().name)
                    .copied()
                    .unwrap_or(attr_ptr);
                ctx.diagnostics.push(LowerDiagnostic::DuplicateKey {
                    key: key.clone(),
                    first: first_ptr,
                    second: attr_ptr,
                });
                ent.get_mut().value = Some((attr_ptr, value));
            }
            Entry::Vacant(ent) => {
                ent.insert(MergingEntry {
                    name: ctx.alloc_name(key, self.name_kind, attr_ptr, doc_comments),
                    set: None,
                    value: Some((attr_ptr, value)),
                });
            }
        }
    }

    fn merge_attr_value(
        &mut self,
        ctx: &mut LowerCtx,
        attr: ast::Attr,
        value: BindingValueKind,
        doc_comments: Option<NodeDocs>,
    ) {
        let attr_ptr = AstPtr::new(attr.syntax());

        match AttrKind::of(attr) {
            AttrKind::Static(key) => {
                let key = key.unwrap_or_default();
                let BindingValueKind::Expr(e) = value;

                // An explicit attrset (`a = { c = 2; }`) merges with other
                // definitions of `a`: into an existing nested set, or as a
                // new one that later `a.b = 1` paths merge into, as in Nix.
                if let Some(ast::Expr::AttrSet(attr_set)) = &e {
                    match self.statics.get_mut(&key) {
                        Some(MergingEntry {
                            set: Some(nested), ..
                        }) => {
                            nested.merge_bindings(ctx, attr_set);
                            return;
                        }
                        Some(_) => {}
                        None => {
                            let set =
                                MergingSet::desugar(ctx, name_kind_of_set(attr_set), attr_set);
                            let name =
                                ctx.alloc_name(key.clone(), self.name_kind, attr_ptr, doc_comments);
                            let entry = MergingEntry {
                                name,
                                set: Some(set),
                                value: None,
                            };
                            self.statics.insert(key, entry);
                            return;
                        }
                    }
                }

                let e = ctx.lower_expr_opt(e);
                self.merge_static_value(ctx, key, attr_ptr, BindingValue::Expr(e), doc_comments);
            }
            AttrKind::Dynamic(key_expr) => {
                self.push_dynamic(ctx, key_expr, value);
            }
        }
    }

    fn push_dynamic(
        &mut self,
        ctx: &mut LowerCtx,
        key_expr: Option<ast::Expr>,
        value: BindingValueKind,
    ) {
        let key_expr = ctx.lower_expr_opt(key_expr);
        let BindingValueKind::Expr(e) = value;
        let value_expr = ctx.lower_expr_opt(e);
        self.dynamics.push((key_expr, value_expr));
    }

    fn finish(self, ctx: &mut LowerCtx) -> Bindings {
        Bindings {
            // BTreeMap iteration is sorted by key (SmolStr), giving deterministic
            // binding order regardless of insertion order.
            statics: self
                .statics
                .into_values()
                .map(|entry| {
                    let value = match (entry.set, entry.value) {
                        // Implicit nested set (possibly merged with explicit bindings).
                        (Some(set), _) => {
                            // TODO: if both set and value are present, emit a diagnostic
                            // about conflicting definitions. For now the set wins.
                            BindingValue::Expr(set.finish_expr(ctx))
                        }
                        // Plain value, no nested set.
                        (None, Some((_ptr, val))) => val,
                        // Should not happen: an entry with neither set nor value.
                        (None, None) => BindingValue::Expr(ctx.exprs.alloc(Expr::Missing)),
                    };
                    (entry.name, value)
                })
                .collect(),
            inherit_froms: self.inherit_froms.into(),
            dynamics: self.dynamics.into(),
        }
    }

    /// Convert this `MergingSet` into a single `ExprId` representing an attrset.
    /// Used for implicit nested attrsets created by multi-segment attribute paths.
    fn finish_expr(self, ctx: &mut LowerCtx) -> ExprId {
        let ptr = self.ptr;
        let name_kind = self.name_kind;
        let bindings = self.finish(ctx);
        let expr = Expr::AttrSet {
            is_rec: name_kind == NameKind::RecAttrset,
            bindings,
        };
        ctx.alloc_expr(expr, ptr)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: parse Nix source and lower to Module.
    fn lower_src(src: &str) -> Module {
        let parse = rnix::Root::parse(src);
        let root = parse.tree();
        let mut poller = Poller::default();
        let doc_comments = crate::comment::gather_doc_comments(&root, &mut poller);
        let (module, _source_map) = lower(root, doc_comments, &mut poller);
        module
    }

    #[test]
    fn integer_overflow_produces_missing() {
        // 99999999999999999999 overflows i64; should lower to Expr::Missing
        // instead of panicking.
        let module = lower_src("99999999999999999999");
        let entry = &module.exprs[module.entry_expr];
        assert!(
            matches!(entry, Expr::Missing),
            "expected Expr::Missing for overflowed integer, got {entry:?}"
        );
    }

    #[test]
    fn bindings_order_is_deterministic() {
        // Lower the same source multiple times. Because HashMap iteration is
        // non-deterministic, without sorting the statics the resulting Modules
        // could differ. With sorting they must be identical.
        let src = "{ z = 1; a = 2; m = 3; b = 4; y = 5; }";
        let modules: Vec<_> = (0..20).map(|_| lower_src(src)).collect();
        for (i, m) in modules.iter().enumerate().skip(1) {
            assert_eq!(
                modules[0], *m,
                "Module {i} differs from Module 0 — non-deterministic binding order"
            );
        }
    }

    #[test]
    fn valid_integer_lowered() {
        // Sanity check: valid integers still work.
        let module = lower_src("42");
        let entry = &module.exprs[module.entry_expr];
        assert!(
            matches!(entry, Expr::Literal(Literal::Integer(42))),
            "expected Literal::Integer(42), got {entry:?}"
        );
    }

    #[test]
    fn path_without_interpolation_is_literal() {
        let module = lower_src("./some/path.nix");
        let entry = &module.exprs[module.entry_expr];
        assert!(
            matches!(entry, Expr::Literal(Literal::Path(_))),
            "plain path should lower to Literal::Path, got {entry:?}"
        );
    }

    #[test]
    fn path_with_interpolation_is_path_interpolation() {
        // Regression: path interpolation `./dir/${name}/file` should produce
        // Expr::PathInterpolation so sub-expressions get type-checked.
        // See code review issue #3.
        let module = lower_src(r#"let name = "foo"; in ./dir/${name}/file.nix"#);
        // Find the PathInterpolation expression in the module.
        let has_path_interp = module
            .exprs()
            .any(|(_, e)| matches!(e, Expr::PathInterpolation(_)));
        assert!(
            has_path_interp,
            "path with interpolation should produce Expr::PathInterpolation"
        );
    }
}
