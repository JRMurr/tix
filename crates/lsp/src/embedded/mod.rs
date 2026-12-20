// ==============================================================================
// Embedded languages: string literals that hold code in another language
// ==============================================================================
//
// A string is in a language when its expected type names `Embedded(lang)`
// (stubs: `type Bash = Embedded("bash")`). The expected type comes from
// where the literal flows, walking up the syntax: the parameter of the
// function it's an argument of, through attrset fields, list elements and
// `finalAttrs:` lambdas. A string concatenated with `+`, or given to a
// `string -> string` function (`optionalString c ''…''`), is in the
// language expected of the result. A `let`-bound string is in a language
// when its declared type names one, or when every use expects the same one.
// In a module (a file in a NixOS or Home Manager context), the top level
// sets options: its expected type is the config type, through `config = …`
// and the `lib.mkIf`/`mkMerge`/`mkDefault`/… wrappers.

pub mod decode;
pub mod highlight;
pub mod protocol;

use lang_ast::AstPtr;
use lang_check::InferenceResult;
use lang_ty::{OutputTy, OwnedTy, PrimitiveTy};
use rnix::ast::{self, Str};
use rnix::{SyntaxKind, SyntaxNode};
use rowan::ast::AstNode;
use rowan::TextRange;
use rustc_hash::FxHashMap as HashMap;
use smol_str::SmolStr;

use crate::state::FileSnapshot;
use crate::ty_nav::{extract_lambda_param, get_module_config_type, structural, ty_at};
use decode::{decode, Decoded};

/// The alias whose argument names a string's language.
const EMBEDDED_ALIAS: &str = "Embedded";

/// How many `let` bindings a literal's uses are followed through.
const MAX_BINDING_DEPTH: u8 = 8;

/// Module functions whose result is their last argument, by arity: a value
/// in one is the option's. `mkMerge` takes a list of them.
const MODULE_WRAPPERS: &[(&str, usize)] = &[
    ("mkIf", 2),
    ("mkOverride", 2),
    ("mkOrder", 2),
    ("mkDefault", 1),
    ("mkForce", 1),
    ("mkBefore", 1),
    ("mkAfter", 1),
    ("mkMerge", 1),
];
const MERGE_WRAPPER: &str = "mkMerge";

/// The option set of a module, under its top level.
const MODULE_CONFIG: &str = "config";

/// A string literal holding code in `lang`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Region {
    pub lang: SmolStr,
    /// The whole literal, delimiters included.
    pub range: TextRange,
    pub decoded: Decoded,
}

/// The file's embedded regions, in source order. None without inference.
/// A region in another's interpolation is in that region's hole, so the two
/// never share source.
pub fn regions(snap: &FileSnapshot, root: &rnix::Root) -> Vec<Region> {
    let Some(inference) = snap.inference_result() else {
        return Vec::new();
    };
    let mut finder = Finder {
        snap,
        inference,
        root,
        fun_tys: HashMap::default(),
        sums: HashMap::default(),
    };

    let mut out = Vec::new();
    for s in root.syntax().descendants().filter_map(Str::cast) {
        let range = s.syntax().text_range();
        let Some(lang) = finder.lang_of(s.syntax(), Vec::new(), MAX_BINDING_DEPTH) else {
            continue;
        };
        out.push(Region {
            lang,
            range,
            decoded: decode(&s),
        });
    }
    out
}

/// How an expected type is entered on the way down from a parameter.
#[derive(Debug, Clone)]
enum Step {
    Field(SmolStr),
    Element,
    /// The body of a lambda argument (`finalAttrs: { … }`).
    Body,
}

struct Finder<'a> {
    snap: &'a FileSnapshot,
    inference: &'a InferenceResult,
    root: &'a rnix::Root,
    /// Types of applied functions: one per call, shared by its arguments.
    fun_tys: HashMap<lang_ast::ExprId, Option<OwnedTy>>,
    /// Languages of `+` nodes walked through, by node and depth left: the
    /// operands of a long sum share one walk up instead of one each.
    sums: HashMap<(TextRange, u8), Option<SmolStr>>,
}

impl Finder<'_> {
    /// The language `node`'s value is expected in. `steps` lead from
    /// `node` down to the literal, innermost first.
    fn lang_of(&mut self, node: &SyntaxNode, steps: Vec<Step>, depth: u8) -> Option<SmolStr> {
        let mut sums = Vec::new();
        let lang = self.walk_up(node, steps, depth, &mut sums);
        for sum in sums {
            self.sums.insert((sum, depth), lang.clone());
        }
        lang
    }

    /// [`Self::lang_of`], noting the `+` nodes passed in `sums`.
    fn walk_up(
        &mut self,
        node: &SyntaxNode,
        mut steps: Vec<Step>,
        depth: u8,
        sums: &mut Vec<TextRange>,
    ) -> Option<SmolStr> {
        let mut cur = node.clone();

        loop {
            let parent = cur.parent()?;
            match parent.kind() {
                SyntaxKind::NODE_PAREN => {}
                SyntaxKind::NODE_ROOT => return self.module_option_lang(steps),
                SyntaxKind::NODE_LET_IN => {
                    let let_in = ast::LetIn::cast(parent.clone())?;
                    if let_in.body()?.syntax() != &cur {
                        return None;
                    }
                }
                SyntaxKind::NODE_WITH => {
                    let with = ast::With::cast(parent.clone())?;
                    if with.body()?.syntax() != &cur {
                        return None;
                    }
                }
                SyntaxKind::NODE_IF_ELSE => {
                    let branch = ast::IfElse::cast(parent.clone())?;
                    if branch.condition()?.syntax() == &cur {
                        return None;
                    }
                }
                SyntaxKind::NODE_LIST => steps.push(Step::Element),
                SyntaxKind::NODE_LAMBDA => {
                    let lambda = ast::Lambda::cast(parent.clone())?;
                    if lambda.body()?.syntax() != &cur {
                        return None;
                    }
                    steps.push(Step::Body);
                }
                SyntaxKind::NODE_ATTRPATH_VALUE => {
                    let binding = ast::AttrpathValue::cast(parent.clone())?;
                    if binding.value()?.syntax() != &cur {
                        return None;
                    }
                    let path = static_path(&binding.attrpath()?)?;
                    let container = parent.parent()?;

                    if container.kind() == SyntaxKind::NODE_LET_IN {
                        return self.let_bound(&binding, &path, steps, depth);
                    }
                    if container.kind() != SyntaxKind::NODE_ATTR_SET {
                        return None;
                    }
                    steps.extend(path.into_iter().rev().map(Step::Field));
                    cur = container;
                    continue;
                }
                // Only strings concatenate with `+`, so no steps lead into one.
                SyntaxKind::NODE_BIN_OP if steps.is_empty() => {
                    if let Some(lang) = self.sums.get(&(parent.text_range(), depth)) {
                        return lang.clone();
                    }
                    let op = ast::BinOp::cast(parent.clone())?;
                    if op.operator()? != ast::BinOpKind::Add {
                        return None;
                    }
                    sums.push(parent.text_range());
                }
                SyntaxKind::NODE_APPLY => {
                    let apply = ast::Apply::cast(parent.clone())?;
                    if apply.argument()?.syntax() != &cur {
                        return None;
                    }
                    if let Some(wrapper) = module_wrapper(&apply) {
                        if wrapper == MERGE_WRAPPER {
                            let Some(Step::Element) = steps.pop() else {
                                return None;
                            };
                        }
                        cur = parent;
                        continue;
                    }
                    let fun = self.fun_ty(&apply.lambda()?)?;
                    let param = extract_lambda_param(&fun)?;
                    if let Some(lang) = lang_at(&param, &steps) {
                        return Some(lang);
                    }
                    if !(steps.is_empty() && is_string_fn(&fun)) {
                        return None;
                    }
                }
                _ => return None,
            }
            cur = parent;
        }
    }

    /// A `let` binding's language: its own type's, else the one all its
    /// uses agree on.
    fn let_bound(
        &mut self,
        binding: &ast::AttrpathValue,
        path: &[SmolStr],
        steps: Vec<Step>,
        depth: u8,
    ) -> Option<SmolStr> {
        let [_] = path else {
            return None;
        };
        let depth = depth.checked_sub(1)?;

        let attr = binding.attrpath()?.attrs().next()?;
        let name = attr
            .syntax()
            .ancestors()
            .take_while(|n| n != binding.syntax())
            .find_map(|n| self.snap.syntax.source_map.name_for_node(AstPtr::new(&n)))?;

        if let Some(ty) = self.inference.ty_for_name(name) {
            let own = ty_at(&self.inference.arena, ty);
            if let Some(lang) = lang_at(&own, &steps) {
                return Some(lang);
            }
        }

        let mut agreed: Option<SmolStr> = None;
        for &use_expr in self.snap.syntax.name_res.refs_to(name) {
            let ptr = self.snap.syntax.source_map.node_for_expr(use_expr)?;
            let node = ptr.to_node(self.root.syntax());
            let lang = self.lang_of(&node, steps.clone(), depth)?;
            if agreed.as_ref().is_some_and(|l| *l != lang) {
                return None;
            }
            agreed = Some(lang);
        }
        agreed
    }

    /// The language of the option `steps` lead to from a module's top
    /// level. None outside a module.
    fn module_option_lang(&self, mut steps: Vec<Step>) -> Option<SmolStr> {
        // The module function (`{ config, ... }: { … }`).
        if let Some(Step::Body) = steps.last() {
            steps.pop();
        }
        if matches!(steps.last(), Some(Step::Field(name)) if name == MODULE_CONFIG) {
            steps.pop();
        }
        let Some(Step::Field(first)) = steps.last() else {
            return None;
        };
        let config = get_module_config_type(
            self.snap,
            self.inference,
            first,
            &self.snap.syntax.context_arg_types,
        )?;
        lang_at(&config, &steps)
    }

    fn fun_ty(&mut self, fun: &ast::Expr) -> Option<OwnedTy> {
        let id = self
            .snap
            .syntax
            .source_map
            .expr_for_node(AstPtr::new(fun.syntax()))?;
        let inference = self.inference;
        self.fun_tys
            .entry(id)
            .or_insert_with(|| inference.expr_ty(id))
            .clone()
    }
}

/// The names of `a.b.c`, if all are static.
fn static_path(path: &ast::Attrpath) -> Option<Vec<SmolStr>> {
    path.attrs()
        .map(|attr| match attr {
            ast::Attr::Ident(ident) => Some(SmolStr::from(ident.ident_token()?.text())),
            ast::Attr::Str(s) => crate::ty_nav::get_str_literal(&s),
            ast::Attr::Dynamic(_) => None,
        })
        .collect()
}

/// The language a value is expected in when `steps` lead down from `ty`.
fn lang_at(ty: &OwnedTy, steps: &[Step]) -> Option<SmolStr> {
    let mut tys = vec![ty.clone()];
    for step in steps.iter().rev() {
        tys = tys.iter().flat_map(|t| descend(t, step)).collect();
        if tys.is_empty() {
            return None;
        }
    }

    let mut langs = Vec::new();
    for t in &tys {
        collect_langs(t, &mut langs);
    }
    let first = langs.first()?;
    langs.iter().all(|l| l == first).then(|| first.clone())
}

/// The types `step` enters in `ty`, in every union or intersection member.
fn descend(ty: &OwnedTy, step: &Step) -> Vec<OwnedTy> {
    match (ty.get(), step) {
        (OutputTy::Named(_, inner), _) => descend(&ty.at(*inner), step),
        (OutputTy::Union(members) | OutputTy::Intersection(members), _) => members
            .iter()
            .flat_map(|&m| descend(&ty.at(m), step))
            .collect(),
        (OutputTy::AttrSet(attrs), Step::Field(name)) => attrs
            .fields
            .get(name)
            .or(attrs.dyn_ty.as_ref())
            .map(|&field| vec![ty.at(field)])
            .unwrap_or_default(),
        (OutputTy::List(elem), Step::Element) => vec![ty.at(*elem)],
        (OutputTy::Lambda { body, .. }, Step::Body) => vec![ty.at(*body)],
        _ => Vec::new(),
    }
}

/// The name of the module wrapper `apply` completes (`lib.mkIf c x`).
fn module_wrapper(apply: &ast::Apply) -> Option<&'static str> {
    let mut args = 1;
    let mut head = apply.lambda()?;
    while let ast::Expr::Apply(inner) = &head {
        args += 1;
        head = inner.lambda()?;
    }

    let name = match &head {
        ast::Expr::Ident(ident) => SmolStr::from(ident.ident_token()?.text()),
        ast::Expr::Select(select) => match select.attrpath()?.attrs().last()? {
            ast::Attr::Ident(ident) => SmolStr::from(ident.ident_token()?.text()),
            _ => return None,
        },
        _ => return None,
    };
    MODULE_WRAPPERS
        .iter()
        .find(|(wrapper, arity)| *wrapper == name && *arity == args)
        .map(|(wrapper, _)| *wrapper)
}

/// `string -> string`: its result is (mostly) its argument.
fn is_string_fn(fun: &OwnedTy) -> bool {
    let fun = structural(fun);
    let OutputTy::Lambda { param, body } = fun.get() else {
        return false;
    };
    is_string(&fun.at(*param)) && is_string(&fun.at(*body))
}

fn is_string(ty: &OwnedTy) -> bool {
    matches!(
        structural(ty).get(),
        OutputTy::Primitive(PrimitiveTy::String)
    )
}

/// Languages named by `Embedded` aliases at the top of `ty` (through other
/// aliases, unions and intersections).
fn collect_langs(ty: &OwnedTy, out: &mut Vec<SmolStr>) {
    match ty.get() {
        OutputTy::Named(name, inner) => match embedded_lang(name) {
            Some(lang) => out.push(lang),
            None => collect_langs(&ty.at(*inner), out),
        },
        OutputTy::Union(members) | OutputTy::Intersection(members) => {
            for &m in members {
                collect_langs(&ty.at(m), out);
            }
        }
        _ => {}
    }
}

/// `bash` for the alias name `Embedded("bash")`.
fn embedded_lang(name: &str) -> Option<SmolStr> {
    let arg = name
        .strip_prefix(EMBEDDED_ALIAS)?
        .strip_prefix('(')?
        .strip_suffix(')')?;
    let lang = arg.trim().strip_prefix('"')?.strip_suffix('"')?;
    (!lang.is_empty()).then(|| SmolStr::from(lang))
}

#[cfg(test)]
mod scaling_tests;
#[cfg(test)]
mod tests;
