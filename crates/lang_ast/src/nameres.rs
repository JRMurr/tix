use std::{iter, ops};

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use la_arena::{Arena, ArenaMap, Idx as Id};
use petgraph::graph::DiGraph;
use smol_str::SmolStr;
use tracing::instrument;

use super::{BindingValue, Expr, ExprId, Module, ModuleIndices, NameId};
use crate::Bindings;

pub type ScopeId = Id<ScopeData>;

impl ops::Index<ScopeId> for ModuleScopes {
    type Output = ScopeData;
    fn index(&self, index: ScopeId) -> &Self::Output {
        &self.scopes[index]
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeData {
    parent: Option<ScopeId>,
    kind: ScopeKind,
}

impl ScopeData {
    pub fn as_definitions(&self) -> Option<&HashMap<SmolStr, NameId>> {
        match &self.kind {
            ScopeKind::Definitions(defs) => Some(defs),
            _ => None,
        }
    }

    pub fn as_with(&self) -> Option<ExprId> {
        match self.kind {
            ScopeKind::WithExpr(expr) => Some(expr),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ScopeKind {
    Definitions(HashMap<SmolStr, NameId>),
    WithExpr(ExprId),
}

/// The resolve result of a name reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolveResult {
    /// Reference to a Name.
    Definition(NameId),
    /// Reference to a builtin value.
    Builtin(&'static str),
    /// Attr of one or more `with` expressions, from innermost to outermost.
    /// The first element is the innermost; the rest are outer fallbacks.
    WithExprs(ExprId, Vec<ExprId>),
}

// ==============================================================================
// Builtin Metadata
// ==============================================================================

/// All global builtin names (available without the `builtins.` prefix in Nix).
/// Derived from the match arms in `lookup_global_builtin`.
pub const GLOBAL_BUILTIN_NAMES: &[&str] = &[
    "abort",
    "baseNameOf",
    "builtins",
    "derivation",
    "dirOf",
    "false",
    "fetchGit",
    "fetchMercurial",
    "fetchTarball",
    "fetchTree",
    "fromTOML",
    "import",
    "isNull",
    "map",
    "null",
    "placeholder",
    "removeAttrs",
    "scopedImport",
    "throw",
    "toString",
    "true",
];

/// Returns the static name string if `name` is a known global builtin
/// (i.e. available without the `builtins.` prefix in Nix).
pub fn lookup_global_builtin(name: &str) -> Option<&'static str> {
    GLOBAL_BUILTIN_NAMES.iter().find(|&&b| b == name).copied()
}

/// Build scopes for a module.
pub fn compute_scopes(module: &Module) -> ModuleScopes {
    ModuleScopes::new(module)
}

#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct ModuleScopes {
    pub scopes: Arena<ScopeData>,
    pub scope_by_expr: ArenaMap<ExprId, ScopeId>,
}

impl ModuleScopes {
    pub fn new(module: &Module) -> Self {
        let mut ms = ModuleScopes {
            scopes: Arena::new(),
            scope_by_expr: ArenaMap::with_capacity(module.exprs.len()),
        };
        let root_scope = ms.scopes.alloc(ScopeData {
            parent: None,
            kind: ScopeKind::Definitions(Default::default()),
        });
        ms.traverse_expr(module, module.entry_expr, root_scope);

        ms
    }

    pub fn scope_for_expr(&self, expr_id: ExprId) -> Option<ScopeId> {
        self.scope_by_expr.get(expr_id).copied()
    }

    pub fn ancestors(&self, scope_id: ScopeId) -> impl Iterator<Item = &'_ ScopeData> + '_ {
        iter::successors(Some(scope_id), |&i| self[i].parent).map(|i| &self[i])
    }

    /// Resolve a name in the scope of an Expr.
    fn resolve_name(&self, expr_id: ExprId, name: &SmolStr) -> Option<ResolveResult> {
        let scope = self.scope_for_expr(expr_id)?;
        // 1. Local defs.
        if let Some(name) = self
            .ancestors(scope)
            .find_map(|data| data.as_definitions()?.get(name))
        {
            return Some(ResolveResult::Definition(*name));
        }
        // 2. Global builtin names.
        if let Some(static_name) = lookup_global_builtin(name) {
            return Some(ResolveResult::Builtin(static_name));
        }
        // 3. "with" exprs.
        let mut withs = self.ancestors(scope).filter_map(|data| data.as_with());
        if let Some(innermost) = withs.next() {
            return Some(ResolveResult::WithExprs(innermost, withs.collect()));
        }
        None
    }

    fn traverse_expr(&mut self, module: &Module, expr: ExprId, scope: ScopeId) {
        crate::stack::with_stack(|| self.traverse_expr_inner(module, expr, scope))
    }

    fn traverse_expr_inner(&mut self, module: &Module, expr: ExprId, scope: ScopeId) {
        self.scope_by_expr.insert(expr, scope);

        match &module[expr] {
            Expr::Lambda { param, pat, body } => {
                let mut defs = HashMap::default();
                if let &Some(name_id) = param {
                    defs.insert(module[name_id].text.clone(), name_id);
                }
                if let Some(pat) = pat {
                    for name_id in pat.fields.iter().filter_map(|(opt_id, _)| *opt_id) {
                        defs.insert(module[name_id].text.clone(), name_id);
                    }
                }

                let scope = if !defs.is_empty() {
                    self.scopes.alloc(ScopeData {
                        parent: Some(scope),
                        kind: ScopeKind::Definitions(defs),
                    })
                } else {
                    scope
                };

                if let Some(pat) = pat {
                    for default_expr in pat.fields.iter().filter_map(|(_, e)| *e) {
                        self.traverse_expr(module, default_expr, scope);
                    }
                }
                self.traverse_expr(module, *body, scope);
            }
            Expr::With { env, body } => {
                self.traverse_expr(module, *env, scope);
                let scope = self.scopes.alloc(ScopeData {
                    parent: Some(scope),
                    kind: ScopeKind::WithExpr(expr),
                });
                self.traverse_expr(module, *body, scope);
            }
            Expr::AttrSet {
                bindings,
                is_rec: _,
            } => {
                self.traverse_bindings(module, bindings, scope);
            }
            Expr::LetIn { bindings, body } => {
                let scope = self.traverse_bindings(module, bindings, scope);
                self.traverse_expr(module, *body, scope);
            }
            e => e.walk_child_exprs(|e| self.traverse_expr(module, e, scope)),
        }
    }

    fn traverse_bindings(
        &mut self,
        module: &Module,
        bindings: &Bindings,
        scope: ScopeId,
    ) -> ScopeId {
        let mut defs = HashMap::default();

        for &(name, value) in bindings.statics.iter() {
            if module[name].kind.is_definition() {
                defs.insert(module[name].text.clone(), name);
            }

            // Inherited attrs are resolved in the outer scope.
            if let BindingValue::Inherit(expr) = value {
                assert!(matches!(&module[expr], Expr::Reference(_)));
                self.traverse_expr(module, expr, scope);
            }
        }

        // This is correct for non-rec attrsets: PlainAttrset.is_definition()
        // returns false, so `defs` is empty and we reuse the parent scope.
        // Only rec-attrsets and let-in bindings populate `defs`.
        let scope = if defs.is_empty() {
            scope
        } else {
            self.scopes.alloc(ScopeData {
                parent: Some(scope),
                kind: ScopeKind::Definitions(defs),
            })
        };

        for &(_, value) in bindings.statics.iter() {
            match value {
                    // Traversed before.
                    BindingValue::Inherit(_) |
                    // Traversed later.
                    BindingValue::InheritFrom(_) => {},
                    BindingValue::Expr(e) => {
                        self.traverse_expr(module, e, scope);
                    }
                }
        }
        for &e in bindings.inherit_froms.iter() {
            self.traverse_expr(module, e, scope);
        }
        for &(k, v) in bindings.dynamics.iter() {
            self.traverse_expr(module, k, scope);
            self.traverse_expr(module, v, scope);
        }
        scope
    }
}

/// Name resolution of all references.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct NameResolution {
    /// `None` value for unresolved names.
    resolve_map: ArenaMap<ExprId, Option<ResolveResult>>,
    /// Inverted index: for each NameId, the ExprIds that resolve to it.
    /// Built once during name_resolution() so callers avoid repeated O(n) scans.
    refs_by_name: HashMap<NameId, Vec<ExprId>>,
}

#[instrument(level = "info", skip_all, name = "name_resolution")]
pub fn compute_name_resolution(module: &Module, scopes: &ModuleScopes) -> NameResolution {
    let resolve_map: ArenaMap<_, _> = module
        .exprs()
        .filter_map(|(e, kind)| {
            match kind {
                // Inherited attrs are also translated into Expr::References.
                Expr::Reference(name) => Some((e, scopes.resolve_name(e, name))),
                _ => None,
            }
        })
        .collect();

    // Build the inverted index: NameId → Vec<ExprId>.
    let mut refs_by_name: HashMap<NameId, Vec<ExprId>> = HashMap::default();
    for (expr_id, resolved) in resolve_map.iter() {
        if let Some(ResolveResult::Definition(name_id)) = resolved {
            refs_by_name.entry(*name_id).or_default().push(expr_id);
        }
    }

    NameResolution {
        resolve_map,
        refs_by_name,
    }
}

impl NameResolution {
    pub fn get(&self, expr: ExprId) -> Option<&ResolveResult> {
        self.resolve_map.get(expr)?.as_ref()
    }

    #[allow(dead_code)]
    pub fn iter(&self) -> impl Iterator<Item = (ExprId, &'_ ResolveResult)> + '_ {
        self.resolve_map
            .iter()
            .filter_map(|(e, res)| Some((e, res.as_ref()?)))
    }

    /// All reference ExprIds that resolve to the given NameId.
    pub fn refs_to(&self, name: NameId) -> &[ExprId] {
        self.refs_by_name.get(&name).map_or(&[], |v| v.as_slice())
    }
}

// TODO: need a way to also track dynamic attrset keys when the attrset is defined as rec
// could abstract to a "Identifiable" type thats NameId | ExprID
// figuring out deps could get weird but doesn't seem wild

#[derive(Debug)]
struct NameDependencies {
    edges: Vec<(NameId, NameId)>,
    name_to_expr: HashMap<NameId, ExprId>,
    /// Narrowing scopes for each binding: records which NarrowBindings are
    /// active when a let/rec-attrset binding is encountered. Populated by
    /// traverse_expr as it walks through if-then-else, assert, and
    /// conditional-apply scopes.
    narrow_scopes: HashMap<NameId, Vec<crate::narrow::NarrowBinding>>,
    /// `(binding, callee)`: the binding sits under a guard `callee x` that
    /// narrows by the callee's type, so the callee should be inferred first.
    /// Ordering hints only — see `add_guard_callee_edges`.
    guard_callee_edges: Vec<(NameId, NameId)>,
    /// Number of static bindings whose value encloses each binding.
    depths: HashMap<NameId, u32>,
    /// Number of static binding values the traversal is inside.
    depth: u32,
    /// Names bound by a `let`: reachable only through references in scope.
    let_bound: HashSet<NameId>,
    /// Each reference to a name: the facts active there, and the binding
    /// whose value holds it.
    uses: HashMap<NameId, Vec<Use>>,
}

/// A reference: the facts active at it, and the binding whose value holds it.
#[derive(Debug)]
struct Use {
    facts: Vec<crate::narrow::NarrowBinding>,
    within: Option<NameId>,
}

/// Rounds of `guarded_by_uses`: how many `let` hops a guard reaches back.
const MAX_USE_GUARD_ROUNDS: usize = 8;

/// Upper bound on ordering hints checked per file; each costs a graph search.
const MAX_GUARD_CALLEE_EDGES: usize = 256;

/// The binding at the root of a callee expression: `f` in `f` or `f.a.b`.
fn callee_root(module: &Module, name_res: &NameResolution, callee: ExprId) -> Option<NameId> {
    match &module[callee] {
        Expr::Reference(_) => match name_res.get(callee)? {
            ResolveResult::Definition(name) => Some(*name),
            _ => None,
        },
        Expr::Select { set, .. } => callee_root(module, name_res, *set),
        _ => None,
    }
}

impl NameDependencies {
    pub fn new(
        module: &Module,
        name_res: &NameResolution,
        binding_exprs: &HashMap<NameId, ExprId>,
    ) -> Self {
        let mut name_deps = Self {
            edges: Vec::with_capacity(module.exprs.len()),
            name_to_expr: HashMap::default(),
            narrow_scopes: HashMap::default(),
            guard_callee_edges: Vec::new(),
            depths: HashMap::default(),
            depth: 0,
            let_bound: HashSet::default(),
            uses: HashMap::default(),
        };

        name_deps.traverse_expr(
            module,
            name_res,
            binding_exprs,
            module.entry_expr,
            None,
            &mut Vec::new(),
        );
        name_deps.guard_by_uses(module, name_res);

        name_deps
    }

    /// Note a reference to `name`, if a `let` bound it.
    fn record_use(
        &mut self,
        name: NameId,
        within: Option<NameId>,
        active: &[crate::narrow::NarrowBinding],
    ) {
        if !self.let_bound.contains(&name) {
            return;
        }
        self.uses.entry(name).or_default().push(Use {
            facts: active.to_vec(),
            within,
        });
    }

    /// Narrow each `let` value by the facts every use of it is under.
    ///
    /// A `let` value is evaluated only where it is used, so a fact that holds
    /// at all of its uses holds wherever it is evaluated. A use inside
    /// another binding's value also counts that binding's facts:
    /// `let t = f x; r = [ t ]; in if x != null then r else [ ]`.
    fn guard_by_uses(&mut self, module: &Module, name_res: &NameResolution) {
        let mut names: Vec<NameId> = self.uses.keys().copied().collect();
        names.sort_unstable();

        let mut guarded: HashMap<NameId, Vec<crate::narrow::NarrowBinding>> = HashMap::default();
        for _ in 0..MAX_USE_GUARD_ROUNDS {
            let mut changed = false;
            for &name in &names {
                let facts = self.common_facts(name, &guarded);
                if facts.is_empty() || guarded.get(&name) == Some(&facts) {
                    continue;
                }
                guarded.insert(name, facts);
                changed = true;
            }
            if !changed {
                break;
            }
        }

        for name in names {
            let Some(facts) = guarded.remove(&name) else {
                continue;
            };
            let scope = self.narrow_scopes.entry(name).or_default();
            let new: Vec<_> = facts.into_iter().filter(|f| !scope.contains(f)).collect();
            let callees = new.iter().filter_map(|b| match b.predicate {
                crate::narrow::NarrowPredicate::ByCallee { fun, .. } => {
                    callee_root(module, name_res, fun)
                }
                _ => None,
            });
            self.guard_callee_edges
                .extend(callees.map(|callee| (name, callee)));
            scope.extend(new);
        }
    }

    /// The facts about other names that hold at every use of `name`.
    fn common_facts(
        &self,
        name: NameId,
        guarded: &HashMap<NameId, Vec<crate::narrow::NarrowBinding>>,
    ) -> Vec<crate::narrow::NarrowBinding> {
        let Some(uses) = self.uses.get(&name) else {
            return Vec::new();
        };

        let mut common: Option<Vec<crate::narrow::NarrowBinding>> = None;
        for u in uses {
            let inherited = u.within.and_then(|b| guarded.get(&b));
            let at_use = |f: &crate::narrow::NarrowBinding| {
                u.facts.contains(f) || inherited.is_some_and(|g| g.contains(f))
            };
            common = Some(match common {
                None => u
                    .facts
                    .iter()
                    .chain(inherited.into_iter().flatten())
                    .filter(|f| f.name != name)
                    .cloned()
                    .collect(),
                Some(prev) => prev.into_iter().filter(|f| at_use(f)).collect(),
            });
            if common.as_ref().is_some_and(Vec::is_empty) {
                break;
            }
        }
        common.unwrap_or_default()
    }

    fn traverse_expr(
        &mut self,
        module: &Module,
        name_res: &NameResolution,
        binding_exprs: &HashMap<NameId, ExprId>,
        expr: ExprId,
        curr_binding: Option<NameId>,
        active: &mut Vec<crate::narrow::NarrowBinding>,
    ) {
        crate::stack::with_stack(|| {
            self.traverse_expr_inner(module, name_res, binding_exprs, expr, curr_binding, active)
        })
    }

    /// `expr` with `facts` added to the active narrowings.
    #[allow(clippy::too_many_arguments)]
    fn traverse_narrowed(
        &mut self,
        module: &Module,
        name_res: &NameResolution,
        binding_exprs: &HashMap<NameId, ExprId>,
        expr: ExprId,
        curr_binding: Option<NameId>,
        active: &mut Vec<crate::narrow::NarrowBinding>,
        facts: Vec<crate::narrow::NarrowBinding>,
    ) {
        let len = active.len();
        active.extend(facts);
        self.traverse_expr(module, name_res, binding_exprs, expr, curr_binding, active);
        active.truncate(len);
    }

    #[allow(clippy::too_many_arguments)]
    fn traverse_expr_inner(
        &mut self,
        module: &Module,
        name_res: &NameResolution,
        binding_exprs: &HashMap<NameId, ExprId>,
        expr: ExprId,
        curr_binding: Option<NameId>,
        active: &mut Vec<crate::narrow::NarrowBinding>,
    ) {
        if let (Expr::Reference(_), Some(ResolveResult::Definition(id))) =
            (&module[expr], name_res.get(expr))
        {
            self.record_use(*id, curr_binding, active);
        }

        match &module[expr] {
            // If we are not in a let block (ie not curr_binding)
            // we can ignore references (just referencing the args of a root function)
            Expr::Reference(_name_str) if curr_binding.is_some() => {
                let curr_binding = curr_binding.unwrap();
                let resolve_res = if let Some(name_ref) = name_res.get(expr) {
                    name_ref
                } else {
                    return;
                };

                match resolve_res {
                    ResolveResult::Definition(id) => {
                        // TODO: we don't want to push an edge if the resolved ref
                        // is a function param. For now we filter it out when walking the
                        // scc but would be nice to do from the beginning
                        self.edges.push((curr_binding, *id));
                    }
                    ResolveResult::Builtin(_) => {
                        // Builtins don't depend on user-defined names; nothing to record.
                    }
                    ResolveResult::WithExprs(..) => {
                        // No dependency edge needed: the env expression's own
                        // dependencies are already captured via walk_child_exprs
                        // in the Expr::With fallthrough arm.
                    }
                }
            }

            // ── IfThenElse — analyze condition, push narrowings per branch
            Expr::IfThenElse {
                cond,
                then_body,
                else_body,
            } => {
                self.traverse_expr(module, name_res, binding_exprs, *cond, curr_binding, active);
                let info = crate::narrow::analyze_condition(module, name_res, binding_exprs, *cond);

                for (body, facts) in [
                    (*then_body, info.then_branch),
                    (*else_body, info.else_branch),
                ] {
                    self.traverse_narrowed(
                        module,
                        name_res,
                        binding_exprs,
                        body,
                        curr_binding,
                        active,
                        facts,
                    );
                }
            }

            // ── Assert — condition narrowing applies to body
            Expr::Assert { cond, body } => {
                self.traverse_expr(module, name_res, binding_exprs, *cond, curr_binding, active);
                let info = crate::narrow::analyze_condition(module, name_res, binding_exprs, *cond);
                self.traverse_narrowed(
                    module,
                    name_res,
                    binding_exprs,
                    *body,
                    curr_binding,
                    active,
                    info.then_branch,
                );
            }

            // ── Apply — detect conditional library functions
            Expr::Apply { fun, arg } => {
                let narrow_info = crate::narrow::detect_conditional_apply_narrowing(
                    module,
                    name_res,
                    binding_exprs,
                    *fun,
                );

                self.traverse_expr(module, name_res, binding_exprs, *fun, curr_binding, active);

                if let Some(info) = narrow_info {
                    self.traverse_narrowed(
                        module,
                        name_res,
                        binding_exprs,
                        *arg,
                        curr_binding,
                        active,
                        info.then_branch,
                    );
                } else {
                    self.traverse_expr(module, name_res, binding_exprs, *arg, curr_binding, active);
                }
            }

            Expr::LetIn { bindings, body } => {
                self.let_bound
                    .extend(bindings.statics.iter().map(|&(name, _)| name));
                self.traverse_bindings(module, name_res, binding_exprs, bindings, active);
                self.traverse_expr(module, name_res, binding_exprs, *body, curr_binding, active);
            }
            Expr::AttrSet { bindings, is_rec } => {
                // if its not recursive we wont do generalization on each key
                // TODO: this might be weird but seems like a good approach for now
                if *is_rec {
                    self.traverse_bindings(module, name_res, binding_exprs, bindings, active);
                    // The set's value is its fields: the enclosing binding
                    // is inferred after them, as after a `let` body's refs.
                    if let Some(curr) = curr_binding {
                        self.edges
                            .extend(bindings.statics.iter().map(|&(name, _)| (curr, name)));
                    }
                } else {
                    self.traverse_set_fields(
                        module,
                        name_res,
                        binding_exprs,
                        bindings,
                        curr_binding,
                        active,
                    );
                }
            }
            expr => expr.walk_child_exprs(|e| {
                self.traverse_expr(module, name_res, binding_exprs, e, curr_binding, active)
            }),
        }
    }

    /// The values of a non-`rec` set: no names of their own, but a value
    /// under a conditional name is narrowed by it.
    fn traverse_set_fields(
        &mut self,
        module: &Module,
        name_res: &NameResolution,
        binding_exprs: &HashMap<NameId, ExprId>,
        bindings: &Bindings,
        curr_binding: Option<NameId>,
        active: &mut Vec<crate::narrow::NarrowBinding>,
    ) {
        for (_, value) in bindings.statics.iter() {
            if let BindingValue::Inherit(e) | BindingValue::Expr(e) = value {
                self.traverse_expr(module, name_res, binding_exprs, *e, curr_binding, active);
            }
        }
        for &e in bindings.inherit_froms.iter() {
            self.traverse_expr(module, name_res, binding_exprs, e, curr_binding, active);
        }
        for &(key, value) in bindings.dynamics.iter() {
            self.traverse_expr(module, name_res, binding_exprs, key, curr_binding, active);
            let facts = crate::narrow::dynamic_key_facts(module, name_res, binding_exprs, key);
            self.traverse_narrowed(
                module,
                name_res,
                binding_exprs,
                value,
                curr_binding,
                active,
                facts,
            );
        }
    }

    fn traverse_bindings(
        &mut self,
        module: &Module,
        name_res: &NameResolution,
        binding_exprs: &HashMap<NameId, ExprId>,
        bindings: &Bindings,
        active: &mut Vec<crate::narrow::NarrowBinding>,
    ) {
        for (name, bv) in &bindings.statics {
            let expr = match bv {
                BindingValue::Expr(id) => *id,
                BindingValue::Inherit(id) => *id,
                BindingValue::InheritFrom(id) => *id,
            };

            self.name_to_expr.insert(*name, expr);
            self.depths.insert(*name, self.depth);

            // Record active narrowings for this binding (if any).
            if !active.is_empty() {
                self.narrow_scopes
                    .entry(*name)
                    .or_default()
                    .extend(active.iter().cloned());

                let callees = active.iter().filter_map(|b| match b.predicate {
                    crate::narrow::NarrowPredicate::ByCallee { fun, .. } => {
                        callee_root(module, name_res, fun)
                    }
                    _ => None,
                });
                self.guard_callee_edges
                    .extend(callees.map(|callee| (*name, callee)));
            }

            self.depth += 1;
            self.traverse_expr(module, name_res, binding_exprs, expr, Some(*name), active);
            self.depth -= 1;
        }
        for &(name_expr, value_expr) in bindings.dynamics.iter() {
            // Dynamic bindings have runtime-computed keys — no static NameId
            // to record dependency edges for. Traverse sub-expressions so
            // any references they contain are still captured.
            self.traverse_expr(module, name_res, binding_exprs, name_expr, None, active);
            let facts =
                crate::narrow::dynamic_key_facts(module, name_res, binding_exprs, name_expr);
            self.traverse_narrowed(
                module,
                name_res,
                binding_exprs,
                value_expr,
                None,
                active,
                facts,
            );
        }
    }
}

#[derive(Debug, PartialEq, Eq, Clone)]
pub struct TypeDef {
    name: NameId,
    value: ExprId,
    /// Narrowings active in this binding's scope (from enclosing
    /// if-then-else/assert/conditional-apply). Empty when the binding
    /// is not inside a narrowing scope.
    narrow_scope: Vec<crate::narrow::NarrowBinding>,
    /// Number of bindings whose value encloses this one: 0 for a top-level
    /// `let`, 1 for a `let` in a top-level binding's value.
    depth: u32,
}

impl TypeDef {
    pub fn expr(&self) -> ExprId {
        self.value
    }

    pub fn name(&self) -> NameId {
        self.name
    }

    pub fn narrow_scope(&self) -> &[crate::narrow::NarrowBinding] {
        &self.narrow_scope
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }
}

/// Names that should be inferred and generalized as a group since the defs inside are mutually dependent
pub type DependentGroup = Vec<TypeDef>;

pub type GroupedDefs = Vec<DependentGroup>;
type DepGraph = DiGraph<NameId, ()>;

/// Order each guarded binding after its guard's callee, where that is free.
///
/// A let-binding nested in `if callee x then … else …` is inferred with its
/// own SCC group, before the `if`. Narrowing it by the callee's type needs
/// the callee generalized by then. These edges only reorder groups: one that
/// would close a cycle is skipped, since merging groups costs the binding its
/// let-polymorphism. Skipped (or over the cap) means that binding is not
/// narrowed by the callee's type.
fn add_guard_callee_edges(
    dep_graph: &mut DepGraph,
    node_of: &HashMap<NameId, petgraph::graph::NodeIndex>,
    mut edges: Vec<(NameId, NameId)>,
) {
    edges.sort_unstable();
    edges.dedup();

    for (binding, callee) in edges.into_iter().take(MAX_GUARD_CALLEE_EDGES) {
        let (Some(&binding), Some(&callee)) = (node_of.get(&binding), node_of.get(&callee)) else {
            continue;
        };
        if petgraph::algo::has_path_connecting(&*dep_graph, callee, binding, None) {
            continue;
        }

        dep_graph.add_edge(binding, callee, ());
    }
}

#[instrument(level = "info", skip_all, name = "group_def")]
pub fn compute_group_def(
    module: &Module,
    name_res: &NameResolution,
    indices: &ModuleIndices,
) -> GroupedDefs {
    let name_deps = NameDependencies::new(module, name_res, &indices.binding_expr);

    let num_names = name_deps.name_to_expr.len();
    let num_refs = name_deps.edges.len();

    let mut dep_graph = DepGraph::with_capacity(num_names, num_refs);
    let mut name_to_node_id = HashMap::default();

    for (name_id, _) in module.names() {
        let node_id = dep_graph.add_node(name_id);
        let prev = name_to_node_id.insert(name_id, node_id);
        debug_assert!(
            prev.is_none(),
            "duplicate NameId {name_id:?} in module.names() — lowering bug"
        );

        // Self-edge ensures every name appears in at least one SCC group,
        // even if it has no dependencies on other names.
        dep_graph.add_edge(node_id, node_id, ());
    }

    for (from, to) in name_deps.edges {
        // Edges may reference names outside this module (e.g. function
        // parameters that aren't tracked as module-level names). Skip
        // edges where either endpoint isn't in the dependency graph.
        let (Some(from), Some(to)) = (name_to_node_id.get(&from), name_to_node_id.get(&to)) else {
            continue;
        };

        dep_graph.add_edge(*from, *to, ());
    }

    add_guard_callee_edges(
        &mut dep_graph,
        &name_to_node_id,
        name_deps.guard_callee_edges,
    );

    let scc = petgraph::algo::tarjan_scc(&dep_graph);

    let scc: GroupedDefs = scc
        .iter()
        .flat_map(|group| {
            let mapped_group: Vec<_> = group
                .iter()
                .flat_map(|n| {
                    let name = dep_graph[*n];
                    let expr = name_deps.name_to_expr.get(&name);
                    // TODO: do this check earlier, at the very least could be done when we add edges
                    // If the expr is not found for the name then it was a func param we can ignore
                    expr.map(|e| TypeDef {
                        name,
                        value: *e,
                        narrow_scope: name_deps
                            .narrow_scopes
                            .get(&name)
                            .cloned()
                            .unwrap_or_default(),
                        depth: name_deps.depths.get(&name).copied().unwrap_or_default(),
                    })
                })
                .collect();
            if mapped_group.is_empty() {
                None
            } else {
                Some(mapped_group)
            }
        })
        .collect();

    scc
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::tests::{find_name, find_ref_expr};

    /// Helper: parse Nix source and return the syntax pipeline results.
    fn setup(src: &str) -> crate::SyntaxResult {
        crate::run_syntax_pipeline(src)
    }

    // ==================================================================
    // Existing tests
    // ==================================================================

    #[test]
    fn refs_to_returns_all_reference_sites() {
        // `let x = 1; in x + x` — x has two references after `in`.
        let r = setup("let x = 1; in x + x");

        let x_name = find_name(&r.module, "x");
        let refs = r.name_res.refs_to(x_name);
        assert_eq!(
            refs.len(),
            2,
            "x should have exactly 2 reference sites, got: {refs:?}"
        );
    }

    #[test]
    fn module_indices_binding_expr() {
        let r = setup("let x = 1 + 2; in x");

        let x_name = find_name(&r.module, "x");
        assert!(
            r.module_indices.binding_expr.contains_key(&x_name),
            "x should have a binding expression in the index"
        );
        // Verify the value is an actual expression (not just key presence).
        let expr_id = r.module_indices.binding_expr[&x_name];
        assert!(
            matches!(r.module[expr_id], crate::Expr::BinOp { .. }),
            "binding expression for x should be the `1 + 2` BinOp"
        );
    }

    #[test]
    fn module_indices_param_to_lambda() {
        let r = setup("x: x + 1");

        let x_name = find_name(&r.module, "x");
        let lambda_id = r.module_indices.param_to_lambda.get(&x_name);
        assert!(
            lambda_id.is_some(),
            "lambda param x should map to its owning Lambda"
        );
        assert!(
            matches!(r.module[*lambda_id.unwrap()], crate::Expr::Lambda { .. }),
            "param_to_lambda should point to a Lambda expression"
        );
    }

    #[test]
    fn global_builtin_names_all_resolve() {
        for name in super::GLOBAL_BUILTIN_NAMES {
            assert!(
                super::lookup_global_builtin(name).is_some(),
                "GLOBAL_BUILTIN_NAMES entry {name:?} should resolve via lookup_global_builtin"
            );
        }
    }

    // ==================================================================
    // Name resolution — scope & shadowing
    // ==================================================================

    #[test]
    fn shadow_inner_let_wins() {
        let r = setup("let x = 1; in let x = 2; in x");

        let x_names: Vec<NameId> = r
            .module
            .names()
            .filter(|(_, n)| n.text == "x")
            .map(|(id, _)| id)
            .collect();
        assert_eq!(x_names.len(), 2, "should have two 'x' names");

        let ref_expr = find_ref_expr(&r.module, "x");
        let resolved = r.name_res.get(ref_expr).expect("reference should resolve");
        let inner_x = x_names[1];
        assert_eq!(
            *resolved,
            ResolveResult::Definition(inner_x),
            "should resolve to the inner (shadowing) x"
        );
    }

    #[test]
    fn with_expr_resolution() {
        let r = setup("with { x = 1; }; x");

        let ref_expr = find_ref_expr(&r.module, "x");
        let resolved = r.name_res.get(ref_expr).expect("reference should resolve");
        assert!(
            matches!(resolved, ResolveResult::WithExprs(..)),
            "x should resolve as WithExprs, got: {resolved:?}"
        );
    }

    #[test]
    fn local_shadows_with() {
        let r = setup("let x = 1; in with { x = 2; }; x");

        let ref_expr = find_ref_expr(&r.module, "x");
        let resolved = r.name_res.get(ref_expr).expect("reference should resolve");
        assert!(
            matches!(resolved, ResolveResult::Definition(_)),
            "x should resolve as Definition (local shadows with), got: {resolved:?}"
        );
    }

    #[test]
    fn nested_with_fallback() {
        let r = setup("with { x = 1; }; with { y = 2; }; x");

        let ref_expr = find_ref_expr(&r.module, "x");
        let resolved = r.name_res.get(ref_expr).expect("reference should resolve");
        match resolved {
            ResolveResult::WithExprs(inner, fallbacks) => {
                assert!(
                    !fallbacks.is_empty(),
                    "should have fallback with-exprs, inner={inner:?}"
                );
            }
            other => panic!("expected WithExprs, got: {other:?}"),
        }
    }

    #[test]
    fn builtin_resolution() {
        let r = setup("toString 42");

        let ref_expr = find_ref_expr(&r.module, "toString");
        let resolved = r.name_res.get(ref_expr).expect("reference should resolve");
        assert_eq!(
            *resolved,
            ResolveResult::Builtin("toString"),
            "toString should resolve as a builtin"
        );
    }

    #[test]
    fn builtins_resolves_as_builtin() {
        let r = setup("builtins.isNull null");

        let ref_expr = find_ref_expr(&r.module, "builtins");
        let resolved = r
            .name_res
            .get(ref_expr)
            .expect("builtins reference should resolve");
        assert_eq!(
            *resolved,
            ResolveResult::Builtin("builtins"),
            "builtins should resolve as a builtin"
        );
    }

    #[test]
    fn unresolved_name_is_none() {
        let r = setup("nonexistent_var");

        let ref_expr = find_ref_expr(&r.module, "nonexistent_var");
        assert!(
            r.name_res.get(ref_expr).is_none(),
            "unresolved name should return None"
        );
    }

    #[test]
    fn lambda_params_in_scope() {
        let r = setup("x: y: x");

        let x_name = find_name(&r.module, "x");
        let ref_expr = find_ref_expr(&r.module, "x");
        let resolved = r.name_res.get(ref_expr).expect("reference should resolve");
        assert_eq!(
            *resolved,
            ResolveResult::Definition(x_name),
            "reference to x should resolve to x's param NameId"
        );
    }

    #[test]
    fn inherit_resolves_in_parent_scope() {
        let r = setup("let x = 1; in { inherit x; }");

        let x_name = find_name(&r.module, "x");
        let ref_exprs: Vec<ExprId> = r
            .module
            .exprs()
            .filter(|(_, e)| matches!(e, crate::Expr::Reference(n) if n == "x"))
            .map(|(id, _)| id)
            .collect();
        assert!(
            !ref_exprs.is_empty(),
            "inherit should produce a Reference expr"
        );
        let resolved = r
            .name_res
            .get(ref_exprs[0])
            .expect("inherit reference should resolve");
        assert_eq!(
            *resolved,
            ResolveResult::Definition(x_name),
            "inherit x should resolve to the outer let-binding"
        );
    }

    // ==================================================================
    // SCC grouping
    // ==================================================================

    #[test]
    fn scc_mutual_recursion() {
        let r = setup("let f = x: g x; g = x: f x; in f");

        let f_name = find_name(&r.module, "f");
        let g_name = find_name(&r.module, "g");

        let fg_group = r
            .grouped_defs
            .iter()
            .find(|g| g.iter().any(|td| td.name() == f_name))
            .expect("f should appear in some SCC group");

        assert!(
            fg_group.iter().any(|td| td.name() == g_name),
            "f and g should be in the same SCC group"
        );
        assert_eq!(fg_group.len(), 2, "group should have exactly f and g");
    }

    #[test]
    fn scc_independent_bindings() {
        let r = setup("let a = 1; b = 2; in a + b");

        let a_name = find_name(&r.module, "a");
        let b_name = find_name(&r.module, "b");

        let a_group = r
            .grouped_defs
            .iter()
            .find(|g| g.iter().any(|td| td.name() == a_name))
            .expect("a should appear in some SCC group");
        let b_group = r
            .grouped_defs
            .iter()
            .find(|g| g.iter().any(|td| td.name() == b_name))
            .expect("b should appear in some SCC group");

        assert_eq!(a_group.len(), 1, "a should be in its own group");
        assert_eq!(b_group.len(), 1, "b should be in its own group");
        assert_ne!(a_group[0].name(), b_group[0].name());
    }

    #[test]
    fn scc_self_recursive() {
        let r = setup("let f = x: f (x + 1); in f");

        let f_name = find_name(&r.module, "f");
        let f_group = r
            .grouped_defs
            .iter()
            .find(|g| g.iter().any(|td| td.name() == f_name))
            .expect("f should appear in some SCC group");

        assert_eq!(
            f_group.len(),
            1,
            "self-recursive f should be alone in its group"
        );
        let x_in_groups = r
            .grouped_defs
            .iter()
            .flat_map(|g| g.iter())
            .any(|td| r.module[td.name()].text == "x");
        assert!(
            !x_in_groups,
            "lambda param x should not appear in SCC groups"
        );
    }

    #[test]
    fn scc_chain_dependency() {
        let r = setup("let a = 1; b = a; c = b; in c");

        let a_name = find_name(&r.module, "a");
        let b_name = find_name(&r.module, "b");
        let c_name = find_name(&r.module, "c");

        assert!(
            r.grouped_defs.iter().all(|g| g.len() == 1),
            "all groups should have exactly 1 member for a linear chain"
        );

        let pos_of = |name: NameId| -> usize {
            r.grouped_defs
                .iter()
                .position(|g| g[0].name() == name)
                .unwrap_or_else(|| panic!("name not found in groups"))
        };
        let a_pos = pos_of(a_name);
        let b_pos = pos_of(b_name);
        let c_pos = pos_of(c_name);

        assert!(
            a_pos < b_pos && b_pos < c_pos,
            "topological order should be a < b < c, got: a={a_pos}, b={b_pos}, c={c_pos}"
        );
    }
}
