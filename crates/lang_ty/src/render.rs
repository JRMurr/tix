//! Display types from scheme nodes: [`Renderer`].

use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::{node_key, NodeKey, TyNode};
use crate::scheme::{LitOrigin, SArena, SNode, SRef, ValueLits, OWN_SLOT};
use crate::{OutputTy, OwnedTy, PrimitiveTy, TyRef, TypeArena};

/// Renders [`SNode`] graphs as display types, `Import`s copied in. Each
/// `Import` occurrence is a var scope, shared by the `Import`s of its slot;
/// its vars are numbered after every var of the rendered arenas.
///
/// An `OWN_SLOT` occurrence's scope is named by its enclosing scope and its
/// rank among the root's `OWN_SLOT` occurrences, so roots alike share
/// their copies.
pub struct Renderer {
    target: TypeArena,
    /// Scopes handed out so far; [`ROOT_SCOPE`] is the rendered arena's.
    scopes: u32,
    /// Scopes by enclosing scope and slot, or by enclosing scope and rank
    /// for `OWN_SLOT`.
    slots: FxHashMap<(u32, Slot), u32>,
    /// `OWN_SLOT` occurrences met so far in the current root.
    rank: u32,
    /// How the current root shows value literals.
    lits: ValueLits,
    /// Copies by scope, node, `rank` before it and `lits`, with the ranks it
    /// takes.
    done: FxHashMap<CopyKey, (TyRef, u32)>,
    /// New ids of imported vars by scope.
    vars: FxHashMap<(u32, u32), u32>,
    /// Whether a node has no `Import` under it.
    import_free: FxHashMap<NodeKey<SNode>, bool>,
    /// Whether a node has no `Import` or var under it.
    closed: FxHashMap<NodeKey<SNode>, bool>,
    next_var: u32,
}

/// A copy's scope, node, `rank` before it and value literal display.
type CopyKey = (u32, NodeKey<SNode>, u32, ValueLits);

const ROOT_SCOPE: u32 = 0;

/// What names a scope within its enclosing one.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Slot {
    Shared(u32),
    Own(u32),
}

impl Renderer {
    /// A renderer for nodes of `arena`.
    pub fn new(arena: &SArena) -> Self {
        Self {
            target: TypeArena::new(),
            scopes: ROOT_SCOPE,
            slots: FxHashMap::default(),
            rank: 0,
            lits: ValueLits::Widened,
            done: FxHashMap::default(),
            vars: FxHashMap::default(),
            import_free: FxHashMap::default(),
            closed: FxHashMap::default(),
            next_var: arena.vars_end(),
        }
    }

    /// `ty` of the arena given to [`Renderer::new`].
    pub fn render(&mut self, arena: &SArena, ty: SRef) -> TyRef {
        self.render_lits(arena, ty, ValueLits::Widened)
    }

    /// `render`, value literals shown as `lits` says.
    pub fn render_lits(&mut self, arena: &SArena, ty: SRef, lits: ValueLits) -> TyRef {
        self.rank = 0;
        self.lits = lits;
        self.copy(arena, ROOT_SCOPE, ty)
    }

    /// The display types rendered so far.
    pub fn finish(self) -> TypeArena {
        self.target
    }

    /// Without `Import`s under it, a copy is the same at any rank.
    fn copy(&mut self, arena: &SArena, scope: u32, ty: SRef) -> TyRef {
        let before = self.rank;
        let rank = match self.import_free(arena, ty) {
            true => 0,
            false => before,
        };
        let key = (scope, node_key(arena, ty), rank, self.lits);
        if let Some(&(done, taken)) = self.done.get(&key) {
            self.rank += taken;
            return done;
        }
        let copy = crate::stack::with_stack(|| self.copy_node(arena, scope, ty));
        self.done.insert(key, (copy, self.rank - before));
        copy
    }

    fn scope(&mut self, parent: u32, slot: u32) -> u32 {
        let slot = match slot {
            OWN_SLOT => {
                self.rank += 1;
                Slot::Own(self.rank)
            }
            shared => Slot::Shared(shared),
        };
        let fresh = self.scopes + 1;
        let scope = *self.slots.entry((parent, slot)).or_insert(fresh);
        if scope == fresh {
            self.scopes = fresh;
        }
        scope
    }

    fn import_free(&mut self, arena: &SArena, ty: SRef) -> bool {
        all_under(arena, ty, &mut self.import_free, &|node| {
            !matches!(node, SNode::Import(..))
        })
    }

    fn closed(&mut self, arena: &SArena, ty: SRef) -> bool {
        all_under(arena, ty, &mut self.closed, &|node| {
            !matches!(node, SNode::Import(..) | SNode::TyVar(_))
        })
    }

    /// Whether a member of a union is a value literal to show as `string`.
    fn widens_any(&self, arena: &SArena, members: &[SRef]) -> bool {
        self.lits == ValueLits::Widened
            && members
                .iter()
                .any(|&m| matches!(arena[m], SNode::StrLit(_, LitOrigin::Value)))
    }

    fn copy_node(&mut self, arena: &SArena, scope: u32, ty: SRef) -> TyRef {
        let child = |this: &mut Self, child| this.copy(arena, scope, child);
        let node = match &arena[ty] {
            SNode::Import(target, slot) => {
                let target_arena = target.arena();
                // Without vars or imports, every scope copies it alike.
                let scope = match self.closed(target_arena, target.node) {
                    true => ROOT_SCOPE,
                    false => self.scope(scope, *slot),
                };
                return self.copy(target_arena, scope, target.node);
            }
            SNode::TyVar(var) if scope != ROOT_SCOPE => {
                let next = &mut self.next_var;
                let var = *self.vars.entry((scope, *var)).or_insert_with(|| {
                    *next += 1;
                    *next - 1
                });
                OutputTy::TyVar(var)
            }
            SNode::TyVar(var) => OutputTy::TyVar(*var),
            SNode::Primitive(prim) => OutputTy::Primitive(*prim),
            SNode::StrLit(_, LitOrigin::Value) if self.lits == ValueLits::Widened => {
                OutputTy::Primitive(PrimitiveTy::String)
            }
            SNode::StrLit(text, _) => OutputTy::StrLit(text.clone()),
            SNode::Rec(name) => OutputTy::Rec(name.clone()),
            SNode::Bottom => OutputTy::Bottom,
            SNode::Top => OutputTy::Top,
            SNode::List(inner) => OutputTy::List(child(self, *inner)),
            SNode::Named(name, inner) => OutputTy::Named(name.clone(), child(self, *inner)),
            SNode::Neg(inner) => OutputTy::Neg(child(self, *inner)),
            SNode::Pred(inner) => OutputTy::Pred(child(self, *inner)),
            SNode::Lambda { param, body } => OutputTy::Lambda {
                param: child(self, *param),
                body: child(self, *body),
            },
            SNode::Map { src, mapper, mods } => OutputTy::Map {
                src: child(self, *src),
                mapper: child(self, *mapper),
                mods: *mods,
            },
            SNode::AttrSet(attr) => OutputTy::AttrSet(attr.map(|c| child(self, c))),
            SNode::Union(members) if self.widens_any(arena, members) => {
                // Widened value literals can repeat a member.
                let mut seen = FxHashSet::default();
                let copies: Vec<TyRef> = members
                    .iter()
                    .map(|&m| child(self, m))
                    .filter(|&copy| seen.insert(copy))
                    .collect();
                if let [only] = copies[..] {
                    return only;
                }
                OutputTy::Union(copies)
            }
            SNode::Union(members) => {
                OutputTy::Union(members.iter().map(|&m| child(self, m)).collect())
            }
            SNode::Intersection(members) => {
                OutputTy::Intersection(members.iter().map(|&m| child(self, m)).collect())
            }
            SNode::KeyOp(op) => OutputTy::KeyOp(op.map(|&arg| child(self, arg))),
            SNode::Op(op) => match crate::op::display_prim(arena, op) {
                Some(prim) => OutputTy::Primitive(prim),
                None => OutputTy::Op(op.map(|&arg| child(self, arg))),
            },
        };
        self.target.intern(node)
    }
}

/// Whether `pred` holds for every node under `ty`, memoized in `memo`.
fn all_under(
    arena: &SArena,
    ty: SRef,
    memo: &mut FxHashMap<NodeKey<SNode>, bool>,
    pred: &impl Fn(&SNode) -> bool,
) -> bool {
    let key = node_key(arena, ty);
    if let Some(&done) = memo.get(&key) {
        return done;
    }
    let node = &arena[ty];
    let mut holds = pred(node);
    if holds {
        let mut children = Vec::new();
        node.for_each_child(&mut |child| children.push(child));
        holds = children
            .into_iter()
            .all(|child| crate::stack::with_stack(|| all_under(arena, child, memo, pred)));
    }
    memo.insert(key, holds);
    holds
}

/// `ty` of `arena` as a display type of its own.
pub fn render(arena: &SArena, ty: SRef) -> OwnedTy {
    let mut renderer = Renderer::new(arena);
    let root = renderer.render(arena, ty);
    OwnedTy::new(std::sync::Arc::new(renderer.finish()), root)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::scheme::{SArena, SNode, SRef, OWN_SLOT};
    use crate::{Owned, PrimitiveTy, SchemeRef};

    fn scheme_of(f: impl FnOnce(&mut SArena) -> SRef) -> SchemeRef {
        let mut arena = SArena::new();
        let root = f(&mut arena);
        Owned::new(Arc::new(arena), root).into()
    }

    fn rendered(f: impl FnOnce(&mut SArena) -> SRef) -> String {
        let mut arena = SArena::new();
        let root = f(&mut arena);
        super::render(&arena, root).normalized().to_string()
    }

    fn id_lambda() -> SchemeRef {
        scheme_of(|a| {
            let v = a.intern(SNode::TyVar(0));
            a.intern(SNode::Lambda { param: v, body: v })
        })
    }

    fn int_to_int() -> SchemeRef {
        scheme_of(|a| {
            let int = a.intern(SNode::Primitive(PrimitiveTy::Int));
            a.intern(SNode::Lambda {
                param: int,
                body: int,
            })
        })
    }

    /// A local var and an `Import`'s stay apart.
    #[test]
    fn keeps_import_vars_apart() {
        let shown = rendered(|a| {
            let param = a.intern(SNode::TyVar(0));
            let body = a.intern(SNode::Import(id_lambda(), OWN_SLOT));
            a.intern(SNode::Lambda { param, body })
        });
        assert_eq!(shown, "a -> b -> b");
    }

    /// `Import`s of one slot share vars; those of their own slot don't.
    #[test]
    fn shares_vars_per_slot() {
        let shown = |slot| {
            rendered(|a| {
                let first = a.intern(SNode::Import(id_lambda(), slot));
                let list = a.intern(SNode::List(first));
                let second = a.intern(SNode::Import(id_lambda(), slot));
                a.intern(SNode::Lambda {
                    param: list,
                    body: second,
                })
            })
        };
        assert_eq!(shown(0), "[a -> a] -> a -> a");
        assert_eq!(shown(OWN_SLOT), "[a -> a] -> b -> b");
    }

    /// Roots alike share their copies of an import.
    #[test]
    fn shares_copies_across_roots() {
        let mut arena = SArena::new();
        let int = arena.intern(SNode::Primitive(PrimitiveTy::Int));
        let id = arena.intern(SNode::Import(id_lambda(), OWN_SLOT));
        let first = arena.intern(SNode::Lambda {
            param: int,
            body: id,
        });
        let second = arena.intern(SNode::List(id));

        let mut renderer = super::Renderer::new(&arena);
        renderer.render(&arena, first);
        renderer.render(&arena, second);
        let len = renderer.finish().len();

        let mut alone = super::Renderer::new(&arena);
        alone.render(&arena, first);
        // `first` and `[ id ]` hold one copy of `id`: the list is all
        // `second` adds.
        assert_eq!(len, alone.finish().len() + 1);
    }

    /// An inlined `Import` keeps the precedence of its node.
    #[test]
    fn inlines_with_precedence() {
        let param_import = rendered(|a| {
            let param = a.intern(SNode::Import(int_to_int(), OWN_SLOT));
            let string = a.intern(SNode::Primitive(PrimitiveTy::String));
            a.intern(SNode::Lambda {
                param,
                body: string,
            })
        });
        assert_eq!(param_import, "(int -> int) -> string");

        let union = rendered(|a| {
            let lambda = a.intern(SNode::Import(int_to_int(), OWN_SLOT));
            let null = a.intern(SNode::Primitive(PrimitiveTy::Null));
            a.intern(SNode::Union(vec![lambda, null]))
        });
        assert_eq!(union, "(int -> int) | null");
    }
}

#[cfg(test)]
mod hegel_tests {
    use std::sync::Arc;

    use crate::hegel_gen::raw_tys;
    use crate::raw_ty::{intern_raw, intern_raw_s};
    use crate::scheme::{SArena, SNode, OWN_SLOT};
    use crate::{OutputTy, Owned, SchemeRef, TypeArena};

    const DEPTH: u32 = 4;

    /// An `Import`'s variables render after the local ones, as if it were
    /// inlined with its variables shifted: the names never overlap.
    #[hegel::test]
    fn names_import_vars_after_local_vars(tc: hegel::TestCase) {
        let local = tc.draw(raw_tys(DEPTH)).normalize_vars();
        let importal = tc.draw(raw_tys(DEPTH)).normalize_vars();

        let mut ext = SArena::new();
        let ext_root = intern_raw_s(&mut ext, &importal);
        let ext: SchemeRef = Owned::new(Arc::new(ext), ext_root).into();

        let mut arena = SArena::new();
        let param = arena.intern(SNode::Import(ext, OWN_SLOT));
        let body = intern_raw_s(&mut arena, &local);
        let root = arena.intern(SNode::Lambda { param, body });

        let local_vars = local.free_type_vars().len();
        let shifted = match local_vars {
            0 => importal.clone(),
            n => importal.offset_free_vars(&mut (n - 1)),
        };
        let mut inlined = TypeArena::new();
        let param = intern_raw(&mut inlined, &shifted);
        let body = intern_raw(&mut inlined, &local);
        let expected = inlined.intern(OutputTy::Lambda { param, body });

        assert_eq!(
            super::render(&arena, root).to_string(),
            inlined.display(expected).to_string()
        );
    }
}
