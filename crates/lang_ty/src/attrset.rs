use std::collections::{BTreeMap, BTreeSet};
use std::ops::ControlFlow;

use derive_more::Debug;
use smol_str::SmolStr;

use crate::field_map::FieldMap;

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Default, Clone, PartialEq, Eq, Hash)]
pub struct AttrSetTy<RefType> {
    pub fields: FieldMap<RefType>,

    // TODO: this only allows for one dynamic field
    // once type level literals work we should support a map of these
    pub dyn_ty: Option<RefType>,

    /// Whether this attrset accepts additional fields beyond those listed.
    /// `true` means "open" (e.g. a pattern with `...`), `false` means "exactly these fields".
    pub open: bool,

    /// Optional fields and their defaults; see `optional_fields` and
    /// `defaults`.
    pub extras: Extras<RefType>,
}

/// The rarely set parts of an attrset type, boxed: every type value embeds
/// an `AttrSetTy`, so keeping these inline would grow all of them.
///
/// Empty is always `None`, so the derived comparisons and hash see equal
/// contents as equal.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Extras<RefType>(Option<Box<ExtrasInner<RefType>>>);

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct ExtrasInner<RefType> {
    /// Fields that may be omitted by the caller because they have default values.
    optional_fields: BTreeSet<SmolStr>,

    /// Types of a lambda pattern's default values (`{ x ? d }`), by field.
    /// A default reaches its field only where an argument lacks the field;
    /// it is never mixed with a passed value.
    defaults: BTreeMap<SmolStr, RefType>,
}

impl<RefType> Default for Extras<RefType> {
    fn default() -> Self {
        Self(None)
    }
}

static NO_OPTIONAL_FIELDS: BTreeSet<SmolStr> = BTreeSet::new();

impl<RefType> Extras<RefType> {
    pub fn new(optional_fields: BTreeSet<SmolStr>, defaults: BTreeMap<SmolStr, RefType>) -> Self {
        let inner = ExtrasInner {
            optional_fields,
            defaults,
        };
        Self(Some(Box::new(inner))).normalized()
    }

    fn normalized(mut self) -> Self {
        let empty = self
            .0
            .as_ref()
            .is_some_and(|e| e.optional_fields.is_empty() && e.defaults.is_empty());
        if empty {
            self.0 = None;
        }
        self
    }

    pub fn optional_fields(&self) -> &BTreeSet<SmolStr> {
        self.0
            .as_ref()
            .map_or(&NO_OPTIONAL_FIELDS, |e| &e.optional_fields)
    }

    pub fn defaults(&self) -> Option<&BTreeMap<SmolStr, RefType>> {
        self.0.as_ref().map(|e| &e.defaults)
    }

    /// Each default, mutably. Emptiness can't change, so it stays normalized.
    pub fn defaults_mut(&mut self) -> impl Iterator<Item = &mut RefType> {
        self.0.iter_mut().flat_map(|e| e.defaults.values_mut())
    }

    /// Both parts, owned.
    pub fn into_parts(self) -> (BTreeSet<SmolStr>, BTreeMap<SmolStr, RefType>) {
        match self.0 {
            Some(e) => (e.optional_fields, e.defaults),
            None => Default::default(),
        }
    }

    /// The same extras with each default mapped.
    pub fn map<T>(&self, f: impl FnMut(&RefType) -> T) -> Extras<T> {
        self.filter_map(f, |_| true)
    }

    /// The same extras with the defaults `keep` accepts, each mapped.
    pub fn filter_map<T>(
        &self,
        mut f: impl FnMut(&RefType) -> T,
        mut keep: impl FnMut(&RefType) -> bool,
    ) -> Extras<T> {
        let Some(e) = &self.0 else {
            return Extras(None);
        };
        let defaults = e
            .defaults
            .iter()
            .filter(|(_, d)| keep(d))
            .map(|(k, d)| (k.clone(), f(d)))
            .collect();
        Extras::new(e.optional_fields.clone(), defaults)
    }
}

impl<RefType> AttrSetTy<RefType> {
    pub fn new() -> Self {
        Self {
            fields: Default::default(),
            dyn_ty: None,
            open: false,
            extras: Extras::default(),
        }
    }

    pub fn from_fields(fields: FieldMap<RefType>) -> Self {
        Self {
            fields,
            dyn_ty: None,
            open: false,
            extras: Extras::default(),
        }
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &SmolStr> + ExactSizeIterator + Clone {
        self.fields.keys()
    }

    pub fn get(&self, key: &SmolStr) -> Option<&RefType> {
        self.fields.get(key)
    }

    /// Fields that may be omitted by the caller because they have default values.
    pub fn optional_fields(&self) -> &BTreeSet<SmolStr> {
        self.extras.optional_fields()
    }

    pub fn is_optional(&self, key: &str) -> bool {
        self.optional_fields().contains(key)
    }

    /// Whether Nix may coerce it to a string: it has `outPath` or
    /// `__toString`, or is open. Only a closed set is known to lack them.
    pub fn is_coercible(&self) -> bool {
        self.open
            || self.dyn_ty.is_some()
            || ["outPath", "__toString"]
                .iter()
                .any(|field| self.fields.contains_key(*field))
    }

    /// The default value type of field `key` (`{ key ? d }`).
    pub fn default_of(&self, key: &str) -> Option<&RefType> {
        self.extras.defaults()?.get(key)
    }

    /// All `(field, default)` pairs.
    pub fn defaults(&self) -> impl Iterator<Item = (&SmolStr, &RefType)> {
        self.extras.defaults().into_iter().flatten()
    }

    /// Visit each child: fields, the dyn field, then defaults.
    pub fn try_for_each_child<B>(
        &self,
        f: &mut impl FnMut(&RefType) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        for field in self.fields.values().chain(&self.dyn_ty) {
            f(field)?;
        }
        for (_, default) in self.defaults() {
            f(default)?;
        }
        ControlFlow::Continue(())
    }

    /// `try_for_each_child`, mutably.
    pub fn for_each_child_mut(&mut self, f: &mut impl FnMut(&mut RefType)) {
        for field in self.fields.values_mut().chain(&mut self.dyn_ty) {
            f(field);
        }
        for default in self.extras.defaults_mut() {
            f(default);
        }
    }

    /// Replace the optional fields, keeping the defaults.
    pub fn set_optional_fields(&mut self, optional_fields: BTreeSet<SmolStr>) {
        let (_, defaults) = std::mem::take(&mut self.extras).into_parts();
        self.extras = Extras::new(optional_fields, defaults);
    }

    /// Mark `key` optional.
    pub fn insert_optional(&mut self, key: SmolStr) {
        let (mut optional, defaults) = std::mem::take(&mut self.extras).into_parts();
        optional.insert(key);
        self.extras = Extras::new(optional, defaults);
    }
}

/// Field optionality a mapped type imposes on its source's named fields.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MapMods {
    /// As in the source: `Map(R, M)`.
    #[default]
    Keep,
    /// Every named field optional: `Partial(R)`.
    AllOptional,
    /// Every named field required: `Required(R)`.
    AllRequired,
}

impl MapMods {
    /// The keyword of the one-argument form, `None` for `Map`.
    pub fn keyword(self) -> Option<&'static str> {
        match self {
            MapMods::Keep => None,
            MapMods::AllOptional => Some("Partial"),
            MapMods::AllRequired => Some("Required"),
        }
    }

    /// The optional fields of `attr` mapped with these modifiers.
    pub fn optional_fields<R>(self, attr: &AttrSetTy<R>) -> BTreeSet<SmolStr> {
        match self {
            MapMods::Keep => attr.optional_fields().clone(),
            MapMods::AllOptional => attr.fields.keys().cloned().collect(),
            MapMods::AllRequired => BTreeSet::new(),
        }
    }
}

impl<RefType: Clone + Debug> AttrSetTy<RefType> {
    /// Merge two attrsets. Fields from `other` override fields from `self` (right-biased).
    pub fn merge(self, other: Self) -> Self {
        let (mut optional, mut defaults) = self.extras.into_parts();
        let (other_optional, other_defaults) = other.extras.into_parts();
        for key in other.fields.keys() {
            if !other_optional.contains(key) {
                optional.remove(key);
            }
        }
        optional.extend(other_optional);

        // A field's default comes from the side that last wrote the field.
        for key in other.fields.keys() {
            defaults.remove(key);
        }
        defaults.extend(other_defaults);

        let mut fields = self.fields;
        for (k, v) in other.fields {
            fields.insert(k, v);
        }

        Self {
            fields,
            dyn_ty: other.dyn_ty.or(self.dyn_ty),
            open: self.open || other.open,
            extras: Extras::new(optional, defaults),
        }
    }
}

impl<R: Ord> PartialOrd for AttrSetTy<R> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<R: Ord> Ord for AttrSetTy<R> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.fields
            .cmp(&other.fields)
            .then_with(|| self.dyn_ty.cmp(&other.dyn_ty))
            .then_with(|| self.open.cmp(&other.open))
            .then_with(|| self.extras.cmp(&other.extras))
    }
}

impl<R: Copy + PartialEq> AttrSetTy<R> {
    /// The default to display after field `key`'s type: none when it
    /// adds nothing (it is the field's type itself).
    pub fn shown_default(&self, key: &SmolStr) -> Option<R> {
        let default = *self.default_of(key)?;
        (self.fields.get(key) != Some(&default)).then_some(default)
    }

    /// The same record with every child replaced by `f`'s result, in
    /// child order.
    pub fn map<S>(&self, mut f: impl FnMut(R) -> S) -> AttrSetTy<S> {
        AttrSetTy {
            fields: self
                .fields
                .iter()
                .map(|(k, &v)| (k.clone(), f(v)))
                .collect(),
            dyn_ty: self.dyn_ty.map(&mut f),
            open: self.open,
            extras: self.extras.map(|&d| f(d)),
        }
    }

    /// Build an AttrSetTy from pre-interned children.
    pub fn from_internal<'a>(iter: impl IntoIterator<Item = (&'a str, R)>, open: bool) -> Self {
        let fields: FieldMap<R> = iter
            .into_iter()
            .map(|(name, ty)| (SmolStr::from(name), ty))
            .collect();
        Self {
            fields,
            open,
            dyn_ty: None,
            extras: Default::default(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{arc_ty, TyRef, TypeArena};

    /// Helper: build a simple closed AttrSetTy from field name-type pairs using an arena.
    fn make_attrset(arena: &mut TypeArena, fields: &[(&str, crate::OutputTy)]) -> AttrSetTy<TyRef> {
        let map: FieldMap<TyRef> = fields
            .iter()
            .map(|(k, v)| (SmolStr::from(*k), arena.intern(v.clone())))
            .collect();
        AttrSetTy {
            fields: map,
            dyn_ty: None,
            open: false,
            extras: Default::default(),
        }
    }

    #[test]
    fn merge_non_overlapping() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let str_ref = arc_ty!(&mut arena, String);
        let a = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::Int))],
        );
        let b = make_attrset(
            &mut arena,
            &[("y", crate::OutputTy::Primitive(crate::PrimitiveTy::String))],
        );
        let merged = a.merge(b);
        assert_eq!(merged.fields.len(), 2);
        assert_eq!(merged.fields["x"], int_ref);
        assert_eq!(merged.fields["y"], str_ref);
    }

    #[test]
    fn merge_overlapping_right_wins() {
        let mut arena = TypeArena::new();
        let str_ref = arc_ty!(&mut arena, String);
        let a = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::Int))],
        );
        let b = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::String))],
        );
        let merged = a.merge(b);
        assert_eq!(merged.fields.len(), 1);
        assert_eq!(merged.fields["x"], str_ref);
    }

    #[test]
    fn merge_optional_becomes_required() {
        let mut arena = TypeArena::new();
        let str_ref = arc_ty!(&mut arena, String);
        let mut a = make_attrset(
            &mut arena,
            &[("y", crate::OutputTy::Primitive(crate::PrimitiveTy::Int))],
        );
        a.insert_optional(SmolStr::from("y"));
        let b = make_attrset(
            &mut arena,
            &[("y", crate::OutputTy::Primitive(crate::PrimitiveTy::String))],
        );
        let merged = a.merge(b);
        assert!(
            !merged.is_optional("y"),
            "y should be required after merge with required y"
        );
        assert_eq!(merged.fields["y"], str_ref);
    }

    #[test]
    fn merge_required_stays_in_other_optional() {
        let mut arena = TypeArena::new();
        let str_ref = arc_ty!(&mut arena, String);
        let a = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::Int))],
        );
        let mut b = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::String))],
        );
        b.insert_optional(SmolStr::from("x"));
        let merged = a.merge(b);
        assert!(
            merged.is_optional("x"),
            "x should be optional because other marks it optional"
        );
        assert_eq!(merged.fields["x"], str_ref);
    }

    #[test]
    fn merge_both_optional() {
        let mut arena = TypeArena::new();
        let mut a = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::Int))],
        );
        a.insert_optional(SmolStr::from("x"));
        let mut b = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::String))],
        );
        b.insert_optional(SmolStr::from("x"));
        let merged = a.merge(b);
        assert!(
            merged.is_optional("x"),
            "x should stay optional when both sides are optional"
        );
    }

    #[test]
    fn merge_dyn_ty_right_only() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let a = make_attrset(&mut arena, &[]);
        let mut b = make_attrset(&mut arena, &[]);
        b.dyn_ty = Some(int_ref);
        let merged = a.merge(b);
        assert_eq!(merged.dyn_ty, Some(int_ref));
    }

    #[test]
    fn merge_dyn_ty_left_only() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let mut a = make_attrset(&mut arena, &[]);
        a.dyn_ty = Some(int_ref);
        let b = make_attrset(&mut arena, &[]);
        let merged = a.merge(b);
        assert_eq!(merged.dyn_ty, Some(int_ref));
    }

    #[test]
    fn merge_dyn_ty_both_right_wins() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let str_ref = arc_ty!(&mut arena, String);
        let mut a = make_attrset(&mut arena, &[]);
        a.dyn_ty = Some(int_ref);
        let mut b = make_attrset(&mut arena, &[]);
        b.dyn_ty = Some(str_ref);
        let merged = a.merge(b);
        assert_eq!(merged.dyn_ty, Some(str_ref));
    }

    #[test]
    fn merge_open_if_either_open() {
        let mut arena = TypeArena::new();
        let closed = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::Int))],
        );
        let mut open = make_attrset(
            &mut arena,
            &[("y", crate::OutputTy::Primitive(crate::PrimitiveTy::String))],
        );
        open.open = true;

        let merged1 = closed.clone().merge(open.clone());
        assert!(merged1.open, "closed.merge(open) should be open");

        let merged2 = open.merge(closed);
        assert!(merged2.open, "open.merge(closed) should be open");
    }

    #[test]
    fn merge_both_closed_stays_closed() {
        let mut arena = TypeArena::new();
        let a = make_attrset(
            &mut arena,
            &[("x", crate::OutputTy::Primitive(crate::PrimitiveTy::Int))],
        );
        let b = make_attrset(
            &mut arena,
            &[("y", crate::OutputTy::Primitive(crate::PrimitiveTy::String))],
        );
        let merged = a.merge(b);
        assert!(!merged.open, "closed.merge(closed) should stay closed");
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use hegel::generators;
    use hegel::TestCase;

    /// `AttrSetTy` is generic over the field payload; `u32` keeps the laws
    /// about the container itself, not the types inside.
    type Attrs = AttrSetTy<u32>;

    const MAX_FIELDS: usize = 6;

    #[hegel::composite]
    fn attrs(tc: &TestCase) -> Attrs {
        // Small key alphabet so that two drawn attrsets usually overlap.
        let keys: Vec<&str> = tc.draw(
            generators::vecs(generators::sampled_from(vec!["a", "b", "c", "d", "e"]))
                .max_size(MAX_FIELDS)
                .unique(true),
        );
        let mut fields = FieldMap::new();
        let mut optional_fields = BTreeSet::new();
        for k in keys {
            fields.insert(SmolStr::from(k), tc.draw(generators::integers::<u32>()));
            if tc.draw(generators::booleans()) {
                optional_fields.insert(SmolStr::from(k));
            }
        }
        Attrs {
            fields,
            dyn_ty: tc.draw(generators::optional(generators::integers::<u32>())),
            open: tc.draw(generators::booleans()),
            extras: Extras::new(optional_fields, Default::default()),
        }
    }

    #[hegel::test]
    fn merge_idempotent(tc: TestCase) {
        let a = tc.draw(attrs());
        assert_eq!(a.clone().merge(a.clone()), a);
    }

    #[hegel::test]
    fn merge_empty_is_identity(tc: TestCase) {
        let a = tc.draw(attrs());
        assert_eq!(Attrs::new().merge(a.clone()), a);
        assert_eq!(a.clone().merge(Attrs::new()), a);
    }

    #[hegel::test]
    fn merge_associative(tc: TestCase) {
        let a = tc.draw(attrs());
        let b = tc.draw(attrs());
        let c = tc.draw(attrs());
        let left = a.clone().merge(b.clone()).merge(c.clone());
        let right = a.merge(b.merge(c));
        assert_eq!(left, right);
    }

    #[hegel::test]
    fn merge_right_biased_with_key_union(tc: TestCase) {
        let a = tc.draw(attrs());
        let b = tc.draw(attrs());
        let merged = a.clone().merge(b.clone());

        let expected_keys: BTreeSet<&SmolStr> = a.keys().chain(b.keys()).collect();
        let actual_keys: BTreeSet<&SmolStr> = merged.keys().collect();
        assert_eq!(actual_keys, expected_keys);

        for (k, v) in &merged.fields {
            let expected = b.get(k).or_else(|| a.get(k)).unwrap();
            assert_eq!(v, expected, "field {k}");
        }
        assert_eq!(merged.open, a.open || b.open);
        assert_eq!(merged.dyn_ty, b.dyn_ty.or(a.dyn_ty));
    }

    /// A field is optional after the merge iff its last contributor made it optional.
    #[hegel::test]
    fn merge_optional_follows_last_writer(tc: TestCase) {
        let a = tc.draw(attrs());
        let b = tc.draw(attrs());
        let merged = a.clone().merge(b.clone());

        for k in merged.keys() {
            let expected = if b.fields.contains_key(k) {
                b.is_optional(k)
            } else {
                a.is_optional(k)
            };
            assert_eq!(merged.is_optional(k), expected, "field {k}");
        }
    }
}

/// Every type value embeds an `AttrSetTy`; growing it grows them all.
#[test]
fn attrset_stays_small() {
    use std::mem::size_of;
    assert!(
        size_of::<AttrSetTy<crate::TyRef>>() <= 48,
        "{}",
        size_of::<AttrSetTy<crate::TyRef>>()
    );
    assert!(
        size_of::<crate::OutputTy>() <= 48,
        "{}",
        size_of::<crate::OutputTy>()
    );
}
