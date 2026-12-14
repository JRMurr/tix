// ==============================================================================
// Key operators — `Keys(R)`, `Pick(R, K)`, `Omit(R, K)`, `Record(K, T)`
// ==============================================================================
//
// Variance, w.r.t. record subtyping (width on closed records, depth on
// fields, an open record or one with a dyn field a supertype of one with
// more named fields):
//
// - `Keys(R)` is the union of the keys a value of `R` may have: its named
//   fields (optional ones included), or `string` when `R` is open or has a
//   dyn field. Covariant in `R`: a subtype has fewer possible keys, and an
//   open supertype has every key.
// - `Pick(R, K)` / `Omit(R, K)` are covariant in `R`. `K` is a literal key set
//   fixed when the annotation is interned: with closed results neither
//   operator is monotone in `K` (`Pick(R, "a")` and `Pick(R, "a" | "b")` are
//   incomparable), so `K` can't be a type variable.
// - `Record(K, T)` is covariant in `T` and invariant in `K` (exactly the keys
//   `K`, each required). A variable `K` is kept and related by halves (see
//   `lang_check::key_ops`).

use derive_more::Debug;
use std::collections::BTreeSet;

use smol_str::SmolStr;

use crate::{AttrSetTy, Extras};

/// A literal key set: `"a" | "b"`.
pub type KeySet = BTreeSet<SmolStr>;

/// A key operator over arguments `R`; `K` is the key argument of
/// `Pick`/`Omit` (a `KeySet` once interned, a type while parsed).
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum KeyOp<R, K = KeySet> {
    /// `Keys(R)`: the keys of `R`.
    #[debug("Keys({_0:?})")]
    Keys(R),
    /// `Pick(R, K)`: `R`'s fields named in `K`.
    #[debug("Pick({_0:?}, {_1:?})")]
    Pick(R, K),
    /// `Omit(R, K)`: `R`'s fields not named in `K`.
    #[debug("Omit({_0:?}, {_1:?})")]
    Omit(R, K),
    /// `Record(K, T)`: a field of type `T` for each key in `K`.
    #[debug("Record({keys:?}, {value:?})")]
    Record { keys: R, value: R },
}

impl<R, K> KeyOp<R, K> {
    pub fn keyword(&self) -> &'static str {
        match self {
            KeyOp::Keys(_) => "Keys",
            KeyOp::Pick(..) => "Pick",
            KeyOp::Omit(..) => "Omit",
            KeyOp::Record { .. } => "Record",
        }
    }

    /// Whether the operator is a record (all but `Keys`).
    pub fn is_record(&self) -> bool {
        !matches!(self, KeyOp::Keys(_))
    }

    /// The type arguments, in written order.
    pub fn args(&self) -> impl Iterator<Item = &R> {
        let (first, second) = match self {
            KeyOp::Keys(src) | KeyOp::Pick(src, _) | KeyOp::Omit(src, _) => (src, None),
            KeyOp::Record { keys, value } => (keys, Some(value)),
        };
        std::iter::once(first).chain(second)
    }

    /// The type arguments, mutably, in written order.
    pub fn args_mut(&mut self) -> impl Iterator<Item = &mut R> {
        let (first, second) = match self {
            KeyOp::Keys(src) | KeyOp::Pick(src, _) | KeyOp::Omit(src, _) => (src, None),
            KeyOp::Record { keys, value } => (keys, Some(value)),
        };
        std::iter::once(first).chain(second)
    }

    /// The key argument of `Pick`/`Omit`.
    pub fn key_set(&self) -> Option<&K> {
        match self {
            KeyOp::Pick(_, keys) | KeyOp::Omit(_, keys) => Some(keys),
            KeyOp::Keys(_) | KeyOp::Record { .. } => None,
        }
    }

    /// The record argument of `Keys`/`Pick`/`Omit`.
    pub fn src(&self) -> Option<&R> {
        match self {
            KeyOp::Keys(src) | KeyOp::Pick(src, _) | KeyOp::Omit(src, _) => Some(src),
            KeyOp::Record { .. } => None,
        }
    }

    /// The same operator over `f`'s results.
    pub fn map<S>(&self, f: impl FnMut(&R) -> S) -> KeyOp<S, K>
    where
        K: Clone,
    {
        self.map_both(f, K::clone)
    }

    /// The same operator over `f`'s results, and `g`'s for the key set.
    pub fn map_both<S, L>(
        &self,
        mut f: impl FnMut(&R) -> S,
        mut g: impl FnMut(&K) -> L,
    ) -> KeyOp<S, L> {
        match self {
            KeyOp::Keys(src) => KeyOp::Keys(f(src)),
            KeyOp::Pick(src, set) => KeyOp::Pick(f(src), g(set)),
            KeyOp::Omit(src, set) => KeyOp::Omit(f(src), g(set)),
            KeyOp::Record { keys, value } => KeyOp::Record {
                keys: f(keys),
                value: f(value),
            },
        }
    }
}

/// `"a" | "b"`, or `never` for no keys.
pub fn display_key_set(keys: &KeySet) -> String {
    if keys.is_empty() {
        return "never".into();
    }
    keys.iter()
        .map(|key| crate::quote_str_lit(key))
        .collect::<Vec<_>>()
        .join(" | ")
}

/// The keys a record may have.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordKeys {
    /// Exactly these named keys (possibly none).
    Named(KeySet),
    /// Any string: the record is open or has a dyn field.
    Any,
}

impl RecordKeys {
    /// Keys of either.
    pub fn union(self, other: RecordKeys) -> RecordKeys {
        match (self, other) {
            (RecordKeys::Named(mut a), RecordKeys::Named(b)) => {
                a.extend(b);
                RecordKeys::Named(a)
            }
            _ => RecordKeys::Any,
        }
    }
}

impl<R: Clone> AttrSetTy<R> {
    /// `Keys(self)`.
    pub fn record_keys(&self) -> RecordKeys {
        if self.open || self.dyn_ty.is_some() {
            return RecordKeys::Any;
        }
        RecordKeys::Named(self.fields.keys().cloned().collect())
    }

    /// `Pick(self, keys)`: closed. A key not named here is optional with the
    /// dyn field's type, or `top()` in an open record, or absent.
    pub fn pick(&self, keys: &KeySet, mut top: impl FnMut() -> R) -> Self {
        let mut picked = AttrSetTy::new();
        for key in keys {
            let field = match self.fields.get(key) {
                Some(field) => {
                    if self.is_optional(key) {
                        picked.insert_optional(key.clone());
                    }
                    field.clone()
                }
                None => {
                    let rest = match &self.dyn_ty {
                        Some(dyn_ty) => dyn_ty.clone(),
                        None if self.open => top(),
                        None => continue,
                    };
                    picked.insert_optional(key.clone());
                    rest
                }
            };
            picked.fields.insert(key.clone(), field);
        }
        picked
    }

    /// `Omit(self, keys)`. The dyn field and openness are kept: they can't
    /// exclude a key.
    pub fn omit(&self, keys: &KeySet) -> Self {
        AttrSetTy {
            fields: self
                .fields
                .iter()
                .filter(|(key, _)| !keys.contains(*key))
                .map(|(key, field)| (key.clone(), field.clone()))
                .collect(),
            dyn_ty: self.dyn_ty.clone(),
            open: self.open,
            extras: Extras::new(
                self.optional_fields().difference(keys).cloned().collect(),
                self.defaults()
                    .filter(|(key, _)| !keys.contains(*key))
                    .map(|(key, default)| (key.clone(), default.clone()))
                    .collect(),
            ),
        }
    }

    /// `Record(keys, value)`.
    pub fn of_keys(keys: &RecordKeys, value: R) -> Self {
        match keys {
            RecordKeys::Named(names) => AttrSetTy::from_fields(
                names
                    .iter()
                    .map(|name| (name.clone(), value.clone()))
                    .collect(),
            ),
            RecordKeys::Any => AttrSetTy {
                dyn_ty: Some(value),
                ..AttrSetTy::new()
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn keys(names: &[&str]) -> KeySet {
        names.iter().map(|&name| SmolStr::from(name)).collect()
    }

    fn record(fields: &[&str], optional: &[&str], open: bool) -> AttrSetTy<u32> {
        AttrSetTy {
            fields: fields
                .iter()
                .enumerate()
                .map(|(i, &name)| (SmolStr::from(name), i as u32))
                .collect(),
            dyn_ty: None,
            open,
            extras: Extras::new(keys(optional), Default::default()),
        }
    }

    #[test]
    fn pick_and_omit_partition_named_fields() {
        let r = record(&["a", "b", "c"], &["b"], false);
        let k = keys(&["a", "b", "z"]);
        let picked = r.pick(&k, || 99);
        let omitted = r.omit(&k);
        assert_eq!(picked, record(&["a", "b"], &["b"], false));
        assert_eq!(omitted.fields.keys().collect::<Vec<_>>(), ["c"]);
        assert!(omitted.optional_fields().is_empty());
    }

    #[test]
    fn pick_open_adds_optional_top() {
        let r = record(&["a"], &[], true);
        let picked = r.pick(&keys(&["a", "b"]), || 99);
        assert_eq!(picked.fields[&SmolStr::from("b")], 99);
        assert!(picked.is_optional("b"));
        assert!(!picked.open);
    }

    #[test]
    fn record_keys_of_open_is_any() {
        assert_eq!(record(&["a"], &[], true).record_keys(), RecordKeys::Any);
        assert_eq!(
            record(&["a", "b"], &["b"], false).record_keys(),
            RecordKeys::Named(keys(&["a", "b"]))
        );
    }
}
