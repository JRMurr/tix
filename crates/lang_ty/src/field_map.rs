//! `FieldMap`: an attrset's fields, a sorted vec. Records are small and
//! mostly built once: a `BTreeMap` allocates an 11-entry node for each.

use std::borrow::Borrow;
use std::collections::BTreeMap;
use std::fmt;

use smol_str::SmolStr;

/// Fields by name, sorted, unique.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FieldMap<V>(Vec<(SmolStr, V)>);

impl<V> Default for FieldMap<V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<V> FieldMap<V> {
    pub fn new() -> Self {
        Self::default()
    }

    fn find<Q>(&self, key: &Q) -> Result<usize, usize>
    where
        SmolStr: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0.binary_search_by(|(k, _)| k.borrow().cmp(key))
    }

    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        SmolStr: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.find(key).ok().map(|i| &self.0[i].1)
    }

    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        SmolStr: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.find(key).ok().map(|i| &mut self.0[i].1)
    }

    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        SmolStr: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.find(key).is_ok()
    }

    /// Insert, returning the value `key` had.
    pub fn insert(&mut self, key: SmolStr, value: V) -> Option<V> {
        match self.find(&key) {
            Ok(i) => Some(std::mem::replace(&mut self.0[i].1, value)),
            Err(i) => {
                self.0.insert(i, (key, value));
                None
            }
        }
    }

    pub fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        SmolStr: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.find(key).ok().map(|i| self.0.remove(i).1)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (&SmolStr, &V)> + ExactSizeIterator {
        self.0.iter().map(|(k, v)| (k, v))
    }

    pub fn iter_mut(
        &mut self,
    ) -> impl DoubleEndedIterator<Item = (&SmolStr, &mut V)> + ExactSizeIterator {
        self.0.iter_mut().map(|(k, v)| (&*k, v))
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &SmolStr> + ExactSizeIterator + Clone {
        self.0.iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &V> + ExactSizeIterator + Clone {
        self.0.iter().map(|(_, v)| v)
    }

    pub fn values_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut V> + ExactSizeIterator {
        self.0.iter_mut().map(|(_, v)| v)
    }

    pub fn into_keys(self) -> impl DoubleEndedIterator<Item = SmolStr> + ExactSizeIterator {
        self.0.into_iter().map(|(k, _)| k)
    }

    pub fn into_values(self) -> impl DoubleEndedIterator<Item = V> + ExactSizeIterator {
        self.0.into_iter().map(|(_, v)| v)
    }
}

impl<V> FromIterator<(SmolStr, V)> for FieldMap<V> {
    /// Later entries win, as with repeated inserts.
    fn from_iter<I: IntoIterator<Item = (SmolStr, V)>>(iter: I) -> Self {
        let mut entries: Vec<(SmolStr, V)> = iter.into_iter().collect();
        // Stable: of equal keys the last stays last.
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let mut fields: Vec<(SmolStr, V)> = Vec::with_capacity(entries.len());
        for entry in entries {
            match fields.last_mut() {
                Some(last) if last.0 == entry.0 => *last = entry,
                _ => fields.push(entry),
            }
        }
        fields.shrink_to_fit();
        Self(fields)
    }
}

impl<V> Extend<(SmolStr, V)> for FieldMap<V> {
    fn extend<I: IntoIterator<Item = (SmolStr, V)>>(&mut self, iter: I) {
        for (k, v) in iter {
            self.insert(k, v);
        }
    }
}

impl<V> From<BTreeMap<SmolStr, V>> for FieldMap<V> {
    fn from(map: BTreeMap<SmolStr, V>) -> Self {
        Self(map.into_iter().collect())
    }
}

impl<V, const N: usize> From<[(SmolStr, V); N]> for FieldMap<V> {
    fn from(entries: [(SmolStr, V); N]) -> Self {
        entries.into_iter().collect()
    }
}

impl<V> IntoIterator for FieldMap<V> {
    type Item = (SmolStr, V);
    type IntoIter = std::vec::IntoIter<(SmolStr, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, V> IntoIterator for &'a FieldMap<V> {
    type Item = (&'a SmolStr, &'a V);
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, (SmolStr, V)>,
        fn(&'a (SmolStr, V)) -> (&'a SmolStr, &'a V),
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(k, v)| (k, v))
    }
}

impl<'a, V> IntoIterator for &'a mut FieldMap<V> {
    type Item = (&'a SmolStr, &'a mut V);
    type IntoIter = std::iter::Map<
        std::slice::IterMut<'a, (SmolStr, V)>,
        fn(&'a mut (SmolStr, V)) -> (&'a SmolStr, &'a mut V),
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter_mut().map(|(k, v)| (&*k, v))
    }
}

impl<V, Q> std::ops::Index<&Q> for FieldMap<V>
where
    SmolStr: Borrow<Q>,
    Q: Ord + ?Sized,
{
    type Output = V;

    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("no such field")
    }
}

impl<V: fmt::Debug> fmt::Debug for FieldMap<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

#[cfg(feature = "serde")]
impl<V: serde::Serialize> serde::Serialize for FieldMap<V> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self.iter())
    }
}

#[cfg(feature = "serde")]
impl<'de, V: serde::Deserialize<'de>> serde::Deserialize<'de> for FieldMap<V> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        BTreeMap::<SmolStr, V>::deserialize(deserializer).map(Self::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collect_sorts_and_later_wins() {
        let map: FieldMap<u32> = [("b".into(), 1), ("a".into(), 2), ("b".into(), 3)]
            .into_iter()
            .collect();
        let entries: Vec<_> = map.iter().map(|(k, v)| (k.as_str(), *v)).collect();
        assert_eq!(entries, [("a", 2), ("b", 3)]);
    }

    #[test]
    fn insert_keeps_order() {
        let mut map = FieldMap::new();
        assert_eq!(map.insert("c".into(), 1), None);
        assert_eq!(map.insert("a".into(), 2), None);
        assert_eq!(map.insert("c".into(), 3), Some(1));
        assert_eq!(
            map.keys().map(SmolStr::as_str).collect::<Vec<_>>(),
            ["a", "c"]
        );
        assert_eq!(map.get("c"), Some(&3));
    }
}
