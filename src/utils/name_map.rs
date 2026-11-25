//! A map from names, viewed as a `Map<Name, T>`. Entries are kept oldest first, and the
//! most recent entry for a name wins.
use crate::ir::name::Name;
use vstd::prelude::*;

verus! {

pub struct NameMap<T> {
    entries: Vec<(Name, T)>,
}

/// The map a sequence of entries denotes: later entries overwrite earlier ones.
spec fn entries_map<T>(entries: Seq<(Name, T)>) -> Map<Name, T>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Map::empty()
    } else {
        let (n, v) = entries.last();
        entries_map(entries.drop_last()).insert(n, v)
    }
}

impl<T> View for NameMap<T> {
    type V = Map<Name, T>;

    closed spec fn view(&self) -> Map<Name, T> {
        entries_map(self.entries@)
    }
}

impl<T: Copy> NameMap<T> {
    pub fn new() -> (r: Self)
        ensures
            r@ == Map::<Name, T>::empty(),
    {
        NameMap { entries: Vec::new() }
    }

    /// Maps `x` to `v`, replacing any earlier value.
    pub fn insert(&mut self, x: Name, v: T)
        ensures
            final(self)@ == old(self)@.insert(x, v),
    {
        self.entries.push((x, v));
        assert(self.entries@.drop_last() =~= old(self).entries@);
    }

    pub fn get(&self, x: Name) -> (r: Option<T>)
        ensures
            r == self@.get(x),
    {
        let mut i = self.entries.len();
        assert(self.entries@ =~= self.entries@.take(i as int));
        while i > 0
            invariant
                i <= self.entries.len(),
                entries_map(self.entries@).get(x) == entries_map(self.entries@.take(i as int)).get(x),
            decreases i,
        {
            i -= 1;
            let ghost s = self.entries@;
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            assert(s.take(i + 1).last() == s[i as int]);
            if self.entries[i].0.same(x) {
                return Some(self.entries[i].1);
            }
        }
        None
    }
}

impl<T: Copy> Clone for NameMap<T> {
    fn clone(&self) -> (r: Self)
        ensures
            r@ == self@,
    {
        // Not `self.entries.clone()`: for a generic `T`, Verus only knows each element was
        // `cloned`, not that it is equal. Copying entries one at a time keeps them identical.
        let mut entries = Vec::new();
        let mut i = 0;
        while i < self.entries.len()
            invariant
                i <= self.entries.len(),
                entries@ == self.entries@.take(i as int),
            decreases self.entries.len() - i,
        {
            assert(self.entries@.take(i + 1) =~= self.entries@.take(i as int).push(self.entries@[i as int]));
            entries.push(self.entries[i]);
            i += 1;
        }
        assert(self.entries@.take(self.entries.len() as int) =~= self.entries@);
        NameMap { entries }
    }
}

} // verus!
