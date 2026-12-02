//! A map with nested scopes, viewed as a `Map<K, V>`. Inner scopes override outer ones, and
//! within a scope the most recent entry for a key wins. `create_scope`/`drop_scope` bracket
//! an inner scope; `drop_scope` forgets everything inserted since the matching `create_scope`.
use crate::utils::scope_set::Key;
use vstd::prelude::*;

verus! {

/// Scopes outermost first, each a list of entries oldest first. Inserts go into the last
/// (innermost) scope.
pub struct ScopeMap<K, V>(Vec<Vec<(K, V)>>);

/// The map a sequence of entries denotes: later entries overwrite earlier ones.
spec fn entries_map<K, V>(entries: Seq<(K, V)>) -> Map<K, V>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Map::empty()
    } else {
        let (k, v) = entries.last();
        entries_map(entries.drop_last()).insert(k, v)
    }
}

impl<K, V> ScopeMap<K, V> {
    /// The number of open scopes.
    pub closed spec fn depth(&self) -> nat {
        self.0@.len()
    }

    /// The map formed by the outermost `d` scopes: inner scopes overwrite outer ones.
    pub closed spec fn view_at(&self, d: int) -> Map<K, V>
        decreases d,
    {
        if d <= 0 {
            Map::empty()
        } else {
            self.view_at(d - 1).union_prefer_right(entries_map(self.0@[d - 1]@))
        }
    }

    /// The whole view is the view of every open scope.
    pub proof fn lemma_view(&self)
        ensures self@ == self.view_at(self.depth() as int),
    {
    }

    /// `view_at(d)` only looks at the outermost `d` scopes, so two stacks that agree on
    /// those have the same `view_at(d)`.
    proof fn lemma_view_at_agree(&self, other: &Self, d: int)
        requires
            forall|k: int| 0 <= k < d ==> #[trigger] self.0@[k]@ == other.0@[k]@,
        ensures
            self.view_at(d) == other.view_at(d),
        decreases d,
    {
        if d > 0 {
            self.lemma_view_at_agree(other, d - 1);
        }
    }
}

impl<K, V> View for ScopeMap<K, V> {
    type V = Map<K, V>;

    closed spec fn view(&self) -> Map<K, V> {
        self.view_at(self.0@.len() as int)
    }
}

impl<K: Key, V: Copy> ScopeMap<K, V> {
    /// An empty map with one open scope.
    pub fn new() -> (r: Self)
        ensures
            r@ == Map::<K, V>::empty(),
            r.depth() == 1,
    {
        let r = ScopeMap(vec![Vec::new()]);
        // `view_at(1)` is `view_at(0)` (empty) plus one empty scope: two unfolds.
        proof { reveal_with_fuel(ScopeMap::view_at, 2); }
        r
    }

    /// Maps `x` to `v` in the innermost scope. Outer scopes are untouched.
    pub fn insert(&mut self, x: K, v: V)
        requires
            old(self).depth() > 0,
        ensures
            final(self)@ == old(self)@.insert(x, v),
            final(self).depth() == old(self).depth(),
            forall|d: int| d < old(self).depth() ==> #[trigger] final(self).view_at(d) == old(self).view_at(d),
    {
        let ghost old_self = *self;
        let mut scope = self.0.pop().unwrap();
        let ghost s = scope@;
        scope.push((x, v));
        self.0.push(scope);
        proof {
            // Every scope but the innermost is untouched, so `view_at(d)` is too for `d < depth`.
            assert forall|d: int| d < old_self.depth() implies #[trigger] self.view_at(d) == old_self.view_at(d) by {
                self.lemma_view_at_agree(&old_self, d);
            }
            // The view is `view_at(n - 1)`, unchanged, plus the innermost scope, which gained
            // `x -> v` (one `entries_map` unfold, given the `drop_last`).
            let n = old_self.0@.len() as int;
            assert(self.view_at(n - 1) == old_self.view_at(n - 1));
            assert(s.push((x, v)).drop_last() =~= s);
        }
    }

    /// Searches innermost scope first, newest entry first.
    pub fn get(&self, x: &K) -> (r: Option<V>)
        ensures
            r == self@.get(*x),
    {
        let mut i = self.0.len();
        while i > 0
            invariant
                i <= self.0.len(),
                // The scopes from `i` on don't have `x`, so the answer is in the outermost `i`.
                self@.get(*x) == self.view_at(i as int).get(*x),
            decreases i,
        {
            i -= 1;
            let scope = &self.0[i];
            let ghost s = scope@;
            let mut j = scope.len();
            assert(s.take(j as int) =~= s);
            while j > 0
                invariant
                    i < self.0.len(),
                    s == self.0@[i as int]@,
                    scope@ == s,
                    j <= s.len(),
                    self@.get(*x) == self.view_at(i + 1).get(*x),
                    // The entries from `j` on don't have `x`, so the answer is in the first `j`.
                    entries_map(s).get(*x) == entries_map(s.take(j as int)).get(*x),
                decreases j,
            {
                j -= 1;
                assert(s.take(j + 1).drop_last() =~= s.take(j as int));
                if scope[j].0.same(x) {
                    return Some(scope[j].1);
                }
            }
        }
        None
    }

    /// Opens a new, empty innermost scope.
    pub fn create_scope(&mut self)
        ensures
            final(self)@ == old(self)@,
            final(self).depth() == old(self).depth() + 1,
            forall|d: int| d <= old(self).depth() ==> #[trigger] final(self).view_at(d) == old(self).view_at(d),
    {
        let ghost old_self = *self;
        self.0.push(Vec::new());
        proof {
            // The old scopes are all still there, so `view_at(d)` is unchanged up to the old depth.
            assert forall|d: int| d <= old_self.depth() implies #[trigger] self.view_at(d) == old_self.view_at(d) by {
                self.lemma_view_at_agree(&old_self, d);
            }
            // The view is `view_at(n)`, unchanged, plus the new innermost scope, which is empty.
            let n = old_self.0@.len() as int;
            assert(self.view_at(n) == old_self.view_at(n));
        }
    }

    /// Closes the innermost scope, forgetting what was inserted into it.
    pub fn drop_scope(&mut self)
        requires
            old(self).depth() > 0,
        ensures
            final(self)@ == old(self).view_at(old(self).depth() - 1),
            final(self).depth() == old(self).depth() - 1,
            forall|d: int| d <= final(self).depth() ==> #[trigger] final(self).view_at(d) == old(self).view_at(d),
    {
        let ghost old_self = *self;
        let _ = self.0.pop();
        proof {
            // The remaining scopes are the old outermost ones, unchanged.
            assert forall|d: int| d <= self.depth() implies #[trigger] self.view_at(d) == old_self.view_at(d) by {
                self.lemma_view_at_agree(&old_self, d);
            }
        }
    }
}

impl<K: Copy, V: Copy> Clone for ScopeMap<K, V> {
    // Not `self.0.clone()`: for generic `K`/`V`, Verus only knows each element was `cloned`,
    // not that it is equal. Copying entries one at a time keeps them identical.
    fn clone(&self) -> (r: Self)
        ensures
            r@ == self@,
            r.depth() == self.depth(),
            forall|d: int| d <= self.depth() ==> #[trigger] r.view_at(d) == self.view_at(d),
    {
        let mut scopes: Vec<Vec<(K, V)>> = Vec::new();
        let mut i = 0;
        while i < self.0.len()
            invariant
                i <= self.0.len(),
                scopes@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] scopes@[k]@ == self.0@[k]@,
            decreases self.0.len() - i,
        {
            let src = &self.0[i];
            let mut scope: Vec<(K, V)> = Vec::new();
            let mut j = 0;
            while j < src.len()
                invariant
                    j <= src.len(),
                    scope@ == src@.take(j as int),
                decreases src.len() - j,
            {
                scope.push(src[j]);
                j += 1;
            }
            scopes.push(scope);
            i += 1;
        }
        let r = ScopeMap(scopes);
        proof {
            assert forall|d: int| d <= self.depth() implies #[trigger] r.view_at(d) == self.view_at(d) by {
                r.lemma_view_at_agree(self, d);
            }
        }
        r
    }
}

} // verus!
