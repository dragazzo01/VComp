//! A set with nested scopes, viewed as a `Set<T>`: the union of every open scope.
//! `create_scope`/`drop_scope` bracket an inner scope; `drop_scope` forgets everything
//! inserted since the matching `create_scope`.
use vstd::prelude::*;

verus! {

/// Keys with an exec equality that matches spec equality. Verus doesn't know that a
/// generic `PartialEq` (even a derived one) means mathematical equality.
pub trait Key: Copy {
    fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other);
}

/// Scopes outermost first; inserts go into the last (innermost) one.
pub struct ScopeSet<T>(Vec<Vec<T>>);

impl<T> ScopeSet<T> {
    /// The number of open scopes.
    pub closed spec fn depth(&self) -> nat {
        self.0@.len()
    }

    /// The set formed by the outermost `d` scopes.
    pub closed spec fn view_at(&self, d: int) -> Set<T>
        decreases d,
    {
        if d <= 0 {
            Set::empty()
        } else {
            self.view_at(d - 1).union(self.0@[d - 1]@.to_set())
        }
    }

    /// The whole view is the view of every open scope. Outside this module, this is what
    /// connects `drop_scope`'s `view_at(depth - 1)` back to an earlier `@`.
    pub proof fn lemma_view(&self)
        ensures self@ == self.view_at(self.depth() as int),
    {
    }

    /// `view_at(d)` only looks at the outermost `d` scopes, so two stacks that agree on
    /// those have the same `view_at(d)`.
    proof fn lemma_view_at_agree(&self, other: &Self, d: int)
        requires
            forall|k: int| 0 <= k < d ==> #[trigger] self.0[k]@ == other.0[k]@,
        ensures
            self.view_at(d) == other.view_at(d),
        decreases d,
    {
        if d > 0 {
            self.lemma_view_at_agree(other, d - 1);
        }
    }

    /// Each of the outermost `n` scopes is part of `view_at(n)`.
    proof fn lemma_view_at_subset(&self, k: int, n: int)
        requires
            0 <= k < n,
        ensures
            self.0@[k]@.to_set().subset_of(self.view_at(n)),
        decreases n,
    {
        // `k == n - 1` is the scope `view_at(n)` adds; otherwise it's already in `view_at(n - 1)`.
        if k < n - 1 {
            self.lemma_view_at_subset(k, n - 1);
        }
    }

    /// Every open scope is part of the view.
    proof fn lemma_view_subset(&self, d: int)
        requires
            0 <= d < self.0.len(),
        ensures
            self.0[d]@.to_set().subset_of(self@),
    {
        self.lemma_view_at_subset(d, self.0@.len() as int);
    }
}

impl<T> View for ScopeSet<T> {
    type V = Set<T>;

    closed spec fn view(&self) -> Set<T> {
        self.view_at(self.0@.len() as int)
    }
}

impl<T: Key> ScopeSet<T> {
    /// An empty set with one open scope.
    pub fn new() -> (r: Self)
        ensures
            r@ =~= Set::<T>::empty(),
            r.depth() == 1,
    {
        let r = ScopeSet(vec![Vec::new()]);
        proof { reveal_with_fuel(ScopeSet::view_at, 2); }
        r
    }

    pub fn contains(&self, x: &T) -> (b: bool)
        ensures
            b == self@.contains(*x),
    {
        let mut i = 0;
        while i < self.0.len()
            invariant
                i <= self.0.len(),
                !self.view_at(i as int).contains(*x)
            decreases self.0.len() - i,
        {
            let scope = &self.0[i];
            let mut j = 0;
            while j < scope.len()
                invariant
                    i < self.0.len(),
                    j <= scope.len(),
                    !scope@.take(j as int).contains(*x),
                    scope@ == self.0[i as int]@
                decreases scope.len() - j,
            {
                if scope[j].same(x) {
                    proof {self.lemma_view_subset(i as int);}
                    return true;
                }
                j += 1;
            }
            assert(scope@.take(j as int) == self.0[i as int]@);
            i += 1;
        }
        false
    }

    /// Adds `x` to the innermost scope. Outer scopes are untouched.
    pub fn insert(&mut self, x: T)
        requires
            old(self).depth() > 0,
        ensures
            final(self)@ == old(self)@.insert(x),
            final(self).depth() == old(self).depth(),
            forall|d: int| d < old(self).depth() ==> #[trigger] final(self).view_at(d) == old(self).view_at(d),
    {
        let ghost old_self = *self;
        let mut scope = self.0.pop().unwrap();
        let ghost s = scope@;
        scope.push(x);
        self.0.push(scope);
        proof {
            // Every scope but the innermost is untouched, so `view_at(d)` is too for `d < depth`.
            assert forall|d: int| d < old_self.depth() implies #[trigger] self.view_at(d) == old_self.view_at(d) by {
                self.lemma_view_at_agree(&old_self, d);
            }
            // The view is `view_at(n - 1)`, unchanged, plus the innermost scope, which gained `x`.
            let n = old_self.0@.len() as int;
            assert(self.view_at(n - 1) == old_self.view_at(n - 1));
            s.lemma_push_to_set_commute(x);
        }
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
            final(self)@ == old(self).view_at(old(self).depth() as int - 1),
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

impl<T: Copy> Clone for ScopeSet<T> {
    // Not `self.0.clone()`: for a generic `T`, Verus only knows each element was `cloned`,
    // not that it is equal. Copying elements one at a time keeps them identical.
    fn clone(&self) -> (r: Self)
        ensures
            r@ == self@,
            r.depth() == self.depth(),
            forall|d: int| d <= self.depth() ==> #[trigger] r.view_at(d) == self.view_at(d),
    {
        let mut scopes: Vec<Vec<T>> = Vec::new();
        let mut i = 0;
        while i < self.0.len()
            invariant
                i <= self.0.len(),
                scopes@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] scopes@[k]@ == self.0@[k]@,
            decreases self.0.len() - i,
        {
            let src = &self.0[i];
            let mut scope: Vec<T> = Vec::new();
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
        let r = ScopeSet(scopes);
        proof {
            assert forall|d: int| d <= self.depth() implies #[trigger] r.view_at(d) == self.view_at(d) by {
                r.lemma_view_at_agree(self, d);
            }
        }
        r
    }
}

} // verus!
