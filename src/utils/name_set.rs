//! A set of names, viewed as a `Set<Name>`.
use crate::ir::name::Name;
use vstd::prelude::*;

verus! {

pub struct NameSet {
    names: Vec<Name>,
}

impl View for NameSet {
    type V = Set<Name>;

    closed spec fn view(&self) -> Set<Name> {
        self.names@.to_set()
    }
}

impl NameSet {
    pub fn new() -> (r: Self)
        ensures
            r@ == Set::<Name>::empty(),
    {
        let r = NameSet { names: Vec::new() };
        assert(r@ =~= Set::<Name>::empty());
        r
    }

    pub fn contains(&self, x: Name) -> (b: bool)
        ensures
            b == self@.contains(x),
    {
        let mut i = 0;
        while i < self.names.len()
            invariant
                i <= self.names.len(),
                forall|j: int| 0 <= j < i ==> self.names@[j] != x,
            decreases self.names.len() - i,
        {
            if self.names[i].same(x) {
                assert(self.names@[i as int] == x);
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn insert(&mut self, x: Name)
        ensures
            final(self)@ == old(self)@.insert(x),
    {
        proof {
            self.names@.lemma_push_to_set_commute(x);
        }
        self.names.push(x);
    }
}

impl Clone for NameSet {
    fn clone(&self) -> (r: Self)
        ensures
            r@ == self@,
    {
        let r = NameSet { names: self.names.clone() };
        assert(r.names@ =~= self.names@);
        r
    }
}

} // verus!
