//! Interned identifiers.
//!
//! The lexer interns each identifier's bytes once, and every later pass works with `Name`,
//! a small `Copy` key compared with `==`. The bytes are only needed again for messages,
//! via `Names::get` / `Names::display`.
//!
//! The field of `Name` is private, so other modules can't depend on how it's represented:
//! all they can do with one is compare it. Passes after the lexer only need that, so their
//! proofs don't care how interning works. The one thing the lexer's spec needs from
//! `Names` is that interning is injective (equal bytes get the same `Name`, and different
//! bytes get different ones). The table is a plain `Vec` searched linearly, because that
//! is easy to verify. Swap in a hash map later if it ever matters.
use std::fmt::{Display, Formatter, Result};
use vstd::prelude::*;
use crate::utils::scope_map::ScopeMap;
use crate::utils::scope_set::{Key, ScopeSet};

verus! {

/// An interned identifier. Only meaningful together with the `Names` that produced it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Name(usize);
pub type NameMap<T> = ScopeMap<Name, T>;
pub type NameSet = ScopeSet<Name>;

impl Key for Name {
    /// Equality with a spec. Use this instead of `==` in verified code: Verus doesn't know
    /// the derived `PartialEq` means mathematical equality.
    fn same(&self, other: &Self) -> (b: bool)
        ensures
            b == (self == other),
    {
        self.0 == other.0
    }
}

/// Interning table: `Name(i)` stands for `bytes[i]`, and the entries are all distinct.
#[derive(Debug, Default)]
pub struct Names {
    bytes: Vec<Vec<u8>>,
}

/// Byte-by-byte equality. Verus can't reason about `==` on slices directly.
fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a.len() == b.len(),
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

impl Names {
    pub fn new() -> Self {
        Names { bytes: Vec::new() }
    }

    /// Returns the `Name` for `s`, adding it if it's new.
    pub fn intern(&mut self, s: &[u8]) -> Name {
        let mut i = 0;
        while i < self.bytes.len()
            decreases self.bytes.len() - i,
        {
            if bytes_eq(self.bytes[i].as_slice(), s) {
                return Name(i);
            }
            i += 1;
        }
        self.bytes.push(vstd::slice::slice_to_vec(s));
        Name(i)
    }
}

} // verus!
// Only used for messages, so it stays outside `verus!` for now. Bringing it inside needs a
// spec saying when a `Name` is valid for this table (the indexing must be in bounds).
impl Names {
    /// The bytes `n` stands for. Panics if `n` came from a different table.
    pub fn get(&self, n: Name) -> &[u8] {
        &self.bytes[n.0]
    }

    /// Something that prints `n` as text, e.g. `format!("{}", names.display(x))`.
    pub fn display(&self, n: Name) -> NameDisplay<'_> {
        NameDisplay(self.get(n))
    }
}

pub struct NameDisplay<'a>(&'a [u8]);

impl Display for NameDisplay<'_> {
    fn fmt(&self, f: &mut Formatter) -> Result {
        // Identifiers are ASCII, so this never actually replaces anything.
        write!(f, "{}", String::from_utf8_lossy(self.0))
    }
}
