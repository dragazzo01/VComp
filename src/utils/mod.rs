//! Verified containers keyed by `Name`.
//!
//! They are plain `Vec`s searched linearly, not `HashMap`s or `HashSet`s: vstd only specifies
//! those under `obeys_key_model::<Name>()`, which would have to be assumed. Keys are compared
//! with `Name::same`, which is what ties exec equality to spec equality.
pub mod scope_map;
pub mod scope_set;
