//! Proof machinery shared between passes. Nothing here is part of the trusted spec: the
//! definitions a reader must trust are `eval` and `wf` in `ir::ast` and `ir::tempasm`.
//!
//! - `ast`:     facts about source semantics
//! - `tempasm`: facts about target semantics, including `exec`, a register-file semantics for
//!              straight-line code that composes over `+` (see `eval_lemma` for how it relates
//!              to `eval`)
pub mod ast;
pub mod tempasm;
