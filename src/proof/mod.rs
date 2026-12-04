//! Proof machinery shared between passes. Nothing here is part of the trusted spec: the
//! definitions a reader must trust are `eval` and `wf` in `ir::ast` and `ir::tempasm`.
//!
//! - `ast`:     facts about source semantics: appending a statement
//! - `tempasm`: facts about target semantics: composing and appending instructions, and
//!              running from a position inside a block (`run_at`, `reach`)
pub mod ast;
pub mod tempasm;
