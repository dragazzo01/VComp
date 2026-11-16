//! Proof machinery shared between passes. Nothing here is part of the trusted spec: the
//! definitions a reader must trust are `eval` and `wf` in `ir::ast` and `ir::tempasm`.
//!
//! - `ast`:     facts about source semantics
//! - `tempasm`: facts about target semantics: `exec_stms` composes over `+`, and `defined`
//!              (typechecking) agrees with the registers `exec_stms` writes
pub mod ast;
pub mod tempasm;
