//! Proof machinery shared between passes. Nothing here is part of the trusted spec: the
//! definitions a reader must trust are `eval` and `wf` in `ir::ast` and `ir::tempasm`.
//!
//! - `ast`:     facts about source semantics: appending a statement
//! - `tempasm`: facts about target semantics: appending an instruction, and how `defined`
//!              (typechecking) agrees with the registers `exec_instrs` writes
pub mod ast;
pub mod tempasm;
