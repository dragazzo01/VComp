//! VComp: a verified compiler for a small C-like language, written in Verus.
//!
//! Layout follows the usual verified-compiler structure:
//! - `source`:  source AST and its (spec-level) semantics
//! - `target`:  target machine and its (spec-level) semantics
//! - `compile`: the executable compiler plus the proof that it preserves semantics
//! - `parser`:  unverified front end from text to `source::Expr`

pub mod compile;
pub mod parser;
pub mod source;
pub mod target;
