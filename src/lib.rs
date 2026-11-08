//! VComp: a compiler for a small C-like language, to be verified in Verus.
//!
//! Layout (currently unverified):
//! - `ir`:        IR definitions (`ast`: source AST, `tempasm`: three-address code)
//! - `frontend`:  `lexer` (bytes to tokens) and `parser` (tokens to `ir::ast::Program`)
//! - `translate`: passes between IRs (`compile`: `ast` to `tempasm`)
//! - `opt`:       optimizations (empty for now)
//! - `driver`:    the whole pipeline
pub mod driver;
pub mod frontend;
pub mod ir;
pub mod opt;
pub mod translate;

// Verus needs vstd imported somewhere in the crate, even with nothing to verify yet.
#[allow(unused_imports)]
use vstd::prelude::*;
