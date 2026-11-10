//! The whole pipeline: bytes to three-address code.
use crate::frontend::lexer::lex;
use crate::frontend::parser::parse;
use crate::ir::tempasm::Program;
use crate::translate::compile::{compile, CompileErr};

pub enum CompileError {
    /// Invalid token starting at this byte offset.
    Lex(usize),
    /// Syntax error at this byte offset (`at_end` if the input ended too early).
    Parse { byte: usize, at_end: bool },
    /// This variable is used before it is defined.
    Unbound(String),
    /// The program needs more than `Reg::MAX` registers.
    TooManyRegs,
}

pub fn compile_source(src: &[u8]) -> Result<Program, CompileError> {
    let (toks, pos, names) = lex(src).map_err(CompileError::Lex)?;
    let p = parse(&toks).map_err(|idx| match pos.get(idx) {
        Some(&byte) => CompileError::Parse {
            byte,
            at_end: false,
        },
        None => CompileError::Parse {
            byte: src.len(),
            at_end: true,
        },
    })?;
    compile(&p).map_err(|e| match e {
        CompileErr::Unbound(x) => CompileError::Unbound(names.display(x).to_string()),
        CompileErr::TooManyRegs => CompileError::TooManyRegs,
    })
}
