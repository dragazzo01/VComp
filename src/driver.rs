//! The whole pipeline: bytes to three-address code.
//!
//! `compile_ast` carries the end-to-end guarantee: from a well-formed AST it only produces
//! well-formed programs with the same behavior (same return value, or both diverge). `typecheck` is what discharges `compile`'s
//! `requires p.wf()`. The lexer and parser aren't verified yet, so `compile_source` just
//! puts them (behind the `external_body` helper `frontend`) in front of `compile_ast`.
use crate::frontend::lexer::lex;
use crate::frontend::parser::parse;
use crate::frontend::typecheck::{typecheck, WFError};
use crate::ir::ast;
use crate::ir::name::{Name, Names};
use crate::ir::tempasm::Program;
use crate::translate::compile::{compile, CompileErr};

use vstd::prelude::*;

verus! {

pub enum CompileError {
    /// Invalid token starting at this byte offset.
    Lex(usize),
    /// Syntax error at this byte offset (`at_end` if the input ended too early).
    Parse { byte: usize, at_end: bool },
    /// This variable is used before it is defined.
    Unbound(String),
    /// This variable is assigned but wasn't declared `mut`.
    AssignToImmutable(String),
    /// This variable is declared twice (shadowing isn't supported).
    Redeclared(String),
    /// Some path through the program doesn't end in `return`.
    NoReturn,
    /// A statement follows one that always returns.
    EarlyReturn,
    /// The program needs more than `Reg::MAX` registers.
    TooManyRegs,
}

/// Source bytes to three-address code. No spec: lexing and parsing aren't verified.
pub fn compile_source(src: &[u8]) -> Result<Program, CompileError> {
    let (p, names) = frontend(src)?;
    compile_ast(&p, &names)
}

/// Every pass from the AST on. This is the end-to-end guarantee: grow it as passes are added.
pub fn compile_ast(ast: &ast::Program, names: &Names) -> (r: Result<Program, CompileError>)
    ensures
        ast.wf() ==> (r matches Ok(program) ==> {
            &&& program.wf()
            // Same behavior: each returns `v` iff the other does, so one diverges iff the other does.
            &&& forall|v: i64| ast.returns(v) <==> program.returns(v)
        }),
{
    if let Err(e) = typecheck(ast) {
        return Err(wf_error(names, e));
    }
    match compile(ast) {
        Ok(prog) => Ok(prog),
        Err(CompileErr::Unbound(x)) => Err(CompileError::Unbound(name_string(names, x))),
        Err(CompileErr::TooManyRegs) => Err(CompileError::TooManyRegs),
        Err(CompileErr::FallsOffEnd) => Err(CompileError::NoReturn),
    }
}

fn wf_error(names: &Names, e: WFError) -> CompileError {
    match e {
        WFError::UnknownName(x) => CompileError::Unbound(name_string(names, x)),
        WFError::AssignmentOfNonmutable(x) => CompileError::AssignToImmutable(name_string(names, x)),
        WFError::Redeclaration(x) => CompileError::Redeclared(name_string(names, x)),
        WFError::NoRet => CompileError::NoReturn,
        WFError::EarlyRet => CompileError::EarlyReturn,
    }
}

/// Lexing and parsing, unverified for now.
#[verifier::external_body]
fn frontend(src: &[u8]) -> Result<(ast::Program, Names), CompileError> {
    let (toks, pos, names) = lex(src).map_err(CompileError::Lex)?;
    let p = parse(&toks).map_err(|idx| match pos.get(idx) {
        Some(&byte) => CompileError::Parse { byte, at_end: false },
        None => CompileError::Parse { byte: src.len(), at_end: true },
    })?;
    Ok((p, names))
}

/// For error messages only.
#[verifier::external_body]
fn name_string(names: &Names, x: Name) -> String {
    names.display(x).to_string()
}

} // verus!
