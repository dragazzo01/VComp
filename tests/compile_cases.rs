//! Runs every `tests/cases/*.vc` file through the compiler, one test per file.
//!
//! Each file states its expected outcome on a line of the form
//!   `// expect: <integer>`  — compiles, and the program returns that value
//!   `// expect: error`      — rejected (lex, parse, or typecheck error)
//!
//! The harness goes through `driver::compile_source`, the same entry point as the CLI.
//!
//! For successful cases the compiled program is executed on a test-only three-address
//! interpreter and also cross-checked against direct evaluation of the source program. Both
//! interpreters mirror the Verus specs (`ir::ast` `eval`, `ir::tempasm` `step`/`eval`): values are
//! `i64` and arithmetic wraps on overflow. They are stricter than the specs in one way: reading
//! an undefined variable or register, or falling off the end without `ret`, is reported as an
//! error, where the specs would return an unspecified value or 0. Well-formed programs never
//! do either.
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

use libtest_mimic::{Arguments, Failed, Trial};

use vcomp::driver::{compile_source, CompileError};
use vcomp::frontend::lexer::lex;
use vcomp::frontend::parser::parse;
use vcomp::ir::ast::{Binop as ASTBinop, Expr, Program as ASTProgram, Statement};
use vcomp::ir::name::Name;
use vcomp::ir::tempasm::{Binop, Instr, Operand, Program, Terminator};
//use vstd::rwlock::RwLockToks::State;

enum Expect {
    Value(i64),
    Error,
}

fn read_expect(path: &Path, src: &str) -> Expect {
    let line = src
        .lines()
        .find_map(|l| l.trim().strip_prefix("// expect:"))
        .unwrap_or_else(|| panic!("{}: missing `// expect:` line", path.display()))
        .trim();
    match line {
        "error" => Expect::Error,
        n => Expect::Value(
            n.parse()
                .unwrap_or_else(|_| panic!("{}: bad expect value `{n}`", path.display())),
        ),
    }
}

fn eval(e: &Expr, env: &HashMap<Name, i64>) -> Option<i64> {
    match e {
        Expr::Const(n) => Some(*n),
        Expr::Var(x) => env.get(x).copied(),
        Expr::Binop(a, op, b) => {
            let a = eval(a, env)?;
            let b = eval(b, env)?;
            Some(match op {
                ASTBinop::Add => a.wrapping_add(b),
                ASTBinop::Mul => a.wrapping_mul(b),
            })
        }
    }
}

fn eval_program(p: &ASTProgram) -> Option<i64> {
    let mut env = HashMap::new();
    for s in &p.stmts {
        match s {
            Statement::Decl(d) => {
                let v = eval(&d.rhs, &env)?;
                env.insert(d.name, v);
            }
            Statement::Assign(x, e) => {
                let v = eval(e, &env)?;
                env.insert(*x, v);
            }
            Statement::Return(r) => {
                return eval(r, &env);
            }
            // No source semantics for control flow yet.
            Statement::If(..) | Statement::While(..) | Statement::Block(..) => return None,
        }
    }
    None
}

fn get(operand: &Operand, regs: &HashMap<u64, i64>) -> Result<i64, String> {
    match operand {
        Operand::Imm(i) => Ok(*i),
        Operand::Temp(t) => regs.get(t).copied().ok_or(format!("r{t} is not defined")),
    }
}

fn run(p: &Program) -> Result<i64, String> {
    let mut regs: HashMap<u64, i64> = HashMap::new();
    for instr in p.blocks.instrs.iter() {
        match instr {
            Instr::Move { dst, src } => {
                let v = get(src, &regs)?;
                regs.insert(*dst, v);
            }
            Instr::Binop { dst, lhs, op, rhs } => {
                let a = get(lhs, &regs)?;
                let b = get(rhs, &regs)?;
                let v = match op {
                    Binop::Add => a.wrapping_add(b),
                    Binop::Mul => a.wrapping_mul(b),
                };
                regs.insert(*dst, v);
            }
        };
    }
    match &p.blocks.term {
        Terminator::Ret(r) => get(r, &regs),
    }
}

fn check(path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let (want, program) = match (read_expect(path, &src), compile_source(src.as_bytes())) {
        (
            Expect::Error,
            Err(
                CompileError::Lex(_)
                | CompileError::Parse { .. }
                | CompileError::Unbound(_)
                | CompileError::AssignToImmutable(_)
                | CompileError::Redeclared(_)
                | CompileError::NoReturn,
            ),
        ) => return Ok(()),
        (_, Err(CompileError::TooManyRegs)) => return Err("ran out of registers".into()),
        (_, Err(CompileError::Unsupported)) => {
            return Err("control flow is not supported yet".into())
        }
        (Expect::Error, Ok(p)) => return Err(format!("expected an error, but it compiled:\n{p}")),
        (Expect::Value(_), Err(CompileError::Lex(b))) => {
            return Err(format!("lex error at byte {b}"))
        }
        (Expect::Value(_), Err(CompileError::Parse { byte, .. })) => {
            return Err(format!("parse error at byte {byte}"))
        }
        (Expect::Value(_), Err(CompileError::Unbound(name))) => {
            return Err(format!("undefined variable `{name}`"))
        }
        (Expect::Value(_), Err(CompileError::AssignToImmutable(name))) => {
            return Err(format!("assignment to non-`mut` `{name}`"))
        }
        (Expect::Value(_), Err(CompileError::Redeclared(name))) => {
            return Err(format!("`{name}` declared twice"))
        }
        (Expect::Value(_), Err(CompileError::NoReturn)) => {
            return Err("no single trailing `return`".into())
        }
        (Expect::Value(v), Ok(p)) => (v, p),
    };
    let got = run(&program)?;
    if got != want {
        return Err(format!(
            "expected {want}, program returned {got}\n{program}"
        ));
    }
    // Cross-check the source semantics on the parsed AST.
    let (toks, _, _) = lex(src.as_bytes()).map_err(|_| "lex failed on second pass")?;
    let ast = parse(&toks).map_err(|_| "parse failed on second pass")?;
    if eval_program(&ast) != Some(want) {
        return Err(format!(
            "source evaluation gave {:?}, expected {want}",
            eval_program(&ast)
        ));
    }
    Ok(())
}

fn main() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases");
    let mut cases: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("tests/cases directory")
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "vc"))
        .collect();
    cases.sort();
    assert!(
        !cases.is_empty(),
        "no test cases found in {}",
        dir.display()
    );

    let trials = cases
        .into_iter()
        .map(|path| {
            let name = path.file_stem().unwrap().to_string_lossy().into_owned();
            Trial::test(name, move || check(&path).map_err(Failed::from))
        })
        .collect();
    libtest_mimic::run(&Arguments::from_args(), trials).exit();
}
