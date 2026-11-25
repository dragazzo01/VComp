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
//! interpreters mirror the Verus specs (`ir::ast` `step`/`eval`, `ir::tempasm` `step`/`run`):
//! values are `i64`, arithmetic wraps on overflow, and a condition is true when nonzero. They
//! are stricter than the specs in two ways: reading an undefined variable or register, falling
//! off the end without a return, or jumping to a missing block is reported as an error, where
//! the specs would return an unspecified value or 0; and each run gets a fixed step budget
//! (`FUEL`), so a program that loops forever fails the test instead of hanging it.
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

/// Steps either interpreter may take before giving up: AST statements, or tempasm blocks.
const FUEL: u64 = 1_000_000;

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

/// What running a statement did, as `ir::ast::Outcome` (running out of fuel is an `Err`).
enum Flow {
    Normal,
    Returned(i64),
}

fn burn(fuel: &mut u64) -> Result<(), String> {
    if *fuel == 0 {
        return Err(format!("ran out of fuel after {FUEL} steps"));
    }
    *fuel -= 1;
    Ok(())
}

fn eval_expr(e: &Expr, env: &HashMap<Name, i64>) -> Result<i64, String> {
    eval(e, env).ok_or_else(|| "read of an undefined variable".to_string())
}

/// Like the spec, every statement costs one unit of fuel, and so does each loop iteration.
/// Names declared in an inner scope aren't removed at its end, as in the spec: the source
/// has no shadowing, so they can't be read again.
fn exec_stmt(s: &Statement, env: &mut HashMap<Name, i64>, fuel: &mut u64) -> Result<Flow, String> {
    burn(fuel)?;
    match s {
        Statement::Decl(d) => {
            let v = eval_expr(&d.rhs, env)?;
            env.insert(d.name, v);
        }
        Statement::Assign(x, e) => {
            let v = eval_expr(e, env)?;
            env.insert(*x, v);
        }
        Statement::If(cond, then, els) => {
            if eval_expr(cond, env)? != 0 {
                return exec_stmt(then, env, fuel);
            } else if let Some(els) = els {
                return exec_stmt(els, env, fuel);
            }
        }
        Statement::While(cond, body) => {
            while eval_expr(cond, env)? != 0 {
                if let Flow::Returned(v) = exec_stmt(body, env, fuel)? {
                    return Ok(Flow::Returned(v));
                }
                burn(fuel)?;
            }
        }
        Statement::Block(body) => return exec_stmts(body, env, fuel),
        Statement::Return(e) => return Ok(Flow::Returned(eval_expr(e, env)?)),
    }
    Ok(Flow::Normal)
}

fn exec_stmts(stmts: &[Statement], env: &mut HashMap<Name, i64>, fuel: &mut u64) -> Result<Flow, String> {
    for s in stmts {
        if let Flow::Returned(v) = exec_stmt(s, env, fuel)? {
            return Ok(Flow::Returned(v));
        }
    }
    Ok(Flow::Normal)
}

fn eval_program(p: &ASTProgram) -> Result<i64, String> {
    match exec_stmts(&p.stmts, &mut HashMap::new(), &mut { FUEL })? {
        Flow::Returned(v) => Ok(v),
        Flow::Normal => Err("source program fell off the end without returning".into()),
    }
}

fn get(operand: &Operand, regs: &HashMap<u64, i64>) -> Result<i64, String> {
    match operand {
        Operand::Imm(i) => Ok(*i),
        Operand::Temp(t) => regs.get(t).copied().ok_or(format!("r{t} is not defined")),
    }
}

/// Runs the CFG from block 0. Like `Program::run`, each block entered costs one unit of fuel.
fn run(p: &Program) -> Result<i64, String> {
    let mut regs: HashMap<u64, i64> = HashMap::new();
    let mut fuel = FUEL;
    let mut label = 0;
    loop {
        burn(&mut fuel)?;
        let block = p.blocks.get(label).ok_or(format!(".L{label} does not exist"))?;
        for instr in block.instrs.iter() {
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
        label = match &block.term {
            Terminator::Ret(r) => return get(r, &regs),
            Terminator::Jump(l) => *l,
            Terminator::Branch(c, t, e) => if get(c, &regs)? != 0 { *t } else { *e },
        };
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
                | CompileError::NoReturn
                | CompileError::EarlyReturn,
            ),
        ) => return Ok(()),
        (_, Err(CompileError::TooManyRegs)) => return Err("ran out of registers".into()),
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
            return Err("not every path ends in `return`".into())
        }
        (Expect::Value(_), Err(CompileError::EarlyReturn)) => {
            return Err("statement after a `return`".into())
        }
        (Expect::Value(v), Ok(p)) => (v, p),
    };
    let got = run(&program).map_err(|e| format!("{e}\n{program}"))?;
    if got != want {
        return Err(format!(
            "expected {want}, program returned {got}\n{program}"
        ));
    }
    // Cross-check the source semantics on the parsed AST.
    let (toks, _, _) = lex(src.as_bytes()).map_err(|_| "lex failed on second pass")?;
    let ast = parse(&toks).map_err(|_| "parse failed on second pass")?;
    match eval_program(&ast) {
        Ok(v) if v == want => {}
        other => return Err(format!("source evaluation gave {other:?}, expected {want}")),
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
