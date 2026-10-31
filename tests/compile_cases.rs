//! Runs every `tests/cases/*.vc` file through the compiler, one test per file.
//!
//! Each file states its expected outcome on a line of the form
//!   `// expect: <integer>`  — compiles, and the code leaves that value on the stack
//!   `// expect: error`      — rejected by the front end
//!
//! For successful cases the compiled code is executed on a test-only stack machine
//! and also cross-checked against direct evaluation of the AST. These interpreters
//! use `i128` with checked arithmetic to mirror the spec's mathematical integers;
//! a case whose values exceed `i128` fails rather than silently wrapping.

use std::fs;
use std::path::{Path, PathBuf};

use libtest_mimic::{Arguments, Failed, Trial};

use vcomp::compile::compile;
use vcomp::parser::parse;
use vcomp::source::Expr;
use vcomp::target::Instr;

enum Expect {
    Value(i128),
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

fn eval(e: &Expr) -> Option<i128> {
    match e {
        Expr::Const(n) => Some(*n as i128),
        Expr::Add(a, b) => eval(a)?.checked_add(eval(b)?),
        Expr::Mul(a, b) => eval(a)?.checked_mul(eval(b)?),
    }
}

fn run(code: &[Instr]) -> Result<Vec<i128>, String> {
    let mut stack: Vec<i128> = Vec::new();
    for (pc, instr) in code.iter().enumerate() {
        match instr {
            Instr::Push(n) => stack.push(*n as i128),
            Instr::Add | Instr::Mul => {
                let (Some(b), Some(a)) = (stack.pop(), stack.pop()) else {
                    return Err(format!("stack underflow at pc {pc} ({instr:?})"));
                };
                let r = match instr {
                    Instr::Add => a.checked_add(b),
                    _ => a.checked_mul(b),
                };
                stack.push(r.ok_or_else(|| format!("i128 overflow at pc {pc}"))?);
            }
        }
    }
    Ok(stack)
}

fn check(path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let expect = read_expect(path, &src);
    let parsed = parse(&src);
    let (want, ast) = match (expect, parsed) {
        (Expect::Error, Err(_)) => return Ok(()),
        (Expect::Error, Ok(_)) => return Err("expected a parse error, but it parsed".into()),
        (Expect::Value(_), Err(e)) => return Err(format!("parse error at {}: {}", e.pos, e.msg)),
        (Expect::Value(v), Ok(ast)) => (v, ast),
    };
    let code = compile(&ast);
    let stack = run(&code)?;
    if stack != [want] {
        return Err(format!("expected final stack [{want}], got {stack:?}\ncode: {code:?}"));
    }
    if eval(&ast) != Some(want) {
        return Err(format!("source evaluation gave {:?}, expected {want}", eval(&ast)));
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
    assert!(!cases.is_empty(), "no test cases found in {}", dir.display());

    let trials = cases
        .into_iter()
        .map(|path| {
            let name = path.file_stem().unwrap().to_string_lossy().into_owned();
            Trial::test(name, move || check(&path).map_err(Failed::from))
        })
        .collect();
    libtest_mimic::run(&Arguments::from_args(), trials).exit();
}
