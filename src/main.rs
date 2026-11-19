use std::process::ExitCode;
use std::{env, fs};

use vcomp::driver::{compile_source, CompileError};

/// Converts a byte offset into a 1-based (line, column) pair for error messages.
fn line_col(src: &str, pos: usize) -> (usize, usize) {
    let before = &src[..pos.min(src.len())];
    let line = before.matches('\n').count() + 1;
    let col = before.len() - before.rfind('\n').map_or(0, |i| i + 1) + 1;
    (line, col)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let [_, path] = args.as_slice() else {
        eprintln!(
            "usage: {} <file.vc>",
            args.first().map_or("vcomp", String::as_str)
        );
        return ExitCode::from(2);
    };

    let src = match fs::read_to_string(path) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("error: cannot read {path}: {e}");
            return ExitCode::FAILURE;
        }
    };

    match compile_source(src.as_bytes()) {
        Ok(program) => {
            println!("{program}");
            ExitCode::SUCCESS
        }
        Err(err) => {
            let (byte, msg) = match err {
                CompileError::Lex(byte) => (byte, "invalid token".to_string()),
                CompileError::Parse { byte, at_end: true } => {
                    (byte, "unexpected end of input".to_string())
                }
                CompileError::Parse {
                    byte,
                    at_end: false,
                } => (byte, "syntax error".to_string()),
                CompileError::Unbound(name) => {
                    eprintln!("{path}: error: use of undefined variable `{name}`");
                    return ExitCode::FAILURE;
                }
                CompileError::AssignToImmutable(name) => {
                    eprintln!("{path}: error: cannot assign to `{name}`: it was not declared `mut`");
                    return ExitCode::FAILURE;
                }
                CompileError::Redeclared(name) => {
                    eprintln!("{path}: error: `{name}` is declared more than once");
                    return ExitCode::FAILURE;
                }
                CompileError::NoReturn => {
                    eprintln!("{path}: error: program must end with a single `return`");
                    return ExitCode::FAILURE;
                }
                CompileError::TooManyRegs => {
                    eprintln!("{path}: error: program needs too many registers");
                    return ExitCode::FAILURE;
                }
                CompileError::Unsupported => {
                    eprintln!("{path}: error: control flow is not supported yet");
                    return ExitCode::FAILURE;
                }
            };
            let (line, col) = line_col(&src, byte);
            eprintln!("{path}:{line}:{col}: error: {msg}");
            ExitCode::FAILURE
        }
    }
}
