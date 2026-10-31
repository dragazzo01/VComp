use std::process::ExitCode;
use std::{env, fs};

use vcomp::compile::compile;
use vcomp::parser::parse;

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
        eprintln!("usage: {} <file.vc>", args.first().map_or("vcomp", String::as_str));
        return ExitCode::from(2);
    };

    let src = match fs::read_to_string(path) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("error: cannot read {path}: {e}");
            return ExitCode::FAILURE;
        }
    };

    let ast = match parse(&src) {
        Ok(ast) => ast,
        Err(e) => {
            let (line, col) = line_col(&src, e.pos);
            eprintln!("{path}:{line}:{col}: error: {}", e.msg);
            return ExitCode::FAILURE;
        }
    };

    for instr in compile(&ast) {
        println!("{instr:?}");
    }
    ExitCode::SUCCESS
}
