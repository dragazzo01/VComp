# VComp

A verified compiler for a small C-like language, written in [Verus](https://github.com/verus-lang/verus).

## Layout

- `src/source.rs`: source AST and spec semantics (`eval`)
- `src/target.rs`: target machine and spec semantics (`step`, `run`)
- `src/compile.rs`: executable `compile`, plus `theorem_compile_correct`
- `src/parser.rs`: text → `Expr` front end (ordinary Rust, not verified)
- `src/main.rs`: CLI driver, `vcomp <file.vc>` prints the compiled instructions (ordinary Rust, not verified)
- `tests/cases/*.vc`: end-to-end test programs, run by `tests/compile_cases.rs`

## Commands

```sh
cargo verus verify   # verify only
cargo verus build    # verify, then build target/debug/vcomp
cargo verus fmt      # format Verus code (needs verusfmt)
cargo run -- FILE.vc # compile FILE.vc without verifying (ghost code is erased)
cargo test           # run every tests/cases/*.vc file as its own test (`cargo test parens` filters)
```

## Test cases

Each `.vc` file contains a program and a line `// expect: <integer>` (it compiles and
the result is that value) or `// expect: error` (the front end rejects it). To add a
test, drop a new file in `tests/cases/`. No registration needed.

## Toolchain

- Verus `0.2026.10.26.d17fbd0`, installed at `~/.local/share/verus/verus-x86-linux`
  and symlinked into `~/.local/bin` (`verus`, `cargo-verus`)
- Rust `1.99.1` (Verus uses it on its own; it's installed through rustup)
- When you upgrade Verus, update the `vstd` version in `Cargo.toml` to match.
  `cargo verus new --lib tmp` shows which version to use.

Use [verus-analyzer](https://github.com/verus-lang/verus-analyzer) for editor
support. Plain rust-analyzer doesn't understand the `verus!` syntax.
