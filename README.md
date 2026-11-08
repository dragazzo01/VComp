# VComp

A compiler for a small C-like language, to be verified in [Verus](https://github.com/verus-lang/verus).

## Pipeline

```
bytes --lexer--> tokens --parser--> SrcProgram --compile--> three-address code
```

Nothing is verified yet. Verus is set up (`vstd` dependency, `cargo verus`) so specs and
proofs can be added module by module.

- `src/lexer.rs`: bytes to tokens
- `src/parser.rs`: recursive-descent parser, tokens to `SrcProgram`
- `src/source.rs`: source AST
- `src/target.rs`: three-address code over virtual registers, and its printer
- `src/compile.rs`: `SrcProgram` to three-address code (also catches undefined variables)
- `src/driver.rs`: `compile_source`, the whole pipeline
- `src/main.rs`: CLI, `vcomp <file.vc>` prints the assembly
- `tests/cases/*.vc`: end-to-end test programs, run by `tests/compile_cases.rs`

## The language

```text
program := stmt* 'return' expr ';'
stmt    := 'let' 'mut'? IDENT '=' expr ';'
expr    := expr '+' term | term
term    := term '*' atom | atom
atom    := INT | IDENT | '(' expr ')'
```

Every value is an (unbounded) integer. A variable must be defined by an earlier `let`
before it is used, and a `let`'s right-hand side cannot see the name it defines. A later
`let` of the same name shadows the earlier one. `mut` is accepted, but it has no effect
until assignment exists.

```
$ cat tests/cases/shadowing.vc
let x = 5;
let x = x + 1;
let x = x * 2;
return x;
$ vcomp tests/cases/shadowing.vc
r0 <== 5
r1 <== 1
r2 <= r0 + r1
r3 <== 2
r4 <= r2 * r3
ret  r4
```

Each variable is the register that holds its value, so reading a variable emits no code.

## Commands

```sh
cargo verus verify   # verify only
cargo verus build    # verify, then build target/debug/vcomp
cargo verus fmt      # format Verus code (needs verusfmt)
cargo run -- FILE.vc # compile FILE.vc
cargo test           # run every tests/cases/*.vc file as its own test (`cargo test parens` filters)
```

## Test cases

Each `.vc` file contains a program and a line `// expect: <integer>` (it compiles and
the result is that value) or `// expect: error` (it's rejected with a lex, parse, or
undefined-variable error). To add a
test, drop a new file in `tests/cases/`. No registration needed.

## Toolchain

- Verus `0.2026.10.26.d17fbd0`, installed at `~/.local/share/verus/verus-x86-linux`
  and symlinked into `~/.local/bin` (`verus`, `cargo-verus`)
- Rust `1.99.1` (Verus uses it on its own; it's installed through rustup)
- When you upgrade Verus, update the `vstd` version in `Cargo.toml` to match.
  `cargo verus new --lib tmp` shows which version to use.

Use [verus-analyzer](https://github.com/verus-lang/verus-analyzer) for editor
support. Plain rust-analyzer doesn't understand the `verus!` syntax.
