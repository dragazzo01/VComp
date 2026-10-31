use crate::source::*;
use crate::target::*;
use vstd::prelude::*;

verus! {

/// Spec-level description of the compiler's output.
pub open spec fn compile_spec(e: &Expr) -> Seq<Instr>
    decreases e,
{
    match e {
        Expr::Const(n) => seq![Instr::Push(*n)],
        Expr::Add(a, b) => compile_spec(a) + compile_spec(b) + seq![Instr::Add],
        Expr::Mul(a, b) => compile_spec(a) + compile_spec(b) + seq![Instr::Mul],
    }
}

/// Main correctness theorem: compiled code pushes exactly the source value.
pub proof fn theorem_compile_correct(e: &Expr, s: Seq<int>)
    ensures
        run(compile_spec(e), s) == s.push(eval(e)),
    decreases e,
{
    match e {
        Expr::Const(n) => {
            reveal_with_fuel(run, 2);
        },
        Expr::Add(a, b) | Expr::Mul(a, b) => {
            theorem_compile_correct(a, s);
            theorem_compile_correct(b, s.push(eval(a)));
            let op = if e is Add {
                Instr::Add
            } else {
                Instr::Mul
            };
            lemma_binop(a, b, op, s);
        },
    }
}

proof fn lemma_binop(a: &Expr, b: &Expr, op: Instr, s: Seq<int>)
    requires
        op is Add || op is Mul,
        run(compile_spec(a), s) == s.push(eval(a)),
        run(compile_spec(b), s.push(eval(a))) == s.push(eval(a)).push(eval(b)),
    ensures
        run(compile_spec(a) + compile_spec(b) + seq![op], s) == s.push(
            if op is Add {
                eval(a) + eval(b)
            } else {
                eval(a) * eval(b)
            },
        ),
{
    let (ca, cb) = (compile_spec(a), compile_spec(b));
    lemma_run_append(ca + cb, seq![op], s);
    lemma_run_append(ca, cb, s);
    reveal_with_fuel(run, 2);
    let st = s.push(eval(a)).push(eval(b));
    assert(st.subrange(0, st.len() - 2) =~= s);
}

/// The executable compiler, proven to produce `compile_spec(e)`.
pub fn compile(e: &Expr) -> (out: Vec<Instr>)
    ensures
        out@ == compile_spec(e),
    decreases e,
{
    match e {
        Expr::Const(n) => vec![Instr::Push(*n)],
        Expr::Add(a, b) => {
            let mut out = compile(a);
            let mut rhs = compile(b);
            out.append(&mut rhs);
            out.push(Instr::Add);
            out
        },
        Expr::Mul(a, b) => {
            let mut out = compile(a);
            let mut rhs = compile(b);
            out.append(&mut rhs);
            out.push(Instr::Mul);
            out
        },
    }
}

} // verus!
