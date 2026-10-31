use vstd::prelude::*;

verus! {

/// Target language: a simple stack machine.
#[derive(Debug)]
pub enum Instr {
    Push(i64),
    Add,
    Mul,
}

/// Single-step semantics. Stack underflow is a no-op, which keeps `run` total.
pub open spec fn step(i: Instr, s: Seq<int>) -> Seq<int> {
    match i {
        Instr::Push(n) => s.push(n as int),
        Instr::Add => if s.len() >= 2 {
            s.subrange(0, s.len() - 2).push(s[s.len() - 2] + s[s.len() - 1])
        } else {
            s
        },
        Instr::Mul => if s.len() >= 2 {
            s.subrange(0, s.len() - 2).push(s[s.len() - 2] * s[s.len() - 1])
        } else {
            s
        },
    }
}

pub open spec fn run(code: Seq<Instr>, s: Seq<int>) -> Seq<int>
    decreases code.len(),
{
    if code.len() == 0 {
        s
    } else {
        run(code.drop_first(), step(code[0], s))
    }
}

/// Running concatenated code is running each piece in sequence.
pub proof fn lemma_run_append(c1: Seq<Instr>, c2: Seq<Instr>, s: Seq<int>)
    ensures
        run(c1 + c2, s) == run(c2, run(c1, s)),
    decreases c1.len(),
{
    if c1.len() == 0 {
        assert(c1 + c2 =~= c2);
    } else {
        assert((c1 + c2).drop_first() =~= c1.drop_first() + c2);
        lemma_run_append(c1.drop_first(), c2, step(c1[0], s));
    }
}

} // verus!
