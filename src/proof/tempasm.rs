//! Facts about three-address code semantics, independent of any particular pass.
// Everything here is ghost code, so the import only exists under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::tempasm::*;
use vstd::prelude::*;

verus! {

/// The registers after running `p` from an empty register file (see `ir::tempasm::exec_stms`).
pub open spec fn exec(p: Seq<Instr>) -> Map<Reg, i64> {
    exec_stms(p, Map::empty())
}

/// Running `a + b` is running `a`, then `b`.
pub proof fn compose_lemma(a: Seq<Instr>, b: Seq<Instr>, m: Map<Reg, i64>)
    ensures
        exec_stms(a + b, m) =~= exec_stms(b, exec_stms(a, m)),
    decreases a.len(),
{
    if a.len() > 0 {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        compose_lemma(a.drop_first(), b, step(a.first(), m));
    }
}

/// Well-formedness splits over `a + b`: `b` is checked against the registers `defined` after `a`.
pub proof fn wf_compose_lemma(a: Seq<Instr>, b: Seq<Instr>, env: Set<Reg>)
    ensures
        wf_instrs(a + b, env) == (wf_instrs(a, env) && wf_instrs(b, defined(a, env))),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        match a.first() {
            Instr::Move { dst, .. } | Instr::Binop { dst, .. } => {
                wf_compose_lemma(a.drop_first(), b, env.insert(dst));
            },
        }
    }
}

/// Typechecking tracks `exec_stms`: the registers `defined` after `p` are the ones it writes.
pub proof fn lemma_defined(p: Seq<Instr>, m: Map<Reg, i64>)
    ensures
        defined(p, m.dom()) == exec_stms(p, m).dom(),
    decreases p.len(),
{
    if p.len() > 0 {
        match p.first() {
            Instr::Move { dst, .. } | Instr::Binop { dst, .. } => {
                assert(step(p.first(), m).dom() =~= m.dom().insert(dst));
            },
        }
        lemma_defined(p.drop_first(), step(p.first(), m));
    }
}

/// Running a single instruction is one `step`.
pub proof fn lemma_exec_single(i: Instr, m: Map<Reg, i64>)
    ensures
        exec_stms(seq![i], m) == step(i, m),
{
    // The tail after the one instruction is empty, so the second unfolding hits the base case.
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
    reveal_with_fuel(exec_stms, 2);
}

/// Well-formedness of a single instruction is just its operands being defined.
pub proof fn lemma_wf_single(i: Instr, s: Set<Reg>)
    ensures
        wf_instrs(seq![i], s) == match i {
            Instr::Move { dst: _, src } => src.wf(s),
            Instr::Binop { dst: _, op: _, lhs, rhs } => lhs.wf(s) && rhs.wf(s),
        },
{
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
    reveal_with_fuel(wf_instrs, 2);
}

/// `wf_instrs(code, Set::empty())` checks against `exec(..)` started from the empty map.
pub proof fn lemma_empty_dom()
    ensures
        Map::<Reg, i64>::empty().dom() == Set::<Reg>::empty(),
{
    assert(Map::<Reg, i64>::empty().dom() =~= Set::<Reg>::empty());
}

/// Appending one instruction to code run from the empty register file: it runs as one more
/// `step`, and it is well-formed when its operands read registers the code already wrote.
pub proof fn lemma_push(code: Seq<Instr>, i: Instr)
    ensures
        exec(code.push(i)) == step(i, exec(code)),
        wf_instrs(code.push(i), Set::empty()) == (wf_instrs(code, Set::empty()) && match i {
            Instr::Move { dst: _, src } => src.wf(exec(code).dom()),
            Instr::Binop { dst: _, op: _, lhs, rhs } => lhs.wf(exec(code).dom()) && rhs.wf(
                exec(code).dom(),
            ),
        }),
{
    assert(code.push(i) =~= code + seq![i]);
    compose_lemma(code, seq![i], Map::empty());
    lemma_exec_single(i, exec(code));
    wf_compose_lemma(code, seq![i], Set::empty());
    lemma_wf_single(i, defined(code, Set::empty()));
    lemma_defined(code, Map::empty());
    lemma_empty_dom();
}

} // verus!
