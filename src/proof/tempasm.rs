//! Facts about three-address code semantics, independent of any particular pass.
// Everything here is ghost code, so the import only exists under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::tempasm::*;
use vstd::prelude::*;

verus! {

/// The registers after running `p` from `regs`, stopping at the first `Ret`.
pub open spec fn exec_stms(p: Seq<Instr>, regs: Map<Reg, i64>) -> Map<Reg, i64>
    decreases p.len(),
{
    if p.len() == 0 {
        regs
    } else {
        match p.first() {
            Instr::Ret(_) => regs,
            _ => exec_stms(p.drop_first(), step(p.first(), regs)),
        }
    }
}

/// The registers after running `p` from an empty register file.
pub open spec fn exec(p: Seq<Instr>) -> Map<Reg, i64> {
    exec_stms(p, Map::empty())
}

/// `s` is straight-line code with no `Ret` in it.
pub open spec fn no_return(s: Seq<Instr>) -> bool {
    forall|i| 0 <= i < s.len() ==> !(s[i] is Ret)
}

/// Running `a + b` is running `a`, then `b`.
pub proof fn compose_lemma(a: Seq<Instr>, b: Seq<Instr>, m: Map<Reg, i64>)
    requires
        no_return(a),
    ensures
        exec_stms(a + b, m) =~= exec_stms(b, exec_stms(a, m)),
    decreases a.len(),
{
    if a.len() > 0 {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        compose_lemma(a.drop_first(), b, step(a.first(), m));
    }
}

/// Well-formedness splits over `a + b` the same way `exec_stms` does: `b` is checked
/// against the registers defined after running `a`, which are exactly `exec_stms(a, m).dom()`.
pub proof fn wf_compose_lemma(a: Seq<Instr>, b: Seq<Instr>, m: Map<Reg, i64>)
    requires
        no_return(a),
    ensures
        Program::wf_instrs(a + b, m.dom()) == (Program::wf_instrs(a, m.dom())
            && Program::wf_instrs(b, exec_stms(a, m).dom())),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        match a.first() {
            Instr::Move { dst, .. } | Instr::Binop { dst, .. } => {
                assert(step(a.first(), m).dom() =~= m.dom().insert(dst));
            },
            Instr::Ret(_) => {},
        }
        wf_compose_lemma(a.drop_first(), b, step(a.first(), m));
    }
}

/// `eval` of straight-line code followed by `ret e` is `e` read from the registers `exec` gives.
pub proof fn eval_lemma(a: Seq<Instr>, e: Operand, m: Map<Reg, i64>)
    requires
        no_return(a),
    ensures
        eval_stms(a.push(Instr::Ret(e)), m) == e.eval(exec_stms(a, m)),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a.push(Instr::Ret(e)).drop_first() =~= a.drop_first().push(Instr::Ret(e)));
        eval_lemma(a.drop_first(), e, step(a.first(), m));
    }
}

/// Running a single non-`Ret` instruction is one `step`.
pub proof fn lemma_exec_single(i: Instr, m: Map<Reg, i64>)
    requires
        !(i is Ret),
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
        Program::wf_instrs(seq![i], s) == match i {
            Instr::Move { dst: _, src } => src.wf(s),
            Instr::Binop { dst: _, op: _, lhs, rhs } => lhs.wf(s) && rhs.wf(s),
            Instr::Ret(o) => o.wf(s),
        },
{
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
    reveal_with_fuel(Program::wf_instrs, 2);
}

/// `wf_instrs(code, Set::empty())` checks against `exec(..)` started from the empty map.
pub proof fn lemma_empty_dom()
    ensures
        Map::<Reg, i64>::empty().dom() == Set::<Reg>::empty(),
{
    assert(Map::<Reg, i64>::empty().dom() =~= Set::<Reg>::empty());
}

} // verus!
