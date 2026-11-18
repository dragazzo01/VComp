//! Facts about three-address code semantics, independent of any particular pass.
// Everything here is ghost code, so the import only exists under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::tempasm::*;
use vstd::prelude::*;

verus! {

/// The registers after running `p` from an empty register file.
pub open spec fn exec(p: Seq<Instr>) -> Map<Reg, i64> {
    exec_instrs(p, Map::empty())
}

/// Appending an instruction: the registers and the defined set each take one more step,
/// and the result is well-formed when the new instruction is, against what's defined so far.
pub proof fn lemma_tempasm_push(p: Seq<Instr>, i: Instr, env: Set<Reg>, regs: Map<Reg, i64>)
    ensures
        defined(p.push(i), env) == defined(p, env).insert(i.dst()),
        exec_instrs(p.push(i), regs) == i.step(exec_instrs(p, regs)),
        wf_instrs(p.push(i), env) == (wf_instrs(p, env) && i.wf(defined(p, env))),
{
    assert(p.push(i).drop_last() =~= p);
    assert forall|k: int| 0 <= k <= p.len() implies #[trigger] p.push(i).take(k) == p.take(k) by {
        assert(p.push(i).take(k) =~= p.take(k));
    }
    assert(p.take(p.len() as int) =~= p);
    if wf_instrs(p.push(i), env) {
        assert(p.push(i)[p.len() as int].wf(defined(p.push(i).take(p.len() as int), env)));
        assert forall|k: int| 0 <= k < p.len() implies #[trigger] p[k].wf(defined(p.take(k), env)) by {
            assert(p.push(i)[k].wf(defined(p.push(i).take(k), env)));
        }
    }
}

/// Typechecking tracks execution: the registers `defined` after `p` are the ones it writes.
pub proof fn lemma_tempasm_defined_dom(p: Seq<Instr>, regs: Map<Reg, i64>)
    ensures
        defined(p, regs.dom()) == exec_instrs(p, regs).dom(),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_tempasm_defined_dom(p.drop_last(), regs);
        assert(p.drop_last().push(p.last()) =~= p);
        lemma_tempasm_push(p.drop_last(), p.last(), regs.dom(), regs);
        assert(p.last().step(exec_instrs(p.drop_last(), regs)).dom()
            =~= exec_instrs(p.drop_last(), regs).dom().insert(p.last().dst()));
    }
}

/// From an empty register file, `defined` is exactly what `exec` writes.
pub broadcast proof fn lemma_tempasm_defined_exec(p: Seq<Instr>)
    ensures
        #[trigger] defined(p, Set::empty()) == exec(p).dom(),
{
    lemma_tempasm_defined_dom(p, Map::empty());
    assert(Map::<Reg, i64>::empty().dom() =~= Set::<Reg>::empty());
}

} // verus!
