//! Facts about three-address code semantics, independent of any particular pass.
// Everything here is ghost code, so the import only exists under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::tempasm::*;
use vstd::prelude::*;

verus! {
/// Running, defining, and checking `a + b` is doing `a`, then `b` from where `a` left off.
pub proof fn lemma_tempasm_compose(a: Seq<Instr>, b: Seq<Instr>, env: Set<Reg>, regs: Map<Reg, i64>)
    ensures
        exec_instrs(a + b, regs) == exec_instrs(b, exec_instrs(a, regs)),
        defined(a + b, env) == defined(b, defined(a, env)),
        wf_instrs(a + b, env) == (wf_instrs(a, env) && wf_instrs(b, defined(a, env))),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_tempasm_compose(a.drop_first(), b, env.insert(a[0].dst()), a[0].step(regs));
    }
}

/// Appending an instruction: the registers and the defined set each take one more step,
/// and the result is well-formed when the new instruction is, against what's defined so far.
pub proof fn lemma_tempasm_push(p: Seq<Instr>, i: Instr, env: Set<Reg>, regs: Map<Reg, i64>)
    ensures
        defined(p.push(i), env) == defined(p, env).insert(i.dst()),
        exec_instrs(p.push(i), regs) == i.step(exec_instrs(p, regs)),
        wf_instrs(p.push(i), env) == (wf_instrs(p, env) && i.wf(defined(p, env))),
{
    assert(p.push(i) =~= p + seq![i]);
    // Unfolding a one-instruction sequence takes two steps: the instruction, then the empty rest.
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
    reveal_with_fuel(defined, 2);
    reveal_with_fuel(exec_instrs, 2);
    reveal_with_fuel(wf_instrs, 2);
    lemma_tempasm_compose(p, seq![i], env, regs);
}

/// Typechecking tracks execution: the registers `defined` after `p` are the ones it writes.
pub proof fn lemma_tempasm_defined_dom(p: Seq<Instr>, regs: Map<Reg, i64>)
    ensures
        defined(p, regs.dom()) == exec_instrs(p, regs).dom(),
    decreases p.len(),
{
    if p.len() > 0 {
        assert(p[0].step(regs).dom() =~= regs.dom().insert(p[0].dst()));
        lemma_tempasm_defined_dom(p.drop_first(), p[0].step(regs));
    }
}

pub proof fn lemma_fuel_monotanicity(p: Program, l: Label, regs: Map<Reg, i64>, fuel: nat, fuel2: nat) 
    requires fuel <= fuel2
    ensures p.run(l, regs, fuel) matches Some(v) ==> p.run(l, regs, fuel2) == Some(v)
    decreases fuel
{
    if fuel > 0 && l < p.blocks.len() {
        let r = exec_instrs(p.blocks[l as int].instrs@, regs);
        match p.blocks[l as int].term {
            Terminator::Ret(..) => {},
            Terminator::Jump(t) => {
                lemma_fuel_monotanicity(p, t, r, (fuel - 1) as nat, (fuel2 - 1) as nat);
            },
            Terminator::Branch(c, t, e) => {
                let lnew = if c.eval(r) != 0 {t} else {e};
                lemma_fuel_monotanicity(p, lnew, r, (fuel - 1) as nat, (fuel2 - 1) as nat);
            },
        }
    }
}

} // verus!
