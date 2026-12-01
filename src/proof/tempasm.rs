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


/// Running from position `k` of block `l`: the rest of its instructions, then its terminator,
/// then on as `Program::run`. Each block transfer costs one unit of fuel.
pub open spec fn run_at(p: Program, l: Label, k: int, regs: Map<Reg, i64>, fuel: nat) -> Option<i64> {
    if fuel == 0 || l >= p.blocks.len() {
        None
    } else {
        let b = p.blocks[l as int];
        let r = exec_instrs(b.instrs@.skip(k), regs);
        match b.term {
            Terminator::Ret(o) => Some(o.eval(r)),
            Terminator::Jump(t) => p.run(t, r, (fuel - 1) as nat),
            Terminator::Branch(c, t, e) =>
                p.run(if c.eval(r) != 0 { t } else { e }, r, (fuel - 1) as nat),
        }
    }
}

/// Position `(l0, k0)` with registers `r0` leads to `(l1, k1)` with `r1` after exactly `c`
/// block transfers: whatever happens from there with `fuel` happens from here with `fuel + c`.
pub open spec fn reach(
    p: Program, l0: Label, k0: int, r0: Map<Reg, i64>, l1: Label, k1: int, r1: Map<Reg, i64>, c: nat,
) -> bool {
    forall|fuel: nat| #[trigger] run_at(p, l1, k1, r1, fuel) == run_at(p, l0, k0, r0, fuel + c)
}

/// Running from the start of a block is `Program::run`.
pub proof fn lemma_run_at_start(p: Program, l: Label, regs: Map<Reg, i64>, fuel: nat)
    ensures run_at(p, l, 0, regs, fuel) == p.run(l, regs, fuel),
{
    if l < p.blocks.len() {
        assert(p.blocks[l as int].instrs@.skip(0) =~= p.blocks[l as int].instrs@);
    }
}

pub proof fn lemma_reach_refl(p: Program, l: Label, k: int, r: Map<Reg, i64>)
    ensures reach(p, l, k, r, l, k, r, 0),
{
    assert forall|fuel: nat| #[trigger] run_at(p, l, k, r, fuel) == run_at(p, l, k, r, fuel + 0) by {}
}

pub proof fn lemma_reach_trans(
    p: Program, l0: Label, k0: int, r0: Map<Reg, i64>, l1: Label, k1: int, r1: Map<Reg, i64>,
    l2: Label, k2: int, r2: Map<Reg, i64>, c1: nat, c2: nat,
)
    requires
        reach(p, l0, k0, r0, l1, k1, r1, c1),
        reach(p, l1, k1, r1, l2, k2, r2, c2),
    ensures reach(p, l0, k0, r0, l2, k2, r2, c1 + c2),
{
    assert forall|fuel: nat| #[trigger] run_at(p, l2, k2, r2, fuel) == run_at(p, l0, k0, r0, fuel + (c1 + c2)) by {
        assert(run_at(p, l2, k2, r2, fuel) == run_at(p, l1, k1, r1, fuel + c2));
        assert(run_at(p, l1, k1, r1, (fuel + c2) as nat) == run_at(p, l0, k0, r0, (fuel + c2 + c1) as nat));
        assert(fuel + (c1 + c2) == fuel + c2 + c1);
    }
}

/// Straight-line code: running instructions `k0..k1` of block `l` takes no block transfer.
pub proof fn lemma_reach_instrs(p: Program, l: Label, k0: int, k1: int, regs: Map<Reg, i64>)
    requires
        l < p.blocks.len(),
        0 <= k0 <= k1 <= p.blocks[l as int].instrs@.len(),
    ensures
        reach(p, l, k0, regs, l, k1, exec_instrs(p.blocks[l as int].instrs@.subrange(k0, k1), regs), 0),
{
    let is = p.blocks[l as int].instrs@;
    let mid = is.subrange(k0, k1);
    assert(is.skip(k0) =~= mid + is.skip(k1));
    lemma_tempasm_compose(mid, is.skip(k1), Set::empty(), regs);
    assert forall|fuel: nat| #[trigger] run_at(p, l, k1, exec_instrs(mid, regs), fuel) == run_at(p, l, k0, regs, fuel + 0) by {}
}

/// The block a `jump` or `branch` transfers to, given the registers on leaving the block.
pub open spec fn next_label(t: Terminator, regs: Map<Reg, i64>) -> Label {
    match t {
        Terminator::Ret(..) => 0,
        Terminator::Jump(t) => t,
        Terminator::Branch(c, t, e) => if c.eval(regs) != 0 { t } else { e },
    }
}

/// From the end of block `l`, one transfer reaches the start of the block its terminator picks.
pub proof fn lemma_reach_term(p: Program, l: Label, regs: Map<Reg, i64>)
    requires
        l < p.blocks.len(),
        !(p.blocks[l as int].term is Ret),
    ensures
        reach(p, l, p.blocks[l as int].instrs@.len() as int, regs,
              next_label(p.blocks[l as int].term, regs), 0, regs, 1),
{
    let n = p.blocks[l as int].instrs@.len() as int;
    assert(p.blocks[l as int].instrs@.skip(n) =~= Seq::<Instr>::empty());
    let t = next_label(p.blocks[l as int].term, regs);
    assert forall|fuel: nat| #[trigger] run_at(p, t, 0, regs, fuel) == run_at(p, l, n, regs, fuel + 1) by {
        lemma_run_at_start(p, t, regs, fuel);
    }
}

/// `ret o` at the end of block `l` returns `o`'s value with one unit of fuel.
pub proof fn lemma_run_at_ret(p: Program, l: Label, regs: Map<Reg, i64>, o: Operand)
    requires
        l < p.blocks.len(),
        p.blocks[l as int].term == Terminator::Ret(o),
    ensures
        run_at(p, l, p.blocks[l as int].instrs@.len() as int, regs, 1) == Some(o.eval(regs)),
{
    let n = p.blocks[l as int].instrs@.len() as int;
    assert(p.blocks[l as int].instrs@.skip(n) =~= Seq::<Instr>::empty());
}

} // verus!
