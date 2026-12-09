//! Facts about three-address code semantics, independent of any particular pass.
// Everything here is ghost code, so the import only exists under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::tempasm::*;
use vstd::prelude::*;

verus! {
/// Running `a + b` is running `a`, then `b` from where `a` left off.
pub proof fn lemma_tempasm_compose(a: Seq<Instr>, b: Seq<Instr>, regs: Map<Reg, i64>)
    ensures
        exec_instrs(a + b, regs) == exec_instrs(b, exec_instrs(a, regs)),
    decreases a.len(),
{
    if a.len() == 0 {
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_tempasm_compose(a.drop_first(), b, a[0].step(regs));
    }
}

/// Appending an instruction: the registers take one more step.
pub broadcast proof fn lemma_tempasm_push(p: Seq<Instr>, i: Instr, regs: Map<Reg, i64>)
    ensures
        #[trigger] exec_instrs(p.push(i), regs) == i.step(exec_instrs(p, regs)),
{
    assert(p.push(i) =~= p + seq![i]);
    // Unfolding a one-instruction sequence takes two steps: the instruction, then the empty rest.
    reveal_with_fuel(exec_instrs, 2);
    lemma_tempasm_compose(p, seq![i], regs);
}

/// Running one more instruction of `p`: the registers take one more step.
pub broadcast proof fn lemma_tempasm_take_step(p: Seq<Instr>, i: int, regs: Map<Reg, i64>)
    requires 0 <= i < p.len(),
    ensures #[trigger] exec_instrs(p.take(i + 1), regs) == p[i].step(exec_instrs(p.take(i), regs)),
{
    assert(p.take(i + 1) =~= p.take(i).push(p[i]));
    lemma_tempasm_push(p.take(i), p[i], regs);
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

/// More fuel never changes a result from a position, as for `Program::run`.
pub proof fn lemma_run_at_mono(p: Program, l: Label, k: int, regs: Map<Reg, i64>, fuel: nat, fuel2: nat)
    requires fuel <= fuel2,
    ensures run_at(p, l, k, regs, fuel) matches Some(v) ==> run_at(p, l, k, regs, fuel2) == Some(v),
{
    if fuel > 0 && l < p.blocks.len() {
        let r = exec_instrs(p.blocks[l as int].instrs@.skip(k), regs);
        let t = next_label(p.blocks[l as int].term, r);
        lemma_fuel_monotanicity(p, t, r, (fuel - 1) as nat, (fuel2 - 1) as nat);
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
    lemma_tempasm_compose(mid, is.skip(k1), regs);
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
}



pub open spec fn term_equiv(n: Terminator, o: Terminator, r: Map<Reg, i64>) -> bool {
    match (n, o) {
        (Terminator::Ret(a), Terminator::Ret(b)) => a.eval(r) == b.eval(r),
        (Terminator::Jump(a), Terminator::Jump(b)) => a == b,
        (Terminator::Branch(c1, t1, e1), Terminator::Branch(c2, t2, e2)) =>
            t1 == t2 && e1 == e2 && c1.eval(r) == c2.eval(r),
        _ => false,
    }
}

pub open spec fn block_equiv(n: BasicBlock, o: BasicBlock) -> bool {
    forall|regs: Map<Reg, i64>| {
        let r = #[trigger] exec_instrs(o.instrs@, regs);
        exec_instrs(n.instrs@, regs) == r && term_equiv(n.term, o.term, r)
    }
}

pub open spec fn prog_equiv(n: Program, o: Program) -> bool {
    &&& n.blocks.len() == o.blocks.len()
    &&& forall|l: int| 0 <= l < o.blocks.len() ==>
            block_equiv(#[trigger] n.blocks[l], o.blocks[l])
}

pub proof fn lemma_block_equiv_targets(n: BasicBlock, o: BasicBlock)
    requires block_equiv(n, o)
    ensures forall|l : nat| o.term.wf(l) ==>  #[trigger] n.term.wf(l)
{
    assert(term_equiv(n.term, o.term, exec_instrs(o.instrs@, Map::empty())));
}

/// A block-local rewrite is a simulation that keeps the registers equal.
pub proof fn lemma_prog_equiv(n: Program, o: Program)
    requires prog_equiv(n, o),
    ensures forall|v: i64| n.returns(v) <==> o.returns(v),
{
    let eq = |l: Label, a: Map<Reg, i64>, b: Map<Reg, i64>| a == b;
    assert forall|l: int| 0 <= l < o.blocks.len() implies #[trigger] block_sim(n.blocks[l], o.blocks[l], eq, l as Label) by {
        assert forall|a: Map<Reg, i64>, b: Map<Reg, i64>| #[trigger] eq(l as Label, a, b) implies
            exec_instrs(n.blocks[l].instrs@, a) == exec_instrs(o.blocks[l].instrs@, b) by {}
    }
    lemma_prog_sim(n, o, eq);
}

/// `a` and `b` give every register in `live` the same value.
pub open spec fn agree(live: Set<Reg>, a: Map<Reg, i64>, b: Map<Reg, i64>) -> bool {
    forall|r: Reg| #[trigger] live.contains(r) ==> Operand::Temp(r).eval(a) == Operand::Temp(r).eval(b)
}

/// `o` reads no register outside `live`.
pub open spec fn reads_in(o: Operand, live: Set<Reg>) -> bool {
    o matches Operand::Temp(r) ==> live.contains(r)
}

pub open spec fn term_reads_in(t: Terminator, live: Set<Reg>) -> bool {
    match t {
        Terminator::Ret(o) | Terminator::Branch(o, ..) => reads_in(o, live),
        Terminator::Jump(..) => true,
    }
}

/// A relation between the registers of the new and the old program on entry to block `l`.
#[cfg(verus_only)]
pub type RegRel = spec_fn(Label, Map<Reg, i64>, Map<Reg, i64>) -> bool;

/// Entering block `l` of both programs with related registers, `n` and `o` both return the
/// same value, or both transfer to the same block with related registers.
pub open spec fn block_sim(n: BasicBlock, o: BasicBlock, inv: RegRel, l: Label) -> bool {
    forall|a: Map<Reg, i64>, b: Map<Reg, i64>| #[trigger] inv(l, a, b) ==> {
        let (ra, rb) = (exec_instrs(n.instrs@, a), exec_instrs(o.instrs@, b));
        match (n.term, o.term) {
            (Terminator::Ret(x), Terminator::Ret(y)) => x.eval(ra) == y.eval(rb),
            (Terminator::Ret(..), _) | (_, Terminator::Ret(..)) => false,
            _ => next_label(n.term, ra) == next_label(o.term, rb) && inv(next_label(o.term, rb), ra, rb),
        }
    }
}

/// `n` simulates `o` block by block, starting from related (empty) registers.
pub open spec fn prog_sim(n: Program, o: Program, inv: RegRel) -> bool {
    &&& n.blocks.len() == o.blocks.len()
    &&& inv(0, Map::empty(), Map::empty())
    &&& forall|l: int| 0 <= l < o.blocks.len() ==> block_sim(#[trigger] n.blocks[l], o.blocks[l], inv, l as Label)
}

proof fn lemma_run_sim(n: Program, o: Program, inv: RegRel, l: Label, a: Map<Reg, i64>, b: Map<Reg, i64>, fuel: nat)
    requires prog_sim(n, o, inv), inv(l, a, b),
    ensures n.run(l, a, fuel) == o.run(l, b, fuel),
    decreases fuel,
{
    if fuel > 0 && l < n.blocks.len() && !(o.blocks[l as int].term is Ret) {
        let rb = exec_instrs(o.blocks[l as int].instrs@, b);
        lemma_run_sim(n, o, inv, next_label(o.blocks[l as int].term, rb),
            exec_instrs(n.blocks[l as int].instrs@, a), rb, (fuel - 1) as nat);
    }
}

pub proof fn lemma_prog_sim(n: Program, o: Program, inv: RegRel)
    requires prog_sim(n, o, inv),
    ensures forall|v: i64| n.returns(v) <==> o.returns(v),
{
    assert forall|f: nat| #![trigger n.eval(f)] #![trigger o.eval(f)] n.eval(f) == o.eval(f) by {
        lemma_run_sim(n, o, inv, 0, Map::empty(), Map::empty(), f);
    }
}

} // verus!
