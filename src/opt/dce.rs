//! Aggressive dead-code elimination. A register is live if some terminator reads it, or some
//! instruction writing a live register reads it. Every instruction writing a register that
//! isn't live is deleted. Liveness is per program, not per program point.
use crate::ir::tempasm::*;
#[cfg(verus_only)]
use crate::proof::tempasm::*;
use vstd::prelude::*;

verus! {

/// If `i` writes a live register, it reads only live registers.
spec fn instr_closed(i: Instr, live: Set<Reg>) -> bool {
    live.contains(i.dst()) ==> match i {
        Instr::Move { src, .. } => reads_in(src, live),
        Instr::Binop { lhs, rhs, .. } => reads_in(lhs, live) && reads_in(rhs, live),
    }
}

spec fn instrs_closed(is: Seq<Instr>, live: Set<Reg>) -> bool {
    forall|k: int| 0 <= k < is.len() ==> instr_closed(#[trigger] is[k], live)
}

/// Running both programs from registers that agree on `live`.
spec fn agree_on(live: Set<Reg>) -> RegRel {
    |l: Label, a: Map<Reg, i64>, b: Map<Reg, i64>| agree(live, a, b)
}

/// Nothing outside `live` can reach a terminator.
spec fn closed(blocks: Seq<BasicBlock>, live: Set<Reg>) -> bool {
    forall|l: int| 0 <= l < blocks.len() ==>
        term_reads_in(#[trigger] blocks[l].term, live) && instrs_closed(blocks[l].instrs@, live)
}

/// Make `o` read only live registers; `changed` if that grew `live`.
fn mark_op(o: &Operand, live: &mut RegSet) -> (changed: bool)
    requires old(live).depth() > 0,
    ensures
        final(live).depth() > 0,
        reads_in(*o, final(live)@),
        old(live)@ <= final(live)@,
        !changed ==> final(live)@ == old(live)@,
{
    match o {
        Operand::Temp(r) if !live.contains(r) => { live.insert(*r); true },
        _ => false,
    }
}

/// One marking sweep over `is`. If it adds nothing, `is` is closed under `live`.
fn mark_instrs(is: &Vec<Instr>, live: &mut RegSet) -> (changed: bool)
    requires old(live).depth() > 0,
    ensures
        final(live).depth() > 0,
        old(live)@ <= final(live)@,
        !changed ==> final(live)@ == old(live)@ && instrs_closed(is@, final(live)@),
{
    let mut changed = false;
    let mut i = 0;
    while i < is.len()
        invariant
            i <= is.len(),
            live.depth() > 0,
            old(live)@ <= live@,
            !changed ==> live@ == old(live)@ && instrs_closed(is@.take(i as int), live@),
        decreases is.len() - i,
    {
        let c = match &is[i] {
            Instr::Move { dst, src } => live.contains(dst) && mark_op(src, live),
            Instr::Binop { dst, lhs, rhs, .. } => live.contains(dst) && (mark_op(lhs, live) | mark_op(rhs, live)),
        };
        changed = changed || c;
        i += 1;
    }
    assert(is@.take(i as int) =~= is@);
    changed
}

/// The registers some terminator reads, closed under "an instruction writing a live register
/// reads only live registers". `None` if the fixpoint wasn't reached (it always is within
/// one pass per instruction, since a pass only adds something by visiting a new live write).
fn mark(p: &Program) -> (r: Option<RegSet>)
    ensures r matches Some(live) ==> closed(p.blocks@, live@),
{
    let mut live = RegSet::new();
    let mut passes: usize = 1;
    let mut i = 0;
    while i < p.blocks.len()
        invariant
            live.depth() > 0,
            forall|l: int| 0 <= l < i ==> term_reads_in(#[trigger] p.blocks@[l].term, live@),
        decreases p.blocks.len() - i,
    {
        match &p.blocks[i].term {
            Terminator::Ret(o) | Terminator::Branch(o, ..) => { mark_op(o, &mut live); },
            Terminator::Jump(..) => {},
        }
        passes = passes.saturating_add(p.blocks[i].instrs.len());
        i += 1;
    }
    while passes > 0
        invariant
            live.depth() > 0,
            forall|l: int| 0 <= l < p.blocks.len() ==> term_reads_in(#[trigger] p.blocks@[l].term, live@),
        decreases passes,
    {
        let mut changed = false;
        let mut i = 0;
        while i < p.blocks.len()
            invariant
                live.depth() > 0,
                forall|l: int| 0 <= l < p.blocks.len() ==> term_reads_in(#[trigger] p.blocks@[l].term, live@),
                !changed ==> forall|l: int| 0 <= l < i ==> instrs_closed(#[trigger] p.blocks@[l].instrs@, live@),
            decreases p.blocks.len() - i,
        {
            changed = mark_instrs(&p.blocks[i].instrs, &mut live) || changed;
            i += 1;
        }
        if !changed {
            return Some(live);
        }
        passes -= 1;
    }
    None
}

/// Running `i` on one side only (when it writes a dead register) or on both keeps `live` agreeing.
proof fn lemma_sweep_step(i: Instr, live: Set<Reg>, x: Map<Reg, i64>, y: Map<Reg, i64>)
    requires instr_closed(i, live), agree(live, x, y),
    ensures
        live.contains(i.dst()) ==> agree(live, i.step(x), i.step(y)),
        !live.contains(i.dst()) ==> agree(live, x, i.step(y)),
{
}

/// Delete the instructions of `b` that write a register outside `live`.
fn sweep_block(b: &mut BasicBlock, live: &RegSet)
    requires instrs_closed(old(b).instrs@, live@), term_reads_in(old(b).term, live@),
    ensures
        final(b).term == old(b).term,
        forall|l: Label| block_sim(*final(b), *old(b), agree_on(live@), l),
{
    let mut kept: Vec<Instr> = Vec::new();
    let mut i = 0;
    while i < b.instrs.len()
        invariant
            i <= b.instrs.len(),
            *b == *old(b),
            instrs_closed(b.instrs@, live@),
            forall|x: Map<Reg, i64>, y: Map<Reg, i64>|
                #![trigger exec_instrs(kept@, x), exec_instrs(b.instrs@.take(i as int), y)]
                agree(live@, x, y) ==> agree(live@, exec_instrs(kept@, x), exec_instrs(b.instrs@.take(i as int), y)),
        decreases b.instrs.len() - i,
    {
        let ghost k0 = kept@;
        let instr = b.instrs[i];
        let is_live = match &instr { Instr::Move { dst, .. } | Instr::Binop { dst, .. } => live.contains(dst) };
        if is_live {
            kept.push(instr);
        }
        proof {
            broadcast use lemma_tempasm_push, lemma_tempasm_take_step;
            assert forall|x: Map<Reg, i64>, y: Map<Reg, i64>| agree(live@, x, y) implies
                #[trigger] agree(live@, exec_instrs(kept@, x), exec_instrs(b.instrs@.take(i + 1), y)) by {
                lemma_sweep_step(instr, live@, exec_instrs(k0, x), exec_instrs(b.instrs@.take(i as int), y));
            }
        }
        i += 1;
    }
    assert(b.instrs@.take(i as int) =~= b.instrs@);
    b.instrs = kept;
}

pub fn dce(p: &mut Program)
    requires old(p).wf(),
    ensures final(p).wf() && forall|v: i64| old(p).returns(v) <==> final(p).returns(v),
{
    let live = match mark(p) {
        Some(live) => live,
        None => return,
    };
    let mut i = 0;
    while i < p.blocks.len()
        invariant
            p.blocks.len() == old(p).blocks.len(),
            closed(old(p).blocks@, live@),
            forall|l: int| 0 <= l < p.blocks.len() ==> if l < i {
                p.blocks@[l].term == old(p).blocks@[l].term
                    && block_sim(#[trigger] p.blocks@[l], old(p).blocks@[l], agree_on(live@), l as Label)
            } else {
                p.blocks@[l] == old(p).blocks@[l]
            },
        decreases p.blocks.len() - i,
    {
        sweep_block(&mut p.blocks[i], &live);
        i += 1;
    }
    proof { lemma_prog_sim(*p, *old(p), agree_on(live@)); }
}

} // verus!
