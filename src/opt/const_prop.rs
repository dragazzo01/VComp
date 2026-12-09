use crate::{ir::tempasm::*, proof::tempasm::{block_equiv, lemma_prog_equiv, prog_equiv, term_equiv}};
#[cfg(verus_only)]
use crate::proof::tempasm::*;
use vstd::prelude::*;

verus! {

closed spec fn stable(m: Map<Reg, Operand>) -> bool
{
    forall|r : Reg|  #[trigger] m.contains_key(r) ==> (match m[r] {
        Operand::Imm(..) => true,
        Operand::Temp(t) => t == r
    })
}

closed spec fn agrees(m: Map<Reg, Operand>, regs: Map<Reg, i64>) -> bool
{
    forall|r: Reg| #[trigger] m.contains_key(r) ==> m[r].eval(regs) == Operand::Temp(r).eval(regs)
}

fn replace_op(t: &Operand, map: &RegMap<Operand>) -> (r: Operand) 
    requires stable(map@)
    ensures  *t == r || r is Imm,
            forall|regs: Map<Reg, i64>|  #[trigger] agrees(map@, regs) ==> r.eval(regs) == t.eval(regs)
{
    match t {
        Operand::Temp(t) => {
            match map.get(t) {
                None => Operand::Temp(*t),
                Some(i) => i
            }
        }
        Operand::Imm(..) => *t,
    }
    
}

fn combine(op: &Binop, lhs: i64, rhs: i64) -> (r: Operand)
    ensures r == Operand::Imm(op.apply(lhs, rhs))
{
    let new = match op {
        Binop::Add => lhs.wrapping_add(rhs),
        Binop::Mul => lhs.wrapping_mul(rhs),
    };
    Operand::Imm(new)
}

//#[verifier::external_body]
fn prop_block(b: &mut BasicBlock)
    ensures block_equiv(*final(b), *old(b)),
{
    // Every value in `map` is either a constant `Imm(c)` or the identity `Temp(r)` for its own
    // key `r`. Neither mentions another register, so no entry goes stale when some other
    // register is reassigned. Every def overwrites its own `dst` entry.
    let mut map: RegMap<Operand> = RegMap::new();
    let mut i = 0;
    while i < b.instrs.len()
        invariant 0 <= i <= b.instrs@.len(), 
                  map.depth() > 0,
                  stable(map@),
                  forall|regs: Map<Reg, i64>| agrees(map@, #[trigger] exec_instrs(b.instrs@.take(i as int), regs)),
                  block_equiv(*b, *old(b))
        decreases b.instrs.len() - i,
    {
        let instr = &mut b.instrs[i];
        match &*instr {
            Instr::Move { dst, src } => {
                let new_src = replace_op(src, &map);
                match new_src {
                    Operand::Imm(..) => map.insert(*dst, new_src),
                    Operand::Temp(..) => map.insert(*dst, Operand::Temp(*dst)),
                }
                *instr = Instr::Move{dst: *dst, src : new_src};
            }
            Instr::Binop { dst, op, lhs, rhs} => {
                let new_lhs = replace_op(lhs, &map);
                let new_rhs = replace_op(rhs, &map);
                match (new_lhs, new_rhs) {
                    (Operand::Imm(lhs), Operand::Imm(rhs)) => {
                        let combined = combine(op, lhs, rhs);
                        map.insert(*dst, combined);
                        *instr = Instr::Move {dst: *dst, src: combined};
                    },
                    _ => {
                        map.insert(*dst, Operand::Temp(*dst));
                        *instr = Instr::Binop { dst: *dst, op: *op, lhs: new_lhs, rhs: new_rhs }
                    }
                }
            }
        }
        i += 1;
    }
    assert(b.instrs@.take(i as int) =~= b.instrs@);
    use Terminator::{Ret, Branch, Jump};
    b.term = match b.term {
        Ret(r) => Ret(replace_op(&r, &map)),
        Branch(cond, then, els) => Branch(replace_op(&cond, &map), then, els),
        Jump(l) => Jump(l),
    };
}

pub fn local_prop(p: &mut Program)
    requires old(p).wf()
    ensures final(p).wf() && forall|v: i64| old(p).returns(v) <==> final(p).returns(v)
{
    let mut i = 0;
    while i < p.blocks.len()
        invariant p.wf(),
                  prog_equiv(*p, *old(p))

        decreases p.blocks.len() - i,
    {
        let mut block = &mut p.blocks[i];
        let ghost old_block= *block;
        prop_block(&mut block);
        proof { lemma_block_equiv_targets(*block, old_block) }
        i += 1;
    }
    proof {lemma_prog_equiv(*p, *old(p));}
}
}