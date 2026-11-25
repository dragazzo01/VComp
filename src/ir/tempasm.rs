//! Target language: three-address code over virtual registers.
use std::fmt::{Display, Formatter, Result};
use vstd::prelude::*;

verus! {

/// Virtual register name.
pub type Reg = u64;
pub type Label = usize;

#[derive(Debug, PartialEq, Eq)]
pub enum Operand {
    Imm(i64),
    Temp(Reg),
}

impl Operand {
    pub open spec fn wf(&self, env: Set<Reg>) -> bool {
        match self {
            Self::Imm(..) => true,
            Self::Temp(t) => env.contains(*t),
        }
    }

    pub open spec fn eval(&self, env: Map<Reg, i64>) -> i64 {
        match self {
            Self::Imm(i) => *i,
            Self::Temp(t) => env.get(*t).unwrap_or(0),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Binop {
    Add,
    Mul,
}

impl Binop {
    /// The arithmetic is 64-bit two's complement, like the source language.
    pub open spec fn apply(self, a: i64, b: i64) -> i64 {
        match self {
            Binop::Add => a.wrapping_add(b),
            Binop::Mul => a.wrapping_mul(b),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Instr {
    Move { dst: Reg, src: Operand },
    Binop { dst: Reg, op: Binop, lhs: Operand, rhs: Operand },
}

impl Instr {
    /// The register this instruction writes.
    pub open spec fn dst(self) -> Reg {
        match self {
            Instr::Move { dst, .. } | Instr::Binop { dst, .. } => dst,
        }
    }

    /// Every operand reads a register in `env`.
    pub open spec fn wf(self, env: Set<Reg>) -> bool {
        match self {
            Instr::Move { src, .. } => src.wf(env),
            Instr::Binop { lhs, rhs, .. } => lhs.wf(env) && rhs.wf(env),
        }
    }

    pub open spec fn step(self, regs: Map<Reg, i64>) -> Map<Reg, i64> {
        match self {
            Instr::Move { dst, src } => regs.insert(dst, src.eval(regs)),
            Instr::Binop { dst, op, lhs, rhs } => regs.insert(dst, op.apply(lhs.eval(regs), rhs.eval(regs))),
        }
    }
}

/// The registers after running `p` from `regs`.
pub open spec fn exec_instrs(p: Seq<Instr>, regs: Map<Reg, i64>) -> Map<Reg, i64>
    decreases p.len(),
{
    if p.len() == 0 {
        regs
    } else {
        exec_instrs(p.drop_first(), p[0].step(regs))
    }
}

/// The registers defined after `p`, starting from `env`: the typechecking analogue of `exec_instrs`.
pub open spec fn defined(p: Seq<Instr>, env: Set<Reg>) -> Set<Reg>
    decreases p.len(),
{
    if p.len() == 0 {
        env
    } else {
        defined(p.drop_first(), env.insert(p[0].dst()))
    }
}

/// Every operand in `p` reads a register defined before it, starting from `env`.
pub open spec fn wf_instrs(p: Seq<Instr>, env: Set<Reg>) -> bool
    decreases p.len(),
{
    p.len() == 0 || (p[0].wf(env) && wf_instrs(p.drop_first(), env.insert(p[0].dst())))
}

#[derive(Debug, PartialEq, Eq)]
pub enum Terminator {
    Ret(Operand),
    Jump(Label),
    Branch(Operand, Label, Label)
}

impl Terminator {
    /// The labels control may transfer to.
    pub open spec fn targets(&self) -> Seq<Label> {
        match self {
            Self::Ret(..) => seq![],
            Self::Jump(l) => seq![*l],
            Self::Branch(_, t, e) => seq![*t, *e],
        }
    }

    /// Every operand reads a register in `env`. Label validity is checked by `Program::wf_with`.
    pub open spec fn wf(&self, env: Set<Reg>) -> bool {
        match self {
            Self::Ret(o) | Self::Branch(o, ..) => o.wf(env),
            Self::Jump(..) => true,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct BasicBlock {
    pub instrs: Vec<Instr>,
    pub term: Terminator
}

impl BasicBlock {
    /// The registers defined on leaving the block, given `env` on entry.
    pub open spec fn out(&self, env: Set<Reg>) -> Set<Reg> {
        defined(self.instrs@, env)
    }

    pub open spec fn wf(&self, env: Set<Reg>) -> bool {
        wf_instrs(self.instrs@, env) && self.term.wf(self.out(env))
    }
}

/// A compiled program: a control-flow graph whose entry is block 0.
#[derive(Debug, PartialEq, Eq)]
pub struct Program {
    pub blocks: Vec<BasicBlock>
}

impl Program {
    /// `ins[l]` is the set of registers guaranteed defined on entry to block `l`.
    /// Each block is wf under its entry set, and every edge `l -> s` targets a block
    /// whose entry set is covered by what `l` defines.
    pub open spec fn wf_with(&self, ins: Seq<Set<Reg>>) -> bool {
        &&& self.blocks.len() > 0
        &&& ins.len() == self.blocks.len()
        &&& ins[0] == Set::<Reg>::empty()
        &&& forall|l: int| 0 <= l < self.blocks.len() ==> #[trigger] self.blocks[l].wf(ins[l])
        &&& forall|l: int, k: int|
            0 <= l < self.blocks.len() && 0 <= k < self.blocks[l].term.targets().len() ==> {
                let s = #[trigger] self.blocks[l].term.targets()[k] as int;
                &&& 0 <= s < self.blocks.len()
                &&& ins[s].subset_of(self.blocks[l].out(ins[l]))
            }
    }

    pub open spec fn wf(&self) -> bool {
        exists|ins: Seq<Set<Reg>>| self.wf_with(ins)
    }

    /// Run from block `l`; each block transfer costs one unit of fuel.
    pub open spec fn run(&self, l: Label, regs: Map<Reg, i64>, fuel: nat) -> Option<i64>
        decreases fuel,
    {
        if fuel == 0 || l >= self.blocks.len() {
            None
        } else {
            let b = self.blocks[l as int];
            let r = exec_instrs(b.instrs@, regs);
            match b.term {
                Terminator::Ret(o) => Some(o.eval(r)),
                Terminator::Jump(t) => self.run(t, r, (fuel - 1) as nat),
                Terminator::Branch(c, t, e) =>
                    self.run(if c.eval(r) != 0 { t } else { e }, r, (fuel - 1) as nat),
            }
        }
    }

    pub open spec fn eval(&self, fuel: nat) -> Option<i64> {
        self.run(0, Map::empty(), fuel)
    }

    /// The program returns `v` (with enough fuel). A program that `returns` no value diverges.
    pub open spec fn returns(&self, v: i64) -> bool {
        exists|f: nat| #[trigger] self.eval(f) == Some(v)
    }
}

} // verus!
// Printing is plain Rust, outside `verus!`: it has no specs and Verus doesn't support `fmt`.
impl Display for Operand {
    fn fmt(&self, f: &mut Formatter) -> Result {
        match self {
            Self::Imm(c) => write!(f, "${c}"),
            Self::Temp(r) => write!(f, "r{r}"),
        }
    }
}

impl Display for Binop {
    fn fmt(&self, f: &mut Formatter) -> Result {
        match self {
            Self::Add => write!(f, "+"),
            Self::Mul => write!(f, "*"),
        }
    }
}

impl Display for Instr {
    fn fmt(&self, f: &mut Formatter) -> Result {
        match self {
            Self::Move { dst, src } => write!(f, "r{dst} <== {src}"),
            Self::Binop { dst, op, lhs, rhs } => write!(f, "r{dst} <== {lhs} {op} {rhs}"),
        }
    }
}

impl Display for Terminator {
    fn fmt(&self, f: &mut Formatter) -> Result {
        match self {
            Self::Ret(src) => write!(f, "ret {src}"),
            Self::Jump(l) => write!(f, "goto .L{l}"),
            Self::Branch(cond, lt, lf) => write!(f, "if {cond} goto .L{lt} else .L{lf}")
        }
    }
}

impl Display for Program {
    fn fmt(&self, f: &mut Formatter) -> Result {
        for (i, block) in self.blocks.iter().enumerate() {
            writeln!(f, ".L{i}:")?;
            for instr in &block.instrs {
                writeln!(f, "\t{instr}")?;
            }
            writeln!(f, "\t{}", block.term)?;
        }
        Ok(())
    } 
}
