//! Target language: three-address code over virtual registers.
use std::fmt::{Display, Formatter, Result};
use vstd::prelude::*;

use crate::utils::scope_set::{Key, ScopeSet};
use crate::utils::scope_map::ScopeMap;

verus! {

/// Virtual register name.
pub type Reg = u64;
impl Key for Reg {
    /// Equality with a spec. Use this instead of `==` in verified code: Verus doesn't know
    /// the derived `PartialEq` means mathematical equality.
    fn same(&self, other: &Self) -> (b: bool)
        ensures
            b == (self == other),
    {
        self == other
    }
}
pub type RegSet = ScopeSet<Reg>;
pub type RegMap<T> = ScopeMap<Reg, T>;

pub type Label = usize;
impl Key for Label {
    /// Equality with a spec. Use this instead of `==` in verified code: Verus doesn't know
    /// the derived `PartialEq` means mathematical equality.
    fn same(&self, other: &Self) -> (b: bool)
        ensures
            b == (self == other),
    {
        self == other
    }
}
pub type LabelSet = ScopeSet<Label>;
pub type LabelMap<T> = ScopeMap<Label, T>;


#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Operand {
    Imm(i64),
    Temp(Reg),
}

impl Operand {
    /// A register that was never written reads as 0, so there is no def-before-use
    /// requirement: any operand is wf. (Lowering to real registers must zero-initialize
    /// any temp that is live on entry.)
    pub open spec fn eval(&self, env: Map<Reg, i64>) -> i64 {
        match self {
            Self::Imm(i) => *i,
            Self::Temp(t) => env.get(*t).unwrap_or(0),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

#[derive(Debug, PartialEq, Eq)]
pub enum Terminator {
    Ret(Operand),
    Jump(Label),
    Branch(Operand, Label, Label)
}

impl Terminator {
    /// Every label it may transfer to is one of the `n` blocks.
    pub open spec fn wf(&self, n: nat) -> bool {
        match self {
            Self::Ret(..) => true,
            Self::Jump(l) => *l < n,
            Self::Branch(_, t, e) => *t < n && *e < n,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct BasicBlock {
    pub instrs: Vec<Instr>,
    pub term: Terminator
}

/// A compiled program: a control-flow graph whose entry is block 0.
#[derive(Debug, PartialEq, Eq)]
pub struct Program {
    pub blocks: Vec<BasicBlock>
}

/// Every jump and branch in `blocks` targets one of them.
pub open spec fn labels_ok(blocks: Seq<BasicBlock>) -> bool {
    forall|l: int| 0 <= l < blocks.len() ==> #[trigger] blocks[l].term.wf(blocks.len())
}

impl Program {
    /// There is an entry block, and control never leaves the CFG.
    pub open spec fn wf(&self) -> bool {
        self.blocks.len() > 0 && labels_ok(self.blocks@)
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
