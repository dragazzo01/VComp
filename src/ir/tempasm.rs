//! Target language: three-address code over virtual registers.
use std::fmt::{Display, Formatter, Result};
use vstd::prelude::*;

verus! {

/// Virtual register name.
pub type Reg = u64;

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
pub open spec fn exec_instrs(p: Seq<Instr>, regs: Map<Reg, i64>) -> Map<Reg, i64> {
    p.fold_left(regs, |m: Map<Reg, i64>, i: Instr| i.step(m))
}

/// The registers defined after `p`, starting from `env`: the typechecking analogue of `exec_instrs`.
pub open spec fn defined(p: Seq<Instr>, env: Set<Reg>) -> Set<Reg> {
    p.fold_left(env, |s: Set<Reg>, i: Instr| s.insert(i.dst()))
}

/// Every operand in `p` reads a register defined before it, starting from `env`.
pub open spec fn wf_instrs(p: Seq<Instr>, env: Set<Reg>) -> bool {
    forall|k: int| 0 <= k < p.len() ==> #[trigger] p[k].wf(defined(p.take(k), env))
}

#[derive(Debug, PartialEq, Eq)]
pub enum Terminator {
    Ret(Operand)
}

impl Terminator {
    pub open spec fn wf(&self, env: Set<Reg>) -> bool {
        match self {
            Self::Ret(o) => o.wf(env),
        }
    }

    pub open spec fn eval(&self, regs: Map<Reg, i64>) -> i64 {
        match self {
            Self::Ret(o) => o.eval(regs),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct BasicBlock {
    pub instrs: Vec<Instr>,
    pub term: Terminator
}

impl BasicBlock {
    pub open spec fn wf(&self, env: Set<Reg>) -> bool {
        wf_instrs(self.instrs@, env) && self.term.wf(defined(self.instrs@, env))
    }

    pub open spec fn eval(&self, regs: Map<Reg, i64>) -> i64 {
        self.term.eval(exec_instrs(self.instrs@, regs))
    }
}

/// A compiled program: for now a single basic block.
#[derive(Debug, PartialEq, Eq)]
pub struct Program {
    pub blocks: BasicBlock
}

impl Program {
    pub open spec fn wf(&self) -> bool {
        self.blocks.wf(Set::empty())
    }

    pub open spec fn eval(&self) -> i64 {
        self.blocks.eval(Map::empty())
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
        }
    }
}

impl Display for Program {
    fn fmt(&self, f: &mut Formatter) -> Result {
        for instr in &self.blocks.instrs {
            writeln!(f, "{instr}")?;
        }
        writeln!(f, "{}", self.blocks.term)
    } 
}
