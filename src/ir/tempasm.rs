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
            Self::Temp(t) => env[*t],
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
    Ret(Operand),
}

/// The registers after running one instruction from `regs`. `Ret` writes nothing.
pub open spec fn step(i: Instr, regs: Map<Reg, i64>) -> Map<Reg, i64> {
    match i {
        Instr::Move { dst, src } => regs.insert(dst, src.eval(regs)),
        Instr::Binop { dst, op, lhs, rhs } => regs.insert(dst, op.apply(lhs.eval(regs), rhs.eval(regs))),
        Instr::Ret(_) => regs,
    }
}

/// Runs `p` from `regs`, one `step` per instruction, and returns the operand of the first
/// `Ret`. Falling off the end returns 0 (well-formed programs always end in `Ret`).
pub open spec fn eval_stms(p: Seq<Instr>, regs: Map<Reg, i64>) -> i64
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else {
        match p.first() {
            Instr::Ret(ret) => ret.eval(regs),
            _ => eval_stms(p.drop_first(), step(p.first(), regs)),
        }
    }
}

/// A compiled program: straight-line code, then `ret ret`.
#[derive(Debug, PartialEq, Eq)]
pub struct Program {
    pub code: Vec<Instr>,
}

impl Program {
    pub open spec fn view(&self) -> Seq<Instr> {
        self.code@
    }

    pub open spec fn wf_instrs(p: Seq<Instr>, env: Set<Reg>) -> bool
        decreases p.len(),
    {
        if p.len() == 0 {
            true
        } else {
            match p.first() {
                Instr::Move { dst, src } => {
                    src.wf(env) && Self::wf_instrs(p.drop_first(), env.insert(dst))
                },
                Instr::Binop { dst, op: _, lhs, rhs } => {
                    lhs.wf(env) && rhs.wf(env) && Self::wf_instrs(p.drop_first(), env.insert(dst))
                },
                Instr::Ret(ret) => { ret.wf(env) && p.len() == 1 },
            }
        }
    }

    pub open spec fn wf(&self) -> bool {
        self@.len() > 0 && self@.last() is Ret && Self::wf_instrs(self@, Set::empty())
    }

    pub open spec fn eval(&self) -> i64 {
        eval_stms(self@, Map::empty())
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
            Self::Ret(src) => write!(f, "ret {src}"),
        }
    }
}

impl Display for Program {
    fn fmt(&self, f: &mut Formatter) -> Result {
        for instr in &self.code {
            writeln!(f, "{instr}")?;
        }
        Ok(())
    }
}
