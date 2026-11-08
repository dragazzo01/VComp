//! Target language: three-address code over virtual registers.
use std::fmt::{Display, Formatter, Result};
/// Virtual register name.
pub type Reg = u64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    Imm(i64),
    Temp(Reg),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Binop {
    Add,
    Mul
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Instr {
    Move { dst: Reg, src: Operand },
    Binop {dst : Reg, op: Binop, lhs: Operand, rhs: Operand},
    Ret (Operand),
}

/// A compiled program: straight-line code, then `ret ret`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub code: Vec<Instr>,
}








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
            Self::Move {dst, src} => write!(f, "r{dst} <== {src}"),
            Self::Binop {dst, op, lhs, rhs} => write!(f, "r{dst} <== {lhs} {op} {rhs}"),
            Self::Ret(src) => write!(f, "ret {src}")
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
