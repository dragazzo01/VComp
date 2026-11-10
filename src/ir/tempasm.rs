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

#[derive(Debug, PartialEq, Eq)]
pub enum Instr {
    Move { dst: Reg, src: Operand },
    Binop { dst: Reg, op: Binop, lhs: Operand, rhs: Operand },
    Ret(Operand),
}

// Represents entire register map after preforming a sequence of instructions
pub open spec fn exec_stms(p: Seq<Instr>, env: Map<Reg, i64>) -> Map<Reg, i64>
    decreases p.len(),
{
    if p.len() == 0 {
        env
    } else {
        match p.first() {
            Instr::Move { dst, src } => { exec_stms(p.drop_first(), env.insert(dst, src.eval(env)))
            },
            Instr::Binop { dst, op, lhs, rhs } => {
                let a = lhs.eval(env);
                let b = rhs.eval(env);
                let v = match op {
                    Binop::Add => a.wrapping_add(b),
                    Binop::Mul => a.wrapping_mul(b),
                };
                exec_stms(p.drop_first(), env.insert(dst, v))
            },
            Instr::Ret(_) => { env },
        }
    }
}

pub open spec fn exec(p: Seq<Instr>) -> Map<Reg, i64> {
    exec_stms(p, Map::empty())
}

pub open spec fn eval_stms(p: Seq<Instr>, env: Map<Reg, i64>) -> i64
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else {
        match p.first() {
            Instr::Move { dst, src } => { eval_stms(p.drop_first(), env.insert(dst, src.eval(env)))
            },
            Instr::Binop { dst, op, lhs, rhs } => {
                let a = lhs.eval(env);
                let b = rhs.eval(env);
                let v = match op {
                    Binop::Add => a.wrapping_add(b),
                    Binop::Mul => a.wrapping_mul(b),
                };
                eval_stms(p.drop_first(), env.insert(dst, v))
            },
            Instr::Ret(ret) => { ret.eval(env) },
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

    pub proof fn compose_lemma(a: Seq<Instr>, b: Seq<Instr>, m: Map<Reg, i64>)
        requires
            forall|i| 0 <= i < a.len() ==> !(a[i] is Ret),
        ensures
            exec_stms(a + b, m) =~= exec_stms(b, exec_stms(a, m)),
        decreases a.len(),
    {
        if a.len() == 0 {
            ()
        } else {
            assert((a + b).drop_first() =~= a.drop_first() + b);
            match a.first() {
                Instr::Move { dst, src } => {
                    let mnew = m.insert(dst, src.eval(m));
                    Self::compose_lemma(a.drop_first(), b, mnew);
                },
                Instr::Binop { dst, op, lhs, rhs } => {
                    let l = lhs.eval(m);
                    let r = rhs.eval(m);
                    let v = match op {
                        Binop::Add => l.wrapping_add(r),
                        Binop::Mul => l.wrapping_mul(r),
                    };
                    let mnew = m.insert(dst, v);
                    Self::compose_lemma(a.drop_first(), b, mnew);
                },
                Instr::Ret(_) => (),
            }
        }

    }

    /// Well-formedness splits over `a + b` the same way `exec_stms` does: `b` is checked
    /// against the registers defined after running `a`, which are exactly `exec_stms(a, m).dom()`.
    pub proof fn wf_compose_lemma(a: Seq<Instr>, b: Seq<Instr>, m: Map<Reg, i64>)
        requires
            forall|i| 0 <= i < a.len() ==> !(a[i] is Ret),
        ensures
            Self::wf_instrs(a + b, m.dom()) == (Self::wf_instrs(a, m.dom()) && Self::wf_instrs(
                b,
                exec_stms(a, m).dom(),
            )),
        decreases a.len(),
    {
        if a.len() == 0 {
            assert(a + b =~= b);
        } else {
            assert((a + b).drop_first() =~= a.drop_first() + b);
            match a.first() {
                Instr::Move { dst, src } => {
                    let mnew = m.insert(dst, src.eval(m));
                    assert(mnew.dom() =~= m.dom().insert(dst));
                    Self::wf_compose_lemma(a.drop_first(), b, mnew);
                },
                Instr::Binop { dst, op, lhs, rhs } => {
                    let l = lhs.eval(m);
                    let r = rhs.eval(m);
                    let v = match op {
                        Binop::Add => l.wrapping_add(r),
                        Binop::Mul => l.wrapping_mul(r),
                    };
                    let mnew = m.insert(dst, v);
                    assert(mnew.dom() =~= m.dom().insert(dst));
                    Self::wf_compose_lemma(a.drop_first(), b, mnew);
                },
                Instr::Ret(_) => (),
            }
        }
    }

    pub proof fn eval_lemma(a: Seq<Instr>, e: Operand, m: Map<Reg, i64>)
        requires
            forall|i| 0 <= i < a.len() ==> !(a[i] is Ret),
        ensures
            eval_stms(a.push(Instr::Ret(e)), m) == e.eval(exec_stms(a, m)),
        decreases a.len(),
    {
        if a.len() == 0 {
            ()
        } else {
            assert(a.push(Instr::Ret(e)).drop_first() =~= a.drop_first().push(Instr::Ret(e)));
            match a.first() {
                Instr::Move { dst, src } => {
                    let mnew = m.insert(dst, src.eval(m));
                    Self::eval_lemma(a.drop_first(), e, mnew);
                },
                Instr::Binop { dst, op, lhs, rhs } => {
                    let l = lhs.eval(m);
                    let r = rhs.eval(m);
                    let v = match op {
                        Binop::Add => l.wrapping_add(r),
                        Binop::Mul => l.wrapping_mul(r),
                    };
                    let mnew = m.insert(dst, v);
                    Self::eval_lemma(a.drop_first(), e, mnew);
                },
                Instr::Ret(_) => (),
            }
        }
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
