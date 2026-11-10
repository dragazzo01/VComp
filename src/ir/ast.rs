//! Source AST: a program is a sequence of `let` statements followed by `return e;`.
//!
use super::name::Name;
use vstd::prelude::*;

verus! {

#[derive(Debug, PartialEq, Eq)]
pub enum Binop {
    Add,
    Mul,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Expr {
    Const(i64),
    Var(Name),
    Binop(Box<Expr>, Binop, Box<Expr>),
}

impl Expr {
    pub open spec fn wf(&self, s: Set<Name>) -> bool
        decreases self,
    {
        match self {
            Self::Const(..) => true,
            Self::Var(n) => s.contains(*n),
            Self::Binop(a, _, b) => { a.wf(s) && b.wf(s) },
        }
    }

    pub open spec fn eval(&self, env: Map<Name, i64>) -> i64
        decreases self,
    {
        match self {
            Expr::Const(n) => *n,
            Expr::Var(x) => env[*x],
            Expr::Binop(a, op, b) => {
                let a = a.eval(env);
                let b = b.eval(env);
                match op {
                    Binop::Add => a.wrapping_add(b),
                    Binop::Mul => a.wrapping_mul(b),
                }
            },
        }
    }
}

/// `let [mut] name = rhs;`
#[derive(Debug, PartialEq, Eq)]
pub struct Declaration {
    pub mutable: bool,
    pub name: Name,
    pub rhs: Expr,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Statement {
    Decl(Declaration),
    Return(Expr),
}

impl Statement {
    pub open spec fn wf(&self, env: Set<Name>) -> bool {
        match self {
            Self::Decl(d) => d.rhs.wf(env),
            Self::Return(r) => r.wf(env),
        }
    }
}

/// `stmts... return ret;`
#[derive(Debug, PartialEq, Eq)]
pub struct Program {
    pub stmts: Vec<Statement>,
}

impl View for Program {
    type V = Seq<Statement>;

    open spec fn view(&self) -> Seq<Statement> {
        self.stmts@
    }
}

impl Program {
    pub open spec fn wf_stms(s: Seq<Statement>, env: Set<Name>) -> bool
        decreases s.len(),
    {
        if s.len() == 0 {
            true
        } else {
            let statement = s.first();
            statement.wf(env) && 
            match s.first() {
                Statement::Decl(d) => {
                    Self::wf_stms(s.drop_first(), env.insert(d.name))
                },
                Statement::Return(r) => { s.len() == 1 },
            }
        }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self@.len() >= 1
        &&& self@.last() is Return
        &&& Self::wf_stms(self@, Set::empty())
    }

    pub open spec fn eval_stms(p: Seq<Statement>, env: Map<Name, i64>) -> i64
        decreases p.len(),
    {
        if p.len() == 0 {
            0
        } else {
            match p.first() {
                Statement::Decl(d) => {
                    let v = d.rhs.eval(env);
                    Self::eval_stms(p.drop_first(), env.insert(d.name, v))
                },
                Statement::Return(r) => { r.eval(env) },
            }
        }
    }

    pub open spec fn eval(&self) -> i64 {
        Self::eval_stms(self@, Map::empty())
    }
}

// spec functions
} // verus!
