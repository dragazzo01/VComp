//! Source AST: a program is a sequence of `let` and assignment statements followed by
//! `return e;`. Well-formed programs declare each name once and only assign `mut` variables.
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
            Expr::Var(x) => env.get(*x).unwrap_or(0),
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
    Assign(Name, Expr),
    Return(Expr),
}

impl Statement {
    /// `env` is `(immutable names in scope, mutable names in scope)`.
    pub open spec fn wf(&self, env: (Set<Name>, Set<Name>)) -> bool {
        match self {
            // Every name is declared at most once (no shadowing).
            Self::Decl(d) =>
            !env.0.contains(d.name) &&
            !env.1.contains(d.name) &&
            d.rhs.wf(env.0.union(env.1)),
            // Only `mut` variables can be assigned.
            Self::Assign(x, e) => env.1.contains(*x) && e.wf(env.0.union(env.1)),
            Self::Return(r) => r.wf(env.0.union(env.1)),
        }
    }
}

pub open spec fn wf_stms(s: Seq<Statement>, env: (Set<Name>, Set<Name>)) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else {
        s.first().wf(env) && match s.first() {
            Statement::Decl( Declaration { mutable: true, name, .. }) => wf_stms(s.drop_first(), (env.0, env.1.insert(name))),
            Statement::Decl( Declaration { mutable: false, name, .. }) => wf_stms(s.drop_first(), (env.0.insert(name), env.1)),
            Statement::Assign(..) => wf_stms(s.drop_first(), env),
            // Program shape (`return` only at the end) is checked in `Program::wf`.
            Statement::Return(..) => wf_stms(s.drop_first(), env),
        }
    }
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
                eval_stms(p.drop_first(), env.insert(d.name, v))
            },
            Statement::Assign(x, e) => {
                let v = e.eval(env);
                eval_stms(p.drop_first(), env.insert(x, v))
            },
            Statement::Return(r) => { r.eval(env) },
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
    pub open spec fn wf(&self) -> bool {
        &&& self@.len() >= 1
        &&& self@.last() is Return
        &&& forall|j: int| 0 <= j < self@.len() - 1 ==> !(#[trigger] self@[j] is Return)
        &&& wf_stms(self@, (Set::empty(), Set::empty()))
    }

    pub open spec fn eval(&self) -> i64 {
        eval_stms(self@, Map::empty())
    }
}

// spec functions
} // verus!
