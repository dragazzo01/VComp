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

/// The names in scope: `(immutable, mutable)`.
pub type Scope = (Set<Name>, Set<Name>);

impl Statement {
    pub open spec fn wf(self, env: Scope) -> bool {
        match self {
            // Every name is declared at most once (no shadowing).
            Self::Decl(d) =>
            !env.0.contains(d.name) &&
            !env.1.contains(d.name) &&
            d.rhs.wf(env.0.union(env.1)),
            // Only `mut` variables can be assigned.
            Self::Assign(x, e) => env.1.contains(x) && e.wf(env.0.union(env.1)),
            Self::Return(r) => r.wf(env.0.union(env.1)),
        }
    }

    /// The scope after this statement.
    pub open spec fn declare(self, env: Scope) -> Scope {
        match self {
            Self::Decl(d) => if d.mutable { (env.0, env.1.insert(d.name)) } else { (env.0.insert(d.name), env.1) },
            Self::Assign(..) | Self::Return(..) => env,
        }
    }

    /// The variables after this statement. `return` doesn't change them: `Program::eval` reads it.
    pub open spec fn step(self, env: Map<Name, i64>) -> Map<Name, i64> {
        match self {
            Self::Decl(d) => env.insert(d.name, d.rhs.eval(env)),
            Self::Assign(x, e) => env.insert(x, e.eval(env)),
            Self::Return(..) => env,
        }
    }
}

/// The scope after `p`, starting from `env`.
pub open spec fn declared(p: Seq<Statement>, env: Scope) -> Scope {
    p.fold_left(env, |sc: Scope, s: Statement| s.declare(sc))
}

/// Every statement is well-formed in the scope declared before it, starting from `env`.
/// Program shape (`return` only at the end) is checked in `Program::wf`.
pub open spec fn wf_stms(p: Seq<Statement>, env: Scope) -> bool {
    forall|k: int| 0 <= k < p.len() ==> #[trigger] p[k].wf(declared(p.take(k), env))
}

/// The variables after running `p` from `env`.
pub open spec fn exec_stms(p: Seq<Statement>, env: Map<Name, i64>) -> Map<Name, i64> {
    p.fold_left(env, |m: Map<Name, i64>, s: Statement| s.step(m))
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

    /// The final `return`, evaluated after running everything before it.
    pub open spec fn eval(&self) -> i64 {
        match self@.last() {
            Statement::Return(r) => r.eval(exec_stms(self@.drop_last(), Map::empty())),
            _ => 0,
        }
    }
}

} // verus!
