//! Source AST: a program is a sequence of statements (`let`, assignment, `if`, `while`,
//! blocks, `return`). In a well-formed program:
//! - a name is never declared while it is already in scope (no shadowing). Names declared
//!   in a block, branch, or loop body go out of scope at its end.
//! - only `mut` variables are assigned.
//! - every path ends in `return`, and nothing follows a statement that always returns.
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
    /// `if (cond) then [else els]`. As in C, the condition is true when nonzero.
    If(Expr, Box<Statement>, Option<Box<Statement>>),
    /// `while (cond) body`. As in C, the condition is true when nonzero.
    While(Expr, Box<Statement>),
    /// `{ stmts... }`
    Block(Vec<Statement>),
    Return(Expr),
}

/// The names in scope: `(immutable, mutable)`.
pub type Scope = (Set<Name>, Set<Name>);

impl Statement {
    pub open spec fn wf(self, env: Scope) -> bool 
        decreases self
    {
        let exprenv = env.0.union(env.1);
        match self {
            // Every name is declared at most once (no shadowing).
            Self::Decl(d) =>
            !env.0.contains(d.name) &&
            !env.1.contains(d.name) &&
            d.rhs.wf(exprenv),
            // Only `mut` variables can be assigned.
            Self::Assign(x, e) => env.1.contains(x) && e.wf(exprenv),
            Self::If(cond, then, els) => {
                cond.wf(exprenv) && 
                then.wf(env) &&
                (els matches Some(els) ==> els.wf(env))
            },
            Self::While(cond, body) => {
                cond.wf(exprenv) &&
                body.wf(env)
            },
            Self::Block(body) => {
                wf_stms(body@, env)
            },
            Self::Return(r) => r.wf(exprenv),
        }
    }

    /// Every path through this statement ends in `return`. Loops never count, even
    /// `while (1)`: the body might run zero times.
    pub open spec fn returns(self) -> bool
        decreases self,
    {
        match self {
            Self::Return(..) => true,
            Self::If(_, then, Some(els)) => then.returns() && els.returns(),
            Self::Block(body) => stms_return(body@),
            Self::If(_, _, None) | Self::While(..) | Self::Decl(..) | Self::Assign(..) => false,
        }
    }

    /// The scope after this statement. Names declared inside a block, branch, or loop body
    /// go out of scope at its end.
    pub open spec fn declare(self, env: Scope) -> Scope {
        match self {
            Self::Decl(d) => if d.mutable { (env.0, env.1.insert(d.name)) } else { (env.0.insert(d.name), env.1) },
            Self::If(..) | Self::While(..) | Self::Block(..) |
            Self::Assign(..) | Self::Return(..) => env,
        }
    }

    /// Runs this statement from `env`. Every statement costs one unit of fuel, so a `while`
    /// can only go around as many times as there is fuel.
    pub open spec fn step(self, env: Map<Name, i64>, fuel: nat) -> Outcome
        decreases fuel, 0nat,
    {
        if fuel == 0 {
            Outcome::OutOfFuel
        } else {
            let f = (fuel - 1) as nat;
            match self {
                Self::Decl(d) => Outcome::Normal(env.insert(d.name, d.rhs.eval(env))),
                Self::Assign(x, e) => Outcome::Normal(env.insert(x, e.eval(env))),
                Self::If(cond, then, els) => {
                    if cond.eval(env) != 0 {
                        then.step(env, f)
                    } else {
                        match els {
                            Some(els) => els.step(env, f),
                            None => Outcome::Normal(env),
                        }
                    }
                },
                // `while (c) b` is `if (c) { b; while (c) b }`.
                Self::While(cond, body) => {
                    if cond.eval(env) == 0 {
                        Outcome::Normal(env)
                    } else {
                        match body.step(env, f) {
                            Outcome::Normal(env) => Self::While(cond, body).step(env, f),
                            other => other,
                        }
                    }
                },
                Self::Block(body) => exec_stms(body@, env, f),
                Self::Return(e) => Outcome::Returned(e.eval(env)),
            }
        }
    }
}

/// What running a statement (or a sequence of them) does.
pub enum Outcome {
    /// Finished normally with these variables: control continues with the next statement.
    Normal(Map<Name, i64>),
    /// Executed `return` with this value: the rest of the program is skipped.
    Returned(i64),
    /// Ran out of fuel: maybe an infinite loop, maybe just not enough fuel.
    OutOfFuel,
}

impl Outcome {
    /// Run `s` next, unless we already returned or ran out of fuel.
    pub open spec fn then(self, s: Statement, fuel: nat) -> Outcome {
        match self {
            Outcome::Normal(m) => s.step(m, fuel),
            other => other,
        }
    }
}

/// The scope after `p`, starting from `env`.
pub open spec fn declared(p: Seq<Statement>, env: Scope) -> Scope
    decreases p.len(),
{
    if p.len() == 0 {
        env
    } else {
        declared(p.drop_first(), p[0].declare(env))
    }
}

/// Every statement is well-formed in the scope declared before it, starting from `env`, and
/// nothing follows a statement that always returns (no dead code after `return`).
pub open spec fn wf_stms(p: Seq<Statement>, env: Scope) -> bool
    decreases p,
{
    p.len() == 0 || {
        &&& p[0].wf(env)
        &&& p.len() > 1 ==> !p[0].returns()
        &&& wf_stms(p.drop_first(), p[0].declare(env))
    }
}

/// Every path through `p` ends in `return`. Since `wf_stms` forbids anything after a
/// statement that always returns, it's enough to look at the last one.
pub open spec fn stms_return(p: Seq<Statement>) -> bool
    decreases p,
{
    p.len() > 0 && p.last().returns()
}

/// Runs `p` in order from `env`, stopping at the first statement that doesn't finish normally.
/// Each statement gets the same `fuel`. The measure `(fuel, p.len() + 1)` still decreases
/// when calling `step`, because `step`'s second component is 0.
pub open spec fn exec_stms(p: Seq<Statement>, env: Map<Name, i64>, fuel: nat) -> Outcome
    decreases fuel, p.len() + 1,
{
    if p.len() == 0 {
        Outcome::Normal(env)
    } else {
        match p[0].step(env, fuel) {
            Outcome::Normal(env) => exec_stms(p.drop_first(), env, fuel),
            other => other,
        }
    }
}

/// `stmts...`, where every path ends in `return`.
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
        &&& stms_return(self@)
        &&& wf_stms(self@, (Set::empty(), Set::empty()))
    }

    /// The returned value, if the program returns within `fuel`. `None` means it ran out of
    /// fuel, or fell off the end without returning (which `wf` should rule out).
    /// The program returns `v` when some fuel gives `Some(v)`.
    pub open spec fn eval(&self, fuel: nat) -> Option<i64> {
        match exec_stms(self@, Map::empty(), fuel) {
            Outcome::Returned(v) => Some(v),
            _ => None,
        }
    }

    /// The program returns `v` (with enough fuel). A program that `returns` no value diverges.
    pub open spec fn returns(&self, v: i64) -> bool {
        exists|f: nat| #[trigger] self.eval(f) == Some(v)
    }
}

} // verus!
