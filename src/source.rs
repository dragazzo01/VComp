use vstd::prelude::*;

verus! {

/// Source language: arithmetic expressions (placeholder for the C subset).
pub enum Expr {
    Const(i64),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

/// Reference semantics. Uses mathematical `int`, so no overflow at the spec level.
pub open spec fn eval(e: &Expr) -> int
    decreases e,
{
    match e {
        Expr::Const(n) => *n as int,
        Expr::Add(a, b) => eval(a) + eval(b),
        Expr::Mul(a, b) => eval(a) * eval(b),
    }
}

} // verus!
