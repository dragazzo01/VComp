//! Source AST: a program is a sequence of `let` statements followed by `return e;`.
//! 
use super::name::Name;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Binop {
    Add,
    Mul
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Const(i64),
    Var(Name),
    Binop(Box<Expr>, Binop, Box<Expr>),
}

/// `let [mut] name = rhs;`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Declartion {
    pub mutable: bool,
    pub name: Name,
    pub rhs: Expr,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Statement {
    Decl(Declartion),
    Return(Expr),
}

/// `stmts... return ret;`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub stmts: Vec<Statement>,
}
