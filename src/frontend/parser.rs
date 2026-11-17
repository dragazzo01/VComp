//! Recursive-descent parser for
//!
//! ```text
//! program := stmt* 'return' expr ';'
//! stmt    := 'let' 'mut'? IDENT '=' expr ';'
//!          | IDENT '=' expr ';'
//! expr    := expr '+' term | term
//! term    := term '*' atom | atom
//! atom    := INT | IDENT | '(' expr ')'
//! ```
//!
//! `+` and `*` are left-associative, and `*` binds tighter. Errors are the index of the
//! offending token (`toks.len()` for unexpected end of input).
use super::lexer::Token;
use crate::ir::ast::*;

type PResult<T> = Result<(T, usize), usize>;

/// Succeeds if token `i` is `want`, returning the index after it.
fn expect(t: &[Token], i: usize, want: Token) -> Result<usize, usize> {
    if t.get(i) == Some(&want) {
        Ok(i + 1)
    } else {
        Err(i)
    }
}

fn parse_atom(t: &[Token], i: usize) -> PResult<Expr> {
    match t.get(i) {
        Some(Token::Int(n)) => Ok((Expr::Const(*n), i + 1)),
        Some(Token::Ident(x)) => Ok((Expr::Var(*x), i + 1)),
        Some(Token::LParen) => {
            let (e, j) = parse_expr(t, i + 1)?;
            let j = expect(t, j, Token::RParen)?;
            Ok((e, j))
        }
        _ => Err(i),
    }
}

fn parse_term(t: &[Token], i: usize) -> PResult<Expr> {
    let (mut acc, mut i) = parse_atom(t, i)?;
    while t.get(i) == Some(&Token::Star) {
        let (a, j) = parse_atom(t, i + 1)?;
        acc = Expr::Binop(Box::new(acc), Binop::Mul, Box::new(a));
        i = j;
    }
    Ok((acc, i))
}

fn parse_expr(t: &[Token], i: usize) -> PResult<Expr> {
    let (mut acc, mut i) = parse_term(t, i)?;
    while t.get(i) == Some(&Token::Plus) {
        let (r, j) = parse_term(t, i + 1)?;
        acc = Expr::Binop(Box::new(acc), Binop::Add, Box::new(r));
        i = j;
    }
    Ok((acc, i))
}

fn parse_stmt(t: &[Token], i: usize) -> PResult<Statement> {
    if let Some(Token::Ident(x)) = t.get(i) {
        // `x = e;`
        let i = expect(t, i + 1, Token::Eq)?;
        let (rhs, i) = parse_expr(t, i)?;
        let i = expect(t, i, Token::Semi)?;
        return Ok((Statement::Assign(*x, rhs), i));
    }
    let mut i = expect(t, i, Token::Let)?;
    let mutable = t.get(i) == Some(&Token::Mut);
    if mutable {
        i += 1;
    }
    let name = match t.get(i) {
        Some(Token::Ident(x)) => *x,
        _ => return Err(i),
    };
    let i = expect(t, i + 1, Token::Eq)?;
    let (rhs, i) = parse_expr(t, i)?;
    let i = expect(t, i, Token::Semi)?;
    Ok((Statement::Decl(Declaration { mutable, name, rhs }), i))
}

/// Parses a whole token sequence as a program.
pub fn parse(t: &[Token]) -> Result<Program, usize> {
    let mut stmts = Vec::new();
    let mut i = 0;
    while t.get(i) != Some(&Token::Return) {
        let (s, j) = parse_stmt(t, i)?;
        stmts.push(s);
        i = j;
    }
    let (ret, i) = parse_expr(t, i + 1)?;
    let i = expect(t, i, Token::Semi)?;
    if i < t.len() {
        // Something follows `return e;`.
        return Err(i);
    }
    stmts.push(Statement::Return(ret));
    Ok(Program { stmts })
}
