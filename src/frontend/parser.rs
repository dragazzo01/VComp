//! Recursive-descent parser for
//!
//! ```text
//! program := stmt*
//! stmt    := 'let' 'mut'? IDENT '=' expr ';'
//!          | IDENT '=' expr ';'
//!          | 'return' expr ';'
//!          | 'if' '(' expr ')' stmt ('else' stmt)?
//!          | 'while' '(' expr ')' stmt
//!          | '{' stmt* '}'
//! expr    := expr '+' term | term
//! term    := term '*' atom | atom
//! atom    := INT | IDENT | '(' expr ')'
//! ```
//!
//! `+` and `*` are left-associative, and `*` binds tighter. As in C, an `else` belongs to the
//! nearest unmatched `if`. `return` can appear anywhere: making sure every path ends in one
//! is `Program::wf`'s job, not the parser's. Errors are the index of the offending token
//! (`toks.len()` for unexpected end of input).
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

/// `'(' expr ')'`, as in the head of an `if` or `while`.
fn parse_cond(t: &[Token], i: usize) -> PResult<Expr> {
    let i = expect(t, i, Token::LParen)?;
    let (e, i) = parse_expr(t, i)?;
    let i = expect(t, i, Token::RParen)?;
    Ok((e, i))
}

fn parse_stmt(t: &[Token], i: usize) -> PResult<Statement> {
    match t.get(i) {
        Some(Token::If) => {
            let (cond, i) = parse_cond(t, i + 1)?;
            let (then, i) = parse_stmt(t, i)?;
            // Taking the `else` greedily gives it to the innermost `if`, as in C.
            if t.get(i) == Some(&Token::Else) {
                let (els, i) = parse_stmt(t, i + 1)?;
                return Ok((Statement::If(cond, Box::new(then), Some(Box::new(els))), i));
            }
            return Ok((Statement::If(cond, Box::new(then), None), i));
        }
        Some(Token::Return) => {
            let (e, i) = parse_expr(t, i + 1)?;
            let i = expect(t, i, Token::Semi)?;
            return Ok((Statement::Return(e), i));
        }
        Some(Token::While) => {
            let (cond, i) = parse_cond(t, i + 1)?;
            let (body, i) = parse_stmt(t, i)?;
            return Ok((Statement::While(cond, Box::new(body)), i));
        }
        Some(Token::LBrace) => {
            let mut stmts = Vec::new();
            let mut i = i + 1;
            while t.get(i) != Some(&Token::RBrace) {
                let (s, j) = parse_stmt(t, i)?;
                stmts.push(s);
                i = j;
            }
            return Ok((Statement::Block(stmts), i + 1));
        }
        _ => {}
    }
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
    while i < t.len() {
        let (s, j) = parse_stmt(t, i)?;
        stmts.push(s);
        i = j;
    }
    Ok(Program { stmts })
}
