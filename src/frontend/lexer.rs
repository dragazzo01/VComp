//! Lexer: bytes to tokens.
//!
//! Integer literals are maximal runs of digits (at most `i64::MAX`). Words are maximal runs
//! of `[A-Za-z0-9_]` starting with `[A-Za-z_]`; `let`, `mut`, `return`, `if`, `else` and
//! `while` are keywords.
//! Whitespace and `//` line comments are skipped. Identifiers are interned into a `Names`.
use crate::ir::name::{Name, Names};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Token {
    Int(i64),
    Ident(Name),
    Let,
    Mut,
    Return,
    If,
    Else,
    While,
    Eq,
    Semi,
    Plus,
    Star,
    LParen,
    RParen,
    LBrace,
    RBrace,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_char(b: u8) -> bool {
    is_ident_start(b) || b.is_ascii_digit()
}

fn word_token(w: &[u8], names: &mut Names) -> Token {
    match w {
        b"let" => Token::Let,
        b"mut" => Token::Mut,
        b"return" => Token::Return,
        b"if" => Token::If,
        b"else" => Token::Else,
        b"while" => Token::While,
        _ => Token::Ident(names.intern(w)),
    }
}

/// On success, returns the tokens, each token's starting byte offset, and the interned
/// identifiers.
/// On failure, returns the byte offset of the error.
pub fn lex(s: &[u8]) -> Result<(Vec<Token>, Vec<usize>, Names), usize> {
    let mut names = Names::new();
    let mut toks = Vec::new();
    let mut pos = Vec::new();
    let mut i = 0;
    while i < s.len() {
        let b = s[i];
        let start = i;
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
            i += 1;
        } else if b == b'/' && s.get(i + 1) == Some(&b'/') {
            while i < s.len() && s[i] != b'\n' {
                i += 1;
            }
        } else if b.is_ascii_digit() {
            let mut v: i64 = 0;
            while i < s.len() && s[i].is_ascii_digit() {
                let d = (s[i] - b'0') as i64;
                v = match v.checked_mul(10).and_then(|x| x.checked_add(d)) {
                    Some(v) => v,
                    None => return Err(start),
                };
                i += 1;
            }
            toks.push(Token::Int(v));
            pos.push(start);
        } else if is_ident_start(b) {
            while i < s.len() && is_ident_char(s[i]) {
                i += 1;
            }
            toks.push(word_token(&s[start..i], &mut names));
            pos.push(start);
        } else {
            let tok = match b {
                b'=' => Token::Eq,
                b';' => Token::Semi,
                b'+' => Token::Plus,
                b'*' => Token::Star,
                b'(' => Token::LParen,
                b')' => Token::RParen,
                b'{' => Token::LBrace,
                b'}' => Token::RBrace,
                _ => return Err(i),
            };
            toks.push(tok);
            pos.push(start);
            i += 1;
        }
    }
    Ok((toks, pos, names))
}
