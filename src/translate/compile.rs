//! Source programs to three-address code.
//!
//! Each variable lives in a register. The symbol table maps names to registers, and the
//! most recent entry for a name wins, which is how shadowing works. Reading a variable emits
//! no code: the expression's result is just the variable's register. That only works because
//! variables are immutable, so `mut` will need copies once assignment exists.
use crate::ir::ast;
use crate::ir::name::Name;
use crate::ir::tempasm::*;

pub enum CompileErr {
    /// A variable is used before it is defined.
    Unbound(Name),
    /// More than `Reg::MAX` registers would be needed.
    TooManyRegs,
}

/// Symbol table, oldest binding first.
type SymTab = Vec<(Name, Reg)>;

fn lookup(tab: &SymTab, x: Name) -> Option<Reg> {
    tab.iter().rev().find(|(n, _)| *n == x).map(|(_, r)| *r)
}

/// Appends the code for `e` to `out`, using fresh registers from `next` on.
/// Returns `(dst, next')`: `dst` holds the result.
fn compile_expr(
    e: &ast::Expr,
    tab: &SymTab,
    next: Reg,
    out: &mut Vec<Instr>,
) -> Result<(Reg, Reg), CompileErr> {
    match e {
        ast::Expr::Const(n) => {
            if next == Reg::MAX {
                return Err(CompileErr::TooManyRegs);
            }
            out.push(Instr::Move { dst: next, src: Operand::Imm(*n) });
            Ok((next, next + 1))
        }
        ast::Expr::Var(x) => match lookup(tab, *x) {
            Some(r) => Ok((r, next)),
            None => Err(CompileErr::Unbound(*x)),
        },
        ast::Expr::Binop(a, op, b) => {
            let (da, n1) = compile_expr(a, tab, next, out)?;
            let (db, n2) = compile_expr(b, tab, n1, out)?;
            if n2 == Reg::MAX {
                return Err(CompileErr::TooManyRegs);
            }
            out.push(match op {
                ast::Binop::Add => Instr::Binop { dst: n2, op: Binop::Add, lhs: Operand::Temp(da), rhs: Operand::Temp(db) },
                ast::Binop::Mul => Instr::Binop { dst: n2, op: Binop::Mul, lhs: Operand::Temp(da), rhs: Operand::Temp(db) },
            });
            Ok((n2, n2 + 1))
        }
    }
}

pub fn compile(p: &ast::Program) -> Result<Program, CompileErr> {
    let mut code = Vec::new();
    let mut tab = SymTab::new();
    let mut next: Reg = 0;
    for s in &p.stmts {
        // The rhs is compiled before the name is bound, so it can't see itself.
        match s {
            ast::Statement::Decl(dec) => {
                let (d, n) = compile_expr(&dec.rhs, &tab, next, &mut code)?;
                tab.push((dec.name, d));
                next = n;
            },
            ast::Statement::Return(r) => {
                let (d, n) = compile_expr(r, &tab, next, &mut code)?;
                code.push(Instr::Ret(Operand::Temp(d)));
                next = n;
            }, 
        }
        
    }
    Ok(Program { code })
}
