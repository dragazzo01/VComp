use crate::ir::ast::*;
use crate::ir::name::Name;
use crate::utils::name_set::NameSet;
// Proof-only import: only present under Verus (plain `cargo build` erases ghost code).
#[cfg(verus_only)]
use crate::proof::ast::lemma_ast_push;

use vstd::prelude::*;

verus! {
pub enum WFError {
    UnknownName(Name),
    AssignmentOfNonmutable(Name),
    Redeclaration(Name),
    EarlyRet,
    NoRet,
    /// Control flow (`if`, `while`, blocks) has no spec yet.
    Unsupported,
}

fn typecheck_expr(e: &Expr, env: &NameSet, mut_env: &NameSet) -> (res: Result<(), WFError>)
    ensures res is Ok <==> e.wf(env@.union(mut_env@))
    decreases e
{
    match e {
        Expr::Const(..) => Ok(()),
        Expr::Var(n) => {
            if env.contains(*n) || mut_env.contains(*n) {
                Ok(())
            } else {
                Err(WFError::UnknownName(*n))
            }
        },
        Expr::Binop(a, _, b) => {
            typecheck_expr(a, env, mut_env)?;
            typecheck_expr(b, env, mut_env)
        },
    }
}

// regarding the clones it just means we don't need to construct a nested scope object
// we definitly could (it would just require a veiw and spec that properly perserved the state
// but who cares)
fn typecheck_stmt(p: &Statement, env: &mut NameSet, mut_env: &mut NameSet) -> (res: Result<(), WFError> )
    ensures res is Ok ==> p.wf((old(env)@, old(mut_env)@)) &&
            (final(env)@, final(mut_env)@) == p.declare((old(env)@, old(mut_env)@)),
            p.wf((old(env)@, old(mut_env)@)) ==> res is Ok,
    decreases p
{

    match p {
        Statement::Decl(decl) => {
            if env.contains(decl.name) || mut_env.contains(decl.name) {
                return Err(WFError::Redeclaration(decl.name));
            }
            typecheck_expr(&decl.rhs, &env, &mut_env)?;
            if decl.mutable {
                mut_env.insert(decl.name);
            } else {
                env.insert(decl.name);
            }
            Ok(())
        },
        Statement::Assign(x, e) => {
            if !mut_env.contains(*x) {
                return Err(WFError::AssignmentOfNonmutable(*x));
            }
            typecheck_expr(e, &env, &mut_env)
        },
        Statement::Return(r) => {
            typecheck_expr(r, &env, &mut_env)
        },
        Statement::If(cond, then, els) => {
            typecheck_expr(cond, env, mut_env)?;
            typecheck_stmt(then, &mut env.clone(), &mut mut_env.clone())?;
            match els {
                Some(els) => typecheck_stmt(els, &mut env.clone(), &mut mut_env.clone()),
                None => Ok(())
            }
        },
        Statement::While(cond, body) => {
            typecheck_expr(cond, env, mut_env)?;
            typecheck_stmt(body, &mut env.clone(), &mut mut_env.clone())
        },
        Statement::Block(body) => {
            typecheck_stmts(body, &mut env.clone(), &mut mut_env.clone())
        },
    }
}

// make sure it is well formed and a return plus a proof probably to finish up the ensures
fn typecheck_stmts(stmts: &[Statement], env: &mut NameSet, mut_env: &mut NameSet) -> (res: Result<(), WFError>)
    ensures res is Ok <==> wf_stms(stmts@, (old(env)@, old(mut_env)@)),
    decreases stmts@
{
    if stmts.len() == 0 {
        return Ok(())
    }
    typecheck_stmt(&stmts[0], env, mut_env)?;
    if stmts.len() > 1 && returns(&stmts[0]) {
        return Err(WFError::EarlyRet);
    }
    typecheck_stmts(&stmts[1..stmts.len()], env, mut_env)
}

fn returns(s: &Statement) -> (b: bool)
    ensures b == s.returns()
    decreases s
{
    match s {
        Statement::Return(..) => true,
        Statement::If(_, then, Some(els)) => returns(then) && returns(els),
        Statement::Block(body) => stmts_return(body),
        Statement::If(_, _, None) | Statement::While(..) | Statement::Decl(..) | Statement::Assign(..) => false,
    }
}

fn stmts_return(s: &[Statement]) -> (b: bool)
    ensures b == stms_return(s@)
    decreases s@
{
   s.len() > 0 && returns(s.last().unwrap())
}


pub fn typecheck(p: &Program) -> (res: Result<(), WFError>) 
    ensures res is Ok <==> p.wf()
{
    if !stmts_return(&p.stmts) {
        return Err(WFError::NoRet)
    }
    typecheck_stmts(&p.stmts, &mut NameSet::new(), &mut NameSet::new())
}


}



