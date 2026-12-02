use crate::ir::ast::*;
use crate::ir::name::{Name, NameSet};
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
}

fn typecheck_expr(e: &Expr, env: &NameSet, mut_env: &NameSet) -> (res: Result<(), WFError>)
    ensures res is Ok <==> e.wf(env@.union(mut_env@))
    decreases e
{
    match e {
        Expr::Const(..) => Ok(()),
        Expr::Var(n) => {
            if env.contains(n) || mut_env.contains(n) {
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
    requires old(env).depth() > 0, old(mut_env).depth() > 0
    ensures res is Ok <==> p.wf((old(env)@, old(mut_env)@)),
            res is Ok ==> (final(env)@, final(mut_env)@) == p.declare((old(env)@, old(mut_env)@)),
            final(env).depth() ==  old(env).depth(), final(mut_env).depth() == old(mut_env).depth(),
            forall|d: int| d < old(env).depth() ==> #[trigger] final(env).view_at(d) == old(env).view_at(d),
            forall|d: int| d < old(mut_env).depth() ==> #[trigger] final(mut_env).view_at(d) == old(mut_env).view_at(d),
    decreases p
{

    match p {
        Statement::Decl(decl) => {
            if env.contains(&decl.name) || mut_env.contains(&decl.name) {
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
            if !mut_env.contains(x) {
                return Err(WFError::AssignmentOfNonmutable(*x));
            }
            typecheck_expr(e, &env, &mut_env)
        },
        Statement::Return(r) => {
            typecheck_expr(r, &env, &mut_env)
        },
        Statement::If(cond, then, els) => {
            typecheck_expr(cond, env, mut_env)?;
            // Each scoped part: `drop_scope` gives back `view_at(depth)` of the state before
            // `create_scope` (the inner call keeps the outer scopes), and `lemma_view` says
            // that is the whole view.
            let ghost (e0, m0) = (*env, *mut_env);
            env.create_scope();
            mut_env.create_scope();
            let r = typecheck_stmt(then, env, mut_env);
            env.drop_scope();
            mut_env.drop_scope();
            proof { e0.lemma_view(); m0.lemma_view(); }
            r?;
            match els {
                Some(els) => {
                    let ghost (e1, m1) = (*env, *mut_env);
                    env.create_scope();
                    mut_env.create_scope();
                    let r = typecheck_stmt(els, env, mut_env);
                    env.drop_scope();
                    mut_env.drop_scope();
                    proof { e1.lemma_view(); m1.lemma_view(); }
                    r
                },
                None => Ok(())
            }
        },
        Statement::While(cond, body) => {
            typecheck_expr(cond, env, mut_env)?;
            let ghost (e0, m0) = (*env, *mut_env);
            env.create_scope();
            mut_env.create_scope();
            let r = typecheck_stmt(body, env, mut_env);
            env.drop_scope();
            mut_env.drop_scope();
            proof { e0.lemma_view(); m0.lemma_view(); }
            r
        },
        Statement::Block(body) => {
            let ghost (e0, m0) = (*env, *mut_env);
            env.create_scope();
            mut_env.create_scope();
            let r = typecheck_stmts(body, env, mut_env);
            env.drop_scope();
            mut_env.drop_scope();
            proof { e0.lemma_view(); m0.lemma_view(); }
            r
        },
    }
}

// make sure it is well formed and a return plus a proof probably to finish up the ensures
fn typecheck_stmts(stmts: &[Statement], env: &mut NameSet, mut_env: &mut NameSet) -> (res: Result<(), WFError>)
    requires old(env).depth() > 0, old(mut_env).depth() > 0
    ensures res is Ok <==> wf_stms(stmts@, (old(env)@, old(mut_env)@)),
            final(env).depth() ==  old(env).depth(), final(mut_env).depth() == old(mut_env).depth(),
            forall|d: int| d < old(env).depth() ==> #[trigger] final(env).view_at(d) == old(env).view_at(d),
            forall|d: int| d < old(mut_env).depth() ==> #[trigger] final(mut_env).view_at(d) == old(mut_env).view_at(d),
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



