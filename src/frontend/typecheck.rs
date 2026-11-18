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
    NoReturn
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

pub fn typecheck(p: &Program) -> (res: Result<(), WFError> )
    ensures res is Ok ==> p.wf()
{
    let mut i = 0;
    let mut env = NameSet::new();
    let mut mut_env = NameSet::new();
    let ghost empenv : (Set<Name>, Set<Name>) = (Set::empty(), Set::empty());
    while i < p.stmts.len()
        invariant wf_stms(p@.take(i as int), empenv),
                  (env@, mut_env@) == declared(p@.take(i as int),  empenv),
                  forall |j:int| 0 <= j < i ==> !(#[trigger] p@[j] is Return),
                  empenv =~= (Set::empty(), Set::empty())
        decreases p@.len() - i,
    {
        let ghost idx = i as int;
        assert(p@.take(idx + 1) == p@.take(idx).push(p@[idx]));
        match &p.stmts[i] {
            Statement::Decl(decl) => {
                if env.contains(decl.name) || mut_env.contains(decl.name) {
                    return Err(WFError::Redeclaration(decl.name));
                }
                typecheck_expr(&decl.rhs, &env, &mut_env)?;
                proof {
                    lemma_ast_push(p@.take(idx), p@[idx], empenv, Map::empty());
                };
                if decl.mutable {
                    mut_env.insert(decl.name);
                } else {
                    env.insert(decl.name);
                }
            },
            Statement::Assign(x, e) => {
                if !mut_env.contains(*x) {
                    return Err(WFError::AssignmentOfNonmutable(*x));
                }
                typecheck_expr(e, &env, &mut_env)?;
                proof {
                    lemma_ast_push(p@.take(idx), p@[idx], empenv, Map::empty());
                };
            },
            Statement::Return(r) => {
                typecheck_expr(r, &env, &mut_env)?;
                if i == p.stmts.len() - 1 {
                    proof {
                        lemma_ast_push(p@.take(idx), p@[idx], empenv, Map::empty());
                        assert(p@.take(i + 1) =~= p@);
                    };
                    return Ok(())
                } else {
                    return Err(WFError::NoReturn)
                }

            },
        }
        i += 1;
    }
    return Err(WFError::NoReturn);
}

}
