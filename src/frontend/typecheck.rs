use crate::ir::ast::*;
use crate::ir::name::Name;

use vstd::prelude::*;

verus! {
pub enum WFError {
    UnknownName(Name),
    AssignmentOfNonmutable(Name),
    Redeclaration(Name),
    NoReturn
}

/// Linear search. Names in scope are kept in plain `Vec`s rather than `HashSet`s: vstd's
/// `HashSet` specs only hold under `obeys_key_model::<Name>()`, which would have to be assumed.
fn contains(names: &Vec<Name>, x: Name) -> (b: bool)
    ensures
        b == names@.contains(x),
{
    let mut i = 0;
    while i < names.len()
        invariant
            i <= names.len(),
            forall|j: int| 0 <= j < i ==> names@[j] != x,
        decreases names.len() - i,
    {
        if names[i].same(x) {
            assert(names@[i as int] == x);
            return true;
        }
        i += 1;
    }
    false
}

fn typecheck_expr(e: &Expr, env: &Vec<Name>, mut_env: &Vec<Name>) -> (res: Result<(), WFError>)
    ensures res is Ok <==> e.wf(env@.to_set().union(mut_env@.to_set()))
    decreases e
{
    match e {
        Expr::Const(..) => Ok(()),
        Expr::Var(n) => {
            if contains(env, *n) || contains(mut_env, *n) {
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
    let mut env: Vec<Name> = Vec::new();
    let mut mut_env: Vec<Name> = Vec::new();
    let ghost emp : Set<Name> = Set::empty();
    while i < p.stmts.len()
        invariant wf_stms(p@.take(i as int), (emp, emp)),
                  env@.to_set()=~= def_set(p@.take(i as int), (emp,  emp)).0,
                  mut_env@.to_set() =~= def_set(p@.take(i as int), (emp, emp)).1,
                  forall |j:int| 0 <= j < i ==> !(#[trigger] p@[j] is Return),
                  emp == Set::empty()
        decreases p@.len() - i,
    {
        let ghost idx = i as int;
        assert(p@.take(idx + 1) == p@.take(idx).push(p@[idx]));
        match &p.stmts[i] {
            Statement::Decl(decl) => {
                if contains(&env, decl.name) || contains(&mut_env, decl.name) {
                    return Err(WFError::Redeclaration(decl.name));
                }
                typecheck_expr(&decl.rhs, &env, &mut_env)?;
                proof {
                    lemma_ast_push(p@.take(idx), p@[idx], (emp, emp));
                };
                if decl.mutable {
                    proof { mut_env@.lemma_push_to_set_commute(decl.name); }
                    mut_env.push(decl.name);
                } else {
                    proof { env@.lemma_push_to_set_commute(decl.name); }
                    env.push(decl.name);
                }
            },
            Statement::Assign(x, e) => {
                if !contains(&mut_env, *x) {
                    return Err(WFError::AssignmentOfNonmutable(*x));
                }
                typecheck_expr(e, &env, &mut_env)?;
                proof {
                    lemma_ast_push(p@.take(idx), p@[idx], (emp, emp));
                };
            },
            Statement::Return(r) => {
                typecheck_expr(r, &env, &mut_env)?;
                if i == p.stmts.len() - 1 {
                    proof {
                        lemma_ast_push(p@.take(idx), p@[idx], (emp, emp));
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

spec fn def_statement(s: Statement, env: (Set<Name>, Set<Name>)) -> (Set<Name>, Set<Name>)
{
    match s {
            Statement::Decl( Declaration { mutable: true, name, .. }) => (env.0, env.1.insert(name)),
            Statement::Decl( Declaration { mutable: false, name, .. }) => (env.0.insert(name), env.1),
            Statement::Assign(..) => env,
            Statement::Return(..) => env,
        }
}

spec fn def_set(p: Seq<Statement>, env: (Set<Name>, Set<Name>)) -> (Set<Name>, Set<Name>) 
    decreases p
{
    if p.len() == 0 {
        env
    } else {
        def_set(p.drop_first(), def_statement(p.first(), env))
    }
}

proof fn lemma_compose_wf(a: Seq<Statement>, b: Seq<Statement>, env: (Set<Name>, Set<Name>)) 
    ensures def_set((a + b), env) == def_set(b, def_set(a, env)),
            wf_stms(a + b, env) == (wf_stms(a, env) && wf_stms(b, def_set(a, env)))
    decreases a.len()
{
    if a.len() > 0 {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_compose_wf(a.drop_first(), b, def_statement(a.first(), env));
    }
}


proof fn lemma_ast_push(p: Seq<Statement>, i: Statement, env: (Set<Name>, Set<Name>)) 
    requires wf_stms(p, env),
             i.wf(def_set(p, env))
    ensures wf_stms(p.push(i), env),
            def_set(p.push(i), env) =~= def_statement(i, def_set(p, env))
{
    assert(p.push(i) == p + seq![i]);
    reveal_with_fuel(def_set, 2);
    reveal_with_fuel(wf_stms, 2);
    lemma_compose_wf(p, seq![i], env);
}
}
