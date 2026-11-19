//! Facts about source-program semantics, independent of any particular pass.
// Everything here is ghost code, so the imports only exist under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::ast::*;
#[cfg(verus_only)]
use crate::ir::name::Name;
use vstd::prelude::*;

verus! {

/// Splitting `a + b`: the scope after it is the scope after `b`, started from where `a`
/// left off; running it runs `b` only if `a` finished normally; and it is well-formed when
/// both halves are and `a`'s last statement (no longer last) doesn't always return.
pub proof fn lemma_ast_compose(a: Seq<Statement>, b: Seq<Statement>, env: Scope, m: Map<Name, i64>, f: nat)
    ensures
        declared(a + b, env) == declared(b, declared(a, env)),
        exec_stms(a + b, m, f) == match exec_stms(a, m, f) {
            Outcome::Normal(m) => exec_stms(b, m, f),
            other => other,
        },
        wf_stms(a + b, env) == (wf_stms(a, env) && wf_stms(b, declared(a, env))
            && (a.len() > 0 && b.len() > 0 ==> !a.last().returns())),
    decreases a.len(),
{
    if a.len() == 0 {
        //assert(a + b =~= b);
    } else {
        let rest = a.drop_first();
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= rest + b);
        if rest.len() > 0 {
            assert(a.last() == rest.last());
        }
        let m2 = match a[0].step(m, f) {
            Outcome::Normal(m2) => m2,
            _ => m,
        };
        lemma_ast_compose(rest, b, a[0].declare(env), m2, f);
    }
}

/// Appending a statement: the scope and the variables each take one more step, and the
/// result is well-formed when the new statement is, in the scope declared so far.
pub proof fn lemma_ast_push(p: Seq<Statement>, s: Statement, env: Scope, m: Map<Name, i64>, f: nat)
    ensures
        declared(p.push(s), env) == s.declare(declared(p, env)),
        exec_stms(p.push(s), m, f) == exec_stms(p, m, f).then(s, f),
        wf_stms(p.push(s), env) == (wf_stms(p, env)
                                    && s.wf(declared(p, env))
                                    && (p.len() > 0 ==> !p.last().returns())),
{
    assert(p.push(s) =~= p + seq![s]);
    // Unfolding a one-statement sequence takes two steps: the statement, then the empty rest.
    assert(seq![s].drop_first() =~= Seq::<Statement>::empty());
    reveal_with_fuel(declared, 2);
    reveal_with_fuel(exec_stms, 2);
    reveal_with_fuel(wf_stms, 2);
    lemma_ast_compose(p, seq![s], env, m, f);
}

} // verus!
