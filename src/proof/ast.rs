//! Facts about source-program semantics, independent of any particular pass.
// Everything here is ghost code, so the imports only exist under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::ast::*;
#[cfg(verus_only)]
use crate::ir::name::Name;
use vstd::prelude::*;

verus! {

/// Appending a statement: the scope and the variables each take one more step, and the
/// result is well-formed when the new statement is, in the scope declared so far.
pub proof fn lemma_ast_push(p: Seq<Statement>, s: Statement, env: Scope, m: Map<Name, i64>)
    ensures
        declared(p.push(s), env) == s.declare(declared(p, env)),
        exec_stms(p.push(s), m) == s.step(exec_stms(p, m)),
        wf_stms(p.push(s), env) == (wf_stms(p, env) && s.wf(declared(p, env))),
{
    assert(p.push(s).drop_last() =~= p);
    assert forall|k: int| 0 <= k <= p.len() implies #[trigger] p.push(s).take(k) == p.take(k) by {
        assert(p.push(s).take(k) =~= p.take(k));
    }
    assert(p.take(p.len() as int) =~= p);
    if wf_stms(p.push(s), env) {
        assert(p.push(s)[p.len() as int].wf(declared(p.push(s).take(p.len() as int), env)));
        assert forall|k: int| 0 <= k < p.len() implies #[trigger] p[k].wf(declared(p.take(k), env)) by {
            assert(p.push(s)[k].wf(declared(p.push(s).take(k), env)));
        }
    }
}

} // verus!
