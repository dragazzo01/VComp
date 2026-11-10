//! Facts about source-program semantics, independent of any particular pass.
// Everything here is ghost code, so the imports only exist under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::ast::{Program, Statement};
#[cfg(verus_only)]
use crate::ir::name::Name;
use vstd::prelude::*;

verus! {

/// Evaluating from statement `i` when it is a `Decl` is evaluating from `i + 1` with the
/// declaration's value bound.
pub proof fn lemma_ast_step(p: Seq<Statement>, i: int, env: Map<Name, i64>)
    requires
        0 <= i < p.len(),
        p[i] matches Statement::Decl(dec),
    ensures
        p[i] matches Statement::Decl(dec) ==> Program::eval_stms(p.skip(i), env)
            == Program::eval_stms(p.skip(i + 1), env.insert(dec.name, dec.rhs.eval(env))),
{
    assert(p.skip(i).first() == p[i]);
    assert(p.skip(i).drop_first() == p.skip(i + 1));
}

} // verus!
