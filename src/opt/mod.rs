//! Optimization passes: local constant propagation, then dead-code elimination.
use crate::ir::tempasm::Program;

mod const_prop;
mod dce;
use const_prop::local_prop;
use dce::dce;
use vstd::prelude::*;

verus! {
pub fn optimize(p: &mut Program)
    requires old(p).wf()
    ensures final(p).wf() && forall|v: i64| old(p).returns(v) <==> final(p).returns(v)
{
    local_prop(p);
    dce(p);
}
}
