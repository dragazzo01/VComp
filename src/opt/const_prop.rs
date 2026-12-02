use crate::ir::tempasm::{Program, BasicBlock, Instr, Operand, Reg};
use vstd::prelude::*;

verus! {
pub fn const_prop(_p: &mut Program)
requires old(_p).wf()
    ensures final(_p).wf() && forall|v: i64| old(_p).returns(v) <==> final(_p).returns(v)
{
}
}