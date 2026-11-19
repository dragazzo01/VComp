//! Source programs to three-address code.
//!
//! Each variable lives in its own register. The symbol table maps names to registers, and the
//! most recent entry for a name wins. Reading a variable emits no code: the expression's
//! result is just the variable's register. So `let y = x` copies `x` into a fresh register,
//! or assigning to one of them would change both.
use crate::ir::ast;
use crate::ir::name::Name;
use crate::ir::tempasm::*;
use crate::utils::name_map::NameMap;
// Proof-only imports: only present under Verus (plain `cargo build` erases ghost code).
#[cfg(verus_only)]
use crate::proof::ast::*;
#[cfg(verus_only)]
use crate::proof::tempasm::*;
use vstd::prelude::*;

verus! {

#[cfg(verus_only)]
broadcast use lemma_tempasm_defined_exec;

pub enum CompileErr {
    /// A variable is used before it is defined.
    Unbound(Name),
    /// More than `Reg::MAX` registers would be needed.
    TooManyRegs,
    /// Control flow (`if`, `while`, blocks) isn't compiled yet.
    Unsupported,
}

/// Appends the code for `e` to `out`, using fresh registers from `next` on.
/// Returns `(dst, next')`: `dst` holds the result.
fn compile_expr(
    e: &ast::Expr,
    tab: &NameMap<Reg>,
    next: Reg,
    out: &mut Vec<Instr>,
    Ghost(env): Ghost<Map<Name, i64>>,
) -> (res: Result<(Reg, Reg), CompileErr>)
    requires
        forall|x: Name| #[trigger] tab@.contains_key(x) ==> tab@[x] < next,
        env_agree(tab@, env, exec(old(out)@)),  // we match the source program up to this point
        wf_instrs(
            old(out)@,
            Set::empty(),
        ),  // every operand so far reads a defined register

    ensures
        res matches (Ok((reg, new_next))) ==> {
            let new = final(out)@.skip(old(out)@.len() as int);
            // needed to make sure registers are always valid
            &&& next <= new_next && reg < new_next  
            &&& wf_instrs(final(out)@, Set::empty())
            // we do infact create that register
            &&& exec(final(out)@).contains_key(
                reg,
            )
            // we correctly compute the result
            &&& exec(final(out)@)[reg] == e.eval(
                env,
            )
            // we match the source program up to this point
            &&& env_agree(
                tab@,
                env,
                exec(final(out)@),
            )
            // we don't delete any registers
            &&& forall|i: Reg| #[trigger]
                exec(old(out)@).contains_key(i) ==> exec(final(out)@).contains_key(
                    i,
                )
            &&& forall|i: Reg| i < next ==> exec(final(out)@)[i] == exec(old(out)@)[i]
        },
    decreases e,
{
    match e {
        ast::Expr::Const(n) => {
            if next == Reg::MAX {
                return Err(CompileErr::TooManyRegs);
            }
            let i = Instr::Move { dst: next, src: Operand::Imm(*n) };
            out.push(i);
            proof {
                lemma_tempasm_push(old(out)@, i, Set::empty(), Map::empty());
            }
            Ok((next, next + 1))
        },
        ast::Expr::Var(x) => 
            match tab.get(*x) {
                Some(r) => Ok((r, next)),
                None => Err(CompileErr::Unbound(*x)),
        },
        ast::Expr::Binop(a, op, b) => {
            let (da, n1) = compile_expr(a, tab, next, out, Ghost(env))?;
            let ghost after_a = out@;
            let (db, n2) = compile_expr(b, tab, n1, out, Ghost(env))?;
            let ghost after_b = out@;
            if n2 == Reg::MAX {
                return Err(CompileErr::TooManyRegs);
            }
            let i = match op {
                ast::Binop::Add => Instr::Binop {
                    dst: n2,
                    op: Binop::Add,
                    lhs: Operand::Temp(da),
                    rhs: Operand::Temp(db),
                },
                ast::Binop::Mul => Instr::Binop {
                    dst: n2,
                    op: Binop::Mul,
                    lhs: Operand::Temp(da),
                    rhs: Operand::Temp(db),
                },
            };
            
            out.push(i);
            proof {
                lemma_tempasm_push(after_b, i, Set::empty(), Map::empty());
                // `da` was defined by `a`'s code, and `b`'s code never deletes registers.
                assert(exec(after_a).contains_key(da));
            }
            Ok((n2, n2 + 1))
        },
    }
}

pub fn compile(p: &ast::Program) -> (r: Result<Program, CompileErr>)
    requires
        p.wf(),
    ensures
        r matches Ok(prog) ==> prog.wf() && p.eval() == prog.eval(),
{
    let mut code = Vec::new();
    let mut tab: NameMap<Reg> = NameMap::new();
    let mut next: Reg = 0;
    let mut i = 0;

    let ghost mut env: Map<Name, i64> = Map::empty();
    assert(p@.take(0) =~= Seq::<ast::Statement>::empty());
    while i < p.stmts.len()
        invariant
            p.wf(),
            i < p.stmts.len(),
            p@.last() is Return,  // just to make it so that verus doesn't reason about outside this loop
            forall|x: Name| #[trigger] tab@.contains_key(x) ==> tab@[x] < next,
            // Distinct names live in distinct registers, so writing one variable leaves the rest alone.
            forall|a: Name, b: Name|
                #[trigger] tab@.contains_key(a) && #[trigger] tab@.contains_key(b) && a != b
                    ==> tab@[a] != tab@[b],
            env_agree(tab@, env, exec(code@)),
            env == ast::exec_stms(p@.take(i as int), Map::empty(), u64::MAX as nat),
            wf_instrs(code@, Set::empty()),
        decreases p.stmts.len() - i,
    {
        let s = &p.stmts[i];
        // The rhs is compiled before the name is bound, so it can't see itself.
        match s {
            ast::Statement::Decl(dec) => {
                let (d, n) = compile_expr(&dec.rhs, &tab, next, &mut code, Ghost(env))?;
                // If the rhs is a variable, `d` is that variable's register: copy it into a
                // fresh one so the new name doesn't alias it (assignment would clobber both).
                let (r, n) = if d < next {
                    if n == Reg::MAX {
                        return Err(CompileErr::TooManyRegs);
                    }
                    let instr = Instr::Move { dst: n, src: Operand::Temp(d) };
                    proof {
                        lemma_tempasm_push(code@, instr, Set::empty(), Map::empty());
                    }
                    code.push(instr);
                    (n, n + 1)
                } else {
                    (d, n)
                };
                tab.insert(dec.name, r);
                proof {
                    lemma_ast_push(p@.take(i as int), p@[i as int], (Set::empty(), Set::empty()), Map::empty());
                    assert(p@.take(i + 1) =~= p@.take(i as int).push(p@[i as int]));
                    env = env.insert(dec.name, dec.rhs.eval(env));
                }
                next = n;
                i += 1;
            },
            ast::Statement::Assign(x, e) => {
                let (d, n) = compile_expr(e, &tab, next, &mut code, Ghost(env))?;
                let dst = tab.get(*x).ok_or(CompileErr::Unbound(*x))?;
                let instr = Instr::Move { dst, src: Operand::Temp(d) };
                proof {
                    lemma_ast_push(p@.take(i as int), p@[i as int], (Set::empty(), Set::empty()), Map::empty());
                    assert(p@.take(i + 1) =~= p@.take(i as int).push(p@[i as int]));
                    lemma_tempasm_push(code@, instr, Set::empty(), Map::empty());
                }
                code.push(instr);
                proof {
                    env = env.insert(*x, e.eval(env));
                }
                next = n;
                i += 1;

            },
            ast::Statement::Return(r) => {
                let (d, _) = compile_expr(r, &tab, next, &mut code, Ghost(env))?;
                proof {
                    // `p.wf()` puts the only `return` last, so the loop ran everything before it.
                    if i < p.stmts.len() - 1 {
                        assert(!(p@[i as int] is Return));
                    }
                    assert(p@.drop_last() =~= p@.take(i as int));
                }
                return Ok(Program { blocks: BasicBlock { instrs: code, term: Terminator::Ret(Operand::Temp(d)) } })
            },
            ast::Statement::If(..) | ast::Statement::While(..) | ast::Statement::Block(..) => {
                return Err(CompileErr::Unsupported);
            },
        }
    }
    unreachable!("Invalid input");
}

/*
Verification function
*/

/// The simulation relation for this pass: every bound name's register holds its source value.
spec fn env_agree(tab: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>) -> bool {
    &&& tab.dom() =~= env.dom()
    &&& forall|x: Name| #[trigger]
        tab.contains_key(x) ==> {
            &&& regs.contains_key(tab.get(x).unwrap_or(0))
            &&& regs.get(tab.get(x).unwrap_or(0)).unwrap_or(0) == env.get(x).unwrap_or(0)
        }
}

} // verus!
