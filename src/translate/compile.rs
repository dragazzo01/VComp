//! Source programs to three-address code.
//!
//! Each variable lives in a register. The symbol table maps names to registers, and the
//! most recent entry for a name wins, which is how shadowing works. Reading a variable emits
//! no code: the expression's result is just the variable's register. That only works because
//! variables are immutable, so `mut` will need copies once assignment exists.
use crate::ir::ast::{self, Statement};
use crate::ir::name::Name;
use crate::ir::tempasm::*;
use vstd::prelude::*;

verus! {

pub enum CompileErr {
    /// A variable is used before it is defined.
    Unbound(Name),
    /// More than `Reg::MAX` registers would be needed.
    TooManyRegs,
}

/// Symbol table, oldest binding first. Viewed as a `Map`, where later bindings win.
struct SymTab {
    entries: Vec<(Name, Reg)>,
}

/// The map a sequence of bindings denotes: later entries overwrite earlier ones.
spec fn bindings_map(tab: Seq<(Name, Reg)>) -> Map<Name, Reg>
    decreases tab.len(),
{
    if tab.len() == 0 {
        Map::empty()
    } else {
        let (n, r) = tab.last();
        bindings_map(tab.drop_last()).insert(n, r)
    }
}

impl View for SymTab {
    type V = Map<Name, Reg>;

    // `closed` because `SymTab` is private: the body is still visible inside this module.
    closed spec fn view(&self) -> Map<Name, Reg> {
        bindings_map(self.entries@)
    }
}

impl SymTab {
    fn new() -> (r: Self)
        ensures
            r@.len() == 0,
    {
        SymTab { entries: Vec::new() }
    }

    /// Binds `x` to `r`, shadowing any earlier binding of `x`.
    fn bind(&mut self, x: Name, r: Reg)
        ensures
            final(self)@ =~= old(self)@.insert(x, r),
    {
        self.entries.push((x, r));
        assert(self.entries@.drop_last() =~= old(self).entries@);
    }

    /// The register of the most recent binding of `x`.
    fn lookup(&self, x: Name) -> (r: Option<Reg>)
        ensures
            r == self@.get(x),
    {
        let mut i = self.entries.len();
        assert(self.entries@ =~= self.entries@.take(i as int));
        while i > 0
            invariant
                i <= self.entries.len(),
                bindings_map(self.entries@).get(x) == bindings_map(
                    (self.entries)@.take(i as int),
                ).get(x),
            decreases i,
        {
            i -= 1;
            let ghost s = self.entries@;
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            assert(s.take(i + 1).last() == s[i as int]);
            if self.entries[i].0.same(x) {
                return Some(self.entries[i].1);
            }
        }
        None
    }
}

/// Appends the code for `e` to `out`, using fresh registers from `next` on.
/// Returns `(dst, next')`: `dst` holds the result.
fn compile_expr(
    e: &ast::Expr,
    tab: &SymTab,
    next: Reg,
    out: &mut Vec<Instr>,
    Ghost(env): Ghost<Map<Name, i64>>,
) -> (res: Result<(Reg, Reg), CompileErr>)
    requires
        forall|x: Name| #[trigger] tab@.contains_key(x) ==> tab@[x] < next,
        env_agree(tab@, env, old(out)@),  // we match the source program up to this point
        no_return(old(out)@),  // we don't have any returns in the instruction stream
        Program::wf_instrs(
            old(out)@,
            Set::empty(),
        ),  // every operand so far reads a defined register

    ensures
        res matches (Ok((reg, new_next))) ==> {
            &&& next <= new_next && reg
                < new_next  // needed to make sure registers are always valid
            &&& Program::wf_instrs(final(out)@, Set::empty())
            &&& no_return(
                final(out)@,
            )  // we never insert a return into the instruction stream
            &&& exec(final(out)@).contains_key(
                reg,
            )  // we do infact create that register
            &&& exec(final(out)@)[reg] == e.eval(
                env,
            )  // we correctly compute the result
            &&& env_agree(
                tab@,
                env,
                final(out)@,
            )  // we match the source program up to this point
            &&& forall|i: Reg| #[trigger]
                exec(old(out)@).contains_key(i) ==> exec(final(out)@).contains_key(
                    i,
                )  // we don't delete any registers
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
            assert(exec(out@) =~= exec(old(out)@).insert(next, *n)) by {
                assert(out@ =~= old(out)@ + seq![i]);
                lemma_exec_single(i, exec(old(out)@));
                Program::compose_lemma(old(out)@, seq![i], Map::empty());
            };
            proof {
                assert(out@ =~= old(out)@ + seq![i]);
                lemma_empty_dom();
                Program::wf_compose_lemma(old(out)@, seq![i], Map::empty());
                lemma_wf_single(i, exec(old(out)@).dom());
            }
            Ok((next, next + 1))
        },
        ast::Expr::Var(x) => match tab.lookup(*x) {
            Some(r) => Ok((r, next)),
            None => Err(CompileErr::Unbound(*x)),
        },
        ast::Expr::Binop(a, op, b) => {
            let (da, n1) = compile_expr(a, tab, next, out, Ghost(env))?;
            let ghost after_a = out@;
            let (db, n2) = compile_expr(b, tab, n1, out, Ghost(env))?;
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
            let ghost old_out = out@;
            let ghost v = match op {
                ast::Binop::Add => exec(old_out)[da].wrapping_add(exec(old_out)[db]),
                ast::Binop::Mul => exec(old_out)[da].wrapping_mul(exec(old_out)[db]),
            };
            out.push(i);
            assert(exec(out@) =~= exec(old_out).insert(n2, v)) by {
                assert(out@ =~= old_out + seq![i]);
                lemma_exec_single(i, exec(old_out));
                Program::compose_lemma(old_out, seq![i], Map::empty());
            };
            proof {
                // `da` was defined by `a`'s code, and `b`'s code never deletes registers.
                assert(exec(after_a).contains_key(da));
                assert(out@ =~= old_out + seq![i]);
                lemma_empty_dom();
                Program::wf_compose_lemma(old_out, seq![i], Map::empty());
                lemma_wf_single(i, exec(old_out).dom());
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
    let mut tab = SymTab::new();
    let mut next: Reg = 0;
    let mut i = 0;

    let ghost mut env: Map<Name, i64> = Map::empty();
    assert(p@.skip(0) =~= p@);
    while i < p.stmts.len()
        invariant
            i < p.stmts.len(),
            p@.last() is Return,  // just to make it so that verus doesn't reason about outside this loop
            forall|x: Name| #[trigger] tab@.contains_key(x) ==> tab@[x] < next,
            env_agree(tab@, env, code@),
            no_return(code@),
            p.eval() == ast::Program::eval_stms(p@.skip(i as int), env),
            Program::wf_instrs(code@, Set::empty()),
        decreases p.stmts.len() - i,
    {
        let s = &p.stmts[i];
        // The rhs is compiled before the name is bound, so it can't see itself.
        match s {
            ast::Statement::Decl(dec) => {
                let (d, n) = compile_expr(&dec.rhs, &tab, next, &mut code, Ghost(env))?;
                tab.bind(dec.name, d);
                proof {
                    lemma_ast_step(p@, i as int, env);
                    env = env.insert(dec.name, dec.rhs.eval(env));

                }
                next = n;
                i += 1;

            },
            ast::Statement::Return(r) => {
                let (d, _) = compile_expr(r, &tab, next, &mut code, Ghost(env))?;
                let ghost old = code@;
                let o = Operand::Temp(d);
                code.push(Instr::Ret(o));
                assert(r.eval(env) == eval_stms(code@, Map::empty())) by {
                    Program::eval_lemma(old, o, Map::empty());
                };
                proof {
                    assert(code@ =~= old + seq![Instr::Ret(o)]);
                    lemma_empty_dom();
                    Program::wf_compose_lemma(old, seq![Instr::Ret(o)], Map::empty());
                    lemma_wf_single(Instr::Ret(o), exec(old).dom());
                }
                return Ok(Program { code })
            },
        }
    }
    unreachable!("Invalid input");
}

/*
Verification function
*/

spec fn env_agree(tab: Map<Name, Reg>, env: Map<Name, i64>, code: Seq<Instr>) -> bool {
    &&& tab.dom() =~= env.dom()
    &&& forall|x: Name| #[trigger]
        tab.contains_key(x) ==> {
            &&& exec(code).contains_key(tab[x])
            &&& exec(code)[tab[x]] == env[x]
        }
}

spec fn no_return(s: Seq<Instr>) -> bool {
    forall|i| 0 <= i < s.len() ==> !(s[i] is Ret)
}

/// Running a single non-`Ret` instruction is one step of `exec_stms`: it writes `dst`.
proof fn lemma_exec_single(i: Instr, m: Map<Reg, i64>)
    requires
        !(i is Ret),
    ensures
        exec_stms(seq![i], m) == match i {
            Instr::Move { dst, src } => m.insert(dst, src.eval(m)),
            Instr::Binop { dst, op, lhs, rhs } => {
                let a = lhs.eval(m);
                let b = rhs.eval(m);
                m.insert(
                    dst,
                    match op {
                        Binop::Add => a.wrapping_add(b),
                        Binop::Mul => a.wrapping_mul(b),
                    },
                )
            },
            Instr::Ret(_) => m,
        },
{
    // The tail after the one instruction is empty, so the second unfolding hits the base case.
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
    reveal_with_fuel(exec_stms, 2);
}

/// Well-formedness of a single instruction is just its operands being defined.
proof fn lemma_wf_single(i: Instr, s: Set<Reg>)
    ensures
        Program::wf_instrs(seq![i], s) == match i {
            Instr::Move { dst: _, src } => src.wf(s),
            Instr::Binop { dst: _, op: _, lhs, rhs } => lhs.wf(s) && rhs.wf(s),
            Instr::Ret(o) => o.wf(s),
        },
{
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
    reveal_with_fuel(Program::wf_instrs, 2);
}

/// `wf_instrs(code, Set::empty())` checks against `exec(..)` started from the empty map.
proof fn lemma_empty_dom()
    ensures
        Map::<Reg, i64>::empty().dom() == Set::<Reg>::empty(),
{
    assert(Map::<Reg, i64>::empty().dom() =~= Set::<Reg>::empty());
}

proof fn lemma_ast_step(p: Seq<Statement>, i: int, env: Map<Name, i64>)
    requires
        0 <= i < p.len(),
        p[i] matches Statement::Decl(dec),
    ensures
        p[i] matches Statement::Decl(dec) ==> ast::Program::eval_stms(p.skip(i), env)
            == ast::Program::eval_stms(p.skip(i + 1), env.insert(dec.name, dec.rhs.eval(env))),
{
    assert(p.skip(i).first() == p[i]);
    assert(p.skip(i).drop_first() == p.skip(i + 1));
}

} // verus!
