//! Source programs to three-address code.
//!
//! Each variable lives in a register. The symbol table maps names to registers, and the
//! most recent entry for a name wins, which is how shadowing works. Reading a variable emits
//! no code: the expression's result is just the variable's register. That only works because
//! variables are immutable, so `mut` will need copies once assignment exists.
use crate::ir::ast;
use crate::ir::name::Name;
use crate::ir::tempasm::*;
// Proof-only imports: only present under Verus (plain `cargo build` erases ghost code).
#[cfg(verus_only)]
use crate::proof::ast::*;
#[cfg(verus_only)]
use crate::proof::tempasm::*;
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
                lemma_push(old(out)@, i);
            }
            Ok((next, next + 1))
        },
        ast::Expr::Var(x) => 
            match tab.lookup(*x) {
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
                lemma_push(after_b, i);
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
            // Distinct names live in distinct registers, so writing one variable leaves the rest alone.
            forall|a: Name, b: Name|
                #[trigger] tab@.contains_key(a) && #[trigger] tab@.contains_key(b) && a != b
                    ==> tab@[a] != tab@[b],
            env_agree(tab@, env, exec(code@)),
            p.eval() == ast::eval_stms(p@.skip(i as int), env),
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
                        lemma_push(code@, instr);
                    }
                    code.push(instr);
                    (n, n + 1)
                } else {
                    (d, n)
                };
                tab.bind(dec.name, r);
                proof {
                    lemma_ast_step(p@, i as int, env);
                    env = env.insert(dec.name, dec.rhs.eval(env));
                }
                next = n;
                i += 1;
            },
            ast::Statement::Assign(x, e) => {
                let (d, n) = compile_expr(e, &tab, next, &mut code, Ghost(env))?;
                let dst = tab.lookup(*x).ok_or(CompileErr::Unbound(*x))?;
                let instr = Instr::Move { dst, src: Operand::Temp(d) };
                proof {
                    lemma_ast_step(p@, i as int, env);
                    lemma_push(code@, instr);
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
                    lemma_defined(code@, Map::empty());
                    lemma_empty_dom();
                }
                return Ok(Program { blocks: BasicBlock { instrs: code, term: Terminator::Ret(Operand::Temp(d)) } })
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
            &&& regs.contains_key(tab[x])
            &&& regs[tab[x]] == env[x]
        }
}

} // verus!
