//! Source programs to three-address code.
//!
//! Each variable lives in its own register. The symbol table maps names to registers, and the
//! most recent entry for a name wins. Reading a variable emits no code: the expression's
//! result is just the variable's register. So `let y = x` copies `x` into a fresh register,
//! or assigning to one of them would change both.
use crate::ir::ast;
use crate::ir::name::{Name, NameMap};
use crate::ir::tempasm::*;
// Proof-only imports: only present under Verus (plain `cargo build` erases ghost code).
#[cfg(verus_only)]
use crate::proof::ast::*;
#[cfg(verus_only)]
use crate::proof::tempasm::*;
use vstd::prelude::*;
// Not from the prelude, which only exports it under Verus: plain `cargo build` needs it too.
use vstd::pervasive::unreached;

verus! {

/// The only way compiling a wf program can fail. (An unbound variable, or control falling off
/// the end without returning, can't happen in a wf program: both are proved unreachable.)
pub enum CompileErr {
    /// More than `Reg::MAX` registers would be needed.
    TooManyRegs,
}

/// Appends the code for `e` to `out`, using fresh registers from `next` on.
/// Returns `(dst, next')`: `dst` holds the result.
///
/// wf: `out` is the start of a block whose entry set is `entry`. If every variable's register
/// is defined so far, the appended code only reads defined registers and defines `dst`.
///
/// Semantics: from any registers agreeing with `env`, the appended code leaves `e`'s value in
/// `dst` and doesn't touch any register below `next` (so every variable keeps its value).
fn compile_expr(
    e: &ast::Expr,
    tab: &NameMap<Reg>,
    next: Reg,
    out: &mut Vec<Instr>,
    Ghost(entry): Ghost<Set<Reg>>,
) -> (res: Result<(Reg, Reg), CompileErr>)
    requires
        e.wf(tab@.dom()),
        wf_instrs(old(out)@, entry),
        regs_defined(tab@, defined(old(out)@, entry)),
        tab_ok(tab@, next),
    ensures
        res matches Ok((reg, new_next)) ==> {
            &&& wf_instrs(final(out)@, entry)
            &&& defined(final(out)@, entry).contains(reg)
            &&& defined(old(out)@, entry).subset_of(defined(final(out)@, entry))
            &&& next <= new_next && reg < new_next
            &&& old(out)@.is_prefix_of(final(out)@)
            &&& expr_sim(final(out)@.skip(old(out)@.len() as int), *e, tab@, reg, next)
        },
    decreases e,
{
    match e {
        ast::Expr::Const(n) => {
            if next == Reg::MAX {
                return Err(CompileErr::TooManyRegs);
            }
            let i = Instr::Move { dst: next, src: Operand::Imm(*n) };
            proof {
                lemma_tempasm_push(out@, i, entry, Map::empty());
            }
            out.push(i);
            proof {
                let new = out@.skip(old(out)@.len() as int);
                assert(new =~= seq![i]);
                assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>| #[trigger] env_agree(tab@, env, regs) implies {
                    let r = exec_instrs(new, regs);
                    &&& r.get(next).unwrap_or(0) == e.eval(env)
                    &&& frame(regs, r, next)
                } by {
                    lemma_exec_one(i, regs);
                }
            }
            Ok((next, next + 1))
        },
        ast::Expr::Var(x) => 
            match tab.get(x) {
                Some(r) => {
                    Ok((r, next))
                },
                // `e.wf` puts every variable in `tab`.
                None => unreached(),
        },
        ast::Expr::Binop(a, op, b) => {
            let ghost o0 = out@;
            let (da, n1) = compile_expr(a, tab, next, out, Ghost(entry))?;
            let ghost o1 = out@;
            proof { lemma_tab_ok_mono(tab@, next, n1); }
            let (db, n2) = compile_expr(b, tab, n1, out, Ghost(entry))?;
            let ghost o2 = out@;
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
            proof {
                lemma_tempasm_push(out@, i, entry, Map::empty());
            }
            out.push(i);
            proof {
                let na = o1.skip(o0.len() as int);
                let nb = o2.skip(o1.len() as int);
                let new = out@.skip(o0.len() as int);
                assert(new =~= na + nb + seq![i]);
                assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>| #[trigger] env_agree(tab@, env, regs) implies {
                    let r = exec_instrs(new, regs);
                    &&& r.get(n2).unwrap_or(0) == e.eval(env)
                    &&& frame(regs, r, next)
                } by {
                    lemma_tempasm_compose(na + nb, seq![i], Set::empty(), regs);
                    lemma_tempasm_compose(na, nb, Set::empty(), regs);
                    let ra = exec_instrs(na, regs);
                    let rb = exec_instrs(nb, ra);
                    lemma_exec_one(i, rb);
                    // `b`'s code runs with every variable as `a`'s code left it: unchanged.
                    lemma_agree_frame(tab@, env, regs, ra, next);
                    let r = exec_instrs(new, regs);
                    match op {
                        ast::Binop::Add => assert(r.get(n2).unwrap_or(0) == e.eval(env)),
                        ast::Binop::Mul => assert(r.get(n2).unwrap_or(0) == e.eval(env)),
                    }
                    assert forall|x: Reg| x < next implies #[trigger] r.get(x) == regs.get(x) by {
                        assert(rb.get(x) == ra.get(x));
                    }
                }
            }
            Ok((n2, n2 + 1))
        },
    }
}

/*
Semantics. The simulation relation is `env_agree`: each variable in scope holds its source
value in its register. Only names in `tab` are constrained: the AST never removes a name when
its scope ends, but `tab` does (see `compile_stmt`).
*/

/// Every variable in scope holds its source value in its register.
spec fn env_agree(tab: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>) -> bool {
    forall|x: Name| #[trigger] tab.contains_key(x) ==> regs.get(tab[x]).unwrap_or(0) == env.get(x).unwrap_or(0)
}

/// Variables live below `next`, in distinct registers (so assigning one leaves the rest alone).
spec fn tab_ok(tab: Map<Name, Reg>, next: Reg) -> bool {
    &&& forall|x: Name| #[trigger] tab.contains_key(x) ==> tab[x] < next
    &&& forall|a: Name, b: Name| #[trigger] tab.contains_key(a) && #[trigger] tab.contains_key(b) && a != b ==> tab[a] != tab[b]
}

/// `r` agrees with `regs` on every register below `next`.
spec fn frame(regs: Map<Reg, i64>, r: Map<Reg, i64>, next: Reg) -> bool {
    forall|x: Reg| x < next ==> #[trigger] r.get(x) == regs.get(x)
}

/// `code` computes `e` into `reg` from any registers agreeing with `env`, without touching
/// a register below `next`.
spec fn expr_sim(code: Seq<Instr>, e: ast::Expr, tab: Map<Name, Reg>, reg: Reg, next: Reg) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>| #[trigger] env_agree(tab, env, regs) ==> {
        let r = exec_instrs(code, regs);
        &&& r.get(reg).unwrap_or(0) == e.eval(env)
        &&& frame(regs, r, next)
    }
}

proof fn lemma_exec_one(i: Instr, regs: Map<Reg, i64>)
    ensures exec_instrs(seq![i], regs) == i.step(regs),
{
    reveal_with_fuel(exec_instrs, 2);
}

proof fn lemma_tab_ok_mono(tab: Map<Name, Reg>, n0: Reg, n1: Reg)
    requires tab_ok(tab, n0), n0 <= n1,
    ensures tab_ok(tab, n1),
{}

/// Code that leaves every variable's register alone keeps `env_agree`.
proof fn lemma_agree_frame(tab: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>, r: Map<Reg, i64>, next: Reg)
    requires env_agree(tab, env, regs), frame(regs, r, next), tab_ok(tab, next),
    ensures env_agree(tab, env, r),
{}

/// Fewer variables in scope: agreement on more names implies agreement on fewer.
proof fn lemma_agree_submap(t0: Map<Name, Reg>, t1: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>)
    requires env_agree(t1, env, regs), t0.submap_of(t1),
    ensures env_agree(t0, env, regs),
{
    assert forall|x: Name| #[trigger] t0.contains_key(x) implies regs.get(t0[x]).unwrap_or(0) == env.get(x).unwrap_or(0) by {
        assert(t1.contains_key(x));
    }
}

/*
wf bookkeeping. A block's entry set (`ins[l]`) is what is defined at the point control first
reaches it: for the entry block nothing, otherwise what the block jumping to it has defined
by then. Along any path the defined set only grows, so every jump lands in a block whose
entry set it covers. Placeholders (empty, `ret $0`) are wf under any entry set, so `code` is
`wf_with(code, ins)` at every point during compilation, not just at the end.
*/

/// Every variable in scope lives in a register in `regs`.
spec fn regs_defined(tab: Map<Name, Reg>, regs: Set<Reg>) -> bool {
    forall|x: Name| #[trigger] tab.contains_key(x) ==> regs.contains(tab[x])
}

/// The registers defined at the end of the open block `b` so far.
spec fn open_out(b: OpenBlock, ins: Seq<Set<Reg>>) -> Set<Reg> {
    defined(b.instrs@, ins[b.label as int])
}

/// What the wf proof needs about a block still being filled: it has a slot, its instructions
/// so far are wf under its entry set, and every variable in scope is defined by now.
spec fn open_wf(b: OpenBlock, ins: Seq<Set<Reg>>, tab: Map<Name, Reg>) -> bool {
    &&& b.label < ins.len()
    &&& wf_instrs(b.instrs@, ins[b.label as int])
    &&& regs_defined(tab, open_out(b, ins))
}

/// `ins` only grows: the entry sets already chosen never change.
spec fn extends_ins(a: Seq<Set<Reg>>, b: Seq<Set<Reg>>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|l: int| 0 <= l < a.len() ==> #[trigger] b[l] == a[l]
}

/// Every target of `term` is a block whose entry set `out` covers.
spec fn edges_ok(term: Terminator, ins: Seq<Set<Reg>>, out: Set<Reg>) -> bool {
    match term {
        Terminator::Ret(..) => true,
        Terminator::Jump(l) => l < ins.len() && ins[l as int].subset_of(out),
        Terminator::Branch(_, t, e) =>
            t < ins.len() && ins[t as int].subset_of(out) && e < ins.len() && ins[e as int].subset_of(out),
    }
}

/*
Semantics of statements. `code` has holes while compiling (placeholders that are sealed
later), so a statement's guarantee is about every program `p` that *fills* the code the way
the caller will: `p` matches every block this call committed (the ones it created or was
handed, except the one it leaves open), and the block left open is a prefix of `p`'s.
For such `p`, running from `cur`'s current end simulates the statement (`stmt_sim`).
*/

/// The open block as a position: its label and how many instructions it has so far.
spec fn pos(ob: Option<OpenBlock>) -> Option<(Label, int)> {
    match ob {
        Some(b) => Some((b.label, b.instrs@.len() as int)),
        None => None,
    }
}

spec fn is_open(ob: Option<OpenBlock>, m: int) -> bool {
    match ob {
        Some(b) => b.label as int == m,
        None => false,
    }
}

/// Label `m` was committed by a call that started with `lo` blocks and handed-in block
/// `cur`, ended with `hi` blocks, and left `ob` open.
spec fn owns(lo: int, hi: int, cur: Label, ob: Option<OpenBlock>, m: int) -> bool {
    ((lo <= m < hi) || m == cur as int) && !is_open(ob, m)
}

#[verifier::opaque]
spec fn fills(p: Program, code: Seq<BasicBlock>, lo: int, cur: Label, ob: Option<OpenBlock>) -> bool {
    &&& code.len() <= p.blocks@.len()
    &&& forall|m: int| #[trigger] owns(lo, code.len() as int, cur, ob, m) ==> p.blocks@[m] == code[m]
    &&& ob matches Some(b) ==> b.label < p.blocks@.len() && b.instrs@.is_prefix_of(p.blocks@[b.label as int].instrs@)
}

/// What becomes of `cur`'s instructions: still a prefix of the block, sealed or still open.
spec fn cur_kept(instrs: Seq<Instr>, label: Label, code: Seq<BasicBlock>, r: Option<OpenBlock>) -> bool {
    if is_open(r, label as int) {
        r matches Some(b) && instrs.is_prefix_of(b.instrs@)
    } else {
        instrs.is_prefix_of(code[label as int].instrs@)
    }
}

/// A bound on the AST fuel `s` can spend without its compiled code making a block transfer:
/// one per statement it contains (itself included). Every other unit of fuel pays for a loop
/// iteration, and each iteration costs the compiled code at least one jump.
spec fn stmt_size(s: ast::Statement) -> nat
    decreases s,
{
    match s {
        ast::Statement::If(_, then, els) => 1 + stmt_size(*then) + match els {
            Some(e) => stmt_size(*e),
            None => 0,
        },
        ast::Statement::While(_, body) => 1 + stmt_size(*body),
        ast::Statement::Block(body) => 1 + stms_size(body@),
        _ => 1,
    }
}

spec fn stms_size(ss: Seq<ast::Statement>) -> nat
    decreases ss,
{
    if ss.len() == 0 { 0 } else { stmt_size(ss[0]) + stms_size(ss.drop_first()) }
}

/// Running from `(l, k)` with `regs` gives no result with any fuel up to `b`.
spec fn no_result(p: Program, l: Label, k: int, regs: Map<Reg, i64>, b: int) -> bool {
    forall|fuel: nat| fuel <= b ==> #[trigger] run_at(p, l, k, regs, fuel) is None
}

/// Running from `(l, k)` with `regs` matches outcome `o`, reached with AST fuel `f` by a
/// statement of size `sz`: finishing normally reaches `tgt` with `env_agree` for `tab`;
/// returning returns the same value; running out of fuel means no result with fuel `f - sz`.
spec fn outcome_sim(p: Program, o: ast::Outcome, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>, tgt: Option<(Label, int)>, f: nat, sz: nat) -> bool {
    match o {
        ast::Outcome::Normal(env1) => tgt is Some && normal_sim(p, env1, tab, l, k, regs, tgt->Some_0.0, tgt->Some_0.1),
        ast::Outcome::Returned(v) => exists|fuel: nat| #[trigger] run_at(p, l, k, regs, fuel) == Some(v),
        ast::Outcome::OutOfFuel => no_result(p, l, k, regs, f - sz),
    }
}

#[verifier::opaque]
spec fn stmt_sim(p: Program, s: ast::Statement, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, l: Label, k: int, tgt: Option<(Label, int)>) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) ==>
        #[trigger] outcome_sim(p, s.step(env, f), tab1, l, k, regs, tgt, f, stmt_size(s))
}

#[verifier::opaque]
spec fn stms_sim(p: Program, ss: Seq<ast::Statement>, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, l: Label, k: int, tgt: Option<(Label, int)>) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) ==>
        #[trigger] outcome_sim(p, ast::exec_stms(ss, env, f), tab1, l, k, regs, tgt, f, stms_size(ss))
}

/// Getting from `(l0, k0)` to `(l1, k1)` takes `c` transfers, so no result from `(l1, k1)`
/// with fuel up to `b` means none from `(l0, k0)` with fuel up to `b + c`.
proof fn lemma_no_result_prefix(
    p: Program, l0: Label, k0: int, r0: Map<Reg, i64>, l1: Label, k1: int, r1: Map<Reg, i64>, c: nat, b: int,
)
    requires
        reach(p, l0, k0, r0, l1, k1, r1, c),
        no_result(p, l1, k1, r1, b),
    ensures
        no_result(p, l0, k0, r0, b + c),
{
    assert forall|fuel: nat| fuel <= b + c implies #[trigger] run_at(p, l0, k0, r0, fuel) is None by {
        if fuel >= c {
            assert(run_at(p, l1, k1, r1, (fuel - c) as nat) == run_at(p, l0, k0, r0, fuel));
        } else {
            // `c` fuel only gets as far as `(l1, k1)`, with none left: no result yet.
            assert(run_at(p, l1, k1, r1, 0) == run_at(p, l0, k0, r0, c));
            lemma_run_at_mono(p, l0, k0, r0, fuel, c);
        }
    }
}

/// From `(l, k)`, some number of transfers reaches `(l1, k1)` with registers agreeing with `env1`.
spec fn normal_sim(p: Program, env1: Map<Name, i64>, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>, l1: Label, k1: int) -> bool {
    exists|regs1: Map<Reg, i64>, c: nat| env_agree(tab, env1, regs1) && #[trigger] reach(p, l, k, regs, l1, k1, regs1, c)
}

/// The block ending at `pos` (if any) ends in `jump j`.
spec fn jumps_to(p: Program, pos: Option<(Label, int)>, j: Label) -> bool {
    pos matches Some((tl, tk)) ==> {
        &&& tl < p.blocks.len()
        &&& tk == p.blocks[tl as int].instrs@.len()
        &&& p.blocks[tl as int].term == Terminator::Jump(j)
    }
}

spec fn names(sc: ast::Scope) -> Set<Name> {
    sc.0.union(sc.1)
}

/// `if`: run the condition to the branch at the end of `l`, then an arm, which (unless it
/// returns) jumps to the join.
proof fn lemma_if_sim(
    p: Program, cond: ast::Expr, then: Box<ast::Statement>, els: Option<Box<ast::Statement>>,
    tab: Map<Name, Reg>, next: Reg, l: Label, k0: int, c: Reg,
    then_l: Label, then_tab: Map<Name, Reg>, then_pos: Option<(Label, int)>,
    else_l: Label, else_tab: Map<Name, Reg>, else_pos: Option<(Label, int)>,
    join_l: Label, out: Option<(Label, int)>,
)
    requires
        l < p.blocks.len(),
        0 <= k0 <= p.blocks[l as int].instrs@.len(),
        p.blocks[l as int].term == Terminator::Branch(Operand::Temp(c), then_l, else_l),
        expr_sim(p.blocks[l as int].instrs@.skip(k0), cond, tab, c, next),
        tab_ok(tab, next),
        stmt_sim(p, *then, tab, then_tab, then_l, 0, then_pos),
        tab.submap_of(then_tab),
        jumps_to(p, then_pos, join_l),
        then_pos is Some ==> out == Some((join_l, 0int)),
        els is None ==> else_l == join_l && out == Some((join_l, 0int)),
        els matches Some(e) ==> {
            &&& stmt_sim(p, *e, tab, else_tab, else_l, 0, else_pos)
            &&& tab.submap_of(else_tab)
            &&& jumps_to(p, else_pos, join_l)
            &&& else_pos is Some ==> out == Some((join_l, 0int))
        },
    ensures
        stmt_sim(p, ast::Statement::If(cond, then, els), tab, tab, l, k0, out),
{
    reveal(stmt_sim);
    let s = ast::Statement::If(cond, then, els);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab, l, k0, regs, out, f, stmt_size(s)) by {
        if f > 0 {
            let is = p.blocks[l as int].instrs@;
            let n = is.len() as int;
            let rc = exec_instrs(is.skip(k0), regs);
            lemma_reach_term(p, l, rc);
            let tgt = next_label(p.blocks[l as int].term, rc);
            lemma_reach_trans(p, l, k0, regs, l, n, rc, tgt, 0, rc, 0, 1);
            // From `cur`'s end, one transfer reaches the arm the condition picks.
            let f1 = (f - 1) as nat;
            if cond.eval(env) != 0 {
                lemma_arm_sim(p, *then, tab, then_tab, l, k0, regs, then_l, rc, env, f1, then_pos, join_l, out);
            } else if let Some(e) = els {
                lemma_arm_sim(p, *e, tab, else_tab, l, k0, regs, else_l, rc, env, f1, else_pos, join_l, out);
            }
        }
    }
}

/// One arm of an `if`, entered with one transfer from `(l, k0)`: its outcome, followed by the
/// jump to the join, is the outcome from `(l, k0)`.
proof fn lemma_arm_sim(
    p: Program, arm: ast::Statement, tab: Map<Name, Reg>, arm_tab: Map<Name, Reg>,
    l: Label, k0: int, regs: Map<Reg, i64>, arm_l: Label, rc: Map<Reg, i64>, env: Map<Name, i64>, f: nat,
    arm_pos: Option<(Label, int)>, join_l: Label, out: Option<(Label, int)>,
)
    requires
        reach(p, l, k0, regs, arm_l, 0, rc, 1),
        env_agree(tab, env, rc),
        stmt_sim(p, arm, tab, arm_tab, arm_l, 0, arm_pos),
        tab.submap_of(arm_tab),
        jumps_to(p, arm_pos, join_l),
        arm_pos is Some ==> out == Some((join_l, 0int)),
    ensures
        outcome_sim(p, arm.step(env, f), tab, l, k0, regs, out, f + 1, stmt_size(arm)),
{
    reveal(stmt_sim);
    assert(outcome_sim(p, arm.step(env, f), arm_tab, arm_l, 0, rc, arm_pos, f, stmt_size(arm)));
    match arm.step(env, f) {
        ast::Outcome::Normal(env1) => {
            let (tl, tk) = arm_pos.unwrap();
            let (r1, c1): (Map<Reg, i64>, nat) = choose|r1: Map<Reg, i64>, c1: nat|
                env_agree(arm_tab, env1, r1) && #[trigger] reach(p, arm_l, 0, rc, tl, tk, r1, c1);
            lemma_reach_term(p, tl, r1);
            lemma_reach_trans(p, l, k0, regs, tl, tk, r1, join_l, 0, r1, 1 + c1, 1);
            lemma_agree_submap(tab, arm_tab, env1, r1);
        },
        ast::Outcome::OutOfFuel => lemma_no_result_prefix(p, l, k0, regs, arm_l, 0, rc, 1, f - stmt_size(arm)),
        ast::Outcome::Returned(_) => {},
    }
}

/// `while`: by induction on the AST fuel, running the loop from the header's start matches
/// running the source loop. Each iteration is: condition, branch, body, jump back.
proof fn lemma_while_sim(
    p: Program, cond: ast::Expr, body: Box<ast::Statement>, tab: Map<Name, Reg>, next: Reg,
    h: Label, c: Reg, body_l: Label, body_tab: Map<Name, Reg>, body_pos: Option<(Label, int)>,
    exit_l: Label, f: nat,
)
    requires
        h < p.blocks.len(),
        p.blocks[h as int].term == Terminator::Branch(Operand::Temp(c), body_l, exit_l),
        expr_sim(p.blocks[h as int].instrs@, cond, tab, c, next),
        tab_ok(tab, next),
        stmt_sim(p, *body, tab, body_tab, body_l, 0, body_pos),
        tab.submap_of(body_tab),
        jumps_to(p, body_pos, h),
    ensures
        forall|env: Map<Name, i64>, regs: Map<Reg, i64>| env_agree(tab, env, regs) ==>
            #[trigger] outcome_sim(p, ast::Statement::While(cond, body).step(env, f), tab, h, 0, regs, Some((exit_l, 0int)), f, stmt_size(ast::Statement::While(cond, body))),
    decreases f,
{
    reveal(stmt_sim);
    let s = ast::Statement::While(cond, body);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>| env_agree(tab, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab, h, 0, regs, Some((exit_l, 0int)), f, stmt_size(s)) by {
        if f > 0 {
            let is = p.blocks[h as int].instrs@;
            let n = is.len() as int;
            let rc = exec_instrs(is, regs);
            assert(is.subrange(0, n) =~= is);
            lemma_reach_term(p, h, rc);
            let tgt = next_label(p.blocks[h as int].term, rc);
            lemma_reach_trans(p, h, 0, regs, h, n, rc, tgt, 0, rc, 0, 1);
            let f1 = (f - 1) as nat;
            if cond.eval(env) == 0 {
            } else {
                assert(outcome_sim(p, body.step(env, f1), body_tab, body_l, 0, rc, body_pos, f1, stmt_size(*body)));
                match body.step(env, f1) {
                    ast::Outcome::Normal(env1) => {
                        // Around once: back at the header, then the rest of the loop.
                        let (el, ek) = body_pos.unwrap();
                        let (r1, c1): (Map<Reg, i64>, nat) = choose|r1: Map<Reg, i64>, c1: nat|
                            env_agree(body_tab, env1, r1) && #[trigger] reach(p, body_l, 0, rc, el, ek, r1, c1);
                        lemma_reach_term(p, el, r1);
                        let c_iter = (1 + c1 + 1) as nat;
                        lemma_agree_submap(tab, body_tab, env1, r1);
                        lemma_while_sim(p, cond, body, tab, next, h, c, body_l, body_tab, body_pos, exit_l, f1);
                        assert(outcome_sim(p, s.step(env1, f1), tab, h, 0, r1, Some((exit_l, 0int)), f1, stmt_size(s)));
                        match s.step(env1, f1) {
                            ast::Outcome::Normal(env2) => {
                                let (r2, c2): (Map<Reg, i64>, nat) = choose|r2: Map<Reg, i64>, c2: nat|
                                    env_agree(tab, env2, r2) && #[trigger] reach(p, h, 0, r1, exit_l, 0, r2, c2);
                                lemma_reach_trans(p, h, 0, regs, h, 0, r1, exit_l, 0, r2, c_iter, c2);
                            },
                            // Out of fuel later in the loop: the iteration so far only adds fuel.
                            ast::Outcome::OutOfFuel => lemma_no_result_prefix(p, h, 0, regs, h, 0, r1, c_iter, f1 - stmt_size(s)),
                            ast::Outcome::Returned(_) => {},
                        }
                    },
                    ast::Outcome::OutOfFuel => lemma_no_result_prefix(p, h, 0, regs, body_l, 0, rc, 1, f1 - stmt_size(*body)),
                    ast::Outcome::Returned(_) => {},
                }
            }
        }
    }
}

/// The basic block being filled: the label of its reserved slot in `code`, and its
/// instructions so far. It becomes a real block when `seal` gives it a terminator.
pub struct OpenBlock {
    pub label: Label,
    pub instrs: Vec<Instr>,
}

/// Reserves the next label for a block that `seal` fills in later. Labels are indices into
/// `code`, so a branch can name its targets before their code exists. `ins` gets the new
/// block's entry set at the same time, so it always has one entry per block.
fn open_block(
    code: &mut Vec<BasicBlock>,
    _ins: &mut Ghost<Seq<Set<Reg>>>,
    Ghost(entry): Ghost<Set<Reg>>,
) -> (ob: OpenBlock)
    requires
        old(code)@.len() == old(_ins)@.len(),
        // The first block is the entry, which starts with nothing defined.
        old(code)@.len() == 0 ==> entry == Set::<Reg>::empty(),
        old(code)@.len() > 0 ==> wf_with(old(code)@, old(_ins)@),
    ensures ob.label == old(code)@.len(),
            ob.instrs@ == Seq::<Instr>::empty(),
            old(code)@.len() == final(code)@.len() - 1,
            forall|l: int| 0 <= l < old(code)@.len() ==> #[trigger] final(code)@[l] == old(code)@[l],
            final(_ins)@ == old(_ins)@.push(entry),
            wf_with(final(code)@, final(_ins)@),
{
    let label = code.len();
    code.push(BasicBlock { instrs: Vec::new(), term: Terminator::Ret(Operand::Imm(0)) });
    proof {
        _ins@ = _ins@.push(entry);
        let (c, i) = (code@, _ins@);
        // The placeholder is wf under any entry set: no instructions, `ret $0`, no targets.
        // Old blocks and their edges are unchanged, and old entry sets keep their labels.
        assert forall|l: int, k: int|
            0 <= l < c.len() && 0 <= k < c[l].term.targets().len() implies {
                let s = #[trigger] c[l].term.targets()[k] as int;
                &&& 0 <= s < c.len()
                &&& i[s].subset_of(c[l].out(i[l]))
            } by {}
    }
    OpenBlock { label, instrs: Vec::new() }
}

/// Ends `b` with `term`, filling its reserved slot. The block is wf when its instructions
/// are, `term` reads only registers they define, and `term`'s targets need no more.
fn seal(code: &mut Vec<BasicBlock>, Ghost(ins): Ghost<Seq<Set<Reg>>>, b: OpenBlock, term: Terminator) 
    requires
        b.label < old(code)@.len(),
        wf_with(old(code)@, ins),
        wf_instrs(b.instrs@, ins[b.label as int]),
        term.wf(open_out(b, ins)),
        edges_ok(term, ins, open_out(b, ins)),
    ensures
        final(code)@.len() == old(code)@.len(),
        forall|l: int| 0 <= l < final(code)@.len() && l != b.label ==> #[trigger] final(code)@[l] == old(code)@[l],
        final(code)@[b.label as int].instrs@ == b.instrs@,
        final(code)@[b.label as int].term == term,
        wf_with(final(code)@, ins),
{
    code.set(b.label, BasicBlock { instrs: b.instrs, term });
}

/// `tab1` has the same scopes open as `tab0`, and agrees with it on every scope outside the
/// innermost. Compiling a statement can add names to the innermost scope (`let`), but closes
/// any scope it opens, so the caller's outer scopes come back unchanged.
spec fn scopes_kept(tab0: NameMap<Reg>, tab1: NameMap<Reg>) -> bool {
    &&& tab1.depth() == tab0.depth()
    &&& forall|d: int| d < tab0.depth() ==> #[trigger] tab1.view_at(d) == tab0.view_at(d)
}

/// What `compile_stmt` (and each per-statement helper) requires; see `compile_stmt`.
spec fn stmt_pre(
    s: ast::Statement, sc: ast::Scope, tab: Map<Name, Reg>, next: Reg,
    code: Seq<BasicBlock>, ins: Seq<Set<Reg>>, cur: OpenBlock,
) -> bool {
    &&& wf_with(code, ins)
    &&& open_wf(cur, ins, tab)
    &&& s.wf(sc)
    &&& tab.dom() == names(sc)
    &&& tab_ok(tab, next)
}

/// What `compile_stmt` (and each per-statement helper) ensures, from the state before
/// (`tab0`, `next0`, `code0`, `ins0`) to the state after (`tab1`, ...); see `compile_stmt`.
spec fn stmt_post(
    s: ast::Statement, sc: ast::Scope,
    tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, next0: Reg, next1: Reg,
    code0: Seq<BasicBlock>, code1: Seq<BasicBlock>, ins0: Seq<Set<Reg>>, ins1: Seq<Set<Reg>>,
    cur: OpenBlock, res: Result<Option<OpenBlock>, CompileErr>,
) -> bool {
    &&& res is Ok ==> wf_with(code1, ins1)
    &&& res is Ok ==> extends_ins(ins0, ins1)
    &&& res matches Ok(Some(ob)) ==> {
        &&& open_wf(ob, ins1, tab1)
        &&& open_out(cur, ins0).subset_of(open_out(ob, ins1))
        &&& tab1.dom() == names(s.declare(sc))
        &&& (ob.label == cur.label || code0.len() <= ob.label < code1.len())
    }
    &&& res matches Ok(r) ==> {
        &&& code0.len() <= code1.len()
        &&& forall|l: int| 0 <= l < code0.len() && l != cur.label ==> #[trigger] code1[l] == code0[l]
        &&& cur_kept(cur.instrs@, cur.label, code1, r)
        &&& next0 <= next1
        &&& tab_ok(tab1, next1)
        &&& tab0.submap_of(tab1)
        &&& s.returns() ==> r is None
        &&& forall|p: Program| #[trigger] fills(p, code1, code0.len() as int, cur.label, r) ==>
            stmt_sim(p, s, tab0, tab1, cur.label, cur.instrs@.len() as int, pos(r))
    }
}

/// Appends the code for `s`, starting in `cur`. Returns the block control falls through to
/// afterwards, or `None` if `s` always returns. `tab` is restored at the end of every inner
/// scope (block, branch, loop body), so it only ever holds the names in scope.
///
/// wf: `code` stays `wf_with` the (growing) `ins`, and the open block control falls through
/// to has defined at least what `cur` had on entry.
///
/// Semantics: for every program filling the code as the caller will, running from `cur`'s
/// end simulates `s` (`stmt_sim`). This needs `s.wf(sc)` with `tab` holding exactly the names
/// in scope: the AST doesn't drop a name when its scope ends, so redeclaring an outer name in
/// an inner scope would make the two disagree after it.
fn compile_stmt(
    s: &ast::Statement,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(*s, sc, old(tab)@, *old(next), old(code)@, old(ins)@, cur),
        old(tab).depth() > 0,
    ensures
        stmt_post(*s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, old(ins)@, final(ins)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 1nat,
{
    match s {
        ast::Statement::Decl(decl) => compile_decl(Ghost(*s), decl, tab, next, Ghost(code@), Ghost(ins@), Ghost(sc), cur),
        ast::Statement::Assign(x, e) => compile_assign(Ghost(*s), x, e, tab, next, Ghost(code@), Ghost(ins@), Ghost(sc), cur),
        ast::Statement::Return(e) => compile_return(Ghost(*s), e, tab, next, code, Ghost(ins@), Ghost(sc), cur),
        ast::Statement::Block(body) => compile_block(Ghost(*s), body, tab, next, code, ins, Ghost(sc), cur),
        ast::Statement::If(cond, then, els) => compile_if(Ghost(*s), cond, then, els, tab, next, code, ins, Ghost(sc), cur),
        ast::Statement::While(cond, body) => compile_while(Ghost(*s), cond, body, tab, next, code, ins, Ghost(sc), cur),
    }
}

    // The rhs is compiled before the name is bound, so it can't see itself.
fn compile_decl(
    Ghost(s): Ghost<ast::Statement>,
    decl: &ast::Declaration,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    Ghost(code): Ghost<Seq<BasicBlock>>,
    Ghost(ins): Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), code, ins, cur),
        s == ast::Statement::Decl(*decl),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), code, code, ins, ins, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
{
    let ghost code0 = code;
    let ghost tab0 = tab@;
    let ghost next0 = *next;
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (d, n) = compile_expr(&decl.rhs, tab, *next, &mut cur.instrs, Ghost(ins[cur.label as int]))?;
    let ghost i1 = cur.instrs@;
    // If the rhs is a variable, `d` is that variable's register: copy it into a
    // fresh one so the new name doesn't alias it (assignment would clobber both).
    let (r, n) = if d < *next {
        if n == Reg::MAX {
            return Err(CompileErr::TooManyRegs);
        }
        let i = Instr::Move { dst: n, src: Operand::Temp(d) };
        proof {
            lemma_tempasm_push(cur.instrs@, i, ins[cur.label as int], Map::empty());
        }
        cur.instrs.push(i);
        (n, n + 1)
    } else {
        (d, n)
    };
    tab.insert(decl.name, r);
    *next = n;
    proof {
        let i2 = cur.instrs@;
        let k2 = i2.len() as int;
        let new = i2.subrange(k0, k2);
        assert(tab@.dom() =~= names(s.declare(sc)));
        assert forall|p: Program| #[trigger] fills(p, code, code0.len() as int, l, Some(cur)) implies
            stmt_sim(p, s, tab0, tab@, l, k0, pos(Some(cur))) by {
            reveal(fills);
            reveal(stmt_sim);
            assert(p.blocks@[l as int].instrs@.subrange(k0, k2) =~= new);
            assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(Some(cur)), f, stmt_size(s)) by {
                if f > 0 {
                    let re = exec_instrs(i1.skip(k0), regs);
                    lemma_reach_instrs(p, l, k0, k2, regs);
                    let r2 = exec_instrs(new, regs);
                    if d < next0 {
                        let mv = Instr::Move { dst: r, src: Operand::Temp(d) };
                        assert(new =~= i1.skip(k0) + seq![mv]);
                        lemma_tempasm_compose(i1.skip(k0), seq![mv], Set::empty(), regs);
                        lemma_exec_one(mv, re);
                    }
                    let env1 = env.insert(decl.name, decl.rhs.eval(env));
                    assert forall|x: Name| #[trigger] tab@.contains_key(x) implies
                        r2.get(tab@[x]).unwrap_or(0) == env1.get(x).unwrap_or(0) by {
                        if x != decl.name {
                            assert(r2.get(tab0[x]) == re.get(tab0[x]));
                        }
                    }
                }
            }
        }
    }
    Ok(Some(cur))
}

fn compile_assign(
    Ghost(s): Ghost<ast::Statement>,
    x: &Name, e: &ast::Expr,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    Ghost(code): Ghost<Seq<BasicBlock>>,
    Ghost(ins): Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), code, ins, cur),
        s == ast::Statement::Assign(*x, *e),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), code, code, ins, ins, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
{
    let ghost code0 = code;
    let ghost tab0 = tab@;
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs, Ghost(ins[cur.label as int]))?;
    let ghost i1 = cur.instrs@;
    // `s.wf` makes `x` a `mut` variable in scope, so it is in `tab`.
    let dst = match tab.get(x) {
        Some(dst) => dst,
        None => unreached(),
    };
    let i = Instr::Move { dst, src: Operand::Temp(d) };
    proof {
        lemma_tempasm_push(cur.instrs@, i, ins[cur.label as int], Map::empty());
    }
    cur.instrs.push(i);
    *next = n;
    proof {
        let i2 = cur.instrs@;
        let k2 = i2.len() as int;
        let new = i2.subrange(k0, k2);
        assert(new =~= i1.skip(k0) + seq![i]);
        assert forall|p: Program| #[trigger] fills(p, code, code0.len() as int, l, Some(cur)) implies
            stmt_sim(p, s, tab0, tab@, l, k0, pos(Some(cur))) by {
            reveal(fills);
            reveal(stmt_sim);
            assert(p.blocks@[l as int].instrs@.subrange(k0, k2) =~= new);
            assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(Some(cur)), f, stmt_size(s)) by {
                if f > 0 {
                    let re = exec_instrs(i1.skip(k0), regs);
                    lemma_reach_instrs(p, l, k0, k2, regs);
                    lemma_tempasm_compose(i1.skip(k0), seq![i], Set::empty(), regs);
                    lemma_exec_one(i, re);
                    let r2 = exec_instrs(new, regs);
                    let env1 = env.insert(*x, e.eval(env));
                    assert forall|y: Name| #[trigger] tab@.contains_key(y) implies
                        r2.get(tab@[y]).unwrap_or(0) == env1.get(y).unwrap_or(0) by {
                        if y != *x {
                            // Distinct variables, distinct registers.
                            assert(re.get(tab0[y]) == regs.get(tab0[y]));
                        }
                    }
                }
            }
        }
    }
    Ok(Some(cur))
}

fn compile_return(
    Ghost(s): Ghost<ast::Statement>,
    e: &ast::Expr,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    Ghost(ins): Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, ins, cur),
        s == ast::Statement::Return(*e),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, ins, ins, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
{
    let ghost code0 = code@;
    let ghost tab0 = tab@;
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs, Ghost(ins[cur.label as int]))?;
    *next = n;
    let ghost i1 = cur.instrs@;
    seal(code, Ghost(ins), cur, Terminator::Ret(Operand::Temp(d)));
    proof {
        let k1 = i1.len() as int;
        assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, None) implies
            stmt_sim(p, s, tab0, tab@, l, k0, pos(None)) by {
            reveal(fills);
            reveal(stmt_sim);
            assert(owns(code0.len() as int, code@.len() as int, l, None, l as int));
            assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(None), f, stmt_size(s)) by {
                if f > 0 {
                    let re = exec_instrs(i1.skip(k0), regs);
                    lemma_reach_instrs(p, l, k0, k1, regs);
                    lemma_run_at_ret(p, l, re, Operand::Temp(d));
                }
            }
        }
    }
    Ok(None)
}

    // A `{}` block is only a scope: it doesn't start a new basic block.
fn compile_block(
    Ghost(s): Ghost<ast::Statement>,
    body: &Vec<ast::Statement>,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, old(ins)@, cur),
        s == ast::Statement::Block(*body),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, old(ins)@, final(ins)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 0nat,
{
    let ghost code0 = code@;
    let ghost tab0 = tab@;
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    // The body's names go in a scope of their own, which closes after it.
    let ghost t0 = *tab;
    tab.create_scope();
    let r1 = compile_stmts(body, tab, next, code, ins, Ghost(sc), cur)?;
    let ghost inner = tab@;
    tab.drop_scope();
    proof {
        t0.lemma_view();
        {
            assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, r1) implies
                stmt_sim(p, s, tab0, tab@, l, k0, pos(r1)) by {
                reveal(stmt_sim);
                reveal(stms_sim);
                assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                    #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(r1), f, stmt_size(s)) by {
                    if f > 0 {
                        let f1 = (f - 1) as nat;
                        assert(outcome_sim(p, ast::exec_stms(body@, env, f1), inner, l, k0, regs, pos(r1), f1, stms_size(body@)));
                        match ast::exec_stms(body@, env, f1) {
                            ast::Outcome::Normal(env1) => {
                                let (l1, k1) = pos(r1).unwrap();
                                let (r2, c): (Map<Reg, i64>, nat) = choose|r2: Map<Reg, i64>, c: nat|
                                    env_agree(inner, env1, r2) && #[trigger] reach(p, l, k0, regs, l1, k1, r2, c);
                                lemma_agree_submap(tab0, inner, env1, r2);
                            },
                            _ => {},
                        }
                    }
                }
            }
        }
    }
    Ok(r1)
}

    // cur:  ...; branch c, then, else     (no `else`: branch c, then, join)
    // then: ...; jump join
    // else: ...; jump join
    // join: (the open block after the `if`; omitted when both arms return)
    // Each arm and the join start with what `cur` defines after the condition.
fn compile_if(
    Ghost(s): Ghost<ast::Statement>,
    cond: &ast::Expr, then: &Box<ast::Statement>, els: &Option<Box<ast::Statement>>,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, old(ins)@, cur),
        s == ast::Statement::If(*cond, *then, *els),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, old(ins)@, final(ins)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 0nat,
{
    let ghost code0 = code@;
    let ghost tab0 = tab@;
    let ghost next0 = *next;
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (c, n) = compile_expr(cond, tab, *next, &mut cur.instrs, Ghost(ins@[cur.label as int]))?;
    *next = n;
    let ghost d_c = open_out(cur, ins@);
    let then_b = open_block(code, ins, Ghost(d_c));
    let then_l = then_b.label;
    let ghost code_t0 = code@;
    let ghost t0 = *tab;
    tab.create_scope();
    let then_end = compile_stmt(then, tab, next, code, ins, Ghost(sc), then_b)?;
    let ghost then_tab = tab@;
    tab.drop_scope();
    proof { t0.lemma_view(); }
    let ghost code_t1 = code@;
    let ghost then_pos = pos(then_end);
    match els {
        None => {
            let join = open_block(code, ins, Ghost(d_c));
            let ghost join_l = join.label;
            seal(code, Ghost(ins@), cur, Terminator::Branch(Operand::Temp(c), then_l, join.label));
            match then_end {
                Some(t) => seal(code, Ghost(ins@), t, Terminator::Jump(join.label)),
                None => {},
            }
            proof {
                let out = pos(Some(join));
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(join)) implies
                    stmt_sim(p, s, tab0, tab@, l, k0, out) by {
                    reveal(fills);
                    let cf = code@;
                    let lo = code0.len() as int;
                    assert(owns(lo, cf.len() as int, l, Some(join), l as int));
                    // The arm's own fill condition follows from ours.
                    assert forall|m: int| #[trigger] owns(code_t0.len() as int, code_t1.len() as int, then_l, then_end, m) implies
                        p.blocks@[m] == code_t1[m] by {
                        assert(owns(lo, cf.len() as int, l, Some(join), m));
                    }
                    if then_end is Some {
                        let t = then_end.unwrap();
                        assert(owns(lo, cf.len() as int, l, Some(join), t.label as int));
                    }
                    assert(fills(p, code_t1, code_t0.len() as int, then_l, then_end));
                    lemma_if_sim(p, *cond, *then, *els, tab0, next0, l, k0, c,
                        then_l, then_tab, then_pos, join_l, then_tab, None, join_l, out);
                }
            }
            Ok(Some(join))
        },
        Some(els_s) => {
            let else_b = open_block(code, ins, Ghost(d_c));
            let else_l = else_b.label;
            let ghost code_e0 = code@;
            let ghost t1 = *tab;
            tab.create_scope();
            let else_end = compile_stmt(els_s, tab, next, code, ins, Ghost(sc), else_b)?;
            let ghost else_tab = tab@;
            tab.drop_scope();
            proof { t1.lemma_view(); }
            let ghost code_e1 = code@;
            let ghost else_pos = pos(else_end);
            seal(code, Ghost(ins@), cur, Terminator::Branch(Operand::Temp(c), then_l, else_l));
            if then_end.is_none() && else_end.is_none() {
                proof {
                    assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, None) implies
                        stmt_sim(p, s, tab0, tab@, l, k0, None) by {
                        reveal(fills);
                        let cf = code@;
                        let lo = code0.len() as int;
                        assert(owns(lo, cf.len() as int, l, None, l as int));
                        assert forall|m: int| #[trigger] owns(code_t0.len() as int, code_t1.len() as int, then_l, then_end, m) implies
                            p.blocks@[m] == code_t1[m] by {
                            assert(owns(lo, cf.len() as int, l, None, m));
                        }
                        assert forall|m: int| #[trigger] owns(code_e0.len() as int, code_e1.len() as int, else_l, else_end, m) implies
                            p.blocks@[m] == code_e1[m] by {
                            assert(owns(lo, cf.len() as int, l, None, m));
                        }
                        assert(fills(p, code_t1, code_t0.len() as int, then_l, then_end));
                        assert(fills(p, code_e1, code_e0.len() as int, else_l, else_end));
                        lemma_if_sim(p, *cond, *then, *els, tab0, next0, l, k0, c,
                            then_l, then_tab, then_pos, else_l, else_tab, else_pos, 0, None);
                    }
                }
                return Ok(None);
            }
            let join = open_block(code, ins, Ghost(d_c));
            let ghost join_l = join.label;
            match then_end {
                Some(t) => seal(code, Ghost(ins@), t, Terminator::Jump(join.label)),
                None => {},
            }
            match else_end {
                Some(e) => seal(code, Ghost(ins@), e, Terminator::Jump(join.label)),
                None => {},
            }
            proof {
                let out = pos(Some(join));
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(join)) implies
                    stmt_sim(p, s, tab0, tab@, l, k0, out) by {
                    reveal(fills);
                    let cf = code@;
                    let lo = code0.len() as int;
                    assert(owns(lo, cf.len() as int, l, Some(join), l as int));
                    assert forall|m: int| #[trigger] owns(code_t0.len() as int, code_t1.len() as int, then_l, then_end, m) implies
                        p.blocks@[m] == code_t1[m] by {
                        assert(owns(lo, cf.len() as int, l, Some(join), m));
                    }
                    assert forall|m: int| #[trigger] owns(code_e0.len() as int, code_e1.len() as int, else_l, else_end, m) implies
                        p.blocks@[m] == code_e1[m] by {
                        assert(owns(lo, cf.len() as int, l, Some(join), m));
                    }
                    if then_end is Some {
                        let t = then_end.unwrap();
                        assert(owns(lo, cf.len() as int, l, Some(join), t.label as int));
                    }
                    if else_end is Some {
                        let e = else_end.unwrap();
                        assert(owns(lo, cf.len() as int, l, Some(join), e.label as int));
                    }
                    assert(fills(p, code_t1, code_t0.len() as int, then_l, then_end));
                    assert(fills(p, code_e1, code_e0.len() as int, else_l, else_end));
                    lemma_if_sim(p, *cond, *then, *els, tab0, next0, l, k0, c,
                        then_l, then_tab, then_pos, else_l, else_tab, else_pos, join_l, out);
                }
            }
            Ok(Some(join))
        },
    }
}

    // cur:    ...; jump header
    // header: cond; branch c, body, exit   (its own block: it reruns every iteration)
    // body:   ...; jump header
    // exit:   (the open block after the loop; a loop never counts as returning)
    // The header starts with what `cur` defines; body and exit with what the header does.
fn compile_while(
    Ghost(s): Ghost<ast::Statement>,
    cond: &ast::Expr, body: &Box<ast::Statement>,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, old(ins)@, cur),
        s == ast::Statement::While(*cond, *body),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, old(ins)@, final(ins)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 0nat,
{
    let ghost code0 = code@;
    let ghost tab0 = tab@;
    let ghost next0 = *next;
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let ghost d_in = open_out(cur, ins@);
    let mut header = open_block(code, ins, Ghost(d_in));
    let header_l = header.label;
    seal(code, Ghost(ins@), cur, Terminator::Jump(header_l));
    let (c, n) = compile_expr(cond, tab, *next, &mut header.instrs, Ghost(ins@[header_l as int]))?;
    *next = n;
    let ghost hi = header.instrs@;
    let ghost d_h = open_out(header, ins@);
    let body_b = open_block(code, ins, Ghost(d_h));
    let body_l = body_b.label;
    let ghost code_b0 = code@;
    let ghost t0 = *tab;
    tab.create_scope();
    let body_end = compile_stmt(body, tab, next, code, ins, Ghost(sc), body_b)?;
    let ghost body_tab = tab@;
    tab.drop_scope();
    proof { t0.lemma_view(); }
    let ghost code_b1 = code@;
    let ghost body_pos = pos(body_end);
    match body_end {
        Some(end) => seal(code, Ghost(ins@), end, Terminator::Jump(header_l)),
        None => {},
    }
    let exit = open_block(code, ins, Ghost(d_h));
    let ghost exit_l = exit.label;
    seal(code, Ghost(ins@), header, Terminator::Branch(Operand::Temp(c), body_l, exit.label));
    proof {
        let out = pos(Some(exit));
        assert(hi.skip(0) =~= hi);
        assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(exit)) implies
            stmt_sim(p, s, tab0, tab@, l, k0, out) by {
            reveal(fills);
            let cf = code@;
            let lo = code0.len() as int;
            assert(owns(lo, cf.len() as int, l, Some(exit), l as int));
            assert(owns(lo, cf.len() as int, l, Some(exit), header_l as int));
            assert forall|m: int| #[trigger] owns(code_b0.len() as int, code_b1.len() as int, body_l, body_end, m) implies
                p.blocks@[m] == code_b1[m] by {
                assert(owns(lo, cf.len() as int, l, Some(exit), m));
            }
            if body_end is Some {
                let t = body_end.unwrap();
                assert(owns(lo, cf.len() as int, l, Some(exit), t.label as int));
            }
            assert(fills(p, code_b1, code_b0.len() as int, body_l, body_end));
            reveal(stmt_sim);
            assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, out, f, stmt_size(s)) by {
                // `cur` jumps straight to the header, then the loop runs from there.
                lemma_reach_term(p, l, regs);
                lemma_while_sim(p, *cond, *body, tab0, next0, header_l, c, body_l, body_tab, body_pos, exit_l, f);
                assert(outcome_sim(p, s.step(env, f), tab0, header_l, 0, regs, out, f, stmt_size(s)));
                match s.step(env, f) {
                    ast::Outcome::Normal(env1) => {
                        let (r1, c1): (Map<Reg, i64>, nat) = choose|r1: Map<Reg, i64>, c1: nat|
                            env_agree(tab0, env1, r1) && #[trigger] reach(p, header_l, 0, regs, exit_l, 0, r1, c1);
                        lemma_reach_trans(p, l, k0, regs, header_l, 0, regs, exit_l, 0, r1, 1, c1);
                    },
                    ast::Outcome::OutOfFuel => lemma_no_result_prefix(p, l, k0, regs, header_l, 0, regs, 1, f - stmt_size(s)),
                    ast::Outcome::Returned(_) => {},
                }
            }
        }
    }
    Ok(Some(exit))
}


/// Compiles `stmts` in order, starting in `cur`. Returns the block left open, or `None` if
/// the sequence always returns. Same contract as `compile_stmt`, over `exec_stms`.
fn compile_stmts(
    stmts: &[ast::Statement],
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        wf_with(old(code)@, old(ins)@),
        open_wf(cur, old(ins)@, old(tab)@),
        ast::wf_stms(stmts@, sc),
        old(tab)@.dom() == names(sc),
        tab_ok(old(tab)@, *old(next)),
        old(tab).depth() > 0,
    ensures
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
        res is Ok ==> wf_with(final(code)@, final(ins)@),
        res is Ok ==> extends_ins(old(ins)@, final(ins)@),
        res matches Ok(Some(ob)) ==> {
            &&& open_wf(ob, final(ins)@, final(tab)@)
            &&& open_out(cur, old(ins)@).subset_of(open_out(ob, final(ins)@))
            &&& final(tab)@.dom() == names(ast::declared(stmts@, sc))
            &&& (ob.label == cur.label || old(code)@.len() <= ob.label < final(code)@.len())
        },
        res matches Ok(r) ==> {
            &&& old(code)@.len() <= final(code)@.len()
            &&& forall|l: int| 0 <= l < old(code)@.len() && l != cur.label ==> #[trigger] final(code)@[l] == old(code)@[l]
            &&& cur_kept(cur.instrs@, cur.label, final(code)@, r)
            &&& *old(next) <= *final(next)
            &&& tab_ok(final(tab)@, *final(next))
            &&& old(tab)@.submap_of(final(tab)@)
            &&& ast::stms_return(stmts@) ==> r is None
            &&& forall|p: Program| #[trigger] fills(p, final(code)@, old(code)@.len() as int, cur.label, r) ==>
                stms_sim(p, stmts@, old(tab)@, final(tab)@, cur.label, cur.instrs@.len() as int, pos(r))
        },
    decreases stmts@, 0nat,
{
    let ghost code0 = code@;
    let ghost tab0 = tab@;
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    if stmts.len() == 0 {
        proof {
            assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(cur)) implies
                stms_sim(p, stmts@, tab0, tab@, l, k0, pos(Some(cur))) by {
                reveal(stms_sim);
                assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                    #[trigger] outcome_sim(p, ast::exec_stms(stmts@, env, f), tab@, l, k0, regs, pos(Some(cur)), f, stms_size(stmts@)) by {
                    lemma_reach_refl(p, l, k0, regs);
                }
            }
        }
        return Ok(Some(cur));
    }
    let ghost s0 = stmts@[0];
    let rest = &stmts[1..stmts.len()];
    let r1 = compile_stmt(&stmts[0], tab, next, code, ins, Ghost(sc), cur)?;
    let ghost code1 = code@;
    let ghost tab1 = tab@;
    match r1 {
        None => {
            proof {
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, None) implies
                    stms_sim(p, stmts@, tab0, tab@, l, k0, None) by {
                    reveal(stmt_sim);
                    reveal(stms_sim);
                    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                        #[trigger] outcome_sim(p, ast::exec_stms(stmts@, env, f), tab@, l, k0, regs, None, f, stms_size(stmts@)) by {
                        assert(outcome_sim(p, s0.step(env, f), tab1, l, k0, regs, None, f, stmt_size(s0)));
                    }
                }
            }
            Ok(None)
        },
        Some(b) => {
            let ghost bl = b.label;
            let ghost bk = b.instrs@.len() as int;
            let r2 = compile_stmts(rest, tab, next, code, ins, Ghost(s0.declare(sc)), b);
            proof {
                if r2 is Ok {
                    let r2v = r2->Ok_0;
                    let code2 = code@;
                    let lo = code0.len() as int;
                    let lo1 = code1.len() as int;
                    assert forall|p: Program| #[trigger] fills(p, code2, lo, l, r2v) implies
                        stms_sim(p, stmts@, tab0, tab@, l, k0, pos(r2v)) by {
                        reveal(fills);
                        // The rest's fill condition: it owns a subset of what we own.
                        assert forall|m: int| #[trigger] owns(lo1, code2.len() as int, bl, r2v, m) implies
                            p.blocks@[m] == code2[m] by {
                            assert(owns(lo, code2.len() as int, l, r2v, m));
                        }
                        assert(fills(p, code2, lo1, bl, r2v));
                        // The first statement's: what it owns is untouched by the rest.
                        assert forall|m: int| #[trigger] owns(lo, lo1, l, Some(b), m) implies
                            p.blocks@[m] == code1[m] by {
                            assert(owns(lo, code2.len() as int, l, r2v, m));
                        }
                        if is_open(r2v, bl as int) {
                        } else {
                            assert(owns(lo, code2.len() as int, l, r2v, bl as int));
                        }
                        assert(fills(p, code1, lo, l, Some(b)));
                        reveal(stmt_sim);
                        reveal(stms_sim);
                        assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                            #[trigger] outcome_sim(p, ast::exec_stms(stmts@, env, f), tab@, l, k0, regs, pos(r2v), f, stms_size(stmts@)) by {
                            assert(outcome_sim(p, s0.step(env, f), tab1, l, k0, regs, Some((bl, bk)), f, stmt_size(s0)));
                            match s0.step(env, f) {
                                ast::Outcome::Normal(env1) => {
                                    let (rg1, c1): (Map<Reg, i64>, nat) = choose|rg1: Map<Reg, i64>, c1: nat|
                                        env_agree(tab1, env1, rg1) && #[trigger] reach(p, l, k0, regs, bl, bk, rg1, c1);
                                    assert(outcome_sim(p, ast::exec_stms(rest@, env1, f), tab@, bl, bk, rg1, pos(r2v), f, stms_size(rest@)));
                                    match ast::exec_stms(rest@, env1, f) {
                                        ast::Outcome::Normal(env2) => {
                                            let (l2, k2) = pos(r2v).unwrap();
                                            let (rg2, c2): (Map<Reg, i64>, nat) = choose|rg2: Map<Reg, i64>, c2: nat|
                                                env_agree(tab@, env2, rg2) && #[trigger] reach(p, bl, bk, rg1, l2, k2, rg2, c2);
                                            lemma_reach_trans(p, l, k0, regs, bl, bk, rg1, l2, k2, rg2, c1, c2);
                                        },
                                        ast::Outcome::OutOfFuel => lemma_no_result_prefix(p, l, k0, regs, bl, bk, rg1, c1, f - stms_size(rest@)),
                                        ast::Outcome::Returned(_) => {},
                                    }
                                },
                                _ => {},
                            }
                        }
                    }
                }
            }
            r2
        },
    }
}

/// Compiles the program into a CFG whose entry is block 0.
pub fn compile(p: &ast::Program) -> (res: Result<Program, CompileErr> )
    requires p.wf()
    ensures res matches Ok(program) ==> {
            &&& program.wf()
            &&& forall|v: i64| p.returns(v) <==> program.returns(v)
    } 
{
    let mut code = Vec::new();
    // The certificate for `program.wf()`: `ins@[l]` is block `l`'s entry set.
    let mut ins: Ghost<Seq<Set<Reg>>> = Ghost(Seq::empty());
    let entry = open_block(&mut code, &mut ins, Ghost(Set::empty()));  // label 0
    let mut next: Reg = 0;
    let mut tab = NameMap::new();
    let ghost sc: ast::Scope = (Set::empty(), Set::empty());
    proof {
        assert(tab@.dom() =~= names(sc));
    }
    match compile_stmts(&p.stmts, &mut tab, &mut next, &mut code, &mut ins, Ghost(sc), entry)? {
        None => {
            let program = Program { blocks: code };
            proof {
                // The finished program fills the code exactly, so it simulates the source.
                reveal(fills);
                assert(fills(program, program.blocks@, 1, 0, None));
                reveal(stms_sim);
                assert forall|v: i64| p.returns(v) implies program.returns(v) by {
                    let f = choose|f: nat| #[trigger] p.eval(f) == Some(v);
                    let empty_env = Map::<Name, i64>::empty();
                    let empty_regs = Map::<Reg, i64>::empty();
                    assert(outcome_sim(program, ast::exec_stms(p@, empty_env, f), tab@, 0, 0, empty_regs, None, f, stms_size(p@)));
                    let fuel = choose|fuel: nat| #[trigger] run_at(program, 0, 0, empty_regs, fuel) == Some(v);
                    lemma_run_at_start(program, 0, empty_regs, fuel);
                    assert(program.eval(fuel) == Some(v));
                }
                // The other way: give the source `fuel + stms_size` fuel. It can't run out (the
                // program would have no result with `fuel`) or finish normally (`wf` rules that
                // out), so it returns, and by the direction above the program returns the same
                // value, which is `v` since running the program is deterministic.
                assert forall|v: i64| program.returns(v) implies p.returns(v) by {
                    let fuel = choose|fuel: nat| #[trigger] program.eval(fuel) == Some(v);
                    let f = fuel + stms_size(p@);
                    let empty_env = Map::<Name, i64>::empty();
                    let empty_regs = Map::<Reg, i64>::empty();
                    assert(outcome_sim(program, ast::exec_stms(p@, empty_env, f), tab@, 0, 0, empty_regs, None, f, stms_size(p@)));
                    lemma_run_at_start(program, 0, empty_regs, fuel);
                    match ast::exec_stms(p@, empty_env, f) {
                        ast::Outcome::Returned(v2) => {
                            let fuel2 = choose|fuel2: nat| #[trigger] run_at(program, 0, 0, empty_regs, fuel2) == Some(v2);
                            lemma_run_at_mono(program, 0, 0, empty_regs, fuel, fuel + fuel2);
                            lemma_run_at_mono(program, 0, 0, empty_regs, fuel2, fuel + fuel2);
                            assert(p.eval(f) == Some(v));
                        },
                        ast::Outcome::Normal(_) => {},
                        ast::Outcome::OutOfFuel => assert(run_at(program, 0, 0, empty_regs, fuel) is None),
                    }
                }
            }
            Ok(program)
        },
        // `p.wf()` includes `stms_return`, so the program always returns and no block is
        // left open.
        Some(_) => unreached(),
    }
}

} // verus!
