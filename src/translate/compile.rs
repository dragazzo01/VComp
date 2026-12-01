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

pub enum CompileErr {
    /// A variable is used before it is defined.
    Unbound(Name),
    /// More than `Reg::MAX` registers would be needed.
    TooManyRegs,
    /// Control can reach the end of the program without returning. `typecheck` rules this
    /// out, so `compile_ast` never reports it.
    FallsOffEnd,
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
                assert(old(out)@ =~= out@.subrange(0, old(out)@.len() as int));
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
            match tab.get(*x) {
                Some(r) => {
                    proof {
                        assert(out@.skip(out@.len() as int) =~= Seq::<Instr>::empty());
                        assert(out@ =~= out@.subrange(0, out@.len() as int));
                    }
                    Ok((r, next))
                },
                None => Err(CompileErr::Unbound(*x)),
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
                assert(o1 =~= o0 + na);
                assert(o2 =~= o1 + nb);
                assert(new =~= na + nb + seq![i]);
                assert(o0 =~= out@.subrange(0, o0.len() as int));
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
                    assert(env_agree(tab@, env, ra));
                    assert(ra.get(da).unwrap_or(0) == a.eval(env));
                    assert(rb.get(db).unwrap_or(0) == b.eval(env));
                    assert(rb.get(da) == ra.get(da));
                    let r = exec_instrs(new, regs);
                    assert(r == i.step(rb));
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
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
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
{
    assert forall|x: Name| #[trigger] tab.contains_key(x) implies r.get(tab[x]).unwrap_or(0) == env.get(x).unwrap_or(0) by {
        assert(r.get(tab[x]) == regs.get(tab[x]));
    }
}

proof fn lemma_submap_trans(a: Map<Name, Reg>, b: Map<Name, Reg>, c: Map<Name, Reg>)
    requires a.submap_of(b), b.submap_of(c),
    ensures a.submap_of(c),
{
    assert forall|x: Name| #[trigger] a.dom().contains(x) implies c.dom().contains(x) && a[x] == c[x] by {
        assert(b.dom().contains(x));
    }
}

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

/// Running from `(l, k)` with `regs` matches outcome `o`: finishing normally reaches `tgt`
/// with `env_agree` for `tab`; returning returns the same value; running out of fuel is no claim.
spec fn outcome_sim(p: Program, o: ast::Outcome, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>, tgt: Option<(Label, int)>) -> bool {
    match o {
        ast::Outcome::Normal(env1) => tgt is Some && normal_sim(p, env1, tab, l, k, regs, tgt->Some_0.0, tgt->Some_0.1),
        ast::Outcome::Returned(v) => exists|fuel: nat| #[trigger] run_at(p, l, k, regs, fuel) == Some(v),
        ast::Outcome::OutOfFuel => true,
    }
}

#[verifier::opaque]
spec fn stmt_sim(p: Program, s: ast::Statement, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, l: Label, k: int, tgt: Option<(Label, int)>) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) ==>
        #[trigger] outcome_sim(p, s.step(env, f), tab1, l, k, regs, tgt)
}

#[verifier::opaque]
spec fn stms_sim(p: Program, ss: Seq<ast::Statement>, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, l: Label, k: int, tgt: Option<(Label, int)>) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) ==>
        #[trigger] outcome_sim(p, ast::exec_stms(ss, env, f), tab1, l, k, regs, tgt)
}

/// From `(l, k)`, some number of transfers reaches `(l1, k1)` with registers agreeing with `env1`.
spec fn normal_sim(p: Program, env1: Map<Name, i64>, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>, l1: Label, k1: int) -> bool {
    exists|regs1: Map<Reg, i64>, c: nat| env_agree(tab, env1, regs1) && #[trigger] reach(p, l, k, regs, l1, k1, regs1, c)
}

/// Finishing normally: a witness for `outcome_sim`.
proof fn lemma_sim_normal(
    p: Program, o: ast::Outcome, env1: Map<Name, i64>, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>,
    l1: Label, k1: int, regs1: Map<Reg, i64>, c: nat,
)
    requires
        o == ast::Outcome::Normal(env1),
        env_agree(tab, env1, regs1),
        reach(p, l, k, regs, l1, k1, regs1, c),
    ensures outcome_sim(p, o, tab, l, k, regs, Some((l1, k1))),
{
    assert(env_agree(tab, env1, regs1) && reach(p, l, k, regs, l1, k1, regs1, c));
    assert(normal_sim(p, env1, tab, l, k, regs, l1, k1));
}

/// Returning: a witness for `outcome_sim`.
proof fn lemma_sim_returned(
    p: Program, o: ast::Outcome, v: i64, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>,
    tgt: Option<(Label, int)>, fuel: nat,
)
    requires
        o == ast::Outcome::Returned(v),
        run_at(p, l, k, regs, fuel) == Some(v),
    ensures outcome_sim(p, o, tab, l, k, regs, tgt),
{}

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
        #[trigger] outcome_sim(p, s.step(env, f), tab, l, k0, regs, out) by {
        if f > 0 {
            let is = p.blocks[l as int].instrs@;
            let n = is.len() as int;
            let rc = exec_instrs(is.skip(k0), regs);
            lemma_agree_frame(tab, env, regs, rc, next);
            assert(is.subrange(k0, n) =~= is.skip(k0));
            lemma_reach_instrs(p, l, k0, n, regs);
            lemma_reach_term(p, l, rc);
            let tgt = next_label(p.blocks[l as int].term, rc);
            lemma_reach_trans(p, l, k0, regs, l, n, rc, tgt, 0, rc, 0, 1);
            // From `cur`'s end, one transfer reaches the arm the condition picks.
            assert(reach(p, l, k0, regs, tgt, 0, rc, 1));
            let f1 = (f - 1) as nat;
            if cond.eval(env) != 0 {
                assert(tgt == then_l);
                assert(s.step(env, f) == then.step(env, f1));
                lemma_arm_sim(p, *then, tab, then_tab, l, k0, regs, then_l, rc, env, f1, then_pos, join_l, out);
            } else {
                assert(tgt == else_l);
                match els {
                    None => {
                        assert(s.step(env, f) == ast::Outcome::Normal(env));
                        lemma_sim_normal(p, s.step(env, f), env, tab, l, k0, regs, join_l, 0, rc, 1);
                    },
                    Some(e) => {
                        assert(s.step(env, f) == e.step(env, f1));
                        lemma_arm_sim(p, *e, tab, else_tab, l, k0, regs, else_l, rc, env, f1, else_pos, join_l, out);
                    },
                }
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
        outcome_sim(p, arm.step(env, f), tab, l, k0, regs, out),
{
    reveal(stmt_sim);
    assert(outcome_sim(p, arm.step(env, f), arm_tab, arm_l, 0, rc, arm_pos));
    match arm.step(env, f) {
        ast::Outcome::Normal(env1) => {
            let (tl, tk) = arm_pos.unwrap();
            let (r1, c1): (Map<Reg, i64>, nat) = choose|r1: Map<Reg, i64>, c1: nat|
                env_agree(arm_tab, env1, r1) && #[trigger] reach(p, arm_l, 0, rc, tl, tk, r1, c1);
            lemma_reach_term(p, tl, r1);
            lemma_reach_trans(p, l, k0, regs, arm_l, 0, rc, tl, tk, r1, 1, c1);
            lemma_reach_trans(p, l, k0, regs, tl, tk, r1, join_l, 0, r1, 1 + c1, 1);
            lemma_agree_submap(tab, arm_tab, env1, r1);
            lemma_sim_normal(p, arm.step(env, f), env1, tab, l, k0, regs, join_l, 0, r1, (1 + c1 + 1) as nat);
        },
        ast::Outcome::Returned(v) => {
            let fuel = choose|fuel: nat| #[trigger] run_at(p, arm_l, 0, rc, fuel) == Some(v);
            assert(run_at(p, l, k0, regs, fuel + 1) == Some(v));
            lemma_sim_returned(p, arm.step(env, f), v, tab, l, k0, regs, out, fuel + 1);
        },
        ast::Outcome::OutOfFuel => {},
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
            #[trigger] outcome_sim(p, ast::Statement::While(cond, body).step(env, f), tab, h, 0, regs, Some((exit_l, 0int))),
    decreases f,
{
    reveal(stmt_sim);
    let s = ast::Statement::While(cond, body);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>| env_agree(tab, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab, h, 0, regs, Some((exit_l, 0int))) by {
        if f > 0 {
            let is = p.blocks[h as int].instrs@;
            let n = is.len() as int;
            let rc = exec_instrs(is, regs);
            lemma_agree_frame(tab, env, regs, rc, next);
            assert(is.subrange(0, n) =~= is);
            lemma_reach_instrs(p, h, 0, n, regs);
            lemma_reach_term(p, h, rc);
            let tgt = next_label(p.blocks[h as int].term, rc);
            lemma_reach_trans(p, h, 0, regs, h, n, rc, tgt, 0, rc, 0, 1);
            let f1 = (f - 1) as nat;
            if cond.eval(env) == 0 {
                assert(tgt == exit_l);
                assert(s.step(env, f) == ast::Outcome::Normal(env));
                lemma_sim_normal(p, s.step(env, f), env, tab, h, 0, regs, exit_l, 0, rc, 1);
            } else {
                assert(tgt == body_l);
                assert(outcome_sim(p, body.step(env, f1), body_tab, body_l, 0, rc, body_pos));
                match body.step(env, f1) {
                    ast::Outcome::Normal(env1) => {
                        // Around once: back at the header, then the rest of the loop.
                        let (el, ek) = body_pos.unwrap();
                        let (r1, c1): (Map<Reg, i64>, nat) = choose|r1: Map<Reg, i64>, c1: nat|
                            env_agree(body_tab, env1, r1) && #[trigger] reach(p, body_l, 0, rc, el, ek, r1, c1);
                        lemma_reach_term(p, el, r1);
                        lemma_reach_trans(p, h, 0, regs, body_l, 0, rc, el, ek, r1, 1, c1);
                        lemma_reach_trans(p, h, 0, regs, el, ek, r1, h, 0, r1, 1 + c1, 1);
                        let c_iter = (1 + c1 + 1) as nat;
                        lemma_agree_submap(tab, body_tab, env1, r1);
                        lemma_while_sim(p, cond, body, tab, next, h, c, body_l, body_tab, body_pos, exit_l, f1);
                        assert(s.step(env, f) == s.step(env1, f1));
                        assert(outcome_sim(p, s.step(env1, f1), tab, h, 0, r1, Some((exit_l, 0int))));
                        match s.step(env1, f1) {
                            ast::Outcome::Normal(env2) => {
                                let (r2, c2): (Map<Reg, i64>, nat) = choose|r2: Map<Reg, i64>, c2: nat|
                                    env_agree(tab, env2, r2) && #[trigger] reach(p, h, 0, r1, exit_l, 0, r2, c2);
                                lemma_reach_trans(p, h, 0, regs, h, 0, r1, exit_l, 0, r2, c_iter, c2);
                                lemma_sim_normal(p, s.step(env, f), env2, tab, h, 0, regs, exit_l, 0, r2, c_iter + c2);
                            },
                            ast::Outcome::Returned(v) => {
                                let fuel = choose|fuel: nat| #[trigger] run_at(p, h, 0, r1, fuel) == Some(v);
                                assert(run_at(p, h, 0, regs, fuel + c_iter) == Some(v));
                                lemma_sim_returned(p, s.step(env, f), v, tab, h, 0, regs, Some((exit_l, 0int)), fuel + c_iter);
                            },
                            ast::Outcome::OutOfFuel => {},
                        }
                    },
                    ast::Outcome::Returned(v) => {
                        let fuel = choose|fuel: nat| #[trigger] run_at(p, body_l, 0, rc, fuel) == Some(v);
                        assert(run_at(p, h, 0, regs, fuel + 1) == Some(v));
                        assert(s.step(env, f) == body.step(env, f1));
                        lemma_sim_returned(p, s.step(env, f), v, tab, h, 0, regs, Some((exit_l, 0int)), fuel + 1);
                    },
                    ast::Outcome::OutOfFuel => {},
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
        assert(c[label as int].instrs@ =~= Seq::<Instr>::empty());
        assert(c[label as int].term.targets() =~= Seq::<Label>::empty());
        // Old blocks and their edges are unchanged, and old entry sets keep their labels.
        assert forall|l: int| 0 <= l < c.len() implies #[trigger] c[l].wf(i[l]) by {
            if l < label {
                assert(c[l] == old(code)@[l]);
            }
        }
        assert forall|l: int, k: int|
            0 <= l < c.len() && 0 <= k < c[l].term.targets().len() implies {
                let s = #[trigger] c[l].term.targets()[k] as int;
                &&& 0 <= s < c.len()
                &&& i[s].subset_of(c[l].out(i[l]))
            } by {
            assert(c[l] == old(code)@[l]);
            let s = old(code)@[l].term.targets()[k] as int;
            assert(i[s] == old(_ins)@[s]);
        }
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
    let ghost label = b.label as int;
    let ghost out = open_out(b, ins);
    code.set(b.label, BasicBlock { instrs: b.instrs, term });
    proof {
        let c = code@;
        assert forall|l: int| 0 <= l < c.len() implies #[trigger] c[l].wf(ins[l]) by {
            if l != label {
                assert(c[l] == old(code)@[l]);
            }
        }
        assert forall|l: int, k: int|
            0 <= l < c.len() && 0 <= k < c[l].term.targets().len() implies {
                let s = #[trigger] c[l].term.targets()[k] as int;
                &&& 0 <= s < c.len()
                &&& ins[s].subset_of(c[l].out(ins[l]))
            } by {
            if l != label {
                assert(c[l] == old(code)@[l]);
            } else {
                // The new block: `edges_ok` covers each of `term`'s targets.
                assert(c[l].out(ins[l]) == out);
                match term {
                    Terminator::Ret(..) => {},
                    Terminator::Jump(t) => assert(term.targets()[k] == t),
                    Terminator::Branch(_, t, e) => {
                        assert(k == 0 ==> term.targets()[k] == t);
                        assert(k == 1 ==> term.targets()[k] == e);
                    },
                }
            }
        }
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
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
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
        wf_with(old(code)@, old(ins)@),
        open_wf(cur, old(ins)@, old(tab)@),
        s.wf(sc),
        old(tab)@.dom() == names(sc),
        tab_ok(old(tab)@, *old(next)),
    ensures
        res is Ok ==> wf_with(final(code)@, final(ins)@),
        res is Ok ==> extends_ins(old(ins)@, final(ins)@),
        res matches Ok(Some(ob)) ==> {
            &&& open_wf(ob, final(ins)@, final(tab)@)
            &&& open_out(cur, old(ins)@).subset_of(open_out(ob, final(ins)@))
            &&& final(tab)@.dom() == names(s.declare(sc))
            &&& (ob.label == cur.label || old(code)@.len() <= ob.label < final(code)@.len())
        },
        res matches Ok(r) ==> {
            &&& old(code)@.len() <= final(code)@.len()
            &&& forall|l: int| 0 <= l < old(code)@.len() && l != cur.label ==> #[trigger] final(code)@[l] == old(code)@[l]
            &&& cur_kept(cur.instrs@, cur.label, final(code)@, r)
            &&& *old(next) <= *final(next)
            &&& tab_ok(final(tab)@, *final(next))
            &&& old(tab)@.submap_of(final(tab)@)
            &&& forall|p: Program| #[trigger] fills(p, final(code)@, old(code)@.len() as int, cur.label, r) ==>
                stmt_sim(p, *s, old(tab)@, final(tab)@, cur.label, cur.instrs@.len() as int, pos(r))
        },
    decreases s,
{
    use ast::Statement;
    let ghost code0 = code@;
    let ghost tab0 = tab@;
    let ghost next0 = *next;
    let ghost l = cur.label;
    let ghost i0 = cur.instrs@;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let ghost d_in = open_out(cur, ins@);
    match s {
        // The rhs is compiled before the name is bound, so it can't see itself.
        Statement::Decl(decl) => {
            let (d, n) = compile_expr(&decl.rhs, tab, *next, &mut cur.instrs, Ghost(ins@[cur.label as int]))?;
            let ghost i1 = cur.instrs@;
            // If the rhs is a variable, `d` is that variable's register: copy it into a
            // fresh one so the new name doesn't alias it (assignment would clobber both).
            let (r, n) = if d < *next {
                if n == Reg::MAX {
                    return Err(CompileErr::TooManyRegs);
                }
                let i = Instr::Move { dst: n, src: Operand::Temp(d) };
                proof {
                    lemma_tempasm_push(cur.instrs@, i, ins@[cur.label as int], Map::empty());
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
                assert(i0 =~= i2.subrange(0, k0));
                assert(tab@.dom() =~= names(s.declare(sc)));
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(cur)) implies
                    stmt_sim(p, *s, tab0, tab@, l, k0, pos(Some(cur))) by {
                    reveal(fills);
                    reveal(stmt_sim);
                    assert(i2 =~= p.blocks@[l as int].instrs@.subrange(0, k2));
                    assert(p.blocks@[l as int].instrs@.subrange(k0, k2) =~= new);
                    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                        #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(Some(cur))) by {
                        if f > 0 {
                            let re = exec_instrs(i1.skip(k0), regs);
                            assert(re.get(d).unwrap_or(0) == decl.rhs.eval(env));
                            lemma_reach_instrs(p, l, k0, k2, regs);
                            let r2 = exec_instrs(new, regs);
                            if d < next0 {
                                let mv = Instr::Move { dst: r, src: Operand::Temp(d) };
                                assert(new =~= i1.skip(k0) + seq![mv]);
                                lemma_tempasm_compose(i1.skip(k0), seq![mv], Set::empty(), regs);
                                lemma_exec_one(mv, re);
                            } else {
                                assert(new =~= i1.skip(k0));
                            }
                            let env1 = env.insert(decl.name, decl.rhs.eval(env));
                            assert forall|x: Name| #[trigger] tab@.contains_key(x) implies
                                r2.get(tab@[x]).unwrap_or(0) == env1.get(x).unwrap_or(0) by {
                                if x != decl.name {
                                    assert(r2.get(tab0[x]) == re.get(tab0[x]));
                                    assert(re.get(tab0[x]) == regs.get(tab0[x]));
                                }
                            }
                            assert(reach(p, l, k0, regs, l, k2, r2, 0));
                            lemma_sim_normal(p, s.step(env, f), env1, tab@, l, k0, regs, l, k2, r2, 0);
                        }
                    }
                }
            }
            Ok(Some(cur))
        },
        Statement::Assign(x, e) => {
            let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs, Ghost(ins@[cur.label as int]))?;
            let ghost i1 = cur.instrs@;
            let dst = tab.get(*x).ok_or(CompileErr::Unbound(*x))?;
            let i = Instr::Move { dst, src: Operand::Temp(d) };
            proof {
                lemma_tempasm_push(cur.instrs@, i, ins@[cur.label as int], Map::empty());
            }
            cur.instrs.push(i);
            *next = n;
            proof {
                let i2 = cur.instrs@;
                let k2 = i2.len() as int;
                let new = i2.subrange(k0, k2);
                assert(i0 =~= i2.subrange(0, k0));
                assert(new =~= i1.skip(k0) + seq![i]);
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(cur)) implies
                    stmt_sim(p, *s, tab0, tab@, l, k0, pos(Some(cur))) by {
                    reveal(fills);
                    reveal(stmt_sim);
                    assert(i2 =~= p.blocks@[l as int].instrs@.subrange(0, k2));
                    assert(p.blocks@[l as int].instrs@.subrange(k0, k2) =~= new);
                    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                        #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(Some(cur))) by {
                        if f > 0 {
                            let re = exec_instrs(i1.skip(k0), regs);
                            assert(re.get(d).unwrap_or(0) == e.eval(env));
                            lemma_reach_instrs(p, l, k0, k2, regs);
                            lemma_tempasm_compose(i1.skip(k0), seq![i], Set::empty(), regs);
                            lemma_exec_one(i, re);
                            let r2 = exec_instrs(new, regs);
                            let env1 = env.insert(*x, e.eval(env));
                            assert forall|y: Name| #[trigger] tab@.contains_key(y) implies
                                r2.get(tab@[y]).unwrap_or(0) == env1.get(y).unwrap_or(0) by {
                                if y != *x {
                                    // Distinct variables, distinct registers.
                                    assert(tab0[y] != dst);
                                    assert(re.get(tab0[y]) == regs.get(tab0[y]));
                                }
                            }
                            assert(reach(p, l, k0, regs, l, k2, r2, 0));
                            lemma_sim_normal(p, s.step(env, f), env1, tab@, l, k0, regs, l, k2, r2, 0);
                        }
                    }
                }
            }
            Ok(Some(cur))
        },
        Statement::Return(e) => {
            let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs, Ghost(ins@[cur.label as int]))?;
            *next = n;
            let ghost i1 = cur.instrs@;
            seal(code, Ghost(ins@), cur, Terminator::Ret(Operand::Temp(d)));
            proof {
                let k1 = i1.len() as int;
                assert(i0 =~= i1.subrange(0, k0));
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, None) implies
                    stmt_sim(p, *s, tab0, tab@, l, k0, pos(None)) by {
                    reveal(fills);
                    reveal(stmt_sim);
                    assert(owns(code0.len() as int, code@.len() as int, l, None, l as int));
                    assert(p.blocks@[l as int].instrs@.subrange(k0, k1) =~= i1.skip(k0));
                    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                        #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(None)) by {
                        if f > 0 {
                            let re = exec_instrs(i1.skip(k0), regs);
                            lemma_reach_instrs(p, l, k0, k1, regs);
                            lemma_run_at_ret(p, l, re, Operand::Temp(d));
                            assert(run_at(p, l, k0, regs, 1) == Some(e.eval(env)));
                            lemma_sim_returned(p, s.step(env, f), e.eval(env), tab@, l, k0, regs, pos(None), 1);
                        }
                    }
                }
            }
            Ok(None)
        },
        // A `{}` block is only a scope: it doesn't start a new basic block.
        Statement::Block(body) => {
            let mut inner = tab.clone();
            let r = compile_stmts(body, &mut inner, next, code, ins, Ghost(sc), cur);
            proof {
                if r is Ok {
                    let r1 = r->Ok_0;
                    assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, r1) implies
                        stmt_sim(p, *s, tab0, tab@, l, k0, pos(r1)) by {
                        assert(stms_sim(p, body@, tab0, inner@, l, k0, pos(r1)));
                        reveal(stmt_sim);
                        reveal(stms_sim);
                        assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                            #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, pos(r1)) by {
                            if f > 0 {
                                let f1 = (f - 1) as nat;
                                assert(outcome_sim(p, ast::exec_stms(body@, env, f1), inner@, l, k0, regs, pos(r1)));
                                assert(s.step(env, f) == ast::exec_stms(body@, env, f1));
                                match ast::exec_stms(body@, env, f1) {
                                    ast::Outcome::Normal(env1) => {
                                        let (l1, k1) = pos(r1).unwrap();
                                        let (r2, c): (Map<Reg, i64>, nat) = choose|r2: Map<Reg, i64>, c: nat|
                                            env_agree(inner@, env1, r2) && #[trigger] reach(p, l, k0, regs, l1, k1, r2, c);
                                        lemma_agree_submap(tab0, inner@, env1, r2);
                                        lemma_sim_normal(p, s.step(env, f), env1, tab@, l, k0, regs, l1, k1, r2, c);
                                    },
                                    ast::Outcome::Returned(v) => {
                                        let fuel = choose|fuel: nat| #[trigger] run_at(p, l, k0, regs, fuel) == Some(v);
                                        lemma_sim_returned(p, s.step(env, f), v, tab@, l, k0, regs, pos(r1), fuel);
                                    },
                                    ast::Outcome::OutOfFuel => {},
                                }
                            }
                        }
                    }
                }
            }
            r
        },
        // cur:  ...; branch c, then, else     (no `else`: branch c, then, join)
        // then: ...; jump join
        // else: ...; jump join
        // join: (the open block after the `if`; omitted when both arms return)
        // Each arm and the join start with what `cur` defines after the condition.
        Statement::If(cond, then, els) => {
            let (c, n) = compile_expr(cond, tab, *next, &mut cur.instrs, Ghost(ins@[cur.label as int]))?;
            *next = n;
            let ghost i1 = cur.instrs@;
            let ghost d_c = open_out(cur, ins@);
            let then_b = open_block(code, ins, Ghost(d_c));
            let then_l = then_b.label;
            let ghost code_t0 = code@;
            let mut then_tab = tab.clone();
            let then_end = compile_stmt(then, &mut then_tab, next, code, ins, Ghost(sc), then_b)?;
            let ghost code_t1 = code@;
            let ghost then_pos = pos(then_end);
            match els {
                None => {
                    let join = open_block(code, ins, Ghost(d_c));
                    let ghost join_l = join.label;
                    seal(code, Ghost(ins@), cur, Terminator::Branch(Operand::Temp(c), then_l, join.label));
                    let ghost code_b = code@;
                    match then_end {
                        Some(t) => seal(code, Ghost(ins@), t, Terminator::Jump(join.label)),
                        None => {},
                    }
                    proof {
                        let k1 = i1.len() as int;
                        let out = pos(Some(join));
                        assert(i0 =~= i1.subrange(0, k0));
                        assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(join)) implies
                            stmt_sim(p, *s, tab0, tab@, l, k0, out) by {
                            reveal(fills);
                            let cf = code@;
                            let lo = code0.len() as int;
                            assert(owns(lo, cf.len() as int, l, Some(join), l as int));
                            assert(p.blocks@[l as int].instrs@ == i1);
                            // The arm's own fill condition follows from ours.
                            assert forall|m: int| #[trigger] owns(code_t0.len() as int, code_t1.len() as int, then_l, then_end, m) implies
                                p.blocks@[m] == code_t1[m] by {
                                assert(owns(lo, cf.len() as int, l, Some(join), m));
                                assert(cf[m] == code_b[m]);
                            }
                            if then_end is Some {
                                let t = then_end.unwrap();
                                assert(owns(lo, cf.len() as int, l, Some(join), t.label as int));
                                assert(t.instrs@ =~= p.blocks@[t.label as int].instrs@.subrange(0, t.instrs@.len() as int));
                            }
                            assert(fills(p, code_t1, code_t0.len() as int, then_l, then_end));
                            lemma_if_sim(p, *cond, *then, *els, tab0, next0, l, k0, c,
                                then_l, then_tab@, then_pos, join_l, then_tab@, None, join_l, out);
                        }
                    }
                    Ok(Some(join))
                },
                Some(els_s) => {
                    let else_b = open_block(code, ins, Ghost(d_c));
                    let else_l = else_b.label;
                    let ghost code_e0 = code@;
                    let mut else_tab = tab.clone();
                    let else_end = compile_stmt(els_s, &mut else_tab, next, code, ins, Ghost(sc), else_b)?;
                    let ghost code_e1 = code@;
                    let ghost else_pos = pos(else_end);
                    seal(code, Ghost(ins@), cur, Terminator::Branch(Operand::Temp(c), then_l, else_l));
                    let ghost code_b = code@;
                    if then_end.is_none() && else_end.is_none() {
                        proof {
                            let k1 = i1.len() as int;
                            assert(i0 =~= i1.subrange(0, k0));
                            assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, None) implies
                                stmt_sim(p, *s, tab0, tab@, l, k0, None) by {
                                reveal(fills);
                                let cf = code@;
                                let lo = code0.len() as int;
                                assert(owns(lo, cf.len() as int, l, None, l as int));
                                assert(p.blocks@[l as int].instrs@ == i1);
                                assert forall|m: int| #[trigger] owns(code_t0.len() as int, code_t1.len() as int, then_l, then_end, m) implies
                                    p.blocks@[m] == code_t1[m] by {
                                    assert(owns(lo, cf.len() as int, l, None, m));
                                    assert(cf[m] == code_e1[m]);
                                }
                                assert forall|m: int| #[trigger] owns(code_e0.len() as int, code_e1.len() as int, else_l, else_end, m) implies
                                    p.blocks@[m] == code_e1[m] by {
                                    assert(owns(lo, cf.len() as int, l, None, m));
                                }
                                assert(fills(p, code_t1, code_t0.len() as int, then_l, then_end));
                                assert(fills(p, code_e1, code_e0.len() as int, else_l, else_end));
                                lemma_if_sim(p, *cond, *then, *els, tab0, next0, l, k0, c,
                                    then_l, then_tab@, then_pos, else_l, else_tab@, else_pos, 0, None);
                            }
                        }
                        return Ok(None);
                    }
                    let join = open_block(code, ins, Ghost(d_c));
                    let ghost join_l = join.label;
                    let ghost code_j = code@;
                    match then_end {
                        Some(t) => seal(code, Ghost(ins@), t, Terminator::Jump(join.label)),
                        None => {},
                    }
                    let ghost code_jt = code@;
                    match else_end {
                        Some(e) => seal(code, Ghost(ins@), e, Terminator::Jump(join.label)),
                        None => {},
                    }
                    proof {
                        let k1 = i1.len() as int;
                        let out = pos(Some(join));
                        assert(i0 =~= i1.subrange(0, k0));
                        assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(join)) implies
                            stmt_sim(p, *s, tab0, tab@, l, k0, out) by {
                            reveal(fills);
                            let cf = code@;
                            let lo = code0.len() as int;
                            assert(owns(lo, cf.len() as int, l, Some(join), l as int));
                            assert(p.blocks@[l as int].instrs@ == i1);
                            assert forall|m: int| #[trigger] owns(code_t0.len() as int, code_t1.len() as int, then_l, then_end, m) implies
                                p.blocks@[m] == code_t1[m] by {
                                assert(owns(lo, cf.len() as int, l, Some(join), m));
                                assert(cf[m] == code_jt[m]);
                                assert(code_jt[m] == code_j[m]);
                                assert(code_b[m] == code_e1[m]);
                            }
                            assert forall|m: int| #[trigger] owns(code_e0.len() as int, code_e1.len() as int, else_l, else_end, m) implies
                                p.blocks@[m] == code_e1[m] by {
                                assert(owns(lo, cf.len() as int, l, Some(join), m));
                                assert(cf[m] == code_jt[m]);
                                assert(code_jt[m] == code_j[m]);
                            }
                            if then_end is Some {
                                let t = then_end.unwrap();
                                assert(owns(lo, cf.len() as int, l, Some(join), t.label as int));
                                assert(cf[t.label as int] == code_jt[t.label as int]);
                                assert(t.instrs@ =~= p.blocks@[t.label as int].instrs@.subrange(0, t.instrs@.len() as int));
                            }
                            if else_end is Some {
                                let e = else_end.unwrap();
                                assert(owns(lo, cf.len() as int, l, Some(join), e.label as int));
                                assert(e.instrs@ =~= p.blocks@[e.label as int].instrs@.subrange(0, e.instrs@.len() as int));
                            }
                            assert(fills(p, code_t1, code_t0.len() as int, then_l, then_end));
                            assert(fills(p, code_e1, code_e0.len() as int, else_l, else_end));
                            lemma_if_sim(p, *cond, *then, *els, tab0, next0, l, k0, c,
                                then_l, then_tab@, then_pos, else_l, else_tab@, else_pos, join_l, out);
                        }
                    }
                    Ok(Some(join))
                },
            }
        },
        // cur:    ...; jump header
        // header: cond; branch c, body, exit   (its own block: it reruns every iteration)
        // body:   ...; jump header
        // exit:   (the open block after the loop; a loop never counts as returning)
        // The header starts with what `cur` defines; body and exit with what the header does.
        Statement::While(cond, body) => {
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
            let mut body_tab = tab.clone();
            let body_end = compile_stmt(body, &mut body_tab, next, code, ins, Ghost(sc), body_b)?;
            let ghost code_b1 = code@;
            let ghost body_pos = pos(body_end);
            match body_end {
                Some(end) => seal(code, Ghost(ins@), end, Terminator::Jump(header_l)),
                None => {},
            }
            let ghost code_s = code@;
            let exit = open_block(code, ins, Ghost(d_h));
            let ghost exit_l = exit.label;
            let ghost code_x = code@;
            seal(code, Ghost(ins@), header, Terminator::Branch(Operand::Temp(c), body_l, exit.label));
            proof {
                let out = pos(Some(exit));
                assert(hi.skip(0) =~= hi);
                assert(i0 =~= i0.subrange(0, k0));
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(exit)) implies
                    stmt_sim(p, *s, tab0, tab@, l, k0, out) by {
                    reveal(fills);
                    let cf = code@;
                    let lo = code0.len() as int;
                    assert(owns(lo, cf.len() as int, l, Some(exit), l as int));
                    assert(owns(lo, cf.len() as int, l, Some(exit), header_l as int));
                    assert(cf[l as int] == code_x[l as int]);
                    assert(p.blocks@[l as int].instrs@ == i0);
                    assert(p.blocks@[header_l as int].instrs@ == hi);
                    assert forall|m: int| #[trigger] owns(code_b0.len() as int, code_b1.len() as int, body_l, body_end, m) implies
                        p.blocks@[m] == code_b1[m] by {
                        assert(owns(lo, cf.len() as int, l, Some(exit), m));
                        assert(cf[m] == code_x[m]);
                        assert(code_x[m] == code_s[m]);
                    }
                    if body_end is Some {
                        let t = body_end.unwrap();
                        assert(owns(lo, cf.len() as int, l, Some(exit), t.label as int));
                        assert(cf[t.label as int] == code_x[t.label as int]);
                        assert(t.instrs@ =~= p.blocks@[t.label as int].instrs@.subrange(0, t.instrs@.len() as int));
                    }
                    assert(fills(p, code_b1, code_b0.len() as int, body_l, body_end));
                    reveal(stmt_sim);
                    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                        #[trigger] outcome_sim(p, s.step(env, f), tab@, l, k0, regs, out) by {
                        // `cur` jumps straight to the header, then the loop runs from there.
                        lemma_reach_term(p, l, regs);
                        lemma_while_sim(p, *cond, *body, tab0, next0, header_l, c, body_l, body_tab@, body_pos, exit_l, f);
                        assert(outcome_sim(p, s.step(env, f), tab0, header_l, 0, regs, out));
                        match s.step(env, f) {
                            ast::Outcome::Normal(env1) => {
                                let (r1, c1): (Map<Reg, i64>, nat) = choose|r1: Map<Reg, i64>, c1: nat|
                                    env_agree(tab0, env1, r1) && #[trigger] reach(p, header_l, 0, regs, exit_l, 0, r1, c1);
                                lemma_reach_trans(p, l, k0, regs, header_l, 0, regs, exit_l, 0, r1, 1, c1);
                                lemma_sim_normal(p, s.step(env, f), env1, tab@, l, k0, regs, exit_l, 0, r1, 1 + c1);
                            },
                            ast::Outcome::Returned(v) => {
                                let fuel = choose|fuel: nat| #[trigger] run_at(p, header_l, 0, regs, fuel) == Some(v);
                                assert(run_at(p, l, k0, regs, fuel + 1) == Some(v));
                                lemma_sim_returned(p, s.step(env, f), v, tab@, l, k0, regs, out, fuel + 1);
                            },
                            ast::Outcome::OutOfFuel => {},
                        }
                    }
                }
            }
            Ok(Some(exit))
        },
    }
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
    ensures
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
            &&& forall|p: Program| #[trigger] fills(p, final(code)@, old(code)@.len() as int, cur.label, r) ==>
                stms_sim(p, stmts@, old(tab)@, final(tab)@, cur.label, cur.instrs@.len() as int, pos(r))
        },
    decreases stmts@,
{
    let ghost code0 = code@;
    let ghost tab0 = tab@;
    let ghost l = cur.label;
    let ghost i0 = cur.instrs@;
    let ghost k0 = cur.instrs@.len() as int;
    if stmts.len() == 0 {
        proof {
            assert(i0 =~= i0.subrange(0, k0));
            assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, Some(cur)) implies
                stms_sim(p, stmts@, tab0, tab@, l, k0, pos(Some(cur))) by {
                reveal(stms_sim);
                assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                    #[trigger] outcome_sim(p, ast::exec_stms(stmts@, env, f), tab@, l, k0, regs, pos(Some(cur))) by {
                    lemma_reach_refl(p, l, k0, regs);
                    lemma_sim_normal(p, ast::exec_stms(stmts@, env, f), env, tab@, l, k0, regs, l, k0, regs, 0);
                }
            }
        }
        return Ok(Some(cur));
    }
    let ghost s0 = stmts@[0];
    let rest = &stmts[1..stmts.len()];
    proof {
        assert(rest@ =~= stmts@.drop_first());
    }
    let r1 = compile_stmt(&stmts[0], tab, next, code, ins, Ghost(sc), cur)?;
    let ghost code1 = code@;
    let ghost tab1 = tab@;
    match r1 {
        None => {
            proof {
                assert forall|p: Program| #[trigger] fills(p, code@, code0.len() as int, l, None) implies
                    stms_sim(p, stmts@, tab0, tab@, l, k0, None) by {
                    assert(stmt_sim(p, s0, tab0, tab1, l, k0, None));
                    reveal(stmt_sim);
                    reveal(stms_sim);
                    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                        #[trigger] outcome_sim(p, ast::exec_stms(stmts@, env, f), tab@, l, k0, regs, None) by {
                        assert(outcome_sim(p, s0.step(env, f), tab1, l, k0, regs, None));
                        match s0.step(env, f) {
                            ast::Outcome::Returned(v) => {
                                let fuel = choose|fuel: nat| #[trigger] run_at(p, l, k0, regs, fuel) == Some(v);
                                lemma_sim_returned(p, ast::exec_stms(stmts@, env, f), v, tab@, l, k0, regs, None, fuel);
                            },
                            _ => {},
                        }
                    }
                }
            }
            Ok(None)
        },
        Some(b) => {
            let ghost bl = b.label;
            let ghost bi = b.instrs@;
            let ghost bk = b.instrs@.len() as int;
            let r2 = compile_stmts(rest, tab, next, code, ins, Ghost(s0.declare(sc)), b);
            proof {
                if r2 is Ok {
                    let r2v = r2->Ok_0;
                    let code2 = code@;
                    let lo = code0.len() as int;
                    let lo1 = code1.len() as int;
                    // What becomes of `cur`: through the first statement, then the rest.
                    if bl != l {
                        assert(code2[l as int] == code1[l as int]);
                    } else if !is_open(r2v, bl as int) {
                        assert(i0 =~= code2[l as int].instrs@.subrange(0, k0));
                    } else {
                        let ob2 = r2v.unwrap();
                        assert(i0 =~= ob2.instrs@.subrange(0, k0));
                    }
                    assert(cur_kept(i0, l, code2, r2v));
                    lemma_submap_trans(tab0, tab1, tab@);
                    assert forall|m: int| 0 <= m < lo && m != l implies #[trigger] code2[m] == code0[m] by {
                        assert(code2[m] == code1[m]);
                    }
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
                            assert(code2[m] == code1[m]);
                        }
                        if is_open(r2v, bl as int) {
                            let ob2 = r2v.unwrap();
                            assert(bi =~= p.blocks@[bl as int].instrs@.subrange(0, bk));
                        } else {
                            assert(owns(lo, code2.len() as int, l, r2v, bl as int));
                            assert(bi =~= p.blocks@[bl as int].instrs@.subrange(0, bk));
                        }
                        assert(fills(p, code1, lo, l, Some(b)));
                        assert(stmt_sim(p, s0, tab0, tab1, l, k0, Some((bl, bk))));
                        assert(stms_sim(p, rest@, tab1, tab@, bl, bk, pos(r2v)));
                        reveal(stmt_sim);
                        reveal(stms_sim);
                        assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
                            #[trigger] outcome_sim(p, ast::exec_stms(stmts@, env, f), tab@, l, k0, regs, pos(r2v)) by {
                            assert(outcome_sim(p, s0.step(env, f), tab1, l, k0, regs, Some((bl, bk))));
                            match s0.step(env, f) {
                                ast::Outcome::Normal(env1) => {
                                    let (rg1, c1): (Map<Reg, i64>, nat) = choose|rg1: Map<Reg, i64>, c1: nat|
                                        env_agree(tab1, env1, rg1) && #[trigger] reach(p, l, k0, regs, bl, bk, rg1, c1);
                                    assert(outcome_sim(p, ast::exec_stms(rest@, env1, f), tab@, bl, bk, rg1, pos(r2v)));
                                    match ast::exec_stms(rest@, env1, f) {
                                        ast::Outcome::Normal(env2) => {
                                            let (l2, k2) = pos(r2v).unwrap();
                                            let (rg2, c2): (Map<Reg, i64>, nat) = choose|rg2: Map<Reg, i64>, c2: nat|
                                                env_agree(tab@, env2, rg2) && #[trigger] reach(p, bl, bk, rg1, l2, k2, rg2, c2);
                                            lemma_reach_trans(p, l, k0, regs, bl, bk, rg1, l2, k2, rg2, c1, c2);
                                            lemma_sim_normal(p, ast::exec_stms(stmts@, env, f), env2, tab@, l, k0, regs, l2, k2, rg2, c1 + c2);
                                        },
                                        ast::Outcome::Returned(v) => {
                                            let fuel = choose|fuel: nat| #[trigger] run_at(p, bl, bk, rg1, fuel) == Some(v);
                                            assert(run_at(p, l, k0, regs, fuel + c1) == Some(v));
                                            lemma_sim_returned(p, ast::exec_stms(stmts@, env, f), v, tab@, l, k0, regs, pos(r2v), fuel + c1);
                                        },
                                        ast::Outcome::OutOfFuel => {},
                                    }
                                },
                                ast::Outcome::Returned(v) => {
                                    let fuel = choose|fuel: nat| #[trigger] run_at(p, l, k0, regs, fuel) == Some(v);
                                    lemma_sim_returned(p, ast::exec_stms(stmts@, env, f), v, tab@, l, k0, regs, pos(r2v), fuel);
                                },
                                ast::Outcome::OutOfFuel => {},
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
            &&& forall|v: i64| p.returns(v) ==> program.returns(v)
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
                assert(wf_with(program.blocks@, ins@));
                // The finished program fills the code exactly, so it simulates the source.
                reveal(fills);
                assert(fills(program, program.blocks@, 1, 0, None));
                assert(stms_sim(program, p@, Map::empty(), tab@, 0, 0, None));
                reveal(stms_sim);
                assert forall|v: i64| p.returns(v) implies program.returns(v) by {
                    let f = choose|f: nat| #[trigger] p.eval(f) == Some(v);
                    let empty_env = Map::<Name, i64>::empty();
                    let empty_regs = Map::<Reg, i64>::empty();
                    assert(env_agree(Map::empty(), empty_env, empty_regs));
                    assert(outcome_sim(program, ast::exec_stms(p@, empty_env, f), tab@, 0, 0, empty_regs, None));
                    let fuel = choose|fuel: nat| #[trigger] run_at(program, 0, 0, empty_regs, fuel) == Some(v);
                    lemma_run_at_start(program, 0, empty_regs, fuel);
                    assert(program.eval(fuel) == Some(v));
                }
            }
            Ok(program)
        },
        // wf programs return on every path, so control never falls off the end.
        Some(_) => Err(CompileErr::FallsOffEnd),
    }
}

} // verus!
