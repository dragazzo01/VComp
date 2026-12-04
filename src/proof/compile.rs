//! Simulation proofs for `translate::compile`: the relation between source variables and
//! registers, what it means for a program to fill the code being built, and the lemmas
//! that the compile functions use to discharge their `stmt_sim`/`stms_sim` obligations.
// Everything here is ghost code, so the imports only exist under Verus (`cfg(verus_only)`, declared in Cargo.toml).
#[cfg(verus_only)]
use crate::ir::ast;
#[cfg(verus_only)]
use crate::ir::name::Name;
#[cfg(verus_only)]
use crate::ir::tempasm::*;
#[cfg(verus_only)]
use crate::proof::tempasm::*;
#[cfg(verus_only)]
use crate::translate::compile::OpenBlock;
use vstd::prelude::*;

verus! {

/*
Semantics. The simulation relation is `env_agree`: each variable in scope holds its source
value in its register. Only names in `tab` are constrained: the AST never removes a name when
its scope ends, but `tab` does (see `compile_stmt`).
*/

/// Every variable in scope holds its source value in its register.
pub open spec fn env_agree(tab: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>) -> bool {
    forall|x: Name| #[trigger] tab.contains_key(x) ==> regs.get(tab[x]).unwrap_or(0) == env.get(x).unwrap_or(0)
}

/// Variables live below `next`, in distinct registers (so assigning one leaves the rest alone).
pub open spec fn tab_ok(tab: Map<Name, Reg>, next: Reg) -> bool {
    &&& forall|x: Name| #[trigger] tab.contains_key(x) ==> tab[x] < next
    &&& forall|a: Name, b: Name| #[trigger] tab.contains_key(a) && #[trigger] tab.contains_key(b) && a != b ==> tab[a] != tab[b]
}

/// `r` agrees with `regs` on every register below `next`.
pub open spec fn frame(regs: Map<Reg, i64>, r: Map<Reg, i64>, next: Reg) -> bool {
    forall|x: Reg| x < next ==> #[trigger] r.get(x) == regs.get(x)
}

/// `code` computes `e` into `reg` from any registers agreeing with `env`, without touching
/// a register below `next`.
pub open spec fn expr_sim(code: Seq<Instr>, e: ast::Expr, tab: Map<Name, Reg>, reg: Reg, next: Reg) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>| #[trigger] env_agree(tab, env, regs) ==> {
        let r = exec_instrs(code, regs);
        &&& r.get(reg).unwrap_or(0) == e.eval(env)
        &&& frame(regs, r, next)
    }
}

pub proof fn lemma_exec_one(i: Instr, regs: Map<Reg, i64>)
    ensures exec_instrs(seq![i], regs) == i.step(regs),
{
    reveal_with_fuel(exec_instrs, 2);
}

pub proof fn lemma_tab_ok_mono(tab: Map<Name, Reg>, n0: Reg, n1: Reg)
    requires tab_ok(tab, n0), n0 <= n1,
    ensures tab_ok(tab, n1),
{}

/// Code that leaves every variable's register alone keeps `env_agree`.
pub proof fn lemma_agree_frame(tab: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>, r: Map<Reg, i64>, next: Reg)
    requires env_agree(tab, env, regs), frame(regs, r, next), tab_ok(tab, next),
    ensures env_agree(tab, env, r),
{}

/// Fewer variables in scope: agreement on more names implies agreement on fewer.
pub proof fn lemma_agree_submap(t0: Map<Name, Reg>, t1: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>)
    requires env_agree(t1, env, regs), t0.submap_of(t1),
    ensures env_agree(t0, env, regs),
{
    assert forall|x: Name| #[trigger] t0.contains_key(x) implies regs.get(t0[x]).unwrap_or(0) == env.get(x).unwrap_or(0) by {
        assert(t1.contains_key(x));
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
pub open spec fn pos(ob: Option<OpenBlock>) -> Option<(Label, int)> {
    match ob {
        Some(b) => Some((b.label, b.instrs@.len() as int)),
        None => None,
    }
}

pub open spec fn is_open(ob: Option<OpenBlock>, m: int) -> bool {
    match ob {
        Some(b) => b.label as int == m,
        None => false,
    }
}

/// Label `m` was committed by a call that started with `lo` blocks and handed-in block
/// `cur`, ended with `hi` blocks, and left `ob` open.
pub open spec fn owns(lo: int, hi: int, cur: Label, ob: Option<OpenBlock>, m: int) -> bool {
    ((lo <= m < hi) || m == cur as int) && !is_open(ob, m)
}

#[verifier::opaque]
pub open spec fn fills(p: Program, code: Seq<BasicBlock>, lo: int, cur: Label, ob: Option<OpenBlock>) -> bool {
    &&& code.len() <= p.blocks@.len()
    &&& forall|m: int| #[trigger] owns(lo, code.len() as int, cur, ob, m) ==> p.blocks@[m] == code[m]
    &&& ob matches Some(b) ==> b.label < p.blocks@.len() && b.instrs@.is_prefix_of(p.blocks@[b.label as int].instrs@)
}

/// What becomes of `cur`'s instructions: still a prefix of the block, sealed or still open.
pub open spec fn cur_kept(instrs: Seq<Instr>, label: Label, code: Seq<BasicBlock>, r: Option<OpenBlock>) -> bool {
    if is_open(r, label as int) {
        r matches Some(b) && instrs.is_prefix_of(b.instrs@)
    } else {
        instrs.is_prefix_of(code[label as int].instrs@)
    }
}

/// A bound on the AST fuel `s` can spend without its compiled code making a block transfer:
/// one per statement it contains (itself included). Every other unit of fuel pays for a loop
/// iteration, and each iteration costs the compiled code at least one jump.
pub open spec fn stmt_size(s: ast::Statement) -> nat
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

pub open spec fn stms_size(ss: Seq<ast::Statement>) -> nat
    decreases ss,
{
    if ss.len() == 0 { 0 } else { stmt_size(ss[0]) + stms_size(ss.drop_first()) }
}

/// Running from `(l, k)` with `regs` gives no result with any fuel up to `b`.
pub open spec fn no_result(p: Program, l: Label, k: int, regs: Map<Reg, i64>, b: int) -> bool {
    forall|fuel: nat| fuel <= b ==> #[trigger] run_at(p, l, k, regs, fuel) is None
}

/// Running from `(l, k)` with `regs` matches outcome `o`, reached with AST fuel `f` by a
/// statement of size `sz`: finishing normally reaches `tgt` with `env_agree` for `tab`;
/// returning returns the same value; running out of fuel means no result with fuel `f - sz`.
pub open spec fn outcome_sim(p: Program, o: ast::Outcome, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>, tgt: Option<(Label, int)>, f: nat, sz: nat) -> bool {
    match o {
        ast::Outcome::Normal(env1) => tgt is Some && normal_sim(p, env1, tab, l, k, regs, tgt->Some_0.0, tgt->Some_0.1),
        ast::Outcome::Returned(v) => exists|fuel: nat| #[trigger] run_at(p, l, k, regs, fuel) == Some(v),
        ast::Outcome::OutOfFuel => no_result(p, l, k, regs, f - sz),
    }
}

#[verifier::opaque]
pub open spec fn stmt_sim(p: Program, s: ast::Statement, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, l: Label, k: int, tgt: Option<(Label, int)>) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) ==>
        #[trigger] outcome_sim(p, s.step(env, f), tab1, l, k, regs, tgt, f, stmt_size(s))
}

#[verifier::opaque]
pub open spec fn stms_sim(p: Program, ss: Seq<ast::Statement>, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, l: Label, k: int, tgt: Option<(Label, int)>) -> bool {
    forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) ==>
        #[trigger] outcome_sim(p, ast::exec_stms(ss, env, f), tab1, l, k, regs, tgt, f, stms_size(ss))
}

/// Getting from `(l0, k0)` to `(l1, k1)` takes `c` transfers, so no result from `(l1, k1)`
/// with fuel up to `b` means none from `(l0, k0)` with fuel up to `b + c`.
pub proof fn lemma_no_result_prefix(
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
pub open spec fn normal_sim(p: Program, env1: Map<Name, i64>, tab: Map<Name, Reg>, l: Label, k: int, regs: Map<Reg, i64>, l1: Label, k1: int) -> bool {
    exists|regs1: Map<Reg, i64>, c: nat| env_agree(tab, env1, regs1) && #[trigger] reach(p, l, k, regs, l1, k1, regs1, c)
}

/// The block ending at `pos` (if any) ends in `jump j`.
pub open spec fn jumps_to(p: Program, pos: Option<(Label, int)>, j: Label) -> bool {
    pos matches Some((tl, tk)) ==> {
        &&& tl < p.blocks.len()
        &&& tk == p.blocks[tl as int].instrs@.len()
        &&& p.blocks[tl as int].term == Terminator::Jump(j)
    }
}

pub open spec fn names(sc: ast::Scope) -> Set<Name> {
    sc.0.union(sc.1)
}

/// `if`: run the condition to the branch at the end of `l`, then an arm, which (unless it
/// returns) jumps to the join.
pub proof fn lemma_if_sim(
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
pub proof fn lemma_arm_sim(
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
pub proof fn lemma_while_sim(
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

/// What a nested call committed (`sub`, from `slo`, handed `sl`, leaving `sob` open) is
/// filled by any program filling what the caller committed: everything the nested call owns
/// the caller owns too, unchanged since, and its open block was kept.
pub proof fn lemma_fills_sub(
    p: Program, code: Seq<BasicBlock>, lo: int, l: Label, ob: Option<OpenBlock>,
    sub: Seq<BasicBlock>, slo: int, sl: Label, sob: Option<OpenBlock>,
)
    requires
        fills(p, code, lo, l, ob),
        lo <= slo,
        sub.len() <= code.len(),
        sl < code.len() && (lo <= sl || sl == l),
        forall|m: int| #[trigger] owns(slo, sub.len() as int, sl, sob, m) ==> !is_open(ob, m) && code[m] == sub[m],
        // Its open block is ours too, or was carried on (sealed as is, or extended).
        sob matches Some(b) ==> sob == ob || {
            &&& b.label < code.len() && (lo <= b.label || b.label == l)
            &&& cur_kept(b.instrs@, b.label, code, ob)
                || (!is_open(ob, b.label as int) && code[b.label as int].instrs@ == b.instrs@)
        },
    ensures
        fills(p, sub, slo, sl, sob),
        sob matches Some(b) ==> (!is_open(ob, b.label as int) ==> p.blocks@[b.label as int] == code[b.label as int]),
{
    reveal(fills);
    assert forall|m: int| #[trigger] owns(slo, sub.len() as int, sl, sob, m) implies p.blocks@[m] == sub[m] by {
        assert(owns(lo, code.len() as int, l, ob, m));
    }
    if sob is Some && sob != ob {
        let b = sob->Some_0;
        let bi = b.instrs@;
        // Where `b`'s instructions ended up: a prefix of `p`'s block.
        let kept = if is_open(ob, b.label as int) { ob->Some_0.instrs@ } else {
            assert(owns(lo, code.len() as int, l, ob, b.label as int));
            code[b.label as int].instrs@
        };
        let full = p.blocks@[b.label as int].instrs@;
        assert(kept.is_prefix_of(full));
        assert(bi.subrange(0, bi.len() as int) =~= bi);
        assert(bi.is_prefix_of(kept));
        assert(bi =~= full.subrange(0, bi.len() as int)) by {
            assert(kept.subrange(0, bi.len() as int) =~= full.subrange(0, bi.len() as int));
        }
    }
}

/// `a op b`'s code: `a`'s, then `b`'s, then the operation.
pub proof fn lemma_binop_sim(
    na: Seq<Instr>, nb: Seq<Instr>, i: Instr, e: ast::Expr, tab: Map<Name, Reg>,
    next: Reg, da: Reg, n1: Reg, db: Reg, n2: Reg,
)
    requires
        e matches ast::Expr::Binop(a, op, b) && {
            &&& expr_sim(na, *a, tab, da, next)
            &&& expr_sim(nb, *b, tab, db, n1)
            &&& i == Instr::Binop {
                dst: n2,
                op: match op { ast::Binop::Add => Binop::Add, ast::Binop::Mul => Binop::Mul },
                lhs: Operand::Temp(da),
                rhs: Operand::Temp(db),
            }
        },
        next <= n1, da < n1, n1 <= n2,
        tab_ok(tab, next),
    ensures
        expr_sim(na + nb + seq![i], e, tab, n2, next),
{
    let new = na + nb + seq![i];
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>| #[trigger] env_agree(tab, env, regs) implies {
        let r = exec_instrs(new, regs);
        &&& r.get(n2).unwrap_or(0) == e.eval(env)
        &&& frame(regs, r, next)
    } by {
        lemma_tempasm_compose(na + nb, seq![i], regs);
        lemma_tempasm_compose(na, nb, regs);
        let ra = exec_instrs(na, regs);
        let rb = exec_instrs(nb, ra);
        lemma_exec_one(i, rb);
        // `b`'s code runs with every variable as `a`'s code left it: unchanged.
        lemma_agree_frame(tab, env, regs, ra, next);
        let r = exec_instrs(new, regs);
        match e->Binop_1 {
            ast::Binop::Add => assert(r.get(n2).unwrap_or(0) == e.eval(env)),
            ast::Binop::Mul => assert(r.get(n2).unwrap_or(0) == e.eval(env)),
        }
        assert forall|x: Reg| x < next implies #[trigger] r.get(x) == regs.get(x) by {
            assert(rb.get(x) == ra.get(x));
        }
    }
}

/// `let x = rhs`: the rhs's code (`i1` from `k0`), plus a copy into a fresh register `r`
/// if the rhs is a variable (its register `d` is below `next0`).
pub proof fn lemma_decl_sim(
    p: Program, s: ast::Statement, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, next0: Reg,
    l: Label, k0: int, i1: Seq<Instr>, i2: Seq<Instr>, d: Reg, r: Reg,
)
    requires
        s matches ast::Statement::Decl(decl) && {
            &&& expr_sim(i1.skip(k0), decl.rhs, tab0, d, next0)
            &&& tab1 == tab0.insert(decl.name, r)
        },
        l < p.blocks.len(),
        i2.is_prefix_of(p.blocks@[l as int].instrs@),
        0 <= k0 <= i1.len(),
        tab_ok(tab0, next0),
        next0 <= r,
        if d < next0 { i2 == i1.push(Instr::Move { dst: r, src: Operand::Temp(d) }) } else { i2 == i1 && r == d },
    ensures
        stmt_sim(p, s, tab0, tab1, l, k0, Some((l, i2.len() as int))),
{
    reveal(stmt_sim);
    let decl = s->Decl_0;
    let k2 = i2.len() as int;
    let new = i2.subrange(k0, k2);
    assert(p.blocks@[l as int].instrs@.subrange(k0, k2) =~= new);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab1, l, k0, regs, Some((l, k2)), f, stmt_size(s)) by {
        if f > 0 {
            let re = exec_instrs(i1.skip(k0), regs);
            lemma_reach_instrs(p, l, k0, k2, regs);
            let r2 = exec_instrs(new, regs);
            if d < next0 {
                let mv = Instr::Move { dst: r, src: Operand::Temp(d) };
                assert(new =~= i1.skip(k0) + seq![mv]);
                lemma_tempasm_compose(i1.skip(k0), seq![mv], regs);
                lemma_exec_one(mv, re);
            } else {
                assert(new =~= i1.skip(k0));
            }
            let env1 = env.insert(decl.name, decl.rhs.eval(env));
            assert forall|x: Name| #[trigger] tab1.contains_key(x) implies
                r2.get(tab1[x]).unwrap_or(0) == env1.get(x).unwrap_or(0) by {
                if x != decl.name {
                    assert(r2.get(tab0[x]) == re.get(tab0[x]));
                }
            }
        }
    }
}

/// `x = e`: `e`'s code (`i1` from `k0`), then the move `i` into `x`'s register.
pub proof fn lemma_assign_sim(
    p: Program, s: ast::Statement, tab: Map<Name, Reg>, next0: Reg,
    l: Label, k0: int, i1: Seq<Instr>, i2: Seq<Instr>, d: Reg, i: Instr,
)
    requires
        s matches ast::Statement::Assign(x, e) && {
            &&& expr_sim(i1.skip(k0), e, tab, d, next0)
            &&& tab.contains_key(x)
            &&& i == Instr::Move { dst: tab[x], src: Operand::Temp(d) }
        },
        l < p.blocks.len(),
        i2.is_prefix_of(p.blocks@[l as int].instrs@),
        0 <= k0 <= i1.len(),
        i2 == i1.push(i),
        tab_ok(tab, next0),
    ensures
        stmt_sim(p, s, tab, tab, l, k0, Some((l, i2.len() as int))),
{
    reveal(stmt_sim);
    let (x, e) = (s->Assign_0, s->Assign_1);
    let k2 = i2.len() as int;
    let new = i2.subrange(k0, k2);
    assert(new =~= i1.skip(k0) + seq![i]);
    assert(p.blocks@[l as int].instrs@.subrange(k0, k2) =~= new);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab, l, k0, regs, Some((l, k2)), f, stmt_size(s)) by {
        if f > 0 {
            let re = exec_instrs(i1.skip(k0), regs);
            lemma_reach_instrs(p, l, k0, k2, regs);
            lemma_tempasm_compose(i1.skip(k0), seq![i], regs);
            lemma_exec_one(i, re);
            let r2 = exec_instrs(new, regs);
            let env1 = env.insert(x, e.eval(env));
            assert forall|y: Name| #[trigger] tab.contains_key(y) implies
                r2.get(tab[y]).unwrap_or(0) == env1.get(y).unwrap_or(0) by {
                if y != x {
                    // Distinct variables, distinct registers.
                    assert(re.get(tab[y]) == regs.get(tab[y]));
                }
            }
        }
    }
}

/// `return e`: block `l` is `e`'s code (from `k0`), then `ret d`.
pub proof fn lemma_return_sim(
    p: Program, s: ast::Statement, tab: Map<Name, Reg>, next0: Reg, l: Label, k0: int, d: Reg,
)
    requires
        l < p.blocks.len(),
        0 <= k0 <= p.blocks@[l as int].instrs@.len(),
        s matches ast::Statement::Return(e) && expr_sim(p.blocks@[l as int].instrs@.skip(k0), e, tab, d, next0),
        p.blocks@[l as int].term == Terminator::Ret(Operand::Temp(d)),
    ensures
        stmt_sim(p, s, tab, tab, l, k0, None),
{
    reveal(stmt_sim);
    let is = p.blocks@[l as int].instrs@;
    assert(is.subrange(k0, is.len() as int) =~= is.skip(k0));
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab, l, k0, regs, None, f, stmt_size(s)) by {
        if f > 0 {
            let re = exec_instrs(is.skip(k0), regs);
            lemma_reach_instrs(p, l, k0, is.len() as int, regs);
            lemma_run_at_ret(p, l, re, Operand::Temp(d));
        }
    }
}

/// `{ body }`: the body, after which only the names from outside it (`tab1`) are in scope.
pub proof fn lemma_block_sim(
    p: Program, s: ast::Statement, tab0: Map<Name, Reg>, inner: Map<Name, Reg>, tab1: Map<Name, Reg>,
    l: Label, k0: int, out: Option<(Label, int)>,
)
    requires
        s matches ast::Statement::Block(body) && stms_sim(p, body@, tab0, inner, l, k0, out),
        tab1.submap_of(inner),
    ensures
        stmt_sim(p, s, tab0, tab1, l, k0, out),
{
    reveal(stmt_sim);
    reveal(stms_sim);
    let body = s->Block_0;
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab1, l, k0, regs, out, f, stmt_size(s)) by {
        if f > 0 {
            let f1 = (f - 1) as nat;
            assert(outcome_sim(p, ast::exec_stms(body@, env, f1), inner, l, k0, regs, out, f1, stms_size(body@)));
            if let ast::Outcome::Normal(env1) = ast::exec_stms(body@, env, f1) {
                let (l1, k1) = out.unwrap();
                let (r2, c): (Map<Reg, i64>, nat) = choose|r2: Map<Reg, i64>, c: nat|
                    env_agree(inner, env1, r2) && #[trigger] reach(p, l, k0, regs, l1, k1, r2, c);
                lemma_agree_submap(tab1, inner, env1, r2);
            }
        }
    }
}

/// `while`: block `l` ends (at `k0`) in a jump to the header `h`, and the loop runs from there.
pub proof fn lemma_while_stmt_sim(
    p: Program, cond: ast::Expr, body: Box<ast::Statement>, tab: Map<Name, Reg>, next: Reg,
    l: Label, k0: int, h: Label, c: Reg, body_l: Label, body_tab: Map<Name, Reg>,
    body_pos: Option<(Label, int)>, exit_l: Label,
)
    requires
        l < p.blocks.len(),
        k0 == p.blocks[l as int].instrs@.len(),
        p.blocks[l as int].term == Terminator::Jump(h),
        h < p.blocks.len(),
        p.blocks[h as int].term == Terminator::Branch(Operand::Temp(c), body_l, exit_l),
        expr_sim(p.blocks[h as int].instrs@.skip(0), cond, tab, c, next),
        tab_ok(tab, next),
        stmt_sim(p, *body, tab, body_tab, body_l, 0, body_pos),
        tab.submap_of(body_tab),
        jumps_to(p, body_pos, h),
    ensures
        stmt_sim(p, ast::Statement::While(cond, body), tab, tab, l, k0, Some((exit_l, 0int))),
{
    let s = ast::Statement::While(cond, body);
    let out = Some((exit_l, 0int));
    assert(p.blocks[h as int].instrs@.skip(0) =~= p.blocks[h as int].instrs@);
    reveal(stmt_sim);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab, env, regs) implies
        #[trigger] outcome_sim(p, s.step(env, f), tab, l, k0, regs, out, f, stmt_size(s)) by {
        lemma_reach_term(p, l, regs);
        lemma_while_sim(p, cond, body, tab, next, h, c, body_l, body_tab, body_pos, exit_l, f);
        assert(outcome_sim(p, s.step(env, f), tab, h, 0, regs, out, f, stmt_size(s)));
        match s.step(env, f) {
            ast::Outcome::Normal(env1) => {
                let (r1, c1): (Map<Reg, i64>, nat) = choose|r1: Map<Reg, i64>, c1: nat|
                    env_agree(tab, env1, r1) && #[trigger] reach(p, h, 0, regs, exit_l, 0, r1, c1);
                lemma_reach_trans(p, l, k0, regs, h, 0, regs, exit_l, 0, r1, 1, c1);
            },
            ast::Outcome::OutOfFuel => lemma_no_result_prefix(p, l, k0, regs, h, 0, regs, 1, f - stmt_size(s)),
            ast::Outcome::Returned(_) => {},
        }
    }
}

/// No statements: control stays where it is.
pub proof fn lemma_stms_nil(p: Program, ss: Seq<ast::Statement>, tab: Map<Name, Reg>, l: Label, k0: int)
    requires ss.len() == 0,
    ensures stms_sim(p, ss, tab, tab, l, k0, Some((l, k0))),
{
    reveal(stms_sim);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab, env, regs) implies
        #[trigger] outcome_sim(p, ast::exec_stms(ss, env, f), tab, l, k0, regs, Some((l, k0)), f, stms_size(ss)) by {
        lemma_reach_refl(p, l, k0, regs);
    }
}

/// The first statement always returns: so does the sequence.
pub proof fn lemma_stms_cons_ret(
    p: Program, ss: Seq<ast::Statement>, tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, tab2: Map<Name, Reg>, l: Label, k0: int,
)
    requires
        ss.len() > 0,
        stmt_sim(p, ss[0], tab0, tab1, l, k0, None),
    ensures
        stms_sim(p, ss, tab0, tab2, l, k0, None),
{
    reveal(stmt_sim);
    reveal(stms_sim);
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
        #[trigger] outcome_sim(p, ast::exec_stms(ss, env, f), tab2, l, k0, regs, None, f, stms_size(ss)) by {
        assert(outcome_sim(p, ss[0].step(env, f), tab1, l, k0, regs, None, f, stmt_size(ss[0])));
    }
}

/// The first statement takes `(l, k0)` to `(bl, bk)`, and the rest take it from there.
pub proof fn lemma_stms_cons(
    p: Program, ss: Seq<ast::Statement>, rest: Seq<ast::Statement>,
    tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, tab2: Map<Name, Reg>,
    l: Label, k0: int, bl: Label, bk: int, out: Option<(Label, int)>,
)
    requires
        ss.len() > 0,
        rest == ss.subrange(1, ss.len() as int),
        stmt_sim(p, ss[0], tab0, tab1, l, k0, Some((bl, bk))),
        stms_sim(p, rest, tab1, tab2, bl, bk, out),
    ensures
        stms_sim(p, ss, tab0, tab2, l, k0, out),
{
    reveal(stmt_sim);
    reveal(stms_sim);
    let s0 = ss[0];
    assert forall|env: Map<Name, i64>, regs: Map<Reg, i64>, f: nat| env_agree(tab0, env, regs) implies
        #[trigger] outcome_sim(p, ast::exec_stms(ss, env, f), tab2, l, k0, regs, out, f, stms_size(ss)) by {
        assert(outcome_sim(p, s0.step(env, f), tab1, l, k0, regs, Some((bl, bk)), f, stmt_size(s0)));
        if let ast::Outcome::Normal(env1) = s0.step(env, f) {
            let (rg1, c1): (Map<Reg, i64>, nat) = choose|rg1: Map<Reg, i64>, c1: nat|
                env_agree(tab1, env1, rg1) && #[trigger] reach(p, l, k0, regs, bl, bk, rg1, c1);
            assert(outcome_sim(p, ast::exec_stms(rest, env1, f), tab2, bl, bk, rg1, out, f, stms_size(rest)));
            match ast::exec_stms(rest, env1, f) {
                ast::Outcome::Normal(env2) => {
                    let (l2, k2) = out.unwrap();
                    let (rg2, c2): (Map<Reg, i64>, nat) = choose|rg2: Map<Reg, i64>, c2: nat|
                        env_agree(tab2, env2, rg2) && #[trigger] reach(p, bl, bk, rg1, l2, k2, rg2, c2);
                    lemma_reach_trans(p, l, k0, regs, bl, bk, rg1, l2, k2, rg2, c1, c2);
                },
                ast::Outcome::OutOfFuel => lemma_no_result_prefix(p, l, k0, regs, bl, bk, rg1, c1, f - stms_size(rest)),
                ast::Outcome::Returned(_) => {},
            }
        }
    }
}

/// The whole program: if its code simulates the source from block 0 with nothing in scope,
/// the two return the same values.
pub proof fn lemma_program_sim(p: ast::Program, program: Program, tab: Map<Name, Reg>)
    requires
        p.wf(),
        stms_sim(program, p@, Map::empty(), tab, 0, 0, None),
    ensures
        forall|v: i64| p.returns(v) <==> program.returns(v),
{
    reveal(stms_sim);
    let empty_env = Map::<Name, i64>::empty();
    let empty_regs = Map::<Reg, i64>::empty();
    assert(env_agree(Map::empty(), empty_env, empty_regs));
    assert forall|v: i64| p.returns(v) implies program.returns(v) by {
        let f = choose|f: nat| #[trigger] p.eval(f) == Some(v);
        assert(outcome_sim(program, ast::exec_stms(p@, empty_env, f), tab, 0, 0, empty_regs, None, f, stms_size(p@)));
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
        assert(outcome_sim(program, ast::exec_stms(p@, empty_env, f), tab, 0, 0, empty_regs, None, f, stms_size(p@)));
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

} // verus!
