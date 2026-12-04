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
use crate::proof::compile::*;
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
/// Semantics: from any registers agreeing with `env`, the appended code leaves `e`'s value in
/// `dst` and doesn't touch any register below `next` (so every variable keeps its value).
fn compile_expr(
    e: &ast::Expr,
    tab: &NameMap<Reg>,
    next: Reg,
    out: &mut Vec<Instr>,
) -> (res: Result<(Reg, Reg), CompileErr>)
    requires
        e.wf(tab@.dom()),
        tab_ok(tab@, next),
    ensures
        res matches Ok((reg, new_next)) ==> {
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
            let (da, n1) = compile_expr(a, tab, next, out)?;
            let ghost o1 = out@;
            proof { lemma_tab_ok_mono(tab@, next, n1); }
            let (db, n2) = compile_expr(b, tab, n1, out)?;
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
            out.push(i);
            proof {
                let na = o1.skip(old(out)@.len() as int);
                let nb = o2.skip(o1.len() as int);
                assert(out@.skip(old(out)@.len() as int) =~= na + nb + seq![i]);
                lemma_binop_sim(na, nb, i, *e, tab@, next, da, n1, db, n2);
            }
            Ok((n2, n2 + 1))
        },
    }
}

/*
wf: every jump and branch targets a block of `code` (`labels_ok`). Labels are only handed
out by `open_block`, and `code` never shrinks, so this holds at every point during
compilation. Placeholders (empty, `ret $0`) have no targets.
*/

/// The basic block being filled: the label of its reserved slot in `code`, and its
/// instructions so far. It becomes a real block when `seal` gives it a terminator.
pub struct OpenBlock {
    pub label: Label,
    pub instrs: Vec<Instr>,
}

/// Reserves the next label for a block that `seal` fills in later. Labels are indices into
/// `code`, so a branch can name its targets before their code exists.
fn open_block(code: &mut Vec<BasicBlock>) -> (ob: OpenBlock)
    requires
        labels_ok(old(code)@),
    ensures ob.label == old(code)@.len(),
            ob.instrs@ == Seq::<Instr>::empty(),
            old(code)@.len() == final(code)@.len() - 1,
            forall|l: int| 0 <= l < old(code)@.len() ==> #[trigger] final(code)@[l] == old(code)@[l],
            labels_ok(final(code)@),
{
    let label = code.len();
    code.push(BasicBlock { instrs: Vec::new(), term: Terminator::Ret(Operand::Imm(0)) });
    proof {
        // Old targets are below the old length, so below the new one too.
        assert forall|l: int| 0 <= l < code@.len() implies #[trigger] code@[l].term.wf(code@.len()) by {
            if l < old(code)@.len() {
                assert(old(code)@[l].term.wf(old(code)@.len()));
            }
        }
    }
    OpenBlock { label, instrs: Vec::new() }
}

/// Ends `b` with `term`, filling its reserved slot.
fn seal(code: &mut Vec<BasicBlock>, b: OpenBlock, term: Terminator)
    requires
        b.label < old(code)@.len(),
        labels_ok(old(code)@),
        term.wf(old(code)@.len()),
    ensures
        final(code)@.len() == old(code)@.len(),
        forall|l: int| 0 <= l < final(code)@.len() && l != b.label ==> #[trigger] final(code)@[l] == old(code)@[l],
        final(code)@[b.label as int].instrs@ == b.instrs@,
        final(code)@[b.label as int].term == term,
        labels_ok(final(code)@),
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
    code: Seq<BasicBlock>, cur: OpenBlock,
) -> bool {
    &&& labels_ok(code)
    &&& cur.label < code.len()
    &&& s.wf(sc)
    &&& tab.dom() == names(sc)
    &&& tab_ok(tab, next)
}

/// What `compile_stmt` (and each per-statement helper) ensures, from the state before
/// (`tab0`, `next0`, `code0`) to the state after (`tab1`, ...); see `compile_stmt`.
spec fn stmt_post(
    s: ast::Statement, sc: ast::Scope,
    tab0: Map<Name, Reg>, tab1: Map<Name, Reg>, next0: Reg, next1: Reg,
    code0: Seq<BasicBlock>, code1: Seq<BasicBlock>,
    cur: OpenBlock, res: Result<Option<OpenBlock>, CompileErr>,
) -> bool {
    &&& res is Ok ==> labels_ok(code1)
    &&& res matches Ok(Some(ob)) ==> {
        &&& ob.label < code1.len()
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
/// wf: every label in `code` stays in range.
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
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(*s, sc, old(tab)@, *old(next), old(code)@, cur),
        old(tab).depth() > 0,
    ensures
        stmt_post(*s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 1nat,
{
    match s {
        ast::Statement::Decl(decl) => compile_decl(Ghost(*s), decl, tab, next, Ghost(code@), Ghost(sc), cur),
        ast::Statement::Assign(x, e) => compile_assign(Ghost(*s), x, e, tab, next, Ghost(code@), Ghost(sc), cur),
        ast::Statement::Return(e) => compile_return(Ghost(*s), e, tab, next, code, Ghost(sc), cur),
        ast::Statement::Block(body) => compile_block(Ghost(*s), body, tab, next, code, Ghost(sc), cur),
        ast::Statement::If(cond, then, els) => compile_if(Ghost(*s), cond, then, els, tab, next, code, Ghost(sc), cur),
        ast::Statement::While(cond, body) => compile_while(Ghost(*s), cond, body, tab, next, code, Ghost(sc), cur),
    }
}

    // The rhs is compiled before the name is bound, so it can't see itself.
fn compile_decl(
    Ghost(s): Ghost<ast::Statement>,
    decl: &ast::Declaration,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    Ghost(code): Ghost<Seq<BasicBlock>>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), code, cur),
        s == ast::Statement::Decl(*decl),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), code, code, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
{
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (d, n) = compile_expr(&decl.rhs, tab, *next, &mut cur.instrs)?;
    let ghost i1 = cur.instrs@;
    // If the rhs is a variable, `d` is that variable's register: copy it into a
    // fresh one so the new name doesn't alias it (assignment would clobber both).
    let (r, n) = if d < *next {
        if n == Reg::MAX {
            return Err(CompileErr::TooManyRegs);
        }
        let i = Instr::Move { dst: n, src: Operand::Temp(d) };
        cur.instrs.push(i);
        (n, n + 1)
    } else {
        (d, n)
    };
    tab.insert(decl.name, r);
    *next = n;
    proof {
        assert(tab@.dom() =~= names(s.declare(sc)));
        assert forall|p: Program| #[trigger] fills(p, code, code.len() as int, l, Some(cur)) implies
            stmt_sim(p, s, old(tab)@, tab@, l, k0, pos(Some(cur))) by {
            reveal(fills);
            lemma_decl_sim(p, s, old(tab)@, tab@, *old(next), l, k0, i1, cur.instrs@, d, r);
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
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), code, cur),
        s == ast::Statement::Assign(*x, *e),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), code, code, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
{
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs)?;
    let ghost i1 = cur.instrs@;
    // `s.wf` makes `x` a `mut` variable in scope, so it is in `tab`.
    let dst = match tab.get(x) {
        Some(dst) => dst,
        None => unreached(),
    };
    let i = Instr::Move { dst, src: Operand::Temp(d) };
    cur.instrs.push(i);
    *next = n;
    proof {
        assert forall|p: Program| #[trigger] fills(p, code, code.len() as int, l, Some(cur)) implies
            stmt_sim(p, s, old(tab)@, tab@, l, k0, pos(Some(cur))) by {
            reveal(fills);
            lemma_assign_sim(p, s, tab@, *old(next), l, k0, i1, cur.instrs@, d, i);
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
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, cur),
        s == ast::Statement::Return(*e),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
{
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs)?;
    *next = n;
    seal(code, cur, Terminator::Ret(Operand::Temp(d)));
    proof {
        assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, l, None) implies
            stmt_sim(p, s, old(tab)@, tab@, l, k0, pos(None)) by {
            reveal(fills);
            assert(owns(old(code)@.len() as int, code@.len() as int, l, None, l as int));
            lemma_return_sim(p, s, tab@, *old(next), l, k0, d);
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
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, cur),
        s == ast::Statement::Block(*body),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 0nat,
{
    // The body's names go in a scope of their own, which closes after it.
    tab.create_scope();
    let r1 = compile_stmts(body, tab, next, code, Ghost(sc), cur)?;
    let ghost inner = tab@;
    tab.drop_scope();
    proof {
        old(tab).lemma_view();
        assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, cur.label, r1) implies
            stmt_sim(p, s, old(tab)@, tab@, cur.label, cur.instrs@.len() as int, pos(r1)) by {
            lemma_block_sim(p, s, old(tab)@, inner, tab@, cur.label, cur.instrs@.len() as int, pos(r1));
        }
    }
    Ok(r1)
}

    // cur:  ...; branch c, then, else     (no `else`: branch c, then, join)
    // then: ...; jump join
    // else: ...; jump join
    // join: (the open block after the `if`; omitted when both arms return)
fn compile_if(
    Ghost(s): Ghost<ast::Statement>,
    cond: &ast::Expr, then: &Box<ast::Statement>, els: &Option<Box<ast::Statement>>,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, cur),
        s == ast::Statement::If(*cond, *then, *els),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 0nat,
{
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    let mut cur = cur;
    let (c, n) = compile_expr(cond, tab, *next, &mut cur.instrs)?;
    *next = n;
    let then_b = open_block(code);
    let then_l = then_b.label;
    let ghost code_t0 = code@;
    tab.create_scope();
    let then_end = compile_stmt(then, tab, next, code, Ghost(sc), then_b)?;
    let ghost then_tab = tab@;
    tab.drop_scope();
    proof { old(tab).lemma_view(); }
    let ghost code_t1 = code@;
    match els {
        None => {
            let join = open_block(code);
            seal(code, cur, Terminator::Branch(Operand::Temp(c), then_l, join.label));
            match then_end {
                Some(t) => seal(code, t, Terminator::Jump(join.label)),
                None => {},
            }
            proof {
                assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, l, Some(join)) implies
                    stmt_sim(p, s, old(tab)@, tab@, l, k0, pos(Some(join))) by {
                    let lo = old(code)@.len() as int;
                    reveal(fills);
                    assert(owns(lo, code@.len() as int, l, Some(join), l as int));
                    lemma_fills_sub(p, code@, lo, l, Some(join), code_t1, code_t0.len() as int, then_l, then_end);
                    lemma_if_sim(p, *cond, *then, *els, old(tab)@, *old(next), l, k0, c,
                        then_l, then_tab, pos(then_end), join.label, then_tab, None, join.label, pos(Some(join)));
                }
            }
            Ok(Some(join))
        },
        Some(els_s) => {
            let else_b = open_block(code);
            let else_l = else_b.label;
            let ghost code_e0 = code@;
            let ghost t1 = *tab;
            tab.create_scope();
            let else_end = compile_stmt(els_s, tab, next, code, Ghost(sc), else_b)?;
            let ghost else_tab = tab@;
            tab.drop_scope();
            proof { t1.lemma_view(); }
            let ghost code_e1 = code@;
            seal(code, cur, Terminator::Branch(Operand::Temp(c), then_l, else_l));
            if then_end.is_none() && else_end.is_none() {
                proof {
                    assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, l, None) implies
                        stmt_sim(p, s, old(tab)@, tab@, l, k0, None) by {
                        let lo = old(code)@.len() as int;
                        reveal(fills);
                        assert(owns(lo, code@.len() as int, l, None, l as int));
                        lemma_fills_sub(p, code@, lo, l, None, code_t1, code_t0.len() as int, then_l, then_end);
                        lemma_fills_sub(p, code@, lo, l, None, code_e1, code_e0.len() as int, else_l, else_end);
                        lemma_if_sim(p, *cond, *then, *els, old(tab)@, *old(next), l, k0, c,
                            then_l, then_tab, pos(then_end), else_l, else_tab, pos(else_end), 0, None);
                    }
                }
                return Ok(None);
            }
            let join = open_block(code);
            match then_end {
                Some(t) => seal(code, t, Terminator::Jump(join.label)),
                None => {},
            }
            match else_end {
                Some(e) => seal(code, e, Terminator::Jump(join.label)),
                None => {},
            }
            proof {
                assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, l, Some(join)) implies
                    stmt_sim(p, s, old(tab)@, tab@, l, k0, pos(Some(join))) by {
                    let lo = old(code)@.len() as int;
                    reveal(fills);
                    assert(owns(lo, code@.len() as int, l, Some(join), l as int));
                    lemma_fills_sub(p, code@, lo, l, Some(join), code_t1, code_t0.len() as int, then_l, then_end);
                    lemma_fills_sub(p, code@, lo, l, Some(join), code_e1, code_e0.len() as int, else_l, else_end);
                    lemma_if_sim(p, *cond, *then, *els, old(tab)@, *old(next), l, k0, c,
                        then_l, then_tab, pos(then_end), else_l, else_tab, pos(else_end), join.label, pos(Some(join)));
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
fn compile_while(
    Ghost(s): Ghost<ast::Statement>,
    cond: &ast::Expr, body: &Box<ast::Statement>,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        stmt_pre(s, sc, old(tab)@, *old(next), old(code)@, cur),
        s == ast::Statement::While(*cond, *body),
        old(tab).depth() > 0,
    ensures
        stmt_post(s, sc, old(tab)@, final(tab)@, *old(next), *final(next), old(code)@, final(code)@, cur, res),
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
    decreases s, 0nat,
{
    let mut header = open_block(code);
    let header_l = header.label;
    seal(code, cur, Terminator::Jump(header_l));
    let (c, n) = compile_expr(cond, tab, *next, &mut header.instrs)?;
    *next = n;
    let body_b = open_block(code);
    let body_l = body_b.label;
    let ghost code_b0 = code@;
    tab.create_scope();
    let body_end = compile_stmt(body, tab, next, code, Ghost(sc), body_b)?;
    let ghost body_tab = tab@;
    tab.drop_scope();
    proof { old(tab).lemma_view(); }
    let ghost code_b1 = code@;
    match body_end {
        Some(end) => seal(code, end, Terminator::Jump(header_l)),
        None => {},
    }
    let exit = open_block(code);
    seal(code, header, Terminator::Branch(Operand::Temp(c), body_l, exit.label));
    proof {
        assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, cur.label, Some(exit)) implies
            stmt_sim(p, s, old(tab)@, tab@, cur.label, cur.instrs@.len() as int, pos(Some(exit))) by {
            let lo = old(code)@.len() as int;
            reveal(fills);
            assert(owns(lo, code@.len() as int, cur.label, Some(exit), cur.label as int));
            assert(owns(lo, code@.len() as int, cur.label, Some(exit), header_l as int));
            lemma_fills_sub(p, code@, lo, cur.label, Some(exit), code_b1, code_b0.len() as int, body_l, body_end);
            lemma_while_stmt_sim(p, *cond, *body, old(tab)@, *old(next), cur.label, cur.instrs@.len() as int,
                header_l, c, body_l, body_tab, pos(body_end), exit.label);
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
    Ghost(sc): Ghost<ast::Scope>,
    cur: OpenBlock,
) -> (res: Result<Option<OpenBlock>, CompileErr>)
    requires
        labels_ok(old(code)@),
        cur.label < old(code)@.len(),
        ast::wf_stms(stmts@, sc),
        old(tab)@.dom() == names(sc),
        tab_ok(old(tab)@, *old(next)),
        old(tab).depth() > 0,
    ensures
        res is Ok ==> scopes_kept(*old(tab), *final(tab)),
        res is Ok ==> labels_ok(final(code)@),
        res matches Ok(Some(ob)) ==> {
            &&& ob.label < final(code)@.len()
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
    let ghost l = cur.label;
    let ghost k0 = cur.instrs@.len() as int;
    if stmts.len() == 0 {
        proof {
            assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, l, Some(cur)) implies
                stms_sim(p, stmts@, old(tab)@, tab@, l, k0, pos(Some(cur))) by {
                lemma_stms_nil(p, stmts@, tab@, l, k0);
            }
        }
        return Ok(Some(cur));
    }
    let ghost s0 = stmts@[0];
    let rest = &stmts[1..stmts.len()];
    let r1 = compile_stmt(&stmts[0], tab, next, code, Ghost(sc), cur)?;
    let ghost code1 = code@;
    let ghost tab1 = tab@;
    match r1 {
        None => {
            proof {
                assert forall|p: Program| #[trigger] fills(p, code@, old(code)@.len() as int, l, None) implies
                    stms_sim(p, stmts@, old(tab)@, tab@, l, k0, None) by {
                    lemma_stms_cons_ret(p, stmts@, old(tab)@, tab1, tab@, l, k0);
                }
            }
            Ok(None)
        },
        Some(b) => {
            let ghost bl = b.label;
            let ghost bk = b.instrs@.len() as int;
            let r2 = compile_stmts(rest, tab, next, code, Ghost(s0.declare(sc)), b);
            proof {
                if r2 is Ok {
                    let r2v = r2->Ok_0;
                    let lo = old(code)@.len() as int;
                    assert forall|p: Program| #[trigger] fills(p, code@, lo, l, r2v) implies
                        stms_sim(p, stmts@, old(tab)@, tab@, l, k0, pos(r2v)) by {
                        // The rest's fill condition, then the first statement's: each is part of ours.
                        lemma_fills_sub(p, code@, lo, l, r2v, code@, code1.len() as int, bl, r2v);
                        lemma_fills_sub(p, code@, lo, l, r2v, code1, lo, l, Some(b));
                        lemma_stms_cons(p, stmts@, rest@, old(tab)@, tab1, tab@, l, k0, bl, bk, pos(r2v));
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
    let entry = open_block(&mut code);  // label 0
    let mut next: Reg = 0;
    let mut tab = NameMap::new();
    let ghost sc: ast::Scope = (Set::empty(), Set::empty());
    proof {
        assert(tab@.dom() =~= names(sc));
    }
    match compile_stmts(&p.stmts, &mut tab, &mut next, &mut code, Ghost(sc), entry)? {
        None => {
            let program = Program { blocks: code };
            proof {
                // The finished program fills the code exactly, so it simulates the source.
                reveal(fills);
                assert(fills(program, program.blocks@, 1, 0, None));
                lemma_program_sim(*p, program, tab@);
            }
            Ok(program)
        },
        // `p.wf()` includes `stms_return`, so the program always returns and no block is
        // left open.
        Some(_) => unreached(),
    }
}

} // verus!
