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
fn compile_expr(
    e: &ast::Expr,
    tab: &NameMap<Reg>,
    next: Reg,
    out: &mut Vec<Instr>,
    Ghost(env): Ghost<Map<Name, i64>>,
) -> (res: Result<(Reg, Reg), CompileErr>)
    decreases e,
{
    match e {
        ast::Expr::Const(n) => {
            if next == Reg::MAX {
                return Err(CompileErr::TooManyRegs);
            }
            let i = Instr::Move { dst: next, src: Operand::Imm(*n) };
            out.push(i);
            Ok((next, next + 1))
        },
        ast::Expr::Var(x) => 
            match tab.get(*x) {
                Some(r) => Ok((r, next)),
                None => Err(CompileErr::Unbound(*x)),
        },
        ast::Expr::Binop(a, op, b) => {
            let (da, n1) = compile_expr(a, tab, next, out, Ghost(env))?;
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
            
            out.push(i);
            Ok((n2, n2 + 1))
        },
    }
}

/// The simulation relation for this pass: every bound name's register holds its source value.
spec fn env_agree(tab: Map<Name, Reg>, env: Map<Name, i64>, regs: Map<Reg, i64>) -> bool {
    &&& tab.dom() =~= env.dom()
    &&& forall|x: Name| #[trigger]
        tab.contains_key(x) ==> {
            &&& regs.contains_key(tab.get(x).unwrap_or(0))
            &&& regs.get(tab.get(x).unwrap_or(0)).unwrap_or(0) == env.get(x).unwrap_or(0)
        }
}

/// The basic block being filled: the label of its reserved slot in `code`, and its
/// instructions so far. It becomes a real block when `seal` gives it a terminator.
pub struct OpenBlock {
    pub label: Label,
    pub instrs: Vec<Instr>,
}

/// The registers guaranteed defined on entry to a block opened with `tab` in scope: the
/// entry set it gets in the `ins` certificate for `Program::wf_with`.
spec fn scope_regs(tab: Map<Name, Reg>) -> Set<Reg> {
    tab.values()
}

/// Reserves the next label for a block that `seal` fills in later. Labels are indices into
/// `code`, so a branch can name its targets before their code exists. `ins` gets the new
/// block's entry set at the same time, so it always has one entry per block.
// `ins` is only written in a `proof` block, which plain `cargo build` erases.
#[cfg_attr(not(verus_only), allow(unused_variables))]
fn open_block(
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    Ghost(entry): Ghost<Set<Reg>>,
) -> (ob: OpenBlock)
    ensures ob.label == old(code)@.len(),
            old(code)@.len() == final(code)@.len() - 1,
            forall |l: Label| l < old(code)@.len() ==> old(code)@[l as int] == final(code)@[l as int],
            final(ins)@ == old(ins)@.push(entry),
{
    let label = code.len();
    code.push(BasicBlock { instrs: Vec::new(), term: Terminator::Ret(Operand::Imm(0)) });
    proof {
        ins@ = ins@.push(entry);
    }
    OpenBlock { label, instrs: Vec::new() }
}

/// Ends `b` with `term`, filling its reserved slot.
fn seal(code: &mut Vec<BasicBlock>, b: OpenBlock, term: Terminator) 
    requires b.label < old(code)@.len()
    ensures forall|l: Label| l < final(code)@.len() && l != b.label ==> old(code)@[l as int] == final(code)@[l as int],

{
    code.set(b.label, BasicBlock { instrs: b.instrs, term });
}

/// Appends the code for `s`, starting in `cur`. Returns the block control falls through to
/// afterwards, or `None` if `s` always returns. `tab` is restored at the end of every inner
/// scope (block, branch, loop body), so it only ever holds the names in scope.
#[verifier::external_body]
fn compile_stmt(
    s: &ast::Statement,
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    cur: OpenBlock,
) -> Result<Option<OpenBlock>, CompileErr> {
    use ast::Statement;
    let mut cur = cur;
    match s {
        // The rhs is compiled before the name is bound, so it can't see itself.
        Statement::Decl(decl) => {
            let (d, n) = compile_expr(&decl.rhs, tab, *next, &mut cur.instrs, Ghost(Map::empty()))?;
            // If the rhs is a variable, `d` is that variable's register: copy it into a
            // fresh one so the new name doesn't alias it (assignment would clobber both).
            let (r, n) = if d < *next {
                if n == Reg::MAX {
                    return Err(CompileErr::TooManyRegs);
                }
                cur.instrs.push(Instr::Move { dst: n, src: Operand::Temp(d) });
                (n, n + 1)
            } else {
                (d, n)
            };
            tab.insert(decl.name, r);
            *next = n;
            Ok(Some(cur))
        },
        Statement::Assign(x, e) => {
            let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs, Ghost(Map::empty()))?;
            let dst = tab.get(*x).ok_or(CompileErr::Unbound(*x))?;
            cur.instrs.push(Instr::Move { dst, src: Operand::Temp(d) });
            *next = n;
            Ok(Some(cur))
        },
        Statement::Return(e) => {
            let (d, n) = compile_expr(e, tab, *next, &mut cur.instrs, Ghost(Map::empty()))?;
            *next = n;
            seal(code, cur, Terminator::Ret(Operand::Temp(d)));
            Ok(None)
        },
        // A `{}` block is only a scope: it doesn't start a new basic block.
        Statement::Block(body) => compile_stmts(body, &mut tab.clone(), next, code, ins, cur),
        // cur:  ...; branch c, then, else     (no `else`: branch c, then, join)
        // then: ...; jump join
        // else: ...; jump join
        // join: (the open block after the `if`; omitted when both arms return)
        Statement::If(cond, then, els) => {
            let (c, n) = compile_expr(cond, tab, *next, &mut cur.instrs, Ghost(Map::empty()))?;
            *next = n;
            let then_b = open_block(code, ins, Ghost(scope_regs(tab@)));
            let then_l = then_b.label;
            let then_end = compile_stmt(then, &mut tab.clone(), next, code, ins, then_b)?;
            match els {
                None => {
                    let join = open_block(code, ins, Ghost(scope_regs(tab@)));
                    seal(code, cur, Terminator::Branch(Operand::Temp(c), then_l, join.label));
                    if let Some(t) = then_end {
                        seal(code, t, Terminator::Jump(join.label));
                    }
                    Ok(Some(join))
                },
                Some(els) => {
                    let else_b = open_block(code, ins, Ghost(scope_regs(tab@)));
                    let else_l = else_b.label;
                    let else_end = compile_stmt(els, &mut tab.clone(), next, code, ins, else_b)?;
                    seal(code, cur, Terminator::Branch(Operand::Temp(c), then_l, else_l));
                    if then_end.is_none() && else_end.is_none() {
                        return Ok(None);
                    }
                    let join = open_block(code, ins, Ghost(scope_regs(tab@)));
                    if let Some(t) = then_end {
                        seal(code, t, Terminator::Jump(join.label));
                    }
                    if let Some(e) = else_end {
                        seal(code, e, Terminator::Jump(join.label));
                    }
                    Ok(Some(join))
                },
            }
        },
        // cur:    ...; jump header
        // header: cond; branch c, body, exit   (its own block: it reruns every iteration)
        // body:   ...; jump header
        // exit:   (the open block after the loop; a loop never counts as returning)
        Statement::While(cond, body) => {
            let mut header = open_block(code, ins, Ghost(scope_regs(tab@)));
            let header_l = header.label;
            seal(code, cur, Terminator::Jump(header_l));
            let (c, n) = compile_expr(cond, tab, *next, &mut header.instrs, Ghost(Map::empty()))?;
            *next = n;
            let body_b = open_block(code, ins, Ghost(scope_regs(tab@)));
            let body_l = body_b.label;
            if let Some(end) = compile_stmt(body, &mut tab.clone(), next, code, ins, body_b)? {
                seal(code, end, Terminator::Jump(header_l));
            }
            let exit = open_block(code, ins, Ghost(scope_regs(tab@)));
            seal(code, header, Terminator::Branch(Operand::Temp(c), body_l, exit.label));
            Ok(Some(exit))
        },
    }
}

/// Compiles `stmts` in order, starting in `cur`. Returns the block left open, or `None` if
/// the sequence always returns.
#[verifier::external_body]
fn compile_stmts(
    stmts: &[ast::Statement],
    tab: &mut NameMap<Reg>,
    next: &mut Reg,
    code: &mut Vec<BasicBlock>,
    ins: &mut Ghost<Seq<Set<Reg>>>,
    cur: OpenBlock,
) -> Result<Option<OpenBlock>, CompileErr> 

{
    let mut cur = cur;
    let mut i = 0;
    while i < stmts.len() 
    {
        match compile_stmt(&stmts[i], tab, next, code, ins, cur)? {
            Some(b) => cur = b,
            // wf programs have nothing after a statement that always returns.
            None => return Ok(None),
        }
        i += 1;
    }
    Ok(Some(cur))
}

//#[verifier::external_body]
/// Compiles the program into a CFG whose entry is block 0. No spec yet.
pub fn compile(p: &ast::Program) -> (res: Result<Program, CompileErr> )
    requires p.wf()
    ensures res matches Ok(program) ==> {
            &&& program.wf()
            // Same behavior: each returns `v` iff the other does, so one diverges iff the other does.
            //&&& forall|v: i64| p.returns(v) ==> program.returns(v)
    } 
{
    let mut code = Vec::new();
    // The certificate for `program.wf()`: `ins@[l]` is block `l`'s entry set.
    let mut ins: Ghost<Seq<Set<Reg>>> = Ghost(Seq::empty());
    let entry = open_block(&mut code, &mut ins, Ghost(Set::empty()));  // label 0
    let mut next: Reg = 0;
    match compile_stmts(&p.stmts, &mut NameMap::new(), &mut next, &mut code, &mut ins, entry)? {
        None => Ok(Program { blocks: code }),
        // wf programs return on every path, so control never falls off the end.
        Some(_) => Err(CompileErr::FallsOffEnd),
    }
}

} // verus!
