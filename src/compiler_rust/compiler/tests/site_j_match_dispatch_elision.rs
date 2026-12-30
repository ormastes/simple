//! Site-J escape-aware entry-copy elision for acyclic `match`-dispatch
//! functions (`me eval_expr`, `me exec_stmt`) and non-value-struct word
//! prefixes (todo 1468).

mod common;

use common::parse_and_lower;
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{lower_to_mir, MirInst};
use simple_compiler::{hir, interpreter};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct Inner:
    v: i64

enum ExprKind:
    Lit(i64)
    Add(Expr, Expr)

    fn is_lit() -> bool:
        match self:
            case ExprKind.Lit(_): true
            case _: false

struct Expr:
    tag: i64
    kind: ExprKind

enum StmtKind:
    AddVal(Expr)
    Bump(i64)

struct Stmt:
    tag: i64
    kind: StmtKind

struct Node:
    n: i64
    name: text
    inner: Inner
    kind: ExprKind

var G: [Node] = [Node(n: 10, name: "ok", inner: Inner(v: 5), kind: ExprKind.Lit(7))]

fn bump_g():
    G[0].n = G[0].n + 100

class Eval:
    steps: i64
    acc: i64

    me eval_expr(e: Expr) -> i64:
        match e.kind:
            case ExprKind.Lit(k):
                self.steps = self.steps + 1
                k
            case ExprKind.Add(l, r):
                self.steps = self.steps + 1
                self.eval_expr(l) + self.eval_expr(r)

    me exec_stmt(s: Stmt):
        match s.kind:
            case StmtKind.AddVal(e):
                val v = self.eval_expr(e)
                self.acc = self.acc + v
            case StmtKind.Bump(k):
                self.acc = self.acc + k

    me record_tag(tag: i64, bonus: i64) -> i64:
        self.steps = self.steps + 1
        self.acc = self.acc + tag + bonus
        self.acc

    me predispatch_and_let_match(e: Expr, bad: bool) -> i64:
        if bad:
            self.steps = self.steps + 100
            return -1
        if expr_tag_positive(e) and e.kind.is_lit():
            match e.kind:
                case ExprKind.Lit(k):
                    if k == 999:
                        self.steps = self.steps + 1
                        return 999
                case _:
                    pass
        val out = match e.kind:
            case ExprKind.Lit(k):
                self.steps = self.steps + 1
                k
            case ExprKind.Add(l, r):
                self.steps = self.steps + 1
                self.eval_expr(l) + self.eval_expr(r)
        out + 1

    me call_with_scalar_fields(e: Expr) -> i64:
        val bonus = if expr_tag_positive(e): 5 else: 0
        self.record_tag(e.tag, bonus)

    me eval_binop_expr(op_code: i64, left: ExprKind, right: ExprKind, left_expr: Expr, right_expr: Expr) -> i64:
        var left_unsigned = false
        var right_unsigned = false
        if left_expr.tag > 0 or right_expr.tag > 0:
            val both_lit = left.is_lit() and right.is_lit()
            if left_expr.tag > 0 and both_lit:
                left_unsigned = expr_is_unsigned(left_expr)
            if right_expr.tag > 0 and both_lit:
                right_unsigned = expr_is_unsigned(right_expr)
        val bonus = if left_unsigned or right_unsigned: 10 else: 0
        self.record_tag(op_code, bonus)

fn expr_tag_positive(e: Expr) -> bool:
    e.tag > 0

fn expr_is_unsigned(e: Expr) -> bool:
    e.tag == 2

fn read_prefix_then_mutate(e: Node, mut other: Node) -> i64:
    val tag = e.n
    val name = e.name
    other.n = 999
    tag + name.len()

# --- Negative cases: must KEEP entry copy ---

fn match_then_mutate_then_read_field(e: Node) -> i64:
    match e.kind:
        case ExprKind.Lit(k):
            bump_g()
            k + e.n
        case _:
            e.n

fn if_side_effect_then_read_field(e: Node, flag: bool) -> i64:
    if flag:
        bump_g()
    e.n

fn prefix_struct_field_then_mutate(e: Node, mut other: Node) -> i64:
    val sub = e.inner
    other.inner.v = 999
    sub.v

fn loop_read_and_mutate(e: Node) -> i64:
    var i = 0
    var acc = 0
    while i < 2:
        acc = acc + e.n
        bump_g()
        i = i + 1
    acc

fn mutate_before_match(mut a: Node, b: Node) -> i64:
    a.n = 999
    match b.kind:
        case ExprKind.Lit(_):
            b.n
        case _:
            b.n

fn inc_mut_scalar(mut x: i64):
    x = x + 1

fn mut_writeback_field_keeps_copy(e: Node) -> i64:
    inc_mut_scalar(e.n)
    1

fn impure_arg_before_field_keeps_copy(e: Node) -> i64:
    bump_g_ret(bump_g_val(), e.n)

fn bump_g_val() -> i64:
    G[0].n = G[0].n + 100
    1

fn bump_g_ret(a: i64, b: i64) -> i64:
    a + b

fn main() -> i64:
    var ev = Eval(steps: 0, acc: 0)
    val leaf1 = Expr(tag: 1, kind: ExprKind.Lit(10))
    val leaf2 = Expr(tag: 2, kind: ExprKind.Lit(32))
    val sum = Expr(tag: 3, kind: ExprKind.Add(leaf1, leaf2))
    if ev.eval_expr(sum) != 42:
        return 1
    if ev.steps != 3:
        return 2
    ev.exec_stmt(Stmt(tag: 1, kind: StmtKind.AddVal(sum)))
    ev.exec_stmt(Stmt(tag: 2, kind: StmtKind.Bump(8)))
    if ev.acc != 50:
        return 3

    var n1 = Node(n: 10, name: "abc", inner: Inner(v: 17), kind: ExprKind.Lit(1))
    if read_prefix_then_mutate(n1, n1) != 13:
        return 4
    if n1.n != 999:
        return 5

    var n2 = Node(n: 20, name: "x", inner: Inner(v: 55), kind: ExprKind.Lit(2))
    if prefix_struct_field_then_mutate(n2, n2) != 55:
        return 6
    if n2.inner.v != 999:
        return 7

    var n3 = Node(n: 30, name: "y", inner: Inner(v: 1), kind: ExprKind.Lit(3))
    if mutate_before_match(n3, n3) != 30:
        return 8
    if n3.n != 999:
        return 9

    if ev.predispatch_and_let_match(leaf1, true) != -1:
        return 20
    if ev.predispatch_and_let_match(sum, false) != 43:
        return 21
    if ev.call_with_scalar_fields(leaf2) != 57:
        return 22
    val uleaf = Expr(tag: 2, kind: ExprKind.Lit(4))
    if ev.eval_binop_expr(7, leaf1.kind, uleaf.kind, leaf1, uleaf) != 74:
        return 25

    var n4 = Node(n: 40, name: "z", inner: Inner(v: 2), kind: ExprKind.Lit(4))
    if mut_writeback_field_keeps_copy(n4) != 1:
        return 23
    if n4.n != 40:
        return 24
    0

fn main_global_owner() -> i64:
    G[0].n = 10
    if match_then_mutate_then_read_field(G[0]) != 17:
        return 10
    G[0].n = 10
    if if_side_effect_then_read_field(G[0], true) != 10:
        return 11
    G[0].n = 10
    if loop_read_and_mutate(G[0]) != 20:
        return 12
    G[0].n = 10
    if impure_arg_before_field_keeps_copy(G[0]) != 11:
        return 13
    0
"#;

fn count_copy_of(func_name: &str, ty: &str) -> usize {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir).expect("MIR lowering failed");
    let funcs: Vec<_> = mir
        .functions
        .iter()
        .filter(|f| f.name == func_name || f.name.ends_with(&format!(".{func_name}")))
        .collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}, got {}", funcs.len());
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::AggregateCopy { type_name: Some(n), .. } if n == ty))
        .count()
}

fn count_entry_copy_of(func_name: &str, ty: &str) -> usize {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir).expect("MIR lowering failed");
    let funcs: Vec<_> = mir
        .functions
        .iter()
        .filter(|f| f.name == func_name || f.name.ends_with(&format!(".{func_name}")))
        .collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}, got {}", funcs.len());
    funcs[0]
        .blocks
        .first()
        .into_iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::AggregateCopy { type_name: Some(n), .. } if n == ty))
        .count()
}

#[test]
fn match_dispatch_and_non_value_prefix_elide_entry_copy() {
    // Entry block (site J) must emit zero `AggregateCopy` for the dispatched
    // parameter; any `AggregateCopy` in `Add(l, r)` / `AddVal(e)` arm blocks
    // is the separate site-G payload binding copy (not site J).
    assert_eq!(
        count_entry_copy_of("eval_expr", "Expr"),
        0,
        "Eval.eval_expr must elide site-J entry copy of `e: Expr`"
    );
    assert_eq!(
        count_copy_of("exec_stmt", "Stmt"),
        0,
        "Eval.exec_stmt must elide site-J entry copy of `s: Stmt`"
    );
    assert_eq!(
        count_copy_of("read_prefix_then_mutate", "Node"),
        0,
        "read_prefix_then_mutate must elide site-J entry copy of `e: Node`"
    );
    assert_eq!(
        count_entry_copy_of("predispatch_and_let_match", "Expr"),
        0,
        "Eval.predispatch_and_let_match must elide site-J entry copy across store-free helpers, enum self methods, returning guards, and Let match bindings"
    );
    assert_eq!(
        count_copy_of("call_with_scalar_fields", "Expr"),
        0,
        "Eval.call_with_scalar_fields must elide site-J entry copy when scalar fields are read before entering mutating callee"
    );
    assert_eq!(
        count_copy_of("eval_binop_expr", "Expr"),
        0,
        "Eval.eval_binop_expr must elide both `left_expr` and `right_expr` site-J entry copies (2 -> 0)"
    );
}

#[test]
fn side_effect_before_read_struct_prefix_loop_and_alias_keep_entry_copy() {
    for f in [
        "match_then_mutate_then_read_field",
        "if_side_effect_then_read_field",
        "prefix_struct_field_then_mutate",
        "loop_read_and_mutate",
        "mutate_before_match",
        "mut_writeback_field_keeps_copy",
        "impure_arg_before_field_keeps_copy",
    ] {
        assert!(
            count_entry_copy_of(f, "Node") >= 1,
            "{f} must keep its site-J entry copy of `Node`"
        );
    }
}

fn run_interpreter() -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let src = format!("{SOURCE}\nmain = main()\n");
    let module = Parser::new(&src).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit(entry: &str) -> i64 {
    let ast = Parser::new(SOURCE).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void(entry).expect("entry must execute") }
}

#[test]
fn parity_between_interpreter_and_static_jit() {
    let interpreted = run_interpreter();
    let jit = run_jit("main");
    assert_eq!(interpreted, 0, "interpreter failed at row {interpreted}");
    assert_eq!(jit, 0, "static Cranelift JIT failed at row {jit}");
    let g = run_jit("main_global_owner");
    assert_eq!(g, 0, "static Cranelift JIT global-owner failed at row {g}");
}
