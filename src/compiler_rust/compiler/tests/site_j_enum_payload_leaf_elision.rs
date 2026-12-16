//! Site-J entry-copy elision for `match` payload bindings (todo 1468,
//! `release_stage2_per_call_rss_slope_2026-12-14`).
//!
//! `struct_param_is_read_only_leaf` admitted `match p.kind:` variant tests
//! but not the payload binding `case V(x):`, which lowers to
//! `rt_enum_payload`. Every such helper deep-copied its value-struct argument
//! on entry (`interp_copyout_param_eligible`: 9 `rt_alloc` sites per call) on
//! the no-free Stage 2 runtime. The copy is unobservable there: `AggregateCopy`
//! deep-copies only declared value-struct fields, so the enum word, and every
//! payload read through it, is the same shared pointer with or without it.
//!
//! The negatives keep every reason the copy exists:
//! * the param itself returned (escape);
//! * user code run mid-body that writes the caller's original (a global
//!   element owner), so the callee's later read must see the entry snapshot;
//! * a `mut` sibling aliasing the same caller storage (`addret(b, b)` shape);
//! * a closure capturing the param.
//!
//! SABOTAGE CHECK: removing `rt_enum_payload` from the `leaf_expr_ok`
//! builtin list fails `payload_binding_leaves_elide_entry_copy`; admitting a
//! bare `Local(param)` there, or user calls, fails
//! `escaping_aliased_or_calling_bodies_keep_entry_copy` and the parity test.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::MirInst;
use simple_compiler::{hir, interpreter};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Inner:
    v: i64

enum TyKind:
    Ref(Inner, bool)
    Named(text)
    Unit

struct Ty:
    tag: i64
    kind: TyKind

struct Param:
    name: text
    is_mut: bool
    ty: Ty

enum EKind:
    Wrap(Inner)
    Pair(Inner, i64)
    Lit(i64)
    Empty

struct Node:
    n: i64
    kind: EKind

var G: [Node] = [Node(n: 10, kind: EKind.Lit(5))]

fn param_eligible(p: Param) -> bool:
    if p.name == "self":
        return false
    match p.ty.kind:
        case TyKind.Ref(_, m): m
        case _: p.is_mut

fn wrap_value(e: Node) -> i64:
    match e.kind:
        case EKind.Wrap(x): x.v
        case EKind.Pair(x, k): x.v + k
        case EKind.Lit(k): k
        case _: -1

fn wrapped_or(e: Node, d: Inner) -> Inner:
    match e.kind:
        case EKind.Wrap(x): x
        case _: d

fn returns_node(e: Node) -> Node:
    match e.kind:
        case EKind.Lit(_): e
        case _: e

fn bump_g():
    G[0].n = G[0].n + 100

fn payload_then_call(e: Node) -> i64:
    match e.kind:
        case EKind.Lit(k):
            bump_g()
            k + e.n
        case _: e.n

fn addret_s(mut a: Node, b: Node) -> i64:
    a.n = a.n + 1
    match b.kind:
        case EKind.Lit(k): b.n + k
        case _: b.n

fn in_closure(e: Node) -> i64:
    val f = \: wrap_value(e)
    f()

var STASH: [Node] = []

fn stash_after_bind(e: Node) -> i64:
    match e.kind:
        case EKind.Lit(k):
            STASH.push(e)
            k
        case _: 0
"#;

const MAIN: &str = r#"
fn lend_case() -> i64:
    var r = Inner(v: 0)
    if true:
        val l = Node(n: 1, kind: EKind.Wrap(Inner(v: 7)))
        r = wrapped_or(l, Inner(v: 9))
    val junk = Node(n: 5, kind: EKind.Lit(3))
    r.v + junk.n

fn main() -> i64:
    val p1 = Param(name: "x", is_mut: false, ty: Ty(tag: 1, kind: TyKind.Ref(Inner(v: 1), true)))
    val p2 = Param(name: "x", is_mut: true, ty: Ty(tag: 2, kind: TyKind.Unit))
    val p3 = Param(name: "self", is_mut: true, ty: Ty(tag: 3, kind: TyKind.Ref(Inner(v: 1), true)))
    val p4 = Param(name: "y", is_mut: false, ty: Ty(tag: 4, kind: TyKind.Named("t")))
    if not param_eligible(p1):
        return 1
    if not param_eligible(p2):
        return 2
    if param_eligible(p3):
        return 3
    if param_eligible(p4):
        return 4
    if wrap_value(Node(n: 0, kind: EKind.Wrap(Inner(v: 7)))) != 7:
        return 5
    if wrap_value(Node(n: 0, kind: EKind.Pair(Inner(v: 7), 30))) != 37:
        return 6
    if wrap_value(Node(n: 0, kind: EKind.Lit(4))) != 4:
        return 7
    if wrap_value(Node(n: 0, kind: EKind.Empty)) != -1:
        return 8
    val w = Node(n: 0, kind: EKind.Wrap(Inner(v: 11)))
    if wrapped_or(w, Inner(v: 9)).v != 11:
        return 9
    if wrapped_or(Node(n: 0, kind: EKind.Empty), Inner(v: 9)).v != 9:
        return 10
    var rn = Node(n: 3, kind: EKind.Lit(1))
    val back = returns_node(rn)
    rn.n = 99
    if back.n != 3:
        return 11
    var c = Node(n: 100, kind: EKind.Lit(200))
    if addret_s(c, c) != 300:
        return 14
    if c.n != 101:
        return 15
    if in_closure(Node(n: 0, kind: EKind.Lit(42))) != 42:
        return 16
    if lend_case() != 12:
        return 17
    0

# The callee's own write to the caller's global owner must not reach its
# param: 5 + 10, not 5 + 110. Static JIT only: the seed tree interpreter
# answers 115 here (it aliases the global element), with or without this
# change, so it is not a value-semantics reference for this row.
fn main_global_owner() -> i64:
    if payload_then_call(G[0]) != 15:
        return 12
    if G[0].n != 110:
        return 13
    0
"#;

fn source() -> String {
    format!("{DEFS}\n{MAIN}")
}

fn count_in(func_name: &str, pred: &dyn Fn(&MirInst) -> bool) -> usize {
    let hir = parse_and_lower(&source());
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| pred(i))
        .count()
}

/// An `AggregateCopy` of `ty`. The entry copy of a `Node`/`Param` parameter is
/// told apart from the site-G copy a `case V(x):` binding makes of an
/// `Inner` payload (that one is not site J and is not changed here).
fn copy_of(ty: &str) -> impl Fn(&MirInst) -> bool + '_ {
    move |i| matches!(i, MirInst::AggregateCopy { type_name: Some(n), .. } if n == ty)
}

#[test]
fn payload_binding_leaves_elide_entry_copy() {
    assert_eq!(count_in("param_eligible", &copy_of("Param")), 0, "param_eligible must elide its entry copy");
    for f in ["wrap_value", "wrapped_or"] {
        assert_eq!(count_in(f, &copy_of("Node")), 0, "{f} must elide the entry copy of `e`");
    }
    // `d` is returned bare, so it keeps its copy (one `Inner` copy at
    // least; the `case Wrap(x): x` binding may add its own site-G copy).
    assert!(count_in("wrapped_or", &copy_of("Inner")) >= 1, "wrapped_or must still copy `d`");
    // What `wrap_value` still copies is only the `case Wrap(x):` binding of
    // the `Inner` payload (site G), never the `Node` parameter.
    assert_eq!(
        count_in("wrap_value", &is_any_copy),
        count_in("wrap_value", &copy_of("Inner")),
        "wrap_value may copy only `Inner` payload bindings"
    );
}

fn is_any_copy(i: &MirInst) -> bool {
    matches!(i, MirInst::AggregateCopy { .. })
}

fn is_free(i: &MirInst) -> bool {
    matches!(i, MirInst::Call { target, .. } if target.name() == "rt_free")
}

#[test]
fn literal_lent_to_elided_leaf_is_still_released() {
    // `l` is lent to `wrapped_or`, whose `e` is now a leaf borrow; the
    // caller still frees the literal, and `r` (the shared `Inner` payload,
    // never in `literal_inner_fields`) stays readable: row 17 of `main`.
    assert!(count_in("lend_case", &is_free) >= 1, "lend_case must still release its literal");
}

#[test]
fn escaping_aliased_or_calling_bodies_keep_entry_copy() {
    for f in ["returns_node", "payload_then_call", "addret_s", "in_closure", "stash_after_bind"] {
        assert!(
            count_in(f, &copy_of("Node")) >= 1,
            "{f} must keep its entry copy: the param escapes, user code runs mid-body, or a `mut` sibling aliases it"
        );
    }
}

fn run_interpreter() -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{}\nmain = main()\n", source());
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit(entry: &str) -> i64 {
    let ast = Parser::new(&source()).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = simple_compiler::mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void(entry).expect("entry must execute") }
}

#[test]
fn value_semantics_match_between_interpreter_and_static_jit() {
    let interpreted = run_interpreter();
    let jit = run_jit("main");
    assert_eq!(interpreted, 0, "interpreter failed at row {interpreted}");
    assert_eq!(jit, 0, "static Cranelift JIT failed at row {jit}");
}

#[test]
fn callee_write_to_global_owner_does_not_reach_param_in_static_jit() {
    let jit = run_jit("main_global_owner");
    assert_eq!(jit, 0, "static Cranelift JIT failed at row {jit}");
}
