//! Site-J entry-copy elision narrowing for read-only leaf value-struct
//! parameters (todo 1468, `release_stage2_per_call_rss_slope_2026-12-14`).
//!
//! `leaf_expr_ok` (`lowering_core.rs`) previously rejected read-only operations
//! that invoke zero user code and do not escape the parameter or any nested
//! value-struct field:
//! * nil-tag comparisons (`p.opt == nil`, `p.opt != nil`);
//! * bare enum-variant checks (`e.kind is EKind.Empty`, `e.kind == EKind.Empty`);
//! * pure `Option`/`Result`/`Enum` predicates (`is_some`, `is_none`, `is_ok`, `is_err`);
//! * pure runtime probes `rt_is_present`, `rt_string_eq` (`match p.name: case "ok":`),
//!   `rt_array_len`, `rt_value_is_array`;
//! * pure `Tuple`/`Array`/`StructInit`/`Dict` constructions and `Some`/`Ok`/`Err`/
//!   enum-variant constructors over non-escaping leaf expressions.
//!
//! Negatives preserve every soundness boundary: returning the parameter, wrapping
//! the bare parameter (`Some(e)`), calling user code mid-body, `mut` sibling
//! aliasing, and closure capture must keep the site-J entry copy.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::MirInst;
use simple_compiler::{hir, interpreter};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Span:
    start: i64
    end_pos: i64

enum EKind:
    Lit(i64)
    Empty

struct Node:
    n: i64
    kind: EKind

struct OptHolder:
    tag: i64
    name: text
    opt: i64?
    res: Result<i64, text>

var G: [Node] = [Node(n: 10, kind: EKind.Lit(5))]

fn nil_check(p: OptHolder) -> bool:
    p.opt == nil or p.opt != nil

fn opt_pred(p: OptHolder) -> i64:
    var acc = 0
    if p.opt.is_some():
        acc = acc + 1
    if p.opt.is_none():
        acc = acc + 2
    if p.res.is_ok():
        acc = acc + 4
    if p.res.is_err():
        acc = acc + 8
    acc

fn enum_is_check(e: Node) -> bool:
    e.kind is EKind.Empty or e.kind == EKind.Empty

fn str_match(p: OptHolder) -> i64:
    match p.name:
        case "ok": p.tag
        case _: 0

fn tuple_and_struct_out(e: Node) -> (i64, Span):
    (e.n, Span(start: e.n, end_pos: e.n + 1))

fn wrap_ctor_out(e: Node) -> Result<i64, text>:
    if e.n > 0:
        return Ok(e.n)
    Err("neg")

fn enum_ctor_out(e: Node) -> EKind:
    EKind.Lit(e.n + 1)

fn returns_node(e: Node) -> Node:
    e

fn wraps_node(e: Node) -> Node?:
    Some(e)

fn bump_g():
    G[0].n = G[0].n + 100

fn user_call_keeps_copy(e: Node) -> i64:
    bump_g()
    e.n

fn mut_sibling_keeps_copy(mut a: Node, b: Node) -> i64:
    a.n = a.n + 1
    if b.kind == EKind.Empty: b.n else: b.n + 10

fn closure_keeps_copy(e: Node) -> i64:
    val f = \: e.n
    f()
"#;

const MAIN: &str = r#"
fn main() -> i64:
    val h1 = OptHolder(tag: 7, name: "ok", opt: Some(3), res: Ok(9))
    val h2 = OptHolder(tag: 5, name: "no", opt: nil, res: Err("bad"))
    if not nil_check(h1):
        return 1
    if not nil_check(h2):
        return 2
    if opt_pred(h1) != 5:
        return 3
    if opt_pred(h2) != 10:
        return 4
    val e1 = Node(n: 12, kind: EKind.Empty)
    val e2 = Node(n: -2, kind: EKind.Lit(4))
    if not enum_is_check(e1):
        return 5
    if enum_is_check(e2):
        return 6
    if str_match(h1) != 7 or str_match(h2) != 0:
        return 7
    val (tn, ts) = tuple_and_struct_out(e1)
    if tn != 12 or ts.start != 12 or ts.end_pos != 13:
        return 8
    match wrap_ctor_out(e1):
        case Ok(v):
            if v != 12:
                return 9
        case Err(_):
            return 10
    match wrap_ctor_out(e2):
        case Ok(_):
            return 11
        case Err(msg):
            if msg != "neg":
                return 12
    match enum_ctor_out(e1):
        case EKind.Lit(v):
            if v != 13:
                return 13
        case _:
            return 14
    var rn = Node(n: 3, kind: EKind.Lit(1))
    val back = returns_node(rn)
    rn.n = 99
    if back.n != 3:
        return 15
    var c = Node(n: 100, kind: EKind.Empty)
    if mut_sibling_keeps_copy(c, c) != 100:
        return 16
    if c.n != 101:
        return 17
    if closure_keeps_copy(Node(n: 42, kind: EKind.Empty)) != 42:
        return 18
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

fn copy_of(ty: &str) -> impl Fn(&MirInst) -> bool + '_ {
    move |i| matches!(i, MirInst::AggregateCopy { type_name: Some(n), .. } if n == ty)
}

#[test]
fn narrowed_read_only_leaves_elide_entry_copy() {
    for f in ["nil_check", "opt_pred", "str_match"] {
        assert_eq!(count_in(f, &copy_of("OptHolder")), 0, "{f} must elide OptHolder entry copy");
    }
    for f in ["enum_is_check", "tuple_and_struct_out", "wrap_ctor_out", "enum_ctor_out"] {
        assert_eq!(count_in(f, &copy_of("Node")), 0, "{f} must elide Node entry copy");
    }
}

#[test]
fn escaping_or_aliasing_bodies_keep_entry_copy() {
    for f in [
        "returns_node",
        "wraps_node",
        "user_call_keeps_copy",
        "mut_sibling_keeps_copy",
        "closure_keeps_copy",
    ] {
        assert!(count_in(f, &copy_of("Node")) >= 1, "{f} must keep Node entry copy");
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
