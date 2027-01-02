//! Regression tests for `send()` and `recv()` in seed JIT mode.
//!
//! Bug: doc/08_tracking/bug/db/seed_jit_actor_recv_wrong_value_2026-12-31.sdn
//!
//! Previously, HIR lowering did not recognize `send` and `recv` as actor
//! builtins, so `send(h, msg)` and `recv()` fell through as unresolved global
//! calls returning `-1` (`<value:0xffffffffffffffff>`). Additionally,
//! `rt_actor_send` only admitted inline values (`RuntimeTransferPacket`) and
//! dropped text/list/composite messages.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn compile_and_run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    let hir_module = lowerer.lower_module(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("JIT MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn jit_actor_send_recv_int_value() {
    let source = r#"
var GOT: i64 = 0
fn w():
    val m: i64 = recv()
    GOT = m
fn main() -> i64:
    val h = spawn w()
    val a = send(h, 5)
    val j = join(h)
    if j == 0:
        return 1
    if GOT != 5:
        return 2
    0
"#;
    assert_eq!(compile_and_run_jit(source), 0);
}

#[test]
fn jit_actor_send_recv_text_and_list_and_isolation() {
    let source = r#"
var OUT: text = ""
var LIST_SUM: i64 = 0
fn worker():
    val t: text = recv()
    OUT = t
    val xs: [i64] = recv()
    LIST_SUM = xs[0] * 100 + xs[1] * 10 + xs[2]
fn main() -> i64:
    val h = spawn worker()
    val msg = "hello"
    val s1 = send(h, msg)
    var xs = [1, 2, 3]
    val s2 = send(h, xs)
    xs[0] = 9
    xs.push(4)
    val j = join(h)
    if j == 0:
        return 1
    if OUT != "hello":
        return 2
    if LIST_SUM != 123:
        return 3
    0
"#;
    assert_eq!(compile_and_run_jit(source), 0);
}

#[test]
fn jit_actor_send_recv_float_bool_and_fifo_order() {
    let source = r#"
var FLAG: i64 = 0
var SUM: i64 = 0
fn w():
    val a: i64 = recv()
    val b: i64 = recv()
    val f: f64 = recv()
    val ok: bool = recv()
    SUM = a * 10 + b
    if f == 2.5 and ok:
        FLAG = 1
fn main() -> i64:
    val h = spawn w()
    val _1 = send(h, 4)
    val _2 = send(h, 2)
    val _3 = send(h, 2.5)
    val _4 = send(h, true)
    val j = join(h)
    if j == 0:
        return 1
    if SUM != 42:
        return 2
    if FLAG != 1:
        return 3
    0
"#;
    assert_eq!(compile_and_run_jit(source), 0);
}

#[test]
fn jit_user_defined_send_and_recv_not_hijacked() {
    let source = r#"
fn send(a: i64, b: i64) -> i64:
    a * 10 + b
fn recv() -> i64:
    7
fn main() -> i64:
    if send(3, 4) != 34:
        return 1
    if recv() != 7:
        return 2
    0
"#;
    assert_eq!(compile_and_run_jit(source), 0);
}
