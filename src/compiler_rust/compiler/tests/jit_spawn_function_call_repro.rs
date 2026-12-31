//! Regression tests for `spawn` in JIT mode.
//!
//! Bug: doc/08_tracking/bug/db/seed_jit_spawn_function_call_illegal_instruction_2026-12-31.sdn
//!
//! `lower_actor_spawn_expr` previously lowered the spawn expression in the
//! caller's block and left `body_block` empty with `Terminator::Unreachable`.
//! Cranelift compiled the outlined actor body to a trap (`ud2` / `udf`), so
//! the spawned actor thread died with SIGILL (rc 132).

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
fn jit_spawn_val_binding_function_call_does_not_sigill() {
    let source = r#"
var G = 0
fn gset(x: i64) -> i64:
    G = x
    x
fn main():
    val b = spawn gset(1)
    print "out"
"#;
    let rc = compile_and_run_jit(source);
    assert_eq!(rc, 0);
    // Give the background actor thread time to run its body so an empty
    // Unreachable trap block reliably fires if unfixed.
    std::thread::sleep(std::time::Duration::from_millis(50));
}

#[test]
fn jit_spawn_join_runs_body_and_updates_global() {
    let source = r#"
var G = 0
fn gset(x: i64) -> i64:
    G = x
    x
fn main() -> i64:
    val b = spawn gset(42)
    val ok = join(b)
    if ok == 0:
        return 1
    if G != 42:
        return 2
    0
"#;
    assert_eq!(compile_and_run_jit(source), 0);
}

#[test]
fn jit_spawn_statement_and_multiple_spawns_with_parent_params() {
    let source = r#"
var A = 0
var B = 0
fn set_a():
    A = 11
fn set_b() -> i64:
    B = 22
    B
fn launch_from_param_fn(unused_p1: i64, unused_p2: i64) -> i64:
    spawn set_a()
    val h = spawn set_b()
    val ok = join(h)
    if ok == 0:
        return 1
    0
fn main() -> i64:
    val rc = launch_from_param_fn(7, 9)
    if rc != 0:
        return rc
    if B != 22:
        return 2
    0
"#;
    assert_eq!(compile_and_run_jit(source), 0);
    std::thread::sleep(std::time::Duration::from_millis(50));
}
