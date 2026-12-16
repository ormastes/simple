//! Bug stored_array_copy_arg_passed_twice_to_storing_callee_2026-12-15:
//! one array passed twice to an in-module callee that stores both
//! parameters must give each stored field its own buffer on the compiled
//! lane. Expected values are the tree-walk interpreter's
//! (`SIMPLE_EXECUTION_MODE=interpreter`). Exercises native Cranelift without
//! interpreter fallback.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const PRELUDE: &str = r#"
struct P:
    a: [i64]
    b: [i64]

struct Q:
    a: [i64]
    n: i64

struct T3:
    a: [i64]
    b: [i64]
    c: [i64]

fn mk(a: [i64], b: [i64]) -> P:
    P(a: a, b: b)

fn mk3(a: [i64], b: [i64], c: [i64]) -> T3:
    T3(a: a, b: b, c: c)

fn keep_one(a: [i64], b: [i64]) -> Q:
    Q(a: a, n: b[0] + b.len())

fn keep(a: [i64]) -> Q:
    Q(a: a, n: 0)

fn ret_twice(v: [i64]) -> P:
    mk(v, v)

fn ret_local(v: [i64]) -> P:
    val w = mk(v, v)
    w

fn poke(p: P) -> i64:
    var q = p
    q.b[0] = 9
    q.a[0]

fn fresh_from(xs: [i64]) -> [i64]:
    var out: [i64] = []
    for x in xs:
        out.push(x + 1)
    out

fn addret(mut xs: [i64], ys: [i64]) -> i64:
    xs.push(9)
    xs.len() * 100 + ys.len()
"#;

fn run(main_body: &str) -> i64 {
    let source = format!("{PRELUDE}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn same_array_passed_twice_keeps_fields_distinct() {
    // interpreter: 1
    assert_eq!(run("    val v = [1, 2]\n    var w = mk(v, v)\n    w.b[0] = 9\n    w.a[0]\n"), 1);
}

#[test]
fn same_field_place_passed_twice_keeps_fields_distinct() {
    // interpreter: 11
    assert_eq!(
        run("    val q = keep([1, 2])\n    var w = mk(q.a, q.a)\n    w.b[0] = 9\n    w.a[0] * 10 + q.a[0]\n"),
        11
    );
}

#[test]
fn aliased_locals_passed_to_storing_callee_keep_fields_distinct() {
    // interpreter: 1
    assert_eq!(
        run("    val v = [1, 2]\n    val u = v\n    var w = mk(u, v)\n    w.b[0] = 9\n    w.a[0]\n"),
        1
    );
}

#[test]
fn three_arguments_keep_fields_distinct() {
    // interpreter: 11
    assert_eq!(
        run("    val v = [1, 2]\n    var t = mk3(v, v, v)\n    t.c[0] = 7\n    t.a[0] * 10 + t.b[0]\n"),
        11
    );
}

#[test]
fn callee_keeping_one_parameter_does_not_write_the_source() {
    // interpreter: 1
    assert_eq!(run("    val v = [1, 2]\n    var q = keep_one(v, v)\n    q.a[0] = 9\n    v[0]\n"), 1);
}

#[test]
fn written_result_of_a_storing_callee_does_not_write_the_source() {
    // interpreter: 1
    assert_eq!(run("    val v = [1, 2]\n    var q = keep(v)\n    q.a[0] = 9\n    v[0]\n"), 1);
}

#[test]
fn returned_result_of_a_twice_passed_parameter_keeps_fields_distinct() {
    // interpreter: 1
    assert_eq!(run("    var w = ret_twice([1, 2])\n    w.b[0] = 9\n    w.a[0]\n"), 1);
}

#[test]
fn writing_callee_called_with_one_buffer_twice_matches_interpreter() {
    // interpreter: 302 (verbatim from stored_array_values.rs)
    assert_eq!(run("    var b: [i64] = [1, 2]\n    val r = addret(b, b)\n    b.push(3)\n    r\n"), 302);
}

#[test]
fn returned_local_result_of_a_twice_passed_parameter_keeps_fields_distinct() {
    // interpreter: 1
    assert_eq!(run("    var w = ret_local([1, 2])\n    w.b[0] = 9\n    w.a[0]\n"), 1);
}

#[test]
fn nested_call_result_keeps_fields_distinct() {
    // interpreter: 1
    assert_eq!(run("    val v = [1, 2]\n    poke(mk(v, v))\n"), 1);
}

#[test]
fn iterated_argument_result_written_keeps_source() {
    // interpreter: 31 (out = [2, 3, 0]; v keeps 2 elements)
    assert_eq!(run("    val v = [1, 2]\n    var out = fresh_from(v)\n    out.push(0)\n    out[1] * 10 + v.len() - 1\n"), 31);
}
