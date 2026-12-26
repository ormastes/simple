//! Interpreter vs JIT execution parity for `for`-loop alias snapshots when a
//! second holder of the same instance mutates the iterated list or its struct
//! elements during iteration.
//!
//! Bug: doc/08_tracking/bug/compiled_for_loop_sees_write_through_second_holder_2026-12-26.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct P:
    x: i64
    inner: Inner

class H:
    ps: [P]
    xs: [i64]
    p: P
    n: i64

class C:
    h: H
    me touch_first():
        self.h.ps[0].x = 5

class D:
    c: C
    me touch_both():
        self.c.h.ps[0].x = 5
        self.c.h.ps[1].x = 6

var g_h: H = H(ps: [P(x: 1, inner: Inner(v: 1))], xs: [1, 2], p: P(x: 1, inner: Inner(v: 1)), n: 0)

fn mutate_global():
    g_h.ps[0].x = 8

# Form 1: write to the element through a second holder `other`
fn form1_elem_write(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[0].x = 7
        n = n * 10 + q.x
    n

# Form 2: write inside a method of a third object that holds `h`, two turns
fn form2_third_object_method(h: H, c: C) -> i64:
    var n = 0
    for q in h.ps:
        c.touch_first()
        n = n * 10 + q.x
    n

# Form 3: `for x in h.xs` over numbers, `other.xs[1] = 9`
fn form3_scalar_list(h: H, other: H) -> i64:
    var n = 0
    for x in h.xs:
        other.xs[1] = 9
        n = n * 10 + x
    n

# Prevention 1: turn 0 mutates a later struct element `other.ps[1].x`
fn prev_later_struct_elem(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[1].x = 7
        n = n * 10 + q.x
    n

# Prevention 2: two-hop holder `D -> C -> H` mutates both elements
fn prev_two_hop_holder(h: H, d: D) -> i64:
    var n = 0
    for q in h.ps:
        d.touch_both()
        n = n * 10 + q.x
    n

# Prevention 3: nested value-struct field written through second holder
fn prev_nested_value_struct(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[0].inner.v = 9
        n = n * 10 + q.inner.v
    n

# Prevention 4: local alias `val ps = h.ps` + `other.ps[0].x = 7`
fn prev_local_alias_ps(h: H, other: H) -> i64:
    val ps = h.ps
    var n = 0
    for q in ps:
        other.ps[0].x = 7
        n = n * 10 + q.x
    n

# Prevention 5: alias pops scalar array while iterating
fn prev_alias_pop(h: H, other: H) -> i64:
    var n = 0
    for x in h.xs:
        other.xs.pop()
        n = n * 10 + x
    n

# Prevention 6: alias replaces struct slot `other.ps[0] = P(...)`
fn prev_alias_replace_slot(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[0] = P(x: 9, inner: Inner(v: 9))
        n = n * 10 + q.x
    n

# Prevention 7: global holder mutated by 0-arg helper
fn prev_global_holder(h: H) -> i64:
    var n = 0
    for q in h.ps:
        mutate_global()
        n = n * 10 + q.x
    n

# Prevention 8: `val q = h.p` followed by alias write `other.p.x = 7`
fn prev_val_field_alias(h: H, other: H) -> i64:
    val q = h.p
    other.p.x = 7
    q.x

# Prevention 9: early return out of alias-snapshotted loop
fn prev_early_return(h: H, other: H) -> i64:
    for q in h.ps:
        other.ps[0].x = 7
        return q.x
    0

fn make_h(xs: [i64], ps: [P]) -> H:
    H(ps: ps, xs: xs, p: P(x: 1, inner: Inner(v: 1)), n: 0)

fn main() -> i64:
    val h1 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1))])
    if form1_elem_write(h1, h1) != 1: return 1
    if h1.ps[0].x != 7: return 11

    val h2 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1)), P(x: 1, inner: Inner(v: 1))])
    val c2 = C(h: h2)
    if form2_third_object_method(h2, c2) != 11: return 2
    if h2.ps[0].x != 5: return 12

    val h3 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1))])
    if form3_scalar_list(h3, h3) != 12: return 3
    if h3.xs[1] != 9: return 13

    val h4 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1)), P(x: 2, inner: Inner(v: 2))])
    if prev_later_struct_elem(h4, h4) != 12: return 4
    if h4.ps[1].x != 7: return 14

    val h5 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1)), P(x: 2, inner: Inner(v: 2))])
    val d5 = D(c: C(h: h5))
    if prev_two_hop_holder(h5, d5) != 12: return 5
    if h5.ps[0].x != 5: return 15
    if h5.ps[1].x != 6: return 16

    val h6 = make_h([1, 2], [P(x: 1, inner: Inner(v: 3))])
    if prev_nested_value_struct(h6, h6) != 3: return 6
    if h6.ps[0].inner.v != 9: return 17

    val h7 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1))])
    if prev_local_alias_ps(h7, h7) != 1: return 7

    val h8 = make_h([1, 2, 3], [P(x: 1, inner: Inner(v: 1))])
    if prev_alias_pop(h8, h8) != 123: return 8
    if h8.xs.len() != 0: return 18

    val h9 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1)), P(x: 2, inner: Inner(v: 2))])
    if prev_alias_replace_slot(h9, h9) != 12: return 9
    if h9.ps[0].x != 9: return 19

    g_h = make_h([1, 2], [P(x: 1, inner: Inner(v: 1))])
    if prev_global_holder(g_h) != 1: return 10
    if g_h.ps[0].x != 8: return 20

    val h11 = make_h([1, 2], [P(x: 1, inner: Inner(v: 1))])
    if prev_val_field_alias(h11, h11) != 1: return 21
    if h11.p.x != 7: return 22

    val h12 = make_h([1, 2], [P(x: 4, inner: Inner(v: 1))])
    if prev_early_return(h12, h12) != 4: return 23
    if h12.ps[0].x != 7: return 24

    return 0
"#;

fn run_interpreter() -> i32 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{SOURCE}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter")
}

fn run_jit() -> i64 {
    let ast = Parser::new(SOURCE).parse().expect("source must parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    let hir_module = lowerer.lower_module(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("JIT MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn for_loop_second_holder_alias_snapshot_matches_interpreter_on_jit() {
    let interpreted = run_interpreter();
    let jit_result = run_jit();
    assert_eq!(interpreted, 0, "interpreter control failed at case {interpreted}");
    assert_eq!(jit_result, 0, "JIT failed at case {jit_result} (interpreter: {interpreted})");
}
