//! Regression tests for W2-SEED-PARAM-UFCS-P2:
//! 1. seed_plain_list_param_write_reaches_caller_2026-12-25 (audit / safety pin)
//! 2. mut_number_parameter_not_written_back_2026-12-25
//! 3. ufcs_call_with_mut_reference_first_parameter_2026-12-25

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn try_run_jit(source: &str) -> Result<i64, String> {
    let ast = Parser::new(source).parse().map_err(|e| format!("parse: {e}"))?;
    let hir_module = hir::lower(&ast).map_err(|e| format!("hir: {e}"))?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| format!("mir: {e}"))?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("jit_new: {e}"))?;
    jit.compile_module(&mir_module).map_err(|e| format!("compile: {e}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("exec: {e}")) }
}

fn try_run_interp(source: &str) -> Result<i32, String> {
    let ast = Parser::new(source).parse().map_err(|e| format!("parse: {e}"))?;
    simple_compiler::interpreter::evaluate_module(&ast.items).map_err(|e| format!("interp: {e}"))
}

fn assert_both_ok(source: &str, expected: i64, label: &str) {
    let interp = try_run_interp(source).unwrap_or_else(|e| panic!("{label}: interp failed: {e}"));
    let jit = try_run_jit(source).unwrap_or_else(|e| panic!("{label}: JIT failed: {e}"));
    assert_eq!(interp as i64, expected, "{label}: interp mismatch");
    assert_eq!(jit, expected, "{label}: JIT mismatch");
}

// ============================================================================
// Bug 2: mut_number_parameter_not_written_back_2026-12-25
// ============================================================================

#[test]
fn b2_mut_i64_param_writes_back_to_var_and_list_element() {
    let src = r#"
fn set(n: mut i64):
    n = 7

fn main() -> i64:
    var v = 1
    set(v)
    if v != 7: return 1
    var xs = [10, 20, 30]
    set(xs[1])
    if xs[0] != 10: return 2
    if xs[1] != 7: return 3
    if xs[2] != 30: return 4
    0
"#;
    assert_both_ok(src, 0, "b2_var_and_list");
}

#[test]
fn b2_mut_scalar_param_writes_back_to_fields_globals_named_and_single_eval_index() {
    let src = r#"
struct Box:
    n: i64

struct Outer:
    inner: Box

var g = 1
var idx_calls = 0

fn next_idx() -> i64:
    idx_calls = idx_calls + 1
    idx_calls

fn set_i64(n: mut i64):
    n = 7

fn half_f64(x: mut f64):
    x = x / 2.0

fn flip_bool(b: mut bool):
    b = not b

fn add_bang(s: mut text):
    s = s + "!"

impl Box:
    fn set_other(n: mut i64):
        n = self.n + 5

fn main() -> i64:
    var b = Box(n: 1)
    set_i64(b.n)
    if b.n != 7: return 1

    var o = Outer(inner: Box(n: 2))
    set_i64(o.inner.n)
    if o.inner.n != 7: return 2

    var ps = [Box(n: 1), Box(n: 2)]
    set_i64(ps[1].n)
    if ps[1].n != 7: return 3
    if ps[0].n != 1: return 4

    set_i64(g)
    if g != 7: return 5

    var xs = [10, 20, 30]
    set_i64(xs[next_idx()])
    if idx_calls != 1: return 6
    if xs[1] != 7: return 7

    var nv = 1
    set_i64(n: nv)
    if nv != 7: return 8

    var nxs = [1, 2]
    set_i64(n: nxs[0])
    if nxs[0] != 7: return 9

    var f = 5.0
    half_f64(f)
    if f != 2.5: return 10
    var fs = [1.0, 5.0]
    half_f64(fs[1])
    if fs[1] != 2.5: return 11

    var fl = false
    flip_bool(fl)
    if not fl: return 12
    var fls = [false, true]
    flip_bool(fls[0])
    if not fls[0]: return 13

    var txt = "hi"
    add_bang(txt)
    if txt != "hi!": return 14
    var txts = ["a", "b"]
    add_bang(txts[1])
    if txts[1] != "b!": return 15

    var h = Box(n: 10)
    var mv = 0
    h.set_other(mv)
    if mv != 15: return 16
    var mxs = [0, 1]
    h.set_other(mxs[1])
    if mxs[1] != 15: return 17

    0
"#;
    assert_both_ok(src, 0, "b2_fields_globals_named_single_eval");
}

// ============================================================================
// Bug 3: ufcs_call_with_mut_reference_first_parameter_2026-12-25
// ============================================================================

#[test]
fn b3_ufcs_mut_ref_first_param_repro() {
    let src = r#"
fn inc(n: &mut i64):
    n = n + 1

fn main() -> i64:
    var n = 1
    n.inc()
    if n != 2: return 1
    var m = 1
    inc(m)
    if m != 2: return 2
    0
"#;
    assert_both_ok(src, 0, "b3_ufcs_repro");
}

#[test]
fn b3_ufcs_mut_ref_and_mut_cap_places_extra_args_and_builtins() {
    let src = r#"
struct Box:
    n: i64

struct Outer:
    inner: Box

var g = 10

fn inc(n: &mut i64):
    n = n + 1

fn add_ret(n: &mut i64, k: i64) -> i64:
    n = n + k
    n

fn inc_cap(n: mut i64):
    n = n + 1

fn half(x: &mut f64):
    x = x / 2.0

fn flip(b: &mut bool):
    b = not b

fn bang(s: &mut text):
    s = s + "!"

fn bump_box(b: &mut Box, k: i64):
    b.n = b.n + k

fn dbl(n: i64) -> i64:
    n * 2

fn main() -> i64:
    var n = 1
    n.inc()
    if n != 2: return 1
    val r = n.add_ret(5)
    if r != 7 or n != 7: return 2

    var c = 3
    c.inc_cap()
    if c != 4: return 3

    var xs = [10, 20, 30]
    xs[1].inc()
    if xs[1] != 21: return 4
    val r2 = xs[2].add_ret(4)
    if r2 != 34 or xs[2] != 34: return 5

    var b = Box(n: 5)
    b.n.inc()
    if b.n != 6: return 6
    b.bump_box(3)
    if b.n != 9: return 7

    var o = Outer(inner: Box(n: 1))
    o.inner.n.inc()
    if o.inner.n != 2: return 8

    g.inc()
    if g != 11: return 9

    var f = 6.0
    f.half()
    if f != 3.0: return 10

    var fl = false
    fl.flip()
    if not fl: return 11

    var s = "ok"
    s.bang()
    if s != "ok!": return 12

    var k = 4
    val d = k.dbl()
    if d != 8 or k != 4: return 13

    # Builtin methods still work and are not shadowed
    val neg = -5
    if neg.abs() != 5: return 14
    if s.len() != 3: return 15

    0
"#;
    assert_both_ok(src, 0, "b3_ufcs_places_and_types");
}

#[test]
fn b3_ufcs_builtin_priority_not_stolen_and_binding_mut_scalar_contract() {
    let src = r#"
fn abs(n: &mut i64) -> i64:
    n = 999
    999

fn len(s: &mut text) -> i64:
    s = "stolen"
    999

fn noop_binding_mut(mut n: i64):
    n = 77

fn set_cap_mut(n: mut i64):
    n = 77

fn set_ref_mut(n: &mut i64):
    n = 88

fn main() -> i64:
    var neg = -5
    if neg.abs() != 5: return 1
    if neg != -5: return 2

    var s = "abc"
    if s.len() != 3: return 3
    if s != "abc": return 4

    var v = 1
    noop_binding_mut(v)
    if v != 1: return 5
    var xs = [1, 2, 3]
    noop_binding_mut(xs[1])
    if xs[1] != 2: return 6

    set_cap_mut(v)
    if v != 77: return 7
    set_cap_mut(xs[1])
    if xs[1] != 77: return 8

    set_ref_mut(v)
    if v != 88: return 9
    set_ref_mut(xs[1])
    if xs[1] != 88: return 10

    0
"#;
    assert_both_ok(src, 0, "b3_builtin_priority_and_mut_contract");
}

// ============================================================================
// Bug 1: seed_plain_list_param_write_reaches_caller_2026-12-25 (migrated mut pin)
// ============================================================================

#[test]
fn b1_migrated_mut_list_param_writes_back_both_engines() {
    let src = r#"
fn store_mut(mut xs: [i64]):
    xs[0] = 1

fn add_mut(mut xs: [i64]):
    xs.push(9)

fn main() -> i64:
    var a = [5, 6]
    store_mut(a)
    if a[0] != 1 or a[1] != 6: return 1
    var b = [5, 6]
    add_mut(b)
    if b.len() != 3 or b[2] != 9: return 2
    0
"#;
    assert_both_ok(src, 0, "b1_migrated_mut_list");
}
