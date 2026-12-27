//! Comprehensive JIT + interpreter regression tests for W2-SEED-JIT-OPT-LIST-P2:
//! 1. seed_jit_f64_list_sum_without_annotation_not_found_2026-12-25
//! 2. seed_jit_unwrap_or_evaluates_default_eagerly_2026-12-25
//! 3. seed_jit_is_some_on_unwrapped_optional_enum_element_2026-12-25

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
    let jit = try_run_jit(source).unwrap_or_else(|e| panic!("{label}: JIT failed: {e}"));
    let interp = try_run_interp(source).unwrap_or_else(|e| panic!("{label}: interp failed: {e}"));
    assert_eq!(jit, expected, "{label}: JIT mismatch");
    assert_eq!(interp as i64, expected, "{label}: interp mismatch");
}

// ============================================================================
// Bug 1: seed_jit_f64_list_sum_without_annotation_not_found_2026-12-25
// ============================================================================

#[test]
fn b1_f64_list_concat_sum_local_and_module_globals_and_erased() {
    // Exact repro inside main (local unannotated var k = a.concat(b))
    let local = r#"
fn main() -> i64:
    val a: [f64] = [1.5]
    val b: [f64] = [2.5]
    var k = a.concat(b)
    if k.sum() != 4.0: return 1
    val k_annot: [f64] = a.concat(b)
    if k_annot.sum() != 4.0: return 2
    val a2 = [1.5]
    val b2 = [2.5]
    var k2 = a2.concat(b2)
    if k2.sum() != 4.0: return 3
    if a.concat(b).concat(a).sum() != 5.5: return 4
    val i1: [i64] = [10, 20]
    val i2: [i64] = [30]
    var ki = i1.concat(i2)
    if ki.sum() != 60: return 5
    0
"#;
    assert_both_ok(local, 0, "b1_local");

    // Module-level unannotated var k = a.concat(b) (used to fail with
    // `Runtime error: Function 'sum' not found`)
    let module_level = r#"
val a: [f64] = [1.5]
val b: [f64] = [2.5]
var k = a.concat(b)
var k_chain = a.concat(b).concat(a)
val ia: [i64] = [3, 4]
val ib: [i64] = [5]
var ki = ia.concat(ib)
fn main() -> i64:
    if k.sum() != 4.0: return 1
    if k_chain.sum() != 5.5: return 2
    if ki.sum() != 12: return 3
    0
"#;
    assert_both_ok(module_level, 0, "b1_module_level");

    // Erased / `any` receiver calling `.sum()`
    let erased = r#"
fn sum_any_text(xs: any) -> text:
    "{xs.sum()}"
fn sum_unannot_f64(xs: any) -> f64:
    xs.sum()
fn sum_unannot_i64(xs: any) -> i64:
    xs.sum()
fn main() -> i64:
    val a: [f64] = [1.5]
    val b: [f64] = [2.5]
    var k = a.concat(b)
    if sum_any_text(k) != "4.0": return 1
    if sum_unannot_f64(k) != 4.0: return 2
    val nums: [i64] = [10, 20, 12]
    if sum_unannot_i64(nums) != 42: return 3
    0
"#;
    assert_both_ok(erased, 0, "b1_erased");
}

// ============================================================================
// Bug 2: seed_jit_unwrap_or_evaluates_default_eagerly_2026-12-25
// ============================================================================

#[test]
fn b2_unwrap_or_lazy_for_accessors_optionals_and_results() {
    let source = r#"
struct Point:
    x: i64

enum Node:
    A(v: i64)
    B

var calls: i64 = 0
var prod_calls: i64 = 0

fn def_i64() -> i64:
    calls = calls + 1
    99

fn def_f64() -> f64:
    calls = calls + 1
    9.5

fn def_bool() -> bool:
    calls = calls + 1
    true

fn def_u64() -> u64:
    calls = calls + 1
    99u64

fn def_text() -> text:
    calls = calls + 1
    "fallback"

fn def_point() -> Point:
    calls = calls + 1
    Point(x: 99)

fn def_node() -> Node:
    calls = calls + 1
    Node.B

fn node_val(n: Node) -> i64:
    match n:
        case Node.A(v): v
        case Node.B: 99

fn next_some() -> i64?:
    prod_calls = prod_calls + 1
    Some(17)

fn next_none() -> i64?:
    prod_calls = prod_calls + 1
    None

fn ok_res(v: i64) -> Result<i64, text>:
    Ok(v)

fn err_res() -> Result<i64, text>:
    Err("bad")

fn main() -> i64:
    # Present list accessors must not evaluate default
    var xs: [i64] = [7, 8, 9]
    if xs.first().unwrap_or(def_i64()) != 7: return 1
    if xs.last().unwrap_or(def_i64()) != 9: return 2
    if xs.pop().unwrap_or(def_i64()) != 9: return 3
    if calls != 0: return 4

    # Present typed optionals must not evaluate default
    val oi: i64? = 42
    if oi.unwrap_or(def_i64()) != 42: return 5
    val oi_some: Option<i64> = Some(43)
    if oi_some.unwrap_or(def_i64()) != 43: return 6
    val of: f64? = 0.1
    if of.unwrap_or(def_f64()) != 0.1: return 7
    val ob: bool? = false
    if ob.unwrap_or(def_bool()): return 8
    val ou: u64? = 9223372036854775809u64
    if ou.unwrap_or(def_u64()) != 9223372036854775809u64: return 9
    val ot: text? = "ok"
    if ot.unwrap_or(def_text()) != "ok": return 10
    val op: Point? = Point(x: 5)
    if op.unwrap_or(def_point()).x != 5: return 11
    val on: Node? = Node.A(6)
    if node_val(on.unwrap_or(def_node())) != 6: return 12
    val pts: [Point] = [Point(x: 11)]
    if pts.first().unwrap_or(def_point()).x != 11: return 13
    val nodes: [Node] = [Node.A(12)]
    if node_val(nodes.first().unwrap_or(def_node())) != 12: return 14
    val strs: [text] = ["hi"]
    if strs.first().unwrap_or(def_text()) != "hi": return 15
    if calls != 0: return 16

    # Present Result.Ok must not evaluate default
    if ok_res(21).unwrap_or(def_i64()) != 21: return 17
    if calls != 0: return 18

    # Receiver producer evaluated exactly once
    if next_some().unwrap_or(def_i64()) != 17: return 19
    if prod_calls != 1 or calls != 0: return 20
    if next_none().unwrap_or(def_i64()) != 99: return 21
    if prod_calls != 2 or calls != 1: return 22

    # Absent values evaluate default exactly once
    val empty_i: [i64] = []
    if empty_i.first().unwrap_or(def_i64()) != 99: return 23
    if calls != 2: return 24
    val ni: i64? = nil
    if ni.unwrap_or(def_i64()) != 99: return 25
    if calls != 3: return 26
    val nb: bool? = nil
    if not nb.unwrap_or(def_bool()): return 27
    if calls != 4: return 28
    val nt: text? = nil
    if nt.unwrap_or(def_text()) != "fallback": return 29
    if calls != 5: return 30
    val empty_pts: [Point] = []
    if empty_pts.first().unwrap_or(def_point()).x != 99: return 31
    if calls != 6: return 32
    if err_res().unwrap_or(def_i64()) != 99: return 33
    if calls != 7: return 34

    # Statement-position `val` binding with chained call must also be lazy
    val from_first = xs.first().unwrap_or(def_i64())
    if from_first != 7 or calls != 7: return 35
    0
"#;
    assert_both_ok(source, 0, "b2_lazy_matrix");
}

#[test]
fn b2_unwrap_or_default_that_aborts_is_not_run_when_present() {
    let source = r#"
fn stop_now() -> i64:
    val n: i64? = nil
    n.unwrap()

fn main() -> i64:
    val xs: [i64] = [5]
    val a = xs.first().unwrap_or(stop_now())
    val p: i64? = 6
    val b = p.unwrap_or(stop_now())
    val r: Result<i64, text> = Ok(7)
    val c = r.unwrap_or(stop_now())
    a * 100 + b * 10 + c
"#;
    assert_both_ok(source, 567, "b2_diverging_default");
}

#[test]
fn b2_unwrap_or_erased_any_and_user_method() {
    let source = r#"
struct CustomBox:
    v: i64
    fn unwrap_or(default: i64) -> i64:
        self.v + default

fn main() -> i64:
    val b = CustomBox(v: 10)
    if b.unwrap_or(5) != 15: return 1
    0
"#;
    assert_both_ok(source, 0, "b2_user_unwrap_or");

    let any_src = r#"
var calls: i64 = 0
fn bump() -> i64:
    calls = calls + 1
    99
fn take_any(x: any) -> i64:
    x.unwrap_or(bump())
fn main() -> i64:
    if take_any(Some(7)) != 7 or calls != 0: return 1
    if take_any(Ok(8)) != 8 or calls != 0: return 2
    if take_any(None) != 99 or calls != 1: return 3
    if take_any(Err("e")) != 99 or calls != 2: return 4
    if take_any(nil) != 99 or calls != 3: return 5
    0
"#;
    assert_both_ok(any_src, 0, "b2_any_lazy");
}

// ============================================================================
// Bug 3: seed_jit_is_some_on_unwrapped_optional_enum_element_2026-12-25
// ============================================================================

#[test]
fn b3_is_some_on_unwrapped_optional_enum_and_other_optional_elements() {
    let source = r#"
struct Point:
    x: i64

enum Node:
    A(v: i64)
    B

fn node_val(n: Node) -> i64:
    match n:
        case Node.A(v): v
        case Node.B: 99

fn main() -> i64:
    # Exact repro from bug shard
    var os: [Node?] = [Some(Node.A(1))]
    val o = os.pop().unwrap()
    if not o.is_some(): return 1
    if o.is_none(): return 2
    if node_val(o.unwrap()) != 1: return 3

    # first / last / remove on [Node?]
    var os2: [Node?] = [Some(Node.A(2)), Node.A(3)]
    val f = os2.first().unwrap()
    if not f.is_some(): return 4
    if node_val(f.unwrap()) != 2: return 5
    val l = os2.last().unwrap()
    if not l.is_some(): return 6
    if node_val(l.unwrap()) != 3: return 7
    val r = os2.remove(0).unwrap()
    if not r.is_some(): return 8
    if node_val(r.unwrap()) != 2: return 9

    # [Option<Node>] spelling
    var os3: [Option<Node>] = [Some(Node.A(4))]
    val o3 = os3.pop().unwrap()
    if not o3.is_some(): return 10
    if node_val(o3.unwrap()) != 4: return 11

    # [Point?], [i64?], [text?], [bool?]
    var ps: [Point?] = [Some(Point(x: 5))]
    val p = ps.pop().unwrap()
    if not p.is_some() or p.unwrap().x != 5: return 12

    var is_: [i64?] = [Some(6)]
    val iv = is_.pop().unwrap()
    if not iv.is_some() or iv.unwrap() != 6: return 13

    var ts: [text?] = [Some("hi")]
    val tv = ts.pop().unwrap()
    if not tv.is_some() or tv.unwrap() != "hi": return 14

    var bs: [bool?] = [Some(false)]
    val bv = bs.pop().unwrap()
    if not bv.is_some() or bv.unwrap(): return 15

    0
"#;
    assert_both_ok(source, 0, "b3_optional_elements");
}

#[test]
fn b3_f64_optional_element_pop_unwrap() {
    let source = r#"
fn main() -> i64:
    var fs: [f64?] = [Some(0.1)]
    val fv = fs.pop().unwrap()
    if not fv.is_some(): return 1
    if fv.unwrap() != 0.1: return 2
    0
"#;
    assert_both_ok(source, 0, "b3_f64_optional_element");
}

#[test]
fn b3_non_optional_enum_list_still_refuses_is_some() {
    let source = r#"
enum Node:
    A(v: i64)
    B
fn main() -> i64:
    var xs: [Node] = [Node.A(1)]
    val n = xs.pop().unwrap()
    if n.is_some(): 1 else: 0
"#;
    let err = try_run_jit(source).expect_err("non-optional [Node].pop().unwrap().is_some() must be refused");
    assert!(
        err.contains("SPL-PAT-001"),
        "expected SPL-PAT-001 on bare Node, got: {err}"
    );
}
