//! Regression tests for W2-SEED-JIT-METHOD-CB-P2:
//! 1. jit_method_name_as_callback_gives_wrong_result_2026-12-25
//! 2. seed_any_int_index_store_into_f64_list_converts_2026-12-25
//! 3. seed_optional_array_some_element_not_equal_2026-12-23

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn try_lower_hir(source: &str) -> Result<hir::HirModule, String> {
    let ast = Parser::new(source).parse().map_err(|e| format!("parse: {e}"))?;
    hir::lower(&ast).map_err(|e| format!("hir: {e}"))
}

fn try_lower_hir_lenient(source: &str) -> Result<hir::HirModule, String> {
    let ast = Parser::new(source).parse().map_err(|e| format!("parse: {e}"))?;
    hir::lower_lenient(&ast).map_err(|e| format!("hir: {e}"))
}

fn try_run_jit(source: &str) -> Result<i64, String> {
    let hir_module = try_lower_hir_lenient(source)?;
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
// Bug 1: jit_method_name_as_callback_gives_wrong_result_2026-12-25
// ============================================================================

#[test]
fn b1_method_name_as_callback_rejected_naming_missing_param() {
    let callback_src = r#"
class Limit:
    low: i64

    fn twice(x: i64) -> i64:
        x * 2

    fn big(x: i64) -> bool:
        x > self.low

fn main() -> i64:
    val c = Limit(low: 9)
    val a = [3, 1, 2]
    val m = a.map(c.twice)
    m.len()
"#;
    let hir_err = try_lower_hir(callback_src).expect_err("strict HIR must reject c.twice");
    assert!(
        hir_err.contains("Limit.twice") && hir_err.contains("x"),
        "expected missing arg x in strict HIR error: {hir_err}"
    );
    let lenient_err = try_lower_hir_lenient(callback_src).expect_err("lenient HIR must reject c.twice");
    assert!(
        lenient_err.contains("Limit.twice") && lenient_err.contains("x"),
        "expected missing arg x in lenient HIR error: {lenient_err}"
    );
    let interp_err = try_run_interp(callback_src).expect_err("interp must reject c.twice");
    assert!(
        interp_err.contains("x"),
        "expected missing arg x in interp error: {interp_err}"
    );

    let filter_src = r#"
class Limit:
    low: i64

    fn big(x: i64) -> bool:
        x > self.low

fn main() -> i64:
    val c = Limit(low: 1)
    val a = [3, 1, 2]
    val f = a.filter(c.big)
    f.len()
"#;
    let filter_err = try_lower_hir_lenient(filter_src).expect_err("lenient HIR must reject c.big");
    assert!(
        filter_err.contains("Limit.big") && filter_err.contains("x"),
        "expected missing arg x for c.big: {filter_err}"
    );
    let filter_interp_err = try_run_interp(filter_src).expect_err("interp must reject c.big");
    assert!(
        filter_interp_err.contains("x"),
        "expected missing arg x for c.big in interp: {filter_interp_err}"
    );
}

#[test]
fn b1_lambda_callback_and_zero_arg_no_paren_methods_still_work() {
    let src = r#"
class Limit:
    low: i64

    fn twice(x: i64) -> i64:
        x * 2

    fn big(x: i64) -> bool:
        x > self.low

    fn threshold() -> i64:
        self.low

    fn shifted(delta: i64 = 3) -> i64:
        self.low + delta

fn main() -> i64:
    val c = Limit(low: 9)
    if c.threshold != 9: return 1
    if c.shifted != 12: return 2
    val a = [3, 1, 2]
    val m = a.map(\x: c.twice(x))
    if m.len() != 3 or m[0] != 6 or m[1] != 2 or m[2] != 4: return 3
    val f = a.filter(\x: c.big(x))
    if f.len() != 0: return 4
    if a.any(\x: c.big(x)): return 5
    if a.all(\x: c.big(x)): return 6
    val c2 = Limit(low: 1)
    val f2 = a.filter(\x: c2.big(x))
    if f2.len() != 2 or f2[0] != 3 or f2[1] != 2: return 7
    0
"#;
    assert_both_ok(src, 0, "b1_lambda_and_zero_arg_no_paren");
}

// ============================================================================
// Bug 2: seed_any_int_index_store_into_f64_list_converts_2026-12-25
// ============================================================================

#[test]
fn b2_static_ints_explicit_casts_and_runtime_floats_work_both_engines() {
    let src = r#"
fn put_float(f: any, v: any):
    f[0] = v

fn main() -> i64:
    # Statically typed integers widen into [f64] / [f32]
    var f: [f64] = [1, 2]
    val n: i64 = 3
    f.push(n)
    f[0] = 4
    if f[0] != 4.0 or f[1] != 2.0 or f[2] != 3.0: return 1

    # Explicit `as f64` for an integer hidden behind `any`
    val vi: any = 7
    f[0] = vi as f64
    f.push(vi as f64)
    if f[0] != 7.0 or f[3] != 7.0: return 2

    # Runtime float behind `any` is accepted without cast
    val vf: any = 2.5
    f[1] = vf
    f.push(vf)
    if f[1] != 2.5 or f[4] != 2.5: return 3

    # Unannotated parameter receiving a runtime float succeeds
    put_float(f, 9.5)
    if f[0] != 9.5: return 4

    # Statically typed [i64] extended into [f32] widens
    val words: [i64] = [16777217, -3]
    var rounded: [f32] = [0.5]
    rounded.extend(words)
    if rounded.len() != 3 or rounded[1] != 16777216 or rounded[2] != -3: return 5

    # Runtime [any] holding only floats extends/concats cleanly
    val any_floats: [any] = [1.25, 2.75]
    var g: [f64] = [0.5]
    g.extend(any_floats)
    if g.len() != 3 or g[1] != 1.25 or g[2] != 2.75: return 6
    val h = g.concat(any_floats)
    if h.len() != 5 or h[4] != 2.75: return 7
    0
"#;
    assert_both_ok(src, 0, "b2_static_and_runtime_floats");
}

#[test]
fn b2_any_hidden_int_and_non_float_rejected_in_interpreter() {
    let cases = [
        (
            "index_store_any_int",
            "fn main() -> i64:\n    var f: [f64] = [1.5, 2.5]\n    val v: any = 7\n    f[0] = v\n    0\n",
        ),
        (
            "push_any_int",
            "fn main() -> i64:\n    var f: [f64] = [1.5, 2.5]\n    val v: any = 7\n    f.push(v)\n    0\n",
        ),
        (
            "set_any_int",
            "fn main() -> i64:\n    var f: [f64] = [1.5, 2.5]\n    val v: any = 7\n    f.set(0, v)\n    0\n",
        ),
        (
            "insert_any_int",
            "fn main() -> i64:\n    var f: [f64] = [1.5, 2.5]\n    val v: any = 7\n    val _ = f.insert(0, v)\n    0\n",
        ),
        (
            "literal_any_int",
            "fn main() -> i64:\n    val v: any = 7\n    val f: [f64] = [v]\n    f.len()\n",
        ),
        (
            "extend_any_int_list",
            "fn main() -> i64:\n    var f: [f64] = [1.5]\n    val xs: [any] = [7]\n    f.extend(xs)\n    0\n",
        ),
        (
            "concat_any_int_list",
            "fn main() -> i64:\n    val f: [f64] = [1.5]\n    val xs: [any] = [7]\n    val _ = f.concat(xs)\n    0\n",
        ),
        (
            "unannotated_param_index_store_int",
            "fn put(f, v):\n    f[0] = v\nfn main() -> i64:\n    var f: [f64] = [1.5, 2.5]\n    put(f, 7)\n    0\n",
        ),
        (
            "unannotated_param_push_int",
            "fn put(f, v):\n    f.push(v)\nfn main() -> i64:\n    var f: [f64] = [1.5, 2.5]\n    put(f, 7)\n    0\n",
        ),
        (
            "any_text_store",
            "fn main() -> i64:\n    var f: [f64] = [1.5]\n    val v: any = \"x\"\n    f[0] = v\n    0\n",
        ),
        (
            "any_bool_store",
            "fn main() -> i64:\n    var f: [f64] = [1.5]\n    val v: any = true\n    f[0] = v\n    0\n",
        ),
        (
            "any_nil_store",
            "fn main() -> i64:\n    var f: [f64] = [1.5]\n    val v: any = nil\n    f[0] = v\n    0\n",
        ),
    ];
    for (label, src) in cases {
        let err = try_run_interp(src).expect_err(&format!("{label}: interpreter must reject non-float store"));
        assert!(
            err.contains("float") || err.contains("type"),
            "{label}: unexpected error message: {err}"
        );
    }
}

// ============================================================================
// Bug 3: seed_optional_array_some_element_not_equal_2026-12-23
// ============================================================================

#[test]
fn b3_optional_array_bare_and_some_equal_contains_and_display_both_engines() {
    let src = r#"
fn main() -> i64:
    val bare: [i64?] = [7]
    val some: [i64?] = [Some(7)]
    if not (bare == some): return 1
    if not some.contains(7): return 2
    if not bare.contains(Some(7)): return 3
    if not some.contains(Some(7)): return 4
    if "{some}" != "[7]": return 5
    if "{bare}" != "[7]": return 6
    0
"#;
    assert_both_ok(src, 0, "b3_open_seed_some_element");
}

#[test]
fn b3_optional_list_copy_equality_and_contains_both_engines() {
    let src = r#"
fn main() -> i64:
    # optional_list_copy_equality.spl
    val a: [i64?] = [3, None]
    val b: [i64?] = [Some(3), None]
    val c: [i64?] = [3, nil]
    if not (a == b): return 1
    if not (a == c): return 2
    if not (b == c): return 3
    var d: [i64?] = []
    for x in a:
        d.push(x)
    if not (a == d): return 4
    if not (b == d): return 5

    # optional_list_copy_contains.spl
    val e: [i64?] = [3, None, 5]
    if not e.contains(3): return 6
    if not b.contains(3): return 7
    if not e.contains(Some(3)): return 8
    if not b.contains(Some(3)): return 9
    if not e.contains(None): return 10
    if not b.contains(None): return 11
    if not b.contains(nil): return 12
    var f: [i64?] = []
    for x in e:
        f.push(x)
    if not f.contains(3) or not f.contains(Some(3)) or f.index_of(3) != 0: return 13
    if f.index_of(Some(3)) != 0: return 14
    val m = e.map(\x: x)
    if not m.contains(3) or not m.contains(Some(3)): return 15
    val flt = e.filter(\x: true)
    if not flt.contains(3) or not flt.contains(Some(3)): return 16
    f[0] = e[2]
    if not f.contains(5) or not f.contains(Some(5)): return 17
    0
"#;
    assert_both_ok(src, 0, "b3_optional_list_copy_eq_contains");
}

#[test]
fn b3_optional_array_mutations_and_other_element_types_both_engines() {
    let src = r#"
fn main() -> i64:
    var xs: [i64?] = []
    xs.push(Some(10))
    xs.push(None)
    if xs != [10, nil]: return 1
    xs[1] = Some(20)
    if xs != [10, 20]: return 2
    xs.set(0, Some(30))
    if xs != [30, 20]: return 3
    val ins = xs.insert(1, Some(25))
    if ins != [30, 25, 20]: return 4

    val rep: [i64?] = [Some(7); 2]
    if rep != [7, 7]: return 5

    val ts1: [text?] = ["hi", nil]
    val ts2: [text?] = [Some("hi"), None]
    if ts1 != ts2 or not ts2.contains("hi") or not ts1.contains(Some("hi")): return 6

    val bs1: [bool?] = [false, nil]
    val bs2: [bool?] = [Some(false), None]
    if bs1 != bs2 or not bs2.contains(false) or not bs1.contains(Some(false)): return 7

    val fs1: [f64?] = [1.5, nil]
    val fs2: [f64?] = [Some(1.5), None]
    if fs1 != fs2 or not fs2.contains(1.5) or not fs1.contains(Some(1.5)): return 8

    # Strict tagged int vs float inequality in [any] must stay preserved
    val any_arr: [any] = [1]
    if any_arr.contains(1.0): return 9
    0
"#;
    assert_both_ok(src, 0, "b3_optional_array_mutations_and_types");
}
