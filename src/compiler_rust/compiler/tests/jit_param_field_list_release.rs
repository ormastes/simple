//! Seed JIT: storing a list into a field of a `mut` or `&mut` struct/class
//! parameter frees the replaced list when interprocedural analysis proves
//! every caller passes a uniquely owned holder and the parameter never escapes.
//! Aliased holders must keep the release OFF and preserve all values.
//! Bug: doc/08_tracking/bug/seed_jit_list_stored_through_parameter_never_frees_old_list_2026-12-25.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::heap::{rt_heap_aux_live_bytes, rt_heap_live_count_by_kind};

use std::sync::Mutex;

const HEAP_KIND_ARRAY: i64 = 2;

static LIVE_COUNT_LOCK: Mutex<()> = Mutex::new(());

/// Returns (main's result, live array count delta, live aux bytes delta, rt_array_free count in target fn).
fn run_and_measure(src: &str, check_fn: &str) -> (i64, i64, i64, usize) {
    let _guard = LIVE_COUNT_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let ast = Parser::new(src).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("source must lower to MIR");
    let frees = mir_module
        .functions
        .iter()
        .find(|f| f.name == check_fn)
        .map(|f| format!("{:?}", f.blocks).matches("\"rt_array_free\"").count())
        .unwrap_or(0);
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    let before_count = rt_heap_live_count_by_kind(HEAP_KIND_ARRAY);
    let before_bytes = rt_heap_aux_live_bytes();
    let v = unsafe { jit.call_i64_void("main").expect("main must execute") };
    let delta_count = rt_heap_live_count_by_kind(HEAP_KIND_ARRAY) - before_count;
    let delta_bytes = rt_heap_aux_live_bytes() - before_bytes;
    (v, delta_count, delta_bytes, frees)
}

#[test]
fn by_ref_param_field_store_frees_old_list() {
    let src = r#"
class R:
    xs: [i64]

fn make_xs(v: i64) -> [i64]:
    var out: [i64] = []
    var j = 0
    while j < 16:
        out.push(v + j)
        j = j + 1
    out

fn by_ref(r: &mut R, ys: [i64]):
    r.xs = ys

fn main() -> i64:
    var a = R(xs: make_xs(0))
    var i = 0
    while i < 1000:
        by_ref(a, make_xs(i))
        i = i + 1
    a.xs[0] * 100 + a.xs.len()
"#;
    let (v, delta_count, delta_bytes, frees) = run_and_measure(src, "by_ref");
    assert_eq!(v, 999 * 100 + 16);
    assert!(frees >= 1, "by_ref must emit rt_array_free on r.xs store");
    // Only the final `a.xs` list (1 array) should remain live after main returns.
    assert!(
        delta_count <= 2,
        "by_ref leaked replaced lists: delta_count={delta_count}, delta_bytes={delta_bytes}"
    );
    assert!(
        delta_bytes < 16 * 1024,
        "by_ref leaked aux bytes: delta_bytes={delta_bytes}"
    );
}

#[test]
fn by_mut_param_field_store_frees_old_list() {
    let src = r#"
class R:
    xs: [i64]

fn make_xs(v: i64) -> [i64]:
    var out: [i64] = []
    var j = 0
    while j < 16:
        out.push(v + j)
        j = j + 1
    out

fn by_mut(mut r: R, ys: [i64]):
    r.xs = ys

fn main() -> i64:
    var a = R(xs: make_xs(0))
    var i = 0
    while i < 1000:
        by_mut(a, make_xs(i))
        i = i + 1
    a.xs[0] * 100 + a.xs.len()
"#;
    let (v, delta_count, delta_bytes, frees) = run_and_measure(src, "by_mut");
    assert_eq!(v, 999 * 100 + 16);
    assert!(frees >= 1, "by_mut must emit rt_array_free on r.xs store");
    assert!(
        delta_count <= 2,
        "by_mut leaked replaced lists: delta_count={delta_count}, delta_bytes={delta_bytes}"
    );
    assert!(
        delta_bytes < 16 * 1024,
        "by_mut leaked aux bytes: delta_bytes={delta_bytes}"
    );
}

#[test]
fn swap_two_mut_params_frees_old_lists_and_preserves_values() {
    let src = r#"
class R:
    xs: [i64]

fn make_xs(v: i64) -> [i64]:
    var out: [i64] = []
    var j = 0
    while j < 16:
        out.push(v + j)
        j = j + 1
    out

fn swap_rs(a: &mut R, b: &mut R):
    var t = a.xs
    a.xs = b.xs
    b.xs = t

fn main() -> i64:
    var a = R(xs: make_xs(10))
    var b = R(xs: make_xs(20))
    var i = 0
    while i < 501:
        swap_rs(a, b)
        i = i + 1
    # 501 swaps -> a has 20, b has 10
    a.xs[0] * 100 + b.xs[0]
"#;
    let (v, delta_count, delta_bytes, frees) = run_and_measure(src, "swap_rs");
    assert_eq!(v, 2010);
    assert!(frees >= 2, "swap_rs must emit rt_array_free on both field overwrites");
    assert!(
        delta_count <= 4,
        "swap_rs leaked replaced lists: delta_count={delta_count}, delta_bytes={delta_bytes}"
    );
    assert!(
        delta_bytes < 16 * 1024,
        "swap_rs leaked aux bytes: delta_bytes={delta_bytes}"
    );
}

#[test]
fn direct_field_store_of_fresh_call_frees_old_list() {
    let src = r#"
class R:
    xs: [i64]

fn make_xs(v: i64) -> [i64]:
    var out: [i64] = []
    var j = 0
    while j < 16:
        out.push(v + j)
        j = j + 1
    out

fn main() -> i64:
    var a = R(xs: make_xs(0))
    var i = 0
    while i < 1000:
        a.xs = make_xs(i)
        i = i + 1
    a.xs[0] * 100 + a.xs.len()
"#;
    let (v, delta_count, delta_bytes, frees) = run_and_measure(src, "main");
    assert_eq!(v, 999 * 100 + 16);
    assert!(frees >= 1, "direct field store of fresh call must emit rt_array_free");
    assert!(
        delta_count <= 2,
        "direct field store leaked replaced lists: delta_count={delta_count}, delta_bytes={delta_bytes}"
    );
}

#[test]
fn aliased_holder_passed_to_mut_param_keeps_release_off_and_preserves_alias() {
    let src = r#"
class R:
    xs: [i64]

fn set_xs(r: &mut R, ys: [i64]):
    r.xs = ys

fn main() -> i64:
    var a = R(xs: [11, 12])
    var alias_xs: [i64] = []
    alias_xs = a.xs
    set_xs(a, [99, 100])
    alias_xs[0] * 1000 + a.xs[0]
"#;
    let (v, _, _, frees) = run_and_measure(src, "set_xs");
    assert_eq!(v, 11099);
    assert_eq!(frees, 0, "aliased holder must disable field release in set_xs");
}

#[test]
fn self_aliasing_swap_and_self_field_arg_preserve_values() {
    let src = r#"
class R:
    xs: [i64]

fn by_ref(r: &mut R, ys: [i64]):
    r.xs = ys

fn swap_rs(a: &mut R, b: &mut R):
    var t = a.xs
    a.xs = b.xs
    b.xs = t

fn main() -> i64:
    var a = R(xs: [42, 43])
    swap_rs(a, a)
    by_ref(a, a.xs)
    a.xs[0] * 100 + a.xs[1]
"#;
    let (v, _, _, frees) = run_and_measure(src, "swap_rs");
    assert_eq!(v, 4243);
    assert_eq!(frees, 0, "self-aliasing swap_rs(a, a) must disable field release");
}

#[test]
fn b1_same_call_holder_and_field_overwrite_then_read_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn overwrite_then_read(r: &mut R, ys: [i64]) -> i64:
    r.xs = [99, 98]
    ys[0]

fn main() -> i64:
    var r = R(xs: [10, 20, 30, 40])
    overwrite_then_read(r, r.xs)
"#;
    let (v, _, _, frees) = run_and_measure(src, "overwrite_then_read");
    assert_eq!(v, 10);
    assert_eq!(frees, 0, "B1: overwrite_then_read(r, r.xs) must disable release");
}

#[test]
fn b1_same_call_holder_and_field_overwrite_then_copy_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn overwrite_then_copy(r: &mut R, ys: [i64]):
    r.xs = [99]
    r.xs = ys

fn main() -> i64:
    var r = R(xs: [10, 20, 30, 40])
    overwrite_then_copy(r, r.xs)
    r.xs.len() * 100 + r.xs[0]
"#;
    let (v, _, _, frees) = run_and_measure(src, "overwrite_then_copy");
    assert_eq!(v, 410);
    assert_eq!(frees, 0, "B1: overwrite_then_copy(r, r.xs) must disable release");
}

#[test]
fn b2_same_call_two_mut_params_aliasing_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn overwrite_then_read(a: &mut R, ys: [i64]) -> i64:
    a.xs = [99]
    ys[0]

fn alias_two_mut(a: &mut R, b: &mut R) -> i64:
    overwrite_then_read(a, b.xs)

fn main() -> i64:
    var r = R(xs: [10, 20, 30, 40])
    alias_two_mut(r, r)
"#;
    let (v, _, _, frees) = run_and_measure(src, "overwrite_then_read");
    assert_eq!(v, 10);
    assert_eq!(frees, 0, "B2: alias_two_mut(r, r) must disable release");
}

#[test]
fn b3_nested_call_arg_read_after_overwrite_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn overwrite(r: &mut R) -> i64:
    r.xs = [99, 98]
    0

fn read_after(ys: [i64], _k: i64) -> i64:
    ys[0]

fn main() -> i64:
    var a = R(xs: [10, 20, 30, 40])
    read_after(a.xs, overwrite(a))
"#;
    let (v, _, _, frees) = run_and_measure(src, "overwrite");
    assert_eq!(v, 10);
    assert_eq!(frees, 0, "B3: read_after(a.xs, overwrite(a)) must disable release");
}

#[test]
fn b3_nested_index_expr_overwrite_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn overwrite_idx(r: &mut R) -> i64:
    r.xs = [99]
    2

fn main() -> i64:
    var a = R(xs: [10, 20, 30, 40])
    a.xs[overwrite_idx(a)]
"#;
    let (v, _, _, frees) = run_and_measure(src, "overwrite_idx");
    assert_eq!(v, 30);
    assert_eq!(frees, 0, "B3: a.xs[overwrite_idx(a)] must disable release");
}

#[test]
fn b3_nested_method_arg_contains_overwrite_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn overwrite_needle(r: &mut R) -> i64:
    r.xs = [99]
    20

fn main() -> i64:
    var a = R(xs: [10, 20, 30, 40])
    if a.xs.contains(overwrite_needle(a)):
        1
    else:
        0
"#;
    let (v, _, _, frees) = run_and_measure(src, "overwrite_needle");
    assert_eq!(v, 1);
    assert_eq!(frees, 0, "B3: a.xs.contains(overwrite_needle(a)) must disable release");
}

#[test]
fn trailing_block_param_holder_field_overwrite_in_call_arg_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn make_xs(base: i64) -> [i64]:
    var out: [i64] = []
    var j = 0
    while j < 8:
        out.push(base + j)
        j = j + 1
    out

fn read_two(ys: [i64], k: i64) -> i64:
    ys[k]

fn trigger(r: &mut R) -> i64:
    read_two(r.xs, match 0:
        case _:
            r.xs = make_xs(999)
            1
    )

fn main() -> i64:
    var a = R(xs: make_xs(100))
    trigger(a)
"#;
    let (v, _, _, frees) = run_and_measure(src, "trigger");
    assert_eq!(v, 101);
    assert_eq!(frees, 0, "nested-block overwrite of &mut param field in call arg must disable release");
}

#[test]
fn trailing_block_local_holder_field_overwrite_in_call_arg_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn make_xs(base: i64) -> [i64]:
    var out: [i64] = []
    var j = 0
    while j < 8:
        out.push(base + j)
        j = j + 1
    out

fn read_two(ys: [i64], k: i64) -> i64:
    ys[k]

fn main() -> i64:
    var a = R(xs: make_xs(100))
    read_two(a.xs, match 0:
        case _:
            a.xs = make_xs(999)
            1
    )
"#;
    let (v, _, _, frees) = run_and_measure(src, "main");
    assert_eq!(v, 101);
    assert_eq!(frees, 0, "nested-block overwrite of local holder field in call arg must disable release");
}

#[test]
fn trailing_block_param_field_overwrite_in_method_contains_arg_disables_release() {
    let src = r#"
class R:
    xs: [i64]

fn make_xs(base: i64) -> [i64]:
    var out: [i64] = []
    var j = 0
    while j < 8:
        out.push(base + j)
        j = j + 1
    out

fn trigger(r: &mut R) -> i64:
    val ok = r.xs.contains(match 0:
        case _:
            r.xs = make_xs(999)
            100
    )
    if ok:
        1
    else:
        0

fn main() -> i64:
    var a = R(xs: make_xs(100))
    trigger(a)
"#;
    let (v, _, _, frees) = run_and_measure(src, "trigger");
    assert_eq!(v, 1);
    assert_eq!(
        frees, 0,
        "nested-block overwrite of &mut param field inside method arg must disable release"
    );
}
