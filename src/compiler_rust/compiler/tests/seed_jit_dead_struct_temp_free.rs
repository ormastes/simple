//! Stage S5: dead struct temporaries with `[T]` / `[[T]]` array fields.
//!
//! Bug: doc/08_tracking/bug/seed_jit_dead_struct_temporary_array_fields_never_freed_2026-12-15.md
//! Design: doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md (Stage S5)

use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::heap::{rt_heap_aux_live_bytes, rt_heap_live_count_by_kind};

static SERIAL: Mutex<()> = Mutex::new(());

fn compile_jit(source: &str) -> JitCompiler {
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("source must lower to JIT MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    jit
}

fn run_with_metrics(source: &str) -> (i64, i64, i64, i64) {
    let jit = compile_jit(source);
    // Warm up one call if helper exists or measure directly across the main loop.
    let arrays_before = rt_heap_live_count_by_kind(2);
    let aux_before = rt_heap_aux_live_bytes();
    let rss_before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let result = unsafe { jit.call_i64_void("main").expect("main must execute") };
    let arrays_after = rt_heap_live_count_by_kind(2);
    let aux_after = rt_heap_aux_live_bytes();
    let rss_after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    (
        result,
        arrays_after - arrays_before,
        aux_after - aux_before,
        rss_after - rss_before,
    )
}

#[test]
fn s5_repro_returned_struct_with_pushed_1d_and_2d_arrays_reclaims_flat() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = r#"
struct Holder:
    name: text
    data: [i64]
    rows: [[i64]]

fn make_holder(i: i64) -> Holder:
    var d: [i64] = []
    var r: [[i64]] = []
    var k = 0
    while k < 512:
        d.push(k + i)
        k = k + 1
    var j = 0
    while j < 8:
        r.push([j, i, j + i])
        j = j + 1
    Holder(name: "h{i}", data: d, rows: r)

fn main() -> i64:
    var sum: i64 = 0
    var i = 0
    while i < 2000:
        val h = make_holder(i)
        sum = sum + h.data.len() + h.rows.len() + h.data[0] + h.rows[7][1]
        i = i + 1
    sum
"#;
    let (res, live_arrays_delta, aux_delta, rss_delta_kb) = run_with_metrics(src);
    println!(
        "METRIC s5_repro_returned_struct: res={res} live_arrays_delta={live_arrays_delta} aux_delta={aux_delta}B rss_delta={rss_delta_kb}KB"
    );
    // sum over i=0..2000 of (512 + 8 + i + i) = 2000*520 + 2*(1999*2000/2) = 1040000 + 3998000 = 5038000
    assert_eq!(res, 5_038_000);
    assert!(
        live_arrays_delta < 32,
        "S5 repro leaked arrays: live_arrays_delta={live_arrays_delta}, aux_delta={aux_delta}B, rss_delta={rss_delta_kb}KB"
    );
    assert!(
        aux_delta < 64 * 1024,
        "S5 repro leaked array buffers: aux_delta={aux_delta}B, live_arrays_delta={live_arrays_delta}, rss_delta={rss_delta_kb}KB"
    );
    assert!(
        rss_delta_kb < 16 * 1024,
        "S5 repro grew RSS too much: rss_delta={rss_delta_kb}KB"
    );
}

#[test]
fn s5_local_struct_literal_with_1d_and_2d_array_fields_reclaims_flat() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = r#"
struct Holder:
    name: text
    data: [i64]
    rows: [[i64]]

fn main() -> i64:
    var sum: i64 = 0
    var i = 0
    while i < 2000:
        var d: [i64] = []
        var k = 0
        while k < 128:
            d.push(k + i)
            k = k + 1
        var r: [[i64]] = []
        r.push([i, i + 1])
        r.push([i + 2, i + 3])
        val h = Holder(name: "lit", data: d, rows: r)
        val h2 = Holder(name: "lit2", data: [i, i + 1, i + 2], rows: [[i, 10], [i, 20]])
        sum = sum + h.data.len() + h.rows.len() + h2.data[2] + h2.rows[1][1]
        i = i + 1
    sum
"#;
    let (res, live_arrays_delta, aux_delta, rss_delta_kb) = run_with_metrics(src);
    println!(
        "METRIC s5_local_struct_literal: res={res} live_arrays_delta={live_arrays_delta} aux_delta={aux_delta}B rss_delta={rss_delta_kb}KB"
    );
    // per iter: 128 + 2 + (i + 2) + 20 = 152 + i => 2000*152 + 1999000 = 2303000
    assert_eq!(res, 2_303_000);
    assert!(
        live_arrays_delta < 32,
        "local struct literal leaked arrays: live_arrays_delta={live_arrays_delta}, aux_delta={aux_delta}B, rss_delta={rss_delta_kb}KB"
    );
    assert!(
        aux_delta < 64 * 1024,
        "local struct literal leaked aux bytes: aux_delta={aux_delta}B"
    );
}

#[test]
fn s5_discarded_and_inline_temp_structs_with_array_fields_reclaim_flat() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = r#"
struct Holder:
    data: [i64]
    rows: [[i64]]

fn make_holder(i: i64) -> Holder:
    var d: [i64] = []
    var k = 0
    while k < 128:
        d.push(i + k)
        k = k + 1
    Holder(data: d, rows: [[i, i + 1], [i + 2, i + 3]])

fn main() -> i64:
    var sum: i64 = 0
    var i = 0
    while i < 2000:
        make_holder(i)
        sum = sum + make_holder(i).data.len() + Holder(data: [i, i + 1, i + 2], rows: [[i]]).rows.len()
        i = i + 1
    sum
"#;
    let (res, live_arrays_delta, aux_delta, rss_delta_kb) = run_with_metrics(src);
    println!(
        "METRIC s5_discarded_and_inline_temp: res={res} live_arrays_delta={live_arrays_delta} aux_delta={aux_delta}B rss_delta={rss_delta_kb}KB"
    );
    assert_eq!(res, 2000 * 129);
    assert!(
        live_arrays_delta < 32,
        "discarded/inline temp leaked arrays: live_arrays_delta={live_arrays_delta}, aux_delta={aux_delta}B"
    );
    assert!(
        aux_delta < 64 * 1024,
        "discarded/inline temp leaked aux bytes: aux_delta={aux_delta}B"
    );
}

#[test]
fn s5_typed_nested_and_early_exit_struct_temps_reclaim_flat() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = r#"
struct Bag:
    bytes: [u8]
    nums: [f64]
    cube: [[[i64]]]

struct Outer:
    bag: Bag
    tag: i64

fn make_bag(i: i64) -> Bag:
    var b: [u8] = []
    var k = 0
    while k < 256:
        b.push((k & 255) as u8)
        k = k + 1
    var f: [f64] = [1.5, 2.5, 3.5]
    var c: [[[i64]]] = [[[i, i + 1]], [[i + 2]]]
    Bag(bytes: b, nums: f, cube: c)

fn make_outer(i: i64) -> Outer:
    Outer(bag: make_bag(i), tag: i)

fn step_early(i: i64) -> i64:
    val b = make_bag(i)
    if i % 3 == 0:
        return b.bytes.len()
    b.nums.len() + b.cube.len()

fn main() -> i64:
    var sum: i64 = 0
    var i = 0
    while i < 1000:
        sum = sum + step_early(i)
        val o = make_outer(i)
        sum = sum + o.bag.bytes.len() + o.tag
        if i == 999:
            break
        i = i + 1
    sum
"#;
    let (res, live_arrays_delta, aux_delta, rss_delta_kb) = run_with_metrics(src);
    println!(
        "METRIC s5_typed_nested_and_early_exit: res={res} live_arrays_delta={live_arrays_delta} aux_delta={aux_delta}B rss_delta={rss_delta_kb}KB"
    );
    assert!(res > 0);
    assert!(
        live_arrays_delta < 32,
        "typed/nested/early-exit struct temp leaked arrays: live_arrays_delta={live_arrays_delta}, aux_delta={aux_delta}B"
    );
    assert!(
        aux_delta < 64 * 1024,
        "typed/nested/early-exit struct temp leaked aux bytes: aux_delta={aux_delta}B"
    );
}

#[test]
fn s5_negative_escape_cases_preserve_values_without_uaf_or_double_free() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = r#"
struct Holder:
    name: text
    data: [i64]
    rows: [[i64]]

struct Outer:
    h: Holder
    tag: i64

var G_ARR: [i64] = [77, 88, 99]
var G_ROWS: [[i64]] = [[11, 22], [33, 44]]
var STASH_H: [Holder] = []
var STASH_ARR: [[i64]] = []

fn make_holder(i: i64) -> Holder:
    var d: [i64] = []
    d.push(i + 10)
    d.push(i + 20)
    var r: [[i64]] = []
    r.push([i, i + 1])
    r.push([i + 2, i + 3])
    Holder(name: "h", data: d, rows: r)

fn ret_holder(i: i64) -> Holder:
    val h = make_holder(i)
    h

fn stash_callee(h: Holder) -> i64:
    STASH_H.push(h)
    h.data.len()

fn stash_arr_callee(xs: [i64]) -> i64:
    STASH_ARR.push(xs)
    xs.len()

fn make_with_shared_field(i: i64) -> Holder:
    var d = [i + 100, i + 200]
    STASH_ARR.push(d)
    Holder(name: "s", data: d, rows: [[i]])

fn make_with_shared_row(i: i64) -> Holder:
    var row = [i + 300, i + 400]
    STASH_ARR.push(row)
    var r: [[i64]] = []
    r.push(row)
    Holder(name: "r", data: [i], rows: r)

fn make_with_global() -> Holder:
    Holder(name: "g", data: G_ARR, rows: G_ROWS)

fn wrap_param(d: [i64]) -> Holder:
    Holder(name: "p", data: d, rows: [[1]])

fn main() -> i64:
    var acc: i64 = 0

    # 1. Returned struct
    val r1 = ret_holder(5)
    acc = acc + r1.data[0] + r1.rows[1][1]

    # 2. Stored in array
    var arr: [Holder] = []
    var i = 0
    while i < 10:
        val h = make_holder(i)
        arr.push(h)
        i = i + 1
    acc = acc + arr[9].data[1] + arr[0].rows[0][1]

    # 3. Stored in dict
    var dict: Dict<text, Holder> = {}
    val hd = make_holder(3)
    dict["k"] = hd
    acc = acc + dict["k"].data[0] + dict["k"].rows[1][0]

    # 4. Stored in outer struct
    val h_out = make_holder(4)
    val outer = Outer(h: h_out, tag: 99)
    acc = acc + outer.h.data[1] + outer.h.rows[0][0] + outer.tag

    # 5. Passed to escaping callee
    val h_esc = make_holder(6)
    acc = acc + stash_callee(h_esc)
    acc = acc + STASH_H[0].data[0] + STASH_H[0].rows[1][1]

    # 6. Field alias still live (reassigned local, pushed field, pushed inner row)
    var alias_d: [i64] = []
    val h_fa = make_holder(7)
    alias_d = h_fa.data
    acc = acc + alias_d[1]

    val h_fa2 = make_holder(8)
    acc = acc + stash_arr_callee(h_fa2.data)
    acc = acc + STASH_ARR[0][0]

    val h_ra = make_holder(9)
    acc = acc + stash_arr_callee(h_ra.rows[1])
    acc = acc + STASH_ARR[1][1]

    # 7. Producer-side shared field, shared inner row, global, param
    val h_sf = make_with_shared_field(1)
    acc = acc + h_sf.data[0] + STASH_ARR[2][1]

    val h_sr = make_with_shared_row(2)
    acc = acc + h_sr.rows[0][0] + STASH_ARR[3][1]

    val h_gl = make_with_global()
    acc = acc + h_gl.data[2] + h_gl.rows[1][1] + G_ARR[0] + G_ROWS[0][1]

    var p_arr = [500, 600]
    val h_pm = wrap_param(p_arr)
    acc = acc + h_pm.data[0] + p_arr[1]

    # 8. Inline escaping temp & field alias mutation & duplicate shared row
    acc = acc + stash_callee(make_holder(11))
    acc = acc + STASH_H[1].data[1]
    acc = acc + stash_arr_callee(make_holder(12).data)
    acc = acc + STASH_ARR[4][0]
    var alias_m = make_holder(13).data
    alias_m.push(777)
    acc = acc + alias_m[2]
    var shared_r = [1, 2]
    val h_sr2 = Holder(name: "sr2", data: [3], rows: [shared_r, shared_r])
    acc = acc + h_sr2.rows[0][0] + h_sr2.rows[1][1]

    acc
"#;
    let (res, live_arrays_delta, aux_delta, rss_delta_kb) = run_with_metrics(src);
    println!(
        "METRIC s5_negative_escape_cases: res={res} live_arrays_delta={live_arrays_delta} aux_delta={aux_delta}B rss_delta={rss_delta_kb}KB"
    );
    // Verify exact sum:
    // 1: 15 + 8 = 23
    // 2: 29 + 1 = 30
    // 3: 13 + 5 = 18
    // 4: 24 + 4 + 99 = 127
    // 5: 2 + 16 + 9 = 27
    // 6a: 27
    // 6b: 2 + 18 = 20
    // 6c: 2 + 12 = 14
    // 7a: 101 + 201 = 302
    // 7b: 302 + 402 = 704
    // 7c: 99 + 44 + 77 + 22 = 242
    // 7d: 500 + 600 = 1100
    // 8: (2 + 31) + (2 + 22) + 777 + (1 + 2) = 33 + 24 + 777 + 3 = 837
    // Total = 2634 + 837 = 3471
    assert_eq!(res, 3471);
}
