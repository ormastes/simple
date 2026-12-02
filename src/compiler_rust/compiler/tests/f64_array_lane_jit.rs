//! Packed `[f64]` array lane, end to end on the Cranelift JIT: a literal bound
//! to a `[f64]` slot stores raw doubles, and typed read / write / push move
//! them without a box. Each `main` returns the 1-based number of the first row
//! that differs (0 = all rows hold).

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run_jit_lane(source: &str, lane: bool) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_with_word_lane(&hir_module, lane).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

/// Runs with the lane on; the boxed lowering (lane off) must agree.
fn run_jit(source: &str) -> i64 {
    let packed = run_jit_lane(source, true);
    let boxed = run_jit_lane(source, false);
    assert_eq!(packed, boxed, "packed lane (left) and boxed lowering (right) disagree");
    packed
}

#[test]
fn literal_read_write_push_round_trip() {
    let row = run_jit(
        r#"
fn main() -> i64:
    var a: [f64] = [1.5, 2.25, -4.0]
    if a.len() != 3: return 1
    if a[0] != 1.5: return 2
    if a[2] != -4.0: return 3
    a[1] = 0.1
    if a[1] != 0.1: return 4
    a.push(7.75)
    if a.len() != 4: return 5
    if a[3] != 7.75: return 6
    if a[-1] != 7.75: return 7
    var i = 0
    var s = 0.0
    while i < 4:
        s = s + a[i]
        i = i + 1
    if s != 1.5 + 0.1 - 4.0 + 7.75: return 8
    a[0] += 0.5
    if a[0] != 2.0: return 9
    var t = 0.0
    for x in a:
        t = t + x
    if t != 2.0 + 0.1 - 4.0 + 7.75: return 11
    var e: [f64] = []
    var k = 0
    while k < 100:
        e.push(0.5)
        k = k + 1
    if e.len() != 100: return 12
    if e[99] != 0.5: return 13
    return 0
"#,
    );
    assert_eq!(row, 0, "JIT failed at row {row}");
}

#[test]
fn special_values_round_trip_bit_exact() {
    let row = run_jit(
        r#"
extern fn spl_f64_to_bits(value: f64) -> i64

fn main() -> i64:
    val inf = 1e308 * 10.0
    val nan = inf - inf
    val neg_zero = 0.0 * -1.0
    val tiny = 5e-324
    var a: [f64] = [nan, neg_zero, inf, tiny]
    if spl_f64_to_bits(a[0]) != spl_f64_to_bits(nan): return 1
    if a[0] == a[0]: return 2
    if spl_f64_to_bits(a[1]) != spl_f64_to_bits(neg_zero): return 3
    if spl_f64_to_bits(a[1]) == spl_f64_to_bits(0.0): return 4
    if a[2] != inf: return 5
    if spl_f64_to_bits(a[3]) != 1: return 6
    a[0] = 0.0 - inf
    a[3] = nan
    a.push(neg_zero)
    if a[0] != 0.0 - inf: return 7
    if spl_f64_to_bits(a[3]) != spl_f64_to_bits(nan): return 8
    if spl_f64_to_bits(a[4]) != spl_f64_to_bits(neg_zero): return 9
    return 0
"#,
    );
    assert_eq!(row, 0, "JIT failed at row {row}");
}

#[test]
fn any_snapshot_and_nested_leaf_arrays() {
    let row = run_jit(
        r#"
fn main() -> i64:
    var a: [f64] = [1.0, 2.0]
    val x: any = a[1]
    a[1] = 4.0
    unsafe:
        if (x as f64) != 2.0: return 2
    var m: [[f64]] = []
    var r = 0
    while r < 3:
        var row: [f64] = []
        var c = 0
        while c < 3:
            row.push(r * 10.0 + c * 1.0)
            c = c + 1
        m.push(row)
        r = r + 1
    if m[2][1] != 21.0: return 3
    m[1][2] = 0.25
    if m[1][2] != 0.25: return 4
    if m[1][1] != 11.0: return 5
    return 0
"#,
    );
    assert_eq!(row, 0, "JIT failed at row {row}");
}

#[test]
fn packed_array_through_untyped_code_and_boxed_array_through_typed_code() {
    let row = run_jit(
        r#"
fn read_any(xs: [any], i: i64) -> f64:
    unsafe:
        return xs[i] as f64

fn grow_any(xs: [any], v: f64) -> f64:
    var ys = xs
    ys[0] = v
    ys.push(v)
    unsafe:
        return (ys[0] as f64) + (ys[ys.len() - 1] as f64)

fn typed_sum(xs: [f64]) -> f64:
    var s = 0.0
    var i = 0
    while i < xs.len():
        s = s + xs[i]
        i = i + 1
    return s

fn typed_grow(xs: [f64]) -> f64:
    var ys = xs
    ys[0] = 8.0
    ys.push(0.5)
    return ys[0] + ys[ys.len() - 1]

fn main() -> i64:
    val a: [f64] = [1.5, 2.25]
    if read_any(a, 1) != 2.25: return 1
    if grow_any(a, 6.5) != 13.0: return 2
    if typed_sum(a) != 3.75: return 5
    if typed_sum([1.0, 2.5]) != 3.5: return 6
    if typed_grow([1.0, 2.5]) != 8.5: return 7
    return 0
"#,
    );
    assert_eq!(row, 0, "JIT failed at row {row}");
}

/// A non-float stored into a packed array from untyped code is a runtime type
/// error that ends the process, so the JIT run happens in a child process.
#[test]
fn non_float_store_through_any_traps() {
    const CHILD: &str = "SIMPLE_F64_LANE_TRAP_CHILD";
    if std::env::var_os(CHILD).is_some() {
        run_jit_lane(
            r#"
fn poke(xs: [any]) -> i64:
    var ys = xs
    ys.push("text")
    return ys.len()

fn main() -> i64:
    val a: [f64] = [1.5, 2.25]
    return poke(a)
"#,
            true,
        );
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().expect("test binary path"))
        .args(["--exact", "non_float_store_through_any_traps", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .expect("child test process must start");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "a non-float store must not succeed; stderr: {stderr}");
    assert!(stderr.contains("packed [f64] array"), "stderr: {stderr}");
}

/// `val b = a` binding semantics are whatever the boxed lowering does; the
/// packed lane must not change them.
#[test]
fn binding_then_store_matches_the_boxed_lowering() {
    run_jit(
        r#"
fn main() -> i64:
    var a: [f64] = [1.0, 2.0]
    val b = a
    a[0] = 9.5
    if b[0] == 9.5: return 1
    return 2
"#,
    );
}

/// An integer literal stored or pushed into `[f64]` is the float constant. (The boxed
/// lowering tags the constant's bits as an integer, so this is lane-on only.)
#[test]
fn integer_literal_store_is_a_float() {
    let row = run_jit_lane(
        r#"
fn main() -> i64:
    var a: [f64] = [1.0, 2.0]
    a[1] = 3
    if a[1] != 3.0: return 1
    a.push(4)
    if a[2] != 4.0: return 2
    val b = a.push(-5)
    if b[3] != -5.0: return 3
    return 0
"#,
        true,
    );
    assert_eq!(row, 0, "JIT failed at row {row}");
}

/// A small helper that pushes and then returns a float explicitly is inlined
/// now that it holds no box instruction. The unreachable block MIR lowering
/// leaves after `return` (its implicit return is the stale push receiver) must
/// not define the inlined call's result.
#[test]
fn early_return_helper_with_typed_push_is_inlined_correctly() {
    let row = run_jit(
        r#"
fn f64_helper() -> f64:
    var ys: [f64] = [1.0]
    ys.push(2.0)
    val q = 3
    return 1.5

fn u64_helper() -> f64:
    var ys: [u64] = []
    ys.push(3u64)
    return 2.5

fn main() -> i64:
    if f64_helper() != 1.5: return 1
    if u64_helper() != 2.5: return 2
    return 0
"#,
    );
    assert_eq!(row, 0, "JIT failed at row {row}");
}

/// The spectral_norm shape: a callee writes through its `[f64]` parameter and
/// the caller reads the result. Parameter mutation needs the lenient HIR
/// lowering the real pipeline uses.
#[test]
fn callee_writes_through_f64_parameter() {
    let source = r#"
fn fill(n: i64, out: [f64]):
    var i = 0
    var x = 0.5
    while i < n:
        out[i] = x
        x = x + 1.0
        i = i + 1

fn total(n: i64, xs: [f64]) -> f64:
    var s = 0.0
    var i = 0
    while i < n:
        s = s + xs[i]
        i = i + 1
    return s

fn main() -> i64:
    var a: [f64] = []
    var k = 0
    while k < 4:
        a.push(0.0)
        k = k + 1
    fill(4, a)
    if a[3] != 3.5: return 1
    if total(4, a) != 8.0: return 2
    return 0
"#;
    let run = |lane: bool| {
        let ast = Parser::new(source).parse().expect("source must parse for JIT");
        let hir_module = hir::lower_lenient(&ast).expect("source must lower to HIR");
        let mir_module = mir::lower_to_mir_with_word_lane(&hir_module, lane).expect("source must lower to MIR");
        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        jit.compile_module(&mir_module).expect("MIR must compile");
        unsafe { jit.call_i64_void("main").expect("main must execute") }
    };
    assert_eq!(run(true), 0, "packed lane");
    assert_eq!(run(false), 0, "boxed lowering");
}

/// The generic `rt_array_set` is lowered inline by the JIT. On a packed
/// `[f64]` array a float is stored raw and anything else is a runtime type
/// error, never integer bits written into the slot.
#[test]
fn inline_generic_set_stores_a_float_and_traps_on_an_integer() {
    const CHILD: &str = "SIMPLE_F64_LANE_SET_TRAP_CHILD";
    let source = |value: &str| {
        format!(
            r#"
extern fn rt_array_set(arr: [any], index: i64, value: any) -> bool

fn main() -> i64:
    val a: [f64] = [1.5, 2.25]
    rt_array_set(a, 1, {value})
    if a[1] != 9.5: return 1
    if a[0] != 1.5: return 2
    return 0
"#
        )
    };
    if std::env::var_os(CHILD).is_some() {
        run_jit_lane(&source("7"), true);
        return;
    }
    let row = run_jit_lane(&source("9.5"), true);
    assert_eq!(row, 0, "JIT failed at row {row}");
    let output = std::process::Command::new(std::env::current_exe().expect("test binary path"))
        .args(["--exact", "inline_generic_set_stores_a_float_and_traps_on_an_integer", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .expect("child test process must start");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "an integer store must not succeed; stderr: {stderr}");
    assert!(stderr.contains("packed [f64] array"), "stderr: {stderr}");
}

/// Seed `insert` converts an int literal into a `[f64]` receiver to a float
/// so the packed array keeps only floats (no int tag written or trapped).
#[test]
fn seed_insert_int_literal_stores_float() {
    let insert_only = run_jit(
        r#"
fn insert_on_param(p: [f64]) -> [f64]:
    return p.insert(1, -2)

fn main() -> i64:
    var xs: [f64] = [-4.0]
    val ys = xs.insert(0, 5)
    if ys.len() != 2: return 1
    if ys[0] != 5.0: return 2
    if ys[1] != -4.0: return 3
    val zs = insert_on_param(ys)
    if zs.len() != 3: return 4
    if zs[1] != -2.0: return 5
    return 0
"#,
    );
    assert_eq!(insert_only, 0, "JIT insert_only failed at row {insert_only}");

    let row = run_jit_lane(
        r#"
fn main() -> i64:
    var xs: [f64] = []
    xs.push(3)
    xs[0] = -4
    var ys = xs.insert(0, 5)
    ys[0] += 2
    if ys.len() != 2: return 1
    if ys[0] != 7.0: return 2
    if ys[1] != -4.0: return 3
    return 0
"#,
        true,
    );
    assert_eq!(row, 0, "JIT failed at row {row}");
}

/// Inlined Cranelift `[u32]`/`[u64]` typed-word writers must trap on a packed
/// `[f64]` array reached through `any` instead of silently overwriting double
/// slots (including the in-capacity fast path and hoisted-loop writers).
#[test]
fn inline_typed_word_writers_trap_on_packed_f64() {
    const CHILD: &str = "SIMPLE_F64_LANE_WORD_TRAP_CASE";
    let case_source = |case: &str| match case {
        "u32_set" => r#"
fn poke32(xs: [u32]):
    val v: u32 = 5
    xs[0] = v

fn main() -> i64:
    var c: [f64] = [3.0]
    val d: any = c
    poke32(d)
    return 0
"#,
        "u64_push_in_cap" => r#"
fn poke64(xs: [u64]):
    val v: u64 = 7
    xs.push(v)

fn main() -> i64:
    var a: [f64] = [1.0, 2.0, 3.0, 4.0]
    a.pop()
    a.pop()
    val b: any = a
    poke64(b)
    return 0
"#,
        "u64_push_loop" => r#"
fn poke64_loop(xs: [u64]):
    var i: u64 = 0
    while i < 4:
        xs.push(i)
        i = i + 1

fn main() -> i64:
    var a: [f64] = [1.0, 2.0]
    val b: any = a
    poke64_loop(b)
    return 0
"#,
        other => panic!("unknown case {other}"),
    };
    if let Ok(case) = std::env::var(CHILD) {
        let ast = Parser::new(case_source(&case)).parse().expect("source must parse for JIT");
        let hir_module = hir::lower_lenient(&ast).expect("source must lower to HIR");
        let mir_module = mir::lower_to_mir_with_word_lane(&hir_module, true).expect("source must lower to MIR");
        let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
        jit.compile_module(&mir_module).expect("MIR must compile");
        unsafe {
            jit.call_i64_void("main").expect("main must execute");
        }
        return;
    }
    for case in ["u32_set", "u64_push_in_cap", "u64_push_loop"] {
        let output = std::process::Command::new(std::env::current_exe().expect("test binary path"))
            .args(["--exact", "inline_typed_word_writers_trap_on_packed_f64", "--nocapture"])
            .env(CHILD, case)
            .output()
            .expect("child test process must start");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(70), "{case}: status {:?}: {stderr}", output.status);
        assert!(stderr.contains("packed [f64] array"), "{case}: stderr: {stderr}");
    }
}
