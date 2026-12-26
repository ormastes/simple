use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn empty_u8_array_pop_bound_to_local_coalesces_to_default() {
    let src = r#"
fn main() -> i64:
    var e: [u8] = []
    val o = e.pop()
    val got = o ?? 9u8
    if got != 9u8:
        return 1
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn nonempty_u8_array_pop_bound_to_local_preserves_value_and_sentinel_three() {
    let src = r#"
fn main() -> i64:
    var a: [u8] = [42u8]
    val o1 = a.pop()
    if (o1 ?? 9u8) != 42u8:
        return 1
    var b: [u8] = [3u8]
    val o2 = b.pop()
    if (o2 ?? 9u8) != 3u8:
        return 2
    if (b.pop() ?? 9u8) != 9u8:
        return 3
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn u8_pop_with_explicit_optional_annotation_and_reassignment() {
    let src = r#"
fn main() -> i64:
    var e: [u8] = []
    val o1: u8? = e.pop()
    if (o1 ?? 9u8) != 9u8:
        return 1
    var o2: u8? = nil
    o2 = e.pop()
    if (o2 ?? 9u8) != 9u8:
        return 2
    var x: [u8] = [3u8]
    o2 = x.pop()
    if (o2 ?? 9u8) != 3u8:
        return 3
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn narrow_u8_optional_if_else_nil_preserves_present_and_nil() {
    let src = r#"
fn id(n: i64) -> i64:
    n

fn main() -> i64:
    val h: u8? = if id(1) == 1: id(300) else: nil
    val i: u8? = if id(1) == 2: id(300) else: nil
    if ((h ?? 9u8) as i64) != 44:
        return 1
    if ((i ?? 9u8) as i64) != 9:
        return 2
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn all_integer_widths_pop_bound_to_local_coalesce_correctly() {
    let src = r#"
fn main() -> i64:
    var ei8: [i8] = []
    val oi8 = ei8.pop()
    if (oi8 ?? 9i8) != 9i8: return 1
    var pi8: [i8] = [3i8]
    val p_i8 = pi8.pop()
    if (p_i8 ?? 9i8) != 3i8: return 2

    var eu16: [u16] = []
    val ou16 = eu16.pop()
    if (ou16 ?? 9u16) != 9u16: return 3
    var pu16: [u16] = [3u16]
    val p_u16 = pu16.pop()
    if (p_u16 ?? 9u16) != 3u16: return 4

    var ei16: [i16] = []
    val oi16 = ei16.pop()
    if (oi16 ?? 9i16) != 9i16: return 5
    var pi16: [i16] = [3i16]
    val p_i16 = pi16.pop()
    if (p_i16 ?? 9i16) != 3i16: return 6

    var eu32: [u32] = []
    val ou32 = eu32.pop()
    if (ou32 ?? 9u32) != 9u32: return 7
    var pu32: [u32] = [3u32]
    val p_u32 = pu32.pop()
    if (p_u32 ?? 9u32) != 3u32: return 8

    var ei32: [i32] = []
    val oi32 = ei32.pop()
    if (oi32 ?? 9i32) != 9i32: return 9
    var pi32: [i32] = [3i32]
    val p_i32 = pi32.pop()
    if (p_i32 ?? 9i32) != 3i32: return 10

    var ei64: [i64] = []
    val oi64 = ei64.pop()
    if (oi64 ?? 9) != 9: return 11
    var pi64: [i64] = [3]
    val p_i64 = pi64.pop()
    if (p_i64 ?? 9) != 3: return 12

    var eu64: [u64] = []
    val ou64 = eu64.pop()
    if (ou64 ?? 9u64) != 9u64: return 13
    var pu64: [u64] = [3u64]
    val p_u64 = pu64.pop()
    if (p_u64 ?? 9u64) != 3u64: return 14
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn var_pop_optional_and_bare_scalar_pop_coexist_without_w1003() {
    let src = r#"
class FakeStack:
    value: i64
    me pop() -> i64:
        self.value

fn main() -> i64:
    var e: [u8] = []
    var o = e.pop()
    if (o ?? 9u8) != 9u8: return 1

    var a = [1, 2, 3]
    val p = a.pop()
    if p * 10 + a.len() != 32: return 2

    var unused_stack = [10, 20]
    var dummy = unused_stack.pop()
    dummy = 0
    if dummy != 0: return 3

    var s = FakeStack(value: 7)
    val sv = s.pop()
    if sv != 7: return 4

    # An empty e2 stops here (decision 21): stop_pop_annotated.spl.
    var e2: [u8] = [7u8]
    val o_expl: u8 = e2.pop()
    if o_expl != 7u8: return 5
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn pop_optional_if_val_match_unwrap_and_wide_u64_assign() {
    let src = r#"
class PlainHolder:
    val_i: i64

fn main() -> i64:
    var a: [u8] = [42u8]
    val o1 = a.pop()
    var got1 = 0u8
    if val v = o1:
        got1 = v
    if got1 != 42u8: return 1

    # Sentinel 3u8 must enter if val and bind 3u8 (not treated as RT_NIL).
    var s3: [u8] = [3u8]
    val o_s3 = s3.pop()
    var got_s3 = 99u8
    if val v = o_s3:
        got_s3 = v
    if got_s3 != 3u8: return 2

    # Empty [u8] must NOT enter if val (must not unbox RT_NIL=3 to 0u8).
    var empty: [u8] = []
    val o_empty = empty.pop()
    var entered_empty = false
    if val v = o_empty:
        entered_empty = true
    if entered_empty: return 3

    # elif val with sentinel 3u8.
    var s3b: [u8] = [3u8]
    val o_elif = s3b.pop()
    var got_elif = 0u8
    if false:
        got_elif = 1u8
    elif val v = o_elif:
        got_elif = v
    if got_elif != 3u8: return 4

    var b: [u8] = []
    val o2 = b.pop()
    val got2 = match o2:
        case Some(v): v
        case None: 9u8
    if got2 != 9u8: return 5

    var m3: [u8] = [3u8]
    val om3 = m3.pop()
    val got_m3 = match om3:
        case Some(v): v
        case None: 9u8
    if got_m3 != 3u8: return 6

    var c: [u8] = [7u8]
    val o3 = c.pop()
    if o3.unwrap() != 7u8: return 7

    var ce: [u8] = [3u8]
    val oe = ce.pop()
    if oe.expect("present") != 3u8: return 8

    var wu: [u64] = [9223372036854775808u64]
    var ow: u64? = nil
    ow = wu.pop()
    if (ow ?? 0u64) != 9223372036854775808u64: return 9

    # Fail-closed scanner: bare use inside StructInit prevents optionalizing.
    var xs: [i64] = [11]
    val o_bare = xs.pop()
    var held = 0
    if o_bare != nil:
        val h = PlainHolder(val_i: o_bare)
        held = h.val_i
    if held != 11: return 10

    # Unrelated break and for-range later in the same block must NOT disable optionalization.
    var loop_e: [u8] = []
    var loop_got = 0u8
    while true:
        val ol = loop_e.pop()
        val gl = ol ?? 9u8
        loop_got = gl
        if gl == 9u8:
            break
    if loop_got != 9u8: return 11

    var range_e: [u8] = []
    val or_ = range_e.pop()
    var gr = or_ ?? 9u8
    for i in 0..3:
        gr = gr + (i as u8)
    if gr != 12u8: return 12
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn seed_jit_empty_u8_pop_fixture_prints_nine() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let fixture = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("test/fixtures/repro/rel100_p3p4_sdk/seed_jit_empty_u8_pop.spl");
    let src = std::fs::read_to_string(&fixture).expect("read seed_jit_empty_u8_pop.spl");
    let ast = Parser::new(&src).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    simple_runtime::value::rt_capture_stdout_start();
    let rc = unsafe { jit.call_i64_void("main").expect("execute main") };
    let out = simple_runtime::value::rt_capture_stdout_stop();
    assert_eq!(rc, 0);
    assert_eq!(out.trim(), "9", "stdout={out:?}");
}
