//! Replacing an isolated holder must retire its old snapshot, but never
//! release a buffer still reachable through another holder.
use simple_compiler::{codegen::JitCompiler, hir, mir};
use simple_parser::Parser;
use simple_runtime::value::heap::rt_heap_aux_live_bytes;

fn run(source: &str) -> (i64, i64) {
    let ast = Parser::new(source).parse().unwrap();
    let hir = hir::lower(&ast).unwrap();
    let module = mir::lower_to_mir_jit(&hir).unwrap();
    let mut jit = JitCompiler::new_static().unwrap();
    jit.compile_module(&module).unwrap();
    let before = rt_heap_aux_live_bytes();
    let result = unsafe { jit.call_i64_void("main").unwrap() };
    (result, rt_heap_aux_live_bytes() - before)
}

#[test]
fn isolated_snapshot_replacement() {
    let (answer, retained) = run(r#"
struct Holder:
    buf: [i64]
    n: i64

fn main() -> i64:
    var b = [0; 4096]
    var st = Holder(buf: [0], n: 0)
    for i in 0..2048:
        b[0] = i
        st = Holder(buf: b, n: i)
    b[0] = 77
    st.n + st.buf[0]
"#);
    assert_eq!(answer, 4094);
    eprintln!("retained aux bytes = {retained}");
    // 2048 unreleased snapshots cost 64 MiB. Allow the final holder and
    // unrelated small allocations while rejecting retained array payloads.
    assert!(retained < 4 * 1024 * 1024);
}

#[test]
fn escaped_snapshot_outlives_replacement() {
    let (answer, _) = run(r#"
struct Holder:
    buf: [i64]
    n: i64

fn main() -> i64:
    var source = [7, 8]
    var h = Holder(buf: source, n: 1)
    val saved = [h.buf]
    source[0] = 35
    h = Holder(buf: source, n: 2)
    source[0] = 99
    saved[0][0] + h.buf[0]
"#);
    assert_eq!(answer, 42);
}

#[test]
fn conditional_replacement_reads_old_value_before_releasing_fields() {
    let (answer, _) = run(r#"
struct Pair:
    left: [i64]
    right: [i64]
    n: i64

fn main() -> i64:
    var src = [0, 1]
    var h = Pair(left: [2], right: [3], n: 0)
    for i in 0..8:
        src[0] = i
        if i % 2 == 0:
            h = Pair(left: src, right: src, n: h.left[0] + h.right[0])
    h.left[0] + h.right[0] + h.n
"#);
    assert_eq!(answer, 20);
}

#[test]
fn self_referencing_field_is_not_retired_on_replacement() {
    let (answer, _) = run(r#"
struct Holder:
    buf: [i64]
    n: i64

fn main() -> i64:
    var src = [42]
    var h = Holder(buf: src, n: 0)
    src[0] = 0
    h = Holder(buf: h.buf, n: 1)
    h.buf[0]
"#);
    assert_eq!(answer, 42);
}

#[test]
fn direct_field_store_does_not_gain_snapshot_release() {
    let src = r#"
struct Holder:
    buf: [i64]
    n: i64

fn main() -> i64:
    var src = [7]
    var h = Holder(buf: src, n: 0)
    src[0] = 9
    h.buf = [42]
    h.buf[0]
"#;
    let ast = Parser::new(src).parse().unwrap();
    let hir = hir::lower(&ast).unwrap();
    let module = mir::lower_to_mir_jit(&hir).unwrap();
    let main = module.functions.iter().find(|f| f.name == "main").unwrap();
    let blocks = format!("{:?}", main.blocks);
    assert!(blocks.contains("rt_array_copy"));
    assert!(!blocks.contains("rt_array_free"), "{blocks}");
}

#[test]
fn multiple_snapshots_remain_bounded_across_conditional_stores() {
    let (value, bytes) = run(r#"
struct Pair:
    a: [i64]
    b: [i64]

fn main() -> i64:
    var data = [0; 1024]
    var p = Pair(a: [1], b: [2])
    for i in 0..1024:
        data[0] = i
        if i % 2 == 1:
            p = Pair(a: data, b: data)
    data[0] = 99
    p.a[0] + p.b[0]
"#);
    assert_eq!(value, 2046);
    assert!(bytes < 1024 * 1024, "retained {bytes} bytes");
}

#[test]
fn escaped_whole_holder_keeps_its_snapshot() {
    let (answer, _) = run(r#"
struct Holder:
    buf: [i64]
    n: i64

fn main() -> i64:
    var data = [11]
    var h = Holder(buf: data, n: 1)
    val saved = [h]
    data[0] = 31
    h = Holder(buf: data, n: 2)
    data[0] = 99
    saved[0].buf[0] + h.buf[0]
"#);
    assert_eq!(answer, 42);
}

#[test]
fn scalar_projection_of_temporary_does_not_retain_array_snapshots() {
    let (answer, retained) = run(r#"
struct Holder:
    buf: [i64]
    n: i64

fn peek(s: Holder) -> i64:
    s.n

fn main() -> i64:
    var b = [0; 4096]
    var total: i64 = 0
    for i in 0..2048:
        val n = peek(Holder(buf: b, n: i))
        b[0] = n
        total = total + b[0]
    total
"#);
    assert_eq!(answer, 2_096_128);
    // Copying on each call retains 64 MiB, excluding small holder allocations.
    assert!(retained < 4 * 1024 * 1024, "retained {retained} bytes");
}
