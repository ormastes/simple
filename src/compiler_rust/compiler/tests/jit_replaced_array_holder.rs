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

fn main_mir(src: &str) -> String {
    let ast = Parser::new(src).parse().unwrap();
    let hir = hir::lower(&ast).unwrap();
    let module = mir::lower_to_mir_jit(&hir).unwrap();
    let main = module.functions.iter().find(|f| f.name == "main").unwrap();
    format!("{:?}", main.blocks)
}

const NESTED: &str = r#"
struct S:
    buf: [i64]
    n: i64
struct O:
    s: S
    k: i64
"#;

const CLASS: &str = r#"
class C:
    buf: [i64]
    n: i64

    fn myself() -> C:
        self
"#;

#[test]
fn nested_inline_snapshot_replacement() {
    let (answer, retained) = run(&format!(
        "{NESTED}
fn main() -> i64:
    var b = [0; 4096]
    var o = O(s: S(buf: [0], n: 0), k: 0)
    for i in 0..2048:
        b[0] = i
        o = O(s: S(buf: b, n: i), k: i)
    b[0] = 77
    o.s.n + o.s.buf[0] + o.k
"
    ));
    assert_eq!(answer, 2047 * 3);
    // 2048 unreleased nested snapshots cost 64 MiB.
    assert!(retained < 4 * 1024 * 1024, "retained {retained} bytes");
}

#[test]
fn nested_field_writes_keep_their_buffers() {
    for store in ["o.s.buf = [50]", "o.s = S(buf: [50], n: 0)"] {
        let src = format!(
            "{NESTED}
fn main() -> i64:
    var b = [3, 4]
    var o = O(s: S(buf: [1], n: 0), k: 0)
    for i in 0..4:
        b[0] = i
        o = O(s: S(buf: b, n: i), k: i)
        {store}
    o.s.buf[0]
"
        );
        assert!(!main_mir(&src).contains("rt_array_free"), "{store}");
        assert_eq!(run(&src).0, 50, "{store}");
    }
}

#[test]
fn nested_reads_before_replacement_keep_their_values() {
    for (bind, read) in [
        ("val x = o.s.buf", "x[0]"),
        ("val x = [o.s.buf]", "x[0][0]"),
        ("val x = o", "x.s.buf[0]"),
        ("val x = \\: o.s.buf[0]", "x()"),
    ] {
        let src = format!(
            "{NESTED}
fn main() -> i64:
    var b = [1, 2]
    var o = O(s: S(buf: [0], n: 0), k: 0)
    o = O(s: S(buf: b, n: 1), k: 1)
    {bind}
    b[0] = 5
    o = O(s: S(buf: b, n: 2), k: 2)
    b[0] = 9
    {read} * 10 + o.s.buf[0]
"
        );
        // Every binding, the by-value capture included, keeps the old buffer
        // (1); the interpreter prints the same.
        assert_eq!(run(&src).0, 15, "{bind}");
    }
}

#[test]
fn nested_self_reference_and_growth() {
    let (answer, _) = run(&format!(
        "{NESTED}
fn main() -> i64:
    var b = [42]
    var o = O(s: S(buf: b, n: 0), k: 0)
    b[0] = 0
    o = O(s: S(buf: o.s.buf, n: 1), k: 1)
    var t = 0
    for i in 0..6:
        b[0] = i
        o = O(s: S(buf: b, n: o.s.buf[0] + o.s.n), k: i)
        o.s.buf.push(i)
        t = t + o.s.buf.len()
    t * 100 + o.s.buf[0]
"
    ));
    assert_eq!(answer, 1205);
}

#[test]
fn class_snapshot_replacement() {
    let (answer, retained) = run(&format!(
        "{CLASS}
fn main() -> i64:
    var b = [0; 4096]
    var c = C(buf: [0], n: 0)
    for i in 0..2048:
        b[0] = i
        c = C(buf: b, n: i)
    b[0] = 77
    c.n + c.buf[0]
"
    ));
    assert_eq!(answer, 4094);
    assert!(retained < 4 * 1024 * 1024, "retained {retained} bytes");
}

#[test]
fn class_references_before_replacement_keep_their_values() {
    for (bind, read) in [
        ("val x = c.buf", "x[0]"),
        ("val x = c", "x.buf[0]"),
        ("val x = c.myself()", "x.buf[0]"),
        ("val x = [c]", "x[0].buf[0]"),
        ("val x = \\: c.buf[0]", "x()"),
    ] {
        let src = format!(
            "{CLASS}
fn main() -> i64:
    var b = [1, 2]
    var c = C(buf: [0], n: 0)
    c = C(buf: b, n: 1)
    {bind}
    b[0] = 5
    c = C(buf: b, n: 2)
    b[0] = 9
    {read} * 10 + c.buf[0]
"
        );
        // Every binding, the by-value capture included, keeps the old buffer
        // (1); the interpreter prints the same.
        assert_eq!(run(&src).0, 15, "{bind}");
    }
}

#[test]
fn plain_local_snapshot_overwrite() {
    let (answer, retained) = run(r#"
fn main() -> i64:
    var b = [0; 4096]
    var h = [0]
    for i in 0..2048:
        b[0] = i
        h = b
    b[0] = 77
    h[0] + b[0]
"#);
    assert_eq!(answer, 2047 + 77);
    assert!(retained < 4 * 1024 * 1024, "retained {retained} bytes");
}

#[test]
fn plain_local_escapes_keep_their_values() {
    for (bind, read) in [
        ("val x = h", "x[0]"),
        ("val x = [h]", "x[0][0]"),
        ("val x = \\: h[0]", "x()"),
    ] {
        let src = format!(
            "
fn main() -> i64:
    var b = [1, 2]
    var h = [0]
    h = b
    {bind}
    b[0] = 5
    h = b
    b[0] = 9
    {read} * 10 + h[0]
"
        );
        // Every binding, the by-value capture included, keeps the old buffer
        // (1); the interpreter prints the same.
        assert_eq!(run(&src).0, 15, "{bind}");
    }
    let (answer, _) = run(r#"
fn id(x: [i64]) -> [i64]:
    x

fn main() -> i64:
    var b = [1, 2]
    var h = [0]
    var t = 0
    for i in 0..6:
        b[0] = i
        if i % 2 == 0:
            h = b
        t = t + h[0]
        h = h
    h = id(b)
    b[0] = 9
    t * 10 + h[0]
"#);
    assert_eq!(answer, 125);
}

#[test]
fn mixed_nested_snapshot_keeps_direct_field_store_release() {
    // A nested snapshot must not take the holder off the direct field-store
    // release path (`field_release_structs`): each `o.arr = ..` still frees
    // the replaced buffer.
    let (answer, retained) = run(r#"
struct S:
    buf: [i64]
    n: i64
struct O:
    arr: [i64]
    s: S

fn main() -> i64:
    var b = [1, 2]
    var o = O(arr: [0], s: S(buf: b, n: 0))
    b[0] = 5
    for i in 0..2048:
        o.arr = [i; 4096]
    o.arr[0] * 10 + o.s.buf[0]
"#);
    assert_eq!(answer, 20471);
    assert!(retained < 4 * 1024 * 1024, "retained {retained} bytes");
}
