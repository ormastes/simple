//! Exercise native Cranelift without interpreter fallback.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn execute(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    execute_hir(hir)
}

fn execute_hir(hir: hir::HirModule) -> i64 {
    let mir = mir::lower_to_mir(&hir).expect("MIR");

    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn stored_arrays_keep_their_values_after_source_writes() {
    let source = r#"
struct P:
    arr: [i64]

fn wrap(a: [i64]) -> [i64]?:
    Some(a)

fn main() -> i64:
    var a = [1, 2, 3]
    a[0] = 10
    val p = P(arr: a)
    val outer = [a]
    val d = {"k": a}
    val o = wrap(a)
    var last = [0]
    last = a
    a[1] = 20
    var w = [[0, 0]]
    var r = w[0]
    r[0] = 5
    w[0] = r
    r[1] = 99
    var shown = [0]
    if val q = o:
        shown = q
    if a[1] != 20:
        return 1
    if p.arr[1] != 2:
        return 2
    if outer[0][1] != 2:
        return 3
    if d["k"][1] != 2:
        return 4
    if shown[1] != 2:
        return 5
    if last[1] != 2:
        return 6
    if w[0][1] != 0:
        return 7
    return 42
"#;
    assert_eq!(execute(source), 42);
}

#[test]
fn repeated_store_keeps_distinct_rows() {
    let source = r#"
fn main() -> i64:
    var rows = [[0], [0], [0]]
    var row = [0]
    var i = 0
    while i < 3:
        row[0] = i
        rows[i] = row
        i = i + 1
    row[0] = 9
    return rows[0][0] * 100 + rows[1][0] * 10 + rows[2][0]
"#;
    assert_eq!(execute(source), 12);
}

#[test]
fn pushed_rows_do_not_follow_later_index_writes() {
    let source = r#"
fn main() -> i64:
    var rows: [[i64]] = []
    var row = [1, 2]
    rows.push(row)
    row[1] = 9
    return rows[0][1]
"#;
    assert_eq!(execute(source), 2);
}

#[test]
fn rebinding_protects_the_source_from_destination_writes() {
    let source = r#"
fn main() -> i64:
    val source = [3, 4]
    var target = [1, 2]
    target = source
    target[1] = 0
    return source[1]
"#;
    assert_eq!(execute(source), 4);
}
#[test]
fn borrowed_parameter_keeps_snapshot() {
    let source = r#"
struct Wrap:
    items: [i64]

fn wrap_items(a: [i64]) -> Wrap:
    Wrap(items: a)

fn main() -> i64:
    var a = [1, 2]
    val w = wrap_items(a)
    a[0] = 8
    return w.items[0]
"#;
    assert_eq!(execute(source), 1);
}
#[test]
fn written_field_keeps_snapshot() {
    let source = r#"
struct Wrap:
    items: [i64]

fn main() -> i64:
    var w = Wrap(items: [1, 2])
    val rows = [w.items]
    w.items[0] = 8
    return rows[0][0]
"#;
    assert_eq!(execute(source), 1);
}
#[test]
fn nested_target_does_not_mutate_source() {
    let source = r#"
fn main() -> i64:
    val source = [3, 4]
    var rows = [source]
    rows[0][1] = 0
    return source[1]
"#;
    assert_eq!(execute(source), 4);
}

#[test]
fn modifying_a_stored_parameter_preserves_the_callers_array() {
    let source = r#"
fn f(buf: [i64]) -> [[i64]]:
    var rows = [buf]
    rows[0][0] = 9
    rows

fn main() -> i64:
    var a = [1, 2]
    val rows = f(a)
    return a[0] * 10 + rows[0][0]
"#;
    assert_eq!(execute(source), 19);
}

#[test]
fn by_value_writer_changes_the_argument_but_not_a_stored_snapshot() {
    let source = r#"
fn set_at(data: [i64], i: i64, v: i64):
    data[i] = v

fn main() -> i64:
    var a = [1, 2]
    val rows = [a]
    set_at(a, 0, 9)
    return rows[0][0] * 10 + a[0]
"#;
    // Strict HIR rejects direct index writes on a non-mut parameter
    // (W1006). The lenient seed lane still lowers this program.
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    let hir = lowerer.lower_module(&ast).expect("HIR");
    assert_eq!(execute_hir(hir), 19);
}

/// Holder paths longer than 8 steps (bug
/// seed_stored_array_planner_holder_names_blowup_2026-12-13): `m` aliases
/// `rows`, whose first element is `a`, so writing `m[0][1]` must not reach `a`.
#[test]
fn long_holder_path_through_loop_keeps_source_value() {
    let source = r#"
fn main() -> i64:
    var a = [1, 2, 3]
    val rows = [a]
    var q = [[0, 0]]
    var l = [[[[[[[[[[0, 0]]]]]]]]]]
    var i = 0
    while i < 2:
        l = [[[[[[[[q]]]]]]]]
        var m = l[0][0][0][0][0][0][0][0]
        m[0][1] = 5
        l = [[[[[[[[rows]]]]]]]]
        q = rows
        i = i + 1
    a[1]
"#;
    assert_eq!(execute(source), 2);
}

#[test]
fn long_holder_path_without_second_source_keeps_source_value() {
    let source = r#"
fn main() -> i64:
    var a = [1, 2, 3]
    val rows = [a]
    var l = [[[[[[[[[[0, 0]]]]]]]]]]
    var i = 0
    while i < 2:
        var m = l[0][0][0][0][0][0][0][0]
        m[0][1] = 5
        l = [[[[[[[[rows]]]]]]]]
        i = i + 1
    a[1]
"#;
    assert_eq!(execute(source), 2);
}

#[test]
fn store_slot_deeper_than_eight_keeps_source_value() {
    let source = r#"
fn main() -> i64:
    var a = [1, 2, 3]
    var x = [[[[[[[[[a]]]]]]]]]
    x[0][0][0][0][0][0][0][0][0][1] = 5
    a[1]
"#;
    assert_eq!(execute(source), 2);
}

fn execute_lenient(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    let hir = lowerer.lower_module(&ast).expect("HIR");
    execute_hir(hir)
}

/// A user method that writes its by-value array parameter shares the
/// caller's array (as a free function does), so a container that stored the
/// source before the call keeps the old value.
#[test]
fn method_writing_its_parameter_keeps_a_stored_snapshot() {
    let source = r#"
class Writer:
    n: i64

    fn put(data: [i64]):
        data[0] = 9

fn main() -> i64:
    var a = [1, 2]
    val rows = [a]
    val w = Writer(n: 0)
    w.put(a)
    return rows[0][0] * 10 + a[0]
"#;
    assert_eq!(execute_lenient(source), 19);
}

/// The same write reaching the holder: `w.put(rows[0])` writes the stored
/// slot, so the source must not see it.
#[test]
fn method_writing_the_holder_slot_keeps_the_source() {
    let source = r#"
class Writer:
    n: i64

    fn put(data: [i64]):
        data[0] = 9

fn main() -> i64:
    var a = [1, 2]
    val rows = [a]
    val w = Writer(n: 0)
    w.put(rows[0])
    return a[0] * 10 + rows[0][0]
"#;
    assert_eq!(execute_lenient(source), 19);
}

const PUTTER: &str = r#"
trait Putter:
    fn put(d: [i64])

class W:
    n: i64

impl Putter for W:
    fn put(d: [i64]):
        d[0] = 9
"#;

#[test]
fn trait_receiver_method_write_keeps_a_stored_snapshot() {
    let source = format!(
        "{PUTTER}
fn f(p: Putter) -> i64:
    var a = [1, 2]
    val rows = [a]
    p.put(a)
    return rows[0][0] * 10 + a[0]

fn main() -> i64:
    f(W(n: 0))
"
    );
    assert_eq!(execute_lenient(&source), 19);
}

#[test]
fn generic_receiver_method_write_keeps_a_stored_snapshot() {
    let source = format!(
        "{PUTTER}
fn g<T: Putter>(w: T) -> i64:
    var a = [1, 2]
    val rows = [a]
    w.put(a)
    return rows[0][0] * 10 + a[0]

fn main() -> i64:
    g(W(n: 0))
"
    );
    assert_eq!(execute_lenient(&source), 19);
}


#[test]
fn closure_value_write_keeps_a_stored_snapshot() {
    let source = r#"
fn poke(xs: [i64]):
    xs[0] = 9

fn main() -> i64:
    var a = [1, 2]
    val rows = [a]
    val cb = poke
    cb(a)
    return rows[0][0] * 10 + a[0]
"#;
    assert_eq!(execute_lenient(source), 19);
}

#[test]
fn extern_write_keeps_a_stored_snapshot() {
    let source = r#"
extern fn rt_array_set(arr: [any], index: i64, value: any) -> bool

fn main() -> i64:
    var a = [1, 2]
    val rows = [a]
    rt_array_set(a, 0, 9)
    return rows[0][0] * 10 + a[0]
"#;
    assert_eq!(execute_lenient(source), 19);
}

/// Fable review of the scalar-reader exemption (release_stage2_parse_rss_jump_7gb_2026-12-14):
/// a read-only parameter must not alias a buffer another argument of the SAME
/// call writes. Expected values are the tree-walk interpreter's.
#[test]
fn reader_param_does_not_alias_a_buffer_the_same_call_writes() {
    let m1 = r#"
fn addret(mut xs: [i64], ys: [i64]) -> i64:
    xs.push(9)
    xs.len() * 100 + ys.len()

fn main() -> i64:
    var b: [i64] = [1, 2]
    val r = addret(b, b)
    b.push(3)
    r
"#;
    assert_eq!(execute(m1), 302);
    let m2 = r#"
fn rdw(ys: [i64], mut xs: [i64]) -> i64:
    xs[0] = 50
    xs.push(9)
    ys[0] * 100 + ys.len()

fn main() -> i64:
    var b: [i64] = [1, 2]
    val r = rdw(b, b)
    b[1] = 7
    r
"#;
    assert_eq!(execute(m2), 102);
    let m3 = r#"
fn wr(xs: [i64], ys: [i64]) -> i64:
    xs.push(50)
    ys.len()

fn main() -> i64:
    var a: [i64] = [1, 2]
    val r = wr(a, a)
    a[1] = 7
    r
"#;
    assert_eq!(execute(m3), 2);
    let m4 = r#"
struct S:
    data: [i64]

fn g(mut s: S, ys: [i64]) -> i64:
    s.data.push(9)
    s.data[0] = 50
    ys[0] * 100 + ys.len()

fn main() -> i64:
    var a: [i64] = [1, 2]
    var s = S(data: a)
    val r = g(s, s.data)
    s.data[1] = 7
    r
"#;
    assert_eq!(execute(m4), 102);
    let m9 = r#"
struct H:
    rows: [[i64]]

fn mix(mut h: H, i: i64, ys: [i64]) -> i64:
    h.rows[i].push(9)
    ys.len()

fn main() -> i64:
    var h = H(rows: [[1, 2]])
    val r = mix(h, 0, h.rows[0])
    h.rows[0][0] = 4
    r
"#;
    assert_eq!(execute(m9), 2);
    let alias = r#"
fn addret(mut xs: [i64], ys: [i64]) -> i64:
    xs.push(9)
    xs.len() * 100 + ys.len()

fn main() -> i64:
    var b: [i64] = [1, 2]
    val c = b
    val r = addret(c, b)
    b.push(3)
    r
"#;
    assert_eq!(execute(alias), 302);
}

/// The exemption itself: a scalar reader called in a loop with the source
/// written later keeps the slice values.
#[test]
fn scalar_reader_slice_keeps_values() {
    let src = r#"
fn slice(bytes: [i64], off: i64, n: i64) -> [i64]:
    var out: [i64] = []
    var i = 0
    while i < n:
        out.push(bytes[off + i])
        i = i + 1
    out

fn main() -> i64:
    var a = [1, 2, 3, 4]
    var t = 0
    var k = 0
    while k < 3:
        val s = slice(a, k, 2)
        t = t + s[0] * 10 + s[1]
        k = k + 1
    a[0] = 100
    val s2 = slice(a, 0, 1)
    t + s2[0]
"#;
    assert_eq!(execute(src), 12 + 23 + 34 + 100);
}
