//! MIR-shape pins for `stored_array_copy.rs` (bug
//! seed_shares_stored_arrays_value_semantics_2026-12-13).
//!
//! An array local stored into a container or rebound gets a private
//! `rt_array_copy` only when the source or the new holder may be written in
//! place afterwards. The copy is never freed on the JIT lane, so every shape
//! where sharing is unobservable must keep lowering with no copy.

use super::common::*;
use crate::mir::{CallTarget, MirInst};

fn copies_in(source: &str, function: &str) -> usize {
    let mir = compile_to_mir(source).expect("source must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| {
            matches!(i, MirInst::Call { target, .. }
                if target == &CallTarget::from_name("rt_array_copy")
                    || target.name().contains("__spl_copy_container_ty_"))
        })
        .count()
}

fn deep_copies_in(source: &str, function: &str) -> usize {
    let mir = compile_to_mir(source).expect("source must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name().contains("__spl_copy_container_ty_")))
        .count()
}

fn agg_copies_in(source: &str, function: &str) -> usize {
    let mir = compile_to_mir(source).expect("source must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count()
}

const P: &str = "struct P:\n    arr: [i64]\n    n: i64\n\n";

fn with_p(body: &str) -> String {
    format!("{P}{body}")
}

#[test]
fn struct_field_store_then_source_write_copies() {
    let src =
        with_p("fn f() -> i64:\n    var a = [1, 2, 3]\n    val p = P(arr: a, n: 0)\n    a[1] = 20\n    p.arr[1]\n");
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn array_dict_and_some_stores_then_source_write_copy() {
    let src = "fn f() -> i64:
    var a = [1, 2, 3]
    val outer = [a]
    val d = {\"k\": a}
    val o = Some(a)
    a[1] = 20
    outer[0][1] + d[\"k\"][1] + o.unwrap()[1]
";
    assert_eq!(copies_in(src, "f"), 3);
}

#[test]
fn rebinding_and_index_store_copy_when_written_later() {
    let src = "fn f() -> i64:
    var a = [1, 2, 3]
    var last = [0]
    last = a
    a[1] = 20
    var w = [[0, 0]]
    var r = w[0]
    w[0] = r
    r[1] = 99
    var dst = [0]
    dst = a
    dst[0] = 7
    last[1] + w[0][1] + a[0]
";
    // `last = a`, `w[0] = r`, `dst = a`, plus the existing `var r = w[0]` Let copy.
    assert_eq!(copies_in(src, "f"), 4);
}

/// A store inside a loop of an outer source that is written in the loop
/// copies (the write probe scans the enclosing loop body).
#[test]
fn store_in_loop_of_written_outer_source_copies() {
    let src = with_p(
        "fn f() -> i64:
    var b = [1, 2, 3]
    var q = P(arr: [0], n: 0)
    for i in 0..3:
        b[0] = i
        q = P(arr: b, n: i)
    q.arr[0]
",
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn reused_unwritten_buffer_in_loop_keeps_no_copy() {
    let src = with_p(
        "fn f() -> i64:
    var b = [0; 64]
    var st = P(arr: [0], n: 0)
    for i in 0..100:
        st = P(arr: b, n: i)
        val o = Some(b)
        val outer = [b]
    st.n
",
    );
    assert_eq!(copies_in(&src, "f"), 0);
}

#[test]
fn double_buffer_redeclared_each_iteration_keeps_no_copy() {
    let src = "fn f() -> i64:
    var cur = [0; 64]
    for it in 0..10:
        var next = [0; 64]
        for k in 0..64:
            next[k] = cur[k] + 1
        cur = next
    cur[0]
";
    assert_eq!(copies_in(src, "f"), 0);
}

#[test]
fn stored_parameter_keeps_base_aliasing() {
    let src = with_p("fn mk(buf: [i64], n: i64) -> P:\n    P(arr: buf, n: n)\n");
    assert_eq!(copies_in(&src, "mk"), 0);
}

#[test]
fn argument_to_retaining_callee_copies_when_caller_writes_later() {
    let src = "fn wrap(a: [i64]) -> [i64]?:
    Some(a)

fn f() -> i64:
    var a = [1, 2, 3]
    val o = wrap(a)
    a[1] = 20
    o.unwrap()[1]
";
    assert_eq!(copies_in(src, "f"), 1);
}

#[test]
fn argument_to_mut_parameter_stays_an_alias() {
    let src = "fn set_first(mut xs: [i64]):
    xs[0] = 9

fn f() -> i64:
    var a = [1, 2, 3]
    set_first(a)
    a[1] = 20
    a[0]
";
    assert_eq!(copies_in(src, "f"), 0);
}

/// `r.arr = r.arr + [5]` through `&mut` was lost: the callee reads the list field, so
/// the caller handed it a private copy of the struct.
#[test]
fn argument_to_mut_reference_parameter_stays_an_alias() {
    for body in ["r.arr = r.arr + [5]", "val t = r.arr\n    r.arr = [8]\n    r.n = t.len()"] {
        let src = with_p(&format!(
            "fn grow(r: &mut P):\n    {body}\n\nfn f() -> i64:\n    var p = P(arr: [1], n: 0)\n    grow(p)\n    p.arr.push(2)\n    p.arr.len()\n"
        ));
        assert_eq!((agg_copies_in(&src, "f"), copies_in(&src, "f")), (0, 0), "{body}");
    }
    let swap = with_p("fn swap(a: &mut P, b: &mut P):\n    val t = a.arr\n    a.arr = b.arr\n    b.arr = t\n\nfn f() -> i64:\n    var p = P(arr: [1], n: 0)\n    var q = P(arr: [2], n: 0)\n    swap(p, q)\n    p.arr[0] = 5\n    q.arr[0]\n");
    assert_eq!(agg_copies_in(&swap, "f"), 0);
    // COUNTERPART: a plain parameter still gets its copy.
    let plain = with_p("fn keep(r: P) -> P:\n    r\n\nfn f() -> i64:\n    var p = P(arr: [1], n: 0)\n    val k = keep(p)\n    p.arr[0] = 5\n    k.arr[0]\n");
    assert!(agg_copies_in(&plain, "f") + agg_copies_in(&plain, "keep") > 0);
}

#[test]
fn field_source_copies_only_when_written_through_an_index() {
    let written = with_p("fn f() -> i64:\n    var st = P(arr: [1, 2], n: 0)\n    val outer = [st.arr]\n    st.arr[0] = 5\n    outer[0][0]\n");
    assert_eq!(copies_in(&written, "f"), 1);
    let replaced = with_p("fn f() -> i64:\n    var st = P(arr: [1, 2], n: 0)\n    val outer = [st.arr]\n    st.arr = [7]\n    outer[0][0]\n");
    assert_eq!(copies_in(&replaced, "f"), 0);
}

/// A callee that writes its parameter in place shares the caller's array, as
/// the tree-walk interpreter does (`packed_array_hardening.spl`: `push_to`).
#[test]
fn argument_to_writing_callee_stays_an_alias() {
    let src = "fn push_to(data: [i64], v: i64):
    data.push(v)

fn f() -> i64:
    var a = [1, 2, 3]
    push_to(a, 56)
    a[1] = 20
    a[0]
";
    assert_eq!(copies_in(src, "f"), 0);
}

/// Review rss1: a helper called 65,536 times from a loop stores its parameter
/// and then only READS it (`b.sum()`); a copy there is never freed
/// (23.7 MB -> 2.14 GB).
#[test]
fn stored_parameter_then_read_by_method_keeps_no_copy() {
    let src = with_p("fn mk(b: [i64], i: i64) -> i64:\n    val st = P(arr: b, n: i)\n    st.n + b.sum()\n");
    assert_eq!(copies_in(&src, "mk"), 0);
}

/// Review rss2: comparing the source with the holder is a read.
#[test]
fn stored_parameter_then_compared_keeps_no_copy() {
    let src = with_p(
        "fn mk(b: [i64], i: i64) -> i64:
    val st = P(arr: b, n: i)
    if b == st.arr:
        return st.n
    st.n + 1
",
    );
    assert_eq!(copies_in(&src, "mk"), 0);
}

/// `val p2 = P(arr: a2); b2 = a2; b2[0] = 9`: the rebinding holder writes a
/// buffer another container already holds, so the rebinding copies.
#[test]
fn rebinding_holder_written_while_another_container_holds_the_source_copies() {
    let src = with_p(
        "fn f() -> i64:
    var a2 = [1, 2, 3]
    val p2 = P(arr: a2, n: 0)
    var b2 = [0]
    b2 = a2
    b2[0] = 9
    p2.arr[0]
",
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

/// A struct holder bound to another name (`var q3 = p3`) shares the array
/// it holds (shallow struct copy), so a write through `q3` copies the source.
#[test]
fn struct_holder_rebound_then_written_copies_the_source() {
    let bound = with_p(
        "fn f() -> i64:
    var a3 = [1, 2, 3]
    val p3 = P(arr: a3, n: 0)
    var q3 = p3
    q3.arr[0] = 9
    a3[0]
",
    );
    assert_eq!(copies_in(&bound, "f"), 1);
}

/// Re-review w_lit_store: storing a parameter into literals and element
/// slots, with nothing written afterwards (4.24 GB at 65,536 calls).
#[test]
fn parameter_stored_into_literal_and_slot_keeps_no_copy() {
    let src = "fn mk(b: [i64], i: i64) -> i64:
    var r2: [[i64]] = [b, b]
    r2[0] = b
    r2[1].len() + i
";
    assert_eq!(copies_in(src, "mk"), 0);
}

/// Re-review w_s_clo: a read-only closure capture is not a write.
#[test]
fn stored_parameter_captured_read_only_keeps_no_copy() {
    let src = with_p(
        "fn mk(b: [i64], i: i64) -> i64:
    val st = P(arr: b, n: i)
    val f = \\x: b.len() + x
    f(st.n)
",
    );
    assert_eq!(copies_in(&src, "mk"), 0);
}

/// Re-review x_s_rd_rdf: passing the source or the holder's field to a
/// non-`mut` reader is not a write.
#[test]
fn stored_parameter_passed_to_reader_keeps_no_copy() {
    let src = with_p(
        "fn rd(x: [i64]) -> i64:
    x[0] + x.len()

fn mk(b: [i64], i: i64) -> i64:
    val st = P(arr: b, n: i)
    st.n + rd(b) + rd(st.arr)
",
    );
    assert_eq!(copies_in(&src, "mk"), 0);
}

/// sem2 u3: `rows.push(a3); a3[0] = 9` copies the pushed array.
#[test]
fn pushed_array_then_written_copies() {
    let src = "fn f() -> i64:
    var a3 = [1, 2, 3]
    var rows: [[i64]] = []
    rows.push(a3)
    a3[0] = 9
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

/// Re-review h_otherfield: writing a DIFFERENT field of the holder does not
/// write the stored buffer (27 MB deployed vs 678 MB at 20k calls).
#[test]
fn holder_other_field_written_keeps_no_copy() {
    let src = "struct S2:
    buf: [i64]
    log: [i64]

fn h(a: [i64], i: i64) -> i64:
    var st = S2(buf: a, log: [])
    st.log.push(i)
    a.len() + st.log.len()
";
    assert_eq!(copies_in(src, "h"), 0);
    let same = "struct S2:
    buf: [i64]
    log: [i64]

fn h(a: [i64], i: i64) -> i64:
    var st = S2(buf: a, log: [])
    st.buf.push(i)
    a.len() + st.buf.len()
";
    assert_eq!(copies_in(same, "h"), 1);
}

/// Re-review h_srcfield: writing a different field of the SOURCE's owner.
#[test]
fn source_owner_other_field_written_keeps_no_copy() {
    let src = "struct St:
    data: [i64]
    log: [i64]

struct Row:
    data: [i64]

fn h(mut st: St, i: i64) -> i64:
    val row = Row(data: st.data)
    st.log.push(i)
    row.data.len()
";
    assert_eq!(copies_in(src, "h"), 0);
}

/// h_tempdead: the only use of this literal reads its independent i64 field.
#[test]
fn literal_passed_to_scalar_projection_needs_no_snapshot() {
    let src = with_p(
        "fn peek(s: P) -> i64:
    s.n

fn h(i: i64) -> i64:
    var a = [0, 0, 0]
    val n = peek(P(arr: a, n: i))
    a[0] = n
    a[0]
",
    );
    assert_eq!(copies_in(&src, "h"), 0);
}

#[test]
fn scalar_result_alone_does_not_prove_a_dead_temporary() {
    for body in ["s.arr[0]", "read_n(s)", "s.n + 1"] {
        let src = with_p(&format!(
            "fn read_n(s: P) -> i64:
    s.n

fn inspect(s: P) -> i64:
    {body}

fn h(i: i64) -> i64:
    var a = [0, 0, 0]
    val n = inspect(P(arr: a, n: i))
    a[0] = n
    a[0]
"
        ));
        assert_eq!(copies_in(&src, "h"), 1, "{body}");
    }
}

/// rv3 d2 / d4 / d5: a callee that returns or keeps the stored array must
/// see the value from before the later write: each store copies.
#[test]
fn escaping_projection_callees_copy_the_stored_source() {
    let get = with_p(
        "fn get(s: P) -> [i64]:
    s.arr

fn f() -> i64:
    var c = [1, 2, 3]
    val g = get(P(arr: c, n: 0))
    c[0] = 9
    g[0]
",
    );
    assert_eq!(copies_in(&get, "f"), 1);
    let keep = with_p(
        "fn keep(s: P, out: [[i64]]) -> i64:
    out.push(s.arr)
    s.n

fn f() -> i64:
    var e = [1, 2, 3]
    var out: [[i64]] = []
    val kn = keep(P(arr: e, n: 0), out)
    e[0] = 9
    kn
",
    );
    assert_eq!(copies_in(&keep, "f"), 1);
    let first = "fn first(xs: [[i64]]) -> [i64]:
    xs[0]

fn f() -> i64:
    var a = [1, 2, 3]
    val ff = first([a])
    a[0] = 9
    ff[0]
";
    assert_eq!(copies_in(first, "f"), 1);
}

/// rv3 n_nested_other: a nested literal's slot is its real path
/// (`st.inner.buf`), so writing `st.inner.log` is not a write of it
/// (28 MB deployed vs 679 MB).
#[test]
fn nested_literal_other_field_written_keeps_no_copy() {
    let src = "struct In:
    buf: [i64]
    log: [i64]

struct Out:
    inner: In
    n: i64

fn h(a: [i64], i: i64) -> i64:
    var st = Out(inner: In(buf: a, log: []), n: 0)
    st.inner.log.push(i)
    st.n = i
    a.len() + st.inner.log.len()
";
    assert_eq!(copies_in(src, "h"), 0);
    let same = "struct In:
    buf: [i64]
    log: [i64]

struct Out:
    inner: In
    n: i64

fn h(a: [i64], i: i64) -> i64:
    var st = Out(inner: In(buf: a, log: []), n: 0)
    st.inner.buf[0] = 9
    a.len()
";
    assert_eq!(copies_in(same, "h"), 1);
}

/// rv3 n7: a holder bound to another name after the store (`rows2 = rows`)
/// shares what it holds, so a write through the new name counts.
#[test]
fn holder_rebound_then_written_copies_the_source() {
    let src = "fn f() -> i64:
    var g = [1, 2, 3]
    var rows: [[i64]] = [g]
    var rows2 = rows
    rows2[0][0] = 9
    g[0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

/// review7 p2: holder aliases are tracked transitively (`r2 = rows;
/// r3 = r2`), through reassignment, through a call that takes the holder
/// (`first(rows)`), and for a `push` holder; a write through any of them
/// copies the stored source.
#[test]
fn transitive_holder_aliases_copy_the_source() {
    let cases = [
        "fn f() -> i64:
    var c = [1, 2, 3]
    var rows: [[i64]] = [c]
    var r2 = rows
    var r3 = r2
    r3[0][0] = 9
    c[0]
",
        "fn f() -> i64:
    var c = [1, 2, 3]
    var rows: [[i64]] = [c]
    var r2 = rows
    var r3 = r2
    r3[0].push(4)
    c.len()
",
        "fn f() -> i64:
    var c = [1, 2, 3]
    var rows: [[i64]] = [c]
    var r2: [[i64]] = []
    var r3: [[i64]] = []
    r2 = rows
    r3 = r2
    r3[0][0] = 9
    c[0]
",
        "fn first(r: [[i64]]) -> [[i64]]:
    r

fn f() -> i64:
    var c = [1, 2, 3]
    var rows: [[i64]] = [c]
    var r2 = first(rows)
    r2[0][0] = 9
    c[0]
",
        "fn f() -> i64:
    var c = [1, 2, 3]
    var rows: [[i64]] = []
    rows.push(c)
    var r2 = rows
    var r3 = r2
    r3[0][0] = 9
    c[0]
",
    ];
    for src in cases {
        assert_eq!(copies_in(src, "f"), 1, "{src}");
    }
    let s = with_p(
        "fn f() -> i64:
    var c = [1, 2, 3]
    var s = P(arr: c, n: 0)
    var al = s
    var al2 = al
    al2.arr[0] = 9
    c[0]
",
    );
    assert_eq!(copies_in(&s, "f"), 1);
}

/// review8 n1 / n4 / n5: a holder stored into a struct field (directly or
/// through a call returning the struct), then written through the struct or
/// a projection of it, still reaches the source: the `[a]` store copies.
#[test]
fn holder_stored_into_struct_field_then_written_copies_the_source() {
    const H: &str = "struct H:\n    rows: [[i64]]\n    n: i64\n\n";
    let n1 = format!(
        "{H}fn f() -> i64:
    var a = [1, 2, 3]
    var rows: [[i64]] = [a]
    var h = H(rows: rows, n: 0)
    h.rows[0][0] = 9
    a[0]
"
    );
    let n4 = format!(
        "{H}fn f() -> i64:
    var a = [1, 2, 3]
    var rows: [[i64]] = [a]
    var h = H(rows: rows, n: 0)
    var r3 = h.rows
    r3[0][0] = 9
    a[0]
"
    );
    let n5 = format!(
        "{H}fn mk(r: [[i64]]) -> H:
    H(rows: r, n: 1)

fn f() -> i64:
    var a = [1, 2, 3]
    var rows: [[i64]] = [a]
    var h = mk(rows)
    h.rows[0][0] = 9
    a[0]
"
    );
    for src in [n1, n4, n5] {
        assert!(copies_in(&src, "f") >= 1, "{src}");
    }
    let untouched = format!(
        "{H}fn f() -> i64:
    var a = [1, 2, 3]
    var rows: [[i64]] = [a]
    var h = H(rows: rows, n: 0)
    h.n = 4
    a[0] + h.rows.len()
"
    );
    assert_eq!(copies_in(&untouched, "f"), 0);
}

#[test]
fn holder_write_is_visible_to_parameter_caller_without_a_local_read() {
    let src = "fn f(buf: [i64]) -> [[i64]]:
    var rows = [buf]
    rows[0][0] = 9
    rows
";
    assert_eq!(copies_in(src, "f"), 1);
}

#[test]
fn writing_through_a_by_value_parameter_preserves_earlier_stores() {
    let src = "fn push_to(data: [i64], v: i64):
    data.push(v)

fn forward(data: [i64]):
    push_to(data, 9)

fn f() -> i64:
    var a = [1, 2]
    var rows = [a]
    forward(a)
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
    assert_eq!(copies_in(src, "forward"), 0);
}

#[test]
fn method_on_source_owner_can_write_the_stored_field() {
    let src = "class Buffer:
    data: [i64]

    me change():
        self.data[0] = 9

fn f() -> i64:
    var st = Buffer(data: [1, 2])
    val rows = [st.data]
    st.change()
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

// fresh_seed_prepare_text_copies_atlas_2026-12-15: a `me` call that touches
// only other fields is no write of the stored one. Every such call after
// `Batch(pixels: self.live.pixels)` copied the 4 MB font atlas.
const OWNER_SRC: &str = "class Pixels:
    data: [i64]

class Batch:
    pixels: [i64]

class Renderer:
    live: Pixels
    count: i64
    quads: [i64]

    me bump():
        self.count = self.count + 1
        self.quads = [self.count]

    me bump_twice():
        self.bump()
        self.bump()

    me poke():
        self.live.data[0] = 9

    me poke_via_helper():
        self.bump()
        self.poke()

    me take_off():
        var a = self.live.data
        self.live.data = []
        a[0] = 9
        self.live.data = a

    me leak_self():
        keep(self)

";

fn owner_case(call: &str) -> String {
    format!(
        "{OWNER_SRC}fn keep(r: Renderer) -> i64:
    r.count

fn f() -> i64:
    var r = Renderer(live: Pixels(data: [1, 2]), count: 0, quads: [])
    val b = Batch(pixels: r.live.data)
    r.{call}()
    b.pixels[0]
"
    )
}

#[test]
fn owner_method_touching_other_fields_keeps_no_copy() {
    assert_eq!(copies_in(&owner_case("bump"), "f"), 0);
    assert_eq!(copies_in(&owner_case("bump_twice"), "f"), 0);
}

#[test]
fn owner_method_writing_the_stored_field_copies() {
    assert_eq!(copies_in(&owner_case("poke"), "f"), 1);
    assert_eq!(copies_in(&owner_case("poke_via_helper"), "f"), 1);
}

#[test]
fn owner_method_taking_the_field_off_copies() {
    assert_eq!(copies_in(&owner_case("take_off"), "f"), 1);
}

#[test]
fn owner_method_letting_self_escape_copies() {
    assert_eq!(copies_in(&owner_case("leak_self"), "f"), 1);
}

#[test]
fn self_rebinding_does_not_end_the_mutation_scan() {
    let src = "fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    a = a
    a[0] = 9
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

#[test]
fn injected_constructor_before_scalar_projection_keeps_snapshot() {
    let src = "struct P:
    arr: [i64]
    n: i64

impl P:
    static fn new(arr: [i64], n: i64, @inject tag: i64) -> P:
        P(arr: arr, n: tag)

fn make_tag() -> i64:
    7

fn peek(s: P) -> i64:
    s.n

fn h(i: i64) -> i64:
    var a = [0, 0, 0]
    val n = peek(P(arr: a, n: i))
    a[0] = n
    a[0]
";
    let di_toml = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = [
  { on = "pc{ type(i64) }", impl = "make_tag", scope = "Transient", priority = 10 }
]
"#;
    let mir = compile_to_mir_with_di(src, di_toml).expect("DI lowering");
    let caller = mir.functions.iter().find(|f| f.name == "h").expect("h");
    let calls = |name| {
        caller.blocks.iter().flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name)))
            .count()
    };
    assert_eq!(calls("P.new"), 1);
    assert_eq!(calls("rt_array_copy"), 1);
}

/// A long chain of locals derived from one holder used to grow the holder
/// name set without bound (a 1,745-line `me` method in
/// `switch_operators_calls.spl` never finished planning). Past the cap the
/// store is copied, as before the planner, and planning finishes.
/// Bug: doc/08_tracking/bug/seed_stored_array_planner_holder_names_blowup_2026-12-13.md
#[test]
fn holder_name_blowup_falls_back_to_copy() {
    let mut src = String::from("fn g(x: [[i64]]) -> [[i64]]:\n    x\n\nfn f() -> i64:\n    var a = [1, 2, 3]\n    val rows = [a]\n    val v0 = g(rows)\n");
    for k in 1..80 {
        src.push_str(&format!("    val v{k} = g(v{})\n", k - 1));
    }
    src.push_str("    a[0]\n");
    let started = std::time::Instant::now();
    assert_eq!(copies_in(&src, "f"), 1);
    assert!(started.elapsed().as_secs() < 30, "planning must stay bounded");
}

/// Holder paths longer than 8 steps leave `holder_names` partial, so the
/// store is copied (bug seed_stored_array_planner_holder_names_blowup_2026-12-13).
/// Values are pinned by the JIT twins in `tests/stored_array_values.rs`.
const LONG_PATH_VIA_Q: &str = "fn f() -> i64:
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
";

const LONG_PATH_NO_Q: &str = "fn f() -> i64:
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
";

const DEEP_STORE_SLOT: &str = "fn f() -> i64:
    var a = [1, 2, 3]
    var x = [[[[[[[[[a]]]]]]]]]
    x[0][0][0][0][0][0][0][0][0][1] = 5
    a[1]
";

#[test]
fn long_holder_paths_copy_the_store() {
    // Measured before the partial-set fix: 5, 2 and 0 (a store left uncopied
    // in the last two; the first was already fixed by forgetting `seen`).
    // `l = [..[q]..]` no longer copies: `q = rows` overwrites `q` before it is
    // read again (`read_after`), so `l` is that buffer's only holder.
    assert_eq!(copies_in(LONG_PATH_VIA_Q, "f"), 4);
    assert_eq!(copies_in(LONG_PATH_NO_Q, "f"), 3);
    assert_eq!(copies_in(DEEP_STORE_SLOT, "f"), 1);
}

/// A user method writing its by-value array parameter is a write of the
/// argument, like a free function (`set_at`), on either side of the store.
#[test]
fn method_writing_its_parameter_copies_the_store() {
    let writer = "class Writer:
    n: i64

    fn put(data: [i64]):
        data.push(9)

";
    let source_side = format!(
        "{writer}fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    val w = Writer(n: 0)
    w.put(a)
    rows[0][0]
"
    );
    let holder_side = format!(
        "{writer}fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    val w = Writer(n: 0)
    w.put(rows[0])
    a[0]
"
    );
    assert_eq!(copies_in(&source_side, "f"), 1);
    assert_eq!(copies_in(&holder_side, "f"), 1);
}

/// A method that only reads its parameter is not a write: no copy.
#[test]
fn method_reading_its_parameter_does_not_copy() {
    let src = "class Reader:
    n: i64

    fn first(data: [i64]) -> i64:
        data[0]

fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    val w = Reader(n: 0)
    val x = w.first(a)
    rows[0][0] + x
";
    assert_eq!(copies_in(src, "f"), 0);
}

const PUTTER: &str = "trait Putter:
    fn put(d: [i64])

class W:
    n: i64

impl Putter for W:
    fn put(d: [i64]):
        d.push(9)

";

/// Copies in every lowered function whose name starts with `prefix` (a
/// generic function lowers under a specialized name).
fn copies_in_prefix(source: &str, prefix: &str) -> usize {
    let mir = compile_to_mir(source).expect("source must lower to MIR");
    mir.functions
        .iter()
        .filter(|f| f.name.starts_with(prefix))
        .flat_map(|f| f.blocks.iter().flat_map(|b| &b.instructions))
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy")))
        .count()
}

/// A trait-typed receiver has no single body to scan: the call is a write.
#[test]
fn trait_receiver_method_argument_counts_as_a_write() {
    let src = format!(
        "{PUTTER}fn f(p: Putter) -> i64:
    var a = [1, 2]
    val rows = [a]
    p.put(a)
    rows[0][0]
"
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

/// A type-parameter receiver resolves to no body either.
#[test]
fn generic_receiver_method_argument_counts_as_a_write() {
    let src = format!(
        "{PUTTER}fn g<T: Putter>(w: T) -> i64:
    var a = [1, 2]
    val rows = [a]
    w.put(a)
    rows[0][0]

fn main() -> i64:
    g(W(n: 0))
"
    );
    assert!(copies_in_prefix(&src, "g") >= 1);
}

/// A user free function reached through UFCS on a builtin receiver
/// (`n.fill_into(a)` binds `fill_into(v: i64, xs: [i64])`) writes `xs`, so
/// the builtin-receiver exemption must not hide it.
#[test]
fn ufcs_on_builtin_receiver_writing_its_parameter_copies_the_store() {
    let src = "fn fill_into(v: i64, xs: [i64]):
    xs.push(v)

fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    val n = 9
    n.fill_into(a)
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

/// A call through a function value has no body to scan: it may write.
#[test]
fn closure_value_callee_counts_as_a_write() {
    let src = "fn poke(xs: [i64]):
    xs.push(9)

fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    val cb = poke
    cb(a)
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

/// `T.poke(a)` on a type parameter resolves to no single body: a write.
#[test]
fn type_param_static_call_counts_as_a_write() {
    let src = "trait Poker:
    static fn poke(d: [i64])

class W:
    n: i64

impl Poker for W:
    static fn poke(d: [i64]):
        d.push(9)

fn g<T: Poker>() -> i64:
    var a = [1, 2]
    val rows = [a]
    T.poke(a)
    rows[0][0]

fn main() -> i64:
    g<W>()
";
    assert_eq!(copies_in(src, "g"), 1);
}

/// An extern (`rt_*`) callee has no body in this module: it may write.
#[test]
fn extern_callee_counts_as_a_write() {
    let src = "extern fn rt_array_set(arr: [any], index: i64, value: any) -> bool

fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    rt_array_set(a, 0, 9)
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

/// UFCS on a builtin receiver also writes the RECEIVER when the free
/// function writes its first parameter (`a.my_fill(9)` binds `my_fill(xs, v)`).
#[test]
fn ufcs_writing_its_receiver_copies_the_store() {
    let src = "fn my_fill(xs: [i64], v: i64):
    xs.push(v)

fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    a.my_fill(9)
    rows[0][0]
";
    assert_eq!(copies_in(src, "f"), 1);
}

/// A stored element used as the UFCS RECEIVER of a user function that writes
/// it (`rows[0].my_fill(9)` binds `my_fill(xs, v)`) writes the holder's slot,
/// so the stored source `a` needs a private copy or the write leaks into `a`.
/// A reader receiver on the same slot keeps no copy (the copy is not blanket).
#[test]
fn ufcs_writing_a_stored_element_receiver_copies_the_store() {
    let writer = "fn my_fill(xs: [i64], v: i64):
    xs.push(v)

fn f() -> i64:
    var a = [1, 2]
    var rows = [a]
    rows[0].my_fill(9)
    a[0]
";
    let reader = "fn my_first(xs: [i64]) -> i64:
    xs[0]

fn f() -> i64:
    var a = [1, 2]
    var rows = [a]
    val x = rows[0].my_first()
    a[0] + x
";
    assert_eq!(copies_in(writer, "f"), 1);
    assert_eq!(copies_in(reader, "f"), 0);
}

/// A UFCS free function that only reads its receiver is not a write.
#[test]
fn ufcs_reading_its_receiver_does_not_copy() {
    let src = "fn my_first(xs: [i64]) -> i64:
    xs[0]

fn f() -> i64:
    var a = [1, 2]
    val rows = [a]
    val x = a.my_first()
    rows[0][0] + x
";
    assert_eq!(copies_in(src, "f"), 0);
}

/// release_stage2_parse_rss_jump_7gb_2026-12-14: a callee that only reads
/// scalar elements and the length of its parameter cannot keep the caller's
/// buffer, so passing the array is not a store and needs no snapshot, even
/// when the caller writes the source afterwards.
#[test]
fn argument_to_scalar_reader_callee_keeps_no_copy() {
    let src = "fn slice(bytes: [i64], off: i64, n: i64) -> [i64]:
    var out: [i64] = []
    var i = 0
    while i < n and off + i < bytes.len():
        out.push(bytes[off + i])
        i = i + 1
    out

fn f() -> i64:
    var a = [1, 2, 3]
    val s = slice(a, 0, 2)
    a[1] = 20
    s[1]
";
    assert_eq!(copies_in(src, "f"), 0);
}

/// The Stage 2 shape: a parameter sliced in a loop while an imported /
/// extern callee (counted as a possible writer) also takes it. Each slice
/// call copied the whole buffer and never freed it (TLDR pack open: 0.7 GB
/// -> 7.1 GB).
#[test]
fn parameter_sliced_in_loop_beside_foreign_reader_keeps_no_copy() {
    let src = "extern fn rt_peek(xs: [i64], at: i64) -> i64

fn slice(bytes: [i64], off: i64, n: i64) -> [i64]:
    var out: [i64] = []
    var i = 0
    while i < n:
        out.push(bytes[off + i])
        i = i + 1
    out

fn open(bytes: [i64]) -> i64:
    var total = 0
    var k = 0
    while k < 100:
        total = total + rt_peek(bytes, k)
        val s = slice(bytes, k, 4)
        total = total + s.len()
        k = k + 1
    total
";
    assert_eq!(copies_in(src, "open"), 0);
}

/// The narrowing keeps the retaining case: a callee that also returns or
/// stores the parameter itself still keeps it.
#[test]
fn argument_to_callee_reading_and_returning_param_still_copies() {
    let src = "fn pick(xs: [i64], i: i64) -> [i64]:
    if xs[i] > 0:
        return xs
    []

fn f() -> i64:
    var a = [1, 2, 3]
    val o = pick(a, 0)
    a[1] = 20
    o[1]
";
    assert_eq!(copies_in(src, "f"), 1);
}

/// Fable review m1/m3/m4/m9: the scalar-reader exemption applies only when no
/// other non-scalar argument of the call can reach (and write) the buffer.
#[test]
fn reader_beside_another_buffer_argument_still_copies() {
    let m1 = "fn addret(mut xs: [i64], ys: [i64]) -> i64:
    xs.push(9)
    xs.len() * 100 + ys.len()

fn f() -> i64:
    var b: [i64] = [1, 2]
    val r = addret(b, b)
    b.push(3)
    r
";
    assert!(copies_in(m1, "f") >= 1);
    let m3 = "fn wr(xs: [i64], ys: [i64]) -> i64:
    xs.push(50)
    ys.len()

fn f() -> i64:
    var a: [i64] = [1, 2]
    val r = wr(a, a)
    a[1] = 7
    r
";
    assert!(copies_in(m3, "f") >= 1);
    let m4 = "struct S:
    data: [i64]

fn g(mut s: S, ys: [i64]) -> i64:
    s.data.push(9)
    ys[0] * 100 + ys.len()

fn f() -> i64:
    var a: [i64] = [1, 2]
    var s = S(data: a)
    val r = g(s, s.data)
    s.data[1] = 7
    r
";
    assert!(copies_in(m4, "f") >= 1);
    let m9 = "struct H:
    rows: [[i64]]

fn mix(mut h: H, i: i64, ys: [i64]) -> i64:
    h.rows[i].push(9)
    ys.len()

fn f() -> i64:
    var h = H(rows: [[1, 2]])
    val r = mix(h, 0, h.rows[0])
    h.rows[0][0] = 4
    r
";
    assert!(copies_in(m9, "f") >= 1);
}

// Conservative fallbacks of `owner_method_may_write` (review of #17591): a
// `me` call on the owner of a stored place keeps the copy whenever its body
// cannot be proven not to reach the stored path. Each case is paired with a
// sibling that differs only in the construct under test and keeps no copy.
const FALLBACK_SRC: &str = "class Pixels:
    data: [i64]

class Batch:
    pixels: [i64]

trait Toucher:
    me touch()

class Renderer:
    live: Pixels
    count: i64

    me read_count():
        val g = self.count
        self.count = g

    me capture_self():
        val g = \\x: self.count + x
        self.count = g(1)

    me countdown(n: i64):
        if n > 0:
            self.count = n

    me rec_poke(n: i64):
        if n > 0:
            self.rec_poke(n - 1)
            self.live.data[0] = 9

    me rec_count(n: i64):
        if n > 0:
            self.rec_count(n - 1)
            self.count = n

    me alias_write():
        var o = self
        o.live.data[0] = 9

    me alias_other_field():
        var o = self
        o.count = 1

impl Toucher for Renderer:
    me touch():
        self.count = 2

";

fn fallback_case(call: &str) -> String {
    format!(
        "{FALLBACK_SRC}fn f() -> i64:
    var r = Renderer(live: Pixels(data: [1, 2]), count: 0)
    val b = Batch(pixels: r.live.data)
    r.{call}
    b.pixels[0]
"
    )
}

/// A closure in the method body may run later with `self` captured: kept.
#[test]
fn owner_method_with_closure_capturing_self_copies() {
    assert_eq!(copies_in(&fallback_case("read_count()"), "f"), 0);
    assert_eq!(copies_in(&fallback_case("capture_self()"), "f"), 1);
}

/// Recursion through `self` is the least fixpoint: a recursive method
/// writing the stored path in its recursive branch keeps the copy, while one
/// touching only `count` keeps none (the recursive edge assumes no write and
/// nothing in the cycle writes). Counting every cycle as a write copied
/// CoreLexer.source_chars per token
/// (stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16).
#[test]
fn recursive_owner_method_copies() {
    assert_eq!(copies_in(&fallback_case("countdown(3)"), "f"), 0);
    assert_eq!(copies_in(&fallback_case("rec_poke(3)"), "f"), 1);
    assert_eq!(copies_in(&fallback_case("rec_count(3)"), "f"), 0);
}

/// `var o = self` lets bare `self` escape the path check: kept even when
/// the alias writes only another field. (`val o = self` with a write
/// through `o` is rejected before MIR, W1006.)
#[test]
fn owner_method_rebinding_self_copies() {
    assert_eq!(copies_in(&fallback_case("read_count()"), "f"), 0);
    assert_eq!(copies_in(&fallback_case("alias_write()"), "f"), 1);
    assert_eq!(copies_in(&fallback_case("alias_other_field()"), "f"), 1);
}

/// A method reached through a trait-typed receiver has no single body to
/// scan, so it counts as a write.
#[test]
fn trait_typed_owner_receiver_copies() {
    let direct = format!(
        "{FALLBACK_SRC}fn f() -> i64:
    var r = Renderer(live: Pixels(data: [1, 2]), count: 0)
    val b = Batch(pixels: r.live.data)
    r.touch()
    b.pixels[0]
"
    );
    let via_trait = format!(
        "{FALLBACK_SRC}fn poke(t: Toucher, b: Batch) -> i64:
    t.touch()
    b.pixels[0]

fn f() -> i64:
    var r = Renderer(live: Pixels(data: [1, 2]), count: 0)
    val b = Batch(pixels: r.live.data)
    poke(r, b)
"
    );
    assert_eq!(copies_in(&direct, "f"), 0);
    assert_eq!(copies_in(&via_trait, "f"), 1);
}

// stored_array_copy_planner_class_field_aliasing_2026-12-15: two different
// field paths are disjoint storage only through value steps. Below a class
// (reference) step they may name the same object, so a write through any
// place that reaches a `Pixels` object and then `data` may write the stored
// `r.live.data`.
const ALIAS_SRC: &str = "class Pixels:
    data: [i64]

class Other:
    data: [i64]

struct Batch:
    pixels: [i64]

class Renderer:
    live: Pixels
    shadow: Pixels
    other: Other
    count: i64

    me bump():
        self.count = self.count + 1

    me poke_shadow():
        self.shadow.data[0] = 9

    me poke_other():
        self.other.data[0] = 9

    me poke_global():
        G.data[0] = 9

    me poke_live():
        self.live.data[0] = 9

var G: Pixels = Pixels(data: [1, 2])

";

fn alias_case(setup: &str, write: &str) -> String {
    format!(
        "{ALIAS_SRC}fn poke(mut p: Renderer):
    p.live.data[0] = 9

fn f() -> i64:
    var px = Pixels(data: [1, 2])
    {setup}
    val b = Batch(pixels: r.live.data)
    {write}
    b.pixels[0]
"
    )
}

const SHARED: &str = "var r = Renderer(live: px, shadow: px, other: Other(data: [3]), count: 0)";

#[test]
fn class_field_alias_written_at_the_call_site_copies() {
    assert_eq!(copies_in(&alias_case(SHARED, "r.shadow.data[0] = 9"), "f"), 1);
    assert_eq!(copies_in(&alias_case(SHARED, "r.shadow.data.push(9)"), "f"), 1);
}

#[test]
fn class_field_alias_written_by_a_method_copies() {
    assert_eq!(copies_in(&alias_case(SHARED, "r.poke_shadow()"), "f"), 1);
}

#[test]
fn other_local_holding_the_object_written_copies() {
    assert_eq!(copies_in(&alias_case(SHARED, "px.data[0] = 9"), "f"), 1);
}

#[test]
fn global_holding_the_object_written_copies() {
    let setup = "var r = Renderer(live: G, shadow: px, other: Other(data: [3]), count: 0)";
    assert_eq!(copies_in(&alias_case(setup, "G.data[0] = 9"), "f"), 1);
    assert_eq!(copies_in(&alias_case(setup, "r.poke_global()"), "f"), 1);
}

/// Writes that cannot reach a `Pixels` object's `data` stay precise: a
/// scalar sibling, an array field of another class, an owner method touching
/// only those.
#[test]
fn class_alias_rule_keeps_unrelated_writes_copy_free() {
    assert_eq!(copies_in(&alias_case(SHARED, "r.count = 1"), "f"), 0);
    assert_eq!(copies_in(&alias_case(SHARED, "r.bump()"), "f"), 0);
    assert_eq!(copies_in(&alias_case(SHARED, "r.other.data[0] = 9"), "f"), 0);
    assert_eq!(copies_in(&alias_case(SHARED, "r.poke_other()"), "f"), 0);
    assert_eq!(copies_in(&alias_case(SHARED, "px.data = [7]"), "f"), 0);
}

/// Another object holding the `Pixels` below its `self` (`r2.live`) writes it
/// through a method or a callee: the call is a write of the stored array.
#[test]
fn holder_of_the_object_written_through_a_call_copies() {
    let setup = "var r2 = Renderer(live: px, shadow: px, other: Other(data: [3]), count: 0)
    var r = Renderer(live: px, shadow: px, other: Other(data: [3]), count: 0)";
    assert_eq!(copies_in(&alias_case(setup, "r2.poke_live()"), "f"), 1);
    assert_eq!(copies_in(&alias_case(setup, "poke(r2)"), "f"), 1);
    assert_eq!(copies_in(&alias_case(setup, "r2.bump()"), "f"), 0);
}

/// Known cost: once a key is set, rebinding the root does not end the scan
/// (other holders still share the old object), so a write through the
/// rebound root still copies, although it names a new object.
#[test]
fn class_keyed_scan_continues_past_a_root_rebinding() {
    let src = format!(
        "{ALIAS_SRC}fn f() -> i64:
    var px = Pixels(data: [1, 2])
    val b = Batch(pixels: px.data)
    px = Pixels(data: [5])
    px.data[0] = 9
    b.pixels[0]
"
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

/// A builtin holder of a `Pixels` object (`Dict<text, Pixels>`,
/// `Option<Pixels>`) is only read by its non-mutating builtins: no copy.
#[test]
fn builtin_holder_reads_keep_no_copy() {
    let dict = "var r = Renderer(live: px, shadow: px, other: Other(data: [3]), count: 0)
    var d: Dict<text, Pixels> = {\"k\": px}";
    let opt = "var r = Renderer(live: px, shadow: px, other: Other(data: [3]), count: 0)
    val o: Option<Pixels> = Some(px)";
    assert_eq!(copies_in(&alias_case(dict, "val n = d.len()"), "f"), 0);
    assert_eq!(copies_in(&alias_case(dict, "val g = d.contains_key(\"k\")"), "f"), 0);
    assert_eq!(copies_in(&alias_case(opt, "val s = o.is_some()"), "f"), 0);
}

/// A mutating builtin on a builtin holder of the object stays a write.
#[test]
fn builtin_holder_mutation_copies() {
    let dict = "var r = Renderer(live: px, shadow: px, other: Other(data: [3]), count: 0)
    var d: Dict<text, Pixels> = {\"k\": px}";
    assert_eq!(copies_in(&alias_case(dict, "d.remove(\"k\")"), "f"), 1);
}

// Known gaps of the class-alias rule, recorded in
// doc/08_tracking/bug/db/stored_array_copy_planner_class_field_aliasing_2026-12-15.sdn.
const GAP_SRC: &str = "fn poke_g():
    G.data[0] = 9

fn live_of(r: Renderer) -> Pixels:
    r.live

fn poke_px(mut p: Pixels):
    p.data[0] = 9

";

#[test]
#[ignore = "known gap: a no-argument free function writing the object through a global is not scanned; see stored_array_copy_planner_class_field_aliasing_2026-12-15"]
fn gap_free_function_writing_a_global_copies() {
    let setup = "var r = Renderer(live: G, shadow: px, other: Other(data: [3]), count: 0)";
    let src = format!("{GAP_SRC}{}", alias_case(setup, "poke_g()"));
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
#[ignore = "known gap: an object returned by a call (`poke_px(live_of(r))`) has no place root, so the alias it carries is not seen; see stored_array_copy_planner_class_field_aliasing_2026-12-15"]
fn gap_write_through_a_returned_alias_copies() {
    let src = format!("{GAP_SRC}{}", alias_case(SHARED, "poke_px(live_of(r))"));
    assert_eq!(copies_in(&src, "f"), 1);
}

// Bug value_struct_stored_twice_shares_array_field_2026-12-15: a value-struct
// local stored or rebound is a store of every array reachable through its
// value-struct fields. The struct block is already copied (`AggregateCopy`);
// the array field inside it needs its own buffer when a holder is written.
const VW: &str = "struct V:\n    data: [i64]\n    n: i64\n\nstruct W:\n    a: V\n    b: V\n\n";

fn with_vw(body: &str) -> String {
    format!("{VW}{body}")
}

#[test]
fn value_struct_stored_twice_with_holder_write_copies_its_array() {
    let src = with_vw(
        "fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var w = W(a: v, b: v)\n    w.b.data[0] = 9\n    w.a.data[0]\n",
    );
    // Only the written slot `b` gets a private buffer.
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn value_struct_rebound_then_written_copies_its_array() {
    let src = with_vw(
        "fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var v2 = v\n    v2.data[0] = 9\n    v.data[0]\n",
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn value_struct_repeated_in_array_literal_copies_each_written_slot() {
    let src = with_vw(
        "fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var xs = [v, v]\n    xs[1].data[0] = 9\n    xs[0].data[0]\n",
    );
    // Index slots are not told apart, so both elements copy.
    assert_eq!(copies_in(&src, "f"), 2);
}

#[test]
fn value_struct_stored_twice_never_written_keeps_no_copy() {
    let src = with_vw(
        "fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    val w = W(a: v, b: v)\n    var u = v\n    u.n = 3\n    w.a.data[0] + w.b.data[1] + u.n\n",
    );
    // A scalar-field write never reaches the shared buffer.
    assert_eq!(copies_in(&src, "f"), 0);
}

#[test]
fn nested_value_struct_rebound_then_written_copies_the_inner_array() {
    let src = with_vw(
        "struct O:\n    inner: V\n    k: i64\n\nfn f() -> i64:\n    val o = O(inner: V(data: [1, 2], n: 0), k: 0)\n    var o2 = o\n    o2.inner.data[0] = 9\n    o.inner.data[0]\n",
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn value_struct_source_written_after_its_store_copies() {
    let src = with_vw(
        "fn f() -> i64:\n    var v = V(data: [1, 2], n: 0)\n    val w = W(a: v, b: v)\n    v.data[0] = 9\n    w.a.data[0] + w.b.data[0]\n",
    );
    // Both stored copies must keep the pre-write buffer.
    assert_eq!(copies_in(&src, "f"), 2);
}

// Follow-ups: every write form of the holder keeps the copy, and every path
// that skips the struct copy is either not planned or forced to copy (the
// lowering fails closed on a planned store that lost its copy).

const VM: &str = "struct V:\n    data: [i64]\n    n: i64\n\nimpl V:\n    me poke():\n        self.data[0] = 9\n\nfn poke_mut(mut x: V):\n    x.data[0] = 9\n\n";

fn with_vm(body: &str) -> String {
    format!("{VM}{body}")
}

#[test]
fn value_struct_rebound_then_me_method_keeps_copy() {
    let src =
        with_vm("fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var v2 = v\n    v2.poke()\n    v.data[0]\n");
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn value_struct_rebound_then_mut_argument_keeps_copy() {
    let src =
        with_vm("fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var v2 = v\n    poke_mut(v2)\n    v.data[0]\n");
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn value_struct_rebound_then_field_push_keeps_copy() {
    let src = with_vm(
        "fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var v2 = v\n    v2.data.push(3)\n    v.data.len()\n",
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn value_struct_local_reassign_then_written_copies() {
    let src = with_vw(
        "fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var v3 = V(data: [0], n: 0)\n    v3 = v\n    v3.data[0] = 9\n    v.data[0]\n",
    );
    assert_eq!(copies_in(&src, "f"), 1);
}

/// Elided paths lower without tripping the consumed-copy guard: a read-only
/// single-element array literal (`single_ro`) and a dict value keep the source
/// block (0 copies), a mutated single-element array literal (`single`) copies
/// its planned element (1 copy), the scalar-read `val s = xs[0]` elides its copy
/// (never written, not planned), and a returned `[x, x]` copies one element so
/// the two sibling elements cannot alias each other after returning
/// (`seed_param_struct_escape_shares_array_buffer_2026-12-16`).
#[test]
fn value_struct_elided_store_paths_lower_without_guard_error() {
    let src = with_vw(
        "fn single() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var xs = [v]\n    xs[0].data[0] = 9\n    v.data[0]\n\nfn single_ro() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    val xs = [v]\n    xs[0].data[0] + v.data[0]\n\nfn dict() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var d = {\"x\": v, \"y\": v}\n    d[\"y\"].data[0] = 9\n    d[\"x\"].data[0]\n\nfn scalar_read(xs: [V]) -> i64:\n    val s = xs[0]\n    s.n\n\nfn pair(x: V) -> [V]:\n    [x, x]\n",
    );
    assert_eq!(copies_in(&src, "single"), 1);
    assert_eq!(copies_in(&src, "single_ro"), 0);
    assert_eq!(copies_in(&src, "dict"), 0);
    assert_eq!(copies_in(&src, "scalar_read"), 0);
    assert_eq!(copies_in(&src, "pair"), 1);
}

/// A planned store whose struct copy would be elided keeps it: `[v, v]` in a
/// literal whose holder is written, with `v` a by-value parameter.
#[test]
fn value_struct_planned_param_dup_in_array_literal_copies() {
    let src = with_vw("fn f(v: V) -> i64:\n    var xs = [v, v]\n    xs[1].data[0] = 9\n    xs[0].data[0]\n");
    assert_eq!(copies_in(&src, "f"), 2);
}

const VO: &str = "struct V:\n    data: [i64]\n    n: i64\n\nstruct O:\n    inner: V\n    k: i64\n\n";

/// `var b = o.inner; ..b..; o.inner = b` (the compiler's own `var b =
/// self.builder` .. `self.builder = b`): a field source is not planned.
#[test]
fn value_struct_take_and_put_back_keeps_no_copy() {
    let src = format!(
        "{VO}fn f() -> i64:\n    var o = O(inner: V(data: [1, 2], n: 0), k: 0)\n    var b = o.inner\n    b.data[0] = 9\n    b.data.push(3)\n    o.inner = b\n    o.inner.data[0]\n"
    );
    assert_eq!(copies_in(&src, "f"), 0);
}

/// `val e: V? = xs[0]` copies nothing (the binding is an Option), so it is
/// not planned; planning it left an unconsumed entry in the compiler's own
/// `MirLowering.lower_module_guarded_v1`.
#[test]
fn value_struct_bound_as_option_is_not_planned() {
    let src = format!(
        "{VO}fn f() -> i64:\n    var xs = [V(data: [1, 2], n: 0)]\n    val e: V? = xs[0]\n    xs[0].data[0] = 9\n    if val Some(v) = e:\n        return v.data[0]\n    0\n"
    );
    assert_eq!(copies_in(&src, "f"), 0);
}

/// The reassigning form `b = o.inner` .. `o.inner = b` is not planned either.
#[test]
fn value_struct_reassign_take_and_put_back_keeps_no_copy() {
    let src = format!(
        "{VO}fn f() -> i64:\n    var o = O(inner: V(data: [1, 2], n: 0), k: 0)\n    var b = o.inner\n    b.data[0] = 9\n    o.inner = b\n    b = o.inner\n    b.data.push(3)\n    o.inner = b\n    o.inner.data[0]\n"
    );
    assert_eq!(copies_in(&src, "f"), 0);
}

const LW: &str = "struct LocalId:\n    id: i64\n\nstruct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit_call(op: text, args: [LocalId], ty: text) -> LocalId?:\n        self.data.push(args.len())\n        Some(LocalId(id: self.data.len()))\n\n    me new_temp(ty: text) -> LocalId:\n        self.data.push(0)\n        LocalId(id: self.data.len())\n\nclass Lw:\n    builder: Bld\n    flag: bool\n\n";

/// The compiler's own MirBuilder shape: method results kept in locals
/// (`LocalId`, `LocalId?`), struct-literal and array arguments, an early
/// return before the take. No take from `self.builder` copies.
#[test]
fn compiler_builder_take_and_put_back_shapes_keep_no_copy() {
    let src = format!(
        "{LW}impl Lw:\n    me ensure(v: LocalId) -> LocalId:\n        if v.id == 3:\n            return v\n        val op = \"rt_x\"\n        var b = self.builder\n        val res = b.emit_call(op, [LocalId(id: v.id)], \"str\")\n        self.builder = b\n        var raw = v\n        if val l = res:\n            raw = l\n        var b2 = self.builder\n        val t = b2.new_temp(if self.flag: \"i64\" else: \"str\")\n        self.builder = b2\n        t\n\nfn main():\n    var l = Lw(builder: Bld(data: []), flag: true)\n    l.ensure(LocalId(id: 1))\n"
    );
    assert_eq!(copies_in_prefix(&src, "Lw"), 0);
}

/// MirBuilder's block update: `var block = self.blocks[i]`, a field rewrite
/// that returns its own push result to the slot, then `self.blocks[i] = block`.
#[test]
fn builder_block_indexed_put_back_keeps_no_copy() {
    let src = "struct Blk:\n    id: i64\n    insts: [i64]\n\nclass Mb:\n    blocks: [Blk]\n    current: i64\n    pending: [i64]\n\nimpl Mb:\n    me flush(x: i64):\n        for i in 0..self.blocks.len():\n            if self.blocks[i].id == self.current:\n                var block = self.blocks[i]\n                block.insts = block.insts.push(x)\n                self.blocks[i] = block\n                break\n        var entry = self.blocks[0]\n        entry.insts = entry.insts.push(x)\n        self.blocks[0] = entry\n\nfn main():\n    var m = Mb(blocks: [Blk(id: 0, insts: [])], current: 0, pending: [1])\n    m.flush(2)\n";
    assert_eq!(copies_in_prefix(src, "Mb"), 0);
}

/// Bug stored_array_copy_arg_passed_twice_to_storing_callee_2026-12-15: the
/// call result holds every kept argument, so its holder is their holder.
const MK2: &str = "struct P2:
    a: [i64]
    b: [i64]

fn mk(a: [i64], b: [i64]) -> P2:
    P2(a: a, b: b)

fn sum2(a: [i64], b: [i64]) -> i64:
    a[0] + b[1] + a.len()

";

#[test]
fn same_array_passed_twice_to_storing_callee_copies_when_result_written() {
    let src = format!("{MK2}fn f() -> i64:\n    val v = [1, 2]\n    var w = mk(v, v)\n    w.b[0] = 9\n    w.a[0]\n");
    assert_eq!(copies_in(&src, "f"), 2);
}

#[test]
/// The result may still leave the function, so its second handle is copied.
fn same_array_passed_twice_with_unwritten_result_copies_the_second() {
    let src = format!("{MK2}fn f() -> i64:\n    val v = [1, 2]\n    val w = mk(v, v)\n    w.a[0] + w.b[1]\n");
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn same_array_passed_twice_to_reading_callee_keeps_no_copy() {
    let src = format!("{MK2}fn f() -> i64:\n    var v = [1, 2]\n    var n = sum2(v, v)\n    n = n + 1\n    n\n");
    assert_eq!(copies_in(&src, "f"), 0);
}

#[test]
fn same_array_passed_twice_into_a_returned_result_copies() {
    let src = format!("{MK2}fn f(v: [i64]) -> P2:\n    mk(v, v)\n");
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn distinct_fields_passed_into_a_returned_result_keep_no_copy() {
    let src = format!("{MK2}fn f(w: P2) -> P2:\n    mk(w.a, w.b)\n");
    assert_eq!(copies_in(&src, "f"), 0);
}

#[test]
fn kept_argument_copies_when_result_written_and_source_read() {
    let src = format!("{MK2}fn f() -> i64:\n    val v = [1, 2]\n    var w = mk(v, [0])\n    w.a[0] = 9\n    v[0]\n");
    assert_eq!(copies_in(&src, "f"), 1);
}

#[test]
fn argument_iterated_into_a_fresh_result_keeps_no_copy() {
    let src = "fn fresh_from(xs: [i64]) -> [i64]:
    var out: [i64] = []
    for x in xs:
        out.push(x + 1)
    out

fn f(xs: [i64]) -> [i64]:
    var out = fresh_from(xs)
    out.push(0)
    out
";
    assert_eq!(copies_in(src, "f"), 0);
}

#[test]
fn same_array_passed_twice_inside_a_nested_call_copies_the_second() {
    let src = format!("{MK2}fn total(p: P2) -> i64:\n    p.a[0] + p.b[0]\n\nfn f() -> i64:\n    val v = [1, 2]\n    val n = total(mk(v, v))\n    n\n");
    assert_eq!(copies_in(&src, "f"), 1);
}

const WS: &str = "struct Module:\n    insts: [i64]\n    names: [text]\n\nstruct Bld:\n    module: Module\n    count: i64\n\nimpl Bld:\n    me emit(x: i64):\n        self.module.insts.push(x)\n        self.count = self.count + 1\n    fn done() -> bool:\n        self.count < 0\n\nstruct Lw:\n    builder: Bld\n    seq: i64\n\nimpl Lw:\n    me bump(x: i64) -> i64:\n        self.seq = self.seq + 1\n        x\n";

/// The windows the compiler's own lowering has between `var b = self.builder`
/// and `self.builder = b`: an early return, a `self` method call, a nested
/// take, a `for` over a field of `b`, a loop with `break`. A value struct
/// taken from a field is not planned (`struct_local`), so none of them copies
/// (each was a copy of every builder array per call under PR #17692's
/// planner). Runtime guard: value_struct_put_back_no_copy_jit_spec.spl.
#[test]
fn field_take_windows_keep_no_copy() {
    for body in [
        "        var b = self.builder\n        if b.done():\n            return\n        b.emit(x)\n        self.builder = b\n",
        "        var b = self.builder\n        val k = self.bump(x)\n        b.emit(k)\n        self.builder = b\n",
        "        var b = self.builder\n        var m = b.module\n        m.insts.push(x)\n        b.module = m\n        b.count = b.count + 1\n        self.builder = b\n",
        "        var b = self.builder\n        for nm in b.module.names:\n            self.seq = self.seq + nm.len()\n        b.emit(x)\n        self.builder = b\n",
        "        var b = self.builder\n        var i = 0\n        while i < x:\n            b.emit(i)\n            if i > 3:\n                break\n            i = i + 1\n        self.builder = b\n",
    ] {
        let src = format!("{WS}    me f(x: i64):\n{body}\nfn main():\n    var l = Lw(builder: Bld(module: Module(insts: [], names: [\"m\"]), count: 0), seq: 0)\n    l.f(1)\n");
        assert_eq!(copies_in_prefix(&src, "Lw"), 0, "{body}");
    }
}

const ACC: &str = "struct Acc:\n    items: [i64]\n    n: i64\n\nclass Bag:\n    items: [i64]\n\nfn pack(xs: [i64], n: i64) -> Acc:\n    Acc(items: xs, n: n)\n\n";

/// `read_after`: the source place is overwritten as a whole before anything
/// reads it again, so the new holder is the buffer's only holder and the
/// loop copies nothing (PR #17699's result holder copied once per iteration).
#[test]
fn source_overwritten_before_any_read_keeps_no_copy() {
    for body in [
        // The call result holds the argument; the field's owner is overwritten.
        "    var acc = Acc(items: [], n: 0)\n    var i = 0\n    while i < n:\n        var nx = pack(acc.items, i)\n        nx.items.push(i)\n        acc = nx\n        i = i + 1\n    acc.items.len()\n",
        // The array local is overwritten.
        "    var buf: [i64] = []\n    var i = 0\n    while i < n:\n        var a = pack(buf, i)\n        a.items.push(i)\n        buf = a.items\n        i = i + 1\n    buf.len()\n",
        // A whole value-struct local taken and put back.
        "    var acc = Acc(items: [], n: 0)\n    var i = 0\n    while i < n:\n        var nx = acc\n        nx.items.push(i)\n        acc = nx\n        i = i + 1\n    acc.items.len()\n",
        // A store of the source after the loop is no earlier holder.
        "    var acc = Acc(items: [], n: 0)\n    var i = 0\n    while i < n:\n        var nx = pack(acc.items, i)\n        nx.items.push(i)\n        acc = nx\n        i = i + 1\n    pack(acc.items, 0).n\n",
        // A sibling field read before the overwrite, and in its value, is no read of the buffer.
        "    var acc = Acc(items: [], n: 0)\n    var t = 0\n    var i = 0\n    while i < n:\n        var nx = pack(acc.items, i)\n        nx.items.push(i)\n        t = t + acc.n\n        acc = Acc(items: nx.items, n: acc.n + 1)\n        i = i + 1\n    t + acc.items.len()\n",
        // The field itself is overwritten.
        "    var acc = Acc(items: [1], n: 0)\n    var nx = pack(acc.items, n)\n    nx.items[0] = 9\n    acc.items = [5]\n    acc.items[0] + nx.items[0]\n",
        // An early break that does not read `acc` before `acc = nx` stays copy-free.
        "    var acc = Acc(items: [], n: 0)\n    var i = 0\n    while i < n:\n        var nx = pack(acc.items, i)\n        nx.items.push(i)\n        if n < 0:\n            break\n        acc = nx\n        i = i + 1\n    acc.items.len()\n",
        // A hoistable early continue that does not read `acc` before `acc = nx` stays copy-free.
        "    var acc = Acc(items: [], n: 0)\n    var i = 0\n    while i < n:\n        var nx = pack(acc.items, i)\n        nx.items.push(i)\n        if i < 0:\n            continue\n        acc = nx\n        i = i + 1\n    acc.items.len()\n",
    ] {
        let src = format!("{ACC}fn f(n: i64) -> i64:\n{body}");
        assert_eq!(copies_in(&src, "f"), 0, "{body}");
    }
}

/// `read_after` keeps the copy whenever the old buffer can still be read
/// through the source: a read or a conditional overwrite before the
/// overwrite, an overwriting value that mentions the source, another field
/// overwritten, a parameter root (the caller holds it), a class object on the
/// place (another name reads it), or a second store of the source. A read
/// inside a statement that may exit does not count for a call result holder
/// (`exit_before_overwrite_keeps_base_cost`).
#[test]
fn source_still_readable_after_the_store_copies() {
    for (params, body) in [
        ("", "    var acc = Acc(items: [1], n: 0)\n    var nx = pack(acc.items, 1)\n    nx.items[0] = 9\n    val seen = acc.items[0]\n    acc = nx\n    seen\n"),
        ("c: bool", "    var acc = Acc(items: [1], n: 0)\n    var nx = pack(acc.items, 1)\n    nx.items[0] = 9\n    if c:\n        acc = nx\n    acc.items[0]\n"),
        ("", "    var acc = Acc(items: [1], n: 0)\n    var nx = pack(acc.items, 1)\n    nx.items[0] = 9\n    acc = Acc(items: acc.items, n: nx.items[0])\n    acc.items[0]\n"),
        ("", "    var acc = Acc(items: [1], n: 0)\n    var nx = pack(acc.items, 1)\n    nx.items[0] = 9\n    acc.n = 4\n    acc.items[0]\n"),
        ("acc: Acc", "    var nx = pack(acc.items, 1)\n    nx.items[0] = 9\n    nx.items[0]\n"),
        ("", "    var bag = Bag(items: [1])\n    var nx = pack(bag.items, 1)\n    nx.items[0] = 9\n    bag.items = nx.items\n    bag.items[0]\n"),
        ("", "    var acc = Acc(items: [1], n: 0)\n    val p = pack(acc.items, 0)\n    var nx = pack(acc.items, 1)\n    nx.items[0] = 9\n    acc = nx\n    p.items[0]\n"),
        ("", "    var acc = Acc(items: [1], n: 0)\n    val snap = acc\n    var nx = acc\n    nx.items[0] = 9\n    acc = nx\n    snap.items[0] + acc.items[0]\n"),
    ] {
        let src = format!("{ACC}fn f({params}) -> i64:\n{body}");
        assert!(copies_in(&src, "f") >= 1, "{body}");
    }
}

/// Fable decision 2026-12-23 #8 (bug
/// stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17):
/// value semantics win. A non-hoisted exit between the new holder's creation
/// and the overwrite copies when the old holder can still be observed after
/// the exit (`break` with live source, `continue`, `return acc.items.len()`,
/// `me` method early `return` with caller-visible `self`); exits after which
/// the old holder is dead (`return 0`, `break` with dead source) and pure
/// exits hoisted before the holder window (`if j == 2: break` directly after
/// `nx.items.push(j)`) keep 0 copies.
#[test]
fn exit_before_overwrite_keeps_base_cost() {
    let lp = |store: &str, push: &str, exit: &str, put: &str| {
        format!("{ACC}fn f(n: i64) -> i64:\n    var acc = Acc(items: [], n: 0)\n    var buf: [i64] = []\n    var j = 0\n    while j < n:\n        {store}\n        {push}\n        j = j + 1\n        if j == 2:\n            {exit}\n        {put}\n    acc.items.len() + buf.len()\n")
    };
    // Dead-after-exit `return 0`: old holder `acc` is dead, so call-result
    // holder and whole value-struct local keep 0 copies.
    let pack_dead = lp("var nx = pack(acc.items, j)", "nx.items.push(j)", "return 0", "acc = nx");
    assert_eq!(copies_in(&pack_dead, "f"), 0, "{pack_dead}");
    let whole_dead = lp("var nx = acc", "nx.items.push(j)", "return 0", "acc = nx");
    assert_eq!(copies_in(&whole_dead, "f"), 0, "{whole_dead}");

    // `j = j + 1` before a pure exit: the exit is tested before the holder is
    // made, so it sees the old `acc` without a copy (values are checked by
    // `exit_after_a_scalar_step_sees_the_old_value_without_a_copy`).
    for exit in ["break", "continue", "return acc.items.len() + buf.len()"] {
        let pack = lp("var nx = pack(acc.items, j)", "nx.items.push(j)", exit, "acc = nx");
        assert_eq!(copies_in(&pack, "f"), 0, "{pack}");
        let whole = lp("var nx = acc", "nx.items.push(j)", exit, "acc = nx");
        assert_eq!(copies_in(&whole, "f"), 0, "{whole}");
    }
    for exit in ["break", "continue", "return 0", "return acc.items.len() + buf.len()"] {
        let array = lp("var a = buf", "a.push(j)", exit, "buf = a");
        assert_eq!(copies_in(&array, "f"), 0, "{array}");
        // The same as `pack`, written as a literal.
        let slot = lp("var nx = Acc(items: acc.items, n: j)", "nx.items.push(j)", exit, "acc = nx");
        assert_eq!(copies_in(&slot, "f"), 0, "{slot}");
    }

    // The exit stays where it is, and the copy with it, when the step before it
    // calls, stores or can stop the program, or the test concerns `nx`.
    for exit in ["break", "continue", "return acc.items.len()"] {
        for (step, test) in [
            ("j = next_j(j)", "j == 2"),
            ("j = j + 1\n        log[j] = 7", "j == 2"),
            ("j = j + d / d", "j == 2"),
            ("j = j + log[j]", "j == 2"),
            ("j = j + 1", "nx.items.len() == 2"),
            ("j = j + 1", "grows(nx)"),
        ] {
            let kept = format!(
                "{ACC}fn next_j(j: i64) -> i64:\n    j + 1\n\nfn grows(mut a: Acc) -> bool:\n    a.items.push(1)\n    a.items.len() >= 4\n\nfn f(n: i64, d: i64) -> i64:\n    var acc = Acc(items: [], n: 0)\n    var log = [1, 1, 1, 1, 1, 1, 1, 1]\n    var j = 0\n    while j < n:\n        var nx = pack(acc.items, j)\n        nx.items.push(j)\n        {step}\n        if {test}:\n            {exit}\n        acc = nx\n    acc.items.len() + log[2]\n"
            );
            assert!(copies_in(&kept, "f") >= 1, "{kept}");
        }
    }

    // Hoisted pure non-`nx` exit directly after `nx.items.push(j)` stays 0-copy.
    let hoisted = format!(
        "{ACC}fn f(n: i64, stop: i64) -> i64:\n    var acc = Acc(items: [], n: 0)\n    var j = 0\n    while j < n:\n        var nx = pack(acc.items, j)\n        nx.items.push(j)\n        if j == stop:\n            break\n        acc = nx\n        j = j + 1\n    acc.items.len()\n"
    );
    assert_eq!(copies_in(&hoisted, "f"), 0, "{hoisted}");

    // Non-hoistable exits (depends on `nx` or calls a function) MUST copy when
    // `acc` is live after the loop, and stay 0-copy when `acc` is dead after exit.
    let newval_live = format!(
        "{ACC}fn f(n: i64, stop: i64) -> i64:\n    var acc = Acc(items: [], n: 0)\n    var j = 0\n    while j < n:\n        var nx = pack(acc.items, j)\n        nx.items.push(j)\n        if nx.items.len() == stop + 1:\n            break\n        acc = nx\n        j = j + 1\n    acc.items.len()\n"
    );
    assert!(copies_in(&newval_live, "f") >= 1, "{newval_live}");

    let call_live = format!(
        "{ACC}fn should_stop(j: i64, stop: i64) -> bool:\n    j == stop\n\nfn f(n: i64, stop: i64) -> i64:\n    var acc = Acc(items: [], n: 0)\n    var j = 0\n    while j < n:\n        var nx = pack(acc.items, j)\n        nx.items.push(j)\n        if should_stop(j, stop):\n            break\n        acc = nx\n        j = j + 1\n    acc.items.len()\n"
    );
    assert!(copies_in(&call_live, "f") >= 1, "{call_live}");

    let newval_dead_break = format!(
        "{ACC}fn f(n: i64, stop: i64) -> i64:\n    var acc = Acc(items: [], n: 0)\n    var j = 0\n    while j < n:\n        var nx = pack(acc.items, j)\n        nx.items.push(j)\n        if nx.items.len() == stop + 1:\n            break\n        acc = nx\n        j = j + 1\n    j\n"
    );
    assert_eq!(copies_in(&newval_dead_break, "f"), 0, "{newval_dead_break}");

    // `me` method early `return` leaves `self` observable by caller -> must copy!
    let me = format!("{ACC}struct Holder:\n    items: [i64]\n\nimpl Holder:\n    me step(x: i64):\n        var st = pack(self.items, x)\n        st.items.push(x)\n        if x == 2:\n            return\n        self.items = st.items\n\nfn main():\n    var h = Holder(items: [])\n    h.step(1)\n");
    assert!(result_holder_copies(&me, "Holder.step") >= 1);
}

/// Bug value_struct_stored_twice_shares_array_field_2026-12-15: value-struct
/// stores through a field or index place copy when aliased and written, just
/// like whole-local stores.
#[test]
fn value_struct_field_place_stores_copy_aliased_arrays() {
    for body in [
        // Field targets `w.a = v`, `w.b = v`.
        "    val v = V(data: [1, 2], n: 0)\n    var w = W(a: V(data: [0], n: 0), b: V(data: [0], n: 0))\n    w.a = v\n    w.b = v\n    w.b.data[0] = 9\n    w.a.data[0]\n",
        // A field source read between the take and the store back.
        "    var w = W(a: V(data: [1, 2], n: 0), b: V(data: [0], n: 0))\n    var b = w.a\n    b.data[0] = 9\n    val seen = w.a.data[0]\n    w.a = b\n    seen\n",
        // A field source never stored back.
        "    var w = W(a: V(data: [1, 2], n: 0), b: V(data: [0], n: 0))\n    var b = w.a\n    b.data[0] = 9\n    w.a.data[0]\n",
        // A field source stored into a literal.
        "    var w = W(a: V(data: [1, 2], n: 0), b: V(data: [0], n: 0))\n    var u = W(a: w.a, b: w.a)\n    u.b.data[0] = 9\n    u.a.data[0]\n",
        // Index targets `xs[0] = v`, `xs[1] = v`.
        "    val v = V(data: [1, 2], n: 0)\n    var xs = [V(data: [0], n: 0), V(data: [0], n: 0)]\n    xs[0] = v\n    xs[1] = v\n    xs[1].data[0] = 9\n    xs[0].data[0]\n",
        // Index source never stored back.
        "    var xs = [V(data: [1, 2], n: 0)]\n    var b = xs[0]\n    b.data[0] = 9\n    xs[0].data[0]\n",
        // Field target `w.a = v` then source written.
        "    var v = V(data: [1, 2], n: 0)\n    var w = W(a: V(data: [0], n: 0), b: V(data: [0], n: 0))\n    w.a = v\n    v.data[0] = 9\n    w.a.data[0]\n",
    ] {
        let src = with_vw(&format!("fn f() -> i64:\n{body}"));
        assert!(copies_in(&src, "f") >= 1, "{body}");
    }
}

/// Bug value_struct_array_push_keeps_no_copy_2026-12-16: pushing a value-struct
/// place onto an array must copy the struct block (`AggregateCopy`) and give
/// its array fields private `rt_array_copy` buffers when source or holder writes.
#[test]
fn value_struct_array_push_copies_block_and_aliased_arrays() {
    let src_push_src_write = "struct PS:\n    data: [i64]\n    n: i64\n\nfn f() -> i64:\n    var p = PS(data: [], n: 1)\n    p.data.push(1)\n    var xs: [PS] = []\n    xs.push(p)\n    p.data.push(2)\n    p.n = 7\n    xs[0].data.len() * 10 + xs[0].n\n";
    assert!(agg_copies_in(src_push_src_write, "f") >= 1);
    assert!(copies_in(src_push_src_write, "f") >= 1);

    let src_push_holder_write = "struct PS:\n    data: [i64]\n    n: i64\n\nfn f() -> i64:\n    val p = PS(data: [1, 2], n: 1)\n    var xs: [PS] = []\n    xs.push(p)\n    xs[0].data[0] = 9\n    p.data[0]\n";
    assert!(agg_copies_in(src_push_holder_write, "f") >= 1);
    assert!(copies_in(src_push_holder_write, "f") >= 1);

    let src_push_field = with_vw(
        "fn f() -> i64:\n    var w = W(a: V(data: [1, 2], n: 0), b: V(data: [0], n: 0))\n    var xs: [V] = []\n    xs.push(w.a)\n    w.a.data[0] = 9\n    xs[0].data[0]\n",
    );
    assert!(agg_copies_in(&src_push_field, "f") >= 1);
    assert!(copies_in(&src_push_field, "f") >= 1);

    let src_insert = with_vw(
        "fn f() -> i64:\n    var v = V(data: [1, 2], n: 0)\n    var xs: [V] = []\n    xs = xs.insert(0, v)\n    v.data[0] = 9\n    xs[0].data[0]\n",
    );
    assert!(agg_copies_in(&src_insert, "f") >= 1);
    assert!(copies_in(&src_insert, "f") >= 1);
}

#[test]
fn value_struct_array_push_keeps_no_extra_array_copy_when_unaliased_or_inline() {
    // Inline struct literal pushed onto an array needs neither AggregateCopy nor rt_array_copy.
    let src_inline = "struct PS:\n    data: [i64]\n    n: i64\n\nfn f() -> i64:\n    var xs: [PS] = []\n    xs.push(PS(data: [1], n: 1))\n    xs[0].data[0]\n";
    assert_eq!(agg_copies_in(src_inline, "f"), 0);
    assert_eq!(copies_in(src_inline, "f"), 0);

    // Source dead after push and holder array unwritten: block copied, array stays uncopied.
    let src_dead = "struct PS:\n    data: [i64]\n    n: i64\n\nfn f() -> i64:\n    val p = PS(data: [1, 2], n: 1)\n    var xs: [PS] = []\n    xs.push(p)\n    xs.len()\n";
    assert_eq!(copies_in(src_dead, "f"), 0);

    // Only scalar field `p.n` mutated after push: AggregateCopy protects `n`, 0 array copies.
    let src_scalar_only = "struct PS:\n    data: [i64]\n    n: i64\n\nfn f() -> i64:\n    var p = PS(data: [1], n: 1)\n    var xs: [PS] = []\n    xs.push(p)\n    p.n = 7\n    xs[0].data[0] + xs[0].n\n";
    assert!(agg_copies_in(src_scalar_only, "f") >= 1);
    assert_eq!(copies_in(src_scalar_only, "f"), 0);

    // Option<[i64]> element pushed into `[V?]` must never force AggregateCopy as `V`.
    let src_opt = with_vw(
        "fn f() -> i64:\n    var xs = [V(data: [1, 2], n: 0)]\n    val e: V? = xs[0]\n    var ys: [V?] = []\n    ys.push(e)\n    ys.len()\n",
    );
    assert_eq!(agg_copies_in(&src_opt, "f"), 0);
    assert_eq!(copies_in(&src_opt, "f"), 0);
}

#[test]
fn value_struct_put_back_soundness_rejects_aliased_windows() {
    let lw_src = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nstruct Holder:\n    b: Bld\n\nclass Ctx:\n    builder: Bld\n\nclass Own:\n    ctx: Ctx\n\nstruct St:\n    obj: Ctx\n    k: i64\n\nclass Lw:\n    builder: Bld\n\nimpl Lw:\n    fn peek() -> i64:\n        self.builder.data[0]\n\n    me snap_value() -> i64:\n        var b = self.builder\n        b.emit(1)\n        val snap = b\n        self.builder = b\n        self.builder.emit(2)\n        snap.data.len() * 10 + self.builder.data.len()\n\n    me snap_literal() -> i64:\n        var b = self.builder\n        b.emit(1)\n        val h = Holder(b: b)\n        self.builder = b\n        self.builder.emit(2)\n        h.b.data.len() * 10 + self.builder.data.len()\n\n    me snap_before() -> i64:\n        val snap = self.builder\n        var b = self.builder\n        b.emit(1)\n        self.builder = b\n        snap.data.len() * 10 + self.builder.data.len()\n\n    me after_use() -> i64:\n        var b = self.builder\n        b.emit(1)\n        self.builder = b\n        b.emit(2)\n        self.builder.data.len()\n\n    me cond_put(c: bool) -> i64:\n        var b = self.builder\n        b.emit(1)\n        if c:\n            self.builder = b\n        self.builder.data.len()\n\n    me early_after_write(c: bool) -> i64:\n        var b = self.builder\n        b.emit(1)\n        if c:\n            return 0\n        self.builder = b\n        1\n\n    me self_peek() -> i64:\n        var b = self.builder\n        val k = self.peek()\n        b.emit(k)\n        self.builder = b\n        self.builder.data.len()\n\nfn inner_class_write() -> i64:\n    var o = Own(ctx: Ctx(builder: Bld(data: [])))\n    var c = o.ctx\n    var b = o.ctx.builder\n    b.emit(1)\n    c.builder.emit(5)\n    o.ctx.builder = b\n    c.builder.data.len() * 10 + b.data.len()\n\nfn inner_class_value_root_write() -> i64:\n    var st = St(obj: Ctx(builder: Bld(data: [])), k: 0)\n    var c = st.obj\n    var b = st.obj.builder\n    b.emit(1)\n    c.builder.emit(5)\n    st.obj.builder = b\n    c.builder.data.len() * 10 + b.data.len()\n\nfn inner_class_copy_before() -> i64:\n    var o = Own(ctx: Ctx(builder: Bld(data: [])))\n    var c = o.ctx\n    val snap = c.builder\n    var b = o.ctx.builder\n    b.emit(1)\n    o.ctx.builder = b\n    snap.data.len() * 10 + o.ctx.builder.data.len()\n";
    for fn_name in [
        "Lw.snap_value",
        "Lw.snap_literal",
        "Lw.snap_before",
        "Lw.after_use",
        "Lw.cond_put",
        "Lw.early_after_write",
        "Lw.self_peek",
        "inner_class_write",
        "inner_class_value_root_write",
        "inner_class_copy_before",
    ] {
        assert!(copies_in(lw_src, fn_name) >= 1, "{fn_name} must copy");
    }

    let nested_live = format!(
        "{WS}    me f(x: i64) -> i64:\n        var b = self.builder\n        var m = b.module\n        m.insts.push(x)\n        self.builder = b\n        m.insts.len()\n"
    );
    assert!(copies_in(&nested_live, "Lw.f") >= 1, "nested_live must copy");

    let global_src = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nclass Lw:\n    builder: Bld\n\nvar g_lw: Lw? = nil\n\nfn poke():\n    if val Some(lw) = g_lw:\n        lw.builder.emit(9)\n\nimpl Lw:\n    me f() -> i64:\n        var b = self.builder\n        poke()\n        b.emit(1)\n        self.builder = b\n        self.builder.data.len()\n";
    assert!(copies_in(global_src, "Lw.f") >= 1, "call with reaching global must copy");
}

#[test]
fn mir_lowering_style_take_put_back_with_constants_and_self_helper_keeps_no_copy() {
    let src = "const PASS_TAG: i64 = 1\nconst PASS_ANY = 1\nconst NAME = \"mir\"\nval CODES: [i64] = [1, 2]\n\nstruct Op:\n    kind: i64\n\nstruct Bld:\n    insts: [i64]\n    count: i64\n    unwind: i64?\n\nimpl Bld:\n    me emit_call(op: Op, args: [Op], ty: i64) -> i64?:\n        self.insts.push(args.len() + ty)\n        Some(self.insts.len())\n    me new_temp(ty: i64) -> i64:\n        self.count = self.count + ty\n        self.count\n\nfn helper_op(x: i64) -> Op:\n    Op(kind: x + PASS_ANY + NAME.len() + CODES.len())\n\nclass MirLow:\n    builder: Bld\n    flag: i64\n\nimpl MirLow:\n    fn len_operand() -> Op:\n        Op(kind: self.flag + PASS_TAG)\n\n    me copy_arr(x: i64) -> i64:\n        var b_opt = self.builder\n        if b_opt.unwind.?:\n            return 0\n        self.builder = b_opt\n        var b_len = self.builder\n        val c = b_len.emit_call(self.len_operand(), [helper_op(x)], 8)\n        val len_local = c ?? b_len.new_temp(8)\n        self.builder = b_len\n        var b_new = self.builder\n        b_new.emit_call(Op(kind: len_local), [helper_op(len_local)], 8)\n        self.builder = b_new\n        val snap_after = self.builder\n        snap_after.insts.len()\n";
    assert_eq!(copies_in(src, "MirLow.copy_arr"), 0);

    // Loop whose body mutates `b` after an early return must still copy (iteration 1+ returns after mutation).
    let loop_ret = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nclass Lw:\n    builder: Bld\n\nimpl Lw:\n    me f(n: i64, c: bool) -> i64:\n        var b = self.builder\n        var i = 0\n        while i < n:\n            if c:\n                return 0\n            b.emit(i)\n            i = i + 1\n        self.builder = b\n        self.builder.data.len()\n";
    assert!(copies_in(loop_ret, "Lw.f") >= 1);

    // Tuple field target lowers cleanly without panicking the consumed-copy guard.
    let tuple_assign = with_vw(
        "fn f() -> i64:\n    val v = V(data: [1, 2], n: 0)\n    var t = (V(data: [0], n: 0), V(data: [0], n: 0))\n    t.0 = v\n    t.1 = v\n    t.1.data.len()\n",
    );
    let _ = copies_in(&tuple_assign, "f");

    // Erased `[Any]` receiver `push` copies a pushed value-struct place block.
    let erased_push = "struct PS:\n    data: [i64]\n    n: i64\n\nfn f(bs: [Any]) -> i64:\n    var a = bs[0]\n    val p = PS(data: [1], n: 2)\n    a.push(p)\n    a.len()\n";
    assert!(agg_copies_in(erased_push, "f") >= 1);

    // Dead-append `[PS]` array must not leave an unconsumed `pending_struct_array_copies` entry.
    let dead_push = "struct PS:\n    data: [i64]\n    n: i64\n\nfn f() -> i64:\n    var p = PS(data: [1], n: 2)\n    var xs: [PS] = []\n    xs.push(p)\n    p.data.push(3)\n    p.data.len()\n";
    let _ = copies_in(dead_push, "f");
}

#[test]
fn value_struct_put_back_p1_review_regressions_copy() {
    // P1-1: `val REGISTRY = [mk_lw()]` / `val CACHE = {}` / `val HOLDER = Some(mk_lw())` / `val G = mk_lw()`
    // have TypeId::ANY and sit in `immutable_globals`, yet can hold mutable/class graphs.
    let imm_registry = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nclass Lw:\n    builder: Bld\n\nfn mk_lw() -> Lw:\n    Lw(builder: Bld(data: []))\n\nval REGISTRY = [mk_lw()]\n\nfn poke():\n    REGISTRY[0].builder.emit(9)\n\nimpl Lw:\n    me f() -> i64:\n        var b = self.builder\n        poke()\n        b.emit(1)\n        self.builder = b\n        self.builder.data.len()\n";
    assert!(copies_in(imm_registry, "Lw.f") >= 1, "immutable ANY array global REGISTRY must copy");

    let imm_cache = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nclass Lw:\n    builder: Bld\n\nval CACHE = {}\n\nfn poke():\n    val _x = CACHE\n\nimpl Lw:\n    me f() -> i64:\n        var b = self.builder\n        poke()\n        b.emit(1)\n        self.builder = b\n        self.builder.data.len()\n";
    assert!(copies_in(imm_cache, "Lw.f") >= 1, "immutable ANY dict global CACHE must copy");

    let imm_holder = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nclass Lw:\n    builder: Bld\n\nfn mk_lw() -> Lw:\n    Lw(builder: Bld(data: []))\n\nval HOLDER = Some(mk_lw())\n\nfn poke():\n    if val Some(lw) = HOLDER:\n        lw.builder.emit(9)\n\nimpl Lw:\n    me f() -> i64:\n        var b = self.builder\n        poke()\n        b.emit(1)\n        self.builder = b\n        self.builder.data.len()\n";
    assert!(copies_in(imm_holder, "Lw.f") >= 1, "immutable ANY Option global HOLDER must copy");

    let imm_ctor = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nclass Lw:\n    builder: Bld\n\nimpl Lw:\n    static fn create() -> Lw:\n        Lw(builder: Bld(data: []))\n\n    me f() -> i64:\n        var b = self.builder\n        poke()\n        b.emit(1)\n        self.builder = b\n        self.builder.data.len()\n\nval G = Lw.create()\n\nfn poke():\n    G.builder.emit(9)\n";
    assert!(copies_in(imm_ctor, "Lw.f") >= 1, "immutable ANY ctor global G must copy");

    // P1-2(a): `break` inside a nested take inside a loop skips `b.module = m` after mutation.
    let nested_break = "struct Module:\n    insts: [i64]\n    names: [text]\n\nstruct Bld:\n    module: Module\n    count: i64\n\nclass Lw:\n    builder: Bld\n\nimpl Lw:\n    me f(c: bool, flag: bool) -> i64:\n        var b = self.builder\n        while c:\n            var m = b.module\n            m.insts.push(1)\n            if flag:\n                break\n            b.module = m\n        self.builder = b\n        self.builder.module.insts.len()\n";
    assert!(copies_in(nested_break, "Lw.f") >= 1, "break inside nested take must copy");

    // P1-2(b): inside a nested take `var m = b.module`, `b` itself is still a taken local,
    // not a sibling-exempted root.
    let nested_b_other = "struct Module:\n    insts: [i64]\n\nstruct Bld2:\n    module: Module\n    other: [i64]\n\nimpl Bld2:\n    me add_other(x: i64):\n        self.other.push(x)\n\nclass Lw2:\n    builder: Bld2\n\nimpl Lw2:\n    me read_other() -> i64:\n        var b = self.builder\n        var m = b.module\n        val snap = b.other\n        m.insts.push(1)\n        b.module = m\n        b.other.push(9)\n        self.builder = b\n        snap.len()\n\n    me mut_other_then_ret(c: bool) -> i64:\n        var b = self.builder\n        var m = b.module\n        b.other.push(9)\n        if c:\n            return 0\n        m.insts.push(1)\n        b.module = m\n        self.builder = b\n        1\n\n    me call_other_then_ret(c: bool) -> i64:\n        var b = self.builder\n        var m = b.module\n        b.add_other(9)\n        if c:\n            return 0\n        m.insts.push(1)\n        b.module = m\n        self.builder = b\n        1\n";
    for fn_name in ["Lw2.read_other", "Lw2.mut_other_then_ret", "Lw2.call_other_then_ret"] {
        assert!(copies_in(nested_b_other, fn_name) >= 1, "{fn_name} must copy");
    }

    // P1-2(c): nested take inside a branch followed by a mention of `m` later in the outer window
    // (before `self.builder = b`) must copy.
    let nested_branch_mention_after = "struct Module:\n    insts: [i64]\n    names: [text]\n\nstruct Bld:\n    module: Module\n    count: i64\n\nclass Lw:\n    builder: Bld\n\nimpl Lw:\n    me f(c: bool) -> i64:\n        var b = self.builder\n        var m = Module(insts: [], names: [])\n        if c:\n            m = b.module\n            m.insts.push(1)\n            b.module = m\n        val bad = m.insts.len()\n        self.builder = b\n        bad\n";
    assert!(
        copies_in(nested_branch_mention_after, "Lw.f") >= 1,
        "branch nested take with outer-window mention after must copy"
    );

    // P1-3: `b.emit_and_poke(1)`, direct global read/write in window, and UFCS `b.data.stash()`
    // must reject put-back / mark mutated.
    let p1_3_src = "struct Bld:\n    data: [i64]\n\nfn poke():\n    if val Some(lw) = g_lw:\n        lw.builder.data.push(9)\n\nfn stash(xs: [i64]) -> i64:\n    xs.push(9)\n    xs.len()\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n    me emit_and_poke(x: i64):\n        self.data.push(x)\n        poke()\n    me emit_and_poke_ret(x: i64) -> i64:\n        self.data.push(x)\n        poke()\n        x\n\nclass Lw:\n    builder: Bld\n\nvar g_lw: Lw? = nil\n\nimpl Lw:\n    me stmt_b_poke() -> i64:\n        var b = self.builder\n        b.emit_and_poke(1)\n        self.builder = b\n        self.builder.data.len()\n\n    me expr_b_poke() -> i64:\n        var b = self.builder\n        val k = b.emit_and_poke_ret(1)\n        self.builder = b\n        self.builder.data.len() + k\n\n    me ufcs_stash_ret() -> i64:\n        var b = self.builder\n        if b.data.stash() == 0:\n            return 0\n        b.emit(1)\n        self.builder = b\n        self.builder.data.len()\n";
    for fn_name in ["Lw.stmt_b_poke", "Lw.expr_b_poke", "Lw.ufcs_stash_ret"] {
        assert!(copies_in(p1_3_src, fn_name) >= 1, "{fn_name} must copy");
    }

    let direct_any_global = "struct Bld:\n    data: [i64]\n\nimpl Bld:\n    me emit(x: i64):\n        self.data.push(x)\n\nclass Lw:\n    builder: Bld\n\nvar g_any: Any = 0\n\nimpl Lw:\n    fn helper_read() -> i64:\n        val _g = g_any\n        1\n\n    me f() -> i64:\n        var b = self.builder\n        val _g = g_any\n        b.emit(1)\n        self.builder = b\n        self.builder.data.len()\n\n    me g() -> i64:\n        var b = self.builder\n        val k = self.helper_read()\n        b.emit(k)\n        self.builder = b\n        self.builder.data.len()\n";
    assert!(copies_in(direct_any_global, "Lw.f") >= 1, "direct ANY global read must copy");
    assert!(copies_in(direct_any_global, "Lw.g") >= 1, "self helper reading ANY global must copy");
}

/// A `me` receiver (or a `mut` parameter) whose field is overwritten before
/// it is read again hands the new value back to the caller, so the call
/// result is the old buffer's only holder. A by-value parameter's caller
/// still holds it (`source_still_readable_after_the_store_copies`).
#[test]
fn mut_receiver_field_overwritten_keeps_no_copy() {
    let me = format!("{ACC}struct Holder:\n    items: [i64]\n    total: i64\n\nimpl Holder:\n    me step(x: i64):\n        var st = pack(self.items, x)\n        st.items.push(x)\n        self.items = st.items\n\nfn main():\n    var h = Holder(items: [], total: 0)\n    h.step(1)\n");
    assert_eq!(result_holder_copies(&me, "Holder.step"), 0);
    let by_mut = format!("{ACC}fn f(mut acc: Acc) -> i64:\n    var nx = pack(acc.items, 1)\n    nx.items[0] = 9\n    acc.items = [5]\n    nx.items[0]\n");
    assert_eq!(result_holder_copies(&by_mut, "f"), 0);
}

/// `rt_array_copy` calls whose argument is passed on to a call (the copy of
/// a kept argument), not the copy a field store makes.
fn result_holder_copies(source: &str, function: &str) -> usize {
    let mir = compile_to_mir(source).expect("source must lower to MIR");
    let f = mir.functions.iter().find(|f| f.name == function).unwrap_or_else(|| panic!("function {function} not found"));
    let insts: Vec<&MirInst> = f.blocks.iter().flat_map(|b| &b.instructions).collect();
    insts
        .iter()
        .filter_map(|i| match i {
            MirInst::Call { dest: Some(d), target, .. } if target == &CallTarget::from_name("rt_array_copy") => Some(*d),
            _ => None,
        })
        .filter(|d| insts.iter().any(|i| matches!(i, MirInst::Call { args, target, .. } if args.contains(d) && target != &CallTarget::from_name("rt_array_copy"))))
        .count()
}

fn dict_copies_in(source: &str, function: &str) -> usize {
    let ast = simple_parser::Parser::new(source).parse().expect("parse failed");
    let hir = crate::hir::lower_lenient(&ast).expect("hir lower failed");
    let mir = crate::mir::lower_to_mir(&hir).expect("source must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_dict_copy")))
        .count()
}

fn lenient_copies_in(source: &str, function: &str) -> usize {
    let ast = simple_parser::Parser::new(source).parse().expect("parse failed");
    let hir = crate::hir::lower_lenient(&ast).expect("hir lower failed");
    let mir = crate::mir::lower_to_mir(&hir).expect("source must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy")))
        .count()
}

#[test]
fn container_fields_and_extracted_bindings_copy_only_when_written() {
    let dict_written = "struct DictBox:\n    entries: Dict<text, i64>\n\nfn f() -> i64:\n    var a = DictBox(entries: {\"k\": 11})\n    var b = a\n    b.entries[\"k\"] = 91\n    a.entries[\"k\"]\n";
    assert_eq!(dict_copies_in(dict_written, "f"), 1);

    let dict_readonly = "struct DictBox:\n    entries: Dict<text, i64>\n\nfn f() -> i64:\n    var a = DictBox(entries: {\"k\": 11})\n    var b = a\n    a.entries[\"k\"] + b.entries[\"k\"]\n";
    assert_eq!(dict_copies_in(dict_readonly, "f"), 0);

    let opt_written = "struct OptBox:\n    items: [i64]?\n\nfn f() -> i64:\n    var a = OptBox(items: Some([11, 22]))\n    var b = a\n    if val Some(xs) = b.items:\n        xs[0] = 91\n    match a.items:\n        case Some(xs): xs[0]\n        case nil: -1\n";
    // Static MIR count includes both the boxed `Option::Some` branch and the
    // flat-nullable fallback branch of `copy_optional_container` (1 executes).
    assert_eq!(lenient_copies_in(opt_written, "f"), 2);

    let opt_readonly = "fn f() -> i64:\n    val opt: [i64]? = Some([11, 22])\n    if val Some(xs) = opt:\n        return xs[0] + (opt ?? [0]).len()\n    0\n";
    assert_eq!(lenient_copies_in(opt_readonly, "f"), 0);

    let standalone_opt_written = "fn f() -> i64:\n    val opt: [i64]? = Some([11, 22])\n    if val Some(xs) = opt:\n        xs[0] = 91\n    (opt ?? [0])[0]\n";
    assert_eq!(lenient_copies_in(standalone_opt_written, "f"), 1);

    let dict_opt_written = "fn f() -> i64:\n    val opt: Dict<text, i64>? = Some({\"k\": 11})\n    if val Some(m) = opt:\n        m[\"k\"] = 91\n    match opt:\n        case Some(m): m[\"k\"]\n        case nil: 0\n";
    assert_eq!(dict_copies_in(dict_opt_written, "f"), 1);

    let dict_opt_readonly = "fn f() -> i64:\n    val opt: Dict<text, i64>? = Some({\"k\": 11})\n    if val Some(m) = opt:\n        return m[\"k\"]\n    0\n";
    assert_eq!(dict_copies_in(dict_opt_readonly, "f"), 0);

    let dict_tuple_written = "fn f() -> i64:\n    val t = ({\"k\": 11}, 7)\n    val (m, _) = t\n    m[\"k\"] = 91\n    t.0[\"k\"]\n";
    assert_eq!(dict_copies_in(dict_tuple_written, "f"), 1);

    let dict_result_written = "fn f() -> i64:\n    val res: Result<Dict<text, i64>, text> = Ok({\"k\": 11})\n    match res:\n        case Ok(m): m[\"k\"] = 91\n        case Err(_): pass\n    res.unwrap()[\"k\"]\n";
    assert_eq!(dict_copies_in(dict_result_written, "f"), 1);

    let dict_field_assign = "struct DictBox:\n    entries: Dict<text, i64>\n\nfn f() -> i64:\n    var d = {\"k\": 11}\n    var box = DictBox(entries: {\"k\": 0})\n    box.entries = d\n    d[\"k\"] = 91\n    box.entries[\"k\"]\n";
    assert_eq!(dict_copies_in(dict_field_assign, "f"), 1);
}

#[test]
fn recursive_struct_enum_container_copy_terminates_without_stack_overflow() {
    let mutual_cycle = "\
struct ExprNode:
    kind: ExprKind
    tags: [i64]

enum ExprKind:
    Leaf([i64])
    Unary(ExprNode)
    Pair(ExprNode, [i64])

fn f() -> i64:
    var a = ExprNode(kind: ExprKind.Leaf([1, 2]), tags: [10, 20])
    var b = a
    match b.kind:
        case ExprKind.Leaf(xs): xs[0] = 99
        case ExprKind.Unary(_): pass
        case ExprKind.Pair(_, ys): ys[0] = 99
    match a.kind:
        case ExprKind.Leaf(xs): xs[0]
        case _: -1
";
    assert!(lenient_copies_in(mutual_cycle, "f") >= 1);

    let self_cycle = "\
struct LinkedNode:
    items: [i64]
    next: LinkedNode?

fn g() -> i64:
    var a = LinkedNode(items: [1, 2], next: nil)
    var b = a
    b.items[0] = 77
    if val Some(n) = b.next:
        n.items[0] = 99
    a.items[0]
";
    assert!(lenient_copies_in(self_cycle, "g") >= 1);
}

#[test]
fn readonly_dict_wrapper_and_helper_in_loop_emits_zero_dict_copies() {
    let src = "\
class Evidence:
    items: [i64]

fn _collect(inv: Dict<text, text>, sel: Dict<text, text>, k: text) -> Evidence:
    var out: [i64] = []
    if inv.contains_key(k):
        val v = inv[k]
        if sel.contains_key(k) and sel[k] == v:
            out.push(1)
    Evidence(items: out)

fn reads_prevalidated(inv: Dict<text, text>, sel: Dict<text, text>, k: text) -> Evidence:
    if not inv.contains_key(k) or not sel.contains_key(k):
        return Evidence(items: [])
    if inv[k] != sel[k]:
        return Evidence(items: [])
    _collect(inv, sel, k)

fn driver(inv: Dict<text, text>, sel: Dict<text, text>, keys: [text]) -> i64:
    var total = 0
    for k in keys:
        var ev = reads_prevalidated(inv, sel, k)
        ev.items.push(1)
        total = total + ev.items.len()
    total
";
    assert_eq!(dict_copies_in(src, "driver"), 0);
}

#[test]
fn readonly_value_struct_dict_index_in_loop_emits_zero_dict_copies() {
    let src = "\
struct SurfaceIndex:
    by_name: Dict<text, i64>
    by_path: Dict<text, i64>

class Surface:
    name: text

fn lookup(surfaces: [Surface], idx: SurfaceIndex, name: text) -> Surface?:
    if idx.by_name.contains_key(name):
        return Some(surfaces[idx.by_name[name]])
    if idx.by_path.contains_key(name):
        return Some(surfaces[idx.by_path[name]])
    nil

fn driver(surfaces: [Surface], idx: SurfaceIndex, names: [text]) -> i64:
    var hits = 0
    for n in names:
        val found = lookup(surfaces, idx, n)
        if val Some(s) = found:
            s.name = \"updated\"
            hits = hits + 1
    hits
";
    assert_eq!(dict_copies_in(src, "driver"), 0);
}

#[test]
fn helper_retaining_dict_param_in_result_still_copies_on_mutation() {
    let src = "\
class DictHolder:
    d: Dict<text, text>

fn _wrap(d: Dict<text, text>) -> DictHolder:
    DictHolder(d: d)

fn forward_wrap(d: Dict<text, text>) -> DictHolder:
    _wrap(d)

fn driver(keys: [text]) -> i64:
    var inv: Dict<text, text> = {\"k\": \"v\"}
    for _k in keys:
        val h = forward_wrap(inv)
        h.d[\"x\"] = \"y\"
    inv.len()
";
    assert!(dict_copies_in(src, "driver") >= 1);
}

#[test]
fn readonly_multi_dict_loop_with_rebind_and_scalar_array_for_emits_zero_copies() {
    let src = "\
struct Evidence:
    items: [i64]

fn _collect(inv: Dict<text, text>, sel: Dict<text, text>, k: text) -> Evidence:
    var out: [i64] = []
    if inv.contains_key(k):
        val v = inv[k]
        if sel.contains_key(k) and sel[k] == v:
            out.push(1)
    Evidence(items: out)

fn reads_prevalidated(k: text, inv: Dict<text, text>, sel: Dict<text, text>) -> Evidence:
    if not inv.contains_key(k) or not sel.contains_key(k):
        return Evidence(items: [])
    if inv[k] != sel[k]:
        return Evidence(items: [])
    _collect(inv, sel, k)

fn reads_with_roots(k: text, roots: [text], inv: Dict<text, text>, sel: Dict<text, text>) -> Evidence:
    for r in roots:
        if r == k:
            return reads_prevalidated(k, inv, sel)
    Evidence(items: [])

fn driver(keys: [text], roots: [text]) -> i64:
    var inv: Dict<text, text> = {\"a\": \"1\"}
    var sel: Dict<text, text> = {\"a\": \"1\"}
    var total = 0
    for k in keys:
        val ev1 = reads_prevalidated(k, inv, sel)
        val ev2 = reads_with_roots(k, roots, inv, sel)
        total = total + ev1.items.len() + ev2.items.len()
        inv = inv
        sel = sel
    total
";
    assert_eq!(dict_copies_in(src, "driver"), 0);
    assert_eq!(lenient_copies_in(src, "driver"), 0);
}

#[test]
fn two_dict_callee_mutating_second_dict_copies_aliased_caller_dict() {
    let src = "\
fn touch_second(d1: Dict<text, i64>, d2: Dict<text, i64>, k: text) -> i64:
    d2[k] = 7
    if d1.contains_key(k): d1[k] else: 0

fn driver() -> i64:
    var d: Dict<text, i64> = {\"k\": 1}
    val x = touch_second(d, d, \"k\")
    x + d[\"k\"]
";
    assert!(dict_copies_in(src, "driver") >= 1);
}

#[test]
fn imported_enum_returning_callee_does_not_copy_dict_or_array_args() {
    let src = "\
enum ReadOutcome:
    OkItem(i64)
    ErrItem(text)

fn imported_reads_prevalidated(k: text, inv: Dict<text, text>, sel: Dict<text, text>) -> Result<i64, text>:
    if inv.contains_key(k) and sel.contains_key(k):
        return Ok(1)
    Err(\"missing\")

fn imported_reads_full(k: text, roots: [text], inv: Dict<text, text>, sel: Dict<text, text>) -> ReadOutcome:
    if roots.len() > 0 and inv.contains_key(k) and sel.contains_key(k):
        return ReadOutcome.OkItem(1)
    ReadOutcome.ErrItem(\"missing\")

fn driver(keys: [text], roots: [text], prevalidated: bool) -> i64:
    var inv: Dict<text, text> = {\"a\": \"1\"}
    var sel: Dict<text, text> = {\"a\": \"1\"}
    var total = 0
    for k in keys:
        if prevalidated:
            val r = imported_reads_prevalidated(k, inv, sel)
            if r.is_ok():
                total = total + 1
        else:
            val o = imported_reads_full(k, roots, inv, sel)
            match o:
                case ReadOutcome.OkItem(n): total = total + n
                case ReadOutcome.ErrItem(_): pass
    inv[\"z\"] = \"2\"
    sel[\"z\"] = \"2\"
    total + roots.len() + inv.len() + sel.len()
";
    let ast = simple_parser::Parser::new(src).parse().expect("parse failed");
    let mut hir = crate::hir::lower_lenient(&ast).expect("hir lower failed");
    hir.functions.retain(|f| f.name == "driver");
    hir.imported_function_names
        .insert("imported_reads_prevalidated".to_string());
    hir.imported_function_names.insert("imported_reads_full".to_string());
    let mir = crate::mir::lower_to_mir(&hir).expect("driver must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == "driver")
        .expect("driver MIR function not found");
    let dict_copies = f
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_dict_copy")))
        .count();
    let array_copies = f
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy")))
        .count();
    assert_eq!(dict_copies, 0);
    assert_eq!(array_copies, 0);
}

#[test]
fn real_enum_variant_ctor_still_copies_mutated_array_payload() {
    let src = "\
enum Bag:
    Hold([i64])
    Empty

fn f() -> i64:
    var xs = [1, 2, 3]
    val b = Bag.Hold(xs)
    xs[0] = 99
    match b:
        case Bag.Hold(ys): ys[0]
        case Bag.Empty: -1
";
    assert!(lenient_copies_in(src, "f") >= 1);
}

#[test]
fn readonly_dict_callee_calling_foreign_scalar_helper_emits_zero_dict_copies() {
    let src = "\
extern fn check_digest(s: text) -> bool

fn reads_prevalidated(inv: Dict<text, text>, sel: Dict<text, text>, k: text) -> i64:
    if not inv.contains_key(k) or not sel.contains_key(k):
        return 0
    if inv[k] != sel[k] or not check_digest(sel[k]):
        return 0
    1

fn driver(keys: [text]) -> i64:
    var inv: Dict<text, text> = {\"a\": \"1\"}
    var sel: Dict<text, text> = {\"a\": \"1\"}
    var total = 0
    for k in keys:
        total = total + reads_prevalidated(inv, sel, k)
        inv = inv
        sel = sel
    total
";
    assert_eq!(dict_copies_in(src, "driver"), 0);
    assert_eq!(lenient_copies_in(src, "driver"), 0);
}

#[test]
fn readonly_byte_slice_helper_in_loop_emits_zero_array_copies() {
    let src = "\
extern fn read_header(buf: [u8]) -> i64

fn slice_bytes(data: [u8], offset: i64, count: i64) -> Result<[u8], text>:
    if offset < 0 or count < 0 or offset + count > data.len():
        return Err(\"oob\")
    val result: [u8] = data[offset:offset + count]
    Ok(result)

fn parse_sections(data: [u8], n: i64) -> [[u8]]:
    var out: [[u8]] = []
    var i: i64 = 0
    while i < n:
        val hdr = read_header(data)
        val chunk = slice_bytes(data, i, 2)
        if chunk.is_err():
            return out
        out = out.push(chunk.unwrap())
        i = i + hdr + 1
    out
";
    assert_eq!(lenient_copies_in(src, "parse_sections"), 0);
}

#[test]
fn nested_mutable_array_slice_helper_still_copies_when_mutated() {
    let src = "\
fn slice_nested(rows: [[i64]], start: i64, end: i64) -> [[i64]]:
    rows[start:end]

fn driver() -> i64:
    var rows: [[i64]] = [[1, 2], [3, 4]]
    val sub = slice_nested(rows, 0, 1)
    rows.push([5, 6])
    sub.len()
";
    assert!(lenient_copies_in(src, "driver") >= 1);
}

#[test]
fn pre_write_exit_with_surviving_or_returned_holder_copies() {
    // Repro 3a: outer `nx` survives `break` before first write and mutates
    // `nx.items` after the loop while `acc` is still live.
    let outer_break = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

fn driver() -> i64:
    var acc = Acc(items: [10], n: 0)
    var nx = Acc(items: [], n: 0)
    var j = 0
    while j < 3:
        j = j + 1
        nx = pack(acc.items, j)
        if j == 1:
            break
        acc = nx
    nx.items.push(99)
    acc.items.len()
";
    assert!(copies_in(outer_break, "driver") >= 1);

    // Repro 3b: `return nx` escapes the new holder before `self.items = nx.items`.
    let return_holder = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

struct Holder:
    items: [i64]

impl Holder:
    me try_take(stop: bool) -> Acc:
        var nx = pack(self.items, 1)
        if stop:
            return nx
        self.items = nx.items
        nx
";
    assert!(copies_in(return_holder, "Holder.try_take") >= 1);

    // Pass-2 Repro 2a: stashing `nx` into a class field inside a pre-write
    // early-exit branch before `return` must copy at `pack(self.acc.items, 1)`
    // even though `nx.items.push(1)` happens after the `if stop:` statement.
    let stash_field = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

class Sink:
    var saved: Acc

struct Holder:
    acc: Acc

impl Holder:
    me try_stash(mut sink: Sink, stop: bool):
        var nx = pack(self.acc.items, 1)
        if stop:
            sink.saved = nx
            return
        nx.items.push(1)
        self.acc = nx
";
    assert!(copies_in(stash_field, "Holder.try_stash") >= 1);

    // Pass-2 Repro 2b: passing `nx` to a helper call inside a pre-write
    // early-exit branch before `return` must copy at `pack(self.acc.items, 1)`.
    let stash_call = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

class Sink:
    var saved: Acc

fn stash(mut sink: Sink, a: Acc):
    sink.saved = a

struct Holder:
    acc: Acc

impl Holder:
    me try_stash_call(mut sink: Sink, stop: bool):
        var nx = pack(self.acc.items, 1)
        if stop:
            stash(sink, nx)
            return
        nx.items.push(1)
        self.acc = nx
";
    assert!(copies_in(stash_call, "Holder.try_stash_call") >= 1);

    // Pass-3 Repro 1a: `StructInit` + 0-arg `MethodCall` inside a pre-write exit.
    let stash_runner = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

class Sink:
    var saved: Acc

class Stasher:
    var sink: Sink
    var acc: Acc

impl Stasher:
    me run():
        self.sink.saved = self.acc

struct Holder:
    acc: Acc

impl Holder:
    me try_stash_runner(mut sink: Sink, stop: bool):
        var nx = pack(self.acc.items, 1)
        if stop:
            Stasher(sink: sink, acc: nx).run()
            return
        nx.items.push(1)
        self.acc = nx
";
    assert!(copies_in(stash_runner, "Holder.try_stash_runner") >= 1);

    // Pass-3 Repro 1b: out-of-order named args (`LetIn`) inside a pre-write exit.
    let stash_named = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

class Sink:
    var saved: Acc

fn next_tag() -> i64:
    1

fn stash_tagged(tag: i64, mut sink: Sink, a: Acc):
    sink.saved = a

struct Holder:
    acc: Acc

impl Holder:
    me try_stash_named(mut sink: Sink, stop: bool):
        var nx = pack(self.acc.items, 1)
        if stop:
            stash_tagged(a: nx, tag: next_tag(), sink: sink)
            return
        nx.items.push(1)
        self.acc = nx
";
    assert!(copies_in(stash_named, "Holder.try_stash_named") >= 1);

    // Pass-3 Repro 1c: `for item in [nx]:` inside a pre-write exit.
    let stash_for = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

class Sink:
    var saved: Acc

struct Holder:
    acc: Acc

impl Holder:
    me try_stash_for(mut sink: Sink, stop: bool):
        var nx = pack(self.acc.items, 1)
        if stop:
            for item in [nx]:
                sink.saved = item
            return
        nx.items.push(1)
        self.acc = nx
";
    assert!(copies_in(stash_for, "Holder.try_stash_for") >= 1);

    // Pass-3 Repro 2: closure-captured `acc` remains observable on `return read_len()`.
    let closure_capture = "\
struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

fn leak_via_closure() -> i64:
    var acc = Acc(items: [1, 2, 3], n: 0)
    val read_len = \\: acc.items.len()
    var nx = pack(acc.items, 1)
    nx.items.push(99)
    if nx.items.len() == 4:
        return read_len()
    acc = nx
    acc.items.len()
";
    assert!(copies_in(closure_capture, "leak_via_closure") >= 1);

    // Pass-4 Repro 3a: escaping holder via out-of-order named args inside `Index.index`.
    let stash_in_index = "\
struct Boxed:
    v: i64

struct Acc:
    items: [i64]
    boxes: [Boxed]

fn pack(a: [i64], bs: [Boxed]) -> Acc:
    Acc(items: a, boxes: bs)

class Sink:
    var saved: Acc

fn next_tag() -> i64:
    1

fn stash_tagged_zero(tag: i64, mut sink: Sink, a: Acc) -> i64:
    sink.saved = a
    0

struct Holder:
    acc: Acc

impl Holder:
    me try_stash_in_index(mut sink: Sink, stop: bool):
        var nx = pack(self.acc.items, self.acc.boxes)
        if stop:
            if nx.boxes[stash_tagged_zero(a: nx, tag: next_tag(), sink: sink)].v == 7:
                return
        nx.items.push(1)
        self.acc = nx
";
    assert!(copies_in(stash_in_index, "Holder.try_stash_in_index") >= 1);

    // Pass-4 Repro 3b: 0-arg UFCS method on array place escaping the array.
    let stash_ufcs = "\
var G_SINK: [[i64]] = []

struct Acc:
    items: [i64]
    n: i64

fn pack(a: [i64], n: i64) -> Acc:
    Acc(items: a, n: n)

fn stash_arr(xs: [i64]) -> i64:
    G_SINK.push(xs)
    0

struct Holder:
    acc: Acc

impl Holder:
    me try_stash_ufcs(stop: bool):
        var nx = pack(self.acc.items, 1)
        if stop:
            if nx.items.stash_arr() == 0:
                return
        nx.items.push(1)
        self.acc = nx
";
    assert!(copies_in(stash_ufcs, "Holder.try_stash_ufcs") >= 1);
}

#[test]
fn transfer_exit_walk_frees_on_match_and_if_expr_continue() {
    let calls_in_jit = |source: &str, function: &str, callee: &str| -> usize {
        let mut parser = simple_parser::Parser::new(source);
        let ast = parser.parse().expect("parse failed");
        let hir_module = crate::hir::lower(&ast).expect("hir lower failed");
        let mir = crate::mir::lower::lower_to_mir_jit(&hir_module).expect("jit MIR lower failed");
        let f = mir
            .functions
            .iter()
            .find(|f| f.name == function)
            .unwrap_or_else(|| panic!("function {function} not found"));
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
            .count()
    };

    // Pass-5 P1-1: `continue` inside `HirStmt::Let` + `HirExprKind::LetIn` (`match`)
    // must record `nx` in `transfer_exit_locals` and free `nx` + its copied array.
    let match_cont = "\
struct Box:
    items: [i64]
    tag: i64

fn pack(items: [i64], tag: i64) -> Box:
    Box(items: items, tag: tag)

fn match_continue() -> i64:
    var acc = Box(items: [1, 2, 3, 4], tag: 0)
    var j = 0
    while j < 10:
        j = j + 1
        var nx = pack(acc.items, j)
        nx.items.push(j)
        val step = match j % 2:
            case 1: continue
            case _: 1
        nx.tag = nx.tag + step
        acc = nx
    acc.items.len() + acc.tag
";
    let if_expr_cont = "\
struct Box:
    items: [i64]
    tag: i64

fn pack(items: [i64], tag: i64) -> Box:
    Box(items: items, tag: tag)

fn if_expr_continue() -> i64:
    var acc = Box(items: [1, 2, 3, 4], tag: 0)
    var j = 0
    while j < 10:
        j = j + 1
        var nx = pack(acc.items, j)
        nx.items.push(j)
        val step = if j % 2 == 1:
            continue
        else:
            1
        nx.tag = nx.tag + step
        acc = nx
    acc.items.len() + acc.tag
";
    assert!(copies_in(match_cont, "match_continue") >= 1);
    let mc_frees = calls_in_jit(match_cont, "match_continue", "rt_array_free");
    let ic_frees = calls_in_jit(if_expr_cont, "if_expr_continue", "rt_array_free");
    // 1 free on `acc = nx`, 1 free on `match`/`if` `continue` exit, plus block/final drops.
    assert!(
        mc_frees >= 3,
        "continue inside match LetIn must emit transfer-exit array free (got mc_frees={mc_frees}, ic_frees={ic_frees})"
    );
    assert!(copies_in(if_expr_cont, "if_expr_continue") >= 1);
    assert!(
        ic_frees >= 3,
        "continue inside if-expression Let must emit transfer-exit array free (got ic_frees={ic_frees})"
    );
}

// ============================================================================
// Seed shared-list trio (2026-12-31):
//   1. seed_list_copy_shares_inner_lists_2026-12-31
//   2. seed_module_variable_shares_assigned_list_2026-12-31
//   3. seed_param_stored_in_two_fields_shares_list_2026-12-31
// ============================================================================

#[test]
fn seed_list_copy_inner_mutation_emits_deep_copy_only_when_needed() {
    let inner_push = "\
fn f() -> i64:
    var buf: [[i64]] = [[1]]
    var a = buf
    a[0].push(2)
    buf[0].len() * 10 + a[0].len()
";
    assert_eq!(deep_copies_in(inner_push, "f"), 1);

    let inner_index_write = "\
fn f() -> i64:
    var buf: [[i64]] = [[1]]
    var a = buf
    a[0][0] = 9
    buf[0][0] * 10 + a[0][0]
";
    assert_eq!(deep_copies_in(inner_index_write, "f"), 1);

    let record_field_write = "\
struct Rec:
    n: i64
    data: [i64]

fn f_scalar() -> i64:
    var buf: [Rec] = [Rec(n: 1, data: [1])]
    var a = buf
    a[0].n = 5
    buf[0].n * 10 + a[0].n

fn f_arr() -> i64:
    var buf: [Rec] = [Rec(n: 1, data: [1])]
    var a = buf
    a[0].data.push(2)
    buf[0].data.len() * 10 + a[0].data.len()
";
    assert_eq!(deep_copies_in(record_field_write, "f_scalar"), 1);
    assert_eq!(deep_copies_in(record_field_write, "f_arr"), 1);

    let by_value_param = "\
fn f(buf: [[i64]]) -> i64:
    var a = buf
    a[0].push(2)
    a[0].len()
";
    assert_eq!(deep_copies_in(by_value_param, "f"), 1);

    // Performance guard: outer-only mutation, read-only alias, and flat lists stay shallow.
    let no_deep = "\
fn outer_replace() -> i64:
    var buf: [[i64]] = [[1]]
    var a = buf
    a[0] = [9]
    buf[0][0] + a[0][0]

fn outer_push() -> i64:
    var buf: [[i64]] = [[1]]
    var a = buf
    a.push([2])
    buf.len() + a.len()

fn readonly_alias() -> i64:
    var buf: [[i64]] = [[1]]
    var a = buf
    buf[0].len() + a[0].len()

fn flat_list() -> i64:
    var buf: [i64] = [1, 2]
    var a = buf
    a.push(3)
    buf.len() + a.len()
";
    assert_eq!(deep_copies_in(no_deep, "outer_replace"), 0);
    assert_eq!(deep_copies_in(no_deep, "outer_push"), 0);
    assert_eq!(deep_copies_in(no_deep, "readonly_alias"), 0);
    assert_eq!(deep_copies_in(no_deep, "flat_list"), 0);

    // Recursive value struct inside a list must lower with bounded outlined helper (no infinite recursion).
    let recursive = "\
struct Node:
    v: i64
    kids: [Node]

fn f() -> i64:
    var buf: [Node] = [Node(v: 1, kids: [])]
    var a = buf
    a[0].v = 7
    buf[0].v + a[0].v
";
    assert_eq!(deep_copies_in(recursive, "f"), 1);
}

#[test]
fn seed_module_variable_list_isolation_and_zero_copy_handoff() {
    let assign_and_push_global = "\
var g: [i64] = []

fn f() -> i64:
    var a = [1, 2]
    g = a
    g.push(9)
    a.len() * 10 + g.len()
";
    assert_eq!(copies_in(assign_and_push_global, "f"), 1);

    let assign_and_push_local = "\
var g: [i64] = []

fn f() -> i64:
    var a = [1, 2]
    g = a
    a.push(9)
    a.len() * 10 + g.len()
";
    assert_eq!(copies_in(assign_and_push_local, "f"), 1);

    let assign_field = "\
struct H:
    xs: [i64]

var g: [i64] = []

fn f() -> i64:
    var h = H(xs: [1, 2])
    g = h.xs
    g.push(9)
    h.xs.len() * 10 + g.len()
";
    assert_eq!(copies_in(assign_field, "f"), 1);

    let assign_records = "\
struct Rec:
    n: i64

var g: [Rec] = []

fn f() -> i64:
    var a: [Rec] = [Rec(n: 1)]
    g = a
    g[0].n = 5
    a[0].n * 10 + g[0].n
";
    assert_eq!(deep_copies_in(assign_records, "f"), 1);
    let mir_rec = compile_to_mir(assign_records).expect("assign_records lowers");
    let helper_rec = mir_rec
        .functions
        .iter()
        .find(|f| f.name.contains("__spl_copy_container_ty_"))
        .expect("outlined [Rec] helper must exist");
    let helper_agg_copies = helper_rec
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count();
    assert!(
        helper_agg_copies >= 1,
        "outlined [Rec] helper must emit AggregateCopy for each element even after prior StructInit fresh regs"
    );

    let store_global_in_struct = "\
struct H:
    xs: [i64]

var g: [i64] = [1, 2]

fn f() -> H:
    H(xs: g)
";
    assert_eq!(copies_in(store_global_in_struct, "f"), 1);

    // Performance guard: local list built and handed over to module global stays copy-free.
    let dead_handoff = "\
var g: [i64] = []

fn build():
    var a = [1, 2]
    a.push(3)
    g = a
";
    assert_eq!(copies_in(dead_handoff, "build"), 0);
}

#[test]
fn seed_param_stored_in_two_slots_copies_duplicates() {
    let src = "\
struct Two:
    p: [i64]
    q: [i64]

struct Three:
    a: [i64]
    b: [i64]
    c: [i64]

struct Inner:
    xs: [i64]

struct Outer:
    a: Inner
    b: Inner

struct TwoNested:
    p: [i64]
    q: [[i64]]

struct TwoMat:
    p: [[i64]]
    q: [[i64]]

fn mk_two(d: [i64]) -> Two:
    Two(p: d, q: d)

fn mk_three(d: [i64]) -> Three:
    Three(a: d, b: d, c: d)

fn mk_arr(d: [i64]) -> [[i64]]:
    [d, d]

fn mk_tup(d: [i64]) -> ([i64], [i64]):
    (d, d)

fn mk_dict(d: [i64]) -> Dict<text, [i64]>:
    {\"a\": d, \"b\": d}

fn mk_nested(d: [i64]) -> TwoNested:
    TwoNested(p: d, q: [d])

fn mk_outer(d: [i64]) -> Outer:
    Outer(a: Inner(xs: d), b: Inner(xs: d))

fn mk_bound(d: [i64]) -> Two:
    var t = Two(p: d, q: d)
    return t

fn mk_mat(d: [[i64]]) -> TwoMat:
    TwoMat(p: d, q: d)

fn ro_local(d: [i64]) -> i64:
    val t = Two(p: d, q: d)
    t.p.len() + t.q.len()
";
    assert_eq!(copies_in(src, "mk_two"), 1);
    assert_eq!(copies_in(src, "mk_three"), 2);
    assert_eq!(copies_in(src, "mk_arr"), 1);
    assert_eq!(copies_in(src, "mk_tup"), 1);
    assert_eq!(copies_in(src, "mk_dict"), 1);
    assert_eq!(copies_in(src, "mk_nested"), 1);
    assert_eq!(copies_in(src, "mk_outer"), 1);
    assert_eq!(copies_in(src, "mk_bound"), 1);
    assert_eq!(deep_copies_in(src, "mk_mat"), 1);
    assert_eq!(copies_in(src, "ro_local"), 0);
}

#[test]
fn seed_shared_list_adversarial_p1_and_p2_regressions() {
    // P1-1: prior read-only shallow `var b = buf` must register a store site so
    // subsequent dead-source deep-array Let, field store, or global store deep-copies.
    let p1_1 = "\
struct Rec:
    n: i64

class BoxRows:
    rows: [[i64]]

var G_MAT: [[i64]] = []

fn p1_let_mat() -> i64:
    var buf: [[i64]] = [[1]]
    var b = buf
    var a = buf
    a[0].push(2)
    b[0].len() * 10 + a[0].len()

fn p1_let_rec() -> i64:
    var buf: [Rec] = [Rec(n: 1)]
    var b = buf
    var a = buf
    a[0].n = 5
    b[0].n * 10 + a[0].n

fn p1_field_mat() -> i64:
    var buf: [[i64]] = [[1]]
    var b = buf
    var h = BoxRows(rows: [])
    h.rows = buf
    h.rows[0].push(2)
    b[0].len() * 10 + h.rows[0].len()

fn p1_global_mat() -> i64:
    var buf: [[i64]] = [[1]]
    var b = buf
    G_MAT = buf
    G_MAT[0].push(9)
    b[0].len() * 10 + G_MAT[0].len()
";
    assert_eq!(deep_copies_in(p1_1, "p1_let_mat"), 1);
    assert_eq!(deep_copies_in(p1_1, "p1_let_rec"), 1);
    assert_eq!(deep_copies_in(p1_1, "p1_field_mat"), 1);
    assert_eq!(deep_copies_in(p1_1, "p1_global_mat"), 1);

    // P1-2: `If`-branch leaves inside escaping aggregate slots must participate in
    // duplicate detection and global-source copying.
    let p1_2 = "\
struct Two:
    p: [i64]
    q: [i64]

struct V:
    data: [i64]

struct PairV:
    a: V
    b: V

var G_LIST: [i64] = [1]

fn if_first(c: bool, d: [i64], e: [i64]) -> Two:
    Two(p: if c: d else: e, q: d)

fn if_second(c: bool, d: [i64], e: [i64]) -> Two:
    Two(p: d, q: if c: d else: e)

fn if_arr(c: bool, d: [i64], e: [i64]) -> [[i64]]:
    [if c: d else: e, d]

fn if_struct_dup(c: bool, x: V, y: V) -> PairV:
    PairV(a: if c: x else: y, b: x)

fn if_struct_dup_second(c: bool, x: V, y: V) -> PairV:
    PairV(a: x, b: if c: x else: y)

fn if_global(c: bool, e: [i64]) -> Two:
    Two(p: if c: G_LIST else: e, q: e)
";
    assert_eq!(copies_in(p1_2, "if_first"), 1);
    assert_eq!(copies_in(p1_2, "if_second"), 1);
    assert_eq!(copies_in(p1_2, "if_arr"), 1);
    assert_eq!(copies_in(p1_2, "if_struct_dup"), 1);
    assert_eq!(copies_in(p1_2, "if_struct_dup_second"), 1);
    assert_eq!(copies_in(p1_2, "if_global"), 2);

    // P2-1: loop-enclosed `out.push(d)` into an escaping list copies `d`, while
    // a freshly-rebound-per-iteration local keeps zero copies.
    let p2_1 = "\
fn push_in_loop(d: [i64]) -> [[i64]]:
    var out: [[i64]] = []
    var i = 0
    while i < 2:
        out.push(d)
        i = i + 1
    out

fn push_fresh_in_loop() -> [[i64]]:
    var out: [[i64]] = []
    var row: [i64] = []
    var i = 0
    while i < 2:
        row = [i]
        out.push(row)
        i = i + 1
    out
";
    assert_eq!(copies_in(p2_1, "push_in_loop"), 1);
    assert_eq!(copies_in(p2_1, "push_fresh_in_loop"), 0);

    // Rebased review P1-1: deep array `var a = buf` flowing into external sink or
    // non-local re-store (`h.rows = a`, `d.set("k", a)`) must emit deep copy.
    let p1_rebased_sink = "\
class BoxRows:
    rows: [[i64]]

fn ext_sink_let(mut sink: BoxRows, buf: [[i64]]):
    var a = buf
    sink.rows = a

fn local_restore_let() -> i64:
    var buf: [[i64]] = [[1]]
    var a = buf
    var h = BoxRows(rows: [])
    h.rows = a
    h.rows[0].push(2)
    buf[0].len() * 10 + h.rows[0].len()
";
    assert!(deep_copies_in(p1_rebased_sink, "ext_sink_let") >= 1);
    assert!(deep_copies_in(p1_rebased_sink, "local_restore_let") >= 1);

    // Rebased review P1-2: duplicate call arguments on deep arrays emit deep copy.
    let p1_rebased_call = "\
struct TwoMat:
    a: [[i64]]
    b: [[i64]]

fn mk2_mat(x: [[i64]], y: [[i64]]) -> TwoMat:
    TwoMat(a: x, b: y)

fn wrap_mat(m: [[i64]]) -> TwoMat:
    mk2_mat(m, m)
";
    assert!(deep_copies_in(p1_rebased_call, "wrap_mat") >= 1);

    // Rebased review P1-3: dict.set with global source or duplicate escaping param copies.
    let p1_rebased_dict = "\
var G_DLIST: [i64] = [1]

fn dict_from_global() -> i64:
    var d: Dict<text, [i64]> = {}
    d.set(\"k\", G_DLIST)
    d[\"k\"].push(9)
    G_DLIST.len()

fn dict_dup_escape(d: [i64]) -> Dict<text, [i64]>:
    var out: Dict<text, [i64]> = {}
    out.set(\"a\", d)
    out.set(\"b\", d)
    out
";
    assert!(copies_in(p1_rebased_dict, "dict_from_global") >= 1);
    assert!(copies_in(p1_rebased_dict, "dict_dup_escape") >= 1);

    // Re-review P1-1: dict.set with value-struct values must consume planned
    // `struct_array_copies` cleanly (no `check_struct_array_copies_consumed` panic
    // or runtime `value-struct-copy-miss` sharing).
    let p1_dict_struct = "\
struct Rec:
    xs: [i64]

var G_REC: Rec = Rec(xs: [1])
var G_DICT: Dict<text, Rec> = {}

fn dict_struct_from_global() -> i64:
    var d: Dict<text, Rec> = {}
    d.set(\"k\", G_REC)
    G_REC.xs.push(99)
    d[\"k\"].xs.len()

fn dict_struct_dup_escape(r: Rec) -> Dict<text, Rec>:
    var out: Dict<text, Rec> = {}
    out.set(\"a\", r)
    out.set(\"b\", r)
    out

fn dict_struct_to_global(r: Rec) -> i64:
    G_DICT.set(\"k\", r)
    r.xs.push(9)
    G_DICT[\"k\"].xs.len()

fn dict_struct_loop_escape(r: Rec) -> Dict<text, Rec>:
    var out: Dict<text, Rec> = {}
    var i = 0
    while i < 2:
        out.set(\"k\", r)
        i = i + 1
    out
";
    assert!(copies_in(p1_dict_struct, "dict_struct_from_global") >= 1);
    assert!(agg_copies_in(p1_dict_struct, "dict_struct_from_global") >= 1);
    assert!(copies_in(p1_dict_struct, "dict_struct_dup_escape") >= 1);
    assert!(agg_copies_in(p1_dict_struct, "dict_struct_dup_escape") >= 1);
    assert!(copies_in(p1_dict_struct, "dict_struct_to_global") >= 1);
    assert!(agg_copies_in(p1_dict_struct, "dict_struct_to_global") >= 1);
    assert!(copies_in(p1_dict_struct, "dict_struct_loop_escape") >= 1);
    assert!(agg_copies_in(p1_dict_struct, "dict_struct_loop_escape") >= 1);

    // Re-review P2-1 & P2-2: `Let` with `If` of deep arrays and fluent `d = d.set("k", a)`.
    let p2_if_and_fluent = "\
fn let_if_deep(c: bool) -> i64:
    var b1: [[i64]] = [[1]]
    var b2: [[i64]] = [[2]]
    var a = if c: b1 else: b2
    a[0].push(9)
    b1[0].len() * 10 + a[0].len()

fn fluent_dict_restore() -> i64:
    var buf: [[i64]] = [[1]]
    var a = buf
    var d: Dict<text, [[i64]]> = {}
    d = d.set(\"k\", a)
    d[\"k\"][0].push(9)
    buf[0].len() * 10 + d[\"k\"][0].len()
";
    assert!(deep_copies_in(p2_if_and_fluent, "let_if_deep") >= 1);
    assert!(deep_copies_in(p2_if_and_fluent, "fluent_dict_restore") >= 1);
}
