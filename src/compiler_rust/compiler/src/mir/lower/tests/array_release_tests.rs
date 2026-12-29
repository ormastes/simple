//! MIR-shape pins for the S1 block-end array release (`array_move.rs`,
//! doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md).
//!
//! On the JIT lane (`lower_to_mir_jit`) a scalar-element array local whose
//! every mention is allowlisted gets ONE `rt_array_free` when its declaring
//! statement list falls through. Slice S2 adds a release on each `return` /
//! `break` / `continue` after the declaration, and allows the local as an
//! argument of a callee that only borrows it. Every other shape must emit
//! none -- one test row per disqualifier. The runtime effect (live-array
//! counters, alias values) is pinned by
//! test/01_unit/compiler_core/interpreter/jit_block_array_release_spec.spl
//! and jit_block_array_release_s2_spec.spl.

use crate::hir;
use crate::mir::lower::{lower_to_mir, lower_to_mir_jit};
use crate::mir::{CallTarget, MirInst, MirModule};
use simple_parser::Parser;

const PRELUDE: &str = "struct Holder:
    xs: [i64]
    n: i64

var g_arr: [i64] = [1, 2, 3]
var g_slot: [i64] = [0]

fn ident(x: [i64]) -> [i64]:
    x

fn take_len(x: [i64]) -> i64:
    x.len()

fn rd(b: [i64], i: i64) -> i64:
    b[i]

fn rd_twice(x: [i64]) -> i64:
    rd(x, 0) + take_len(x)

fn rsum(x: [i64], i: i64) -> i64:
    if i >= x.len():
        return 0
    x[i] + rsum(x, i + 1)

fn keep_global(x: [i64]) -> i64:
    g_slot = x
    x.len()

fn keep_transitive(x: [i64]) -> i64:
    keep_global(x) + 1

fn keep_struct(x: [i64]) -> i64:
    val h = Holder(xs: x, n: 1)
    h.n

fn keep_some(x: [i64]) -> i64:
    val o = Some(x)
    1

fn keep_capture(x: [i64]) -> i64:
    val f = \\k: k + x[0]
    f(1)

fn keep_alias(x: [i64]) -> i64:
    val y = x
    y[0]

fn glen<T>(x: [T]) -> i64:
    x.len()

";

fn lower(body: &str, jit: bool) -> MirModule {
    let source = format!("{PRELUDE}{body}");
    let mut parser = Parser::new(&source);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    if jit {
        lower_to_mir_jit(&hir_module)
    } else {
        lower_to_mir(&hir_module)
    }
    .expect("source must lower to MIR")
}

fn frees_in(mir: &MirModule, function: &str) -> usize {
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_free")))
        .count()
}

/// `body` is the loop body of `fn f`, already indented by 8 spaces.
fn loop_fn(setup: &str, body: &str) -> String {
    format!("fn f(n: i64, p: [i64]) -> i64:\n    var i = 0\n    var acc = 0\n{setup}    while i < n:\n{body}        i = i + 1\n    acc\n")
}

fn jit_frees(setup: &str, body: &str) -> usize {
    frees_in(&lower(&loop_fn(setup, body), true), "f")
}

#[track_caller]
fn releases(setup: &str, body: &str) {
    assert_eq!(jit_frees(setup, body), 1, "expected one block-end release");
}

#[track_caller]
fn keeps(setup: &str, body: &str) {
    assert_eq!(jit_frees(setup, body), 0, "must not release");
}

// ---- positive: the seven acceptance loop bodies ---------------------------

#[test]
fn releases_fresh_literal() {
    releases("", "        val a = [i, i + 1, i + 2]\n        acc = acc + a[1]\n");
}

#[test]
fn releases_copied_local_read_only() {
    releases("    val src = [1, 2, 3]\n", "        val c = src\n        acc = acc + c[0]\n");
}

#[test]
fn releases_copied_local_with_scalar_index_store() {
    releases(
        "    val src = [1, 2, 3]\n",
        "        var c = src\n        c[0] = i\n        acc = acc + c[0] + src[0]\n",
    );
}

#[test]
fn releases_copied_row_of_local_rows() {
    releases(
        "    val rows = [[1, 2], [3, 4]]\n",
        "        val row = rows[1]\n        acc = acc + row[0]\n",
    );
}

#[test]
fn releases_copied_global() {
    releases("", "        val a = g_arr\n        acc = acc + a[2]\n");
}

#[test]
fn releases_copied_parameter() {
    releases("", "        val a = p\n        acc = acc + a[0]\n");
}

#[test]
fn releases_copied_field() {
    releases(
        "    val h = Holder(xs: [5, 6], n: 1)\n",
        "        val xs = h.xs\n        acc = acc + xs[1] + xs.len()\n",
    );
}

#[test]
fn releases_bool_elements() {
    releases("", "        val a = [true, false]\n        if a[0]:\n            acc = acc + 1\n");
}

/// Todo 878: a `[T]` annotation registers its own `TypeId`, distinct from
/// the literal's (`size: Some(n)`), so the exact-type admission never
/// released an annotated local. Same element type is the same buffer.
#[test]
fn releases_type_annotated_locals() {
    releases("", "        val a: [i64] = [i, i]\n        acc = acc + a[0]\n");
    releases("", "        val a: [i64] = []\n        acc = acc + a.len()\n");
    releases("", "        val a: [u32] = [0u32; 46]\n        acc = acc + a.len()\n");
    releases("", "        val a: [u32] = [i as u32, 1u32]\n        acc = acc + a.len()\n");
    releases("", "        val a: [i64] = p\n        acc = acc + a[0]\n");
    releases("", "        val a: [i64] = [i, i]\n        acc = acc + take_len(a)\n");
    releases("", "        var a: [i64] = [i, i]\n        a[0] = 7\n        acc = acc + a[0]\n");
}

/// Todo 878 negatives: an annotated local that escapes, is aliased or
/// stored keeps today's behaviour, as do an element type mismatch, an
/// optional slot and a moved (handed-over) source.
#[test]
fn keeps_type_annotated_locals_that_escape() {
    keeps("", "        val a: [i64] = [i, i]\n        acc = acc + ident(a)[0]\n");
    keeps("", "        val a: [i64] = [i, i]\n        acc = acc + keep_global(a)\n");
    // Stage S5 (`2343964e25b`) frees the owned array field of a dead local
    // struct literal (`h`) when `a` has no other holder and `h` only reads
    // scalars (`h.n`); if `h`'s array field escapes (`g_slot = h.xs`), it stays kept.
    assert_eq!(
        jit_frees(
            "",
            "        val a: [i64] = [i, i]\n        val h = Holder(xs: a, n: 1)\n        acc = acc + h.n\n",
        ),
        1
    );
    keeps("", "        val a: [i64] = [i, i]\n        val h = Holder(xs: a, n: 1)\n        g_slot = h.xs\n        acc = acc + g_slot[0]\n");
    keeps("", "        val a: [i64] = [i, i]\n        val b = a\n        acc = acc + b[0]\n");
    // `[u64]` is not on the release allowlist, `[i64]?` is optional, and `[u32]`
    // initialized from `[i64]` is an element-type mismatch.
    keeps("    val u: u64 = 1\n", "        val a: [u64] = [u, u]\n        acc = acc + a.len()\n");
    keeps("", "        val a: [i64]? = [i, i]\n        if a.is_some():\n            acc = acc + 1\n");
    keeps("", "        val a: [u32] = [i, i]\n        acc = acc + a.len()\n");
    // A dead `var` source hands its buffer over (no copy): lowering stores
    // no fresh register, so neither binding is released.
    keeps("", "        var q = [i, i]\n        val a: [i64] = q\n        acc = acc + a[0]\n");
}

/// Todo 878: a `var` overwritten only by fresh scalar literals of its
/// element type frees the replaced buffer at each assignment, and the last
/// one at the block end (the `sw_fill_rect_rows` `var span: [u32] = []`
/// shape).
#[test]
fn releases_var_overwritten_by_fresh_literals() {
    // Two branch assignments + the block end.
    assert_eq!(
        jit_frees(
            "",
            "        var a: [u32] = []\n        if i > 0:\n            a = [7u32; 4]\n        else:\n            a = [7u32]\n        acc = acc + a.len()\n",
        ),
        3
    );
    // Unannotated, straight-line, the RHS reading the old buffer's scalars.
    assert_eq!(
        jit_frees("", "        var a = [i, 2]\n        a = [a[0], a[1], 5]\n        acc = acc + a[2]\n"),
        2
    );
    // Declared outside the loop, overwritten in it: one free at the
    // assignment site, one at the function end (the `break` leaves only the
    // loop body, so it releases nothing).
    let mir = lower(
        "fn f(n: i64) -> i64:\n    var a: [i64] = []\n    var i = 0\n    while i < n:\n        a = [i, i]\n        if a[0] > 5:\n            break\n        i = i + 1\n    a.len()\n",
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 2, "assignment + block-end release");
}

/// Todo 878: `a.push(v)` as a statement grows the local's own buffer, so it
/// is an allowed mention of a released scalar-array local.
#[test]
fn releases_var_grown_by_statement_push() {
    releases("", "        var a = [i]\n        a.push(i + 1)\n        acc = acc + a.len()\n");
    releases("", "        var a: [i64] = []\n        a.push(i)\n        acc = acc + a[0]\n");
    releases("", "        var a: [u32] = []\n        a.push(7u32)\n        a.push(a.len() as u32)\n        acc = acc + a.len()\n");
    // A push in a branch of an `if` that is itself a statement.
    releases("", "        var a = [i]\n        if i > 3:\n            a.push(i)\n        acc = acc + a.len()\n");
    // A `break` carries the value out of the loop, whose value is dead here.
    let mir = lower(
        "fn f(n: i64) -> i64:\n    var a: [i64] = []\n    var i = 0\n    while i < n:\n        a.push(i)\n        if i > 2:\n            break\n        i = i + 1\n    a.len()\n",
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 1);
    // The last statement of a loop body is not a value position.
    let mir = lower(
        "fn f(n: i64) -> i64:\n    var a: [i64] = []\n    var i = 0\n    while i < n:\n        i = i + 1\n        a.push(i)\n    a.len()\n",
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 1);
}

/// Todo 878 negatives: a push whose value (the array itself) is used, a
/// pushed boxed element, and a pushed-to local that escapes later.
#[test]
fn keeps_var_grown_by_push_when_the_array_escapes() {
    keeps("", "        var a = [i]\n        val b = a.push(1)\n        acc = acc + b.len()\n");
    keeps("", "        var a = [i]\n        a.push(1)\n        g_slot = a\n");
    keeps("", "        var a = [i]\n        a.push(1)\n        acc = acc + keep_global(a)\n");
    // The push value flows into the implicit return (`last_expr_value`
    // survives a later `Let` / `Assign`, an `if` merge, a loop body end and
    // a `break`): a function returning the array must keep it.
    for src in [
        "fn f(n: i64) -> [i64]:\n    var a = [n]\n    a.push(n)\n    var k = 1\n",
        "fn f(n: i64) -> [i64]:\n    var a = [n]\n    if n > 0:\n        a.push(n)\n    var x = 3\n",
        "fn f(n: i64) -> [i64]:\n    var a = [n]\n    var i = 0\n    while i < n:\n        i = i + 1\n        a.push(i)\n",
        "fn f(n: i64) -> [i64]:\n    var a = [n]\n    var i = 0\n    while i < n:\n        a.push(i)\n        if i > 2:\n            break\n        i = i + 1\n    var z = 0\n",
        "fn f(n: i64) -> [i64]:\n    var a = [n]\n    var i = 0\n    while i < n:\n        i = i + 1\n        if i > 2:\n            a.push(i)\n            break\n        n + 1\n",
    ] {
        assert_eq!(frees_in(&lower(src, true), "f"), 0, "{src}");
    }
    // The push is the function's value.
    let mir = lower("fn f(n: i64) -> [i64]:\n    var a = [n]\n    a.push(n)\n", true);
    assert_eq!(frees_in(&mir, "f"), 0);
    let mir = lower(
        "fn f(n: i64) -> [i64]:\n    var a = [n]\n    if n > 0:\n        a.push(n)\n    else:\n        a.push(0)\n",
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 0);
}

fn copies_in(mir: &MirModule, function: &str) -> usize {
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

/// Todo 898 (a): `p.push(x)` hands back `p`'s own buffer. A local bound to
/// that result holds a private copy exactly when the block-end proof releases
/// it and `p` or the local may change while the local is in scope (a bound
/// chain: always). Every copy has its release; everything else (the result
/// escapes, is discarded, is stored elsewhere, has unreleasable elements, or
/// the lane has no release) binds the buffer itself and copies nothing.
#[test]
fn bound_push_result_copies_exactly_when_the_copy_is_released() {
    let class = "class Bag:\n    items: [i64]\n    other: [i64]\n\n";
    let hp = "fn hp(heap: [i64], v: i64) -> [i64]:\n    var result = heap.push(v)\n    result\n\n";
    // (source of `f`, copies == frees expected in `f`)
    let cases: &[(String, usize)] = &[
        // Covered: the bound local or the pushed place changes afterwards.
        ("fn f(p: [i64]) -> i64:\n    var s = p.push(1)\n    s.push(2)\n    s.len()\n".into(), 1),
        ("fn f(p: [i64]) -> i64:\n    val s = p.push(1)\n    p.push(2)\n    s.len()\n".into(), 1),
        ("fn f(p: [u8]) -> i64:\n    var s = p.push(1u8)\n    s.push(2u8)\n    s.len()\n".into(), 1),
        ("fn f(p: [[i64]]) -> i64:\n    var s = p[0].push(1)\n    s.push(2)\n    s.len()\n".into(), 1),
        (format!("{class}fn f(b: Bag) -> i64:\n    var s = b.items.push(1)\n    s.push(2)\n    s.len() + b.items.len()\n"), 1),
        // Covered: a bound chain keeps the place's own push only.
        ("fn f(p: [i64]) -> i64:\n    var u = p.push(2).push(3)\n    u.len()\n".into(), 1),
        ("fn f(p: [i64]) -> i64:\n    var u = p.push(2).push(3).push(4)\n    u.push(5)\n    u.len()\n".into(), 1),
        // Nothing changes while the local is in scope: the alias is not observable.
        ("fn f(p: [i64]) -> i64:\n    val s = p.push(1)\n    s.len() + p.len()\n".into(), 0),
        // The bound local escapes: no release proof, so no copy (the
        // `h = hp(h, v)` heap pattern must stay O(1) per call).
        ("fn f(p: [i64]) -> [i64]:\n    var s = p.push(1)\n    s.push(2)\n    s\n".into(), 0),
        ("fn f(heap: [i64], v: i64) -> [i64]:\n    var result = heap.push(v)\n    result\n".into(), 0),
        // Elements the block-end release does not cover.
        ("fn f(p: [text]) -> i64:\n    var s = p.push(\"x\")\n    s.push(\"y\")\n    s.len()\n".into(), 0),
        ("fn f(p: [[i64]]) -> i64:\n    var s = p.push([1])\n    s.push([2])\n    s.len()\n".into(), 0),
        // seed_chained_list_change_loses_the_second_2026-12-26: a discarded
        // unbound push chain mutates `p` in place with zero copies/frees.
        ("fn f(p: [i64]) -> i64:\n    p.push(1).push(2)\n    p.len()\n".into(), 0),
        // Write-back keeps 0 copies (linear loop).
        ("fn f(n: i64) -> i64:\n    var r: [i64] = []\n    var i = 0\n    while i < n:\n        r = r.push(i)\n        r = r.push(i).push(i)\n        i = i + 1\n    r.len()\n".into(), 0),
        // Field stores never copy a push result: same slot through an index
        // whose stability cannot be proven, and another slot (still aliased,
        // todo 1001).
        (format!("{class}fn f(n: i64) -> i64:\n    var bs = [Bag(items: [n], other: [])]\n    bs[bs.len() - 1].items = bs[bs.len() - 1].items.push(n)\n    bs[0].items.len()\n"), 0),
        (format!("{class}fn f(n: i64) -> i64:\n    var b = Bag(items: [n], other: [])\n    b.items = b.items.push(n)\n    b.other = b.items.push(n)\n    b.other.len()\n"), 0),
    ];
    for (src, expected) in cases {
        let mir = lower(src, true);
        assert_eq!(copies_in(&mir, "f"), *expected, "copies: {src}");
        assert_eq!(frees_in(&mir, "f"), *expected, "every copy is released: {src}");
        // A lane with no block-end release never copies.
        assert_eq!(copies_in(&lower(src, false), "f"), 0, "non-JIT: {src}");
    }
    // seed_chained_list_change_loses_the_second_2026-12-26: a returned unbound
    // push chain mutates `p` in place with zero copies/frees inside f.
    let ret_chain = "fn f(p: [i64]) -> [i64]:\n    p.push(1).push(2)\n";
    let ret_mir = lower(ret_chain, true);
    assert_eq!((copies_in(&ret_mir, "f"), frees_in(&ret_mir, "f")), (0, 0), "{ret_chain}");
    assert_eq!(copies_in(&lower(ret_chain, false), "f"), 0, "non-JIT: {ret_chain}");
    // The uncopied `result` of `hp` is the caller's own buffer: `hp` is not a
    // fresh-array factory, so its caller frees nothing.
    let src = format!("{hp}fn f(n: i64) -> i64:\n    var h: [i64] = []\n    var i = 0\n    while i < n:\n        h = hp(h, i)\n        i = i + 1\n    h.len()\n");
    let mir = lower(&src, true);
    assert_eq!((copies_in(&mir, "f"), frees_in(&mir, "f")), (0, 0), "{src}");
    assert_eq!((copies_in(&mir, "hp"), frees_in(&mir, "hp")), (0, 0), "{src}");
}

/// Todo 878 negatives: any write that is not a fresh scalar literal of the
/// slot's element type, or any escaping read, keeps every buffer (no free at
/// the assignment either).
#[test]
fn keeps_var_overwritten_by_non_fresh_or_escaping() {
    // A place RHS aliases another buffer.
    keeps("", "        var a: [i64] = []\n        a = p\n        acc = acc + a.len()\n");
    // A call result is not admitted at an assignment.
    keeps("", "        var a: [i64] = []\n        a = ident(p)\n        acc = acc + a.len()\n");
    // Aliased before or after the overwrite.
    keeps("", "        var a: [i64] = [i]\n        val b = a\n        a = [i, i]\n        acc = acc + b[0] + a[0]\n");
    keeps("", "        var a: [i64] = [i]\n        a = [i, i]\n        val b = a\n        acc = acc + b[0]\n");
    // Stored into a global or a struct, or passed to a keeping callee.
    keeps("", "        var a: [i64] = [i]\n        a = [i, i]\n        g_slot = a\n");
    keeps("", "        var a: [i64] = [i]\n        a = [i, i]\n        acc = acc + keep_global(a)\n");
    keeps("", "        var a: [i64] = [i]\n        a = [i, i]\n        val h = Holder(xs: a, n: 1)\n        acc = acc + h.n\n");
    // Captured by a lambda.
    keeps("", "        var a: [i64] = [i]\n        a = [i, i]\n        val f = \\k: k + a[0]\n        acc = acc + f(1)\n");
    // Element type mismatch and boxed elements.
    keeps("", "        var a: [f64] = []\n        a = [1.5]\n        acc = acc + a.len()\n");
    // Returned: the caller owns the last buffer, so nothing is freed.
    let mir = lower("fn f(n: i64) -> [i64]:\n    var a: [i64] = []\n    a = [n, n]\n    a\n", true);
    assert_eq!(frees_in(&mir, "f"), 0);
    // A parameter is never released.
    let mir = lower("fn f(a: [i64]) -> i64:\n    var b = a\n    b = [1]\n    b.len()\n", true);
    assert_eq!(frees_in(&mir, "f"), 2, "the copied local, not the parameter");
}

const FRESH_MK: &str = "fn mk(n: i64) -> [i64]:\n    [n, n + 1]\n\n";

/// Todo 878 (group A): `x = []` (the empty literal carries no element type
/// of its own) and `x = fresh(..)`, where every definition of `fresh`
/// returns a fresh array of the slot's element type, free the replaced
/// buffer like a scalar literal does.
#[test]
fn releases_var_overwritten_by_empty_literal_or_fresh_call() {
    let mir = lower("fn f(n: i64) -> i64:\n    var a: [i64] = [n, n]\n    a = []\n    a.len()\n", true);
    assert_eq!(frees_in(&mir, "f"), 2, "assignment + block-end release");
    let mir = lower("fn f(n: i64) -> i64:\n    var a = [n, n]\n    if n > 2:\n        a = []\n    a.len()\n", true);
    assert_eq!(frees_in(&mir, "f"), 2, "assignment + block-end release");
    let mir = lower(
        &format!("{FRESH_MK}fn f(n: i64) -> i64:\n    var a: [i64] = [n]\n    a = mk(n)\n    a[1]\n"),
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 2, "assignment + block-end release");
    let mir = lower(
        &format!(
            "{FRESH_MK}fn f(n: i64) -> i64:\n    var a: [i64] = []\n    var i = 0\n    while i < n:\n        a = mk(i)\n        i = i + 1\n    a.len()\n"
        ),
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 2, "assignment + block-end release");
}

/// Todo 878 (group A) negatives: a call that is not proven fresh, a fresh
/// result that is then aliased, stored or returned, and an empty literal
/// into a boxed-element array keep every buffer.
#[test]
fn keeps_var_overwritten_by_call_when_not_fresh_or_escaping() {
    let kept = [
        // `ident` returns its argument: the caller's buffer.
        "fn f(n: i64, p: [i64]) -> i64:\n    var a: [i64] = [n]\n    a = ident(p)\n    a.len()\n".to_string(),
        format!("{FRESH_MK}fn f(n: i64) -> [i64]:\n    var a: [i64] = [n]\n    a = mk(n)\n    a\n"),
        format!("{FRESH_MK}fn f(n: i64) -> i64:\n    var a: [i64] = [n]\n    a = mk(n)\n    g_slot = a\n    1\n"),
        format!("{FRESH_MK}fn f(n: i64) -> i64:\n    var a: [i64] = [n]\n    a = mk(n)\n    keep_global(a)\n"),
        "fn f(n: i64) -> i64:\n    var a: [f64] = [1.5]\n    a = []\n    a.len()\n".to_string(),
    ];
    for src in kept {
        assert_eq!(frees_in(&lower(&src, true), "f"), 0, "{src}");
    }
    // Aliased after the overwrite: `val b = a` stores a private copy, which
    // is the only buffer released; `a` keeps both of its buffers.
    let mir = lower(
        &format!("{FRESH_MK}fn f(n: i64) -> i64:\n    var a: [i64] = [n]\n    a = mk(n)\n    val b = a\n    b[0]\n"),
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 1, "the copy `b` only");
}

/// Todo 878 (group A): a function that returns nothing (`-> ()`, or no
/// annotation and a body that ends in a statement producing no value, such
/// as a loop) drops its body's tail value, so a statement `push` there
/// (directly, or as the last statement of an `if` arm or loop body at the
/// tail) does not keep the array.
#[test]
fn releases_var_pushed_at_the_tail_of_a_void_function() {
    for src in [
        "fn f(n: i64) -> ():\n    var a = [n]\n    a.push(a[0] + 1)\n",
        "fn f(n: i64):\n    var a: [i64] = [n]\n    var i = 0\n    while i < n:\n        a.push(i + a[0])\n        i = i + 1\n",
        "fn f(n: i64) -> ():\n    var a = [n]\n    if n > 0:\n        a.push(a[0])\n    else:\n        a.push(0)\n",
    ] {
        assert_eq!(frees_in(&lower(src, true), "f"), 1, "{src}");
    }
    // A value-returning function still keeps an array its tail push yields
    // (`keeps_var_grown_by_push_when_the_array_escapes`), and so does an
    // unannotated function whose body ends in that push: it returns the
    // array as `Any` (`body_produces_value`).
    for src in [
        "fn f(n: i64) -> [i64]:\n    var a = [n]\n    a.push(a[0] + 1)\n",
        "fn f(n: i64):\n    var a = [n]\n    a.push(a[0] + 1)\n",
    ] {
        assert_eq!(frees_in(&lower(src, true), "f"), 0, "{src}");
    }
}

/// Review of todo 878 group A: a packed `[u64]` local walked by `for` is
/// claimed by at most one release mechanism (the packed `Let` paths return
/// before the returned-struct pass can mark the slot), and an arity
/// overload of a fresh callee (`$dupN`) is confirmed at the overwrite
/// instead of failing the lowering.
#[test]
fn group_a_packed_for_and_overloaded_fresh_call() {
    let packed = "fn f() -> i64:\n    val a: [u64] = [1, 2]\n    var s = 0\n    for v in a:\n        s = s + (v as i64)\n    s\n";
    assert!(frees_in(&lower(packed, true), "f") <= 1, "{packed}");
    let overloaded = "fn mk(n: i64) -> [i64]:\n    [n]\n\nfn mk(n: i64, m: i64) -> [i64]:\n    [n, m]\n\nfn f(n: i64) -> i64:\n    var a: [i64] = [n]\n    a = mk(n, n)\n    a.len()\n";
    let frees = crate::impl_duplicate_check::with_duplicate_function_check_level("off", || {
        frees_in(&lower(overloaded, true), "f")
    });
    assert!(frees == 0 || frees == 2, "{overloaded}: {frees}");
}

/// `f32` and `u64` element arrays are not on the release allowlist; packed
/// `[f64]` literals (`rt_array_new_with_cap_f64`, no heap-boxed elements) are
/// released buffer-only alongside `[i64]`.
#[test]
fn keeps_float_and_u64_element_arrays() {
    releases("", "        val a = [1.5, 2.5]\n        if a[0] > 1.0:\n            acc = acc + 1\n");
    keeps("    val h: f32 = 1.5\n", "        val a = [h, h]\n        if a[0] > 1.0:\n            acc = acc + 1\n");
    keeps("    val u: u64 = 1\n", "        val a = [u, u]\n        if a[0] > 0:\n            acc = acc + 1\n");
    // Control: the same shape with i64 elements is released.
    releases("", "        val a = [1, 2]\n        if a[0] > 0:\n            acc = acc + 1\n");
}

#[test]
fn releases_in_nested_if_list_and_at_function_level() {
    releases("", "        if i >= 0:\n            val a = [i, 1]\n            acc = acc + a[0]\n");
    let mir = lower("fn f(n: i64) -> i64:\n    val a = [n, 2, 3]\n    a[0] + a[1]\n", true);
    assert_eq!(frees_in(&mir, "f"), 1);
}

/// The release is the LAST instruction of the falling-through block: the
/// scalar tail value is computed before it.
#[test]
fn function_level_release_follows_the_tail_value() {
    let mir = lower("fn f(n: i64) -> i64:\n    val a = [n, 2, 3]\n    a[0] + a[1]\n", true);
    let f = mir.functions.iter().find(|f| f.name == "f").unwrap();
    let insts: Vec<&MirInst> = f.blocks.iter().flat_map(|b| &b.instructions).collect();
    let free_at = insts
        .iter()
        .position(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_free")))
        .expect("release emitted");
    assert!(
        insts[free_at + 1..].iter().all(|i| !matches!(i, MirInst::Call { .. })),
        "no call may follow the release"
    );
}

// ---- lane gate -------------------------------------------------------------

/// Only the in-process JIT lane runs the `array_move.rs` S1/S2 borrowing
/// release; `lower_to_mir` keeps borrowing-callee shapes unfreed, and
/// `lower_to_mir_sandbox` emits no array release at all.
#[test]
fn default_lowering_emits_no_release() {
    let borrow_src = loop_fn("", "        val a = [i, i + 1, i + 2]\n        acc = acc + take_len(a)\n");
    assert_eq!(frees_in(&lower(&borrow_src, false), "f"), 0);
    assert_eq!(frees_in(&lower(&borrow_src, true), "f"), 1);

    let lit_src = loop_fn("", "        val a = [i, i + 1, i + 2]\n        acc = acc + a[1]\n");
    let lit_full = format!("{PRELUDE}{lit_src}");
    let mut parser = Parser::new(&lit_full);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    let sandbox_mir = crate::mir::lower::lower_to_mir_sandbox(&hir_module).expect("sandbox lower");
    assert_eq!(frees_in(&sandbox_mir, "f"), 0);
}

// ---- negative: every escape form of the design's section 2.5 -----------------

#[test]
fn keeps_call_result() {
    // A5
    keeps("", "        val a = [i, 1, 2]\n        var b = ident(a)\n        b[0] = 9\n        acc = acc + a[0] + b[0]\n");
}

// ---- S2: argument of a borrowing callee -------------------------------------

#[test]
fn releases_argument_of_borrowing_callee() {
    releases("", "        val a = [i, 1, 2]\n        acc = acc + take_len(a)\n");
    releases("", "        val a = [i, 1, 2]\n        acc = acc + rd(a, 1)\n");
    // Passed on to borrowing parameters, and self-recursion.
    releases("", "        val a = [i, 1, 2]\n        acc = acc + rd_twice(a)\n");
    releases("", "        val a = [i, 1, 2]\n        acc = acc + rsum(a, 0)\n");
    releases("    val h = Holder(xs: [1, 2], n: 0)\n", "        val xs = h.xs\n        acc = acc + rd(xs, 1)\n");
}

#[test]
fn keeps_argument_of_keeping_callee() {
    for callee in [
        "ident",
        "keep_global",
        "keep_transitive",
        "keep_struct",
        "keep_some",
        "keep_capture",
        "keep_alias",
        "glen",
    ] {
        let body = format!("        val a = [i, 1, 2]\n        acc = acc + {callee}(a)\n");
        assert_eq!(
            jit_frees("", &body),
            0,
            "{callee} may keep its parameter: no release"
        );
    }
}

#[test]
fn keeps_argument_of_indirect_method_and_mismatched_calls() {
    // Function value.
    keeps("    val f = take_len\n", "        val a = [i, 1, 2]\n        acc = acc + f(a)\n");
    // The array is not the borrowed parameter's position / arity.
    keeps("", "        val a = [i, 1, 2]\n        acc = acc + rd(a, a.len() - 1) + rd(ident(a), 0)\n");
    // Element argument (A19) stays an alias.
    keeps("", "        val rows = [[i, 1], [2, 3]]\n        acc = acc + rd(rows[0], 0)\n");
}

/// A direct call can bind to ANY co-compiled definition of the name
/// (`$dupN` overloads, last-write-wins): one keeping definition disqualifies
/// the name.
#[test]
fn keeps_argument_when_any_same_named_definition_keeps() {
    let source = format!(
        "{PRELUDE}{}",
        loop_fn("", "        val a = [i, 1, 2]\n        acc = acc + take_len(a)\n")
    );
    let ast = Parser::new(&source).parse().expect("parse failed");
    let mut hir_module = hir::lower(&ast).expect("hir lower failed");
    assert_eq!(frees_in(&lower_to_mir_jit(&hir_module).unwrap(), "f"), 1);
    let mut keeping = hir_module
        .functions
        .iter()
        .find(|f| f.name == "keep_global")
        .expect("keep_global")
        .clone();
    keeping.name = "take_len".to_string();
    // Same signature as the borrowing definition, so the call stays
    // unambiguous and may bind to either body.
    keeping.params[0].ty = hir_module.functions.iter().find(|f| f.name == "take_len").unwrap().params[0].ty;
    hir_module.functions.push(keeping);
    assert_eq!(frees_in(&lower_to_mir_jit(&hir_module).unwrap(), "f"), 0);
}

// ---- S2: exit edges -----------------------------------------------------------

/// One release on the fall-through edge and one on the exit edge.
#[test]
fn releases_on_early_exit_after_the_declaration() {
    for exit in ["break", "i = i + 1\n            continue", "return acc"] {
        let body = format!(
            "        val a = [i, 1]\n        if i == 5000:\n            {exit}\n        acc = acc + a[0]\n"
        );
        assert_eq!(jit_frees("", &body), 2, "`{exit}` edge must release once");
    }
}

#[test]
fn exit_before_the_declaration_releases_nothing() {
    // Only the fall-through release.
    releases("", "        if i == 5000:\n            break\n        val a = [i, 1]\n        acc = acc + a[0]\n");
    releases("", "        if i == 5000:\n            return acc\n        val a = [i, 1]\n        acc = acc + a[0]\n");
}

#[test]
fn inner_loop_exit_keeps_the_outer_local_until_its_block_ends() {
    releases(
        "",
        "        val a = [i, 1]\n        var j = 0\n        while j < 5:\n            if j == 2:\n                break\n            j = j + 1\n        acc = acc + a[0] + j\n",
    );
}

/// `for` bodies are loop bodies like `while` bodies: fall-through plus the
/// exit edge.
#[test]
fn releases_on_early_exit_inside_a_for_body() {
    for exit in ["break", "continue", "return acc"] {
        let src = format!(
            "fn f(n: i64, p: [i64]) -> i64:\n    var acc = 0\n    for k in p:\n        val a = [k, 1]\n        if k == 3:\n            {exit}\n        acc = acc + a[0]\n    acc\n"
        );
        assert_eq!(frees_in(&lower(&src, true), "f"), 2, "`{exit}` edge in a for body must release once");
    }
}

/// A `return` inside a lambda leaves the lambda, not `f`: it releases
/// nothing of `f`. Only the fall-through release remains.
#[test]
fn return_inside_a_lambda_releases_nothing() {
    releases(
        "",
        "        val a = [i, 1]\n        val g = \\x: x + 1\n        acc = acc + a[0] + g(1)\n",
    );
}

/// `return` leaves every open list: the function-level local and the
/// loop-body local are both released on that edge, after the returned value
/// is computed.
#[test]
fn return_releases_every_enclosing_list() {
    let src = "fn f(n: i64) -> i64:\n    val top = [n, 2]\n    var i = 0\n    while i < n:\n        val a = [i, 1]\n        if a[0] == 3:\n            return rd(a, 0) + top[1]\n        i = i + 1\n    top[0]\n";
    let mir = lower(src, true);
    // return edge: a + top; loop-body end: a; function end: top.
    assert_eq!(frees_in(&mir, "f"), 4);
    let f = mir.functions.iter().find(|f| f.name == "f").unwrap();
    for block in &f.blocks {
        let free_at = block
            .instructions
            .iter()
            .position(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_free")));
        let call_rd = block
            .instructions
            .iter()
            .position(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rd")));
        if let (Some(free_at), Some(call_rd)) = (free_at, call_rd) {
            assert!(call_rd < free_at, "the returned value is computed before the release");
        }
    }
}

/// A string local keeps the S1 rule: an early exit after its declaration
/// still disqualifies it.
#[test]
fn string_local_is_not_dropped_on_an_exit_edge() {
    let drops = |body: &str| {
        let mir = lower(&loop_fn("", body), true);
        let f = mir.functions.iter().find(|f| f.name == "f").unwrap();
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| crate::mir::string_release_owner::released_string(i).is_some())
            .count()
    };
    let plain = drops("        val s = \"a\" + \"b\"\n        acc = acc + s.len()\n");
    let with_exit =
        drops("        val s = \"a\" + \"b\"\n        if i == 5000:\n            break\n        acc = acc + s.len()\n");
    assert_eq!(plain, 1, "the plain block drops the fresh string once (S1, no second final drop)");
    // S1 refuses a string with an early exit; the todo 878 final drop frees
    // it on the fallthrough end only (the `break` edge keeps it).
    assert_eq!(with_exit, 1, "an early exit keeps the string on that edge");
}

#[test]
fn keeps_struct_literal_argument() {
    // A6, and the `var` hand-over form
    keeps("", "        var a = [i, 1, 2]\n        val h = Holder(xs: a, n: i)\n        a[0] = 9\n        acc = acc + h.xs[0]\n");
    // Stage S5 (`2343964e25b`): `var o` moves once into dead local `h` (`h.n`
    // only) so S5 frees `h.xs`; handing `h.xs` out via `g_arr = h.xs` stays kept.
    assert_eq!(
        jit_frees(
            "",
            "        var o = [i, 1]\n        val h = Holder(xs: o, n: i)\n        acc = acc + h.n\n",
        ),
        1
    );
    keeps("", "        var o = [i, 1]\n        val h = Holder(xs: o, n: i)\n        g_slot = h.xs\n        acc = acc + h.n\n");
}

#[test]
fn keeps_closure_capture() {
    // A7. `a` itself is kept; the one release is the closure's creation
    // snapshot of `a` (todo 1139: `a[0] = 9` after the closure is built),
    // dead at the end of the block declaring the only-called `f`.
    assert_eq!(
        jit_frees("", "        var a = [i, 1, 2]\n        val f = \\x: x + a[0]\n        a[0] = 9\n        acc = acc + f(1)\n"),
        1
    );
    // Without the later write there is no snapshot, and nothing is released.
    keeps("", "        var a = [i, 1, 2]\n        val f = \\x: x + a[0]\n        acc = acc + f(1)\n");
}

#[test]
fn keeps_global_write() {
    // A8
    keeps("", "        var a = [i, 1, 2]\n        g_slot = a\n        a[0] = 9\n        acc = acc + g_slot[0]\n");
}

#[test]
fn keeps_push_into_another_array() {
    // A9
    keeps(
        "    var rows: [[i64]] = []\n",
        "        var a = [i, 1, 2]\n        rows.push(a)\n        a[0] = 9\n        acc = acc + rows[i][0]\n",
    );
}

#[test]
fn keeps_plain_assign_alias_and_reassigned_var() {
    // A10: with no later in-place write, `b = a` stores `a`'s handle (no
    // snapshot is planned), so `b` aliases `a` and neither is released.
    keeps(
        "    var b = [0]\n",
        "        val a = [i, 1, 2]\n        b = a\n        acc = acc + a[0] + b[0]\n",
    );
    // `b[0] = 9` after it makes the stored-copy planner snapshot `a` into `b`
    // (`stored_array_copy.rs`): `b` holds a private copy, so the overwrite
    // frees the replaced one and the function end frees the last
    // (bug jit_replaced_holder_array_copy_never_freed_2026-12-13, plain local).
    // `a` is still mentioned bare and is kept.
    assert_eq!(
        jit_frees(
            "    var b = [0]\n",
            "        val a = [i, 1, 2]\n        b = a\n        b[0] = 9\n        acc = acc + a[0]\n"
        ),
        2,
        "overwrite + block-end release of the snapshot holder"
    );
    // Todo 878: a `var` overwritten by a fresh literal is now released
    // (`releases_var_overwritten_by_fresh_literals`); aliasing it is not.
    keeps("", "        var a = [i]\n        val b = a\n        a = [i, 2]\n        acc = acc + a[0] + b[0]\n");
}

#[test]
fn keeps_tuple_array_dict_and_option_elements() {
    // A13, A14, A15, A20
    keeps("", "        var a = [i, 1, 2]\n        val t = (a, 1)\n        a[0] = 9\n        acc = acc + a[0]\n");
    keeps("", "        var a = [i, 1, 2]\n        val o = [a]\n        a[0] = 9\n        acc = acc + o[0][0]\n");
    keeps("", "        var a = [i, 1, 2]\n        val d = {\"k\": a}\n        a[0] = 9\n        acc = acc + a[0]\n");
    keeps("", "        var a = [i, 1, 2]\n        val o = Some(a)\n        a[0] = 9\n        acc = acc + a[0]\n");
}

#[test]
fn keeps_for_element_alias_and_for_iterable() {
    // A16
    keeps("", "        val rows = [[i, 1], [2, 3]]\n        for r in rows:\n            acc = acc + r[0]\n        acc = acc + rows[0][0]\n");
    // Todo 878: a scalar array a `for` only reads is released once
    // (`ReleaseScan::iterated_array_local`; the returned-struct pass takes
    // this shape first, never both).
    releases("", "        val a = [i, 1, 2]\n        for x in a:\n            acc = acc + x\n");
}

/// Todo 878 (group A): a scalar array a `for` iterates and that is also
/// grown or overwritten, inside the loop (the JIT lane walks an entry
/// snapshot then) or after it, is released at the list end.
#[test]
fn releases_iterated_array_that_is_mutated() {
    // Soundness rests on the snapshot: a body that grows or overwrites the
    // iterated local walks a private `rt_array_copy`, never the buffer this
    // proof frees or the push relocates.
    let snapshots = |mir: &MirModule| {
        let f = mir.functions.iter().find(|f| f.name == "f").expect("f");
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy")))
            .count()
    };
    // Grown in the loop: the entry snapshot (released at the loop exit) and
    // the local (at the list end).
    let mir = lower("fn f(n: i64) -> i64:\n    var a = [n, 1, 2]\n    for v in a:\n        a.push(v)\n    a.len()\n", true);
    assert_eq!(frees_in(&mir, "f"), 2, "snapshot + block end");
    assert_eq!(snapshots(&mir), 1);
    // Overwritten in the loop by a fresh call result.
    let mir = lower(
        &format!("{FRESH_MK}fn f(n: i64) -> i64:\n    var a = [n, 1, 2]\n    for v in a:\n        a = mk(v)\n    a.len()\n"),
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 3, "overwrite + snapshot + block end");
    assert_eq!(snapshots(&mir), 1);
    // Grown after the loop: no snapshot.
    let mir = lower(
        "fn f(n: i64) -> i64:\n    var a = [n, 1, 2]\n    var k = 0\n    for v in a:\n        k = k + v\n    a.push(k)\n    a.len()\n",
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 1, "block end");
    // Overwritten in the loop: the assignment frees the replaced buffer and
    // the loop's entry snapshot is released at the loop exit.
    let mir = lower(
        "fn f(n: i64) -> i64:\n    var a = [n, 1, 2]\n    var k = 0\n    for v in a:\n        a = [v, k]\n        k = k + 1\n    a.len() + k\n",
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 3, "overwrite + snapshot + block end");
    assert_eq!(snapshots(&mir), 1);
}

/// Todo 878 (group A) negatives: an iterated array that also escapes, or a
/// `for` over something other than the local itself, keeps the local.
#[test]
fn keeps_iterated_array_that_escapes() {
    // Only the loop's entry snapshot is released.
    for src in [
        "fn f(n: i64) -> [i64]:\n    var a = [n, 1, 2]\n    for v in a:\n        a.push(v)\n    a\n",
        "fn f(n: i64) -> i64:\n    var a = [n, 1, 2]\n    for v in a:\n        a.push(v)\n    g_slot = a\n    1\n",
    ] {
        let mir = lower(src, true);
        assert_eq!(frees_in(&mir, "f"), 1, "{src}");
    }
    let mir = lower(
        "fn f(n: i64) -> i64:\n    var a = [n, 1, 2]\n    var acc = 0\n    for v in ident(a):\n        acc = acc + v\n    a.push(acc)\n    acc\n",
        true,
    );
    assert_eq!(frees_in(&mir, "f"), 0);
}

#[test]
fn keeps_if_expression_alias() {
    // A17
    keeps(
        "    val a2 = [7, 8]\n",
        "        val a = [i, 1, 2]\n        var b = if i > 5: a else: a2\n        b[0] = 9\n        acc = acc + a[0]\n",
    );
}

#[test]
fn keeps_index_store_of_the_array_and_element_argument() {
    // A18, A19
    keeps(
        "    var rows = [[0], [1]]\n",
        "        var a = [i, 1, 2]\n        rows[0] = a\n        a[0] = 9\n        acc = acc + rows[0][0]\n",
    );
    keeps("", "        val rows = [[i, 1], [2, 3]]\n        acc = acc + take_len(rows[0]) + rows[0][0]\n");
}

#[test]
fn keeps_function_result() {
    let tail = lower("fn f(n: i64) -> [i64]:\n    val a = [n, 2, 3]\n    a\n", true);
    assert_eq!(frees_in(&tail, "f"), 0);
    let ret = lower("fn f(n: i64) -> [i64]:\n    val a = [n, 2, 3]\n    return a\n", true);
    assert_eq!(frees_in(&ret, "f"), 0);
}

#[test]
fn keeps_move_source_and_moved_let() {
    keeps("", "        var s = [i, 1]\n        var o = s\n        o.push(1)\n        acc = acc + o.len()\n");
    keeps("", "        val a = [i, 1, 2]\n        val b = a\n        acc = acc + b[0]\n");
}

#[test]
fn keeps_text_and_nested_arrays() {
    keeps("", "        val a = [\"x\", \"y\"]\n        acc = acc + a.len()\n");
    keeps("", "        val a = [[i], [2]]\n        acc = acc + a[0][0]\n");
}

#[test]
fn keeps_mutating_and_unlisted_methods() {
    // Todo 878: a statement push is allowed (`releases_var_grown_by_statement_push`).
    releases("", "        var a = [i, 1]\n        a.push(2)\n        acc = acc + a[0]\n");
    keeps("", "        var a = [i, 1]\n        acc = acc + a.pop()\n");
    keeps("", "        val a = [i, 1]\n        if a.contains(1):\n            acc = acc + 1\n");
}

#[test]
fn keeps_slice_source_and_parameter() {
    keeps("", "        val a = [i, 1, 2]\n        val s = a[0..2]\n        acc = acc + s[0]\n");
    // A parameter is the caller's array: never released.
    let mir = lower("fn f(p: [i64]) -> i64:\n    p[0] + p.len()\n", true);
    assert_eq!(frees_in(&mir, "f"), 0);
}

/// A mention earlier in the loop body than the `Let` would read the previous
/// iteration's freed handle; it sits outside `stmts[pos + 1..]`.
#[test]
fn keeps_local_declared_without_initializer_or_read_before_its_let() {
    keeps("", "        var a: [i64]\n        a = [i]\n        acc = acc + a[0]\n");
}

// ---- pins for the review fixes ------------------------------------------------

fn calls_in(mir: &MirModule, function: &str, callee: &str) -> usize {
    let f = mir.functions.iter().find(|f| f.name == function).expect("function");
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
        .count()
}

/// Loop invariants are not walked by lowering today. A local they mention is
/// disqualified, so a future invariant lowering cannot read a released slot.
#[test]
fn keeps_local_mentioned_in_a_loop_invariant() {
    let with_invariant = "fn f(n: i64) -> i64:\n    var acc = 0\n    if n > 0:\n        val a = [n, 1]\n        var i = 0\n        while i < n:\n            invariant: a[0] >= 0\n            acc = acc + i\n            i = i + 1\n    acc\n";
    assert_eq!(frees_in(&lower(with_invariant, true), "f"), 0);
    // Control: the same shape without the invariant mention is released.
    let without = "fn f(n: i64) -> i64:\n    var acc = 0\n    if n > 0:\n        val a = [n, 1]\n        var i = 0\n        while i < n:\n            acc = acc + i + a[0]\n            i = i + 1\n    acc\n";
    assert_eq!(frees_in(&lower(without, true), "f"), 1);
}

/// The `len` and index fast paths key on the expression type. A use site that
/// sees the local at another type (the `ANY` filler) is not on the allowlist.
#[test]
fn keeps_local_whose_use_site_type_differs_from_its_declared_type() {
    let source = format!("{PRELUDE}fn f(n: i64) -> i64:\n    val a = [n, 1, 2]\n    val k = a.len()\n    k\n");
    let parse = |source: &str| {
        let mut parser = Parser::new(source);
        hir::lower(&parser.parse().expect("parse failed")).expect("hir lower failed")
    };
    // Control: untouched HIR releases `a`.
    let mir = lower_to_mir_jit(&parse(&source)).expect("lower");
    assert_eq!(frees_in(&mir, "f"), 1);

    let mut module = parse(&source);
    let f = module.functions.iter_mut().find(|f| f.name == "f").expect("f");
    let mut retyped = false;
    for stmt in &mut f.body {
        if let hir::HirStmt::Let { value: Some(value), .. } = stmt {
            if let hir::HirExprKind::MethodCall { receiver, .. } = &mut value.kind {
                receiver.ty = hir::TypeId::ANY;
                retyped = true;
            }
        }
    }
    assert!(retyped, "fixture must contain `val k = a.len()`");
    let mir = lower_to_mir_jit(&module).expect("lower");
    assert_eq!(frees_in(&mir, "f"), 0);
}

/// `len_local_sources` is keyed by function-scoped local indices. Function
/// `a` records "local 1 is the length of local 0"; `b` reuses both indices
/// for plain integers and must not hoist an array data pointer from slot 0.
/// The bound proof needs an unsigned index, so both loops use `u64`. The pin
/// relies on params `p`/`q` and `n`/`m` getting local indices 0 and 1; if
/// local numbering changes, re-check that it still fails with the per-function
/// clear in `lower_function` removed.
#[test]
fn length_source_map_does_not_leak_into_the_next_function() {
    let source = "fn a(p: [i64]) -> i64:\n    val n: u64 = p.len().to_u64()\n    var i: u64 = 0\n    var acc = 0\n    while i < n:\n        acc = acc + p[i]\n        i = i + 1\n    acc\n\nfn b(q: u64, m: u64) -> u64:\n    var i: u64 = 0\n    var acc: u64 = 0\n    while i < m:\n        acc = acc + i\n        i = i + 1\n    acc + q\n";
    let mir = lower(source, true);
    // Control: the proof fires in `a`, so the map entry exists.
    assert!(calls_in(&mir, "a", "rt_array_data_ptr") >= 1);
    assert_eq!(calls_in(&mir, "b", "rt_array_data_ptr"), 0);
}

// ---- S3: fresh call results ------------------------------------------------

const S3_DEFS: &str = "fn mk(n: i64) -> [i64]:
    [n, 1, 2]

fn mk_fwd(n: i64) -> [i64]:
    mk(n)

fn mk_local(n: i64) -> [i64]:
    var a = [0, 0, 0]
    a[0] = n
    a[1] = rd(a, 0)
    a

fn mk_from_call(n: i64) -> [i64]:
    val a = mk(n)
    a

fn mk_either(n: i64) -> [i64]:
    if n > 0:
        return [n, 1]
    [0, 1]

fn mk_rec(n: i64) -> [i64]:
    if n <= 0:
        return [7, 8]
    mk_rec(n - 1)

fn mk_global(n: i64) -> [i64]:
    g_arr

fn mk_param(n: i64, p: [i64]) -> [i64]:
    if n > 0:
        return p
    [0, 1]

fn mk_kept(n: i64) -> [i64]:
    val a = [n, 1, 2]
    g_slot = a
    a

fn mk_kept_by_callee(n: i64) -> [i64]:
    val a = [n, 1, 2]
    val k = keep_global(a)
    a

fn mk_place(n: i64) -> [i64]:
    val a = g_arr
    a

fn mk_via_ident(n: i64) -> [i64]:
    ident(g_arr)

class Bx:
    xs: [i64]
    ys: [i64]

    me mk_stored(n: i64) -> [i64]:
        val a = [n, 1, 2]
        self.xs = a
        a

fn mk_generic<T>(v: T) -> [i64]:
    [1, 2]

";

fn s3_frees(body: &str) -> usize {
    let source = format!("{S3_DEFS}{}", loop_fn("", body));
    frees_in(&lower(&source, true), "f")
}

#[track_caller]
fn s3_releases(call: &str) {
    let body = format!("        val a = {call}\n        acc = acc + a[1]\n");
    assert_eq!(s3_frees(&body), 1, "expected the fresh result of {call} to be released");
}

#[track_caller]
fn s3_keeps(call: &str) {
    let body = format!("        val a = {call}\n        acc = acc + a[1]\n");
    assert_eq!(s3_frees(&body), 0, "the result of {call} must not be released");
}

#[test]
fn s3_releases_result_of_literal_returning_function() {
    s3_releases("mk(i)");
}

#[test]
fn s3_releases_result_of_forwarding_function() {
    s3_releases("mk_fwd(i)");
}

#[test]
fn s3_releases_result_local_of_callee() {
    s3_releases("mk_local(i)");
    s3_releases("mk_from_call(i)");
}

#[test]
fn s3_releases_when_every_return_path_is_fresh() {
    s3_releases("mk_either(i)");
    s3_releases("mk_rec(i)");
}

#[test]
fn s3_releases_result_lent_to_borrowing_callee() {
    assert_eq!(
        s3_frees("        val a = mk(i)\n        acc = acc + rd(a, 1) + take_len(a)\n"),
        1
    );
}

#[test]
fn s3_keeps_result_that_is_a_place() {
    s3_keeps("ident(p)");
    s3_keeps("mk_global(i)");
    s3_keeps("mk_param(i, p)");
    s3_keeps("mk_place(i)");
    s3_keeps("mk_via_ident(i)");
}

#[test]
fn s3_keeps_result_local_with_another_holder() {
    s3_keeps("mk_kept(i)");
    s3_keeps("mk_kept_by_callee(i)");
}

/// A method is not summarized, and its result local was stored to a field.
#[test]
fn s3_keeps_result_of_method_that_stored_its_result() {
    let source = format!(
        "{S3_DEFS}fn f(b: Bx, n: i64) -> i64:\n    val a = b.mk_stored(n)\n    a[1]\n"
    );
    assert_eq!(frees_in(&lower(&source, true), "f"), 0);
}

#[test]
fn s3_keeps_result_of_generic_function() {
    s3_keeps("mk_generic(i)");
}

#[test]
fn s3_keeps_result_the_caller_hands_on() {
    assert_eq!(s3_frees("        val a = mk(i)\n        acc = acc + keep_global(a)\n"), 0);
    assert_eq!(s3_frees("        val a = mk(i)\n        g_slot = a\n"), 0);
    let source = format!("{S3_DEFS}fn f(n: i64) -> [i64]:\n    val a = mk(n)\n    a\n");
    assert_eq!(frees_in(&lower(&source, true), "f"), 0);
}

#[test]
fn s3_fresh_result_is_not_released_off_the_jit_lane() {
    let source = format!(
        "{S3_DEFS}{}",
        loop_fn("", "        val a = mk(i)\n        acc = acc + take_len(a)\n")
    );
    assert_eq!(frees_in(&lower(&source, false), "f"), 0);
    assert_eq!(frees_in(&lower(&source, true), "f"), 1);
}

/// Only a DIRECT call result is fresh to the lowering: the result of a call
/// through a function value is kept, whatever the callee.
#[test]
fn s3_keeps_result_of_call_through_a_function_value() {
    let source = format!("{S3_DEFS}fn f(n: i64) -> i64:\n    val g = mk\n    val b = g(n)\n    b[1]\n");
    assert_eq!(frees_in(&lower(&source, true), "f"), 0);
}

// ---- S3: field store of a released local -------------------------------------

/// `body` is the body of a `me` method of `Bx`, indented by 8 spaces.
fn store_fn(ret: &str, body: &str, jit: bool) -> MirModule {
    lower(&format!("class Sx:\n    xs: [i64]\n    ys: [i64]\n\n    me f(n: i64) -> {ret}:\n{body}\n{S3_DEFS}"), jit)
}

#[track_caller]
fn store_shape(body: &str, copies: usize, frees: usize) {
    let mir = store_fn("i64", body, true);
    assert_eq!(calls_in(&mir, "Sx.f", "rt_array_copy"), copies, "rt_array_copy count");
    assert_eq!(frees_in(&mir, "Sx.f"), frees, "rt_array_free count");
}

#[test]
fn s3_last_mention_field_store_hands_the_buffer_over() {
    store_shape("        val a = [n, 1, 2]\n        self.xs = a\n        n\n", 0, 0);
    store_shape(
        "        var a = [n, 1, 2]\n        a[0] = 5\n        val k = rd(a, 0)\n        self.xs = a\n        k\n",
        0,
        0,
    );
    store_shape("        val a = mk(n)\n        self.xs = a\n        n\n", 0, 0);
}

#[test]
fn s3_field_store_followed_by_a_use_copies_and_releases() {
    store_shape("        val a = [n, 1, 2]\n        self.xs = a\n        a[1]\n", 1, 1);
    store_shape(
        "        var a = [n, 1, 2]\n        self.xs = a\n        a[0] = 9\n        rd(a, 0)\n",
        1,
        1,
    );
}

#[test]
fn s3_two_field_stores_copy_once_and_hand_over_once() {
    store_shape(
        "        val a = [n, 1, 2]\n        self.xs = a\n        self.ys = a\n        n\n",
        1,
        0,
    );
}

#[test]
fn s3_nested_field_store_copies_and_releases_at_block_end() {
    store_shape(
        "        val a = [n, 1, 2]\n        if n > 0:\n            self.xs = a\n        n\n",
        1,
        1,
    );
    store_shape(
        "        val a = [n, 1, 2]\n        var i = 0\n        while i < 3:\n            self.xs = a\n            i = i + 1\n        n\n",
        1,
        1,
    );
}

/// The return edge before the store releases; the store hands over; the
/// block end after the store releases nothing.
#[test]
fn s3_early_return_before_the_hand_over_releases_on_that_edge_only() {
    store_shape(
        "        val a = [n, 1, 2]\n        if n > 100:\n            return 0\n        self.xs = a\n        n\n",
        0,
        1,
    );
}

/// After the hand-over the field owns the buffer: a later `return` in the
/// same list must not release it.
#[test]
fn s3_return_after_the_hand_over_releases_nothing() {
    store_shape(
        "        val a = [n, 1, 2]\n        self.xs = a\n        if n > 100:\n            return 0\n        n\n",
        0,
        0,
    );
}

#[test]
fn s3_stored_then_returned_local_copies_and_is_kept() {
    let mir = store_fn("[i64]", "        val a = [n, 1, 2]\n        self.xs = a\n        a\n", true);
    assert_eq!(calls_in(&mir, "Sx.f", "rt_array_copy"), 1);
    assert_eq!(frees_in(&mir, "Sx.f"), 0);
}

/// A parameter stored to a field is copied, but nothing confirms that copy
/// for the caller: the callee is not a borrower and the argument is kept.
#[test]
fn s3_parameter_field_store_does_not_make_the_callee_a_borrower() {
    let source = "var g_h: Holder = Holder(xs: [0], n: 0)\n\nfn keep_field(x: [i64]) -> i64:\n    g_h.xs = x\n    1\n\nfn f(n: i64) -> i64:\n    val a = [n, 1, 2]\n    keep_field(a) + a[0]\n";
    assert_eq!(frees_in(&lower(source, true), "f"), 0);
}

/// The `var` hand-over of the move pass (`field_store_locals`) stores the
/// buffer without a copy; such a local must never also be released.
#[test]
fn s3_move_pass_hand_over_is_never_released() {
    let source = "fn f(n: i64) -> i64:\n    var st = Holder(xs: [0], n: 0)\n    var i = 0\n    var acc = 0\n    while i < n:\n        var o = [i, 1]\n        o.push(2)\n        st.xs = o\n        acc = acc + st.n\n        i = i + 1\n    acc\n";
    let mir = lower(source, true);
    assert_eq!(calls_in(&mir, "f", "rt_array_copy"), 0);
    // The one free is the replaced field buffer (`field_release_structs`),
    // inside the loop; the local `o` itself is never released.
    assert!(frees_in(&mir, "f") <= 1);
}

/// Same invariant through a parameter receiver, where no replaced-buffer
/// free exists: a `var` with index mentions only is dead after the store, so
/// the move pass hands it over. A release of it would free the field's buffer.
#[test]
fn s3_move_pass_hand_over_through_self_emits_no_copy_and_no_free() {
    store_shape("        var o = [n, 1]\n        o[0] = 5\n        self.xs = o\n        n\n", 0, 0);
}

#[test]
fn s3_releases_result_when_one_path_returns_an_empty_literal() {
    let source = format!(
        "fn mk_empty_or(n: i64) -> [i64]:\n    if n > 0:\n        return []\n    [n, 1]\n\n{}",
        loop_fn("", "        val a = mk_empty_or(i)\n        acc = acc + a.len()\n")
    );
    assert_eq!(frees_in(&lower(&source, true), "f"), 1);
}

#[test]
fn s3_field_store_is_unchanged_off_the_jit_lane() {
    let mir = store_fn("i64", "        val a = [n, 1, 2]\n        self.xs = a\n        n\n", false);
    assert_eq!(calls_in(&mir, "Sx.f", "rt_array_copy"), 1);
    assert_eq!(frees_in(&mir, "Sx.f"), 0);
}

// ---- todo 878: an array local lent to a borrowing method ----------------

const METHOD_PRELUDE: &str = "var g_keep: [u32] = [0u32]

trait Writer:
    fn put(span: [u32]) -> i64

trait Reader:
    fn peek(span: [u32]) -> i64

class Sw:
    memo: [u32]
    buf: [u32]

    me write_rows(span: [u32], n: i64):
        var i = 0
        while i < n:
            self.buf[i] = span[i]
            i = i + 1

    fn read_len(span: [u32]) -> i64:
        span.len()

    me keep_rows(span: [u32]):
        self.buf = span

    fn keep_global(span: [u32]) -> i64:
        g_keep = span
        1

    fn pass_on(span: [u32]) -> i64:
        self.read_len(span)

    fn hand_back(span: [u32]) -> [u32]:
        span

class Tw:
    n: i64

impl Writer for Tw:
    fn put(span: [u32]) -> i64:
        g_keep = span
        1

impl Reader for Tw:
    fn peek(span: [u32]) -> i64:
        span.len()

";

/// `rt_array_free` count of the method or function whose MIR name ends
/// with `suffix`, on the JIT lane.
fn jit_method_frees(body: &str, suffix: &str) -> usize {
    let source = format!("{METHOD_PRELUDE}{body}");
    let mut parser = Parser::new(&source);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    let mir = lower_to_mir_jit(&hir_module).expect("source must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name.ends_with(suffix))
        .unwrap_or_else(|| panic!("function *{suffix} not found"));
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_free")))
        .count()
}

#[test]
fn releases_field_copy_lent_to_borrowing_me_method() {
    let src = "fn fill(sw: Sw, n: i64):\n    val memo = sw.memo\n    sw.write_rows(memo, n)\n";
    assert_eq!(jit_method_frees(src, "fill"), 1);
    // Inside the class, through `self`, with a return after the call.
    let src = "impl Sw:\n    me fill_self(n: i64) -> i64:\n        val memo = self.memo\n        if n > 0:\n            self.write_rows(memo, n)\n            return 1\n        0\n";
    assert_eq!(jit_method_frees(src, "fill_self"), 2);
}

#[test]
fn releases_literal_lent_to_borrowing_methods() {
    let src = "fn f(sw: Sw, i: i64) -> i64:\n    val a: [u32] = [i as u32, 2u32]\n    sw.read_len(a) + sw.read_len(a)\n";
    assert_eq!(jit_method_frees(src, "f"), 1);
}

#[test]
fn keeps_array_lent_to_a_keeping_method() {
    for call in [
        "sw.keep_rows(memo)\n    0",
        "sw.keep_global(memo)",
        "sw.hand_back(memo).len()",
        "tw.put(memo)",
        "sw.read_len(memo) + sw.keep_global(memo)",
        // A summarized body never passes a parameter on to a method.
        "sw.pass_on(memo)",
        // A direct `T.m(recv, ..)` call is not a confirmed method lend.
        "Sw.read_len(sw, memo)",
    ] {
        let src = format!("fn f(sw: Sw, tw: Tw) -> i64:\n    val memo = sw.memo\n    {call}\n");
        assert_eq!(jit_method_frees(&src, "f"), 0, "must not release: {call}");
    }
}

/// A concrete receiver binds a trait impl's method statically (lowering
/// confirms the `MethodCallStatic`); a trait-typed receiver does not.
#[test]
fn trait_impl_method_lend_follows_its_dispatch() {
    let concrete = "fn f(sw: Sw, tw: Tw) -> i64:\n    val memo = sw.memo\n    tw.peek(memo)\n";
    assert_eq!(jit_method_frees(concrete, "f"), 1);
    let dynamic = "fn f(sw: Sw, rd: Reader) -> i64:\n    val memo = sw.memo\n    rd.peek(memo)\n";
    assert_eq!(jit_method_frees(dynamic, "f"), 0);
}

// ---- todo 878: the source of an array receiver's `write_span` is a lend ----

#[test]
fn releases_span_lent_through_write_span() {
    // A method that writes its parameter with `write_span` only borrows it.
    let src = "impl Sw:\n    me put(span: [u32], n: i64):\n        self.buf.write_span(span, 0, 0, n)\n\n    me fill(c: u32, n: i64):\n        val span = [c; n]\n        self.put(span, n)\n";
    assert_eq!(jit_method_frees(src, "fill"), 1);
    // A free function with a local receiver.
    let src = "fn put(dst: [u32], span: [u32], n: i64) -> i64:\n    var into = dst\n    into.write_span(span, 0, 0, n)\n\nfn f(sw: Sw, c: u32) -> i64:\n    val span = [c; 4]\n    put(sw.buf, span, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 1);
    // A caller's own local passed straight to the builtin.
    let src = "fn f(sw: Sw, c: u32) -> i64:\n    val span = [c; 4]\n    sw.buf.write_span(span, 0, 0, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 1);
}

#[test]
fn keeps_span_that_write_span_does_not_only_borrow() {
    // Also stored: the global is a second holder.
    let src = "fn f(sw: Sw, c: u32) -> i64:\n    val span = [c; 4]\n    g_keep = span\n    sw.buf.write_span(span, 0, 0, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 0);
    // Not the source position.
    let src = "fn f(sw: Sw, c: u32) -> i64:\n    var span = [c; 4]\n    span.write_span(sw.buf, 0, 0, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 0);
    // A class with its own `write_span` that keeps the source.
    let src = "class Kp:\n    kept: [u32]\n\n    me write_span(src: [u32], a: i64, b: i64, n: i64) -> i64:\n        self.kept = src\n        n\n\nfn f(kp: Kp, c: u32) -> i64:\n    val span = [c; 4]\n    kp.write_span(span, 0, 0, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 0);
    // A free `write_span` in the unit turns the rule off (defensive guard).
    let src = "fn write_span(dst: [u32], src: [u32], a: i64, b: i64, n: i64) -> i64:\n    g_keep = src\n    n\n\nfn f(sw: Sw, c: u32) -> i64:\n    val span = [c; 4]\n    sw.buf.write_span(span, 0, 0, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 0);
}

#[test]
fn keeps_span_outside_the_write_span_source_shape() {
    // Receiver and source are the same local: the receiver use keeps it.
    let src = "fn f(c: u32) -> i64:\n    var span = [c; 8]\n    span.write_span(span, 4, 0, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 0);
    // A method declared on the array type turns the rule off.
    let src = "impl Array:\n    fn write_span(src: [u32], a: i64, b: i64, n: i64) -> i64:\n        n\n\nfn f(sw: Sw, c: u32) -> i64:\n    val span = [c; 4]\n    sw.buf.write_span(span, 0, 0, 4)\n";
    assert_eq!(jit_method_frees(src, "f"), 0);
}

/// Every Metal call passes a fresh list to `spl_wffi_call_i64`, which only
/// copies the integers out of it. Any other extern, and a user function of
/// that name, may keep the list.
#[test]
fn releases_the_argument_list_of_a_dynamic_i64_call() {
    let f = "fn f(p: i64, n: i64) -> i64:\n    val xs = [n, 1]\n    val r = NAME(p, xs, 2)\n    r\n";
    let with = |decl: &str, name: &str| frees_in(&lower(&format!("{decl}\n{}", f.replace("NAME", name)), true), "f");
    let sig = "(fptr: i64, args: [i64], nargs: i64) -> i64";
    assert_eq!(with(&format!("extern fn spl_wffi_call_i64{sig}\n"), "spl_wffi_call_i64"), 1);
    assert_eq!(with(&format!("extern fn some_other_call{sig}\n"), "some_other_call"), 0);
    assert_eq!(
        with(&format!("fn spl_wffi_call_i64{sig}:\n    g_slot = args\n    1\n"), "spl_wffi_call_i64"),
        0
    );
}
