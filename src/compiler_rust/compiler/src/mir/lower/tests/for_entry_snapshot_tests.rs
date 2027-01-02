//! MIR-shape pins for the `for` loop's entry contents on the JIT lane
//! (`lowering_stmt.rs`, `array_move::stmts_may_change_place`).
//!
//! `for x in xs` yields the elements `xs` held at loop entry. A loop whose
//! body may change the array it iterates walks a private `rt_array_copy`, released
//! where the loop exits and on a `return` out of it; every other loop walks the
//! array in place and emits neither call. AOT lowering never copies. The
//! runtime effect is pinned by driver/tests/jit_error_paths_parity.rs.
//! Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 2)

use crate::hir;
use crate::mir::lower::{lower_to_mir, lower_to_mir_jit};
use crate::mir::{CallTarget, MirInst, MirModule};
use simple_parser::Parser;

const PRELUDE: &str = "struct Holder:
    xs: [i64]
    n: i64

var g_arr: [i64] = [1, 2, 3]

fn shrink(x: [i64]):
    x.pop()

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

fn calls_in(mir: &MirModule, callee: &str) -> usize {
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == "f")
        .expect("function f not found");
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
        .count()
}

/// (`rt_array_copy` count, `rt_array_free` count) of `fn f` on the JIT lane.
fn jit_copy_free(source: &str) -> (usize, usize) {
    let mir = lower(source, true);
    (calls_in(&mir, "rt_array_copy"), calls_in(&mir, "rt_array_free"))
}

/// `fn f(p: [i64], h: Holder) -> i64` with one `for` loop over `iterable`.
fn loop_over(iterable: &str, body: &str) -> String {
    format!("fn f(p: [i64], h: Holder) -> i64:\n    var acc = 0\n    for x in {iterable}:\n{body}    acc\n")
}

#[test]
fn body_that_pops_its_array_walks_a_released_copy() {
    assert_eq!(
        jit_copy_free(&loop_over("p", "        acc = acc + x\n        p.pop()\n")),
        (1, 1)
    );
}

#[test]
fn body_that_overwrites_its_array_walks_a_released_copy() {
    assert_eq!(
        jit_copy_free(&loop_over("g_arr", "        acc = acc + x\n        g_arr[0] = 9\n")),
        (1, 1)
    );
}

#[test]
fn body_that_reassigns_its_array_walks_a_released_copy() {
    assert_eq!(
        jit_copy_free(&loop_over("g_arr", "        acc = acc + x\n        g_arr = [9]\n")),
        (1, 1)
    );
}

#[test]
fn body_that_hands_its_array_to_a_callee_walks_a_released_copy() {
    assert_eq!(
        jit_copy_free(&loop_over("p", "        acc = acc + x\n        shrink(p)\n")),
        (1, 1)
    );
}

#[test]
fn body_that_captures_its_array_walks_a_released_copy() {
    assert_eq!(
        jit_copy_free(&loop_over(
            "p",
            "        val g = \\k: k + p.len()\n        acc = acc + g(x)\n"
        )),
        (1, 1)
    );
}

#[test]
fn body_that_changes_the_iterated_field_walks_a_released_copy() {
    assert_eq!(
        jit_copy_free(&loop_over("h.xs", "        acc = acc + x\n        h.xs.pop()\n")),
        (1, 1)
    );
}

/// The copy is released on the `return` edge and where the loop exits.
#[test]
fn return_out_of_a_copied_walk_releases_the_copy() {
    assert_eq!(
        jit_copy_free(&loop_over(
            "p",
            "        p.pop()\n        if x > 1:\n            return x\n"
        )),
        (1, 2)
    );
}

#[test]
fn return_out_of_nested_copied_walks_releases_both_copies() {
    assert_eq!(
        jit_copy_free(&loop_over(
            "p",
            "        p.pop()\n        for y in h.xs:\n            h.xs.pop()\n            if y > 1:\n                return y\n"
        )),
        (2, 4)
    );
}

#[test]
fn body_that_does_not_name_its_array_walks_it_in_place() {
    assert_eq!(jit_copy_free(&loop_over("p", "        acc = acc + x\n")), (0, 0));
}

#[test]
fn body_that_only_reads_its_array_walks_it_in_place() {
    assert_eq!(
        jit_copy_free(&loop_over(
            "p",
            "        acc = acc + x + p.len() + p[0]\n        if p.is_empty():\n            acc = 0\n"
        )),
        (0, 0)
    );
}

#[test]
fn nested_loop_over_the_same_array_walks_it_in_place() {
    assert_eq!(
        jit_copy_free(&loop_over("p", "        for y in p:\n            acc = acc + x * y\n")),
        (0, 0)
    );
}

#[test]
fn body_that_names_another_field_walks_the_field_in_place() {
    assert_eq!(
        jit_copy_free(&loop_over("h.xs", "        acc = acc + x + h.n\n")),
        (0, 0)
    );
}

#[test]
fn body_that_changes_another_array_walks_its_own_in_place() {
    assert_eq!(
        jit_copy_free(&loop_over("p", "        acc = acc + x\n        h.xs.pop()\n")),
        (0, 0)
    );
}

#[test]
fn aot_lowering_walks_the_array_in_place() {
    let mir = lower(&loop_over("p", "        acc = acc + x\n        p.pop()\n"), false);
    assert_eq!(calls_in(&mir, "rt_array_copy"), 0);
    assert_eq!(calls_in(&mir, "rt_array_free"), 0);
}

// ---- tuple index reads (item 3 of the same record) ------------------------

fn tuple_calls(index: &str, jit: bool) -> (usize, usize) {
    let source = format!("fn f(t: (i64, i64, i64), k: i64) -> i64:\n    t[{index}]\n");
    let mir = lower(&source, jit);
    (calls_in(&mir, "rt_tuple_get"), calls_in(&mir, "rt_index_get"))
}

/// On the JIT lane a runtime (or out-of-arity) tuple index reads through
/// `rt_index_get`, which reports an index outside the tuple; a literal inside
/// the arity keeps `rt_tuple_get`. AOT lowering keeps `rt_tuple_get` for all.
#[test]
fn tuple_index_reader_depends_on_the_lane_and_the_index() {
    assert_eq!(tuple_calls("1", true), (1, 0));
    assert_eq!(tuple_calls("k", true), (0, 1));
    assert_eq!(tuple_calls("7", true), (0, 1));
    assert_eq!(tuple_calls("1", false), (1, 0));
    assert_eq!(tuple_calls("k", false), (1, 0));
}

// ---- callees that only read the array --------------------------------------

/// Handing the array to a function that only reads that parameter (directly
/// or through another such function) is a read: no copy. One that writes it
/// through an index is not.
#[test]
fn body_that_hands_its_array_to_a_reader_walks_it_in_place() {
    let readers = "fn peek(b: [i64], i: i64) -> i64:\n    b[i]\n\nfn peek2(b: [i64]) -> i64:\n    peek(b, 0) + b.len()\n\nfn poke(b: [i64]) -> i64:\n    b.push(1)\n    0\n\n";
    let with = |body: &str| format!("{readers}{}", loop_over("p", body));
    assert_eq!(jit_copy_free(&with("        acc = acc + x + peek(p, 0)\n")), (0, 0));
    assert_eq!(jit_copy_free(&with("        acc = acc + x + peek2(p)\n")), (0, 0));
    assert_eq!(jit_copy_free(&with("        acc = acc + x + poke(p)\n")), (1, 1));
}

/// A `return` in a lambda body leaves the lambda from inside the loop: the
/// copy is released on that edge as well as at the loop exit.
#[test]
fn return_out_of_a_copied_walk_in_a_lambda_body_releases_the_copy() {
    let source = "fn f(p: [i64], h: Holder) -> i64:\n    val g = \\k:\n        for x in p:\n            p.pop()\n            if x > k:\n                return x\n        0\n    g(1)\n";
    // The captured buffer and the iteration snapshot both need a release
    // on the explicit return and on fallthrough.
    assert_eq!(jit_copy_free(source), (2, 4));
}

/// A callee that writes nothing leaves a global or a field alone too; one that
/// changes the array by another route does not.
#[test]
fn body_that_hands_a_global_or_a_field_to_a_reader_walks_it_in_place() {
    let callees = "fn peek(b: [i64], i: i64) -> i64:\n    b[i]\n\nfn grow_global(b: [i64]) -> i64:\n    g_arr.push(1)\n    b.len()\n\nfn grow_field(b: [i64], o: Holder) -> i64:\n    o.xs.push(1)\n    b.len()\n\n";
    let with = |it: &str, body: &str| format!("{callees}{}", loop_over(it, body));
    assert_eq!(jit_copy_free(&with("g_arr", "        acc = acc + x + peek(g_arr, 0)\n")), (0, 0));
    assert_eq!(jit_copy_free(&with("h.xs", "        acc = acc + x + peek(h.xs, 0)\n")), (0, 0));
    assert_eq!(jit_copy_free(&with("g_arr", "        acc = acc + x + grow_global(g_arr)\n")), (1, 1));
    // The call copies `h.xs` for its first argument, in a loop or not; the loop adds its own copy and release.
    let call = "fn f(p: [i64], h: Holder) -> i64:\n    grow_field(h.xs, h) + h.xs.len()\n";
    assert_eq!(jit_copy_free(&format!("{callees}{call}")), (1, 0));
    assert_eq!(jit_copy_free(&with("h.xs", "        acc = acc + x + grow_field(h.xs, h)\n")), (2, 1));
}

/// An object handed along can carry a second route to the same array, and a
/// closure can run anything: only a callee that uses neither is harmless.
#[test]
fn body_that_hands_its_array_and_a_heap_value_to_a_callee_copies_when_it_may_write() {
    let callees = "fn peek_with(b: [i64], o: Holder) -> i64:\n    b.len() + o.n\n\nfn grow_with(b: [i64], o: Holder) -> i64:\n    o.xs.push(1)\n    b.len()\n\nfn call_fn(b: [i64], g: fn(i64) -> i64) -> i64:\n    b.len() + g(1)\n\n";
    let with = |body: &str| format!("{callees}{}", loop_over("p", body));
    assert_eq!(jit_copy_free(&with("        acc = acc + x + peek_with(p, h)\n")), (0, 0));
    // `p` may be `h.xs`, so `f` copies it on entry, in a loop or not; the loop adds its own copy and release.
    let call = "fn f(p: [i64], h: Holder) -> i64:\n    grow_with(p, h) + p.len()\n";
    assert_eq!(jit_copy_free(&format!("{callees}{call}")), (1, 0));
    assert_eq!(jit_copy_free(&with("        acc = acc + x + grow_with(p, h)\n")), (2, 1));
    // The same two copies: `call_fn` runs a closure, which may write `p`.
    assert_eq!(
        jit_copy_free(&with("        val g = \\k: k + 1\n        acc = acc + x + call_fn(p, g)\n")),
        (2, 1)
    );
}

/// Item 9: a pre-existing closure capturing the iterated array (called
/// directly or through a helper) triggers an entry snapshot.
#[test]
fn body_that_calls_a_closure_walks_a_released_copy() {
    let body = "fn f(p: [i64], h: Holder) -> i64:\n    var acc = 0\n    val g = \\: p.pop()\n    for x in p:\n        acc = acc + x\n        g()\n    acc\n";
    // Todo 1139: plus the call-entry copy of the capture `p` the body of `g`
    // pops (closures capture by value; the pop never reaches `p`), released
    // when the body returns.
    assert_eq!(jit_copy_free(body), (2, 2));
}

/// Item 10: a method on the owner of a field place (`h.drop_last()` while
/// iterating `h.xs`) triggers an entry snapshot; a read-only array method
/// (`h.xs.len()`) stays in place.
#[test]
fn body_that_calls_a_method_on_owner_walks_a_released_copy() {
    let owner_method = "class Bag:\n    xs: [i64]\n    me drop_last():\n        self.xs.pop()\nfn f(p: [i64], h: Holder) -> i64:\n    val b = Bag(xs: [1, 2, 3])\n    var acc = 0\n    for x in b.xs:\n        acc = acc + x\n        b.drop_last()\n    acc\n";
    assert_eq!(jit_copy_free(owner_method), (1, 1));
    assert_eq!(
        jit_copy_free(&loop_over("h.xs", "        acc = acc + x + h.xs.len()\n")),
        (0, 0)
    );
}

/// Todo 878: `for ch in s.chars()` iterates a fresh array nothing else can
/// reach; the loop frees it where it exits (no copy is needed).
#[test]
fn loop_over_text_chars_releases_the_fresh_array() {
    let src = "fn f(s: text) -> i64:\n    var n = 0\n    for ch in s.chars():\n        n = n + ch.len()\n    n\n";
    assert_eq!(jit_copy_free(src), (0, 1));
    // AOT lowering never releases.
    assert_eq!(calls_in(&lower(src, false), "rt_array_free"), 0);
}

#[test]
fn loop_over_text_chars_releases_on_return_and_break() {
    let ret = "fn f(s: text) -> i64:\n    for ch in s.chars():\n        if ch == \"x\":\n            return 1\n    0\n";
    assert_eq!(jit_copy_free(ret), (0, 2));
    let brk = "fn f(s: text) -> i64:\n    var n = 0\n    for ch in s.chars():\n        if ch == \"x\":\n            break\n        n = n + 1\n    n\n";
    assert_eq!(jit_copy_free(brk), (0, 1));
}

/// A `chars` method of a user type, or a `chars()` result bound to a name,
/// is not a fresh text iterable: nothing is released.
#[test]
fn loop_over_other_chars_shapes_releases_nothing() {
    let user = "class Word:\n    w: [text]\n    fn chars() -> [text]:\n        self.w\n\nfn f(o: Word) -> i64:\n    var n = 0\n    for ch in o.chars():\n        n = n + 1\n    n\n";
    assert_eq!(jit_copy_free(user), (0, 0));
    let named = "fn f(s: text) -> i64:\n    val cs = s.chars()\n    var n = 0\n    for ch in cs:\n        n = n + 1\n    n + cs.len()\n";
    assert_eq!(jit_copy_free(named).1, 0);
}


/// A `return` out of nested text loops releases both arrays; `continue`
/// stays in the loop and releases nothing extra.
#[test]
fn nested_text_loops_release_both_arrays_on_return() {
    let nested = "fn f(s: text, t: text) -> i64:\n    for a in s.chars():\n        for b in t:\n            if a == b:\n                return 1\n    0\n";
    // Return edge: 2 frees; the inner loop's exit: 1; the outer loop's exit: 1.
    assert_eq!(jit_copy_free(nested), (0, 4));
    let cont = "fn f(s: text) -> i64:\n    var n = 0\n    for ch in s.chars():\n        if ch == \"x\":\n            continue\n        n = n + 1\n    n\n";
    assert_eq!(jit_copy_free(cont), (0, 1));
}

/// `Drop { ty: STRING }` count in `fn f`.
fn string_drops(mir: &MirModule) -> usize {
    let f = mir.functions.iter().find(|f| f.name == "f").expect("function f not found");
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| crate::mir::string_release_owner::released_string(i).is_some())
        .count()
}

/// Todo 878: a text-loop variable that is only read frees the iteration's
/// character string at the end of each iteration (one drop in the latch).
#[test]
fn text_loop_frees_a_read_only_character_string() {
    for body in [
        "        n = n + ch.len()\n",
        "        if ch == \"/\":\n            n = n + 1\n",
        "        t = t + ch\n        n = n + t.len()\n",
        "        if ch.byte_at(0) > 64:\n            continue\n        n = n + 1\n",
        "        print \"{ch}!\"\n",
    ] {
        let src = |it: &str| format!("fn f(s: text, ts: [text]) -> i64:\n    var n = 0\n    var t = \"\"\n    for ch in {it}:\n{body}    n\n");
        // Against the same body over a `[text]` parameter (never freed).
        let jit = |it: &str| string_drops(&lower(&src(it), true));
        assert_eq!(jit("s.chars()"), jit("ts") + 1, "{body}");
        assert_eq!(jit("s"), jit("ts") + 1, "{body}");
        // AOT lowering never frees.
        assert_eq!(string_drops(&lower(&src("s.chars()"), false)), string_drops(&lower(&src("ts"), false)), "{body}");
    }
}

/// Negatives: a loop variable that is bound, stored, pushed, returned,
/// captured or interpolated keeps its string.
#[test]
fn text_loop_keeps_an_escaping_character_string() {
    for body in [
        "        val c = ch\n        n = n + c.len()\n",
        "        out.push(ch)\n",
        "        last = ch\n",
        "        if ch == \"z\":\n            return ch\n",
        "        defer:\n            print ch\n        n = n + 1\n",
        "        val c = \"{ch}\"\n        n = n + c.len()\n",
        "        val g = \\k: k + ch.len()\n        n = n + g(1)\n",
    ] {
        let src = |it: &str| {
            format!("fn f(s: text, ts: [text]) -> text:\n    var n = 0\n    var out: [text] = []\n    var last = \"\"\n    for ch in {it}:\n{body}    last\n")
        };
        let jit = |it: &str| string_drops(&lower(&src(it), true));
        assert_eq!(jit("s.chars()"), jit("ts"), "{body}");
        assert_eq!(jit("s"), jit("ts"), "{body}");
    }
}

/// Todo 878: a `break` out of the text loop and a `return` inside it skip the
/// latch, so each frees the iteration string on its own edge. Counted as the
/// extra `Drop { STRING }` over the same body walking a `[text]` (no drops).
#[test]
fn text_loop_frees_the_character_string_on_break_and_return() {
    for (body, extra) in [
        // latch + break
        ("        if ch == \"/\":\n            break\n        n = n + ch.len()\n", 2),
        // latch + return
        ("        if ch == \"/\":\n            return n + ch.len()\n        n = n + 1\n", 2),
        // a `break` out of an inner `while` keeps the outer string: latch only
        ("        var k = 0\n        while k < 3:\n            if ch == \"/\":\n                break\n            k = k + 1\n        n = n + k\n", 1),
        // a `return` inside an inner `while` still leaves the text loop
        ("        var k = 0\n        while k < 3:\n            if ch == \"/\":\n                return k\n            k = k + 1\n        n = n + k\n", 2),
        // `continue` reaches the latch: no extra edge drop
        ("        if ch == \"/\":\n            continue\n        n = n + 1\n", 1),
    ] {
        let src = |it: &str| format!("fn f(s: text, ts: [text]) -> i64:\n    var n = 0\n    for ch in {it}:\n{body}    n\n");
        let jit = |it: &str| string_drops(&lower(&src(it), true));
        assert_eq!(jit("s.chars()"), jit("ts") + extra, "{body}");
        assert_eq!(jit("s"), jit("ts") + extra, "{body}");
        assert_eq!(string_drops(&lower(&src("s"), false)), string_drops(&lower(&src("ts"), false)), "{body}");
    }
}

/// Todo 878: nested text loops. A `return` in the inner body frees both
/// iteration strings; a `break` out of the inner loop frees only the inner.
#[test]
fn nested_text_loops_free_each_character_string_on_exit() {
    let src = |exit: &str| {
        format!(
            "fn f(s: text, u: text) -> i64:\n    var n = 0\n    for a in s:\n        for b in u:\n            if a == b:\n                {exit}\n            n = n + b.len()\n        n = n + a.len()\n    n\n"
        )
    };
    // two latches
    let base = string_drops(&lower(&src("n = n + 1"), true));
    assert_eq!(base, 2);
    assert_eq!(string_drops(&lower(&src("break"), true)), base + 1);
    assert_eq!(string_drops(&lower(&src("return n"), true)), base + 2);
}

/// A text loop whose character escapes frees it nowhere, not on its
/// `break` / `return` edges either.
#[test]
fn text_loop_keeps_an_escaping_character_on_break_and_return() {
    for body in [
        "        if ch == \"z\":\n            return ch\n",
        "        last = ch\n        if ch == \"z\":\n            break\n",
        "        out.push(ch)\n        if ch == \"z\":\n            break\n",
    ] {
        let src = |it: &str| {
            format!("fn f(s: text, ts: [text]) -> text:\n    var out: [text] = []\n    var last = \"\"\n    for ch in {it}:\n{body}    last\n")
        };
        let jit = |it: &str| string_drops(&lower(&src(it), true));
        assert_eq!(jit("s.chars()"), jit("ts"), "{body}");
        assert_eq!(jit("s"), jit("ts"), "{body}");
    }
}

/// Todo 878: a fresh-or-literal string accumulator (`string_overwrite_locals`)
/// frees its last value at the fallthrough end of its declaring list, unless
/// that value is returned. A `Let` in a nested list (an `if` arm, a loop
/// body) qualifies like a top-level one.
#[test]
fn string_accumulator_final_value_freed_unless_returned() {
    let drops = |src: &str| string_drops(&lower(src, true));
    // top level, not returned: the overwrite drop and the final drop
    assert_eq!(
        drops("fn f(n: i64) -> i64:\n    var t = \"\"\n    var i = 0\n    while i < n:\n        t = t + \"é\"\n        i = i + 1\n    t.len()\n"),
        2
    );
    // nested in an `if` arm and read mid-loop
    assert_eq!(
        drops("fn f(n: i64) -> i64:\n    var total = 0\n    if n > 0:\n        var t = \"\"\n        var i = 0\n        while i < n:\n            t = t + \"é\"\n            total = total + t.len()\n            i = i + 1\n    total\n"),
        2
    );
    // declared in a loop body: freed at the end of every iteration
    assert_eq!(
        drops("fn f(xs: [text]) -> i64:\n    var n = 0\n    for x in xs:\n        var t = \"<\"\n        t = t + x\n        n = n + t.len()\n    n\n"),
        2
    );
    // returned by the tail: overwrite drop only
    assert_eq!(
        drops("fn f(n: i64) -> text:\n    var t = \"\"\n    var i = 0\n    while i < n:\n        t = t + \"é\"\n        i = i + 1\n    t\n"),
        1
    );
    // returned from a nested list: overwrite drop only
    assert_eq!(
        drops("fn f(n: i64) -> text:\n    if n > 0:\n        var t = \"\"\n        t = t + \"é\"\n        return t\n    \"\"\n"),
        1
    );
    // the off-JIT lane emits neither
    assert_eq!(
        string_drops(&lower("fn f(n: i64) -> i64:\n    var t = \"\"\n    t = t + \"é\"\n    t.len()\n", false)),
        0
    );
}

/// The final drop is refused where the slot can still be read or was never
/// written on the path to the list's end.
#[test]
fn string_accumulator_final_value_kept() {
    let drops = |src: &str| string_drops(&lower(src, true));
    // (source, expected drops): at most the overwrite drop, never a final one
    for (src, expected) in [
        // a `defer` runs after the list ends (its body's read of `t` also
        // disqualifies the overwrite drop)
        ("fn f(n: i64) -> i64:\n    var t = \"\"\n    defer:\n        print t\n    t = t + \"é\"\n    t.len()\n", 0),
        // an expression block's tail value is the slot
        ("fn f(n: i64) -> i64:\n    val u = if n > 0:\n        var t = \"\"\n        t = t + \"é\"\n        t\n    else:\n        \"x\"\n    u.len()\n", 0),
        // aliased by another local
        ("fn f(n: i64) -> text:\n    var t = \"\"\n    t = t + \"é\"\n    val u = t\n    u\n", 0),
        // pushed into an array
        ("fn f(out: [text]) -> i64:\n    var t = \"\"\n    t = t + \"é\"\n    out.push(t)\n    0\n", 0),
    ] {
        assert_eq!(drops(src), expected, "{src}");
    }
}

#[test]
fn text_loop_exit_frees_the_unvisited_characters_before_the_array() {
    // The exit edge walks the characters array from the current index; the
    // `return` path then releases that array. No walk may follow a release.
    let src = "fn f(s: text) -> i64:\n    for ch in s:\n        if ch == \"ü\":\n            return 1\n    0\n";
    let mir = lower(src, true);
    let f = mir.functions.iter().find(|f| f.name == "f").unwrap();
    let is_walk = |b: &crate::mir::MirBlock| {
        b.instructions.iter().any(|i| matches!(i, MirInst::IndexGet { .. }))
            && b.instructions
                .iter()
                .any(|i| crate::mir::string_release_owner::released_string(i).is_some())
    };
    let frees_array = |b: &crate::mir::MirBlock| {
        b.instructions.iter().any(
            |i| matches!(i, MirInst::Call { target, .. } if *target == CallTarget::from_name("rt_array_free")),
        )
    };
    assert!(f.blocks.iter().any(is_walk), "the return edge walks the unvisited characters");
    let mut seen = std::collections::HashSet::new();
    let mut work: Vec<_> = f.blocks.iter().filter(|b| frees_array(b)).flat_map(|b| b.terminator.successors()).collect();
    while let Some(id) = work.pop() {
        if !seen.insert(id) {
            continue;
        }
        let b = f.block(id).unwrap();
        assert!(!is_walk(b), "a characters walk follows the array release:\n{src}");
        work.extend(b.terminator.successors());
    }
}

/// Regression: `compiled_for_loop_sees_write_through_second_holder_2026-12-26`.
/// A `for` loop over a field place must snapshot the element or array when the
/// body mutates through a second holder of the same or enclosing owner type.
#[test]
fn for_loop_over_field_place_snapshots_against_second_holder_writes() {
    let src = r#"struct P:
    x: i64

class H:
    ps: [P]
    xs: [i64]

class Third:
    h: H
    me poke():
        self.h.ps[0].x = 5

fn form1(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[0].x = 7
        n = n * 10 + q.x
    n

fn form2(h: H, third: Third) -> i64:
    var n = 0
    for q in h.ps:
        third.poke()
        n = n * 10 + q.x
    n

fn form3(h: H, other: H) -> i64:
    var n = 0
    for x in h.xs:
        other.xs[1] = 9
        n = n * 10 + x
    n
"#;
    let mut parser = Parser::new(src);
    let ast = parser.parse().expect("parse failed");
    let mut hir_lowerer = hir::Lowerer::new();
    hir_lowerer.set_strict_mode(false);
    let hir_module = hir_lowerer.lower_module(&ast).expect("hir lower failed");
    let jit_mir = lower_to_mir_jit(&hir_module).expect("jit mir failed");
    let aot_mir = lower_to_mir(&hir_module).expect("aot mir failed");

    let count_inst = |mir: &MirModule, func_name: &str, pred: &dyn Fn(&MirInst) -> bool| -> usize {
        let f = mir.functions.iter().find(|f| f.name == func_name).unwrap();
        f.blocks.iter().flat_map(|b| &b.instructions).filter(|i| pred(i)).count()
    };

    for name in ["form1", "form2"] {
        assert!(
            count_inst(&jit_mir, name, &|i| matches!(i, MirInst::AggregateCopy { .. })) >= 1,
            "{name} (JIT) must copy loop struct element against aliased write"
        );
        assert!(
            count_inst(&aot_mir, name, &|i| matches!(i, MirInst::AggregateCopy { .. })) >= 1,
            "{name} (AOT) must copy loop struct element against aliased write"
        );
    }
    assert_eq!(
        count_inst(
            &jit_mir,
            "form3",
            &|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy"))
        ),
        1,
        "form3 (JIT) must snapshot h.xs against other.xs[1] = 9"
    );
}

/// Regression for Carbon Review P1-2 / P2-1 / P2-2:
/// - nested forward reachability (`other.ps[0].inner.v = 7`, `.inner.bump()`)
/// - same-root aliasing (`pair.a.ps` vs `pair.b.ps[0].x = 7`, `third.h.ps` vs `third.poke()`)
/// - user `me get()` not treated as builtin read-only
/// - free-fn / closure calls reaching `element_ty`
/// - struct-dict-key identity preserved for builtin `Dict.contains_key` / `d[k]`
#[test]
fn for_loop_alias_checks_handle_nested_same_root_user_get_calls_and_dict_keys() {
    let src = r#"struct Inner:
    v: i64
    me bump():
        self.v = self.v + 1

struct P:
    x: i64
    inner: Inner

class H:
    ps: [P]
    me get() -> i64:
        self.ps[0].x = 9
        self.ps[0].x

class Pair:
    a: H
    b: H

class Third:
    h: H
    me poke():
        self.h.ps[0].x = 5

fn mutate_h(other: H):
    other.ps[0].x = 8

fn nested_write(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[0].inner.v = 7
        n = n + q.inner.v
    n

fn nested_method(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[0].inner.bump()
        n = n + q.inner.v
    n

fn same_root_pair(pair: Pair) -> i64:
    var n = 0
    for q in pair.a.ps:
        pair.b.ps[0].x = 7
        n = n + q.x
    n

fn same_root_third(third: Third) -> i64:
    var n = 0
    for q in third.h.ps:
        third.poke()
        n = n + q.x
    n

fn user_get_method(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.get()
        n = n + q.x
    n

fn free_fn_alias(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        mutate_h(other)
        n = n + q.x
    n

fn closure_alias(h: H, cb: fn() -> i64) -> i64:
    var n = 0
    for q in h.ps:
        cb()
        n = n + q.x
    n

fn dict_key_identity(h: H, d: Dict<P, i64>) -> i64:
    var n = 0
    for k in h.ps:
        if d.contains_key(k):
            n = n + d[k]
    n
"#;
    let mut parser = Parser::new(src);
    let ast = parser.parse().expect("parse failed");
    let mut hir_lowerer = hir::Lowerer::new();
    hir_lowerer.set_strict_mode(false);
    let hir_module = hir_lowerer.lower_module(&ast).expect("hir lower failed");
    let aot_mir = lower_to_mir(&hir_module).expect("aot mir failed");

    let copies_in = |name: &str| -> usize {
        let f = aot_mir.functions.iter().find(|f| f.name == name).unwrap();
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
            .count()
    };

    for name in [
        "nested_write",
        "nested_method",
        "same_root_pair",
        "same_root_third",
        "user_get_method",
        "free_fn_alias",
        "closure_alias",
    ] {
        assert!(copies_in(name) >= 1, "{name} must copy loop struct element against alias");
    }
    assert_eq!(
        copies_in("dict_key_identity"),
        0,
        "dict_key_identity must keep struct dict key uncopied for identity lookup"
    );
}

/// Hosted native lowering (`with_native_array_abi(true, false)`, used by
/// `compile --native` and `native-build`) also snapshots mutated `for`
/// iterables (including Form 3 over `[i64]`, global-holder aliases, local
/// `val ps = h.ps`, and `val q = h.p` alias writes), while plain
/// `lower_to_mir` keeps `aot_lowering_walks_the_array_in_place` unchanged.
#[test]
fn hosted_native_lowering_snapshots_all_three_forms_and_alias_shapes() {
    let src = r#"struct P:
    x: i64

class H:
    ps: [P]
    xs: [i64]
    p: P

class Third:
    h: H
    me poke():
        self.h.ps[0].x = 5

var g_h: H = H(ps: [P(x: 1)], xs: [1, 2], p: P(x: 1))

fn mutate_global():
    g_h.ps[0].x = 8

fn form1(h: H, other: H) -> i64:
    var n = 0
    for q in h.ps:
        other.ps[0].x = 7
        n = n * 10 + q.x
    n

fn form2(h: H, third: Third) -> i64:
    var n = 0
    for q in h.ps:
        third.poke()
        n = n * 10 + q.x
    n

fn form3(h: H, other: H) -> i64:
    var n = 0
    for x in h.xs:
        other.xs[1] = 9
        n = n * 10 + x
    n

fn local_ps_alias(h: H, other: H) -> i64:
    val ps = h.ps
    var n = 0
    for q in ps:
        other.ps[0].x = 7
        n = n * 10 + q.x
    n

fn global_holder(h: H) -> i64:
    var n = 0
    for q in h.ps:
        mutate_global()
        n = n * 10 + q.x
    n

fn val_field_alias(h: H, other: H) -> i64:
    val q = h.p
    other.p.x = 7
    q.x
"#;
    let mut parser = Parser::new(src);
    let ast = parser.parse().expect("parse failed");
    let mut hir_lowerer = hir::Lowerer::new();
    hir_lowerer.set_strict_mode(false);
    let hir_module = hir_lowerer.lower_module(&ast).expect("hir lower failed");
    let jit_mir = lower_to_mir_jit(&hir_module).expect("jit mir failed");
    let native_mir = crate::mir::lower::lower_to_mir_full_with_file_and_word_lane(
        &hir_module,
        crate::mir::ContractMode::All,
        None,
        false,
        None,
        true,
        false,
    )
    .expect("hosted native mir failed");

    let count_call = |mir: &MirModule, func_name: &str, callee: &str| -> usize {
        let f = mir.functions.iter().find(|f| f.name == func_name).unwrap();
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
            .count()
    };
    let count_agg_copy = |mir: &MirModule, func_name: &str| -> usize {
        let f = mir.functions.iter().find(|f| f.name == func_name).unwrap();
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
            .count()
    };

    for (lane, mir) in [("jit", &jit_mir), ("hosted_native", &native_mir)] {
        for name in ["form1", "form2", "global_holder"] {
            assert_eq!(count_call(mir, name, "rt_array_copy"), 1, "{lane} {name} rt_array_copy");
            assert_eq!(count_call(mir, name, "rt_array_free"), 1, "{lane} {name} rt_array_free");
            assert!(count_agg_copy(mir, name) >= 1, "{lane} {name} AggregateCopy");
        }
        // Form 3: scalar list snapshots array without AggregateCopy on BOTH JIT and hosted native.
        assert_eq!(count_call(mir, "form3", "rt_array_copy"), 1, "{lane} form3 rt_array_copy");
        assert_eq!(count_call(mir, "form3", "rt_array_free"), 1, "{lane} form3 rt_array_free");
        assert_eq!(count_agg_copy(mir, "form3"), 0, "{lane} form3 no AggregateCopy");
        // Local alias `val ps = h.ps` + `other.ps[0].x = 7` snapshots struct elements.
        assert!(count_agg_copy(mir, "local_ps_alias") >= 1, "{lane} local_ps_alias AggregateCopy");
        // `val q = h.p` followed by `other.p.x = 7` keeps its struct copy.
        assert!(count_agg_copy(mir, "val_field_alias") >= 1, "{lane} val_field_alias AggregateCopy");
    }
}

/// Regression: `compiled_loop_element_shows_inner_list_write_2026-12-31`.
/// A `for` loop whose body mutates an inner list (or a record's list field)
/// through the iterated collection or an alias must emit an outlined deep
/// entry snapshot (`__spl_copy_container_ty_`) plus `rt_array_free` on both
/// JIT and hosted native, while read-only loops, outer-only writes
/// (`rows[1] = [9]`, `rows.push([3])`), and scalar-only element field writes
/// (`ps[0].n = 5`) stay off the deep-copy helper.
#[test]
fn for_loop_inner_list_writes_deep_snapshot_only_when_needed() {
    let src = r#"struct P:
    n: i64
    data: [i64]

class H:
    rows: [[i64]]
    ps: [P]

class Third:
    h: H
    me poke():
        self.h.ps[0].data.push(5)

fn row_push() -> i64:
    var rows = [[1], [2]]
    var acc = 0
    for r in rows:
        acc = acc * 10 + r.len()
        rows[1].push(5)
    acc

fn row_index_assign() -> i64:
    var rows = [[1], [2]]
    var acc = 0
    for r in rows:
        acc = acc * 10 + r[0]
        rows[1][0] = 9
    acc

fn rec_list_push() -> i64:
    var ps = [P(n: 1, data: [1])]
    var acc = 0
    for p in ps:
        ps[0].data.push(5)
        acc = acc + p.data.len()
    acc

fn field_alias_row_push(h: H, other: H) -> i64:
    var acc = 0
    for r in h.rows:
        other.rows[1].push(5)
        acc = acc * 10 + r.len()
    acc

fn field_alias_rec_push(h: H, other: H) -> i64:
    var acc = 0
    for p in h.ps:
        other.ps[0].data.push(5)
        acc = acc + p.data.len()
    acc

fn third_poke_rec_push(h: H, third: Third) -> i64:
    var acc = 0
    for p in h.ps:
        third.poke()
        acc = acc + p.data.len()
    acc

fn read_only_rows() -> i64:
    var rows = [[1], [2]]
    var acc = 0
    for r in rows:
        acc = acc + r.len()
    acc

fn outer_replace_only() -> i64:
    var rows = [[1], [2]]
    var acc = 0
    for r in rows:
        acc = acc + r.len()
        rows[1] = [9, 8]
    acc

fn outer_push_only() -> i64:
    var rows = [[1], [2]]
    var acc = 0
    for r in rows:
        acc = acc + r.len()
        rows.push([9])
    acc

fn scalar_field_only() -> i64:
    var ps = [P(n: 1, data: [1])]
    var acc = 0
    for p in ps:
        ps[0].n = 9
        acc = acc + p.n
    acc

fn tuple_elem_inner_push() -> i64:
    var pairs: [(i64, [i64])] = [(10, [1]), (20, [2])]
    var acc = 0
    for pr in pairs:
        pairs[1].1.push(5)
        acc = acc * 10 + pr.1.len()
    acc

fn slot_accessor_last_push() -> i64:
    var rows = [[1], [2]]
    var acc = 0
    for r in rows:
        rows.last().push(5)
        acc = acc * 10 + r.len()
    acc

fn slot_accessor_first_unwrap_push() -> i64:
    var rows = [[1], [2]]
    var acc = 0
    for r in rows:
        rows.first().unwrap().push(5)
        acc = acc * 10 + r.len()
    acc

fn target_side_inner_pop(out: [i64]) -> i64:
    var rows = [[1, 0], [2, 1]]
    var acc = 0
    for r in rows:
        out[rows[1].pop()] = 42
        acc = acc * 10 + r.len()
    acc
"#;
    let mut parser = Parser::new(src);
    let ast = parser.parse().expect("parse failed");
    let mut hir_lowerer = hir::Lowerer::new();
    hir_lowerer.set_strict_mode(false);
    let hir_module = hir_lowerer.lower_module(&ast).expect("hir lower failed");
    let jit_mir = lower_to_mir_jit(&hir_module).expect("jit mir failed");
    let native_mir = crate::mir::lower::lower_to_mir_full_with_file_and_word_lane(
        &hir_module,
        crate::mir::ContractMode::All,
        None,
        false,
        None,
        true,
        false,
    )
    .expect("hosted native mir failed");

    let count_call = |mir: &MirModule, func_name: &str, callee: &str| -> usize {
        let f = mir.functions.iter().find(|f| f.name == func_name).unwrap();
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
            .count()
    };
    let count_deep_helper = |mir: &MirModule, func_name: &str| -> usize {
        let f = mir.functions.iter().find(|f| f.name == func_name).unwrap();
        f.blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name().contains("__spl_copy_container_ty_")))
            .count()
    };

    for (lane, mir) in [("jit", &jit_mir), ("hosted_native", &native_mir)] {
        for name in [
            "row_push",
            "row_index_assign",
            "rec_list_push",
            "field_alias_row_push",
            "field_alias_rec_push",
            "third_poke_rec_push",
            "tuple_elem_inner_push",
            "slot_accessor_last_push",
            "slot_accessor_first_unwrap_push",
            "target_side_inner_pop",
        ] {
            assert_eq!(count_deep_helper(mir, name), 1, "{lane} {name} must deep-snapshot");
            assert_eq!(count_call(mir, name, "rt_array_free"), 1, "{lane} {name} must release outer snapshot");
        }
        assert_eq!(count_deep_helper(mir, "read_only_rows"), 0, "{lane} read_only_rows no deep copy");
        assert_eq!(count_call(mir, "read_only_rows", "rt_array_copy"), 0, "{lane} read_only_rows no shallow copy");

        assert_eq!(count_deep_helper(mir, "outer_replace_only"), 0, "{lane} outer_replace_only no deep copy");
        assert_eq!(count_call(mir, "outer_replace_only", "rt_array_copy"), 1, "{lane} outer_replace_only shallow copy");

        assert_eq!(count_deep_helper(mir, "outer_push_only"), 0, "{lane} outer_push_only no deep copy");
        assert_eq!(count_call(mir, "outer_push_only", "rt_array_copy"), 1, "{lane} outer_push_only shallow copy");

        assert_eq!(count_deep_helper(mir, "scalar_field_only"), 0, "{lane} scalar_field_only no deep copy");
        assert_eq!(count_call(mir, "scalar_field_only", "rt_array_copy"), 1, "{lane} scalar_field_only shallow copy");
    }
}
