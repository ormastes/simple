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
    assert_eq!(jit_copy_free(source), (1, 2));
}

/// The reader shortcut is for a local only: a callee can change a global, or
/// a field of an object it is also given, by another route.
#[test]
fn body_that_hands_a_global_or_a_field_to_a_reader_walks_a_released_copy() {
    let reader = "fn peek(b: [i64], i: i64) -> i64:\n    b[i]\n\n";
    let with = |it: &str, body: &str| format!("{reader}{}", loop_over(it, body));
    assert_eq!(jit_copy_free(&with("g_arr", "        acc = acc + x + peek(g_arr, 0)\n")), (1, 1));
    assert_eq!(jit_copy_free(&with("h.xs", "        acc = acc + x + peek(h.xs, 0)\n")), (1, 1));
}

/// The reader shortcut needs every other argument to be a scalar: an object
/// or a closure handed along can carry a second route to the same array.
#[test]
fn body_that_hands_its_array_and_a_heap_value_to_a_reader_walks_a_released_copy() {
    let readers = "fn peek(b: [i64], i: i64) -> i64:\n    b[i]\n\nfn peek_with(b: [i64], o: Holder) -> i64:\n    b.len() + o.n\n\nfn peek_fn(b: [i64], g: fn(i64) -> i64) -> i64:\n    b.len()\n\n";
    let with = |body: &str| format!("{readers}{}", loop_over("p", body));
    assert_eq!(jit_copy_free(&with("        acc = acc + x + peek(p, 0)\n")), (0, 0));
    assert_eq!(jit_copy_free(&with("        acc = acc + x + peek_with(p, h)\n")), (1, 1));
    assert_eq!(
        jit_copy_free(&with("        val g = \\k: k + 1\n        acc = acc + x + peek_fn(p, g)\n")),
        (1, 1)
    );
}

/// Item 9: a pre-existing closure capturing the iterated array (called
/// directly or through a helper) triggers an entry snapshot.
#[test]
fn body_that_calls_a_closure_walks_a_released_copy() {
    let body = "fn f(p: [i64], h: Holder) -> i64:\n    var acc = 0\n    val g = \\: p.pop()\n    for x in p:\n        acc = acc + x\n        g()\n    acc\n";
    assert_eq!(jit_copy_free(body), (1, 1));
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
        .filter(|i| matches!(i, MirInst::Drop { ty, .. } if *ty == crate::hir::TypeId::STRING))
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
