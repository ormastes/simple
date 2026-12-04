//! A local bound to a FRESH array of value structs is freed when it dies:
//! the array buffer through `rt_array_free`, and (when every element is
//! provably owned by the array) each element's outer block through a guarded
//! `rt_free` in a per-element loop (`rt_array_get`).
//!
//! Fresh array = an array literal, or a direct call to a function whose every
//! result leaf is an array literal of owned elements
//! (`returned_struct_free::compute_fresh_array_returns`).
//!
//! Owned element = a struct literal of the element type, a fresh-struct call,
//! or a value struct read from a named place (the literal snapshots those,
//! `lower_array_expr`; #14249). An array of classes frees its buffer only.
//!
//! Negatives: the local returned, stored (field / global / collection),
//! captured, indexed to a bare element, or used by any other method keeps the
//! array; a callee that builds its result by `push` or returns a field is not
//! fresh.
//!
//! Counts are `rt_array_free` (buffer) calls and element-release loops (each owns
//! one synthetic `__array_release_index` local) in the named function.
//!
//! Bug: doc/08_tracking/bug/native_array_drop_never_frees_2026-12-05.md

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::mir::MirInst;

const SOURCE: &str = r#"
struct Memo:
    length: i64

class Node:
    v: i64

struct Holder:
    items: [Memo]

var KEEP: [Memo] = []
var KEEP_ALL: [[Memo]] = []

fn make(n: i64) -> Memo:
    Memo(length: n)

# ---- fresh-array callees ---------------------------------------------------------

fn pairc(x: Memo) -> [Memo]:
    [x, x]

fn lit2(a: i64) -> [Memo]:
    [Memo(length: a), Memo(length: a + 1)]

fn via_calls(a: i64) -> [Memo]:
    [make(a), make(a + 1)]

fn branchy(a: i64) -> [Memo]:
    if a > 0:
        return [Memo(length: a)]
    [Memo(length: 0), Memo(length: 1)]

# ---- NOT fresh callees -------------------------------------------------------------

fn field_alias(h: Holder) -> [Memo]:
    h.items

fn push_built(x: Memo) -> [Memo]:
    var r = [x]
    r.push(x)
    r

fn global_alias() -> [Memo]:
    KEEP

# ---- positive callers ----------------------------------------------------------------

fn drop_len(m: Memo) -> i64:
    val r = pairc(m)
    r.len()

fn drop_index_read(m: Memo) -> i64:
    val r = pairc(m)
    r[1].length + r[0].length

fn drop_lit2(n: i64) -> i64:
    val r = lit2(n)
    r.len()

fn drop_via_calls(n: i64) -> i64:
    val r = via_calls(n)
    r[0].length

fn drop_branchy(n: i64) -> i64:
    val r = branchy(n)
    r.len()

fn drop_discarded(m: Memo) -> i64:
    pairc(m)
    0

fn drop_early(m: Memo, n: i64) -> i64:
    val r = pairc(m)
    if n < 0:
        return 0
    r.len()

fn drop_in_loop(m: Memo, n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        val r = pairc(m)
        acc = acc + r[1].length
        i = i + 1
    acc

fn lit_struct_local(n: i64) -> i64:
    val r = [Memo(length: n), Memo(length: n + 1)]
    r.len()

fn lit_place_local(m: Memo) -> i64:
    val r = [m, m]
    r[0].length

# ---- arrays of classes: buffer only ----------------------------------------------------

fn class_lit() -> i64:
    val r = [Node(v: 1), Node(v: 2)]
    r.len()

# ---- negative callers ------------------------------------------------------------------

fn keep_returned(m: Memo) -> [Memo]:
    val r = pairc(m)
    r

fn keep_in_field(m: Memo) -> i64:
    val r = pairc(m)
    val h = Holder(items: r)
    h.items.len()

fn keep_in_global(m: Memo) -> i64:
    val r = pairc(m)
    KEEP = r
    KEEP.len()

fn keep_pushed(m: Memo) -> i64:
    val r = pairc(m)
    KEEP_ALL.push(r)
    KEEP_ALL.len()

fn keep_bare_element(m: Memo) -> i64:
    val r = pairc(m)
    val e = r[0]
    e.length

fn keep_captured(m: Memo) -> i64:
    val r = pairc(m)
    val f = \: r.len()
    f()

fn keep_other_method(m: Memo) -> i64:
    val r = pairc(m)
    r.first().length

fn keep_reassigned(m: Memo) -> i64:
    var r = pairc(m)
    r = pairc(m)
    r.len()

fn keep_alias(m: Memo) -> i64:
    val r = pairc(m)
    val s = r
    s.len()

fn keep_not_fresh_field(h: Holder) -> i64:
    val r = field_alias(h)
    r.len()

fn keep_not_fresh_push_built(m: Memo) -> i64:
    val r = push_built(m)
    r.len()

fn keep_not_fresh_global() -> i64:
    val r = global_alias()
    r.len()

fn keep_lit_local_returned(n: i64) -> [Memo]:
    val r = [Memo(length: n)]
    r

fn keep_lit_pushed(n: i64) -> i64:
    val r = [Memo(length: n)]
    KEEP_ALL.push(r)
    n
"#;

fn counts_in(func_name: &str) -> (usize, usize) {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    let calls = |name: &str| {
        funcs
            .iter()
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == name))
            .count()
    };
    let loops = funcs
        .iter()
        .flat_map(|f| f.locals.iter())
        .filter(|l| l.name == "__array_release_index")
        .count();
    (calls("rt_array_free"), loops)
}

// ---- POSITIVE ------------------------------------------------------------------------

#[test]
fn fresh_array_call_result_is_freed_with_its_elements() {
    for name in [
        "drop_len",
        "drop_index_read",
        "drop_lit2",
        "drop_via_calls",
        "drop_branchy",
        "drop_discarded",
    ] {
        assert_eq!(counts_in(name), (1, 1), "{name}");
    }
}

#[test]
fn fresh_array_is_freed_on_every_exit_and_each_iteration() {
    // `return 0` edge + fall-through
    assert_eq!(counts_in("drop_early"), (2, 2));
    // released at the loop body's list end: one site, run every iteration
    assert_eq!(counts_in("drop_in_loop"), (1, 1));
}

#[test]
fn fresh_array_literal_local_is_freed_with_owned_elements() {
    assert_eq!(counts_in("lit_struct_local"), (1, 1));
    // place elements are snapshotted by the literal, so they are owned
    assert_eq!(counts_in("lit_place_local"), (1, 1));
}

#[test]
fn array_of_classes_frees_its_buffer_only() {
    assert_eq!(counts_in("class_lit"), (1, 0));
}

// ---- NEGATIVE ------------------------------------------------------------------------

#[test]
fn array_that_escapes_is_kept() {
    for name in [
        "keep_returned",
        "keep_in_field",
        "keep_in_global",
        "keep_pushed",
        "keep_bare_element",
        "keep_captured",
        "keep_other_method",
        "keep_reassigned",
        "keep_alias",
        "keep_lit_local_returned",
        "keep_lit_pushed",
    ] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
}

#[test]
fn result_of_a_callee_that_is_not_fresh_is_kept() {
    for name in ["keep_not_fresh_field", "keep_not_fresh_push_built", "keep_not_fresh_global"] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
}

#[test]
fn callee_bodies_free_nothing_for_the_array_they_return() {
    for name in ["pairc", "lit2", "via_calls", "branchy", "push_built", "field_alias"] {
        let (array_free, _) = counts_in(name);
        assert_eq!(array_free, 0, "{name}");
    }
}
