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
//! or a value struct place the SAME literal repeats (`[x, x]`: the literal
//! snapshots those, `lower_array_expr`; #14249). A place mentioned once is stored
//! as-is and is NOT owned. An array of classes frees its buffer only.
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

struct Inner:
    v: i64

struct Outer:
    length: i64
    inner: Inner

struct Holder:
    items: [Memo]

var KEEP: [Memo] = []
var KEEP_ALL: [[Memo]] = []
var KEEP_INNER: [Inner] = []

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

# ---- break / continue edges and `for` over the array ----------------------------------

fn brk_edge(m: Memo, n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        val r = pairc(m)
        if i > 3:
            break
        acc = acc + r[1].length
        i = i + 1
    acc

fn cont_edge(m: Memo, n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        val r = pairc(m)
        i = i + 1
        if i < 3:
            continue
        acc = acc + r[0].length
    acc

fn brk_inner_loop_only(m: Memo, n: i64) -> i64:
    val r = pairc(m)
    var j = 0
    while j < n:
        j = j + 1
        if j == 2:
            break
    r.len() + j

fn brk_before_let(m: Memo, n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        if i > 5:
            break
        val r = pairc(m)
        acc = acc + r.len()
        i = i + 1
    acc

fn brk_array_outside_loop(m: Memo, n: i64) -> i64:
    val r = pairc(m)
    var i = 0
    while i < n:
        if i > 3:
            break
        i = i + 1
    r.len() + i

fn brk_lit_edge(n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        val r = [Memo(length: i), Memo(length: 2)]
        if i > 3:
            continue
        acc = acc + r[0].length
        i = i + 1
    acc

fn for_over_fresh(m: Memo) -> i64:
    val r = pairc(m)
    var s = 0
    for e in r:
        s = s + e.length
    s

fn for_with_break(m: Memo) -> i64:
    val r = pairc(m)
    var s = 0
    for e in r:
        if e.length > 100:
            break
        s = s + e.length
    s

fn for_with_return(m: Memo) -> i64:
    val r = pairc(m)
    var s = 0
    for e in r:
        if e.length > 1:
            return 7
        s = s + e.length
    s

fn keep_for_pushed(m: Memo) -> i64:
    val r = pairc(m)
    for e in r:
        KEEP.push(e)
    KEEP.len()

fn keep_for_bound(m: Memo) -> i64:
    val r = pairc(m)
    var t = 0
    for e in r:
        val c = e
        t = t + c.length
    t

fn keep_for_passed(m: Memo) -> i64:
    val r = pairc(m)
    var t = 0
    for e in r:
        t = t + make(e.length).length + pass_through(e).length
    t

fn keep_for_returned(m: Memo) -> Memo:
    val r = pairc(m)
    for e in r:
        return e
    m

fn keep_for_captured(m: Memo) -> i64:
    val r = pairc(m)
    var t = 0
    for e in r:
        val f = \: e.length
        t = t + f()
    t

fn pass_through(x: Memo) -> Memo:
    x

# ---- inner value-struct blocks of an element -------------------------------------------

fn make_outer(n: i64) -> Outer:
    Outer(length: n, inner: Inner(v: n))

fn inner_lit(n: i64) -> i64:
    val r = [Outer(length: n, inner: Inner(v: 1)), Outer(length: 2, inner: Inner(v: 3))]
    r[0].inner.v + r[1].length

fn inner_via_fresh_call(n: i64) -> i64:
    val r = [make_outer(n), make_outer(n + 1)]
    r[0].inner.v

fn inner_for_scalar(n: i64) -> i64:
    val r = [Outer(length: n, inner: Inner(v: 1)), Outer(length: 2, inner: Inner(v: 3))]
    var s = 0
    for e in r:
        s = s + e.inner.v
    s

fn inner_one_element_lacks_it(n: i64, i: Inner) -> i64:
    val r = [Outer(length: n, inner: Inner(v: 1)), Outer(length: 2, inner: i)]
    r[0].inner.v

fn inner_place_element(o: Outer) -> i64:
    val r = [o, o]
    r[0].inner.v

fn single_field_place(o: Outer) -> i64:
    val r = [o.inner]
    r.len()

fn dup_field_place(o: Outer) -> i64:
    val r = [o.inner, o.inner]
    r.len()

fn single_local_place(m: Memo) -> i64:
    val r = [m]
    r.len()

fn mixed_place_and_literal(m: Memo) -> i64:
    val r = [m, Memo(length: 1)]
    r.len()

fn one_field_callee(o: Outer) -> [Inner]:
    [o.inner]

fn drop_one_field_callee(o: Outer) -> i64:
    val r = one_field_callee(o)
    r.len()

fn wrap(x: Memo) -> [Memo]:
    [x]

fn drop_wrap(m: Memo) -> i64:
    val r = wrap(m)
    r.len()

fn wrap_used_after(x: Memo) -> [Memo]:
    val r = [x]
    r.push(x)
    r

fn wrap_used_in_body(x: Memo) -> [Memo]:
    if x.length > 0:
        return [x]
    [x]

fn drop_wrap_used_after(m: Memo) -> i64:
    val r = wrap_used_after(m)
    r.len()

fn wrap_mut(mut x: Memo) -> [Memo]:
    [x]

fn drop_wrap_mut(m: Memo) -> i64:
    var c = m
    val r = wrap_mut(c)
    r.len()

fn keep_inner_read_out(n: i64) -> i64:
    val r = [Outer(length: n, inner: Inner(v: 1))]
    val q = r[0].inner
    q.v

fn keep_inner_stored(n: i64) -> i64:
    val r = [Outer(length: n, inner: Inner(v: 1))]
    KEEP_INNER.push(r[0].inner)
    n

# ---- primitive element arrays: buffer only ---------------------------------------------

var KEEP_INTS: [[i64]] = []

fn sum_ints(a: [i64]) -> i64:
    a.len()

fn fresh_ints(n: i64) -> [i64]:
    [n, n + 1]

fn prim_ints(n: i64) -> i64:
    val r = [n, n + 1, n + 2]
    r[0] + r.len()

fn prim_floats(x: f64) -> f64:
    val r = [x, x * 2.0]
    r[1]

fn prim_bools(b: bool) -> bool:
    val r = [b, true]
    r[0]

fn prim_for(n: i64) -> i64:
    val r = [n, n]
    var s = 0
    for x in r:
        s = s + x
    s

fn prim_call(n: i64) -> i64:
    val r = fresh_ints(n)
    r.len()

fn prim_discarded(n: i64) -> i64:
    fresh_ints(n)
    0

fn prim_returned(n: i64) -> [i64]:
    val r = [n, n]
    r

fn prim_stored(n: i64) -> i64:
    val r = [n, n]
    KEEP_INTS.push(r)
    n

fn prim_passed(n: i64) -> i64:
    val r = [n, n]
    sum_ints(r)

fn prim_captured(n: i64) -> i64:
    val r = [n, n]
    val f = \: r.len()
    f()

fn prim_pushed(n: i64) -> i64:
    val r = [n, n]
    r.push(3)
    r.len()

fn prim_for_stored(n: i64) -> i64:
    val r = [n, n]
    var s = 0
    for x in r:
        KEEP_INTS.push(r)
        s = s + x
    s

# ---- arrays built by push -----------------------------------------------------------------

fn count_memos(a: [Memo]) -> i64:
    a.len()

fn push_local(n: i64) -> i64:
    var r: [Memo] = []
    r.push(Memo(length: n))
    r.push(make(n))
    r[0].length + r.len()

fn push_loop(n: i64) -> i64:
    var r: [Memo] = []
    var i = 0
    while i < n:
        r.push(make(i))
        i = i + 1
    r.len()

fn push_place_arg(m: Memo) -> i64:
    var r: [Memo] = []
    r.push(m)
    r.len()

fn push_dup_place_arg(m: Memo) -> i64:
    var r: [Memo] = []
    r.push(m)
    r.push(m)
    r.len()

fn push_mixed_arg(m: Memo, n: i64) -> i64:
    var r: [Memo] = []
    r.push(Memo(length: n))
    r.push(m)
    r.len()

fn build_pushed(n: i64) -> [Memo]:
    var r: [Memo] = []
    var i = 0
    while i < n:
        r.push(make(i))
        i = i + 1
    r

fn drop_build_pushed(n: i64) -> i64:
    val r = build_pushed(n)
    r.len()

fn build_pushed_place(m: Memo) -> [Memo]:
    var r: [Memo] = []
    r.push(m)
    r

fn drop_build_pushed_place(m: Memo) -> i64:
    val r = build_pushed_place(m)
    r.len()

fn push_returned(n: i64) -> [Memo]:
    var r: [Memo] = []
    r.push(make(n))
    r

fn push_stored(n: i64) -> i64:
    var r: [Memo] = []
    r.push(make(n))
    KEEP_ALL.push(r)
    n

fn push_captured(n: i64) -> i64:
    var r: [Memo] = []
    r.push(make(n))
    val f = \: r.len()
    f()

fn push_passed(n: i64) -> i64:
    var r: [Memo] = []
    r.push(make(n))
    count_memos(r)

fn push_self_arg(n: i64) -> i64:
    var r: [Memo] = []
    r.push(make(n))
    r.push(r[0])
    r.len()

fn push_bare_element(n: i64) -> i64:
    var r: [Memo] = []
    r.push(make(n))
    val e = r[0]
    e.length

fn push_reassigned(n: i64) -> i64:
    var r: [Memo] = []
    r.push(make(n))
    r = [make(n)]
    r.len()

fn push_to_field(mut h: Holder, n: i64) -> i64:
    var r: [Memo] = []
    r.push(make(n))
    h.items = r
    n

fn inf_local(n: i64) -> i64:
    var r = []
    r.push(Memo(length: n))
    r.push(make(n))
    r[0].length + r.len()

fn inf_loop(n: i64) -> i64:
    var r = []
    var i = 0
    while i < n:
        r.push(make(i))
        i = i + 1
    r.len()

fn inf_place_arg(m: Memo) -> i64:
    var r = []
    r.push(m)
    r.len()

fn inf_mixed_arg(m: Memo, n: i64) -> i64:
    var r = []
    r.push(Memo(length: n))
    r.push(m)
    r.len()

fn inf_mixed_types(n: i64) -> i64:
    var r = []
    r.push(make(n))
    r.push(n)
    r.len()

fn build_inf(n: i64) -> [Memo]:
    var r = []
    var i = 0
    while i < n:
        r.push(make(i))
        i = i + 1
    r

fn drop_build_inf(n: i64) -> i64:
    val r = build_inf(n)
    r.len()

fn build_inf_place(m: Memo) -> [Memo]:
    var r = []
    r.push(m)
    r

fn drop_build_inf_place(m: Memo) -> i64:
    val r = build_inf_place(m)
    r.len()

fn inf_returned(n: i64) -> [Memo]:
    var r = []
    r.push(make(n))
    r

fn inf_stored(n: i64) -> i64:
    var r = []
    r.push(make(n))
    KEEP_ALL.push(r)
    n

fn inf_captured(n: i64) -> i64:
    var r = []
    r.push(make(n))
    val f = \: r.len()
    f()

fn inf_passed(n: i64) -> i64:
    var r = []
    r.push(make(n))
    count_memos(r)

fn inf_to_field(mut h: Holder, n: i64) -> i64:
    var r = []
    r.push(make(n))
    h.items = r
    n

# ---- primitive arrays built by push --------------------------------------------------------

fn pp_ints(n: i64) -> i64:
    var r: [i64] = []
    var i = 0
    while i < n:
        r.push(i)
        i = i + 1
    r.len() + r[0]

fn pp_floats(n: i64) -> f64:
    var r: [f64] = []
    var i = 0
    while i < n:
        r.push(1.5)
        i = i + 1
    r[0]

fn pp_bools(n: i64) -> i64:
    var r: [bool] = []
    r.push(true)
    r.push(n > 0)
    r.len()

fn pp_build_ints(n: i64) -> [i64]:
    var r: [i64] = []
    r.push(n)
    r.push(n + 1)
    r

fn pp_build_floats() -> [f64]:
    var r: [f64] = []
    r.push(1.0)
    r

fn drop_pp_build_ints(n: i64) -> i64:
    val r = pp_build_ints(n)
    r.len()

fn drop_pp_build_floats() -> i64:
    val r = pp_build_floats()
    r.len()

fn pp_returned(n: i64) -> [i64]:
    var r: [i64] = []
    r.push(n)
    r

fn pp_stored(n: i64) -> i64:
    var r: [i64] = []
    r.push(n)
    KEEP_INTS.push(r)
    n

fn pp_passed(n: i64) -> i64:
    var r: [i64] = []
    r.push(n)
    sum_ints(r)

fn pp_captured(n: i64) -> i64:
    var r: [i64] = []
    r.push(n)
    val f = \: r.len()
    f()

fn pp_reassigned(n: i64) -> i64:
    var r: [i64] = []
    r.push(n)
    r = [n]
    r.len()

fn pp_self_push(n: i64) -> i64:
    var r: [i64] = []
    r.push(n)
    r.push(r[0])
    r.len()

fn pp_build_stored(n: i64) -> i64:
    val r = pp_build_ints(n)
    KEEP_INTS.push(r)
    n

fn pp_build_returned_alias(n: i64) -> [i64]:
    var r: [i64] = []
    r.push(n)
    KEEP_INTS.push(r)
    r
"#;

fn counts_in(func_name: &str) -> (usize, usize) {
    let (array_free, loops, _) = counts3_in(func_name);
    (array_free, loops)
}

/// (`rt_array_free` calls, element-release loops, `rt_free` calls).
fn counts3_in(func_name: &str) -> (usize, usize, usize) {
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
    (calls("rt_array_free"), loops, calls("rt_free"))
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
    // repeated place elements are snapshotted by the literal, so they are owned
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

// ---- break / continue edges and `for` over the array -----------------------------------

#[test]
fn fresh_array_is_freed_on_break_and_continue_edges() {
    // break/continue leaving the array's own scope: edge + list end
    assert_eq!(counts_in("brk_edge"), (2, 2));
    assert_eq!(counts_in("cont_edge"), (2, 2));
    assert_eq!(counts_in("brk_lit_edge"), (2, 2));
}

#[test]
fn break_that_does_not_leave_the_arrays_scope_adds_no_release() {
    // the break targets a loop nested inside, or outside, the array's scope
    assert_eq!(counts_in("brk_inner_loop_only"), (1, 1));
    assert_eq!(counts_in("brk_array_outside_loop"), (1, 1));
    // the break precedes the `Let`: nothing to free on that edge
    assert_eq!(counts_in("brk_before_let"), (1, 1));
}

#[test]
fn for_over_fresh_array_frees_after_the_loop() {
    assert_eq!(counts_in("for_over_fresh"), (1, 1));
    // `break` of the `for` itself stays inside the array's scope
    assert_eq!(counts_in("for_with_break"), (1, 1));
    // `return` in the body: edge + fall-through
    assert_eq!(counts_in("for_with_return"), (2, 2));
}

#[test]
fn for_over_array_whose_loop_variable_escapes_keeps_the_array() {
    for name in [
        "keep_for_pushed",
        "keep_for_bound",
        "keep_for_passed",
        "keep_for_returned",
        "keep_for_captured",
    ] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
}

// ---- inner value-struct blocks of an element -------------------------------------------

#[test]
fn inner_blocks_are_freed_when_every_element_owns_them() {
    // outer block + one inner block per element (the loop frees both)
    assert_eq!(counts3_in("inner_lit"), (1, 1, 2));
    assert_eq!(counts3_in("inner_via_fresh_call"), (1, 1, 2));
    assert_eq!(counts3_in("inner_for_scalar"), (1, 1, 2));
}

#[test]
fn inner_blocks_stay_when_ownership_is_not_proven() {
    // one element's inner is a parameter, a place element is a snapshot: outer only
    assert_eq!(counts3_in("inner_one_element_lacks_it"), (1, 1, 1));
    assert_eq!(counts3_in("inner_place_element"), (1, 1, 1));
}

/// A place mentioned ONCE is stored as-is (it aliases the original), so the array
/// does not own it: a release frees the buffer only, never the element.
/// Bug: doc/08_tracking/bug/stage2_segv_array_literal_snapshot_transient_promote_2026-12-05.md
#[test]
fn single_mention_place_element_is_never_freed_by_the_array() {
    for name in ["single_field_place", "single_local_place", "mixed_place_and_literal"] {
        // buffer freed, no per-element release loop (the only element free);
        // `rt_free` here is the by-value parameter's entry copy, not an element
        let (array_free, loops, _) = counts3_in(name);
        assert_eq!((array_free, loops), (1, 0), "{name}");
    }
    // a callee returning `[o.inner]` is not a fresh array: nothing to free
    assert_eq!(counts_in("drop_one_field_callee"), (0, 0));
}

/// A place the literal REPEATS is a real duplicate: snapshotted, so owned.
#[test]
fn repeated_field_place_element_is_snapshotted_and_owned() {
    assert_eq!(counts_in("dup_field_place"), (1, 1));
}

#[test]
fn inner_block_read_out_keeps_the_array() {
    assert_eq!(counts3_in("keep_inner_read_out"), (0, 0, 0));
    assert_eq!(counts3_in("keep_inner_stored"), (0, 0, 0));
}

// ---- moved by-value param element (array_literal_param_moves) ------------------------

#[test]
fn moved_param_element_makes_the_callee_fresh() {
    // `[x]`: the last (only) mention MOVES the private entry copy into the array
    assert_eq!(counts_in("drop_wrap"), (1, 1));
}

#[test]
fn param_that_is_not_moved_keeps_the_callee_not_fresh() {
    // param also used after / outside the literal, and a `mut` param aliasing the caller
    for name in ["drop_wrap_used_after", "drop_wrap_mut"] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
}

// ---- primitive element arrays ---------------------------------------------------------

#[test]
fn primitive_array_is_freed_buffer_only() {
    for name in ["prim_ints", "prim_floats", "prim_bools", "prim_for", "prim_call", "prim_discarded"] {
        assert_eq!(counts_in(name), (1, 0), "{name}");
    }
}

#[test]
fn primitive_array_that_escapes_is_kept() {
    for name in [
        "prim_returned",
        "prim_stored",
        "prim_passed",
        "prim_captured",
        "prim_pushed",
        "prim_for_stored",
    ] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
}

// ---- arrays built by push ---------------------------------------------------------------

#[test]
fn array_pushed_only_with_fresh_structs_is_freed_with_its_elements() {
    for name in ["push_local", "push_loop", "drop_build_pushed"] {
        assert_eq!(counts_in(name), (1, 1), "{name}");
    }
}

#[test]
fn pushed_place_never_makes_the_array_own_elements() {
    // a pushed place aliases (push stores the argument as-is, no snapshot): buffer only
    for name in ["push_place_arg", "push_dup_place_arg", "push_mixed_arg"] {
        assert_eq!(counts_in(name), (1, 0), "{name}");
    }
    // a callee that pushes a place is not a fresh-array callee
    assert_eq!(counts_in("drop_build_pushed_place"), (0, 0));
}

#[test]
fn pushed_array_that_escapes_is_kept() {
    for name in [
        "push_returned",
        "push_stored",
        "push_captured",
        "push_passed",
        "push_self_arg",
        "push_bare_element",
        "push_reassigned",
        "push_to_field",
    ] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
}

#[test]
fn pushing_callee_frees_nothing_for_the_array_it_returns() {
    assert_eq!(counts3_in("build_pushed").0, 0);
}

// ---- arrays built by push with an INFERRED element type (`var r = []`) -------------------

#[test]
fn inferred_pushed_array_is_freed_when_every_push_is_owned() {
    for name in ["inf_local", "inf_loop", "drop_build_inf"] {
        assert_eq!(counts_in(name), (1, 1), "{name}");
    }
}

#[test]
fn inferred_pushed_place_or_mixed_types_free_the_buffer_at_most() {
    for name in ["inf_place_arg", "inf_mixed_arg"] {
        assert_eq!(counts_in(name), (1, 0), "{name}");
    }
    assert_eq!(counts_in("drop_build_inf_place"), (0, 0));
    assert_eq!(counts_in("inf_mixed_types").1, 0);
}

#[test]
fn inferred_pushed_array_that_escapes_is_kept() {
    for name in ["inf_returned", "inf_stored", "inf_captured", "inf_passed", "inf_to_field"] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
    assert_eq!(counts3_in("build_inf").0, 0);
}

// ---- primitive arrays built by push --------------------------------------------------------

#[test]
fn primitive_array_built_by_push_is_freed_buffer_only() {
    for name in ["pp_ints", "pp_floats", "pp_bools"] {
        assert_eq!(counts_in(name), (1, 0), "{name}");
    }
}

#[test]
fn pushing_primitive_callee_is_fresh_and_its_callers_free_the_buffer() {
    for name in ["drop_pp_build_ints", "drop_pp_build_floats"] {
        assert_eq!(counts_in(name), (1, 0), "{name}");
    }
    // the callee frees nothing for the array it returns
    assert_eq!(counts3_in("pp_build_ints").0, 0);
    assert_eq!(counts3_in("pp_build_floats").0, 0);
}

#[test]
fn pushed_primitive_array_that_escapes_is_kept() {
    for name in [
        "pp_returned",
        "pp_stored",
        "pp_passed",
        "pp_captured",
        "pp_reassigned",
        "pp_self_push",
        "pp_build_stored",
        "pp_build_returned_alias",
    ] {
        assert_eq!(counts_in(name), (0, 0), "{name}");
    }
}
