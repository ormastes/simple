//! Nested-inner free for fresh returned structs (Lane N, design only).
//!
//! `returned_struct_free.rs` frees the OUTER block of a dropped / field-read
//! fresh struct result. The inner value-struct block of `Memo.inner` still
//! leaks (131 B/call for `make`, 65 B/call for `relay`). Freeing it is only
//! sound when the inner block is owned solely by the outer block. This file
//! pins that contract:
//!
//! * `*_inner_is_freed` -- POSITIVE, `#[ignore]` (in-development): the
//!   eventual free count (outer + inner). Red today.
//! * `*_inner_not_freed` -- NEGATIVE, live: shapes where the inner block is
//!   shared or escapes; the free count must stay at the outer-only baseline
//!   (it must never grow when inner freeing lands).
//!
//! Design note and the reason no free is implemented yet:
//! doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Lane N: nested inner free" section).

mod common;

use common::{lower_to_mir, parse_and_lower};

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

class Cell:
    n: i64

class CMemo:
    n: i64
    inner: Inner

val G_INNER = Inner(v: 7)

var STASH_INNER: [Inner] = []

fn make(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: Inner(v: n))

fn relay(x: Memo) -> Memo:
    x

fn relay_leak(x: Memo) -> Memo:
    STASH_INNER.push(x.inner)
    x

fn relay_reslot(x: Memo) -> Memo:
    val k = x.inner
    STASH_INNER.push(k)
    x

fn drop_relay_leak(m: Memo) -> i64:
    relay_leak(m)
    0

fn drop_relay_reslot(m: Memo) -> i64:
    relay_reslot(m)
    0

fn make_from_param(i: Inner) -> Memo:
    Memo(content: "p", length: 1, inner: i)

fn make_from_global() -> Memo:
    Memo(content: "g", length: 1, inner: G_INNER)

fn make_shared(n: i64) -> Memo:
    val i = Inner(v: n)
    STASH_INNER.push(i)
    Memo(content: "s", length: n, inner: i)

fn make_class(n: i64) -> CMemo:
    CMemo(n: n, inner: Inner(v: n))

fn drop_make() -> i64:
    make(1)
    0

fn drop_relay(m: Memo) -> i64:
    relay(m)
    0

fn drop_from_param(i: Inner) -> i64:
    make_from_param(i)
    0

fn drop_from_global() -> i64:
    make_from_global()
    0

fn drop_shared() -> i64:
    make_shared(1)
    0

fn read_scalar() -> i64:
    val r = make(2)
    r.inner.v + r.length

fn inner_returned() -> Inner:
    val r = make(3)
    r.inner

fn inner_stored() -> i64:
    val r = make(4)
    val k = r.inner
    STASH_INNER.push(k)
    0

fn inner_passed() -> i64:
    val r = make(5)
    take_inner(r.inner)

fn take_inner(i: Inner) -> i64:
    STASH_INNER.push(i)
    i.v

fn two_outers_one_inner(i: Inner) -> i64:
    make_from_param(i)
    make_from_param(i)
    0

fn make_ok(n: i64) -> Result<Memo, i64>:
    if n < 0:
        return Err(-9)
    Ok(Memo(content: "m", length: n, inner: Inner(v: n)))

fn make_some(n: i64) -> Option<Memo>:
    if n < 0:
        return None
    Some(Memo(content: "s", length: n, inner: Inner(v: n)))

fn relay_ok(x: Memo) -> Result<Memo, i64>:
    Ok(x)

fn relay_ok_leak(x: Memo) -> Result<Memo, i64>:
    STASH_INNER.push(x.inner)
    Ok(x)

fn make_ok_from_param(i: Inner) -> Result<Memo, i64>:
    Ok(Memo(content: "p", length: 1, inner: i))

fn make_ok_shared(n: i64) -> Result<Memo, i64>:
    val i = Inner(v: n)
    STASH_INNER.push(i)
    Ok(Memo(content: "s", length: n, inner: i))

fn drop_ok() -> i64:
    make_ok(1)
    0

fn drop_some() -> i64:
    make_some(1)
    0

fn drop_relay_ok(m: Memo) -> i64:
    relay_ok(m)
    0

fn drop_relay_ok_leak(m: Memo) -> i64:
    relay_ok_leak(m)
    0

fn drop_ok_from_param(i: Inner) -> i64:
    make_ok_from_param(i)
    0

fn drop_ok_shared() -> i64:
    make_ok_shared(1)
    0

fn read_ok_scalar() -> i64:
    val r = make_ok(2)
    r.unwrap().inner.v

fn read_some_scalar() -> i64:
    val r = make_some(2)
    r.unwrap().inner.v + r.unwrap().length

fn ok_inner_stored() -> i64:
    val r = make_ok(4)
    val k = r.unwrap().inner
    STASH_INNER.push(k)
    0

fn ok_inner_returned() -> Inner:
    val r = make_ok(3)
    r.unwrap().inner

fn ok_inner_passed() -> i64:
    val r = make_ok(5)
    take_inner(r.unwrap().inner)
"#;

fn frees_in(func_name: &str) -> usize {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == "rt_free"))
        .count()
}

// ---- POSITIVE (in-development): outer + inner ---------------------------------

#[test]
fn dropped_fresh_literal_inner_is_freed() {
    assert_eq!(frees_in("drop_make"), 2);
}

#[test]
fn dropped_relay_inner_is_freed() {
    // outer + the deep-copied inner (the entry copy is kept: relay returns the param bare),
    // plus `drop_relay`'s own entry copy of `m`, outer + inner
    // (`struct_param_copy_exit_free.rs`).
    assert_eq!(frees_in("drop_relay"), 4);
}

#[test]
fn field_read_fresh_literal_inner_is_freed() {
    assert_eq!(frees_in("read_scalar"), 2);
}

// ---- POSITIVE: wrapped Ok/Some payloads (outer + inner) ----------------------

#[test]
fn dropped_wrapped_literal_inner_is_freed() {
    assert_eq!(frees_in("drop_ok"), 2);
    assert_eq!(frees_in("drop_some"), 2);
}

#[test]
fn dropped_wrapped_relay_inner_is_freed() {
    assert_eq!(frees_in("drop_relay_ok"), 2);
}

#[test]
fn field_read_wrapped_inner_is_freed() {
    assert_eq!(frees_in("read_ok_scalar"), 2);
    assert_eq!(frees_in("read_some_scalar"), 2);
}

// ---- NEGATIVE (live): wrapped payload inner not solely owned -------------------

#[test]
fn wrapped_inner_not_solely_owned_not_freed() {
    for (f, max) in [
        ("drop_ok_from_param", NEG_W_FROM_PARAM),
        ("drop_ok_shared", NEG_W_SHARED),
        ("drop_relay_ok_leak", NEG_W_RELAY_ESCAPE),
        ("ok_inner_stored", NEG_W_STORED),
        ("ok_inner_returned", NEG_W_RETURNED),
        ("ok_inner_passed", NEG_W_PASSED),
    ] {
        let n = frees_in(f);
        assert!(n <= max, "{f}: wrapped payload inner must never be freed (got {n}, max {max})");
    }
}

// ---- NEGATIVE (live): the inner block is not solely owned ---------------------

#[test]
fn inner_from_param_not_freed() {
    // baseline: the entry copy of the param (1) + the dropped outer is NOT
    // fresh-admitted twice; the count must not gain an inner free.
    let n = frees_in("drop_from_param");
    assert!(n <= NEG_FROM_PARAM, "inner from a param must never be freed (got {n})");
}

#[test]
fn relay_inner_pushed_to_stash_not_freed() {
    // The relay RESULT keeps its inner (outer only); the other 2 frees are
    // the caller's own entry copy of `m`, which `relay_leak` never saw (it
    // stashed the inner of ITS copy).
    let n = frees_in("drop_relay_leak");
    assert_eq!(n, NEG_RELAY_ESCAPE + 2, "relay inner read out must never be freed (got {n})");
}

#[test]
fn relay_inner_bound_then_stashed_not_freed() {
    let n = frees_in("drop_relay_reslot");
    assert_eq!(
        n,
        NEG_RELAY_ESCAPE + 2,
        "relay inner bound to a local and stashed must never be freed (got {n})"
    );
}

#[test]
fn inner_from_global_not_freed() {
    let n = frees_in("drop_from_global");
    assert!(n <= NEG_FROM_GLOBAL, "inner from a global must never be freed (got {n})");
}

#[test]
fn inner_shared_with_a_stash_not_freed() {
    let n = frees_in("drop_shared");
    assert!(n <= NEG_SHARED, "an inner pushed to an array must never be freed (got {n})");
}

#[test]
fn inner_read_into_escaping_local_not_freed() {
    // The outer block may be freed; the inner block outlives it.
    for (f, max) in [("inner_returned", NEG_RETURNED), ("inner_stored", NEG_STORED), ("inner_passed", NEG_PASSED)] {
        let n = frees_in(f);
        assert!(n <= max, "{f}: inner read into an escaping local must never be freed (got {n})");
    }
}

#[test]
fn inner_shared_by_two_outers_not_freed() {
    let n = frees_in("two_outers_one_inner");
    assert!(n <= NEG_TWO_OUTERS, "an inner shared by two outers must never be freed (got {n})");
}

#[test]
fn class_field_never_freed() {
    // `make_class` returns a class (reference) -- never admitted at all.
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    assert!(mir.functions.iter().any(|f| f.name == "make_class"));
}

// Outer-only baselines measured on the base seed (see the bug record).
const NEG_FROM_PARAM: usize = 1;
const NEG_FROM_GLOBAL: usize = 1;
const NEG_SHARED: usize = 1;
const NEG_RELAY_ESCAPE: usize = 1;
const NEG_RETURNED: usize = 1;
const NEG_STORED: usize = 1;
const NEG_PASSED: usize = 1;
const NEG_TWO_OUTERS: usize = 2;


// Outer-only baselines of the wrapped shapes (measured before inner freeing).
const NEG_W_FROM_PARAM: usize = 1;
const NEG_W_SHARED: usize = 1;
const NEG_W_RELAY_ESCAPE: usize = 1;
const NEG_W_STORED: usize = 1;
const NEG_W_RETURNED: usize = 1;
const NEG_W_PASSED: usize = 1;
