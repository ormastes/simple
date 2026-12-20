//! Two-level inner free for fresh returned structs.
//!
//! `returned_struct_nested_free.rs` pins the one-level inner free: the
//! inline `Inner(..)` block of a fresh `Memo` is freed with it. A field that
//! is itself a struct with a struct field (`Top.mid.leaf`) leaked its
//! innermost block (one block per call for a dropped `make_top`, two for
//! `relay_top(make_top(i))`). The inner-free plan is now a tree
//! (`returned_struct_free::InnerFree`): every level of inline literal, and
//! every level the entry copy deep-copies, is freed children first.
//!
//! Negatives: a leaf that is read out (bound and stashed, returned through
//! its parent), stashed by a relay, or that comes from a parameter, a global
//! or a shared local is never freed; the count stays at the levels above it.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Two-level inner free" section).

mod common;

use common::{lower_to_mir, parse_and_lower};

const SOURCE: &str = r#"
struct Leaf:
    v: i64

struct Mid:
    leaf: Leaf
    k: i64

struct Top:
    mid: Mid
    n: i64

val G_LEAF = Leaf(v: 7)

var STASH_LEAF: [Leaf] = []

var STASH_MID: [Mid] = []

fn helper(x: i64) -> i64:
    x

fn make_top(n: i64) -> Top:
    Top(mid: Mid(leaf: Leaf(v: n), k: n), n: n)

fn make_top_ok(n: i64) -> Result<Top, i64>:
    if n < 0:
        return Err(-1)
    Ok(Top(mid: Mid(leaf: Leaf(v: n), k: n), n: n))

fn relay_top(t: Top) -> Top:
    t

fn relay_top_leak(t: Top) -> Top:
    STASH_LEAF.push(t.mid.leaf)
    t

fn make_top_param_leaf(l: Leaf) -> Top:
    Top(mid: Mid(leaf: l, k: 1), n: 1)

fn make_top_global_leaf() -> Top:
    Top(mid: Mid(leaf: G_LEAF, k: 1), n: 1)

fn make_top_shared_leaf(n: i64) -> Top:
    val l = Leaf(v: n)
    STASH_LEAF.push(l)
    Top(mid: Mid(leaf: l, k: n), n: n)

fn sum_top(t: Top) -> i64:
    t.n + t.mid.leaf.v + helper(1)

fn drop_make() -> i64:
    make_top(1)
    0

fn read_deep() -> i64:
    val r = make_top(2)
    r.mid.leaf.v + r.n

fn drop_relay_fresh() -> i64:
    relay_top(make_top(3))
    0

fn arg_temp() -> i64:
    sum_top(make_top(4))

fn drop_ok() -> i64:
    make_top_ok(5)
    0

fn leaf_stashed() -> i64:
    val r = make_top(6)
    val k = r.mid.leaf
    STASH_LEAF.push(k)
    0

fn mid_returned() -> Mid:
    val r = make_top(7)
    r.mid

fn mid_passed() -> i64:
    val r = make_top(8)
    STASH_MID.push(r.mid)
    0

fn drop_relay_leak_fresh() -> i64:
    relay_top_leak(make_top(9))
    0

fn drop_param_leaf(l: Leaf) -> i64:
    make_top_param_leaf(l)
    0

fn drop_global_leaf() -> i64:
    make_top_global_leaf()
    0

fn drop_shared_leaf() -> i64:
    make_top_shared_leaf(10)
    0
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

// ---- POSITIVE: outer + mid + leaf ------------------------------------------

#[test]
fn dropped_two_level_literal_frees_every_level() {
    assert_eq!(frees_in("drop_make"), 3);
}

#[test]
fn scalar_read_two_level_literal_frees_every_level() {
    assert_eq!(frees_in("read_deep"), 3);
}

#[test]
fn relay_of_fresh_frees_every_level_of_result_and_temp() {
    // relay result (outer, mid, leaf: the entry copy is deep at every level)
    // + the `make_top` temporary relay copied (outer, mid, leaf).
    assert_eq!(frees_in("drop_relay_fresh"), 6);
}

#[test]
fn arg_temp_frees_every_level() {
    assert_eq!(frees_in("arg_temp"), 3);
}

#[test]
fn wrapped_payload_frees_every_level() {
    assert_eq!(frees_in("drop_ok"), 3);
}

// ---- NEGATIVE: a level that is read out or shared is kept ------------------

#[test]
fn leaf_read_out_not_freed() {
    // outer only: `r.mid.leaf` is not a scalar chain.
    assert_eq!(frees_in("leaf_stashed"), 1);
    assert_eq!(frees_in("mid_returned"), 1);
    assert_eq!(frees_in("mid_passed"), 1);
}

#[test]
fn relay_that_stashes_the_leaf_keeps_it() {
    // relay result: outer only (`t.mid.leaf` read out in the relay); the
    // temporary relay copied: outer + mid + leaf (the relay's deep copy, not
    // the temporary, is what it stashed).
    assert_eq!(frees_in("drop_relay_leak_fresh"), 4);
}

#[test]
fn leaf_from_param_global_or_shared_local_not_freed() {
    // outer + the inline `Mid` literal; its `leaf` is not an inline literal.
    assert_eq!(frees_in("drop_param_leaf"), 2);
    assert_eq!(frees_in("drop_global_leaf"), 2);
    assert_eq!(frees_in("drop_shared_leaf"), 2);
}
