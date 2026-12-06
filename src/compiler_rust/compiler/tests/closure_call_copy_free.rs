//! A value struct handed to a closure (`val f = \x: ...; f(b)`) is snapshotted
//! at the call site (`copy_if_value_type`, indirect-call arm). The copy is
//! freed right after the call only when it provably does not outlive it:
//!
//! * the callee is a local lambda bound once by `val`/`var` whose every other
//!   mention is the callee of a call (never reassigned, passed or captured),
//! * the lambda's parameter is only read through scalar field chains
//!   (`x.length`), never returned, stored, captured or passed, and
//! * the call result is a raw scalar.
//!
//! Anything else keeps the documented +1-block-per-call leak.
//!
//! Counts are `rt_free` calls in the named function.
//!
//! Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::mir::MirInst;

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

var STASH: [Memo] = []

fn take(g: any) -> i64:
    0

fn helper(n: i64) -> i64:
    n + 1

fn mk(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: Inner(v: n))

# ---- freed ----------------------------------------------------------------------

fn pos_scalar() -> i64:
    var b = mk(3)
    val f = \x: x.length
    f(b)

fn pos_inner_scalar() -> i64:
    var b = mk(3)
    val f = \x: x.inner.v + x.length
    f(b)

fn pos_loop(n: i64) -> i64:
    var b = mk(3)
    val f = \x: x.length
    var i = 0
    var acc = 0
    while i < n:
        acc = acc + f(b)
        i = i + 1
    acc

fn pos_returns_param_bound() -> i64:
    var b = mk(3)
    val f = \x: x
    val c = f(b)
    c.length

fn pos_returns_param_discarded() -> i64:
    var b = mk(3)
    val f = \x: x
    f(b)
    0

fn pos_returns_param_loop(n: i64) -> i64:
    var b = mk(3)
    val f = \x: x
    var i = 0
    var acc = 0
    while i < n:
        val c = f(b)
        acc = acc + c.length
        i = i + 1
    acc

fn pos_literal_arg() -> i64:
    var b = Memo(content: "m", length: 3, inner: Inner(v: 3))
    val f = \x: x.length
    val n = f(b)
    n + b.inner.v

fn pos_param_read_only(b: Memo) -> i64:
    val f = \x: x.length
    f(b)

fn pos_param_returns_param(b: Memo) -> i64:
    val f = \x: x
    val c = f(b)
    c.length

fn pos_nonscalar_result() -> i64:
    var b = mk(3)
    val f = \x: Memo(content: "m", length: x.length, inner: Inner(v: 1))
    val c = f(b)
    c.length

# ---- kept -----------------------------------------------------------------------

fn neg_param_returns_param_tail(b: Memo) -> Memo:
    val f = \x: x
    f(b)

fn neg_baseline() -> i64:
    var b = mk(3)
    b.length

fn neg_returns_param_escapes_tail() -> Memo:
    var b = mk(3)
    val f = \x: x
    val c = f(b)
    c

fn neg_returns_param_stored() -> i64:
    var b = mk(3)
    val f = \x: x
    val c = f(b)
    STASH.push(c)
    0

fn neg_returns_param_reassigned() -> i64:
    var b = mk(3)
    var f = \x: x
    f = \y: y
    val c = f(b)
    c.length

fn neg_returns_param_callee_passed() -> i64:
    var b = mk(3)
    val f = \x: x
    take(f)
    val c = f(b)
    c.length

fn neg_nonscalar_hands_out_inner() -> i64:
    var b = mk(3)
    val f = \x: Memo(content: "m", length: 1, inner: x.inner)
    val c = f(b)
    c.length

fn neg_nonscalar_reads_text() -> i64:
    var b = mk(3)
    val f = \x: Memo(content: x.content, length: 1, inner: Inner(v: 1))
    val c = f(b)
    c.length

fn neg_nonscalar_captured() -> i64:
    var b = mk(3)
    val f = \x: Memo(content: "m", length: (\: x.length)(), inner: Inner(v: 1))
    val c = f(b)
    c.length

fn neg_stores_global() -> i64:
    var b = mk(3)
    val f = \x: STASH.push(x)
    f(b)
    0

fn neg_captured() -> i64:
    var b = mk(3)
    val f = \x: (\: x.length)()
    f(b)

fn neg_reassigned() -> i64:
    var b = mk(3)
    var f = \x: x.length
    f = \y: y.length + 1
    f(b)

fn neg_callee_passed() -> i64:
    var b = mk(3)
    val f = \x: x.length
    take(f)
    f(b)

fn neg_inner_handed_out() -> i64:
    var b = mk(3)
    val f = \x: x.inner
    val i = f(b)
    i.v

fn pos_typed_param_user_call() -> i64:
    var b = mk(3)
    val f: fn(Memo) -> i64 = \x: helper(x.length)
    f(b) + b.length

fn pos_typed_param_readonly() -> i64:
    var b = mk(3)
    val f: fn(Memo) -> i64 = \x: x.length
    f(b)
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
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_free"))
        .count()
}

fn outlined_lambda_counts(parent_prefix: &str) -> (usize, usize) {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let expanded = simple_compiler::codegen::shared::expand_with_outlined(&mir);
    let prefix = format!("{parent_prefix}_outlined_");
    let outlined: Vec<_> = expanded.iter().filter(|f| f.name.starts_with(&prefix)).collect();
    assert_eq!(outlined.len(), 1, "expected 1 outlined lambda for {parent_prefix}");
    let copies = outlined[0]
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count();
    let frees = outlined[0]
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_free"))
        .count();
    (copies, frees)
}

// Each positive case counts the call-site snapshot (outer block + deep inner)
// plus `b` itself: a bare argument at a read-only position, or of an owned
// `\x: x` result, does not escape, so `b` (from `mk`, a fresh call) is
// released too (outer block only: the argument is not a scalar read).

#[test]
fn snapshot_read_only_by_a_local_lambda_is_freed_with_its_inner_block() {
    assert_eq!(frees_in("pos_scalar"), 3);
    assert_eq!(frees_in("pos_inner_scalar"), 3);
    // one free site in the loop body, executed per iteration
    assert_eq!(frees_in("pos_loop"), 3);
}

#[test]
fn snapshot_is_kept_when_the_closure_may_hold_or_hand_out_the_argument() {
    for name in [
        "neg_returns_param_escapes_tail",
        "neg_param_returns_param_tail",
        "neg_returns_param_stored",
        "neg_returns_param_reassigned",
        "neg_returns_param_callee_passed",
        "neg_nonscalar_hands_out_inner",
        "neg_nonscalar_reads_text",
        "neg_nonscalar_captured",
        "neg_stores_global",
        "neg_captured",
        "neg_reassigned",
        "neg_callee_passed",
        "neg_inner_handed_out",
    ] {
        assert_eq!(frees_in(name), 0, "{name}");
    }
}

// `\x: x`: the call result IS the snapshot, so the caller's release of the
// result (a `val` read only through scalar field chains, or a discarded call)
// frees it, with its deep-copied inner block. It is never also freed after the
// call.
#[test]
fn closure_returning_its_param_hands_the_snapshot_to_the_result_release() {
    assert_eq!(frees_in("pos_returns_param_bound"), 3);
    assert_eq!(frees_in("pos_returns_param_discarded"), 3);
    assert_eq!(frees_in("pos_returns_param_loop"), 3);
}

// A non-scalar result that cannot hold the parameter: the snapshot is freed
// after the call; the result itself is a closure-made literal and stays.
#[test]
fn snapshot_is_freed_when_the_result_is_non_scalar_but_never_holds_the_param() {
    assert_eq!(frees_in("pos_nonscalar_result"), 3);
}

// A struct-literal local handed to a read-only closure stays the caller's:
// its outer and inner blocks are released with it, besides the snapshot.
#[test]
fn literal_local_passed_to_a_read_only_closure_is_released_with_its_inner_block() {
    assert_eq!(frees_in("pos_literal_arg"), 4);
}

// A by-value parameter handed to such a closure: its entry copy is no longer
// kept by the closure argument, so the exit free releases it (with its inner
// block, the argument being exempt) besides the call-site snapshot.
#[test]
fn param_entry_copy_passed_to_an_owned_closure_call_is_freed_at_exit() {
    // 4, not 6: the lambda body is lowered inline and outlined later, so its
    // `Return` is not an exit of this frame and gets no exit free (it would
    // free through this frame's registers inside the outlined lambda).
    assert_eq!(frees_in("pos_param_read_only"), 4);
    assert_eq!(frees_in("pos_param_returns_param"), 4);
}

#[test]
fn typed_lambda_copies_and_frees_mutated_param_but_skips_readonly() {
    // pos_typed_param_user_call: outlined lambda copies `Memo` at entry and
    // frees outer + deep inner block on exit (2).
    let (copies_mut, frees_mut) = outlined_lambda_counts("pos_typed_param_user_call");
    assert!(copies_mut >= 1, "expected AggregateCopy in non-leaf typed lambda");
    assert_eq!(frees_mut, 2);
    // pos_typed_param_readonly: read-only leaf skips entry copy and exit free (0, 0).
    assert_eq!(outlined_lambda_counts("pos_typed_param_readonly"), (0, 0));
}
