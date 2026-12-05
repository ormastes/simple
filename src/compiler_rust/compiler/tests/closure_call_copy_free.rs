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

# ---- kept -----------------------------------------------------------------------

fn neg_baseline() -> i64:
    var b = mk(3)
    b.length

fn neg_returns_param() -> i64:
    var b = mk(3)
    val f = \x: x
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

// `b` is passed bare to the closure, so it is never released itself: every
// counted free below is the call-site snapshot (outer block + deep inner).

#[test]
fn snapshot_read_only_by_a_local_lambda_is_freed_with_its_inner_block() {
    assert_eq!(frees_in("pos_scalar"), 2);
    assert_eq!(frees_in("pos_inner_scalar"), 2);
    // one free site in the loop body, executed per iteration
    assert_eq!(frees_in("pos_loop"), 2);
}

#[test]
fn snapshot_is_kept_when_the_closure_may_hold_or_hand_out_the_argument() {
    for name in [
        "neg_returns_param",
        "neg_stores_global",
        "neg_captured",
        "neg_reassigned",
        "neg_callee_passed",
        "neg_inner_handed_out",
    ] {
        assert_eq!(frees_in(name), 0, "{name}");
    }
}
