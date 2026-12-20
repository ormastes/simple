//! A value struct handed to an erased closure (`any` / unannotated slot) is
//! snapshotted at the call site (`copy_if_value_type`, indirect-call arm).
//! Once open lambda locals infer a concrete signature (`fn(Memo) -> R`), the
//! caller skips the call-site snapshot and the by-value contract is enforced
//! by the lambda itself (`lower_lambda_expr`):
//!
//! * a read-only leaf parameter (`x.length`, `x.inner.v + x.length`) borrows
//!   the incoming block without copying or freeing it, so only the caller's
//!   own `b` is released at exit;
//! * a parameter that escapes or hands out a value field (`\x: x`,
//!   `Memo(..., inner: x.inner)`) is copied at lambda entry; an escaping copy
//!   is owned by the result and freed once by the caller, while a non-escaping
//!   copy is freed by the outlined lambda itself.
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

// A read-only leaf lambda with an inferred concrete `fn(Memo) -> i64`
// signature needs no call-site snapshot and no lambda entry copy: only `b`
// itself is freed (1 block from `mk`, whose `Inner` field is inline).

#[test]
fn snapshot_read_only_by_a_local_lambda_is_freed_with_its_inner_block() {
    assert_eq!(frees_in("pos_scalar"), 1);
    assert_eq!(frees_in("pos_inner_scalar"), 1);
    assert_eq!(frees_in("pos_loop"), 1);
}

#[test]
fn snapshot_is_kept_when_the_closure_may_hold_or_hand_out_the_argument() {
    for name in [
        "neg_returns_param_escapes_tail",
        "neg_param_returns_param_tail",
        "neg_returns_param_stored",
        "neg_returns_param_reassigned",
        "neg_returns_param_callee_passed",
        "neg_nonscalar_captured",
        "neg_stores_global",
        "neg_captured",
        "neg_reassigned",
        "neg_callee_passed",
    ] {
        assert_eq!(frees_in(name), 0, "{name}");
    }
    // These three take `Memo` by value under a concrete inferred signature:
    // the outlined lambda copies `x` at entry and frees its own non-escaping
    // copy, so the caller no longer leaks a call-site snapshot and instead
    // frees `b` itself once at exit (`Inner` is all-scalar and inline).
    for name in ["neg_nonscalar_hands_out_inner", "neg_nonscalar_reads_text", "neg_inner_handed_out"] {
        assert_eq!(frees_in(name), 1, "{name}");
    }
}

// `\x: x` has an inferred concrete `fn(Memo) -> Memo` signature: the outlined
// lambda deep-copies `x` at entry and transfers that fresh copy to the call
// result, which the caller releases once (`b` itself is exempt, never aliased
// or double-freed; in the loop only the final `c` is released at loop exit).
#[test]
fn closure_returning_its_param_hands_the_snapshot_to_the_result_release() {
    assert_eq!(frees_in("pos_returns_param_bound"), 1);
    assert_eq!(frees_in("pos_returns_param_discarded"), 1);
    assert_eq!(frees_in("pos_returns_param_loop"), 1);
}

// A non-scalar result that cannot hold the parameter: the snapshot is freed
// after the call; the result itself is a closure-made literal and stays.
#[test]
fn snapshot_is_freed_when_the_result_is_non_scalar_but_never_holds_the_param() {
    assert_eq!(frees_in("pos_nonscalar_result"), 3);
}

// A struct-literal local handed to a read-only closure stays the caller's:
// with no call-site snapshot, its own outer and inner blocks are freed (2).
#[test]
fn literal_local_passed_to_a_read_only_closure_is_released_with_its_inner_block() {
    assert_eq!(frees_in("pos_literal_arg"), 2);
}

// A by-value parameter handed to a concrete-signature closure needs no
// call-site snapshot; only the parameter's entry copy (outer + inner block)
// is released at exit (2).
#[test]
fn param_entry_copy_passed_to_an_owned_closure_call_is_freed_at_exit() {
    assert_eq!(frees_in("pos_param_read_only"), 2);
    assert_eq!(frees_in("pos_param_returns_param"), 2);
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
