//! A by-value struct parameter bound to a local (`val x = m` / `var x = m`) is
//! copied by the binding (site G), so `x` is a private block:
//!
//! * (A) `x` is freed when its statement list falls through (and on every
//!   `return` after it), with the copy's deep-copied inner blocks when every
//!   other mention is a scalar field chain or a confirmed lend. It joins the
//!   literal-local release (`StructReturnReleases::literal_locals`, flagged in
//!   `bind_locals`); lowering confirms the `Let` emitted the `AggregateCopy`.
//! * (B) a parameter whose only bare mention is such a binding is a
//!   "bound-then-dead" entry-copy parameter (`compute_entry_copy_params`): the
//!   callee deep-copies at the binding, so the incoming block is never kept and
//!   the caller may lend (and then free) its literal local to it.
//!
//! Negatives: `x` returned, pushed, captured, aliased or reassigned keeps `x`;
//! a `mut` parameter is never bound-then-dead; a callee that also stores `m`
//! gets no lend.
//!
//! Counts are `rt_free` calls in the named function.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Bound local freed, literal lent to a bound-then-dead parameter").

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
var STASH_INNER: [Inner] = []

fn relay(x: Memo) -> Memo:
    x

fn reader(m: Memo) -> i64:
    m.length + m.inner.v

# ---- (A) x freed ----------------------------------------------------------------

fn bind_var(m: Memo) -> i64:
    var x = m
    x.length = x.length + 1
    x.length

fn bind_val_inner_read(m: Memo) -> i64:
    val x = m
    x.inner.v + x.length

fn bind_inner_out(m: Memo) -> i64:
    val x = m
    STASH_INNER.push(x.inner)
    x.length

fn bind_lend(m: Memo) -> i64:
    val x = m
    relay(x)
    x.length

fn bind_two(m: Memo) -> i64:
    val a = m
    val b = m
    a.length + b.length

fn bind_early(m: Memo, n: i64) -> i64:
    val x = m
    if n < 0:
        return 0
    x.length

# the entry copy `m` is stored; `x` is still private
fn bind_stores_m(m: Memo) -> i64:
    val x = m
    STASH.push(m)
    x.length

# ---- (A) x kept ------------------------------------------------------------------

fn bind_returned(m: Memo) -> Memo:
    var x = m
    x.length = 9
    x

fn bind_pushed(m: Memo) -> i64:
    val x = m
    STASH.push(x)
    x.length

fn bind_captured(m: Memo) -> i64:
    val x = m
    val f = \: x.length
    f()

fn bind_aliased(m: Memo) -> i64:
    val x = m
    val y = x
    y.length

fn bind_reassigned(m: Memo) -> i64:
    var x = m
    x = m
    x.length

fn bind_mut_param(mut m: Memo) -> i64:
    var x = m
    x.length = 1
    m.length

# ---- (B) bound-then-dead parameters -----------------------------------------------

fn bound_callee(m: Memo) -> i64:
    var x = m
    x.length = x.length + 1
    x.length

fn bound_pushes_copy(m: Memo) -> i64:
    val x = m
    STASH.push(x)
    x.length

fn bound_stores_m(m: Memo) -> i64:
    val x = m
    STASH.push(m)
    x.length

fn bound_mut(mut m: Memo) -> i64:
    var x = m
    x.length = 1
    x.length

fn call_bound(n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        val p = Memo(content: "m", length: i, inner: Inner(v: i))
        acc = acc + bound_callee(p)
        i = i + 1
    acc

fn call_pushes_copy(n: i64) -> i64:
    val p = Memo(content: "m", length: n, inner: Inner(v: n))
    bound_pushes_copy(p)

fn call_stores_m(n: i64) -> i64:
    val p = Memo(content: "m", length: n, inner: Inner(v: n))
    bound_stores_m(p)

fn call_mut(n: i64) -> i64:
    val p = Memo(content: "m", length: n, inner: Inner(v: n))
    bound_mut(p)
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

// ---- (A) POSITIVE ------------------------------------------------------------------

#[test]
fn bound_copy_is_freed_with_its_inner_block() {
    // entry copy (outer + inner) + `x` (outer + inner)
    assert_eq!(frees_in("bind_var"), 4);
    assert_eq!(frees_in("bind_val_inner_read"), 4);
    // `a` and `b` as well
    assert_eq!(frees_in("bind_two"), 6);
}

#[test]
fn bound_copy_with_inner_handed_out_is_freed_outer_only() {
    // entry copy 2 + `x` outer only 1
    assert_eq!(frees_in("bind_inner_out"), 3);
}

#[test]
fn bound_copy_lent_to_a_copying_parameter_is_freed() {
    // dropped relay result 2 + `x` 2 + entry copy 2
    assert_eq!(frees_in("bind_lend"), 6);
}

#[test]
fn bound_copy_is_freed_on_every_exit() {
    // `return 0` edge (x 2 + entry 2) + fall-through (x 2 + entry 2)
    assert_eq!(frees_in("bind_early"), 8);
}

#[test]
fn bound_copy_is_freed_when_the_parameter_itself_is_stored() {
    // `m` is stored (entry copy kept); `x` is a separate block
    assert_eq!(frees_in("bind_stores_m"), 2);
}

// ---- (A) NEGATIVE ------------------------------------------------------------------

#[test]
fn bound_copy_returned_pushed_captured_aliased_or_reassigned_is_kept() {
    // only the entry copy (2) is freed; `x` escapes or is not provably private
    for name in ["bind_returned", "bind_pushed", "bind_aliased"] {
        assert_eq!(frees_in(name), 2, "{name}");
    }
    // `x = m` is a bare mention of `m` (entry copy kept) and a reassignment
    // of `x`: nothing is freed.
    assert_eq!(frees_in("bind_reassigned"), 0);
    // `x` is captured by the lambda (kept); `m` is bound-then-dead after
    // `val x = m`, so `m`'s dead entry copy (outer + inner) is freed on exit.
    assert_eq!(frees_in("bind_captured"), 2);
}

#[test]
fn bound_copy_of_a_mut_parameter_is_kept() {
    assert_eq!(frees_in("bind_mut_param"), 0);
}

// ---- (B) ----------------------------------------------------------------------------

#[test]
fn literal_lent_to_a_bound_then_dead_parameter_is_freed() {
    // `p` outer + inner
    assert_eq!(frees_in("call_bound"), 2);
    // `x` is a pushed copy: the incoming block is still never kept
    assert_eq!(frees_in("call_pushes_copy"), 2);
}

#[test]
fn literal_is_kept_when_the_callee_may_keep_the_incoming_block() {
    for name in ["call_stores_m", "call_mut"] {
        assert_eq!(frees_in(name), 0, "{name}");
    }
}
