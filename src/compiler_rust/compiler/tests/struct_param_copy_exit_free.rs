//! Free the site-J entry copy of a by-value struct parameter when the
//! function returns, in the two shapes `struct_param_copy_free` (#13383) left
//! leaking:
//!
//! * the parameter is passed BARE to a parameter the callee copies on entry
//!   and never keeps (`compute_entry_copy_params`): `fn drop_relay(m: Memo):
//!   relay(m); 0`. The callee works on its own deep copy, so the block is
//!   solely the caller frame's again once the call returns;
//! * every mention other than such a lend is a field chain ending in a
//!   primitive scalar: the copy's deep-copied inner value-struct blocks were
//!   never handed out or replaced, and are freed with the outer block.
//!
//! The entry copy is a fresh block made by `copy_param_if_value_type` before
//! any body code runs; `returned_struct_free::param_copy_exit_plan` proves no
//! mention lets it leave the frame, and lowering confirms every planned lend
//! as a plain `Call <callee>` taking the parameter's own load
//! (`confirm_param_copy_lends`); an unconfirmed lend keeps the copy.
//!
//! Counts are `rt_free` calls in the named function. A dropped `relay(m)`
//! result contributes 2 (outer + inner, #13447/#13869) wherever it appears.
//!
//! SABOTAGE CHECK: exempting every bare call argument in
//! `param_copy_exit_plan` fails the `*_keeps_its_copy` tests; exempting none
//! fails the `lent_*` tests.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Entry copy lent to a copying parameter" section).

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

fn helper(x: i64) -> i64:
    return x + 1

fn relay(x: Memo) -> Memo:
    x

# Read-only leaf: its entry copy is elided, so it reads the caller's block.
fn leaf(m: Memo) -> i64:
    m.length

fn mutp(mut m: Memo) -> i64:
    m.length = 7
    m.length

fn keep(m: Memo) -> i64:
    STASH.push(m)
    m.length

fn gen<T>(x: T) -> T:
    x

# ---- freed: scalar reads only (outer + inner) --------------------------------

fn reader(m: Memo) -> i64:
    helper(m.length) + m.inner.v

# ---- freed: lent to a copying parameter --------------------------------------

fn drop_relay(m: Memo) -> i64:
    relay(m)
    0

fn lend_reader(m: Memo) -> i64:
    reader(m)

fn two(a: Memo, n: i64, b: Memo) -> i64:
    relay(a)
    relay(b)
    n

fn lend_twice(m: Memo) -> i64:
    two(m, 1, m)

fn rec(m: Memo, n: i64) -> i64:
    if n == 0:
        return m.length
    rec(m, n - 1)

fn early(m: Memo, n: i64) -> i64:
    if n < 0:
        return 0
    relay(m)
    m.length

# ---- freed, outer only: an inner block is handed out --------------------------

fn lend_inner_out(m: Memo) -> i64:
    relay(m)
    STASH_INNER.push(m.inner)
    0

fn inner_bound(m: Memo) -> i64:
    val k = m.inner
    helper(k.v) + reader(m)

# ---- NOT freed ---------------------------------------------------------------

fn returned(m: Memo) -> Memo:
    relay(m)
    m

fn stored(m: Memo) -> i64:
    relay(m)
    STASH.push(m)
    0

fn aliased(m: Memo) -> i64:
    val k = m
    relay(m)
    helper(k.length)

fn captured(m: Memo) -> i64:
    relay(m)
    val f = \: m.length
    f()

fn to_mut(m: Memo) -> i64:
    mutp(m)

fn relay_mut(mut x: Memo) -> Memo:
    x

# The result IS this frame's entry copy.
fn via_mut(m: Memo) -> Memo:
    relay_mut(m)

fn to_leaf(m: Memo) -> i64:
    helper(1)
    leaf(m)

fn to_keep(m: Memo) -> i64:
    keep(m)

fn to_generic(m: Memo) -> i64:
    gen(m)
    0
"#;

fn frees_in_source(src: &str, func_name: &str) -> usize {
    let hir = parse_and_lower(src);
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

fn frees_in(func_name: &str) -> usize {
    frees_in_source(SOURCE, func_name)
}

// ---- POSITIVE -----------------------------------------------------------------

#[test]
fn scalar_read_param_call_tree_elides_entry_copy() {
    // `reader` calls only store-free `helper`: the call-tree read-only proof
    // elides its entry copy, so there is no copy (or inner block) to free.
    assert_eq!(frees_in("reader"), 0);
    // `drop_relay` lends to `relay` (which returns its argument), so it keeps
    // its entry copy and still frees both the outer and deep-copied inner block.
    assert_eq!(frees_in("drop_relay"), 4);
}

#[test]
fn lent_param_copy_is_freed_on_exit() {
    // dropped relay result (2) + own entry copy, outer + inner (2)
    assert_eq!(frees_in("drop_relay"), 4);
    // `reader` is call-tree read-only, so `lend_reader` elides its copy too.
    assert_eq!(frees_in("lend_reader"), 0);
}

#[test]
fn param_lent_twice_in_one_call_is_freed_once() {
    assert_eq!(frees_in("lend_twice"), 2);
    // two dropped relay results (2 + 2) + both entry copies (2 + 2)
    assert_eq!(frees_in("two"), 8);
}

#[test]
fn lent_param_copy_is_freed_on_every_return() {
    // tail-recursive `rec` only reads `m.length` and calls itself: elided.
    assert_eq!(frees_in("rec"), 0);
    // two `Return` blocks (2 + 2) + the dropped relay result (2); `early`
    // reads `m.length` after `relay(m)`, so it keeps its entry copy.
    assert_eq!(frees_in("early"), 6);
}

#[test]
fn inner_block_read_out_is_kept() {
    // dropped relay result (2) + outer block only
    assert_eq!(frees_in("lend_inner_out"), 3);
    assert_eq!(frees_in("inner_bound"), 1);
}

// ---- NEGATIVE -----------------------------------------------------------------

#[test]
fn returned_stored_aliased_or_captured_param_keeps_its_copy() {
    // Only the dropped relay result is freed in each.
    for name in ["returned", "stored", "captured"] {
        assert_eq!(
            frees_in(name),
            2,
            "{name}: the entry copy escapes and must not be freed"
        );
    }
}

#[test]
fn param_passed_to_a_non_copying_parameter_keeps_its_copy() {
    for name in ["to_mut", "via_mut", "to_leaf", "to_keep", "to_generic"] {
        assert_eq!(frees_in(name), 0, "{name}: the callee may keep or alias the block");
    }
}

#[test]
fn transient_scope_frame_keeps_the_old_rule() {
    let src = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

fn helper(x: i64) -> i64:
    return x + 1

fn relay(x: Memo) -> Memo:
    x

fn transient_scope_begin() -> bool:
    true

fn transient_scope_end() -> bool:
    true

fn reader(m: Memo) -> i64:
    helper(m.length) + m.inner.v

fn lend_in_transient(m: Memo) -> i64:
    transient_scope_begin()
    val n = reader(m)
    transient_scope_end()
    n

fn read_in_transient(m: Memo) -> i64:
    transient_scope_begin()
    val n = helper(m.length) + m.inner.v
    transient_scope_end()
    n
"#;
    // `reader` calls only store-free `helper`: entry copy elided.
    assert_eq!(frees_in_source(src, "reader"), 0);
    assert_eq!(frees_in_source(src, "lend_in_transient"), 0);
    // Transient-scope frames stay excluded from the call-tree proof, so
    // #13383's outer-only free is unchanged.
    assert_eq!(frees_in_source(src, "read_in_transient"), 1);
}

// ---- a parameter bound to a local: the binding deep-copies --------------------

const BIND_SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

var STASH: [Memo] = []

fn relay(x: Memo) -> Memo:
    x

fn mutp(mut m: Memo) -> i64:
    m.length = 7
    m.length

fn bound_var(m: Memo) -> i64:
    var x = m
    x.length = x.length + 1
    x.length

fn bound_val_read_after(m: Memo) -> i64:
    val x = m
    x.length + m.length + m.inner.v

fn bound_returned(m: Memo) -> Memo:
    var x = m
    x.length = 9
    x

fn bound_twice(m: Memo) -> i64:
    val a = m
    val b = m
    a.length + b.length

fn bound_then_relay(m: Memo) -> i64:
    val x = m
    relay(m)
    x.length

fn bound_inner_out(m: Memo) -> i64:
    val x = m
    STASH.push(m)
    x.length

fn bound_captured(m: Memo) -> i64:
    val x = m
    val f = \: m.length
    f() + x.length

fn bound_mut_param(mut m: Memo) -> i64:
    var x = m
    x.length = 1
    m.length

fn bound_reassigned(m: Memo) -> i64:
    var x = m
    x = m
    x.length

fn bound_to_mut(m: Memo) -> i64:
    val x = m
    mutp(m)
"#;

#[test]
fn param_bound_to_a_copying_local_frees_its_entry_copy() {
    // outer + inner of the entry copy; a returned `x` is not freed here.
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_returned"), 2);
    // entry copy (2) + the bound copy `x` (2, struct_bind_local_release.rs);
    // `bound_twice` binds two copies.
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_var"), 4);
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_twice"), 6);
    // `m.inner.v` / `m.length` are scalar field reads: still outer + inner.
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_val_read_after"), 4);
    // dropped relay result (2) + the entry copy (2) + `x` (2)
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_then_relay"), 6);
}

#[test]
fn param_bound_but_also_escaping_keeps_its_copy() {
    // The entry copy is kept (0 frees from it); only the private bound copy
    // `x` is freed (2) where `x` itself does not escape.
    for name in ["bound_inner_out", "bound_to_mut"] {
        assert_eq!(frees_in_source(BIND_SOURCE, name), 2, "{name}");
    }
    // `m` is captured by the lambda (its entry copy is kept); the private
    // bound copy `x` does not escape and is freed (2). A reassigned `x` is
    // not provably private.
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_captured"), 2);
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_reassigned"), 0);
    // `mut` parameter: aliases the caller by contract, never copied nor freed.
    assert_eq!(frees_in_source(BIND_SOURCE, "bound_mut_param"), 0);
}

#[test]
fn aliased_by_a_copying_binding_frees_the_entry_copy() {
    // `val k = m` deep-copies; `m` is then lent to `relay`. Dropped relay
    // result (2) + the entry copy (2) + the bound copy `k` (2).
    assert_eq!(frees_in("aliased"), 6);
}
