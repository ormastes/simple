//! Free a fresh struct that is passed BY VALUE as a call argument:
//! `f(g(x))`, where `g` returns a fresh struct block
//! (`returned_struct_free::compute_fresh_struct_returns`) and `f` takes its
//! own site-J entry copy of that parameter. The caller's temporary has no
//! name, the callee never keeps the incoming block (it works on its copy), so
//! the temporary is dead when `f` returns and the caller frees it: the outer
//! block plus the inner value-struct blocks that are both solely owned by the
//! temporary (`fresh_inner_fields` of `g`) and deep-copied by the entry copy.
//!
//! Admission of `f`'s parameter (`compute_entry_copy_params`): every
//! co-compiled definition is a plain summarizable free function that keeps
//! the entry copy (`site_j_keeps_entry_copy`, value-struct type), and every
//! mention of the parameter is a field chain, a result leaf, or a bare
//! argument to another direct call whose parameter keeps ITS entry copy.
//!
//! SABOTAGE CHECK: making `compute_entry_copy_params` admit every by-value
//! struct parameter fails `leaf_callee_*`, `mut_param_*` and
//! `storing_callee_*`; making it return nothing fails the `*_is_freed` tests.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Fresh call argument temporary" section).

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

val G_MEMO = Memo(content: "g", length: 1, inner: Inner(v: 1))

var STASH: [Memo] = []

fn helper(x: i64) -> i64:
    return x + 1

fn make(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: Inner(v: n))

fn make_local(n: i64) -> Memo:
    var m = Memo(content: "m", length: n, inner: Inner(v: 0))
    m.length = helper(n)
    m

fn get_global() -> Memo:
    G_MEMO

fn relay(x: Memo) -> Memo:
    x

# ---- callees ----------------------------------------------------------------

# Keeps its entry copy (the parameter is passed on) and only hands it to
# another copying parameter.
fn sink(m: Memo) -> i64:
    relay(m)
    0

# Keeps its entry copy (calls user code); only field reads otherwise.
fn reader(m: Memo) -> i64:
    helper(m.length) + m.inner.v

fn two(a: Memo, n: i64, b: Memo) -> i64:
    relay(a)
    relay(b)
    n

# Read-only leaf: the entry copy is ELIDED, the callee reads the caller's block.
fn leaf(m: Memo) -> i64:
    m.length

# `mut` parameter: aliases the caller's block by contract.
fn mutp(mut m: Memo) -> i64:
    m.length = 7
    m.length

# Stores its parameter.
fn keep(m: Memo) -> i64:
    STASH.push(m)
    m.length

# Binds its parameter to a local.
fn rebind(m: Memo) -> i64:
    val k = m
    helper(k.length)

# Hands its parameter to a `mut` (aliasing) parameter.
fn to_mut(m: Memo) -> i64:
    mutp(m)

# Captures its parameter.
fn capture(m: Memo) -> i64:
    val f = \: m.length
    f()

fn gen<T>(x: T) -> T:
    x

fn take_cell(c: Cell) -> i64:
    helper(c.n)

fn make_cell(n: i64) -> Cell:
    Cell(n: n)

# ---- callers: positives -------------------------------------------------------

fn arg_sink() -> i64:
    sink(make(1))

fn arg_reader() -> i64:
    reader(make(1))

fn arg_relay_dropped() -> i64:
    relay(make(1))
    0

fn arg_relay_bound() -> i64:
    val r = relay(make(1))
    r.length

fn arg_local_fresh() -> i64:
    sink(make_local(1))

fn arg_two() -> i64:
    two(make(1), 5, make(2))

fn arg_in_loop() -> i64:
    var i = 0
    var acc = 0
    while i < 10:
        acc = acc + sink(make(i))
        i = i + 1
    acc

fn arg_nested() -> i64:
    sink(relay(make(1)))

# ---- callers: negatives -------------------------------------------------------

fn arg_named_local() -> i64:
    val t = make(1)
    val n = sink(t)
    t.length + n

fn arg_global() -> i64:
    sink(get_global())

fn arg_leaf() -> i64:
    leaf(make(1))

fn arg_mut() -> i64:
    mutp(make(1))

fn arg_keep() -> i64:
    keep(make(1))

fn arg_rebind() -> i64:
    rebind(make(1))

fn arg_to_mut() -> i64:
    to_mut(make(1))

fn arg_capture() -> i64:
    capture(make(1))

fn arg_generic() -> i64:
    val r = gen(make(1))
    r.length

fn arg_class() -> i64:
    take_cell(make_cell(1))
"#;

fn count_in_source(src: &str, func_name: &str, pred: &dyn Fn(&simple_compiler::mir::MirInst) -> bool) -> usize {
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| pred(i))
        .count()
}

fn is_free(i: &simple_compiler::mir::MirInst) -> bool {
    matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == "rt_free")
}

fn frees_in(func_name: &str) -> usize {
    count_in_source(SOURCE, func_name, &is_free)
}

// ---- positives ----------------------------------------------------------------

#[test]
fn fresh_arg_to_copying_param_is_freed() {
    // temp outer + its inline `Inner` (deep-copied by `sink`'s entry copy)
    assert_eq!(frees_in("arg_sink"), 2);
    // `arg_reader` still frees the fresh `make(1)` temporary, now through
    // `literal_lend_params` because `reader` elides its entry copy.
    assert_eq!(frees_in("arg_reader"), 2);
    for callee in ["sink", "relay"] {
        assert!(
            count_in_source(SOURCE, callee, &|i| matches!(
                i,
                simple_compiler::mir::MirInst::AggregateCopy { .. }
            )) >= 1,
            "{callee} must keep its entry copy"
        );
    }
    assert_eq!(
        count_in_source(SOURCE, "reader", &|i| matches!(
            i,
            simple_compiler::mir::MirInst::AggregateCopy { .. }
        )),
        0,
        "store-free `reader` elides its entry copy"
    );
}

#[test]
fn fresh_arg_to_relay_is_freed_with_the_relay_result() {
    // relay result (outer + inner) + the `make` temp (outer + inner)
    assert_eq!(frees_in("arg_relay_dropped"), 4);
    assert_eq!(frees_in("arg_relay_bound"), 4);
}

#[test]
fn fresh_arg_without_proven_inner_frees_outer_only() {
    // `make_local` returns a local: fresh outer, inner not proven private.
    assert_eq!(frees_in("arg_local_fresh"), 1);
}

#[test]
fn every_fresh_arg_of_one_call_is_freed() {
    assert_eq!(frees_in("arg_two"), 4);
}

#[test]
fn fresh_arg_in_loop_body_is_freed_each_iteration() {
    assert_eq!(frees_in("arg_in_loop"), 2);
}

#[test]
fn nested_fresh_args_are_each_freed() {
    // `relay(make(1))` is itself a fresh temp of `sink`: 2 for it, 2 for `make(1)`.
    assert_eq!(frees_in("arg_nested"), 4);
}

/// The free of the temp comes after the consuming call and reads the temp's
/// own register (the `make` call's dest), never the consumer's result.
#[test]
fn temp_free_follows_the_consuming_call() {
    use simple_compiler::mir::MirInst;
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let f = mir.functions.iter().find(|f| f.name == "arg_sink").unwrap();
    let insts: Vec<&MirInst> = f.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let pos = |name: &str| {
        insts
            .iter()
            .position(|i| matches!(i, MirInst::Call { target, .. } if target.name() == name))
            .unwrap_or_else(|| panic!("no call to {name}"))
    };
    let (make_at, sink_at) = (pos("make"), pos("sink"));
    let MirInst::Call { dest: Some(temp), .. } = insts[make_at] else {
        panic!("make has no dest")
    };
    assert!(make_at < sink_at);
    // The heap-tag guard tests the temp register.
    let guard_at = insts
        .iter()
        .position(|i| matches!(i, MirInst::BinOp { left, .. } if left == temp))
        .expect("guard on the temp register");
    assert!(guard_at > sink_at, "the temp is freed only after `sink` returned");
}

// ---- negatives ----------------------------------------------------------------

#[test]
fn named_local_arg_not_freed() {
    // The block has a name the caller still reads.
    assert_eq!(frees_in("arg_named_local"), 0);
}

#[test]
fn alias_arg_not_freed() {
    assert_eq!(frees_in("arg_global"), 0);
}

#[test]
fn leaf_callee_that_elides_its_copy_not_freed() {
    // `leaf` is call-tree read-only (never keeps, returns, binds, or captures
    // its parameter), so the caller frees the borrowed fresh temporary after
    // `leaf` returns (outer + inner) -- closing the borrow-temp leak noted in
    // native_struct_arg_per_call_leak_2026-12-01.md.
    assert_eq!(frees_in("arg_leaf"), 2);
    assert_eq!(
        count_in_source(SOURCE, "leaf", &|i| matches!(
            i,
            simple_compiler::mir::MirInst::AggregateCopy { .. }
        )),
        0,
        "fixture: `leaf` must elide its entry copy"
    );
}

#[test]
fn mut_param_callee_not_freed() {
    assert_eq!(frees_in("arg_mut"), 0);
}

#[test]
fn storing_callee_not_freed() {
    // `keep` stores, `capture` captures the parameter, and
    // `to_mut` hands it to an aliasing parameter. Each still makes its entry
    // copy; the admission rule is deliberately narrower than that.
    for f in ["arg_keep", "arg_to_mut", "arg_capture"] {
        assert_eq!(frees_in(f), 0, "{f}");
    }
    // `rebind` only binds the parameter (`val k = m`): the callee deep-copies
    // at the binding, so the incoming block is never kept (bound-then-dead).
    assert_eq!(frees_in("arg_rebind"), 2);
}

#[test]
fn generic_callee_not_freed() {
    assert_eq!(frees_in("arg_generic"), 0);
}

#[test]
fn class_arg_untouched_by_this_pass() {
    assert_eq!(frees_in("arg_class"), 0);
}

const SCOPED: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

fn make(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: Inner(v: n))

fn relay(x: Memo) -> Memo:
    x

fn sink(m: Memo) -> i64:
    relay(m)
    0

fn transient_scope_begin() -> bool:
    true

fn transient_scope_end() -> bool:
    true

fn plain() -> i64:
    sink(make(1))

fn in_transient() -> i64:
    transient_scope_begin()
    val n = sink(make(1))
    transient_scope_end()
    n
"#;

#[test]
fn transient_scope_caller_frees_no_arg_temp() {
    assert_eq!(count_in_source(SCOPED, "plain", &is_free), 2);
    assert_eq!(count_in_source(SCOPED, "in_transient", &is_free), 0);
}
