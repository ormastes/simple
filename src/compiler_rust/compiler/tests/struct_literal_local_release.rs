//! A struct literal bound to a local (`val p = Memo(..)`) is freed when its
//! statement list falls through (once per loop iteration), with its inline
//! inner literal blocks when every mention is a scalar field chain.
//!
//! Native lowering freed nothing for such a local (the todo-611 object block
//! release is JIT-only): two blocks per iteration for `Memo(.., inner:
//! Inner(..))`. The literal joins `returned_struct_free`'s `release_locals`
//! (`StructReturnReleases::literal_locals`): one `Let`, every mention after
//! it in the same list, and every mention a field chain or a lend -- a bare
//! argument to a parameter the callee copies on entry
//! (`compute_entry_copy_params`) or only reads scalars through
//! (`compute_leaf_borrow_params`), confirmed at lowering.
//!
//! Negatives: returned, stored, captured, aliased, reassigned, a method
//! receiver, passed to a storing / `mut` / generic parameter, a class
//! literal: nothing is freed in that function.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Named literal local" section).

mod common;

use common::{lower_to_mir, parse_and_lower};

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

struct Leaf:
    v: i64

struct Mid:
    leaf: Leaf
    k: i64

struct Top:
    mid: Mid
    n: i64

class CMemo:
    n: i64

impl Memo:
    fn total() -> i64:
        self.length + self.inner.v

var STASH_M: [Memo] = []

var STASH_I: [Inner] = []

fn helper(x: i64) -> i64:
    x

fn reader(m: Memo) -> i64:
    m.length + m.inner.v

fn summ(m: Memo) -> i64:
    m.length + m.inner.v + helper(1)

fn keep_memo(m: Memo) -> i64:
    STASH_M.push(m)
    m.length

fn relay_mut(mut x: Memo) -> Memo:
    x

fn gen<T>(x: T) -> T:
    x

fn lit_loop_read(n: i64) -> i64:
    var acc = 0
    var i = 0
    while i < n:
        val p = Memo(content: "m", length: i, inner: Inner(v: i))
        acc = acc + p.length + p.inner.v
        i = i + 1
    acc

fn lit_read() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    p.length

fn lit_loop_pass_copying(n: i64) -> i64:
    var acc = 0
    var i = 0
    while i < n:
        val p = Memo(content: "m", length: i, inner: Inner(v: i))
        acc = acc + summ(p)
        i = i + 1
    acc

fn lit_loop_pass_leaf(n: i64) -> i64:
    var acc = 0
    var i = 0
    while i < n:
        val p = Memo(content: "m", length: i, inner: Inner(v: i))
        acc = acc + reader(p) + reader(p)
        i = i + 1
    acc

fn lit_deep() -> i64:
    val p = Top(mid: Mid(leaf: Leaf(v: 3), k: 4), n: 5)
    p.mid.leaf.v + p.n

fn lit_field_store() -> i64:
    var p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    p.length = 7
    p.length + p.inner.v

fn lit_early_return(n: i64) -> i64:
    val p = Memo(content: "m", length: n, inner: Inner(v: n))
    if n > 3:
        return p.length
    p.inner.v

fn lit_inner_read_out() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    val k = p.inner
    STASH_I.push(k)
    p.length

fn lit_inner_pushed() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    STASH_I.push(p.inner)
    p.length

fn lit_returned() -> Memo:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    p

fn lit_stored() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    STASH_M.push(p)
    0

fn lit_captured() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    val f = \: p.length
    f()

fn lit_aliased() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    val q = p
    q.length

fn lit_reassigned() -> i64:
    var p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    p = Memo(content: "n", length: 3, inner: Inner(v: 4))
    p.length

fn lit_receiver() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    p.total()

fn lit_to_storing() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    keep_memo(p)

fn lit_to_mut() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    relay_mut(p).length

fn lit_to_generic() -> i64:
    val p = Memo(content: "m", length: 1, inner: Inner(v: 2))
    gen(p).length

fn lit_class() -> i64:
    val c = CMemo(n: 1)
    c.n
"#;

fn count_calls(mir: &simple_compiler::mir::MirModule, func_name: &str, callee: &str) -> usize {
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == callee))
        .count()
}

fn frees_in(func_name: &str) -> usize {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    count_calls(&mir, func_name, "rt_free")
}

// ---- POSITIVE ---------------------------------------------------------------

#[test]
fn literal_local_in_loop_frees_outer_and_inner() {
    assert_eq!(frees_in("lit_loop_read"), 2);
    assert_eq!(frees_in("lit_read"), 2);
}

#[test]
fn literal_local_lent_to_copying_or_leaf_callee_is_freed() {
    assert_eq!(frees_in("lit_loop_pass_copying"), 2);
    assert_eq!(frees_in("lit_loop_pass_leaf"), 2);
}

#[test]
fn literal_local_frees_every_inline_level() {
    assert_eq!(frees_in("lit_deep"), 3);
}

#[test]
fn literal_local_with_scalar_field_store_is_freed() {
    assert_eq!(frees_in("lit_field_store"), 2);
}

#[test]
fn literal_local_freed_on_early_return_and_fall_through() {
    assert_eq!(frees_in("lit_early_return"), 4);
}

// ---- NEGATIVE: the inner block is read out; only the outer goes ------------

#[test]
fn literal_local_inner_read_out_keeps_inner() {
    assert_eq!(frees_in("lit_inner_read_out"), 1);
    assert_eq!(frees_in("lit_inner_pushed"), 1);
}

// ---- NEGATIVE: the block escapes; nothing is freed -------------------------

#[test]
fn escaping_literal_local_not_freed() {
    for f in [
        "lit_returned",
        "lit_stored",
        "lit_captured",
        "lit_aliased",
        "lit_reassigned",
        "lit_receiver",
        "lit_to_storing",
        "lit_to_mut",
        "lit_to_generic",
        "lit_class",
    ] {
        assert_eq!(frees_in(f), 0, "{f}: an escaping literal local must never be freed");
    }
}

#[test]
fn sandbox_and_aop_lanes_free_no_literal_local() {
    let hir = parse_and_lower(SOURCE);
    let mir_sandbox = simple_compiler::mir::lower_to_mir_sandbox(&hir).expect("sandbox MIR lowering failed");
    assert_eq!(count_calls(&mir_sandbox, "lit_loop_read", "rt_free"), 0);
    assert_eq!(count_calls(&mir_sandbox, "lit_loop_pass_leaf", "rt_free"), 0);

    let aop_source = format!(
        "{SOURCE}\nfn advice_noop():\n    return 0\non pc{{ execution(* reader(..)) }} use advice_noop before priority 10\n"
    );
    let aop_hir = parse_and_lower(&aop_source);
    assert!(!aop_hir.aop_advices.is_empty());
    let mir_aop = lower_to_mir(&aop_hir, None).expect("AOP MIR lowering failed");
    assert_eq!(count_calls(&mir_aop, "lit_loop_read", "rt_free"), 0);
    assert_eq!(count_calls(&mir_aop, "lit_loop_pass_leaf", "rt_free"), 0);
}

#[test]
fn jit_lane_keeps_todo611_object_release_for_field_read_and_uses_rsf_for_lend() {
    let jit_source = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

fn relay(m: Memo) -> Memo:
    m

fn lit_fresh_text(a: text) -> i64:
    val p = Memo(content: a + "_x", length: 1, inner: Inner(v: 2))
    p.length

fn lit_lent_fresh(a: text) -> i64:
    val p = Memo(content: a + "_x", length: 1, inner: Inner(v: 2))
    relay(p).length
"#;
    let hir = parse_and_lower(jit_source);
    let mir_jit = simple_compiler::mir::lower_to_mir_jit(&hir).expect("JIT MIR lowering failed");
    let count_drops = |name: &str| {
        mir_jit
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, simple_compiler::mir::MirInst::Drop { .. }))
            .count()
    };
    // Field-read-only literal stays on todo-611 `block_release_locals`, which frees
    // the owned concatenated `content` string via `MirInst::Drop` and `p` via `rt_free`
    // (1 `rt_free`, vs 2 if `returned_struct_free` had hijacked the slot).
    assert_eq!(count_calls(&mir_jit, "lit_fresh_text", "rt_free"), 1);
    assert_eq!(count_drops("lit_fresh_text"), 1);
    // `relay` returns its parameter so todo-611 does not cover `p`; `returned_struct_free`
    // takes over and frees `p` + `inner` = 2 `rt_free`s (and 0 `Drop`s).
    assert_eq!(count_calls(&mir_jit, "lit_lent_fresh", "rt_free"), 2);
    assert_eq!(count_drops("lit_lent_fresh"), 0);
}
