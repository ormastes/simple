//! Free a `Result<Struct, E>` / `Option<Struct>` a call returned, when the
//! caller provably drops it: the wrapper box (through the fail-closed
//! `rt_enum_release_fresh`) and the OUTER block of its `Ok`/`Some` payload
//! (behind the heap-tag check). Inline-literal / entry-copied value-struct inner
//! blocks of the payload are freed with it when solely owned (see
//! `returned_struct_nested_free.rs`); other inner blocks are never freed.
//!
//! Callee side: every result leaf is `Ok(<fresh struct>)` / `Some(<fresh
//! struct>)` (the #13447 freshness rule for the payload), `Err(<scalar>)` or
//! `None`. A scalar `Err`/`None` payload is never heap-tagged, so the payload
//! free can only fire on the `Ok`/`Some` struct.
//!
//! Caller side: the call is a dropped statement, or `val r = f(..)` where
//! every other mention of `r` is `r.is_ok()`/`is_err()`/`is_some()`/
//! `is_none()` or `r.unwrap()` as the root of a field chain (optionally under a
//! cast). Anything else (`?`, `match`, `unwrap_err`, a bare `unwrap()`, a
//! store, a return, a capture) keeps everything.
//!
//! SABOTAGE CHECK: admitting every wrapped return makes the `*_not_freed`
//! tests fail; admitting none makes the `*_is_freed` tests fail.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Result/Option wrappers (2026-12-02, Lane W)").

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

class Cell:
    n: i64

val G_MEMO = Memo(content: "g", length: 1, inner: Inner(v: 1))
val G_RES: Result<Memo, i64> = Ok(Memo(content: "gr", length: 2, inner: Inner(v: 2)))

var STASH: [Memo] = []
var STASH_RES: [Result<Memo, i64>] = []

fn make_ok(n: i64) -> Result<Memo, i64>:
    if n < 0:
        return Err(-9)
    Ok(Memo(content: "m", length: n, inner: Inner(v: n)))

fn make_ok_local(n: i64) -> Result<Memo, i64>:
    if n < 0:
        return Err(n)
    val m = Memo(content: "m", length: n, inner: Inner(v: n))
    Ok(m)

fn make_some(n: i64) -> Option<Memo>:
    if n < 0:
        return None
    Some(Memo(content: "s", length: n, inner: Inner(v: n)))

fn ok_global(n: i64) -> Result<Memo, i64>:
    if n < 0:
        return Err(-1)
    Ok(G_MEMO)

fn res_global() -> Result<Memo, i64>:
    G_RES

fn ok_stashed(n: i64) -> Result<Memo, i64>:
    val m = Memo(content: "m", length: n, inner: Inner(v: n))
    STASH.push(m)
    Ok(m)

fn ok_text_err(n: i64) -> Result<Memo, text>:
    if n < 0:
        return Err("neg")
    Ok(Memo(content: "t", length: n, inner: Inner(v: n)))

fn ok_via_call(n: i64) -> Result<Memo, i64>:
    make_ok(n)

fn some_cell(n: i64) -> Option<Cell>:
    Some(Cell(n: n))

fn nested(n: i64) -> Option<Result<Memo, i64>>:
    Some(Ok(Memo(content: "n", length: n, inner: Inner(v: n))))

fn generic_ok<T>(x: T) -> Result<T, i64>:
    Ok(x)

# ---- callers: dropped -----------------------------------------------------

fn drop_ok() -> i64:
    make_ok(1)
    make_ok_local(2)
    make_some(3)
    0

fn drop_aliases() -> i64:
    ok_global(1)
    res_global()
    ok_stashed(1)
    ok_text_err(1)
    ok_via_call(1)
    some_cell(1)
    nested(1)
    0

# ---- callers: only is_*/unwrap().field reads ------------------------------

fn read_ok(n: i64) -> i64:
    val r = make_ok(n)
    if r.is_ok():
        return r.unwrap().length + r.unwrap().inner.v
    -1

fn read_ok_cast(n: i64) -> i64:
    val r = make_ok(n)
    if r.is_err():
        return -1
    r.unwrap().length as i64

fn read_some(n: i64) -> i64:
    val r = make_some(n)
    if r.is_some():
        return r.unwrap().length
    0

fn read_in_loop() -> i64:
    var acc = 0
    var i = 0
    while i < 3:
        val r = make_ok(i)
        if r.is_ok():
            acc = acc + r.unwrap().length
        i = i + 1
    acc

# ---- callers that let the wrapper or the payload escape -------------------

fn wrapper_returned() -> Result<Memo, i64>:
    val r = make_ok(1)
    r

fn payload_returned() -> Memo:
    val r = make_ok(1)
    r.unwrap()

fn payload_bound() -> i64:
    val r = make_ok(1)
    val m = r.unwrap()
    m.length

fn payload_pushed() -> i64:
    val r = make_ok(1)
    STASH.push(r.unwrap())
    0

fn wrapper_captured() -> i64:
    val r = make_ok(1)
    val f = \x: x + r.unwrap().length
    f(1)

fn wrapper_matched() -> i64:
    val r = make_ok(1)
    match r:
        Ok(m): m.length
        Err(_): 0

fn err_payload_reused() -> i64:
    val r = make_ok(-1)
    r.unwrap_err()

fn err_text_reused() -> i64:
    val r = ok_text_err(-1)
    r.unwrap_err().len()

fn wrapper_stored() -> i64:
    val r = make_ok(1)
    STASH_RES.push(r)
    0

fn wrapper_passed() -> bool:
    val r = make_ok(1)
    takes(r)

fn takes(r: Result<Memo, i64>) -> bool:
    r.is_ok()

fn try_propagated() -> Result<i64, i64>:
    val m = make_ok(1)?
    Ok(m.length)

fn read_aliases() -> i64:
    val a = ok_global(1)
    val b = ok_text_err(1)
    val c = some_cell(1)
    val d = nested(1)
    val e = generic_ok(G_MEMO)
    var acc = 0
    if a.is_ok():
        acc = acc + a.unwrap().length
    if b.is_ok():
        acc = acc + b.unwrap().length
    if c.is_some():
        acc = acc + c.unwrap().n
    if d.is_some():
        acc = acc + 1
    if e.is_ok():
        acc = acc + e.unwrap().length
    acc
"#;

fn lowered() -> simple_compiler::mir::MirModule {
    let hir = parse_and_lower(SOURCE);
    lower_to_mir(&hir, None).expect("MIR lowering failed")
}

fn calls_in(mir: &simple_compiler::mir::MirModule, func_name: &str, callee: &str) -> usize {
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == callee))
        .count()
}

fn releases(mir: &simple_compiler::mir::MirModule, func_name: &str) -> (usize, usize) {
    (
        calls_in(mir, func_name, "rt_enum_release_fresh"),
        calls_in(mir, func_name, "rt_free"),
    )
}

#[test]
fn dropped_fresh_wrapped_results_are_freed() {
    let mir = lowered();
    // three dropped calls: wrapper + outer payload block each, plus the
    // inline inner block of the two literal-payload callees
    assert_eq!(releases(&mir, "drop_ok"), (3, 5));
}

#[test]
fn dropped_alias_wrapped_results_not_freed() {
    // a global payload, a global wrapper, a stored payload, a text Err (heap
    // payload on the Err side), a call leaf, a class payload, a nested
    // wrapper.
    let mir = lowered();
    assert_eq!(releases(&mir, "drop_aliases"), (0, 0));
}

#[test]
fn field_read_wrapped_result_is_freed_on_every_exit() {
    let mir = lowered();
    // `return` inside the `if` plus the fall-through tail.
    assert_eq!(releases(&mir, "read_ok"), (2, 4));
    assert_eq!(releases(&mir, "read_ok_cast"), (2, 4));
    assert_eq!(releases(&mir, "read_some"), (2, 4));
}

#[test]
fn field_read_wrapped_result_in_loop_body_is_freed() {
    let mir = lowered();
    assert_eq!(releases(&mir, "read_in_loop"), (1, 2));
}

#[test]
fn escaping_wrapped_results_not_freed() {
    let mir = lowered();
    for name in [
        "wrapper_returned",
        "payload_returned",
        "payload_bound",
        "payload_pushed",
        "wrapper_captured",
        "wrapper_matched",
        "err_payload_reused",
        "err_text_reused",
        "wrapper_stored",
        "wrapper_passed",
        "try_propagated",
        "read_aliases",
    ] {
        assert_eq!(releases(&mir, name), (0, 0), "{name} must not free the wrapped call result");
    }
}

#[test]
fn plain_struct_returns_keep_the_13447_release() {
    // The wrapped-result pass must not disturb the plain-struct release.
    let src = r#"
struct Memo:
    length: i64

fn make(n: i64) -> Memo:
    Memo(length: n)

fn read() -> i64:
    val r = make(2)
    r.length
"#;
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    assert_eq!(calls_in(&mir, "read", "rt_free"), 1);
    assert_eq!(calls_in(&mir, "read", "rt_enum_release_fresh"), 0);
}

