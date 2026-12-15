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
//! free can only fire on the `Ok`/`Some` struct. A `Result` whose declared
//! `Err` type may be a heap handle (`Result<S, text>`) is admitted with any
//! `Err(..)` leaf: the caller reads the variant while the box is alive and
//! frees the payload only in the `Ok` branch (`*_err_gated_*` tests); the
//! `Err` payload itself is never read as a struct and never freed.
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

fn ok_struct_err(n: i64) -> Result<Memo, Memo>:
    if n < 0:
        return Err(G_MEMO)
    Ok(Memo(content: "s", length: n, inner: Inner(v: n)))

# Heap Err type, but the Ok payload is an alias: nothing may be freed.
fn global_text_err(n: i64) -> Result<Memo, text>:
    if n < 0:
        return Err("neg")
    Ok(G_MEMO)

val G_NUM_TEXT: Result<i64, text> = Err("shared")
val G_NUM_I64: Result<i64, i64> = Err(0 - 7)

fn fallible_text(n: i64) -> Result<i64, text>:
    G_NUM_TEXT

fn fallible_i64(n: i64) -> Result<i64, i64>:
    G_NUM_I64

# A `?` exit hands back whatever the inner call returned.
fn via_try_text(n: i64) -> Result<Memo, text>:
    val k = fallible_text(n)?
    Ok(Memo(content: "v", length: k, inner: Inner(v: k)))

fn via_try_i64(n: i64) -> Result<Memo, i64>:
    val k = fallible_i64(n)?
    Ok(Memo(content: "v", length: k, inner: Inner(v: k)))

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
    global_text_err(1)
    ok_via_call(1)
    some_cell(1)
    nested(1)
    0

fn drop_via_try_text() -> i64:
    via_try_text(1)
    0

fn drop_via_try_i64() -> i64:
    via_try_i64(1)
    0

fn drop_text_err() -> i64:
    ok_text_err(1)
    0

fn drop_struct_err() -> i64:
    ok_struct_err(1)
    0

fn read_text_err(n: i64) -> i64:
    val r = ok_text_err(n)
    if r.is_err():
        return 0
    r.unwrap().length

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
    val b = global_text_err(1)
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
    // a global payload, a global wrapper, a stored payload, a global payload
    // beside a text Err, a call leaf, a class payload, a nested wrapper.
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
    // Wave 8: non-escaping scalar-field `match` on wrapped Result also frees cleanly.
    assert_eq!(releases(&mir, "wrapper_matched"), (1, 2));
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


// ---- heap `Err` payload: the payload free is gated on the variant ------------

fn func<'m>(mir: &'m simple_compiler::mir::MirModule, name: &str) -> &'m simple_compiler::mir::MirFunction {
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {name}");
    funcs[0]
}

fn is_call(i: &MirInst, callee: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target.name() == callee)
}

/// Blocks reachable from `start` (inclusive) that contain an `rt_free`.
fn free_blocks_reachable(f: &simple_compiler::mir::MirFunction, start: simple_compiler::mir::BlockId) -> usize {
    let mut seen = vec![start];
    let mut work = vec![start];
    let mut n = 0;
    while let Some(id) = work.pop() {
        let block = f.blocks.iter().find(|b| b.id == id).expect("block");
        if block.instructions.iter().any(|i| is_call(i, "rt_free")) {
            n += 1;
        }
        for succ in block.terminator.successors() {
            if !seen.contains(&succ) {
                seen.push(succ);
                work.push(succ);
            }
        }
    }
    n
}

#[test]
fn dropped_err_gated_results_are_freed() {
    let mir = lowered();
    // wrapper + outer payload block + its inline inner block
    assert_eq!(releases(&mir, "drop_text_err"), (1, 2));
    assert_eq!(releases(&mir, "drop_struct_err"), (1, 2));
    // `return` inside the `if` plus the fall-through tail.
    assert_eq!(releases(&mir, "read_text_err"), (2, 4));
}

/// The safety property the counts cannot see: with a heap `Err` type the
/// payload word of an `Err` may be heap-tagged, so every payload `rt_free`
/// must sit behind `rt_enum_check_variant(r, 0, Ok)`, evaluated BEFORE
/// `rt_enum_release_fresh` can free the box.
#[test]
fn err_gated_payload_free_is_reachable_only_through_the_ok_branch() {
    let mir = lowered();
    for name in ["drop_text_err", "drop_struct_err"] {
        let f = func(&mir, name);
        let block = f
            .blocks
            .iter()
            .find(|b| b.instructions.iter().any(|i| is_call(i, "rt_enum_release_fresh")))
            .expect("release block");
        let pos = |callee: &str| block.instructions.iter().position(|i| is_call(i, callee));
        let (check, payload, release) = (
            pos("rt_enum_check_variant").expect("variant test in the release block"),
            pos("rt_enum_payload").expect("payload read in the release block"),
            pos("rt_enum_release_fresh").unwrap(),
        );
        assert!(check < release && payload < release, "{name}: the box is read after it may be freed");
        assert!(!block.instructions.iter().any(|i| is_call(i, "rt_free")));
        let MirInst::Call { dest: Some(is_ok), args, .. } = &block.instructions[check] else {
            panic!("variant test has no result");
        };
        let ok_disc = simple_runtime::value::hash_variant_discriminant("Ok") as i64;
        assert!(
            block
                .instructions
                .iter()
                .any(|i| matches!(i, MirInst::ConstInt { dest, value } if *dest == args[2] && *value == ok_disc)),
            "{name}: the gate must test the Ok variant"
        );
        let simple_compiler::mir::Terminator::Branch { cond, then_block, else_block } = &block.terminator else {
            panic!("{name}: release block must branch on the variant");
        };
        assert_eq!(cond, is_ok);
        assert_eq!(free_blocks_reachable(f, *then_block), 2, "{name}: Ok branch frees outer + inner");
        assert_eq!(free_blocks_reachable(f, *else_block), 0, "{name}: Err branch must free nothing");
    }
}

#[test]
fn scalar_err_results_keep_the_ungated_release() {
    let mir = lowered();
    for name in ["drop_ok", "read_ok", "read_some"] {
        let n = func(&mir, name)
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| is_call(i, "rt_enum_release_fresh"))
            .count();
        assert!(n > 0);
    }
    assert_eq!(calls_in(&mir, "drop_ok", "rt_enum_check_variant"), 0);
}

/// A callee with a `?` exit returns the inner call's own `Result` on that
/// path, which is not a wrapper this callee built.
#[test]
fn callee_with_a_try_exit_is_not_released() {
    let mir = lowered();
    assert_eq!(releases(&mir, "drop_via_try_text"), (0, 0));
    assert_eq!(releases(&mir, "drop_via_try_i64"), (0, 0));
}

#[test]
fn reassigned_and_none_init_wrapped_locals_release_only_private_owners() {
    let src = r#"
struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

val G_INNER = Inner(v: 99)
var STASH_OPT: [Option<Memo>] = []

fn make_some(n: i64) -> Option<Memo>:
    if n < 0:
        return None
    Some(Memo(length: n, inner: Inner(v: n + 1)))

fn make_some_global_inner(n: i64) -> Option<Memo>:
    Some(Memo(length: n, inner: G_INNER))

fn make_ok_text(n: i64) -> Result<Memo, text>:
    if n < 0:
        return Err("neg")
    Ok(Memo(length: n, inner: Inner(v: n + 2)))

fn unknown_opt(n: i64) -> Option<Memo>:
    if STASH_OPT.len() > 0:
        return STASH_OPT[0]
    make_some(n)

fn takes_opt(r: Option<Memo>) -> bool:
    r.is_some()

fn loop_reassign_some(n: i64) -> i64:
    var r: Option<Memo> = None
    var i: i64 = 0
    while i < n:
        r = make_some(i)
        i = i + 1
    if r.is_some():
        return r.unwrap().length
    0

fn reassign_and_reset(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = make_some(r.unwrap().length + 1)
    if n > 0:
        r = None
        return 1
    r.unwrap().length

fn loop_local_continue_break(n: i64) -> i64:
    var i: i64 = 0
    var acc: i64 = 0
    while i < n:
        var r: Option<Memo> = make_some(i)
        i = i + 1
        if i == 2:
            continue
        if i == 4:
            r = None
            break
        acc = acc + r.unwrap().length
    acc

fn reassign_result_text(n: i64) -> i64:
    var r: Result<Memo, text> = make_ok_text(n)
    r = make_ok_text(n + 1)
    if r.is_ok():
        return r.unwrap().length
    0

fn mixed_inner_ownership(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = make_some_global_inner(n + 1)
    r.unwrap().length

fn neg_pure_none() -> i64:
    val r: Option<Memo> = None
    if r.is_none():
        return 1
    0

fn neg_surviving_alias(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    val old = r
    r = make_some(n + 1)
    old.unwrap().length + r.unwrap().length

fn neg_surviving_alias_reset(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    val old = r
    r = None
    old.unwrap().length

fn neg_captured_reassign(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    val f = \: r.unwrap().length
    r = make_some(n + 1)
    f()

fn neg_unproven_reassign(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = unknown_opt(n + 1)
    r.unwrap().length

fn neg_self_assign(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = r
    r.unwrap().length

fn neg_escaped_push(n: i64) -> i64:
    var r: Option<Memo> = None
    r = make_some(n)
    STASH_OPT.push(r)
    0

fn neg_escaped_passed(n: i64) -> bool:
    var r: Option<Memo> = None
    r = make_some(n)
    takes_opt(r)

fn cond_init_wrapped(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        make_some(n)
    else:
        None
    if r.is_some():
        return r.unwrap().length
    0

fn cond_reassign_wrapped(c: bool, n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = if c:
        make_some(r.unwrap().length + 1)
    else:
        None
    if r.is_some():
        return r.unwrap().length
    0

fn cond_init_result_text(c: bool, n: i64) -> i64:
    var r: Result<Memo, text> = if c:
        make_ok_text(n)
    else:
        make_ok_text(n + 1)
    r = if not c:
        make_ok_text(n + 2)
    else:
        make_ok_text(n + 3)
    if r.is_ok():
        return r.unwrap().length
    0

fn cond_mixed_inner_ownership(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        make_some(n)
    else:
        make_some_global_inner(n + 1)
    r.unwrap().length

fn branch_local_cond_early_return(c1: bool, c2: bool, n: i64) -> i64:
    if c1:
        var r: Option<Memo> = if c2:
            make_some(n)
        else:
            None
        if n > 10:
            return r.unwrap().length
        r = if not c2:
            make_some(n + 1)
        else:
            None
        if r.is_some():
            return r.unwrap().length
    0

fn neg_cond_all_none(c: bool) -> i64:
    val r: Option<Memo> = if c:
        None
    else:
        None
    if r.is_none():
        return 1
    0

fn neg_cond_mixed_unknown(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        make_some(n)
    else:
        unknown_opt(n)
    r.unwrap().length

fn neg_cond_reassign_unknown(c: bool, n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = if c:
        make_some(n + 1)
    else:
        unknown_opt(n + 2)
    r.unwrap().length

fn neg_cond_surviving_alias(c: bool, n: i64) -> i64:
    var r: Option<Memo> = if c:
        make_some(n)
    else:
        None
    val old = r
    r = make_some(n + 1)
    old.unwrap().length

fn neg_cond_escaped_push(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        make_some(n)
    else:
        None
    STASH_OPT.push(r)
    0

fn neg_non_primitive_field_cast(n: i64) -> i64:
    val r: Option<Memo> = make_some(n)
    r.unwrap().inner as i64

fn match_init_wrapped(mode: i64, n: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: make_some(n)
        case 1: make_some(n + 1)
        case _: None
    if r.is_some():
        return r.unwrap().length
    0

fn match_reassign_wrapped(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = match mode:
        case 0: make_some(r.unwrap().length + 1)
        case 1: make_some(r.unwrap().length + 2)
        case _: None
    if r.is_some():
        return r.unwrap().length
    0

fn match_switch_wrapped(mode: i64, n: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: make_some(n)
        case 1: make_some(n + 1)
        case 2: make_some(n + 2)
        case 3: make_some(n + 3)
        case _: None
    if r.is_some():
        return r.unwrap().length
    0

fn match_init_result_text(mode: i64, n: i64) -> i64:
    var r: Result<Memo, text> = match mode:
        case 0: make_ok_text(n)
        case _: make_ok_text(n + 1)
    r = match mode:
        case 0: make_ok_text(n + 2)
        case _: make_ok_text(n + 3)
    if r.is_ok():
        return r.unwrap().length
    0

fn match_exhaustive_opt_wrapped(src: Option<i64>, n: i64) -> i64:
    val r: Option<Memo> = match src:
        case Some(v): make_some(v + n)
        case None: None
    if r.is_some():
        return r.unwrap().length
    0

fn match_mixed_inner_ownership(mode: i64, n: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: make_some_global_inner(n + 1)
    r.unwrap().length

fn loop_rhs_block_match_exits(n: i64) -> i64:
    var i: i64 = 0
    var acc: i64 = 0
    while i < n:
        var r: Option<Memo> = make_some(i)
        i = i + 1
        var j: i64 = 0
        while j < 2:
            j = j + 1
            if j == 1:
                continue
            break
        val step_match = match i:
            case 2:
                continue
            case 4:
                break
            case _:
                r.unwrap().length
        val step_block = if step_match > 10:
            val tmp = step_match + 1
            continue
        else:
            step_match
        acc = acc + step_block
    acc

fn neg_match_all_none(mode: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: None
        case _: None
    if r.is_none():
        return 1
    0

fn neg_match_wildcard_unknown(mode: i64, n: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: unknown_opt(n)
    r.unwrap().length

fn neg_match_reassign_unknown(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = match mode:
        case 0: make_some(n + 1)
        case _: unknown_opt(n + 2)
    r.unwrap().length

fn neg_match_surviving_alias(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: None
    val old = r
    r = make_some(n + 1)
    old.unwrap().length

fn neg_match_captured(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: None
    val f = \: r.unwrap().length
    r = make_some(n + 1)
    f()

fn neg_match_escaped_push(mode: i64, n: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: None
    STASH_OPT.push(r)
    0

fn match_self_subject(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = match r:
        case Some(m): make_some(m.length + 1)
        case None: None
    r.unwrap().length

fn neg_match_self_subject_escape(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    r = match r:
        case Some(m):
            val alias = m
            make_some(alias.length + 1)
        case None: None
    r.unwrap().length
"#;
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    // 1 assign release + 1 early return + 1 fallthrough; 2 rt_free (outer+inner) each.
    assert_eq!(releases(&mir, "loop_reassign_some"), (3, 6));
    // 2 assigns + 1 early return + 1 fallthrough; 2 rt_free each.
    assert_eq!(releases(&mir, "reassign_and_reset"), (4, 8));
    // continue + `r = None` assign + break + loop-body fallthrough (inner + outer each).
    assert_eq!(releases(&mir, "loop_local_continue_break"), (4, 8));
    // 1 assign + 1 early return + 1 fallthrough; err-gated Ok payload frees outer+inner.
    assert_eq!(releases(&mir, "reassign_result_text"), (3, 6));
    // Mixed inner-field ownership: intersection is empty so ONLY outer Memo (1 rt_free each) is freed, never G_INNER.
    assert_eq!(releases(&mir, "mixed_inner_ownership"), (2, 2));
    // Conditional init/reassign: each exit + reassign frees outer+inner (or only outer when mixed with global inner).
    assert_eq!(releases(&mir, "cond_init_wrapped"), (2, 4));
    assert_eq!(releases(&mir, "cond_reassign_wrapped"), (3, 6));
    assert_eq!(releases(&mir, "cond_init_result_text"), (3, 6));
    assert_eq!(releases(&mir, "cond_mixed_inner_ownership"), (1, 1));
    assert_eq!(releases(&mir, "branch_local_cond_early_return"), (4, 8));
    // Match-expression conditional init/reassign, switch lowering, exhaustive enum match, mixed inner ownership, and RHS block/match loop exits.
    assert_eq!(releases(&mir, "match_init_wrapped"), (2, 4));
    assert_eq!(releases(&mir, "match_reassign_wrapped"), (3, 6));
    assert_eq!(releases(&mir, "match_switch_wrapped"), (2, 4));
    assert_eq!(releases(&mir, "match_init_result_text"), (3, 6));
    assert_eq!(releases(&mir, "match_exhaustive_opt_wrapped"), (2, 4));
    assert_eq!(releases(&mir, "match_mixed_inner_ownership"), (1, 1));
    assert_eq!(releases(&mir, "loop_rhs_block_match_exits"), (4, 8));
    // Wave 8: `r = match r: case Some(m): make_some(m.length + 1)` evaluates the match before freeing old `r`.
    assert_eq!(releases(&mir, "match_self_subject"), (2, 4));

    for name in [
        "neg_pure_none",
        "neg_surviving_alias",
        "neg_surviving_alias_reset",
        "neg_captured_reassign",
        "neg_unproven_reassign",
        "neg_self_assign",
        "neg_escaped_push",
        "neg_escaped_passed",
        "neg_cond_all_none",
        "neg_cond_mixed_unknown",
        "neg_cond_reassign_unknown",
        "neg_cond_surviving_alias",
        "neg_cond_escaped_push",
        "neg_non_primitive_field_cast",
        "neg_match_all_none",
        "neg_match_wildcard_unknown",
        "neg_match_reassign_unknown",
        "neg_match_surviving_alias",
        "neg_match_captured",
        "neg_match_escaped_push",
        "neg_match_self_subject_escape",
    ] {
        assert_eq!(releases(&mir, name), (0, 0), "{name} must not free wrapper or payload");
    }
}

#[test]
fn direct_wrapper_ctor_and_qualified_leaves_preserve_ownership() {
    let src = r#"
struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

class Cell:
    n: i64

val G_INNER = Inner(v: 77)
val G_MEMO = Memo(length: 5, inner: G_INNER)
var STASH_OPT: [Option<Memo>] = []

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: n + 10))

fn make_memo_global_inner(n: i64) -> Memo:
    Memo(length: n, inner: G_INNER)

fn make_q_some(n: i64) -> Option<Memo>:
    if n < 0:
        return Option.None()
    Option.Some(Memo(length: n, inner: Inner(v: n + 1)))

fn make_q_ok(n: i64) -> Result<Memo, text>:
    if n < 0:
        return Result.Err("bad")
    Result.Ok(Memo(length: n, inner: Inner(v: n + 2)))

fn make_q_some_global() -> Option<Memo>:
    Option.Some(G_MEMO)

fn drop_q_callees() -> i64:
    make_q_some(1)
    make_q_ok(2)
    make_q_some_global()
    0

fn direct_some_call_init(n: i64) -> i64:
    val r: Option<Memo> = Some(make_memo(n))
    val u = Some(make_memo(n + 1))
    r.unwrap().length + u.unwrap().inner.v

fn direct_q_some_literal_reassign(n: i64) -> i64:
    var r: Option<Memo> = Option.Some(Memo(length: n, inner: Inner(v: n + 1)))
    r = Some(make_memo(r.unwrap().length + 2))
    val total = r.unwrap().inner.v
    r = Option.None()
    total

fn direct_ok_err_i64_cycle(n: i64) -> i64:
    var r: Result<Memo, i64> = Err(-1)
    if r.is_err():
        r = Result.Ok(make_memo(n))
    r = Ok(Memo(length: r.unwrap().length + 3, inner: Inner(v: n + 4)))
    if r.is_ok():
        return r.unwrap().inner.v
    0

fn direct_result_text_cycle(n: i64) -> i64:
    var r: Result<Memo, text> = Result.Err("init")
    if n > 0:
        r = Ok(make_memo(n))
    else:
        r = Result.Err("neg")
    if r.is_ok():
        return r.unwrap().length
    0

fn direct_cond_and_match_mixed(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = if mode == 0:
        Option.Some(make_memo(n))
    else:
        Option.None()
    r = match mode:
        case 0: Some(Memo(length: n + 1, inner: Inner(v: 3)))
        case 1: Option.Some(make_memo(n + 2))
        case _: None
    if r.is_some():
        return r.unwrap().inner.v
    0

fn direct_result_cond_and_match(mode: i64, n: i64) -> i64:
    var r: Result<Memo, i64> = if mode == 0:
        Ok(make_memo(n))
    else:
        Err(-5)
    r = match mode:
        case 0: Result.Ok(Memo(length: n + 2, inner: Inner(v: 6)))
        case 1: Ok(make_memo(n + 3))
        case _: Result.Err(-9)
    if r.is_ok():
        return r.unwrap().inner.v
    -1

fn direct_mixed_inner_intersection(n: i64) -> i64:
    var r: Option<Memo> = Some(Memo(length: n, inner: Inner(v: 1)))
    r = Option.Some(Memo(length: n + 1, inner: G_INNER))
    r.unwrap().length

fn direct_nested_field_escape_keeps_inner(n: i64) -> Inner:
    val r: Result<Memo, i64> = Ok(Memo(length: n, inner: Inner(v: n + 5)))
    r.unwrap().inner

fn direct_for_loop_continue_break(n: i64) -> i64:
    var acc: i64 = 0
    for i in 0..n:
        var r: Option<Memo> = Some(make_memo(i))
        if i == 1:
            r = Option.Some(Memo(length: i + 10, inner: Inner(v: 2)))
            acc = acc + r.unwrap().length
            continue
        if i == 3:
            r = Option.None()
            break
        acc = acc + r.unwrap().inner.v
    acc

fn neg_direct_some_local(n: i64) -> i64:
    val m = Memo(length: n, inner: Inner(v: 1))
    val r: Option<Memo> = Some(m)
    r.unwrap().length + m.length

fn neg_direct_some_param(m: Memo) -> i64:
    val r: Option<Memo> = Option.Some(m)
    r.unwrap().length

fn neg_direct_some_global() -> i64:
    val r: Option<Memo> = Option.Some(G_MEMO)
    r.unwrap().length

fn neg_direct_ok_local(n: i64) -> i64:
    val m = make_memo(n)
    val r: Result<Memo, i64> = Result.Ok(m)
    r.unwrap().length

fn neg_direct_some_class(n: i64) -> i64:
    val r: Option<Cell> = Some(Cell(n: n))
    r.unwrap().n

fn neg_direct_some_returned(n: i64) -> Option<Memo>:
    val r: Option<Memo> = Some(make_memo(n))
    r

fn neg_direct_some_unwrap_escape(n: i64) -> Memo:
    val r: Option<Memo> = Some(Memo(length: n, inner: Inner(v: 1)))
    r.unwrap()

fn neg_direct_some_stashed(n: i64) -> i64:
    val r: Option<Memo> = Option.Some(make_memo(n))
    STASH_OPT.push(r)
    0

fn neg_direct_some_captured(n: i64) -> i64:
    var r: Option<Memo> = Some(make_memo(n))
    val f = \: r.unwrap().length
    r = Option.Some(make_memo(n + 1))
    f()

fn neg_direct_err_only() -> i64:
    val r: Result<Memo, i64> = Err(-1)
    if r.is_err():
        return 1
    0

fn neg_direct_cond_with_alias(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        Some(make_memo(n))
    else:
        Some(G_MEMO)
    r.unwrap().length
"#;
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    // 2 fresh qualified callees freed (`make_q_some`, `make_q_ok`); `make_q_some_global` skipped.
    assert_eq!(releases(&mir, "drop_q_callees"), (2, 4));
    assert_eq!(releases(&mir, "direct_some_call_init"), (2, 4));
    assert_eq!(releases(&mir, "direct_q_some_literal_reassign"), (3, 6));
    // Initial `Err(-1)` + 2 `Ok(...)` reassignments + early return + fallthrough => 4 release sites, 8 guarded rt_free.
    assert_eq!(releases(&mir, "direct_ok_err_i64_cycle"), (4, 8));
    // Initial `Result.Err` + conditional `Ok`/`Result.Err` + early return + fallthrough => 4 release sites, 8 rt_free (Ok-gated).
    assert_eq!(releases(&mir, "direct_result_text_cycle"), (4, 8));
    assert_eq!(releases(&mir, "direct_cond_and_match_mixed"), (3, 6));
    assert_eq!(releases(&mir, "direct_result_cond_and_match"), (3, 6));
    // Mixed inner ownership: frees outer wrapper + outer Memo ONLY (never G_INNER).
    assert_eq!(releases(&mir, "direct_mixed_inner_intersection"), (2, 2));
    // Returning `r.unwrap().inner` drops `wrapped_inner_locals`: frees wrapper + outer Memo ONLY (1 rt_free).
    assert_eq!(releases(&mir, "direct_nested_field_escape_keeps_inner"), (1, 1));
    // Reassign (`Option.Some`) + continue + reset (`Option.None()`) + break + loop-body fallthrough => 5 release sites, 10 rt_free.
    assert_eq!(releases(&mir, "direct_for_loop_continue_break"), (5, 10));

    for name in [
        "neg_direct_some_local",
        "neg_direct_some_param",
        "neg_direct_some_global",
        "neg_direct_ok_local",
        "neg_direct_some_class",
        "neg_direct_some_returned",
        "neg_direct_some_unwrap_escape",
        "neg_direct_some_stashed",
        "neg_direct_some_captured",
        "neg_direct_err_only",
        "neg_direct_cond_with_alias",
    ] {
        assert_eq!(releases(&mir, name), (0, 0), "{name} must not free wrapper or payload");
    }
}

#[test]
fn while_and_nested_loop_local_option_result_ownership() {
    let src = r#"
struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

val G_MEMO = Memo(length: 5, inner: Inner(v: 9))
var STASH_W: [Option<Memo>] = []

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: n + 10))

fn while_local_option_and_result_exits(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        var r: Option<Memo> = if (i % 2) == 0:
            Option.Some(make_memo(i))
        else:
            Option.None()
        var res: Result<Memo, text> = match (i % 3):
            case 0: Ok(make_memo(i + 1))
            case 1: Result.Ok(Memo(length: i + 2, inner: Inner(v: 4)))
            case _: Result.Err("skip")
        if i == 1:
            r = Some(Memo(length: i + 5, inner: Inner(v: 3)))
            acc = acc + r.unwrap().inner.v
            i = i + 1
            continue
        if i == 3:
            res = Result.Err("stop")
            break
        if i == 4:
            return acc + (if r.is_some(): r.unwrap().length else: 0)
        if r.is_some() and res.is_ok():
            acc = acc + r.unwrap().inner.v + res.unwrap().inner.v
        i = i + 1
    acc

fn while_nested_if_local_wrapped(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        var outer: Option<Memo> = None
        if (i % 2) == 0:
            var inner_res: Result<Memo, i64> = Ok(make_memo(i))
            outer = Some(Memo(length: i + 1, inner: Inner(v: 2)))
            if i == 4:
                acc = acc + inner_res.unwrap().length + outer.unwrap().inner.v
                break
            acc = acc + inner_res.unwrap().inner.v
        if outer.is_some():
            acc = acc + outer.unwrap().length
        i = i + 1
    acc

fn neg_while_local_escape_outer(n: i64) -> i64:
    var outer: Option<Memo> = None
    var i: i64 = 0
    while i < n:
        var r: Option<Memo> = Some(make_memo(i))
        if i == 2:
            outer = r
            break
        i = i + 1
    if outer.is_some():
        return outer.unwrap().length
    0

fn neg_while_local_captured(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        val r: Option<Memo> = Some(make_memo(i))
        val f = \: r.unwrap().length
        acc = acc + f()
        i = i + 1
    acc

fn neg_while_local_unwrap_returned(n: i64) -> Memo:
    var i: i64 = 0
    while i < n:
        val r: Result<Memo, text> = Ok(make_memo(i))
        if i == 0:
            return r.unwrap()
        i = i + 1
    G_MEMO

fn neg_while_local_self_assign(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        var r: Option<Memo> = Some(make_memo(i))
        r = r
        acc = acc + r.unwrap().length
        i = i + 1
    acc

fn neg_while_nested_if_pushed(n: i64) -> i64:
    var i: i64 = 0
    while i < n:
        if (i % 2) == 0:
            val r: Option<Memo> = Some(make_memo(i))
            STASH_W.push(r)
        i = i + 1
    0

fn neg_non_scalar_err_in_i64_result(c: bool, n: i64) -> i64:
    val r: Result<Memo, i64> = if c:
        Result.Err("bad")
    else:
        Ok(make_memo(n))
    if r.is_ok():
        return r.unwrap().length
    0
"#;
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    // `r` (reassign + continue + break + early return + fallthrough = 5 sites * 2 rt_free)
    // + `res` (continue + reassign + break + early return + fallthrough = 5 sites * 2 rt_free)
    // => 10 release sites, 20 guarded rt_free (including inner `Inner`).
    assert_eq!(releases(&mir, "while_local_option_and_result_exits"), (10, 20));
    // `outer` (None-init + reassign in `if` + break + fallthrough = 3 sites * 2 rt_free)
    // + `inner_res` (break + then-block fallthrough = 2 sites * 2 rt_free)
    // => 5 release sites, 10 guarded rt_free.
    assert_eq!(releases(&mir, "while_nested_if_local_wrapped"), (5, 10));

    // `outer` in `neg_while_local_escape_outer` receives `r` (a local alias, not fresh/None),
    // so NEITHER `r` nor `outer` may be released.
    for name in [
        "neg_while_local_escape_outer",
        "neg_while_local_captured",
        "neg_while_local_unwrap_returned",
        "neg_while_local_self_assign",
        "neg_while_nested_if_pushed",
        "neg_non_scalar_err_in_i64_result",
    ] {
        assert_eq!(releases(&mir, name), (0, 0), "{name} must not free wrapper or payload");
    }

    // Verify `MethodCall` forms of `is_some`/`is_none`/`is_ok`/`is_err` on a wrapped local
    // are also accepted by `wrapped_read_exempt` and `wrapped_mentions_are_scalar_reads`.
    let mut hir_mc = parse_and_lower(src);
    let probe_fn = hir_mc
        .functions
        .iter_mut()
        .find(|f| f.name == "while_nested_if_local_wrapped")
        .expect("probe fn");
    fn rewrite_variant_tests_to_method_calls(stmts: &mut [simple_compiler::hir::HirStmt]) {
        use simple_compiler::hir::{DispatchMode, HirExpr, HirExprKind, HirStmt};
        fn rewrite_expr(e: &mut HirExpr) {
            match &mut e.kind {
                HirExprKind::BuiltinCall { name, args } if name == "rt_is_some" && args.len() == 1 => {
                    let recv = args.remove(0);
                    e.kind = HirExprKind::MethodCall {
                        receiver: Box::new(recv),
                        method: "is_some".to_string(),
                        args: Vec::new(),
                        dispatch: DispatchMode::Dynamic,
                        generic_args: Vec::new(),
                    };
                    return;
                }
                HirExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    rewrite_expr(condition);
                    rewrite_expr(then_branch);
                    if let Some(eb) = else_branch {
                        rewrite_expr(eb);
                    }
                }
                HirExprKind::Block(inner) | HirExprKind::UnsafeBlock { statements: inner, .. } => {
                    rewrite_variant_tests_to_method_calls(inner);
                }
                _ => {}
            }
        }
        for s in stmts {
            match s {
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    rewrite_expr(condition);
                    rewrite_variant_tests_to_method_calls(then_block);
                    if let Some(eb) = else_block {
                        rewrite_variant_tests_to_method_calls(eb);
                    }
                }
                HirStmt::While { condition, body, .. } => {
                    rewrite_expr(condition);
                    rewrite_variant_tests_to_method_calls(body);
                }
                HirStmt::Let { value: Some(v), .. } => rewrite_expr(v),
                HirStmt::Assign { value, .. } => rewrite_expr(value),
                HirStmt::Return(Some(v)) | HirStmt::Expr(v) => rewrite_expr(v),
                _ => {}
            }
        }
    }
    rewrite_variant_tests_to_method_calls(&mut probe_fn.body);
    let mir_mc = lower_to_mir(&hir_mc, None).expect("MIR lowering with MethodCall is_some failed");
    assert_eq!(releases(&mir_mc, "while_nested_if_local_wrapped"), (5, 10));
}

#[test]
fn wrapped_if_val_and_match_scalar_payload_negative_and_loop_parity() {
    let src = r#"
struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

val G_MEMO = Memo(length: 5, inner: Inner(v: 9))
var STASH_MEMO: [Memo] = []
var STASH_W: [Option<Memo>] = []

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: n + 10))

fn loop_wrapped_unwrap_with_scalar_coalesce(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        var r: Option<Memo> = if (i % 2) == 0:
            Option.Some(make_memo(i))
        else:
            Option.None()
        var s: Option<i64> = if (i % 2) == 0:
            Some(i + 3)
        else:
            None
        val delta = s ?? 1
        if r.is_some():
            acc = acc + r.unwrap().inner.v + delta
        else:
            acc = acc + delta
        i = i + 1
    acc

fn pos_if_val_wrapped_subject(n: i64) -> i64:
    val r: Option<Memo> = Some(make_memo(n))
    if val v = r:
        return v.inner.v
    0

fn pos_match_wrapped_subject(c: bool, n: i64) -> i64:
    val r: Result<Memo, text> = if c:
        Ok(make_memo(n))
    else:
        Err("nope")
    match r:
        case Ok(v): v.inner.v
        case Err(_): -1

fn neg_if_val_returns_payload(n: i64) -> Memo:
    val r: Option<Memo> = Some(make_memo(n))
    if val v = r:
        return v
    G_MEMO

fn neg_match_stashes_payload(n: i64) -> i64:
    val r: Option<Memo> = Some(make_memo(n))
    match r:
        case Some(v):
            STASH_MEMO.push(v)
            v.length
        case None:
            0

fn neg_match_bare_ident_alias(n: i64) -> i64:
    val r: Option<Memo> = Some(make_memo(n))
    match r:
        case alias:
            STASH_W.push(alias)
            0
"#;
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");

    assert_eq!(releases(&mir, "loop_wrapped_unwrap_with_scalar_coalesce"), (1, 2));
    assert_eq!(releases(&mir, "pos_if_val_wrapped_subject"), (2, 4));
    assert_eq!(releases(&mir, "pos_match_wrapped_subject"), (1, 2));

    for neg in [
        "neg_if_val_returns_payload",
        "neg_match_stashes_payload",
        "neg_match_bare_ident_alias",
    ] {
        assert_eq!(releases(&mir, neg), (0, 0), "{neg} must not free wrapper or payload");
    }
}
