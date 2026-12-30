//! Free the OUTER block of a struct returned by a call when the caller drops
//! it (an expression statement whose value is unused) or binds it with `val`
//! and only reads fields of it.
//!
//! Only a callee whose every result is provably fresh qualifies
//! (`returned_struct_free::compute_fresh_struct_returns`): a struct literal, a
//! local bound once to a struct literal, or a parameter that receives the
//! site-J entry copy. `Return` makes no copy, so a callee that returns a
//! global, a field, an array element, a `mut` parameter or a stored parameter
//! hands back an alias that the caller must never free.
//!
//! SABOTAGE CHECK: making `compute_fresh_struct_returns` accept every
//! struct-returning function makes the `*_not_freed` alias tests fail; making
//! it return nothing makes the `*_is_freed` tests fail.
//!
//! Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
//! (Cost section) and native_struct_arg_per_call_leak_2026-12-01.md.

mod common;

use common::{lower_to_mir, parse_and_lower};

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

struct Holder:
    m: Memo

class Cell:
    n: i64

val G_MEMO = Memo(content: "g", length: 1, inner: Inner(v: 1))

var STASH: [Memo] = []

fn helper(x: i64) -> i64:
    return x + 1

fn take(m: Memo) -> i64:
    STASH.push(m)
    m.length

fn make(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: Inner(v: n))

fn make_local(n: i64) -> Memo:
    var m = Memo(content: "m", length: n, inner: Inner(v: 0))
    m.length = helper(n)
    m

fn make_branch(n: i64) -> Memo:
    if n < 0:
        return Memo(content: "neg", length: 0, inner: Inner(v: 0))
    if n > 10:
        return Memo(content: "big", length: n, inner: Inner(v: n))
    Memo(content: "s", length: n, inner: Inner(v: 1))

fn relay(x: Memo) -> Memo:
    x

fn relay_early(x: Memo, n: i64) -> Memo:
    if n > 0:
        return x
    Memo(content: "z", length: 0, inner: Inner(v: 0))

fn relay_mut(mut x: Memo) -> Memo:
    x

fn relay_stash(x: Memo) -> Memo:
    STASH.push(x)
    x

fn relay_reassigned(x: Memo) -> Memo:
    x = G_MEMO
    x

fn get_global() -> Memo:
    G_MEMO

fn get_field(h: Holder) -> Memo:
    h.m

fn get_elem(n: i64) -> Memo:
    STASH[n]

fn pick(n: i64) -> Memo:
    if n > 0:
        return Memo(content: "p", length: n, inner: Inner(v: n))
    G_MEMO

fn via_call(n: i64) -> Memo:
    make(n)

fn local_escapes(n: i64) -> Memo:
    val m = Memo(content: "m", length: n, inner: Inner(v: 0))
    STASH.push(m)
    m

fn make_cell(n: i64) -> Cell:
    Cell(n: n)

# ---- callers: case (a), a dropped result -----------------------------------

fn drop_make() -> i64:
    make(1)
    0

fn drop_make_local() -> i64:
    make_local(1)
    0

fn drop_make_branch() -> i64:
    make_branch(2)
    0

fn drop_relay() -> i64:
    val m = make(5)
    relay(m)
    relay_early(m, 1)
    m.length

fn drop_aliases(h: Holder) -> i64:
    get_global()
    get_field(h)
    get_elem(0)
    pick(1)
    via_call(1)
    local_escapes(1)
    make_cell(1)
    0

fn drop_alias_params() -> i64:
    var a = make(1)
    relay_mut(a)
    relay_stash(a)
    relay_reassigned(a)
    a.length

fn tail_value() -> Memo:
    make(1)

fn tail_assign() -> Memo:
    make(5)
    var x = 2
    x = 3

fn tail_if(n: i64) -> Memo:
    if n > 0:
        make(1)
    else:
        make(2)

fn loop_tail():
    var i = 0
    while i < 3:
        i = i + 1
        make(i)

# ---- callers: case (b), only field reads of a `val` result -----------------

fn read_fields() -> i64:
    val r = make(2)
    r.length + r.inner.v

fn read_fields_early(n: i64) -> i64:
    val r = make(n)
    if n > 3:
        return r.length
    helper(r.inner.v)

fn read_in_loop() -> i64:
    var acc = 0
    var i = 0
    while i < 3:
        val r = relay(make(i))
        acc = acc + r.length
        i = i + 1
    acc

fn result_returned() -> Memo:
    val r = make(1)
    r

fn result_in_array() -> i64:
    val r = make(1)
    val xs = [r]
    xs.len()

fn result_in_field() -> i64:
    var h = Holder(m: make(0))
    val r = make(1)
    h.m = r
    h.m.length

fn result_passed() -> i64:
    val r = make(1)
    take(r)

fn result_captured() -> i64:
    val r = make(1)
    val f = \x: x + r.length
    f(1)

fn result_rebound() -> i64:
    val r = make(1)
    val s = r
    s.length

fn result_loop_carried() -> i64:
    var r = make(0)
    var i = 0
    while i < 3:
        r = make(i)
        i = i + 1
    r.length

fn result_of_alias() -> i64:
    val r = get_global()
    r.length

fn result_receiver() -> i64:
    val r = make(1)
    r.total()

impl Memo:
    fn total() -> i64:
        self.length + self.inner.v
"#;

fn count_in(func_name: &str, pred: &dyn Fn(&simple_compiler::mir::MirInst) -> bool) -> usize {
    let hir = parse_and_lower(SOURCE);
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

fn frees_in(func_name: &str) -> usize {
    count_in(
        func_name,
        &|i| matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == "rt_free"),
    )
}

// ---- case (a) ----------------------------------------------------------------

#[test]
fn dropped_fresh_literal_result_is_freed() {
    assert_eq!(frees_in("drop_make"), 2); // outer + its inline `Inner` literal (compute_fresh_inner_fields)
}

#[test]
fn dropped_fresh_local_result_is_freed() {
    assert_eq!(frees_in("drop_make_local"), 1);
}

#[test]
fn dropped_fresh_branch_result_is_freed() {
    assert_eq!(frees_in("drop_make_branch"), 2); // outer + inline `Inner` (both branches build it inline)
}

#[test]
fn dropped_relay_result_is_freed() {
    // `relay(x) -> x` returns its site-J entry copy, never the caller's `m`.
    // (outer + the deep-copied inner of the entry copy) for each of the two relays
    assert_eq!(frees_in("drop_relay"), 4);
    // The proof leans on that copy (`site_j_keeps_entry_copy`): if a widened
    // elision ever dropped it, `relay` would return the caller's own block.
    for callee in ["relay", "relay_early"] {
        assert!(
            count_in(callee, &|i| matches!(
                i,
                simple_compiler::mir::MirInst::AggregateCopy { .. }
            )) >= 1,
            "{callee} must keep its entry copy"
        );
    }
}

#[test]
fn dropped_alias_results_not_freed() {
    // global, field, array element, a mixed branch, a call leaf (not proven in
    // v1), a stored local, and a class: none of the RESULTS is freed. The 3
    // frees are `drop_aliases`'s own entry copy of `h` (outer, its
    // deep-copied `m` block and `m.inner` below it), lent only to
    // `get_field`, which copies on entry (`struct_param_copy_exit_free.rs`,
    // `returned_struct_deep_inner_free.rs`).
    assert_eq!(frees_in("drop_aliases"), 3);
}

#[test]
fn dropped_mut_stashed_or_reassigned_param_results_not_freed() {
    assert_eq!(frees_in("drop_alias_params"), 0);
}

#[test]
fn tail_call_value_not_freed() {
    assert_eq!(frees_in("tail_value"), 0);
}

#[test]
fn call_value_flowing_out_of_its_list_not_freed() {
    // The seed returns `make(5)` from `tail_assign`: a trailing non-`Expr`
    // statement does not end the list's value.
    assert_eq!(frees_in("tail_assign"), 0);
    assert_eq!(frees_in("tail_if"), 0);
}

#[test]
fn loop_body_tail_call_in_void_function_is_freed() {
    assert_eq!(frees_in("loop_tail"), 2); // outer + inline `Inner`
}

/// `(b)` shapes where a mention is not after the `Let` in its own list. HIR
/// may reject them as use-before-declaration; if it accepts them, no free.
fn frees_in_source(src: &str, func_name: &str) -> Option<usize> {
    let mut parser = simple_parser::Parser::new(src);
    let ast = parser.parse().ok()?;
    let hir = simple_compiler::hir::lower(&ast).ok()?;
    let mir = lower_to_mir(&hir, None).ok()?;
    let f = mir.functions.iter().find(|f| f.name == func_name)?;
    Some(
        f.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == "rt_free"))
            .count(),
    )
}

const MISPLACED_HEAD: &str = r#"
struct Memo:
    length: i64

fn make(n: i64) -> Memo:
    Memo(length: n)
"#;

#[test]
fn field_read_result_mentioned_outside_its_list_not_freed() {
    let cases = [
        (
            "before_let",
            "fn before_let() -> i64:\n    var acc = 0\n    var i = 0\n    while i < 3:\n        if i > 0:\n            acc = acc + r.length\n        val r = make(i)\n        acc = acc + r.length\n        i = i + 1\n    acc\n",
        ),
        (
            "after_list",
            "fn after_list(n: i64) -> i64:\n    var acc = 0\n    if n > 0:\n        val r = make(n)\n        acc = r.length\n    acc + r.length\n",
        ),
        (
            "self_init",
            "fn self_init() -> i64:\n    val r = make(r.length)\n    r.length\n",
        ),
    ];
    for (name, body) in cases {
        let src = format!("{MISPLACED_HEAD}\n{body}");
        let got = frees_in_source(&src, name);
        assert!(got.is_none() || got == Some(0), "{name}: {got:?}");
    }
    // Control: the same harness does see a well-placed `(b)` release.
    let control = format!("{MISPLACED_HEAD}\nfn control() -> i64:\n    val r = make(2)\n    r.length\n");
    assert_eq!(frees_in_source(&control, "control"), Some(1));
}

// ---- case (b) ----------------------------------------------------------------

#[test]
fn field_read_result_is_freed_at_scope_end() {
    assert_eq!(frees_in("read_fields"), 2); // outer + inline `Inner`: only scalar field chains read
}

#[test]
fn field_read_result_is_freed_on_early_return_too() {
    assert_eq!(frees_in("read_fields_early"), 4); // (outer + inline `Inner`) on both exits
}

#[test]
fn field_read_result_in_loop_body_is_freed_each_iteration() {
    // The relay result (outer + the entry copy's deep-copied inner) and the
    // `make(i)` argument temporary relay copied from (outer + inline inner;
    // see `returned_struct_arg_temp_free.rs`).
    assert_eq!(frees_in("read_in_loop"), 4);
}

#[test]
fn escaping_results_not_freed() {
    for name in [
        "result_returned",
        "result_passed",
        "result_captured",
        "result_rebound",
        "result_loop_carried",
        "result_of_alias",
        "result_receiver",
    ] {
        assert_eq!(frees_in(name), 0, "{name} must not free the call result");
    }
    // The one free is the holder literal `h` itself (outer block only:
    // `h.m = r` replaces its inner, `struct_literal_local_release.rs`), never
    // the call result stored into it.
    assert_eq!(frees_in("result_in_field"), 1, "result_in_field must not free the call result");
    // `[r]` mentions the place `r` once, so `xs` aliases it (no snapshot; the
    // element is NOT owned by the array): the array frees its buffer only and
    // `r` stays unfreed, so no `rt_free` at all. `fresh_array_local_release.rs`.
    assert_eq!(frees_in("result_in_array"), 0, "result_in_array frees neither the aliased element nor the call result");
}

#[test]
fn transient_scope_caller_does_not_emit_exit_free() {
    let src = r#"
struct Memo:
    length: i64

fn make(n: i64) -> Memo:
    Memo(length: n)

fn transient_scope_begin() -> bool:
    true

fn transient_scope_end() -> bool:
    true

fn rt_session_heap_end(id: i64) -> bool:
    id > 0

fn publish_plain() -> i64:
    val r = make(7)
    r.length

fn publish_in_transient() -> i64:
    val ok = transient_scope_begin()
    val r = make(7)
    val len = r.length
    val ended = transient_scope_end()
    if ok:
        if ended:
            return len
    0

fn publish_in_session() -> i64:
    val r = make(7)
    val len = r.length
    val ended = rt_session_heap_end(1)
    if ended:
        return len
    0
"#;
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let count_frees = |name: &str| -> usize {
        let f = mir
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("function `{name}` missing"));
        f.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == "rt_free"))
            .count()
    };
    assert_eq!(
        count_frees("publish_plain"),
        1,
        "baseline without transient scope must still free field-read result"
    );
    assert_eq!(
        count_frees("publish_in_transient"),
        0,
        "must not emit rt_free at exit after transient_scope_end() already reclaimed the allocation"
    );
    assert_eq!(
        count_frees("publish_in_session"),
        0,
        "must not emit rt_free at exit after rt_session_heap_end() already reclaimed the allocation"
    );
}

// Regression: doc/08_tracking/bug/seed_changed_struct_copy_never_freed_2026-12-26.md
// `var q = h.p; q.x = 7; q.x` copies `h.p` (so `h.p` stays intact) and must
// free that private AggregateCopy on fallthrough, early `return`, and loop exit.
#[test]
fn changed_place_struct_copy_is_freed_and_elided_or_escaping_is_not() {
    let src = r#"
struct Inner:
    y: i64

struct P:
    x: i64
    inner: Inner

class H:
    p: P
    p2: P

fn plain(h: H) -> i64:
    var q = h.p
    q.x = 7
    q.x

fn plain_return(h: H) -> i64:
    var q = h.p
    q.x = 7
    return q.x

fn plain_early_return(h: H, flag: bool) -> i64:
    var q = h.p
    q.x = 7
    if flag:
        return q.x
    q.inner.y = 9
    q.x + q.inner.y

fn plain_loop(h: H, n: i64) -> i64:
    var acc = 0
    var i = 0
    while i < n:
        var q = h.p
        q.x = i
        if i == 2:
            acc = acc + q.x
            break
        acc = acc + q.x
        i = i + 1
    acc

fn read_only_elided(h: H) -> i64:
    val q = h.p
    q.x

fn escaping_return(h: H) -> P:
    var q = h.p
    q.x = 7
    q

fn inner_overwritten(h: H, other: Inner) -> i64:
    var q = h.p
    q.inner = other
    q.x

fn whole_reassigned(h: H) -> i64:
    var q = h.p
    q.x = 7
    q = h.p2
    q.x
"#;
    let hir = parse_and_lower(src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let count_inst = |name: &str, pred: &dyn Fn(&simple_compiler::mir::MirInst) -> bool| -> usize {
        let f = mir
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("function `{name}` missing"));
        f.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| pred(i))
            .count()
    };
    let count_frees = |name: &str| {
        count_inst(
            name,
            &|i| matches!(i, simple_compiler::mir::MirInst::Call { target, .. } if target.name() == "rt_free"),
        )
    };
    let count_copies = |name: &str| {
        count_inst(
            name,
            &|i| matches!(i, simple_compiler::mir::MirInst::AggregateCopy { .. }),
        )
    };

    // Mutated place copy: emits AggregateCopy and frees both outer `q` and deep-copied `q.inner`.
    assert_eq!(count_copies("plain"), 1);
    assert_eq!(count_frees("plain"), 2);
    // Explicit `return q.x` frees outer + inner on the return edge (2) plus
    // unreachable fallthrough (2) = 4 static MIR calls (only the 2 on the return edge run).
    assert_eq!(count_copies("plain_return"), 1);
    assert_eq!(count_frees("plain_return"), 4);
    // Both early-return edge and fallthrough free outer + deep-copied inner (2 + 2 = 4).
    assert_eq!(count_copies("plain_early_return"), 1);
    assert_eq!(count_frees("plain_early_return"), 4);
    // Loop break exit and loop-body fallthrough both free outer + deep-copied inner (2 + 2 = 4).
    assert_eq!(count_copies("plain_loop"), 1);
    assert_eq!(count_frees("plain_loop"), 4);

    // Read-only binding copy-elided: 0 AggregateCopy -> MUST NOT free `h.p`!
    assert_eq!(count_copies("read_only_elided"), 0);
    assert_eq!(count_frees("read_only_elided"), 0);

    // Escaping copy: keeps AggregateCopy, MUST NOT free.
    assert_eq!(count_copies("escaping_return"), 1);
    assert_eq!(count_frees("escaping_return"), 0);

    // Overwritten nested inner: outer block freed (1), overwritten `other` NOT freed
    // (AggregateCopy also runs on `other` entry/store, so >= 1 copies, exactly 1 free).
    assert!(count_copies("inner_overwritten") >= 1);
    assert_eq!(count_frees("inner_overwritten"), 1);

    // Whole local reassigned: MUST NOT free.
    assert_eq!(count_frees("whole_reassigned"), 0);
}

#[test]
fn changed_place_struct_copy_jit_execution_preserves_source_and_stays_bounded() {
    use simple_compiler::codegen::JitCompiler;
    use simple_compiler::{hir, mir};
    use simple_parser::Parser;

    let src = r#"
struct Inner:
    y: i64

struct P:
    x: i64
    inner: Inner

class H:
    p: P

fn plain(h: H) -> i64:
    var q = h.p
    q.x = 7
    q.x

fn plain_return(h: H) -> i64:
    var q = h.p
    q.x = 7
    return q.x

fn plain_nested(h: H) -> i64:
    var q = h.p
    q.x = 7
    q.inner.y = 9
    q.x + q.inner.y

fn main() -> i64:
    val h = H(p: P(x: 1, inner: Inner(y: 2)))
    var acc = 0
    var i = 0
    while i < 20000:
        acc = acc + plain(h) + plain_return(h) + plain_nested(h)
        i = i + 1
    # Verify h.p was never mutated or freed:
    acc * 100 + h.p.x * 10 + h.p.inner.y
"#;
    let ast = Parser::new(src).parse().expect("parse");
    let hir_mod = hir::lower(&ast).expect("hir");
    let mir_mod = mir::lower_to_mir_jit(&hir_mod).expect("mir");
    let mut jit = JitCompiler::new_static().expect("jit");
    jit.compile_module(&mir_mod).expect("compile");
    let got = unsafe { jit.call_i64_void("main").expect("exec") };
    // Each iteration adds 7 + 7 + 16 = 30; 20000 * 30 = 600000; h.p.x = 1, h.p.inner.y = 2.
    assert_eq!(got, 600000 * 100 + 12);
}

#[test]
fn value_struct_param_changed_field_copy_frees_inner_and_copy() {
    use simple_compiler::codegen::JitCompiler;
    use simple_compiler::hir::BinOp;
    use simple_compiler::mir::{CallTarget, MirInst};
    use simple_compiler::{hir, mir};
    use simple_parser::Parser;

    let src = r#"
struct P:
    x: i64
    y: i64

struct H:
    p: P

enum Tree:
    Leaf(p: P)
    Empty

fn plain(h: H) -> i64:
    var q = h.p
    q.x = 7
    q.x

fn plain_return(h: H) -> i64:
    var q = h.p
    q.x = 7
    return q.x

fn pat_match(t: Tree) -> i64:
    match t:
        case Tree.Leaf(mut r):
            r.x = 7
            r.x
        case Tree.Empty:
            0

fn main() -> i64:
    val h = H(p: P(x: 1, y: 2))
    val t = Tree.Leaf(p: P(x: 1, y: 2))
    var acc = 0
    var i = 0
    while i < 20000:
        acc = acc + plain(h) + plain_return(h) + pat_match(t)
        i = i + 1
    acc * 100 + h.p.x * 10 + h.p.y
"#;
    let ast = Parser::new(src).parse().expect("parse");
    let hir_mod = hir::lower(&ast).expect("hir");
    let mir_mod = mir::lower_to_mir(&hir_mod).expect("mir");
    for fname in ["plain", "plain_return"] {
        let f = mir_mod
            .functions
            .iter()
            .find(|f| f.name == fname)
            .unwrap_or_else(|| panic!("missing function {fname}"));
        let frees = f
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_free")))
            .count();
        let has_ptr_identity_check = f
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .any(|i| matches!(i, MirInst::BinOp { op: BinOp::Is, .. }));
        assert!(
            has_ptr_identity_check,
            "{fname} must compare param copy by pointer identity (BinOp::Is), not structural NotEq"
        );
        if fname == "plain" {
            assert_eq!(
                frees, 3,
                "{fname} must emit 3 rt_free calls (q copy + h.p inner entry copy + h outer entry copy); blocks: {:#?}",
                f.blocks
            );
        } else {
            assert!(
                frees >= 3,
                "{fname} must emit at least 3 rt_free calls (q copy + h.p inner entry copy + h outer entry copy), got {frees}; blocks: {:#?}",
                f.blocks
            );
        }
    }
    let pat_fn = mir_mod
        .functions
        .iter()
        .find(|f| f.name == "pat_match")
        .expect("missing pat_match");
    let pat_frees = pat_fn
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_free")))
        .count();
    assert_eq!(
        pat_frees, 1,
        "pat_match must emit 1 rt_free for mutated pattern copy `r`; blocks: {:#?}",
        pat_fn.blocks
    );
    let jit_mir = mir::lower_to_mir_jit(&hir_mod).expect("jit mir");
    let mut jit = JitCompiler::new_static().expect("jit");
    jit.compile_module(&jit_mir).expect("compile");
    let got = unsafe { jit.call_i64_void("main").expect("exec") };
    // 20000 * (7 + 7 + 7) = 420000; h.p.x = 1, h.p.y = 2.
    assert_eq!(got, 420000 * 100 + 12);
}
