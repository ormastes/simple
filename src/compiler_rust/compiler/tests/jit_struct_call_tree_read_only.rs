//! Site-J entry-copy elision across a store-free call tree
//! (`jit_struct_argument_call_cost_2026-12-01`).
//!
//! A non-`mut` value-struct parameter used to pay `AggregateCopy` (`rt_alloc`)
//! + `rt_free` on every call as soon as its body made ANY user `Call`, even
//! when it only forwarded the parameter to a read-only leaf (`wrap_at64`)
//! or branched between pure builtin reads and a read-only helper
//! (`js_string_unit_at` -> `_unit_at_marked` -> `_seek` / `_lead_width` /
//! `_decode_at`). `MirLowerer::compute_call_tree_read_only_params` proves a
//! whole call tree store-free on caller-visible memory and elides the copy.
//!
//! SABOTAGE CHECK: making `compute_call_tree_read_only_params` return an empty
//! map fails the `*_elides_entry_copy` tests; admitting a mutating, storing,
//! or parameter-returning callee fails the `*_keeps_entry_copy` tests and the
//! interpreter/JIT parity test.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::MirInst;
use simple_compiler::{hir, interpreter};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

struct I64Box:
    u: [i64]
    n: i64

struct Counter:
    n: i64
    tag: i64

var STASH: [Memo] = []
var SHARED: [Memo] = [Memo(content: "s", length: 3, inner: Inner(v: 4))]

fn make_box(n: i64) -> I64Box:
    I64Box(u: [10, 20, 30, 40], n: n)

fn make_memo(n: i64) -> Memo:
    Memo(content: "m", length: n, inner: Inner(v: n))

fn at64(b: I64Box, i: i64) -> i64:
    b.u[i]

fn wrap_at64(b: I64Box, i: i64) -> i64:
    at64(b, i)

fn arg_wrap() -> i64:
    wrap_at64(make_box(4), 2)

fn lead_width(b: i64) -> i64:
    if b < 128:
        return 1
    2

fn seek(s: Memo, index: i64) -> i64:
    var off = 0
    var u = 0
    while u < index:
        off = off + lead_width(s.content.byte_at(off))
        u = u + 1
    off

fn unit_at_marked(s: Memo, index: i64) -> i64:
    val pos = seek(s, index)
    s.content.byte_at(pos) as i64

fn unit_at(s: Memo, index: i64) -> i64:
    if index < 0 or index >= s.length:
        return -1
    if index % 2 == 0:
        return s.content.byte_at(index) as i64
    unit_at_marked(s, index)

fn helper(x: i64) -> i64:
    x + 1

fn reader(m: Memo) -> i64:
    helper(m.length) + m.inner.v

fn rec(m: Memo, n: i64) -> i64:
    if n == 0:
        return m.length
    rec(m, n - 1)

fn bump(c: Counter) -> i64:
    var local = c
    local.n = local.n + 1
    local.n + local.tag

fn mut_inner(mut c: Counter) -> i64:
    c.n = 99
    c.n

fn wrap_mut(c: Counter) -> i64:
    mut_inner(c)

fn relay(x: Memo) -> Memo:
    x

fn sink(m: Memo) -> i64:
    relay(m)
    0

fn store_global_index(m: Memo) -> i64:
    SHARED[0] = m
    m.length

fn wrap_store_global_index(m: Memo) -> i64:
    store_global_index(m)

fn scalar_storer(x: i64) -> i64:
    SHARED[0].length = x
    x

fn wrap_scalar_storer(m: Memo) -> i64:
    scalar_storer(m.length) + m.inner.v

fn local_alias_store(m: Memo) -> i64:
    var a = SHARED
    a[0] = m
    m.length

fn wrap_local_alias_store(m: Memo) -> i64:
    local_alias_store(m)

fn mut_array_field(mut b: I64Box, i: i64) -> i64:
    b.u[i] = 77
    b.u[i]

fn wrap_mut_array_field(b: I64Box, i: i64) -> i64:
    mut_array_field(b, i)

fn stash(m: Memo) -> i64:
    STASH.push(m)
    m.length

fn wrap_stash(m: Memo) -> i64:
    stash(m)
"#;

fn count_in(func_name: &str, pred: &dyn Fn(&MirInst) -> bool) -> usize {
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

fn is_copy(i: &MirInst) -> bool {
    matches!(i, MirInst::AggregateCopy { .. })
}

fn is_free(i: &MirInst) -> bool {
    matches!(i, MirInst::Call { target, .. } if target.name() == "rt_free")
}

#[test]
fn forwarding_and_read_only_call_tree_elides_entry_copy() {
    for f in [
        "at64",
        "wrap_at64",
        "lead_width",
        "seek",
        "unit_at_marked",
        "unit_at",
        "helper",
        "reader",
        "rec",
    ] {
        assert_eq!(count_in(f, &is_copy), 0, "{f} must elide its entry copy");
        assert_eq!(count_in(f, &is_free), 0, "{f} must not free a copy it never made");
    }
}

#[test]
fn caller_frees_fresh_temporary_through_elided_wrapper() {
    assert!(
        count_in("arg_wrap", &is_free) >= 1,
        "caller must still release the fresh `make_box(4)` temporary after `wrap_at64` returns"
    );
}

#[test]
fn mutating_storing_or_escaping_callees_keep_entry_copy() {
    // `mut_inner` and `mut_array_field` take `mut` parameters, which alias by
    // contract and never copy; their non-`mut` wrappers must keep their copy.
    for f in [
        "bump",
        "wrap_mut",
        "relay",
        "sink",
        "store_global_index",
        "wrap_store_global_index",
        "wrap_scalar_storer",
        "local_alias_store",
        "wrap_local_alias_store",
        "wrap_mut_array_field",
        "stash",
        "wrap_stash",
    ] {
        assert!(
            count_in(f, &is_copy) >= 1,
            "{f} must keep its entry copy when the callee may mutate, store, or keep the block"
        );
    }
}

const PARITY_SOURCE: &str = r#"
struct Inner:
    v: i64

struct Memo:
    content: text
    length: i64
    inner: Inner

struct I64Box:
    u: [i64]
    n: i64

struct Counter:
    n: i64
    tag: i64

var SHARED: [Memo] = [Memo(content: "abcd", length: 4, inner: Inner(v: 4))]

fn make_box(n: i64) -> I64Box:
    I64Box(u: [10, 20, 30, 40], n: n)

fn at64(b: I64Box, i: i64) -> i64:
    b.u[i]

fn wrap_at64(b: I64Box, i: i64) -> i64:
    at64(b, i)

fn unit_at_marked(s: Memo, index: i64) -> i64:
    val pos = seek(s, index)
    s.content.byte_at(pos) as i64

fn seek(s: Memo, index: i64) -> i64:
    var off = 0
    var u = 0
    while u < index:
        off = off + 1
        u = u + 1
    off

fn unit_at(s: Memo, index: i64) -> i64:
    if index < 0 or index >= s.length:
        return -1
    if index % 2 == 0:
        return s.content.byte_at(index) as i64
    unit_at_marked(s, index)

fn bump(c: Counter) -> i64:
    var local = c
    local.n = local.n + 1
    local.n + local.tag

fn mut_inner(mut c: Counter) -> i64:
    c.n = 99
    c.n

fn wrap_mut(c: Counter) -> i64:
    mut_inner(c)

fn mut_array_field(mut b: I64Box, i: i64) -> i64:
    b.u[i] = 77
    b.u[i]

fn wrap_mut_array_field(b: I64Box, i: i64) -> i64:
    mut_array_field(b, i)

fn main() -> i64:
    val b = make_box(4)
    if wrap_at64(b, 0) + wrap_at64(b, 1) + wrap_at64(b, 2) + wrap_at64(b, 3) != 100:
        return 1
    if b.u[0] != 10:
        return 2
    if wrap_mut_array_field(b, 1) != 77:
        return 3
    # Array fields inside a struct are shared handles (same as the baseline
    # seed and interpreter); scalar struct fields (`c.n` above) stay private.
    if b.u[1] != 77:
        return 4
    val s = Memo(content: "abcd", length: 4, inner: Inner(v: 4))
    if unit_at(s, 0) + unit_at(s, 1) + unit_at(s, 2) + unit_at(s, 3) != 97 + 98 + 99 + 100:
        return 5
    if unit_at(s, -1) != -1 or unit_at(s, 4) != -1:
        return 6
    val c = Counter(n: 10, tag: 100)
    if bump(c) != 111:
        return 7
    if c.n != 10:
        return 8
    if wrap_mut(c) != 99:
        return 9
    if c.n != 10:
        return 10
    0
"#;

fn run_interpreter() -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{PARITY_SOURCE}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit() -> i64 {
    let ast = Parser::new(PARITY_SOURCE).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = simple_compiler::mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn value_semantics_match_between_interpreter_and_static_jit() {
    let interpreted = run_interpreter();
    let jit = run_jit();
    assert_eq!(interpreted, 0, "interpreter failed at row {interpreted}");
    assert_eq!(jit, 0, "static Cranelift JIT failed at row {jit}");
    assert_eq!(jit, interpreted, "static Cranelift JIT diverged from the interpreter");
}
