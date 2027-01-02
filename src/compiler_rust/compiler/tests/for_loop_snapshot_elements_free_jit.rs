//! Regression tests for freeing `for`-loop entry-snapshot struct elements.
//!
//! Bug: doc/08_tracking/bug/db/seed_for_loop_entry_snapshot_elements_never_freed_2026-12-31.sdn
//!
//! `for m in h.l` with a body that may mutate `h.l` (or runs code that
//! writes, or that is unknown, such as `xs.map(f)`) snapshots both the array (`rt_array_copy`) and each value-
//! struct element (`emit_snapshot_struct_elements`). When `m` does not escape
//! the loop body (`mentions_are_scalar_or_text_field_reads` and no capture in
//! any outlined body), every copied element (and its deep-copied nested value-
//! struct fields, never shared text/array fields) must be freed on normal exit,
//! `break`, `return`, and BDD example return.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Item:
    x: i64
    name: text
    tags: [i64]
    inner: Inner

class Holder:
    items: [Item]

var hits = 0

fn inc(n: i64) -> i64:
    hits = hits + 1
    n + 1

# Case 1: body runs code that writes (`xs.map(inc)`), only scalar/text field reads on `m` -> MUST free copies
fn sum_with_hidden_call(h: Holder, xs: [i64]) -> i64:
    var total = 0
    for m in h.items:
        val ys = xs.map(inc)
        total = total + m.x + m.inner.v + m.name.len() + ys.len()
    total

# Case 2: early `break` on iteration 0, middle, or end -> MUST free all copied elements once
fn break_early(h: Holder, other: Holder, stop_at: i64) -> i64:
    var acc = 0
    var seen = 0
    for m in h.items:
        other.items[0].x = 999
        other.items[0].inner.v = 888
        if seen == stop_at:
            break
        acc = acc + m.x + m.inner.v
        seen = seen + 1
    acc

# Case 3: early `return` from inside loop -> MUST free all copied elements once
fn return_early(h: Holder, other: Holder, target: i64) -> i64:
    for m in h.items:
        other.items[0].x = 777
        if m.x == target:
            return m.x + m.inner.v + m.name.len()
    -1

# Case 4: nested loops with inner `break` -> inner frees inner snapshot, outer stays live until outer exits
fn nested_loops_inner_break(h1: Holder, h2: Holder, other1: Holder, other2: Holder) -> i64:
    var sum = 0
    for a in h1.items:
        other1.items[0].x = 555
        for b in h2.items:
            other2.items[0].x = 666
            sum = sum + a.x + b.x
            if b.x == 2:
                break
    sum

# Case 5: escaping loop variable (`out.push(m)`) -> MUST NOT free copies (zero UAF)
fn escaping_loop_var(h: Holder, other: Holder) -> [Item]:
    var out: [Item] = []
    for m in h.items:
        other.items[0].x = 444
        out.push(m)
    out

# Case 6: escaping nested value-struct field (`val q = m.inner`) -> MUST NOT free copies
fn escaping_inner_field(h: Holder, other: Holder) -> Inner:
    var saved = Inner(v: 0)
    for m in h.items:
        other.items[0].inner.v = 333
        saved = m.inner
    saved

# Case 7: closure mentioning `m.x` inside loop body -> MUST NOT free copies
fn escaping_via_lambda(h: Holder, other: Holder) -> fn() -> i64:
    var cb: fn() -> i64 = \: 0
    for m in h.items:
        other.items[0].x = 222
        cb = \: m.x
    cb

# Case 8: replacing nested value-struct field `m.inner = other` -> MUST NOT free copies (prevents freeing `other`)
fn replacing_inner_field(h: Holder, other: Holder, repl: Inner) -> i64:
    var sum = 0
    for m in h.items:
        other.items[0].x = 111
        m.inner = repl
        sum = sum + m.inner.v
    sum

# Case 9: lambda early return out of snapshotted `for` loop -> MUST free copies
fn lambda_early_return(h: Holder, other: Holder) -> i64:
    val f = \:
        for m in h.items:
            other.items[0].x = 888
            if m.x == 2:
                return m.x + m.inner.v
        0
    f()

fn make_holder() -> Holder:
    Holder(items: [
        Item(x: 1, name: "aa", tags: [10, 20], inner: Inner(v: 10)),
        Item(x: 2, name: "bbb", tags: [30], inner: Inner(v: 20)),
        Item(x: 3, name: "cccc", tags: [40, 50, 60], inner: Inner(v: 30)),
    ])

fn main() -> i64:
    # Empty list
    val empty_h = Holder(items: [])
    if sum_with_hidden_call(empty_h, [1, 2]) != 0: return 1

    # Normal exit with hidden call + source intact
    val h1 = make_holder()
    if sum_with_hidden_call(h1, [1, 2]) != (1 + 10 + 2 + 2) + (2 + 20 + 3 + 2) + (3 + 30 + 4 + 2): return 2
    if h1.items[0].name != "aa": return 3
    if h1.items[0].tags.len() != 2: return 4
    if h1.items[2].tags[2] != 60: return 5

    # Break at iteration 0
    val h2 = make_holder()
    if break_early(h2, h2, 0) != 0: return 6
    if h2.items[0].x != 999: return 7

    # Break in middle (iteration 1)
    val h3 = make_holder()
    if break_early(h3, h3, 1) != 11: return 8

    # Early return
    val h4 = make_holder()
    if return_early(h4, h4, 2) != 2 + 20 + 3: return 9
    if h4.items[0].x != 777: return 10

    # Nested loops with inner break
    val h5a = make_holder()
    val h5b = make_holder()
    # a in [1,2,3]; on a=1, b sees [1,2] and sets h5b.items[0].x=666;
    # on a=2 and a=3, b snapshots [666,2]:
    # (1+1)+(1+2) + (2+666)+(2+2) + (3+666)+(3+2) = 5 + 672 + 674 = 1351
    if nested_loops_inner_break(h5a, h5b, h5a, h5b) != 1351: return 11

    # Escaping loop var: returned items must retain pre-mutation snapshot values (no UAF)
    val h6 = make_holder()
    val escaped = escaping_loop_var(h6, h6)
    if escaped.len() != 3: return 12
    if escaped[0].x != 1: return 13
    if escaped[0].inner.v != 10: return 14
    if escaped[2].name != "cccc": return 15

    # Escaping nested value struct
    val h7 = make_holder()
    val saved_inner = escaping_inner_field(h7, h7)
    if saved_inner.v != 30: return 16

    # Escaping via lambda
    val h8 = make_holder()
    val cb = escaping_via_lambda(h8, h8)
    if cb() != 3: return 17

    # Replacing inner value-struct field keeps `repl` alive (no double-free/UAF)
    val h9 = make_holder()
    val repl = Inner(v: 77)
    if replacing_inner_field(h9, h9, repl) != 231: return 18
    if repl.v != 77: return 19

    # Lambda early return
    val h10 = make_holder()
    if lambda_early_return(h10, h10) != 22: return 20
    if h10.items[0].x != 888: return 21

    0
"#;

fn lower_jit_mir(source: &str) -> mir::MirModule {
    let ast = Parser::new(source).parse().expect("source must parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    let hir_module = lowerer.lower_module(&ast).expect("source must lower to HIR");
    mir::lower_to_mir_jit(&hir_module).expect("JIT MIR")
}

fn count_calls(m: &mir::MirModule, fn_name: &str, callee: &str) -> usize {
    let f = m
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("missing MIR function {fn_name}"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == callee))
        .count()
}

#[test]
fn mir_frees_snapshot_elements_only_when_non_escaping() {
    let m = lower_jit_mir(SOURCE);
    for fn_name in [
        "sum_with_hidden_call",
        "break_early",
        "return_early",
        "nested_loops_inner_break",
    ] {
        let frees = count_calls(&m, fn_name, "rt_free");
        assert!(
            frees > 0,
            "{fn_name}: non-escaping for-loop snapshot must free copied struct elements (rt_free count = {frees})"
        );
    }
    for fn_name in [
        "escaping_loop_var",
        "escaping_inner_field",
        "escaping_via_lambda",
        "replacing_inner_field",
    ] {
        let frees = count_calls(&m, fn_name, "rt_free");
        assert_eq!(
            frees, 0,
            "{fn_name}: escaping/mutated-inner for-loop variable must NOT free snapshot elements (rt_free count = {frees})"
        );
    }
    let lambda_frees = count_calls(&m, "lambda_early_return", "rt_free");
    assert!(
        lambda_frees > 0,
        "lambda_early_return: non-escaping for-loop snapshot inside lambda must free copied struct elements (rt_free count = {lambda_frees})"
    );
}

#[test]
fn jit_for_snapshot_element_release_matches_interpreter_and_has_no_uaf() {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let interp_src = format!("{SOURCE}\nmain = main()\n");
    let module = Parser::new(&interp_src).parse().expect("parse for interpreter");
    let interp_rc = interpreter::evaluate_module(&module.items).expect("run in interpreter");
    assert_eq!(interp_rc, 0, "interpreter failed at case {interp_rc}");

    let mir_module = lower_jit_mir(SOURCE);
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    let jit_rc = unsafe { jit.call_i64_void("main").expect("main must execute") };
    assert_eq!(jit_rc, 0, "JIT failed at case {jit_rc}");
}

#[cfg(target_os = "linux")]
fn current_rss_bytes() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            let kb: u64 = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            return kb * 1024;
        }
    }
    0
}

#[test]
fn jit_for_snapshot_repeated_loop_memory_stays_bounded() {
    // 2,000 elements x 64-byte structs (outer + nested value struct) x 1,000 rounds
    // = 2,000,000 copied elements (~256+ MB if leaked; stays bounded when freed).
    let leak_src = r#"
struct Inner:
    p: i64
    q: i64
    r: i64
    s: i64

struct Node:
    a: i64
    b: i64
    c: i64
    d: i64
    inner: Inner

class Holder:
    l: [Node]

var hits = 0

fn inc(x: i64) -> i64:
    hits = hits + 1
    x + 1

fn work(h: Holder, xs: [i64]) -> i64:
    var sum = 0
    for m in h.l:
        if m.a == -1:
            val ys = xs.map(inc)
            sum = sum + ys.len()
        sum = sum + m.a + m.inner.p
    sum

fn main() -> i64:
    var items: [Node] = []
    var i = 0
    while i < 2000:
        items.push(Node(a: i, b: i + 1, c: i + 2, d: i + 3, inner: Inner(p: i, q: 1, r: 2, s: 3)))
        i = i + 1
    val h = Holder(l: items)
    val xs = [1, 2]
    var round = 0
    var acc = 0
    while round < 1000:
        acc = acc + work(h, xs)
        round = round + 1
    if acc == 0:
        return 1
    0
"#;
    let mir_module = lower_jit_mir(leak_src);
    assert!(
        count_calls(&mir_module, "work", "rt_free") >= 2,
        "work must emit rt_free for both outer and nested value-struct snapshot copies"
    );
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    #[cfg(target_os = "linux")]
    let rss_before = current_rss_bytes();
    let rc = unsafe { jit.call_i64_void("main").expect("main must execute") };
    assert_eq!(rc, 0);
    #[cfg(target_os = "linux")]
    {
        let rss_after = current_rss_bytes();
        let growth_mb = rss_after.saturating_sub(rss_before) / (1024 * 1024);
        eprintln!(
            "2M outer+inner snapshot copies (4M allocations): RSS before={} MB, after={} MB, growth={} MB",
            rss_before / (1024 * 1024),
            rss_after / (1024 * 1024),
            growth_mb,
        );
        assert!(
            growth_mb < 32,
            "2M copied struct elements leaked memory: RSS grew by {growth_mb} MB (before={} MB, after={} MB)",
            rss_before / (1024 * 1024),
            rss_after / (1024 * 1024),
        );
    }
}
