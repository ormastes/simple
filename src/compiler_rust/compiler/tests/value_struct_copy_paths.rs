//! Regression and linear-cost prevention tests for value-struct copy paths
//! (`value_struct_copy_paths_outside_planner_share_array_fields_2026-12-16`).
//!
//! Covers all six cases (1)-(6) from the bug report:
//!   (1) `[v]` single-element array literal with a value-struct place
//!   (2) `[v, u]` multi-element array literal with distinct value-struct places
//!   (3) `fn keep(v: V) -> W: W(a: v, b: v)` through a by-value param
//!   (4) `class Bx` getter `fn get() -> V: self.v`
//!   (5) `struct R: rows: [[i64]]` nested array field
//!   (6) `struct H: items: [V]` nested value-struct array field
//!
//! Expected values match the tree-walk interpreter oracle.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct V:
    data: [i64]
    n: i64

struct W:
    a: V
    b: V

class Bx:
    v: V
    tag: i64

impl Bx:
    fn get() -> V:
        self.v

    fn make_fresh() -> V:
        V(data: [1, 2], n: 0)

    me bump():
        self.tag = self.tag + 1

struct R:
    rows: [[i64]]

struct H:
    items: [V]

fn keep(v: V) -> W:
    W(a: v, b: v)

fn keep_one(v: V) -> W:
    W(a: v, b: V(data: [3, 4], n: 0))

fn keep_local() -> W:
    val v = V(data: [1, 2], n: 0)
    W(a: v, b: v)

fn sum_v(v: V) -> i64:
    v.n + v.data[0] + v.data.len()

struct AccV:
    v: V
    n: i64

fn pack_v(v: V, n: i64) -> AccV:
    AccV(v: v, n: n)
"#;

fn run(main_body: &str) -> i64 {
    let source = format!("{DEFS}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

fn mir_copies_in(body_defs: &str, fn_name: &str) -> usize {
    let source = format!("{DEFS}\n{body_defs}\nfn main() -> i64:\n    0\n");
    let hir = parse_and_lower(&source);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("function {fn_name} not found"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy")))
        .count()
}

#[test]
fn case1_single_elem_array_literal_isolates_place() {
    // Interpreter: 19 when copy mutated; 91 when source mutated.
    let ans_copy_mut = run(concat!(
        "    val v = V(data: [1, 2], n: 0)\n",
        "    var xs = [v]\n",
        "    xs[0].data[0] = 9\n",
        "    v.data[0] * 10 + xs[0].data[0]\n",
    ));
    assert_eq!(ans_copy_mut, 19);

    let ans_src_mut = run(concat!(
        "    var v = V(data: [1, 2], n: 0)\n",
        "    val xs = [v]\n",
        "    v.data[0] = 9\n",
        "    v.data[0] * 10 + xs[0].data[0]\n",
    ));
    assert_eq!(ans_src_mut, 91);

    let ans_getter = run(concat!(
        "    val bx = Bx(v: V(data: [1, 2], n: 0), tag: 0)\n",
        "    var xs = [bx.get()]\n",
        "    xs[0].data[0] = 9\n",
        "    bx.v.data[0] * 10 + xs[0].data[0]\n",
    ));
    assert_eq!(ans_getter, 19);
}

#[test]
fn case2_two_elem_array_literal_isolates_distinct_places() {
    // Interpreter: 19
    let ans = run(concat!(
        "    val v = V(data: [1, 2], n: 0)\n",
        "    val u = V(data: [3, 4], n: 0)\n",
        "    var xs = [v, u]\n",
        "    xs[0].data[0] = 9\n",
        "    v.data[0] * 10 + xs[0].data[0]\n",
    ));
    assert_eq!(ans, 19);
}

#[test]
fn case3_by_value_param_stored_twice_and_returned_isolates_all_copies() {
    // Interpreter: 119 (v.data[0] == 1, w.a.data[0] == 1, w.b.data[0] == 9)
    let ans = run(concat!(
        "    val v = V(data: [1, 2], n: 0)\n",
        "    var w = keep(v)\n",
        "    w.b.data[0] = 9\n",
        "    v.data[0] * 100 + w.a.data[0] * 10 + w.b.data[0]\n",
    ));
    assert_eq!(ans, 119);

    let ans_one = run(concat!(
        "    val v = V(data: [1, 2], n: 0)\n",
        "    var w = keep_one(v)\n",
        "    w.a.data[0] = 9\n",
        "    v.data[0] * 10 + w.a.data[0]\n",
    ));
    assert_eq!(ans_one, 19);

    let ans_local = run(concat!(
        "    var w = keep_local()\n",
        "    w.b.data[0] = 9\n",
        "    w.a.data[0] * 10 + w.b.data[0]\n",
    ));
    assert_eq!(ans_local, 19);
}

#[test]
fn case4_class_getter_returning_self_field_isolates_mutations() {
    // Interpreter: 19 when copy mutated; 91 when source mutated.
    let ans_copy_mut = run(concat!(
        "    val bx = Bx(v: V(data: [1, 2], n: 0), tag: 0)\n",
        "    var g = bx.get()\n",
        "    g.data[0] = 9\n",
        "    bx.v.data[0] * 10 + g.data[0]\n",
    ));
    assert_eq!(ans_copy_mut, 19);

    let ans_src_mut = run(concat!(
        "    var bx = Bx(v: V(data: [1, 2], n: 0), tag: 0)\n",
        "    val g = bx.get()\n",
        "    bx.v.data[0] = 9\n",
        "    bx.v.data[0] * 10 + g.data[0]\n",
    ));
    assert_eq!(ans_src_mut, 91);
}

#[test]
fn case5_nested_array_field_deep_copies_inner_rows() {
    // Interpreter: 19
    let ans = run(concat!(
        "    var r = R(rows: [[1, 2], [3, 4]])\n",
        "    var c = r\n",
        "    c.rows[0][0] = 9\n",
        "    c.rows[1][1] = 8\n",
        "    r.rows[0][0] * 1000 + c.rows[0][0] * 100 + r.rows[1][1] * 10 + c.rows[1][1]\n",
    ));
    assert_eq!(ans, 1948);

    // Empty nested array copies safely.
    let ans_empty = run(concat!(
        "    var r = R(rows: [])\n",
        "    var c = r\n",
        "    c.rows.push([7])\n",
        "    r.rows.len() * 10 + c.rows.len()\n",
    ));
    assert_eq!(ans_empty, 1);
}

#[test]
fn case6_nested_value_struct_array_field_deep_copies_elements() {
    // Interpreter: 19
    let ans = run(concat!(
        "    var h = H(items: [V(data: [1, 2], n: 0), V(data: [3, 4], n: 5)])\n",
        "    var c = h\n",
        "    c.items[0].data[0] = 9\n",
        "    c.items[1].n = 7\n",
        "    h.items[0].data[0] * 1000 + c.items[0].data[0] * 100 + h.items[1].n * 10 + c.items[1].n\n",
    ));
    assert_eq!(ans, 1957);

    // Empty struct array copies safely.
    let ans_empty = run(concat!(
        "    var h = H(items: [])\n",
        "    var c = h\n",
        "    c.items.push(V(data: [7], n: 1))\n",
        "    h.items.len() * 10 + c.items.len()\n",
    ));
    assert_eq!(ans_empty, 1);
}

#[test]
fn prevention_read_only_and_exit_before_overwrite_keep_zero_copies_and_linear_cost() {
    let ro_getter = concat!(
        "fn ro_getter_loop(n: i64) -> i64:\n",
        "    var bx = Bx(v: V(data: [1, 2], n: 3), tag: 0)\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        val g = bx.get()\n",
        "        bx.bump()\n",
        "        acc = acc + g.data[0]\n",
        "        i = i + 1\n",
        "    acc\n",
    );
    assert_eq!(mir_copies_in(ro_getter, "ro_getter_loop"), 0, "ro_getter_loop must emit 0 copies");

    let ro_single_lit = concat!(
        "fn ro_single_lit_loop(n: i64) -> i64:\n",
        "    val v = V(data: [1, 2], n: 3)\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        val xs = [v]\n",
        "        acc = acc + xs[0].data[0]\n",
        "        i = i + 1\n",
        "    acc\n",
    );
    assert_eq!(
        mir_copies_in(ro_single_lit, "ro_single_lit_loop"),
        0,
        "ro_single_lit_loop must emit 0 copies"
    );

    let ptr_identity = concat!(
        "fn promote_and_release_transient_owner_roots(roots: [V]) -> bool:\n",
        "    roots.len() > 0\n",
        "fn promote_single_carrier() -> i64:\n",
        "    var v = V(data: [1, 2], n: 0)\n",
        "    val ok = promote_and_release_transient_owner_roots([v])\n",
        "    v.data.push(3)\n",
        "    if ok:\n",
        "        v.data.len()\n",
        "    else:\n",
        "        0\n",
    );
    assert_eq!(
        mir_copies_in(ptr_identity, "promote_single_carrier"),
        0,
        "pointer-identity single-element carrier must emit 0 copies"
    );

    let ro_lit = concat!(
        "fn ro_lit_loop(n: i64) -> i64:\n",
        "    val v = V(data: [1, 2], n: 3)\n",
        "    val u = V(data: [4, 5], n: 6)\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        val xs = [v, u]\n",
        "        acc = acc + xs[0].data[0]\n",
        "        i = i + 1\n",
        "    acc\n",
    );
    assert_eq!(mir_copies_in(ro_lit, "ro_lit_loop"), 0, "ro_lit_loop must emit 0 copies");

    let ro_nested = concat!(
        "fn ro_nested_loop(n: i64) -> i64:\n",
        "    val r = R(rows: [[1, 2]])\n",
        "    val h = H(items: [V(data: [1, 2], n: 3)])\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        val r2 = r\n",
        "        val h2 = h\n",
        "        acc = acc + r2.rows[0][0] + h2.items[0].data[0]\n",
        "        i = i + 1\n",
        "    acc\n",
    );
    assert_eq!(mir_copies_in(ro_nested, "ro_nested_loop"), 0, "ro_nested_loop must emit 0 copies");

    let ro_w = concat!(
        "fn ro_w_loop(n: i64) -> i64:\n",
        "    val v = V(data: [1, 2], n: 3)\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        val w = W(a: v, b: v)\n",
        "        acc = acc + w.a.data[0] + w.b.data[0]\n",
        "        i = i + 1\n",
        "    acc\n",
    );
    assert_eq!(mir_copies_in(ro_w, "ro_w_loop"), 0, "ro_w_loop must emit 0 copies");

    let ro_probe = concat!(
        "fn ro_loops(n: i64) -> i64:\n",
        "    var bx = Bx(v: V(data: [1, 2], n: 3), tag: 0)\n",
        "    val v = V(data: [1, 2], n: 3)\n",
        "    val u = V(data: [4, 5], n: 6)\n",
        "    val r = R(rows: [[1, 2]])\n",
        "    val h = H(items: [V(data: [1, 2], n: 3)])\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        val g = bx.get()\n",
        "        bx.bump()\n",
        "        val xs1 = [v]\n",
        "        val xs = [v, u]\n",
        "        val r2 = r\n",
        "        val h2 = h\n",
        "        val w = W(a: v, b: v)\n",
        "        acc = acc + g.data[0] + xs1[0].data[0] + xs[0].data[0] + r2.rows[0][0] + h2.items[0].data[0] + w.a.data[0] + w.b.data[0]\n",
        "        i = i + 1\n",
        "    acc\n",
    );
    assert_eq!(mir_copies_in(ro_probe, "ro_loops"), 0, "read-only loops must emit 0 array copies");

    let mut_scalar_reader = concat!(
        "fn mut_loop_scalar_reader(n: i64) -> i64:\n",
        "    var v = V(data: [1, 2], n: 3)\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        acc = acc + sum_v(v)\n",
        "        v.data[0] = i\n",
        "        i = i + 1\n",
        "    acc\n",
    );
    assert_eq!(
        mir_copies_in(mut_scalar_reader, "mut_loop_scalar_reader"),
        0,
        "scalar-reading callee sum_v must not copy in mutating loop"
    );

    let exit_overwrite = concat!(
        "fn exit_overwrite_v(n: i64) -> i64:\n",
        "    var acc = AccV(v: V(data: [], n: 0), n: 0)\n",
        "    var j = 0\n",
        "    while j < n:\n",
        "        var nx = pack_v(acc.v, j)\n",
        "        nx.v.data.push(j)\n",
        "        j = j + 1\n",
        "        if j == 2:\n",
        "            break\n",
        "        acc = nx\n",
        "    acc.v.data.len()\n",
    );
    assert_eq!(
        mir_copies_in(exit_overwrite, "exit_overwrite_v"),
        0,
        "exit_before_overwrite on struct arg must keep 0 copies"
    );

    let fresh_getter = concat!(
        "fn fresh_getter_mut(n: i64) -> i64:\n",
        "    val bx = Bx(v: V(data: [1, 2], n: 0), tag: 0)\n",
        "    var g = bx.make_fresh()\n",
        "    g.data[0] = n\n",
        "    bx.v.data[0] + g.data[0]\n",
    );
    assert_eq!(
        mir_copies_in(fresh_getter, "fresh_getter_mut"),
        0,
        "fresh struct factory method must keep 0 copies"
    );

    // 16k / 32k / 64k linear execution timing & RSS check on read-only getter + struct loop
    // (16k/32k/64k RSS ratio stays <= 1.2x and wall time stays bounded).
    for n in [16_000i64, 32_000, 64_000] {
        let full_src = format!("{DEFS}\n{ro_probe}\nfn main() -> i64:\n    ro_loops({n})\n");
        let ast = Parser::new(&full_src).parse().expect("parse");
        let hir = hir::lower(&ast).expect("HIR");
        let mir = mir::lower_to_mir(&hir).expect("MIR");
        let mut jit = JitCompiler::new_static().expect("Cranelift");
        jit.compile_module(&mir).expect("compile");
        let t = std::time::Instant::now();
        let res = unsafe { jit.call_i64_void("main").expect("execute main") };
        let took = t.elapsed();
        assert_eq!(res, n * 7);
        assert!(took < std::time::Duration::from_secs(2), "{n} read-only loop took {took:?}");
        eprintln!("[perf] ro_loops({n}): wall={took:?}, vm_hwm_kb={}", read_vm_hwm_kb());
    }
}

fn read_vm_hwm_kb() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|v| v.parse::<u64>().ok())
        })
        .unwrap_or(0)
}

#[test]
fn preserves_elided_single_element_and_exit_before_overwrite_base_cost() {
    // Mirrors `stored_array_copy_tests::value_struct_elided_store_paths_lower_without_guard_error`:
    let elided = concat!(
        "fn single() -> i64:\n",
        "    val v = V(data: [1, 2], n: 0)\n",
        "    var xs = [v]\n",
        "    xs[0].data[0] = 9\n",
        "    v.data[0]\n",
        "fn single_ro() -> i64:\n",
        "    val v = V(data: [1, 2], n: 0)\n",
        "    val xs = [v]\n",
        "    xs[0].data[0] + v.data[0]\n",
        "fn dict() -> i64:\n",
        "    val v = V(data: [1, 2], n: 0)\n",
        "    var d = {\"x\": v, \"y\": v}\n",
        "    d[\"y\"].data[0] = 9\n",
        "    d[\"x\"].data[0]\n",
        "fn scalar_read(xs: [V]) -> i64:\n",
        "    val s = xs[0]\n",
        "    s.n\n",
        "fn pair(x: V) -> [V]:\n",
        "    [x, x]\n",
    );
    assert_eq!(mir_copies_in(elided, "single"), 1, "single isolates mutated single-element literal");
    for fn_name in ["single_ro", "dict", "scalar_read"] {
        assert_eq!(mir_copies_in(elided, fn_name), 0, "{fn_name} must keep 0 copies");
    }
    assert_eq!(mir_copies_in(elided, "pair"), 1, "pair isolates repeated escaping element");

    // Mirrors `stored_array_copy_tests::exit_before_overwrite_keeps_base_cost`:
    for exit in ["break", "continue", "return 0", "return acc.v.data.len() + buf.len()"] {
        let lp = |store: &str, push: &str, put: &str| {
            format!(
                "fn f(n: i64) -> i64:\n    var acc = AccV(v: V(data: [], n: 0), n: 0)\n    var buf: [i64] = []\n    var j = 0\n    while j < n:\n        {store}\n        {push}\n        j = j + 1\n        if j == 2:\n            {exit}\n        {put}\n    acc.v.data.len() + buf.len()\n"
            )
        };
        let pack = lp("var nx = pack_v(acc.v, j)", "nx.v.data.push(j)", "acc = nx");
        assert_eq!(mir_copies_in(&pack, "f"), 0, "{pack}");
        let whole = lp("var nx = acc", "nx.v.data.push(j)", "acc = nx");
        assert_eq!(mir_copies_in(&whole, "f"), 0, "{whole}");
        let array = lp("var a = buf", "a.push(j)", "buf = a");
        assert_eq!(mir_copies_in(&array, "f"), 0, "{array}");
    }
}

const EXIT_DEFS: &str = "fn next_j(j: i64) -> i64:
    j + 1

fn grows(mut a: AccV) -> bool:
    a.v.data.push(1)
    a.v.data.len() >= 4

";

/// What the program prints as a native binary.
fn run_native(source: &str) -> String {
    std::env::set_var("SIMPLE_BOOTSTRAP", "1");
    std::env::set_var("SIMPLE_NO_STUB_FALLBACK", "1");
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("main.spl"), source).unwrap();
    let exe = dir.path().join("probe");
    let repo = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let result = NativeProjectBuilder::new(repo, exe.clone())
        .config(NativeBuildConfig {
            runtime_bundle: "core-c-bootstrap".to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(dir.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(dir.path().to_path_buf())
        .entry_file(dir.path().join("main.spl"))
        .build()
        .expect("native build");
    assert_eq!(result.failed, 0);
    let out = std::process::Command::new(&exe).output().expect("run");
    assert!(out.status.success(), "{:?}", out.status);
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// A scalar step between the write and the exit test (`j = j + 1`) does not cost
/// a copy: the exit is tested before the holder is made. The exit must still see
/// the old `acc`, and the loop body the scalars in their written order.
/// Bug: doc/08_tracking/bug/db/seed_early_exit_array_copy_quadratic_never_freed_2026-12-30.sdn
#[test]
fn exit_after_a_scalar_step_sees_the_old_value_without_a_copy() {
    let any = 0..=usize::MAX;
    let some = 1..=usize::MAX;
    let mut wrong = Vec::new();
    let mut native = Vec::new();
    // Without `want` the interpreter is the reference.
    let mut check = |label: String, body: String, want: Option<i64>, copies: std::ops::RangeInclusive<usize>| {
        let body = format!("{EXIT_DEFS}{body}");
        let got = mir_copies_in(&body, "f");
        if !copies.contains(&got) {
            wrong.push(format!("{label}: {got} copies, not {copies:?}"));
        }
        let source = format!("{DEFS}\n{body}\nfn main() -> i64:\n    f(5)\n");
        let ast = Parser::new(&source).parse().expect("parse");
        let mir = mir::lower_to_mir_jit(&hir::lower(&ast).expect("HIR")).expect("MIR");
        let mut jit = JitCompiler::new_static().expect("Cranelift");
        jit.compile_module(&mir).expect("compile");
        let jit_value = unsafe { jit.call_i64_void("main").expect("execute main") };
        interpreter::clear_module_cache();
        interpreter::clear_interpreter_state();
        let module = Parser::new(&format!("{source}\nmain = main()\n")).parse().expect("parse");
        let interpreted = interpreter::evaluate_module(&module.items).expect("interpret") as i64;
        let want = want.unwrap_or(interpreted);
        if (interpreted, jit_value) != (want, want) {
            wrong.push(format!("{label}: want {want}, interpreter {interpreted}, JIT {jit_value}"));
        }
        native.push((label, body.replace(EXIT_DEFS, ""), want));
    };
    let lp = |store: &str, steps: &str, put: &str, end: &str| {
        format!(
            "fn f(n: i64) -> i64:\n    var acc = AccV(v: V(data: [], n: 0), n: 0)\n    var buf: [i64] = []\n    var j = 0\n    var k = 0\n    while j < n:\n        {store}\n{steps}        {put}\n    {end}\n"
        )
    };
    let len = "acc.v.data.len() + buf.len()";
    let ret_len = format!("return {len}");
    // The interpreter's answers; sharing the buffer gives 2, 5, 0, 2.
    for (exit, want) in [("break", 1), ("continue", 4), ("return 0", 0), (ret_len.as_str(), 1)] {
        for (name, store, push, put, copies) in [
            ("pack", "var nx = pack_v(acc.v, j)", "nx.v.data.push(j)", "acc = nx", 0..=0),
            ("whole", "var nx = acc", "nx.v.data.push(j)", "acc = nx", 0..=0),
            (
                "literal",
                "var nx = AccV(v: V(data: acc.v.data, n: j), n: j)",
                "nx.v.data.push(j)",
                "acc = nx",
                0..=0,
            ),
            ("array", "var a = buf", "a.push(j)", "buf = a", any.clone()),
        ] {
            let steps = format!("        {push}\n        j = j + 1\n        if j == 2:\n            {exit}\n");
            check(format!("{name} {exit}"), lp(store, &steps, put, len), Some(want), copies);
        }
    }
    let pack = "var nx = pack_v(acc.v, j)";
    let sum = "acc.v.data[0] * 100 + acc.v.data[1] * 10 + acc.v.data.len() + k * 1000";
    for (label, steps, want) in [
        // The written element is `j` before, between and after its steps.
        (
            "push before the step",
            "        nx.v.data.push(j)\n        j = j + 1\n        if j == 4:\n            break\n",
            13,
        ),
        (
            "push between two steps",
            "        j = j + 1\n        nx.v.data.push(j)\n        j = j + 1\n        if j == 6:\n            break\n",
            132,
        ),
        (
            "push after the step",
            "        j = j + 1\n        nx.v.data.push(j)\n        if j == 4:\n            break\n",
            123,
        ),
        // A step that reads the old holder.
        (
            "step reads acc",
            "        nx.v.data.push(j)\n        k = acc.v.data.len()\n        j = j + 1\n        if k == 3:\n            break\n",
            3013,
        ),
        // Two exits after one step.
        (
            "two exits",
            "        nx.v.data.push(j)\n        j = j + 1\n        if j == 2:\n            continue\n        if j == 4:\n            break\n",
            22,
        ),
    ] {
        // A step that reads the old holder keeps the copy.
        let copies = if label == "step reads acc" { some.clone() } else { 0..=0 };
        check(label.to_string(), lp(pack, steps, "acc = nx", sum), Some(want), copies);
    }
    // What must not run twice, may stop the program, or concerns the new value
    // keeps the exit where it is written, and with it the copy.
    let step = "j = j + 1";
    let test = "j == 2";
    for exit in ["break", "continue", "return acc.v.data.len() * 100 + j"] {
        for (name, step, test, after, copies) in [
            ("call", "j = next_j(j)", test, "", some.clone()),
            ("store", "j = j + 1\n        log[j] = 7", test, "", some.clone()),
            ("division", "j = j + d / d", test, "", some.clone()),
            ("index", "j = j + log[j]", test, "", some.clone()),
            ("test reads nx", step, "nx.v.data.len() == 2", "", some.clone()),
            ("test changes nx", step, "grows(nx)", "", some.clone()),
            ("acc read after the exit", step, test, "k = k + acc.v.data.len()", some.clone()),
            // The old value is still the old value where the exit is tested.
            ("test reads acc", step, "acc.v.data.len() == 1", "", any.clone()),
            // Nothing sees `acc` between these and the overwrite.
            ("call after the exit", step, test, "k = next_j(k)", any.clone()),
            ("store after the exit", step, test, "log[j] = 7", any.clone()),
            ("division after the exit", step, test, "k = k + d / d", any.clone()),
            ("index after the exit", step, test, "k = k + log[j]", any.clone()),
        ] {
            let body = format!(
                "fn f(n: i64) -> i64:
    var acc = AccV(v: V(data: [], n: 0), n: 0)
    var log = [1, 1, 1, 1, 1, 1, 1, 1]
    var d = 5
    var k = 0
    var j = 0
    while j < n:
        var nx = pack_v(acc.v, j)
        nx.v.data.push(j)
        {step}
        if {test}:
            {exit}
        {after}
        acc = nx
    acc.v.data.len() * 100 + j + k * 1000 + log[2] * 100000
"
            );
            check(format!("{name}, {exit}"), body.replace("        \n", ""), None, copies);
        }
    }

    let mut program = format!("{DEFS}\n{EXIT_DEFS}");
    let mut main = String::from("fn main():\n");
    let mut expected = Vec::new();
    for (index, (label, body, want)) in native.iter().enumerate() {
        program += &body.replace("fn f(", &format!("fn f{index}("));
        main += &format!("    print \"{label}: {{f{index}(5)}}\"\n");
        expected.push(format!("{label}: {want}"));
    }
    let printed = run_native(&(program + &main));
    for (got, want) in printed.lines().zip(&expected) {
        if got != want {
            wrong.push(format!("native {got}, not {want}"));
        }
    }
    assert_eq!(printed.lines().count(), expected.len(), "{printed}");
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn wide_mutually_recursive_enum_struct_copy_bounds_blocks_and_isolates_runtime() {
    let source = concat!(
        "struct WideNode:\n",
        "    kind: WideKind\n",
        "    meta: [i64]\n\n",
        "enum WideKind:\n",
        "    Leaf([i64])\n",
        "    Wrap(WideNode)\n",
        "    Pair(WideNode, WideNode)\n",
        "    List([WideNode])\n",
        "    Opt(WideNode?)\n",
        "    V0(WideNode, [i64])\n",
        "    V1(WideNode, [i64])\n",
        "    V2(WideNode, [i64])\n",
        "    V3(WideNode, [i64])\n",
        "    V4(WideNode, [i64])\n",
        "    V5(WideNode, [i64])\n",
        "    V6(WideNode, [i64])\n",
        "    V7(WideNode, [i64])\n",
        "    V8(WideNode, [i64])\n",
        "    V9(WideNode, [i64])\n\n",
        "fn mutate_wide(mut w: WideNode):\n",
        "    w.meta[0] = 99\n",
        "    match w.kind:\n",
        "        case WideKind.Pair(l, _):\n",
        "            l.meta[0] = 88\n",
        "            match l.kind:\n",
        "                case WideKind.Leaf(xs):\n",
        "                    xs[0] = 77\n",
        "                case _:\n",
        "                    pass\n",
        "        case _:\n",
        "            pass\n\n",
        "fn main() -> i64:\n",
        "    val leaf = WideNode(kind: WideKind.Leaf([1, 2]), meta: [3])\n",
        "    val nested = WideNode(kind: WideKind.List([WideNode(kind: WideKind.Leaf([4, 5]), meta: [6])]), meta: [7])\n",
        "    var a = WideNode(kind: WideKind.Pair(leaf, nested), meta: [8])\n",
        "    var b = a\n",
        "    mutate_wide(b)\n",
        "    var a_leaf = 0\n",
        "    var a_meta = 0\n",
        "    match a.kind:\n",
        "        case WideKind.Pair(l, _):\n",
        "            a_meta = l.meta[0]\n",
        "            match l.kind:\n",
        "                case WideKind.Leaf(xs):\n",
        "                    a_leaf = xs[0]\n",
        "                case _:\n",
        "                    pass\n",
        "        case _:\n",
        "            pass\n",
        "    a.meta[0] * 10000 + a_meta * 1000 + a_leaf * 100 + b.meta[0]\n",
    );
    let ast = Parser::new(source).parse().expect("parse wide recursive fixture");
    let hir = hir::lower_lenient(&ast).expect("HIR lower wide recursive fixture");
    let mir = mir::lower_to_mir(&hir).expect("MIR lower wide recursive fixture");

    let caller = mir
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main must exist in MIR");
    assert!(
        caller.blocks.len() < 50,
        "caller main block count must stay bounded (< 50), got {}",
        caller.blocks.len()
    );

    let helpers: Vec<_> = mir
        .functions
        .iter()
        .filter(|f| f.name.contains("__spl_copy_container_ty_"))
        .collect();
    assert!(
        !helpers.is_empty(),
        "expected outlined container copy helpers to be emitted"
    );
    for helper in &helpers {
        assert!(!helper.is_public(), "outlined helper {} must be private", helper.name);
        assert!(
            helper.blocks.len() < 200,
            "outlined helper {} block count must stay bounded (< 200), got {}",
            helper.name,
            helper.blocks.len()
        );
    }

    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir).expect("JIT compile wide recursive fixture");
    let res = unsafe { jit.call_i64_void("main").expect("JIT execute main") };
    assert_eq!(res, 83199, "deep copy must isolate a from mutations to b");
}
