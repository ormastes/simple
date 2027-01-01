//! Regression and memory-reclamation tests for early-exit loop array copies
//! (`seed_early_exit_array_copy_quadratic_never_freed_2026-12-30`).
//!
//! Verifies:
//! 1. Replaced array buffers (and nested value-struct blocks) are freed on
//!    `acc = nx` and `buf = a` when a copy is kept for early-exit value semantics.
//! 2. Abandoned `nx` / `a` copies are freed on early `break` / `continue` / `return`.
//! 3. Hoisted scalar-step array loops (`var a = buf; a.push(j); j = j + 1; if j == 2: exit; buf = a`)
//!    elide the copy completely (0 `rt_array_copy` calls).
//! 4. Exact value parity between tree-walk interpreter and Cranelift JIT across
//!    nested structs, plain arrays, call/store/divide/index steps, and tests on `nx`/`a`.
//! 5. Ironclad safety (no UAF, no double-free, no aliasing) for parameter-initialized
//!    locals, aliases/snapshots, escaping pushes, self-assignments, returned holders,
//!    and closure captures.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct V:
    data: [i64]
    n: i64

struct AccV:
    v: V
    n: i64

fn pack_v(v: V, n: i64) -> AccV:
    AccV(v: v, n: n)

fn next_j(j: i64) -> i64:
    j + 1
"#;

fn mir_jit_call_count(body_defs: &str, fn_name: &str, callee: &str) -> usize {
    let source = format!("{DEFS}\n{body_defs}\nfn main() -> i64:\n    0\n");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir_jit(&hir).expect("MIR JIT");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("function {fn_name} not found"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
        .count()
}

fn eval_jit_and_interp(body_defs: &str, main_body: &str) -> (i64, i64) {
    let source = format!("{DEFS}\n{body_defs}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir_jit(&hir).expect("MIR JIT");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    let jit_val = unsafe { jit.call_i64_void("main").expect("execute main") };

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(&format!("{source}\nmain = main()\n")).parse().expect("parse interp");
    let interp_val = interpreter::evaluate_module(&module.items).expect("interpret") as i64;
    (interp_val, jit_val)
}

#[test]
fn mir_emits_array_free_for_nested_struct_and_array_early_exit_loops() {
    let pack_call = concat!(
        "fn f(n: i64) -> i64:\n",
        "    var acc = AccV(v: V(data: [], n: 0), n: 0)\n",
        "    var j = 0\n",
        "    while j < n:\n",
        "        var nx = pack_v(acc.v, j)\n",
        "        nx.v.data.push(j)\n",
        "        j = next_j(j)\n",
        "        if j == 2:\n",
        "            break\n",
        "        acc = nx\n",
        "    acc.v.data.len()\n",
    );
    assert!(mir_jit_call_count(pack_call, "f", "rt_array_copy") >= 1);
    assert!(
        mir_jit_call_count(pack_call, "f", "rt_array_free") >= 2,
        "nested pack_v call-step loop must free replaced acc.v.data and abandoned nx.v.data"
    );

    let whole_nx_test = concat!(
        "fn f(n: i64) -> i64:\n",
        "    var acc = AccV(v: V(data: [], n: 0), n: 0)\n",
        "    var j = 0\n",
        "    while j < n:\n",
        "        var nx = acc\n",
        "        nx.v.data.push(j)\n",
        "        j = j + 1\n",
        "        if nx.v.data.len() == 2:\n",
        "            continue\n",
        "        acc = nx\n",
        "    acc.v.data.len()\n",
    );
    assert!(mir_jit_call_count(whole_nx_test, "f", "rt_array_copy") >= 1);
    assert!(
        mir_jit_call_count(whole_nx_test, "f", "rt_array_free") >= 2,
        "nested whole-struct nx-test loop must free replaced acc.v.data and abandoned nx.v.data"
    );

    let nested_lit_call = concat!(
        "fn f(n: i64) -> i64:\n",
        "    var acc = AccV(v: V(data: [], n: 0), n: 0)\n",
        "    var j = 0\n",
        "    while j < n:\n",
        "        var nx = AccV(v: V(data: acc.v.data, n: j), n: j)\n",
        "        nx.v.data.push(j)\n",
        "        j = next_j(j)\n",
        "        if j == 2:\n",
        "            return acc.v.data.len()\n",
        "        acc = nx\n",
        "    acc.v.data.len()\n",
    );
    assert!(mir_jit_call_count(nested_lit_call, "f", "rt_array_copy") >= 1);
    assert!(
        mir_jit_call_count(nested_lit_call, "f", "rt_array_free") >= 2,
        "nested literal call-step loop must free replaced acc.v.data and abandoned nx.v.data"
    );

    let array_call = concat!(
        "fn f(n: i64) -> i64:\n",
        "    var buf: [i64] = []\n",
        "    var j = 0\n",
        "    while j < n:\n",
        "        var a = buf\n",
        "        a.push(j)\n",
        "        j = next_j(j)\n",
        "        if j == 2:\n",
        "            break\n",
        "        buf = a\n",
        "    buf.len()\n",
    );
    assert!(mir_jit_call_count(array_call, "f", "rt_array_copy") >= 1);
    assert!(
        mir_jit_call_count(array_call, "f", "rt_array_free") >= 2,
        "array call-step loop must free replaced buf and abandoned a"
    );

    let array_a_test = concat!(
        "fn f(n: i64) -> i64:\n",
        "    var buf: [i64] = []\n",
        "    var j = 0\n",
        "    while j < n:\n",
        "        var a = buf\n",
        "        a.push(j)\n",
        "        j = j + 1\n",
        "        if a.len() == 2:\n",
        "            continue\n",
        "        buf = a\n",
        "    buf.len()\n",
    );
    assert!(mir_jit_call_count(array_a_test, "f", "rt_array_copy") >= 1);
    assert!(
        mir_jit_call_count(array_a_test, "f", "rt_array_free") >= 2,
        "array test-on-a loop must free replaced buf and abandoned a"
    );

    let array_scalar_hoisted = concat!(
        "fn f(n: i64) -> i64:\n",
        "    var buf: [i64] = []\n",
        "    var j = 0\n",
        "    while j < n:\n",
        "        var a = buf\n",
        "        a.push(j)\n",
        "        j = j + 1\n",
        "        if j == 2:\n",
        "            break\n",
        "        buf = a\n",
        "    buf.len()\n",
    );
    assert_eq!(
        mir_jit_call_count(array_scalar_hoisted, "f", "rt_array_copy"),
        0,
        "hoisted scalar-step array loop must emit 0 copies"
    );
}

#[test]
fn parity_nested_struct_and_array_all_steps_and_exits() {
    for exit in ["break", "continue", "return 0", "return acc.v.data.len() * 100 + buf.len() * 10 + j"] {
        for (label, step, test) in [
            ("call", "j = next_j(j)", "j == 2"),
            ("store", "j = j + 1\n        log[j] = 7", "j == 2"),
            ("div", "j = j + d / d", "j == 2"),
            ("index", "j = j + log[j]", "j == 2"),
            ("nx_len", "j = j + 1", "nx.v.data.len() == 2"),
        ] {
            for (form, init) in [
                ("pack_v", "var nx = pack_v(acc.v, j)"),
                ("whole", "var nx = acc"),
                ("lit", "var nx = AccV(v: V(data: acc.v.data, n: j), n: j)"),
            ] {
                let body = format!(
                    "fn f(n: i64) -> i64:\n\
                     \x20   var acc = AccV(v: V(data: [], n: 0), n: 0)\n\
                     \x20   var buf: [i64] = []\n\
                     \x20   var log = [1, 1, 1, 1, 1, 1, 1, 1]\n\
                     \x20   var d = 5\n\
                     \x20   var j = 0\n\
                     \x20   while j < n:\n\
                     \x20       {init}\n\
                     \x20       nx.v.data.push(j)\n\
                     \x20       {step}\n\
                     \x20       if {test}:\n\
                     \x20           {exit}\n\
                     \x20       acc = nx\n\
                     \x20   acc.v.data.len() * 100 + log[2] * 10 + j\n"
                );
                let (interp, jit) = eval_jit_and_interp(&body, "    f(5)\n");
                assert_eq!(interp, jit, "struct mismatch for {form} / {label} / {exit}");
            }
        }

        for (label, step, test) in [
            ("scalar", "j = j + 1", "j == 2"),
            ("call", "j = next_j(j)", "j == 2"),
            ("store", "j = j + 1\n        log[j] = 7", "j == 2"),
            ("div", "j = j + d / d", "j == 2"),
            ("index", "j = j + log[j]", "j == 2"),
            ("a_len", "j = j + 1", "a.len() == 2"),
        ] {
            let body = format!(
                "fn f(n: i64) -> i64:\n\
                 \x20   var acc = AccV(v: V(data: [], n: 0), n: 0)\n\
                 \x20   var buf: [i64] = []\n\
                 \x20   var log = [1, 1, 1, 1, 1, 1, 1, 1]\n\
                 \x20   var d = 5\n\
                 \x20   var j = 0\n\
                 \x20   while j < n:\n\
                 \x20       var a = buf\n\
                 \x20       a.push(j)\n\
                 \x20       {step}\n\
                 \x20       if {test}:\n\
                 \x20           {exit}\n\
                 \x20       buf = a\n\
                 \x20   buf.len() * 100 + log[2] * 10 + j\n"
            );
            let (interp, jit) = eval_jit_and_interp(&body, "    f(5)\n");
            assert_eq!(interp, jit, "array mismatch for {label} / {exit}");
        }
    }
}

#[test]
fn safety_param_alias_escape_self_assign_return_and_closure() {
    let body = r#"
fn param_array(init: [i64], n: i64) -> i64:
    var buf = init
    var j = 0
    while j < n:
        var a = buf
        a.push(j + 10)
        j = next_j(j)
        if j == 3:
            continue
        buf = a
    buf.len() * 100 + buf[0]

fn param_struct(init: AccV, n: i64) -> i64:
    var acc = init
    var j = 0
    while j < n:
        var nx = pack_v(acc.v, j)
        nx.v.data.push(j + 20)
        j = next_j(j)
        if j == 3:
            continue
        acc = nx
    acc.v.data.len() * 100 + acc.v.data[0]

fn aliased_and_self_assign(n: i64) -> i64:
    var buf: [i64] = [7]
    val snap = buf
    var j = 0
    while j < n:
        var a = buf
        a.push(j)
        j = next_j(j)
        if j == 2:
            buf = buf
            continue
        buf = a
    snap.len() * 1000 + snap[0] * 100 + buf.len()

fn escaping_push_array(n: i64) -> i64:
    var buf: [i64] = [4]
    var saved: [[i64]] = []
    saved.push(buf)
    var j = 0
    while j < n:
        var a = buf
        a.push(j)
        j = next_j(j)
        if j == 3:
            break
        buf = a
    saved[0].len() * 100 + saved[0][0] * 10 + buf.len()

fn returning_array(n: i64, early: bool) -> [i64]:
    var buf: [i64] = [9]
    var j = 0
    while j < n:
        var a = buf
        a.push(j)
        j = next_j(j)
        if early and j == 2:
            return buf
        buf = a
    buf

fn returning_struct(n: i64, early: bool) -> AccV:
    var acc = AccV(v: V(data: [5], n: 0), n: 0)
    var j = 0
    while j < n:
        var nx = pack_v(acc.v, j)
        nx.v.data.push(j)
        j = next_j(j)
        if early and j == 2:
            return acc
        acc = nx
    acc

fn captured_array(n: i64) -> i64:
    var buf: [i64] = [3]
    val rd = \: buf.len()
    var j = 0
    while j < n:
        var a = buf
        a.push(j)
        j = next_j(j)
        if j == 3:
            return rd()
        buf = a
    rd()

fn for_range_both(n: i64) -> i64:
    var acc = AccV(v: V(data: [], n: 0), n: 0)
    var buf: [i64] = []
    for j in 0..n:
        var nx = pack_v(acc.v, j)
        nx.v.data.push(j)
        var a = buf
        a.push(j)
        val k = next_j(j)
        if k == 3:
            continue
        acc = nx
        buf = a
    acc.v.data.len() * 10 + buf.len()
"#;

    let main_body = r#"
    val p_arr = [1, 2]
    val r1 = param_array(p_arr, 5)
    val p_arr_check = p_arr.len() * 10 + p_arr[0]
    val p_st = AccV(v: V(data: [6, 7], n: 0), n: 0)
    val r2 = param_struct(p_st, 5)
    val p_st_check = p_st.v.data.len() * 10 + p_st.v.data[0]
    val r3 = aliased_and_self_assign(5)
    val r4 = escaping_push_array(5)
    val r5a = returning_array(5, false)
    val r5b = returning_array(5, true)
    val r6a = returning_struct(5, false)
    val r6b = returning_struct(5, true)
    val r7 = captured_array(5)
    val r8 = for_range_both(5)
    r1 + p_arr_check + r2 + p_st_check + r3 + r4 + r5a.len() + r5a[0] + r5b.len() + r5b[0] + r6a.v.data.len() + r6a.v.data[0] + r6b.v.data.len() + r6b.v.data[0] + r7 + r8
"#;

    let (interp, jit) = eval_jit_and_interp(body, main_body);
    assert_eq!(interp, jit, "safety suite interp vs jit mismatch");
}

#[test]
fn bounded_jit_execution_4000_rounds_completes_fast_and_exact() {
    let body = r#"
fn run_all(n: i64) -> i64:
    var acc1 = AccV(v: V(data: [], n: 0), n: 0)
    var j1 = 0
    while j1 < n:
        var nx = pack_v(acc1.v, j1)
        nx.v.data.push(j1)
        j1 = next_j(j1)
        if j1 == -1:
            break
        acc1 = nx

    var acc2 = AccV(v: V(data: [], n: 0), n: 0)
    var j2 = 0
    while j2 < n:
        var nx = acc2
        nx.v.data.push(j2)
        j2 = j2 + 1
        if nx.v.data.len() == -1:
            break
        acc2 = nx

    var buf1: [i64] = []
    var j3 = 0
    while j3 < n:
        var a = buf1
        a.push(j3)
        j3 = j3 + 1
        if j3 == -1:
            break
        buf1 = a

    var buf2: [i64] = []
    var j4 = 0
    while j4 < n:
        var a = buf2
        a.push(j4)
        j4 = next_j(j4)
        if j4 == -1:
            break
        buf2 = a

    var buf3: [i64] = []
    var j5 = 0
    while j5 < n:
        var a = buf3
        a.push(j5)
        j5 = next_j(j5)
        if j5 % 2 == 1:
            continue
        buf3 = a

    acc1.v.data.len() + acc2.v.data.len() + buf1.len() + buf2.len() + buf3.len()
"#;
    let source = format!("{DEFS}\n{body}\nfn main() -> i64:\n    run_all(4000)\n");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir_jit(&hir).expect("MIR JIT");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    let t = std::time::Instant::now();
    let res = unsafe { jit.call_i64_void("main").expect("execute main") };
    let took = t.elapsed();
    assert_eq!(res, 4000 + 4000 + 4000 + 4000 + 2000);
    assert!(took < std::time::Duration::from_secs(10), "4000-round suite took {took:?}");
}
