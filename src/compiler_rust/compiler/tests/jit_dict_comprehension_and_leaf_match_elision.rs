//! Regression tests for FIX-P2-JIT-PERF-2:
//! 1. DictComprehension lowers in HIR without triggering FallbackReason::Comprehension
//!    (`jit_comprehension_fallback_interprets_whole_program_2026-11-06`).
//! 2. `struct_param_is_read_only_leaf` covers `match` (`LetIn` + `rt_enum_check_variant` /
//!    `rt_panic`) and `byte_at`/`char_code_at`/`char_at` (`jit_struct_argument_call_cost_2026-12-01`).
//! 3. Repeated `text.len()` on non-ASCII strings in JIT uses cached `cp_len`
//!    (`jit_text_len_recounts_non_ascii_per_call_2026-12-01`).

mod common;

use common::lower_to_mir;
use simple_compiler::codegen::JitCompiler;
use simple_compiler::compilability::{analyze_module, CompilabilityMode, CompilabilityStatus, FallbackReason};
use simple_compiler::mir::MirInst;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run_jit(source: &str) -> i64 {
    simple_runtime::register_static_runtime_symbols();
    let ast = Parser::new(source).parse().expect("source must parse");
    let status_map = analyze_module(&ast.items, CompilabilityMode::HybridJit);
    for (fn_name, status) in &status_map {
        if let CompilabilityStatus::RequiresInterpreter(reasons) = status {
            assert!(
                !reasons.contains(&FallbackReason::Comprehension),
                "function `{fn_name}` must not trigger FallbackReason::Comprehension: {reasons:?}"
            );
        }
    }
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn dict_comprehension_runs_in_jit_without_comprehension_fallback() {
    let src = r#"fn build_filtered(xs: [i64]) -> any:
    {x: x * 10 for x in xs if x % 2 == 0}

fn main() -> i64:
    val d = build_filtered([1, 2, 3, 4, 5])
    if d.len() != 2:
        return 1
    if (d[2] ?? -1) != 20:
        return 2
    if (d[4] ?? -1) != 40:
        return 3
    if (d[3] ?? -1) != -1:
        return 4
    val words = {"hi": 2, "abc": 3}
    val d2 = {k: k.len() * 10 for k in ["hi", "hello"] if k.len() > 2}
    if d2.len() != 1:
        return 5
    if (d2["hello"] ?? -1) != 50:
        return 6
    if words.len() != 2:
        return 7
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn dict_comprehension_eval_order_and_loop_var_shadowing_in_jit() {
    let src = r#"var ORDER: [i64] = []

fn keep(x: i64) -> bool:
    ORDER.push(x)
    x > 1

fn val_of(x: i64) -> i64:
    ORDER.push(x * 100)
    x * 2

val x = 99

fn main() -> i64:
    val d = {x: val_of(x) for x in [1, 2, 3] if keep(x)}
    if x != 99:
        return 1
    if d.len() != 2 or (d[2] ?? -1) != 4 or (d[3] ?? -1) != 6:
        return 2
    if ORDER.len() != 5:
        return 3
    if ORDER[0] != 1 or ORDER[1] != 2 or ORDER[2] != 200 or ORDER[3] != 3 or ORDER[4] != 300:
        return 4
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn read_only_leaf_struct_with_match_and_byte_at_emits_no_aggregate_copy() {
    let src = r#"enum Kind:
    Ascii
    Other

struct BoxedText:
    wf: text
    unit_len: i64
    kind: Kind

fn fast_unit(s: BoxedText, i: i64) -> i64:
    if i < 0 or i >= s.unit_len:
        return -1
    match s.kind:
        Kind.Ascii:
            return s.wf.byte_at(i)
        Kind.Other:
            return s.wf.char_code_at(i)

fn main() -> i64:
    val b = BoxedText(wf: "ABC", unit_len: 3, kind: Kind.Ascii)
    val c = BoxedText(wf: "é", unit_len: 1, kind: Kind.Other)
    if fast_unit(b, 1) != 66:
        return 1
    if fast_unit(c, 0) != 233:
        return 2
    0
"#;
    let ast = Parser::new(src).parse().expect("parse");
    let hir = hir::lower(&ast).expect("hir");
    let mir = lower_to_mir(&hir, None).expect("mir");
    let fast_unit = mir
        .functions
        .iter()
        .find(|f| f.name == "fast_unit")
        .expect("fast_unit in MIR");
    let copies = fast_unit
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|inst| matches!(inst, MirInst::AggregateCopy { .. }))
        .count();
    assert_eq!(copies, 0, "read-only match+byte_at leaf must not copy BoxedText");
    assert_eq!(run_jit(src), 0);
}

#[test]
fn non_ascii_text_len_in_jit_returns_exact_cached_codepoint_count() {
    let src = r#"fn get_len(t: text) -> i64:
    t.len()

fn main() -> i64:
    var s = "é"
    var i = 0
    while i < 12:
        s = s + s
        i = i + 1
    var total = 0
    var j = 0
    while j < 5000:
        total = total + get_len(s)
        j = j + 1
    if total != 5000 * 4096:
        return 1
    0
"#;
    assert_eq!(run_jit(src), 0);
}
