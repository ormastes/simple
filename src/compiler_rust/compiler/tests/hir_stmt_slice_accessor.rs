//! Regression tests for `seed_accessor_on_a_slice_expression_does_not_stop_2026-12-25`:
//!
//! `is_plain_place` in `hir/lower/stmt_lowering.rs` excluded slice expressions
//! (`a[1..1]`, `a[1:1]`), so `val p = a[1..1].first()` skipped the empty-array
//! check in both HIR lowering (JIT) and the interpreter, silently returning
//! nil's word.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::hir::HirStmt;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn run_interp(source: &str) -> Result<i32, String> {
    let ast = Parser::new(source).parse().expect("source must parse");
    evaluate_module(&ast.items).map_err(|e| e.to_string())
}

#[test]
fn slice_accessor_binding_emits_empty_array_guard_in_hir() {
    for source in [
        "fn f(a: [i64]) -> i64:\n    val p = a[1..1].first()\n    p + 5\n",
        "fn f(a: [i64]) -> i64:\n    val p = a[1:1].last()\n    p + 5\n",
        "fn f(a: [i64], i: i64, j: i64) -> i64:\n    val p = a[i + 1..j].pop()\n    p + 5\n",
        "fn f(a: [i64]) -> i64:\n    val p = a[0..=0].first()\n    p + 5\n",
    ] {
        let ast = Parser::new(source).parse().expect("source must parse");
        let hir_module = hir::lower(&ast).expect("source must lower to HIR");
        let hir_fn = hir_module
            .functions
            .iter()
            .find(|f| f.name == "f")
            .expect("f exists");
        let has_guard = hir_fn.body.iter().any(|stmt| match stmt {
            HirStmt::If { then_block, .. } => format!("{then_block:?}").contains("on empty array"),
            _ => false,
        });
        assert!(
            has_guard,
            "expected HIR empty-array panic guard for slice accessor in:\n{source}"
        );
    }
}

#[test]
fn slice_empty_accessor_stops_in_interpreter_and_tested_still_works() {
    for (method, expected_err) in [
        ("first", "first on empty array"),
        ("last", "last on empty array"),
        ("pop", "pop on empty array"),
    ] {
        let source = format!(
            "fn f(a: [i64]) -> i64:\n    val p = a[1..1].{method}()\n    p + 5\n\nfn main() -> i64:\n    f([7])\n"
        );
        let err = run_interp(&source).expect_err("empty slice accessor must stop");
        assert!(
            err.contains(expected_err),
            "expected '{expected_err}', got '{err}'"
        );
    }

    // Tested slice accessor stays optional (returns default 5).
    let tested = r#"
fn f(a: [i64]) -> i64:
    val p = a[1..1].first()
    (p ?? 0) + 5

fn main() -> i64:
    f([7])
"#;
    assert_eq!(run_interp(tested).expect("tested slice accessor works"), 5);
    assert_eq!(run_jit(tested), 5);

    // Non-empty slice accessor still returns the element.
    let nonempty = r#"
fn f(a: [i64]) -> i64:
    val p = a[0..1].first()
    p + 5

fn main() -> i64:
    f([7])
"#;
    assert_eq!(run_interp(nonempty).expect("non-empty slice accessor works"), 12);
    assert_eq!(run_jit(nonempty), 12);
}

#[test]
fn slice_accessor_with_effectful_bound_is_not_re_evaluated() {
    let source = "fn idx() -> i64:\n    1\n\nfn f(a: [i64]) -> i64:\n    val p = a[idx()..1].first()\n    p + 5\n";
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let hir_fn = hir_module
        .functions
        .iter()
        .find(|f| f.name == "f")
        .expect("f exists");
    let has_guard = hir_fn.body.iter().any(|stmt| match stmt {
        HirStmt::If { then_block, .. } => format!("{then_block:?}").contains("on empty array"),
        _ => false,
    });
    assert!(
        !has_guard,
        "effectful slice bound must not be lowered twice by empty-array check"
    );
}
