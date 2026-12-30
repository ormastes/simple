//! Focused Rust seed regression tests for Wave 1 bootstrap fixes:
//! - optional_bool_condition_is_presence_when_compiled_2026-12-23
//! - seed_built_simple_core_rt_exit_calls_itself_2026-12-25

use crate::hir::lower::Lowerer;
use crate::hir::types::{HirExpr, HirExprKind, HirStmt};
use simple_parser::Parser;

fn lower_source(source: &str) -> Result<crate::hir::HirModule, crate::hir::lower::LowerError> {
    let ast = Parser::new(source).parse().expect("parse source");
    Lowerer::new().lower_module(&ast)
}

fn collect_call_names_in_expr(expr: &HirExpr, out: &mut Vec<String>) {
    match &expr.kind {
        HirExprKind::Call { func, args, .. } => {
            collect_call_names_in_expr(func, out);
            for a in args {
                collect_call_names_in_expr(a, out);
            }
        }
        HirExprKind::BuiltinCall { name, args } => {
            out.push(name.clone());
            for a in args {
                collect_call_names_in_expr(a, out);
            }
        }
        HirExprKind::Global(name) => out.push(format!("global:{name}")),
        HirExprKind::Block(stmts) => {
            for s in stmts {
                collect_call_names_in_stmt(s, out);
            }
        }
        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_call_names_in_expr(condition, out);
            collect_call_names_in_expr(then_branch, out);
            if let Some(eb) = else_branch {
                collect_call_names_in_expr(eb, out);
            }
        }
        _ => {}
    }
}

fn collect_call_names_in_stmt(stmt: &HirStmt, out: &mut Vec<String>) {
    match stmt {
        HirStmt::Expr(e) => collect_call_names_in_expr(e, out),
        HirStmt::Return(Some(e)) => collect_call_names_in_expr(e, out),
        HirStmt::Let { value: Some(e), .. } => collect_call_names_in_expr(e, out),
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            collect_call_names_in_expr(condition, out);
            for s in then_block {
                collect_call_names_in_stmt(s, out);
            }
            if let Some(eb) = else_block {
                for s in eb {
                    collect_call_names_in_stmt(s, out);
                }
            }
        }
        _ => {}
    }
}

#[test]
fn optional_bool_rejected_in_conditions_and_logical_ops() {
    for (label, src) in [
        (
            "if bare bool?",
            "fn f(b: bool?) -> i64:\n    if b:\n        return 1\n    0\n",
        ),
        (
            "if after presence guard",
            "fn f(b: bool?) -> i64:\n    if b != nil and b:\n        return 1\n    0\n",
        ),
        (
            "while bare bool?",
            "fn f(b: bool?) -> i64:\n    while b:\n        return 1\n    0\n",
        ),
        (
            "and operand",
            "fn f(b: bool?) -> bool:\n    b and true\n",
        ),
        (
            "or operand",
            "fn f(b: bool?) -> bool:\n    false or b\n",
        ),
        (
            "not operand",
            "fn f(b: bool?) -> bool:\n    not b\n",
        ),
    ] {
        let err = lower_source(src)
            .expect_err(&format!("{label} must be rejected with E-OPTION-BOOL-COND"))
            .to_string();
        assert!(
            err.contains("E-OPTION-BOOL-COND"),
            "{label}: expected E-OPTION-BOOL-COND, got: {err}"
        );
    }
}

#[test]
fn safe_optional_bool_forms_still_lower() {
    for (label, src) in [
        (
            "coalesced",
            "fn f(b: bool?) -> i64:\n    if b ?? false:\n        return 1\n    0\n",
        ),
        (
            "exists check",
            "fn f(b: bool?) -> i64:\n    if b.?:\n        return 1\n    0\n",
        ),
        (
            "negated exists check",
            "fn f(b: bool?) -> bool:\n    not b.?\n",
        ),
        (
            "if val binding",
            "fn f(b: bool?) -> i64:\n    if val v = b:\n        if v:\n            return 1\n    0\n",
        ),
    ] {
        lower_source(src).unwrap_or_else(|e| panic!("{label} must remain valid, got: {e}"));
    }
}

#[test]
fn local_extern_exit_is_not_rewritten_to_rt_exit() {
    let with_extern = "\
extern fn exit(code: i64)

fn _sffi_core_process_exit(code: i64):
    exit(code)
";
    let hir = lower_source(with_extern).expect("module declaring extern fn exit must lower");
    let func = hir
        .functions
        .iter()
        .find(|f| f.name == "_sffi_core_process_exit")
        .expect("wrapper function");
    let mut names = Vec::new();
    for stmt in &func.body {
        collect_call_names_in_stmt(stmt, &mut names);
    }
    assert!(
        !names.iter().any(|n| n == "rt_exit"),
        "exit must NOT be rewritten to rt_exit when module declares extern fn exit: {names:?}"
    );
    assert!(
        names.iter().any(|n| n == "global:exit"),
        "expected direct call to extern fn exit, got: {names:?}"
    );

    let without_extern = "\
fn stop(code: i64):
    exit(code)
";
    let hir_no_extern = lower_source(without_extern).expect("module without extern fn exit must lower");
    let func_no_extern = hir_no_extern
        .functions
        .iter()
        .find(|f| f.name == "stop")
        .expect("stop function");
    let mut names_no_extern = Vec::new();
    for stmt in &func_no_extern.body {
        collect_call_names_in_stmt(stmt, &mut names_no_extern);
    }
    assert!(
        names_no_extern.iter().any(|n| n == "rt_exit"),
        "without local extern fn exit, exit() must keep lowering to rt_exit: {names_no_extern:?}"
    );
}
