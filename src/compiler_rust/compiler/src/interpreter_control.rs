//! Control flow execution functions for the interpreter
//!
//! This module provides implementations for control flow constructs:
//! - If/else statements
//! - Match expressions
//! - While loops
//! - For loops
//! - Loop control (break, continue)

use std::sync::Arc;
use crate::error::CompileError;

/// Check if user requested interrupt (Ctrl-C) and return error if so.
///
/// This macro should be called at the start of each loop iteration to allow
/// graceful interruption of long-running computations.
/// Only active in debug mode to avoid performance overhead in release builds.
#[cfg(debug_assertions)]
macro_rules! check_interrupt {
    () => {
        if crate::interpreter::is_interrupted() {
            return Err(CompileError::InterruptedByUser);
        }
    };
}

/// No-op version for release builds (zero overhead)
#[cfg(not(debug_assertions))]
macro_rules! check_interrupt {
    () => {
        // No-op in release mode for maximum performance
    };
}

/// Check execution limit and return error if exceeded.
/// Only active in debug builds by default (controlled by EXECUTION_LIMIT_ENABLED).
macro_rules! check_execution_limit {
    () => {
        crate::interpreter::check_execution_limit()?;
    };
}

/// Check if the watchdog timeout has been exceeded.
macro_rules! check_timeout {
    () => {
        if crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
    };
}
use crate::value::{Env, Value, ATTR_STRONG, BUILTIN_ARRAY, BUILTIN_RANGE};
use simple_parser::ast::{
    AssignOp, BinOp, ClassDef, ContextStmt, Expr, ForStmt, FunctionDef, IfStmt, LoopStmt, MatchStmt, Node, Pattern,
    RangeBound, UnaryOp, WhileStmt, WithStmt,
};
use std::cell::RefCell;
use std::collections::HashMap;

// Import parent interpreter types and functions
use super::{
    await_value, captured_env_with_live_globals, evaluate_expr, exec_block, exec_block_fn, execute_function_body,
    publish_and_repoint, sync_owned_captured_globals, Control, Enums, ImplMethods, BDD_AFTER_ALL, BDD_CONTEXT_DEFS,
    BDD_INDENT, BDD_LAZY_VALUES, CONST_NAMES, CONTEXT_OBJECT, CONTEXT_VAR_NAME, IMMUTABLE_VARS,
};

// Import helpers for pattern binding
use super::interpreter_helpers::{bind_for_pattern, bind_pattern, iter_to_vec};

// Import from interpreter_call for exec_block_value (sibling module)
use super::interpreter_call::exec_block_value;

// Import pattern matching functions from sibling module
use super::interpreter_patterns::{is_catch_all_pattern, pattern_matches};

// Import coverage helpers
use super::coverage_helpers::{
    eval_decision_cond, is_coverage_enabled, record_decision_site, sub_elif, SUB_GUARD, SUB_STMT,
};

/// Handle loop control flow result. Returns Some if we should exit the loop.
/// `my_label` is this loop's label (if any).
#[inline]
fn handle_loop_control_labeled(ctrl: Control, my_label: &Option<String>) -> Option<Result<Control, CompileError>> {
    match ctrl {
        Control::Next => None,
        Control::Continue(ref lbl) => {
            // If continue has a label and it doesn't match this loop, propagate
            if let Some(target) = lbl {
                if my_label.as_deref() != Some(target.as_str()) {
                    return Some(Ok(ctrl));
                }
            }
            None // continue to next iteration of this loop
        }
        Control::Break(_, ref lbl) => {
            // If break has a label and it doesn't match this loop, propagate
            if let Some(target) = lbl {
                if my_label.as_deref() != Some(target.as_str()) {
                    return Some(Ok(ctrl));
                }
            }
            Some(Ok(Control::Next)) // break out of this loop
        }
        ret @ Control::Return(_) => Some(Ok(ret)),
    }
}

/// Handle loop control flow result. Returns Some if we should exit the loop.
#[inline]
fn handle_loop_control(ctrl: Control) -> Option<Result<Control, CompileError>> {
    handle_loop_control_labeled(ctrl, &None)
}

/// Result of evaluating an `if val IDENT = expr` / `elif val IDENT = expr`
/// optional-binding condition.
///
/// `pub(crate)` so `interpreter_call::block_execution`'s lambda/block-closure/BDD
/// if-let handling can reuse it too (see `optional_let_binding` doc comment and
/// bug #188a — that sibling executor had its own copy of the pre-fix
/// `pattern_matches`-only logic and never received this fix).
pub(crate) enum LetBind {
    /// Pattern is not a simple identifier or wildcard binding — defer to `pattern_matches`.
    NotApplicable,
    /// Value is absent (nil / Option::None) — skip this branch.
    Skip,
    /// Value is present — take the branch, binding `name` to the *unwrapped* value.
    Bind(String, Value),
    /// Value is present for a wildcard (`_`) pattern — take the branch without binding.
    MatchNoBind,
}

/// `if val IDENT = expr` is an optional-binding: take the branch only when the
/// value is present, binding IDENT to the *unwrapped* value. Running a bare
/// identifier pattern through `pattern_matches` instead always matches and binds
/// the whole value — so the branch was wrongly taken for `None`/`nil` and IDENT
/// held the Option wrapper rather than its payload. Handle the identifier and
/// wildcard (`_`) cases here with correct semantics; defer structural patterns
/// (Some(x), enums, tuples, …) to `pattern_matches`.
pub(crate) fn optional_let_binding(pattern: &Pattern, value: &Value) -> LetBind {
    let bind_name = match pattern {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => Some(n.clone()),
        Pattern::Wildcard => None,
        _ => return LetBind::NotApplicable,
    };
    match value {
        Value::Nil => LetBind::Skip,
        Value::Enum {
            enum_name,
            variant,
            payload,
        } if enum_name == "Option" => {
            if variant == "Some" {
                match payload.as_ref().map(|b| &**b) {
                    Some(Value::Nil) | None => LetBind::Skip,
                    Some(inner) => {
                        // READ side of the enum-payload provenance diagnostic
                        // (default off, SIMPLE_DEBUG_ENUM_PAYLOAD=1).
                        crate::interpreter::note_enum_payload_function("if-val", enum_name, variant, 0, inner);
                        match bind_name {
                            Some(name) => LetBind::Bind(name, inner.clone()),
                            None => LetBind::MatchNoBind,
                        }
                    }
                }
            } else {
                LetBind::Skip
            }
        }
        // Other enum values keep their existing semantics (a bare identifier may
        // name a unit variant) — let `pattern_matches` decide. Wildcard `_`
        // never names a variant and matches any non-absent value.
        Value::Enum { .. } if bind_name.is_some() => LetBind::NotApplicable,
        // Any other present value binds (or matches without binding for `_`).
        other => match bind_name {
            Some(name) => LetBind::Bind(name, other.clone()),
            None => LetBind::MatchNoBind,
        },
    }
}

/// Bare identifier binding is nullable presence, not implicit Result success.
/// An explicit presence expression may already have unwrapped Some(Result),
/// so retain its payload and the existing structural Ok/Err pattern path.
pub(crate) fn optional_let_binding_condition(
    pattern: &Pattern,
    value: &Value,
    condition: &Expr,
) -> Result<LetBind, CompileError> {
    ensure_optional_binding_condition(pattern, value, condition)?;
    Ok(optional_let_binding(pattern, value))
}

pub(crate) fn ensure_optional_binding_condition(
    pattern: &Pattern,
    value: &Value,
    condition: &Expr,
) -> Result<(), CompileError> {
    if matches!(
        pattern,
        Pattern::Identifier(_) | Pattern::MutIdentifier(_) | Pattern::MoveIdentifier(_) | Pattern::Wildcard
    )
        && !matches!(condition, Expr::ExistsCheck(_))
        && matches!(value, Value::Enum { enum_name, .. } if enum_name == "Result")
    {
        return Err(CompileError::Semantic(
            "cannot bind a Result with bare if val/while val; use match Ok/Err or Result.ok.?".to_string(),
        ));
    }
    Ok(())
}

/// Is `val` (the already-evaluated result of a boolean-context condition
/// expression) "true" for branch-taking purposes? For an `Expr::ExistsCheck`
/// (`.?`) condition, presence was already fully decided inside
/// `Expr::ExistsCheck`'s own evaluation (`interpreter/expr.rs`) — it returns
/// the unwrapped value when present, `Value::Nil` when absent. Re-running
/// that returned value through generic `Value::truthy()` would silently
/// re-decide presence a second time, this time based on the *payload's*
/// truthiness instead of the presence `.?` already established — and
/// disagree for any falsy-but-present payload (`Some(0)`, `Some(false)`,
/// `Some("")`, `Ok(0)`, …), which is the "0 is falsy" `.?` landmine
/// (doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md):
/// `if opt.?:` on `Some(0)` silently took the `else` branch. The fix is
/// purely at this consumption boundary: when `condition_expr` is
/// `Expr::ExistsCheck`, "true" means "not `Value::Nil`" (trust `.?`'s own
/// presence decision), not generic truthiness. For any other condition
/// expression, ordinary `Value::truthy()` is unchanged and correct.
pub(crate) fn is_condition_present(condition_expr: &Expr, val: &Value) -> bool {
    if matches!(condition_expr, Expr::ExistsCheck(_)) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

/// Build the error raised by a failing bare `assert <cond>` / `assert <cond>, "msg"`
/// statement.
///
/// Shared by every statement executor that honours `Node::Assert` — `exec_node`
/// (plain `fn` bodies) and `exec_block_closure_mut` / `exec_block_closure_into`
/// (lambda, block-closure and BDD `it`-block bodies) — so a violated assertion
/// reports one identical, greppable message no matter which body it sits in.
pub(crate) fn assert_stmt_failure(
    assert_stmt: &simple_parser::ast::AssertStmt,
    condition_value: &Value,
) -> CompileError {
    assert_failure(assert_stmt.message.as_deref(), condition_value)
}

/// Build the error raised by a failing assertion, whichever spelling raised
/// it: the `assert COND[, "msg"]` keyword statement (`Node::Assert`, above) or
/// the callable spelling `assert(COND[, MSG])` that the lexer deliberately
/// leaves as an identifier call (`interpreter_call/builtins.rs`, the `assert`
/// arm). The pure-Simple front end desugars both to one `__assert` builtin
/// (src/compiler/10.frontend/core/parser_stmts.spl), so both must fail with
/// one identical, greppable message and the same `ASSERTION_FAILED` code.
pub(crate) fn assert_failure(message: Option<&str>, condition_value: &Value) -> CompileError {
    let base = format!(
        "assertion failed: condition evaluated to {}",
        condition_value.to_display_string()
    );
    let msg = match message {
        Some(custom) => format!("{} ({})", base, custom),
        None => base,
    };
    let ctx = crate::error::ErrorContext::new()
        .with_code(crate::error::codes::ASSERTION_FAILED)
        .with_help("the assertion condition evaluated to false")
        .with_note("`assert` aborts the enclosing block; use `expect(...)` in specs for a matcher message");
    CompileError::semantic_with_context(msg, ctx)
}

#[cfg(test)]
mod optional_let_binding_tests {
    use super::*;

    #[test]
    fn skips_some_nil_optional_binding() {
        let pattern = Pattern::Identifier("value".to_string());
        let value = Value::some(Value::Nil);

        match optional_let_binding(&pattern, &value) {
            LetBind::Skip => {}
            _ => panic!("if val must not bind nil payloads"),
        }
    }

    fn interpret_binding(source: &str) -> Result<i32, String> {
        crate::interpreter::clear_module_cache();
        crate::interpreter::clear_interpreter_state();
        let module = simple_parser::Parser::new(source).parse().map_err(|e| e.to_string())?;
        crate::interpreter::evaluate_module(&module.items).map_err(|e| e.to_string())
    }

    #[test]
    fn rejects_bare_result_bindings_before_branch_execution() {
        let cases = [
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    if val value = make(): return 99\n    0\n",
            "fn make() -> Result<i64, text>: Err(\"no\")\nfn main() -> i64:\n    if val value = make(): 99\n    else: 0\n",
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    if false: return 98\n    elif val value = make(): return 99\n    0\n",
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    while val value = make(): return 99\n    0\n",
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    val selected = if val value = make(): 99 else: 0\n    selected\n",
        ];
        for source in cases {
            let error = interpret_binding(source).expect_err("bare Result must not enter a presence-binding branch");
            assert!(error.contains("cannot bind a Result"), "{error}");
            assert!(error.contains("Result.ok.?"), "{error}");
        }
    }

    #[test]
    fn some_result_and_structural_result_patterns_keep_their_meaning() {
        let result = Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(Box::new(Value::Int(7))),
        };
        let name = Pattern::Identifier("value".to_string());
        let condition = Expr::Identifier("input".to_string());
        let wrapped = Value::some(result.clone());
        match optional_let_binding_condition(&name, &wrapped, &condition).unwrap() {
            LetBind::Bind(bound, inner) => {
                assert_eq!(bound, "value");
                assert_eq!(inner, result);
            }
            _ => panic!("Some(Result) must bind its Result payload"),
        }
        let structural = Pattern::Enum {
            name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(vec![name.clone()]),
        };
        assert!(matches!(optional_let_binding_condition(&structural, &result, &condition), Ok(LetBind::NotApplicable)));
        let present = Expr::ExistsCheck(Box::new(condition));
        assert!(matches!(optional_let_binding_condition(&name, &result, &present), Ok(LetBind::NotApplicable)));
    }

    // interp_while_val_binds_option_not_payload_2026-11-13: the statement-level
    // `while val IDENT = <T?>` must bind the payload (like `if val`), including a
    // falsy-but-present `Some(0)`, and stop on nil.
    #[test]
    fn while_val_binds_optional_payload_not_wrapper() {
        let source = "fn pk(v: i64, ok: bool) -> i64?:\n    if ok:\n        v\n    else:\n        nil\nfn main() -> i64:\n    var i = 0\n    var total = 0\n    while val m = pk(i, i < 3):\n        total = total + m * 10\n        i = i + 1\n    total\n";
        assert_eq!(interpret_binding(source), Ok(30));
    }

    #[test]
    fn while_val_stops_on_none_and_keeps_structural_and_loop_control() {
        let cases = [
            // explicit None / Some(nil) stop the loop (previously bound and looped)
            ("fn main() -> i64:\n    var n = 0\n    while val m = None:\n        n = n + 1\n        if n > 5: return 99\n    n\n", 0),
            ("fn main() -> i64:\n    var n = 0\n    while val m = Some(nil):\n        n = n + 1\n        if n > 5: return 99\n    n\n", 0),
            // structural Some(x) still goes through pattern_matches
            ("fn pk(v: i64, ok: bool) -> i64?:\n    if ok:\n        v\n    else:\n        nil\nfn main() -> i64:\n    var i = 0\n    var t = 0\n    while val Some(m) = pk(i, i < 3):\n        t = t + m + 1\n        i = i + 1\n    t\n", 6),
            // break / continue inside a while-val body keep the unwrapped binding
            ("fn pk(v: i64, ok: bool) -> i64?:\n    if ok:\n        v\n    else:\n        nil\nfn main() -> i64:\n    var i = 0\n    var t = 0\n    while val m = pk(i, i < 10):\n        i = i + 1\n        if m == 1: continue\n        if m == 4: break\n        t = t + m\n    t\n", 5),
        ];
        for (source, expected) in cases {
            assert_eq!(interpret_binding(source), Ok(expected), "{source}");
        }
    }

    #[test]
    fn result_guard_preserves_existing_optional_presence() {
        let source = "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    if val outer = Some(make()):\n        match outer:\n            case Ok(value): return value - 7\n            case Err(_): return 1\n    2\n";
        assert_eq!(interpret_binding(source), Ok(0));
        for source in [
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    if val item = make().?: return item - 7\n    1\n",
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    while val item = make().?: return item - 7\n    1\n",
        ] {
            assert_eq!(interpret_binding(source), Ok(0));
        }
        let pattern = Pattern::Identifier("value".to_string());
        let condition = Expr::Identifier("input".to_string());
        for value in [Value::Int(0), Value::Bool(false)] {
            assert!(matches!(optional_let_binding_condition(&pattern, &Value::some(value), &condition), Ok(LetBind::Bind(_, _))));
        }
        assert!(matches!(optional_let_binding_condition(&pattern, &Value::Nil, &condition), Ok(LetBind::Skip)));
        assert!(matches!(optional_let_binding_condition(&pattern, &Value::some(Value::Nil), &condition), Ok(LetBind::Skip)));
    }

    #[test]
    fn wildcard_optional_binding_skips_absent_and_matches_present_without_binding() {
        let wildcard = Pattern::Wildcard;
        let condition = Expr::Identifier("input".to_string());
        assert!(matches!(optional_let_binding(&wildcard, &Value::Nil), LetBind::Skip));
        assert!(matches!(optional_let_binding(&wildcard, &Value::none()), LetBind::Skip));
        assert!(matches!(optional_let_binding(&wildcard, &Value::some(Value::Nil)), LetBind::Skip));
        assert!(matches!(optional_let_binding(&wildcard, &Value::some(Value::Int(42))), LetBind::MatchNoBind));
        assert!(matches!(optional_let_binding(&wildcard, &Value::Int(7)), LetBind::MatchNoBind));
        assert!(matches!(optional_let_binding(&wildcard, &Value::Bool(false)), LetBind::MatchNoBind));

        let result = Value::Enum {
            enum_name: "Result".to_string(),
            variant: "Ok".to_string(),
            payload: Some(Box::new(Value::Int(7))),
        };
        let err = optional_let_binding_condition(&wildcard, &result, &condition);
        assert!(err.is_err(), "wildcard if val must reject bare Result");
    }

    #[test]
    fn wildcard_if_elif_while_and_expr_paths_skip_none_and_take_some() {
        let cases = [
            // statement if val _ = None vs Some
            ("fn main() -> i64:\n    var r = 0\n    if val _ = None:\n        r = 10\n    else:\n        r = 20\n    r\n", 20),
            ("fn main() -> i64:\n    var r = 0\n    if val _ = Some(42):\n        r = 10\n    else:\n        r = 20\n    r\n", 10),
            // elif val _ = ...
            ("fn main() -> i64:\n    var r = 0\n    if val _ = None:\n        r = 1\n    elif val _ = Some(5):\n        r = 2\n    else:\n        r = 3\n    r\n", 2),
            ("fn main() -> i64:\n    var r = 0\n    if val _ = None:\n        r = 1\n    elif val _ = None:\n        r = 2\n    else:\n        r = 3\n    r\n", 3),
            // value-position if val _ = ... (exec_if_core and Expr::If)
            ("fn main() -> i64:\n    val a = if val _ = None: 10 else: 20\n    val b = if val _ = Some(42): 1 else: 2\n    a + b\n", 21),
            ("fn tail(opt: i64?) -> i64:\n    if val _ = opt:\n        11\n    else:\n        22\nfn main() -> i64:\n    tail(None) + tail(Some(0))\n", 33),
            // while val _ = ...
            ("fn step_opt(n: i64) -> i64?:\n    if n < 3:\n        Some(n)\n    else:\n        None\nfn main() -> i64:\n    var i = 0\n    while val _ = step_opt(i):\n        i = i + 1\n    i\n", 3),
            // closure / block-execution path
            ("fn run_cb(f: fn() -> i64) -> i64:\n    f()\nfn main() -> i64:\n    run_cb(\\:\n        val a = if val _ = None: 100 else: 5\n        var b = 0\n        if val _ = Some(9):\n            b = 7\n        a + b\n    )\n", 12),
        ];
        for (source, expected) in cases {
            assert_eq!(interpret_binding(source), Ok(expected), "{source}");
        }

        // Result rejection for wildcard in statement, elif, while, value-position
        let result_cases = [
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    if val _ = make(): return 99\n    0\n",
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    if false: return 98\n    elif val _ = make(): return 99\n    0\n",
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    while val _ = make(): return 99\n    0\n",
            "fn make() -> Result<i64, text>: Ok(7)\nfn main() -> i64:\n    val selected = if val _ = make(): 99 else: 0\n    selected\n",
        ];
        for source in result_cases {
            let error = interpret_binding(source).expect_err("wildcard Result must be rejected");
            assert!(error.contains("cannot bind a Result"), "{error}");
        }
    }
}

pub(super) fn exec_if(
    if_stmt: &IfStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    let _clear_expected = crate::interpreter::push_expected_target_type(None);
    // Handle if-let: if let PATTERN = EXPR:
    if let Some(pattern) = &if_stmt.let_pattern {
        let value = {
            let _clear_cond = crate::interpreter::push_expected_target_type(None);
            evaluate_expr(&if_stmt.condition, env, functions, classes, enums, impl_methods)?
        };
        match optional_let_binding_condition(pattern, &value, &if_stmt.condition)? {
            LetBind::Bind(name, inner) => {
                // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                // `is_local(NAME)` false, and the identifier read in
                // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                // NON-local binding. A bound name that also exists as a module
                // global therefore read back as the GLOBAL — in the bootstrap
                // closure `if val get_value = …` returned `<fn:get_value>`.
                let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), env);
                record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                let result = exec_block(&if_stmt.then_block, env, functions, classes, enums, impl_methods);
                crate::interpreter::restore_block_scope_shadows(saved, env);
                return result;
            }
            // value absent — fall through to elif branches / else below.
            LetBind::Skip => {}
            LetBind::MatchNoBind => {
                record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                return exec_block(&if_stmt.then_block, env, functions, classes, enums, impl_methods);
            }
            LetBind::NotApplicable => {
                let mut bindings = HashMap::new();
                if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                    // Pattern matched - add bindings and execute then block
                    let saved = crate::interpreter::bind_block_scope_shadows(bindings, env);
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                    let result = exec_block(&if_stmt.then_block, env, functions, classes, enums, impl_methods);
                    crate::interpreter::restore_block_scope_shadows(saved, env);
                    return result;
                }
                // Pattern didn't match - fall through to elif branches / else below.
                // (Previously this returned the else block directly, silently skipping
                // every `elif`/`elif val ...` branch.)
            }
        }
        record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, false);
    } else {
        // Normal if condition
        // For if~ (is_suspend), await the condition value before checking truthiness
        let cond_val = {
            let _clear_cond = crate::interpreter::push_expected_target_type(None);
            eval_decision_cond(
                &if_stmt.condition,
                if_stmt.span.line,
                if_stmt.span.column,
                SUB_STMT,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
        };
        let cond_val = if if_stmt.is_suspend {
            await_value(cond_val)?
        } else {
            cond_val
        };

        // `is_condition_present` (not plain `.truthy()`): see its doc comment
        // -- an `.?` (`Expr::ExistsCheck`) condition's presence was already
        // decided inside `.?`'s own evaluation, and must not be re-decided
        // from the returned payload's truthiness (the "0 is falsy" landmine).
        let decision_result = is_condition_present(&if_stmt.condition, &cond_val);

        // COVERAGE: Record decision for if statement
        record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, decision_result);

        if decision_result {
            return exec_block(&if_stmt.then_block, env, functions, classes, enums, impl_methods);
        }
    }

    for (idx, (pattern, cond, block)) in if_stmt.elif_branches.iter().enumerate() {
        if let Some(pattern) = pattern {
            // elif val PATTERN = EXPR: pattern binding
            let value = evaluate_expr(cond, env, functions, classes, enums, impl_methods)?;
            match optional_let_binding_condition(pattern, &value, cond)? {
                LetBind::Bind(name, inner) => {
                    // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                    // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                    // `is_local(NAME)` false, and the identifier read in
                    // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                    // NON-local binding. A bound name that also exists as a module
                    // global therefore read back as the GLOBAL — in the bootstrap
                    // closure `if val get_value = …` returned `<fn:get_value>`.
                    let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), env);
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(idx), true);
                    let result = exec_block(block, env, functions, classes, enums, impl_methods);
                    crate::interpreter::restore_block_scope_shadows(saved, env);
                    return result;
                }
                LetBind::Skip => {}
                LetBind::MatchNoBind => {
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(idx), true);
                    return exec_block(block, env, functions, classes, enums, impl_methods);
                }
                LetBind::NotApplicable => {
                    let mut bindings = HashMap::new();
                    if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                        let saved = crate::interpreter::bind_block_scope_shadows(bindings, env);
                        record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(idx), true);
                        let result = exec_block(block, env, functions, classes, enums, impl_methods);
                        crate::interpreter::restore_block_scope_shadows(saved, env);
                        return result;
                    }
                }
            }
            record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(idx), false);
        } else {
            let elif_val = eval_decision_cond(
                cond,
                if_stmt.span.line,
                if_stmt.span.column,
                sub_elif(idx),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let elif_val = if if_stmt.is_suspend {
                await_value(elif_val)?
            } else {
                elif_val
            };
            let elif_decision = is_condition_present(cond, &elif_val);

            // COVERAGE: an elif is its own decision, keyed by the parent `if`
            // span plus its index (it has no span of its own). It used to be
            // keyed `if line + idx`, which for idx 0 IS the `if` itself and for
            // idx > 0 collided with whatever decision sat on that line.
            record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(idx), elif_decision);

            if elif_decision {
                return exec_block(block, env, functions, classes, enums, impl_methods);
            }
        }
    }

    if let Some(block) = &if_stmt.else_block {
        return exec_block(block, env, functions, classes, enums, impl_methods);
    }
    Ok(Control::Next)
}

pub(super) fn exec_while(
    while_stmt: &simple_parser::ast::WhileStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    // The shape-specialised loops below run the condition and body natively,
    // bypassing every decision/condition probe inside them, so coverage runs
    // take the generic path.
    if !is_coverage_enabled() {
        if let Some(ctrl) = try_exec_indexed_int_array_match_count_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_indexed_int_array_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_indexed_float_array_match_count_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_indexed_float_array_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_indexed_string_match_count_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_direct_float_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_direct_int_match_count_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_direct_int_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_one_arg_int_helper_while_loop(while_stmt, env, functions)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_two_arg_int_helper_while_loop(while_stmt, env, functions)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_array_push_int_while_loop(while_stmt, env, functions)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_string_concat_while_loop(while_stmt, env)? {
            return Ok(ctrl);
        }

        // Runs LAST of the shape matchers, so every shape the specialised matchers
        // above already recognise keeps its existing, cheaper path untouched. This
        // one generalises the assigned value to an integer expression tree, which
        // is what closes the ~940x cliff between `acc = f(acc, i)` and
        // `acc = acc + f(i, 0)`. See try_exec_inline_int_expr_while_loop.
        if let Some(ctrl) = try_exec_inline_int_expr_while_loop(while_stmt, env, functions)? {
            return Ok(ctrl);
        }
    }

    // Handle while-let: while let PATTERN = EXPR:
    if let Some(pattern) = &while_stmt.let_pattern {
        loop {
            check_interrupt!();
            check_execution_limit!();
            check_timeout!();
            let value = evaluate_expr(&while_stmt.condition, env, functions, classes, enums, impl_methods)?;
            // `while val IDENT = <T?>` unwraps exactly like `if val` (exec_if) and
            // the block-closure executor (`evaluate_block_while_condition`): bind
            // the payload, stop on nil/None. Running the bare identifier through
            // `pattern_matches` bound the whole `Option::Some(x)` wrapper
            // (interp_while_val_binds_option_not_payload_2026-11-13).
            let bindings = match optional_let_binding_condition(pattern, &value, &while_stmt.condition)? {
                LetBind::Skip => None,
                LetBind::MatchNoBind => Some(HashMap::new()),
                LetBind::Bind(name, inner) => Some(HashMap::from([(name, inner)])),
                LetBind::NotApplicable => {
                    let mut bindings = HashMap::new();
                    if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                        Some(bindings)
                    } else {
                        None
                    }
                }
            };
            record_decision_site(while_stmt.span.line, while_stmt.span.column, SUB_STMT, bindings.is_some());
            let Some(bindings) = bindings else {
                break;
            };
            // Pattern matched - add bindings (if any) and execute body
            let saved = if bindings.is_empty() {
                Vec::new()
            } else {
                crate::interpreter::bind_block_scope_shadows(bindings, env)
            };
            let ctrl = exec_block(&while_stmt.body, env, functions, classes, enums, impl_methods);
            if !saved.is_empty() {
                crate::interpreter::restore_block_scope_shadows(saved, env);
            }
            let ctrl = ctrl?;
            if let Some(result) = handle_loop_control_labeled(ctrl, &while_stmt.label) {
                return result;
            }
        }
        return Ok(Control::Next);
    }

    // Normal while loop
    // For while~ (is_suspend), await the condition value before checking truthiness
    //
    // OPTIMIZATION: Loop-invariant hoisting for patterns like
    //   `while i < arr.len():` / `while i < text.len():`
    // When the receiver is a bare local that is NOT mutated anywhere in the loop
    // body (and the body has no function calls that could alias it), we evaluate
    // the `.len()` / `.size()` / `.count()` once before the loop and compare
    // against the cached integer each iteration. See `try_hoist_loop_invariant_len`
    // and `body_may_mutate_var` below.
    let hoist = if !while_stmt.is_suspend {
        try_hoist_loop_invariant_len(
            &while_stmt.condition,
            &while_stmt.body,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?
    } else {
        None
    };

    if let Some(hoisted) = hoist {
        loop {
            check_interrupt!();
            check_execution_limit!();
            check_timeout!();

            // Evaluate only the "other" (variant) side of the comparison and
            // compare against the cached length integer directly.
            let other_val = evaluate_expr(hoisted.other_expr, env, functions, classes, enums, impl_methods)?;
            let other_int = match other_val {
                Value::Int(n) => n,
                _ => {
                    // Variant side didn't evaluate to an int — bail out of the fast path
                    // and re-run this iteration with the slow path semantics.
                    // This should be very rare; fall through to a full condition eval.
                    let cond_val = eval_decision_cond(
                        &while_stmt.condition,
                        while_stmt.span.line,
                        while_stmt.span.column,
                        SUB_STMT,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    let decision_result = is_condition_present(&while_stmt.condition, &cond_val);
                    record_decision_site(while_stmt.span.line, while_stmt.span.column, SUB_STMT, decision_result);
                    if !decision_result {
                        break;
                    }
                    let ctrl = exec_block(&while_stmt.body, env, functions, classes, enums, impl_methods)?;
                    if let Some(result) = handle_loop_control_labeled(ctrl, &while_stmt.label) {
                        return result;
                    }
                    continue;
                }
            };

            let cached = hoisted.cached_len;
            // Compare: the cached value is always on `side_is_right` side of the op.
            // If cached is on right: lhs op rhs  == other_int op cached
            // If cached is on left:  lhs op rhs  == cached op other_int
            let decision_result = if hoisted.cached_on_right {
                match hoisted.op {
                    HoistOp::Lt => other_int < cached,
                    HoistOp::LtEq => other_int <= cached,
                    HoistOp::Gt => other_int > cached,
                    HoistOp::GtEq => other_int >= cached,
                    HoistOp::Eq => other_int == cached,
                    HoistOp::NotEq => other_int != cached,
                }
            } else {
                match hoisted.op {
                    HoistOp::Lt => cached < other_int,
                    HoistOp::LtEq => cached <= other_int,
                    HoistOp::Gt => cached > other_int,
                    HoistOp::GtEq => cached >= other_int,
                    HoistOp::Eq => cached == other_int,
                    HoistOp::NotEq => cached != other_int,
                }
            };

            record_decision_site(while_stmt.span.line, while_stmt.span.column, SUB_STMT, decision_result);

            if !decision_result {
                break;
            }
            let ctrl = exec_block(&while_stmt.body, env, functions, classes, enums, impl_methods)?;
            if let Some(result) = handle_loop_control_labeled(ctrl, &while_stmt.label) {
                return result;
            }
        }
        return Ok(Control::Next);
    }

    loop {
        check_interrupt!();
        check_execution_limit!();
        check_timeout!();
        let cond_val = eval_decision_cond(
            &while_stmt.condition,
            while_stmt.span.line,
            while_stmt.span.column,
            SUB_STMT,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?;
        let cond_val = if while_stmt.is_suspend {
            await_value(cond_val)?
        } else {
            cond_val
        };

        let decision_result = is_condition_present(&while_stmt.condition, &cond_val);

        // COVERAGE: Record decision for while condition on each iteration
        record_decision_site(while_stmt.span.line, while_stmt.span.column, SUB_STMT, decision_result);

        if !decision_result {
            break;
        }
        let ctrl = exec_block(&while_stmt.body, env, functions, classes, enums, impl_methods)?;
        if let Some(result) = handle_loop_control_labeled(ctrl, &while_stmt.label) {
            return result;
        }
    }
    Ok(Control::Next)
}

#[derive(Clone)]
enum InlineIntOperand {
    Target,
    Index,
    IndexPlus { delta: i64 },
    IndexMinus { delta: i64 },
    IndexModulo { divisor: i64 },
    IndexTimes { factor: i64 },
    IndexBitAnd { mask: i64 },
    IndexBitOr { mask: i64 },
    IndexBitXor { mask: i64 },
    IndexShiftLeft { bits: u32 },
    IndexShiftRight { bits: u32 },
    Const(i64),
    EnvVar(String),
    LenOf(String),
    DictValue { dict: String, key: String },
}

struct TwoArgIntHelperLoop {
    target: String,
    index: String,
    end: InlineIntOperand,
    op: BinOp,
    left: InlineIntOperand,
    right: InlineIntOperand,
}

struct OneArgIntHelperLoop {
    target: String,
    index: String,
    end: InlineIntOperand,
    op: BinOp,
    left: InlineIntOperand,
    right: InlineIntOperand,
}

struct DirectIntWhileLoop {
    target: String,
    index: String,
    end: InlineIntOperand,
    op: BinOp,
    left: InlineIntOperand,
    right: InlineIntOperand,
}

struct DirectIntMatchCountWhileLoop {
    target: String,
    index: String,
    end: InlineIntOperand,
    predicate: DirectIntBranchPredicate,
    op: BinOp,
    left: InlineIntOperand,
    right: InlineIntOperand,
}

enum DirectIntBranchPredicate {
    IndexEquals {
        needle: i64,
        match_when_equal: bool,
    },
    IndexModuloEquals {
        divisor: i64,
        remainder: i64,
        match_when_equal: bool,
    },
    IndexBitAndEquals {
        mask: i64,
        expected: i64,
        match_when_equal: bool,
    },
}

enum InlineFloatOperand {
    Target,
    Const(f64),
}

struct DirectFloatWhileLoop {
    target: String,
    index: String,
    end: InlineIntOperand,
    op: BinOp,
    left: InlineFloatOperand,
    right: InlineFloatOperand,
}

struct IndexedIntArrayWhileLoop {
    target: String,
    index: String,
    array: String,
    op: BinOp,
    left: IndexedIntArrayOperand,
    right: IndexedIntArrayOperand,
}

struct IndexedIntArrayMatchCountWhileLoop {
    target: String,
    index: String,
    array: String,
    needle: i64,
    match_when_equal: bool,
    op: BinOp,
    left: IndexedIntArrayOperand,
    right: IndexedIntArrayOperand,
}

enum IndexedIntArrayOperand {
    Target,
    Index,
    Element,
    DictValue { dict: String, key: String },
    Const(i64),
}

struct IndexedFloatArrayWhileLoop {
    target: String,
    index: String,
    array: String,
    op: BinOp,
    left: IndexedFloatArrayOperand,
    right: IndexedFloatArrayOperand,
}

struct IndexedFloatArrayMatchCountWhileLoop {
    target: String,
    index: String,
    array: String,
    needle: f64,
    match_when_equal: bool,
    op: BinOp,
    left: IndexedIntArrayOperand,
    right: IndexedIntArrayOperand,
}

struct IndexedStringMatchCountWhileLoop {
    target: String,
    index: String,
    text: String,
    needle: char,
    match_when_equal: bool,
    op: BinOp,
    left: IndexedIntArrayOperand,
    right: IndexedIntArrayOperand,
}

enum IndexedFloatArrayOperand {
    Target,
    Element,
    Const(f64),
}

fn try_exec_direct_float_while_loop(while_stmt: &WhileStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_direct_float_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || inline_operand_is_env_var(&loop_shape.end, &loop_shape.target)
        || inline_operand_len_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Float(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let end = match eval_stable_inline_operand(&loop_shape.end, env, 0, index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let left_value = eval_float_operand(&loop_shape.left, target);
        let right_value = eval_float_operand(&loop_shape.right, target);
        target = match loop_shape.op {
            BinOp::Add => left_value + right_value,
            BinOp::Sub => left_value - right_value,
            BinOp::Mul => left_value * right_value,
            _ => return Ok(None),
        };
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Float(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_direct_float_while_loop(while_stmt: &WhileStmt) -> Option<DirectFloatWhileLoop> {
    let (index, end) = parse_simple_index_less_than(&while_stmt.condition)?;
    let [assignment_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::Assignment(assign) = assignment_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(DirectFloatWhileLoop {
        target: target.clone(),
        index,
        end,
        op: *op,
        left: parse_float_operand(left, target)?,
        right: parse_float_operand(right, target)?,
    })
}

fn parse_float_operand(expr: &Expr, target: &str) -> Option<InlineFloatOperand> {
    match expr {
        Expr::Identifier(name) if name == target => Some(InlineFloatOperand::Target),
        Expr::Float(value) | Expr::TypedFloat(value, _) => Some(InlineFloatOperand::Const(*value)),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(InlineFloatOperand::Const(*value as f64)),
        _ => None,
    }
}

fn eval_float_operand(operand: &InlineFloatOperand, target: f64) -> f64 {
    match operand {
        InlineFloatOperand::Target => target,
        InlineFloatOperand::Const(value) => *value,
    }
}

fn try_exec_indexed_float_array_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_indexed_float_array_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || loop_shape.target == loop_shape.array
        || loop_shape.index == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Float(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };
    let end = values.len() as i64;

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let element = match values.get_value(index as usize) {
            Some(Value::Float(value)) => value,
            _ => return Ok(None),
        };
        let left_value = eval_indexed_float_array_operand(&loop_shape.left, target, element);
        let right_value = eval_indexed_float_array_operand(&loop_shape.right, target, element);
        target = match loop_shape.op {
            BinOp::Add => left_value + right_value,
            BinOp::Sub => left_value - right_value,
            BinOp::Mul => left_value * right_value,
            _ => return Ok(None),
        };
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Float(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_indexed_float_array_while_loop(while_stmt: &WhileStmt) -> Option<IndexedFloatArrayWhileLoop> {
    let (index, array) = parse_index_less_than_len_call(&while_stmt.condition)?;
    let [assignment_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::Assignment(assign) = assignment_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(IndexedFloatArrayWhileLoop {
        target: target.clone(),
        index: index.clone(),
        array: array.clone(),
        op: *op,
        left: parse_indexed_float_array_operand(left, target, &index, &array)?,
        right: parse_indexed_float_array_operand(right, target, &index, &array)?,
    })
}

fn parse_indexed_float_array_operand(
    expr: &Expr,
    target: &str,
    index: &str,
    array: &str,
) -> Option<IndexedFloatArrayOperand> {
    match expr {
        Expr::Identifier(name) if name == target => Some(IndexedFloatArrayOperand::Target),
        Expr::Float(value) | Expr::TypedFloat(value, _) => Some(IndexedFloatArrayOperand::Const(*value)),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(IndexedFloatArrayOperand::Const(*value as f64)),
        Expr::Index {
            receiver,
            index: index_expr,
        } if matches!(receiver.as_ref(), Expr::Identifier(name) if name == array)
            && matches!(index_expr.as_ref(), Expr::Identifier(name) if name == index) =>
        {
            Some(IndexedFloatArrayOperand::Element)
        }
        _ => None,
    }
}

fn eval_indexed_float_array_operand(operand: &IndexedFloatArrayOperand, target: f64, element: f64) -> f64 {
    match operand {
        IndexedFloatArrayOperand::Target => target,
        IndexedFloatArrayOperand::Element => element,
        IndexedFloatArrayOperand::Const(value) => *value,
    }
}

fn try_exec_indexed_string_match_count_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_indexed_string_match_count_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || loop_shape.target == loop_shape.text
        || loop_shape.index == loop_shape.text
        || !loop_shape.needle.is_ascii()
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(None),
    };
    let text = match fast_path_get(env, &loop_shape.text) {
        Some(Value::Str(value)) if value.is_ascii() => value.clone(),
        _ => return Ok(None),
    };
    let left = match lower_indexed_int_array_operand(&loop_shape.left, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_indexed_int_array_operand(&loop_shape.right, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let end = text.len() as i64;
    let needle = loop_shape.needle as u8;
    let bytes = text.as_bytes();

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let byte = bytes[index as usize];
        if (byte == needle) == loop_shape.match_when_equal {
            let left_value = eval_indexed_int_array_operand(&left, target, index, 0);
            let right_value = eval_indexed_int_array_operand(&right, target, index, 0);
            target = match loop_shape.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
        }
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_indexed_string_match_count_while_loop(while_stmt: &WhileStmt) -> Option<IndexedStringMatchCountWhileLoop> {
    let (index, text) = parse_index_less_than_len_call(&while_stmt.condition)?;
    let [if_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::If(if_stmt) = if_node else {
        return None;
    };
    if if_stmt.is_suspend
        || if_stmt.let_pattern.is_some()
        || !if_stmt.elif_branches.is_empty()
        || if_stmt.else_block.is_some()
    {
        return None;
    }
    let (needle, match_when_equal) = parse_indexed_string_equality_condition(&if_stmt.condition, &index, &text)?;

    let [then_node] = if_stmt.then_block.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = then_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    let left = parse_indexed_int_array_operand(left, target, &index, &text)?;
    let right = parse_indexed_int_array_operand(right, target, &index, &text)?;
    if indexed_int_array_operand_uses_element(&left) || indexed_int_array_operand_uses_element(&right) {
        return None;
    }

    Some(IndexedStringMatchCountWhileLoop {
        target: target.clone(),
        index: index.clone(),
        text: text.clone(),
        needle,
        match_when_equal,
        op: *op,
        left,
        right,
    })
}

fn try_exec_indexed_float_array_match_count_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_indexed_float_array_match_count_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || loop_shape.target == loop_shape.array
        || loop_shape.index == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };
    let left = match lower_indexed_int_array_operand(&loop_shape.left, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_indexed_int_array_operand(&loop_shape.right, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let end = values.len() as i64;

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let element = match values.get_value(index as usize) {
            Some(Value::Float(value)) => value,
            _ => return Ok(None),
        };
        if (element == loop_shape.needle) == loop_shape.match_when_equal {
            let left_value = eval_indexed_int_array_operand(&left, target, index, 0);
            let right_value = eval_indexed_int_array_operand(&right, target, index, 0);
            target = match loop_shape.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
        }
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_indexed_float_array_match_count_while_loop(
    while_stmt: &WhileStmt,
) -> Option<IndexedFloatArrayMatchCountWhileLoop> {
    let (index, array) = parse_index_less_than_len_call(&while_stmt.condition)?;
    let [if_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::If(if_stmt) = if_node else {
        return None;
    };
    if if_stmt.is_suspend
        || if_stmt.let_pattern.is_some()
        || !if_stmt.elif_branches.is_empty()
        || if_stmt.else_block.is_some()
    {
        return None;
    }
    let (needle, match_when_equal) = parse_indexed_float_array_equality_condition(&if_stmt.condition, &index, &array)?;

    let [then_node] = if_stmt.then_block.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = then_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(IndexedFloatArrayMatchCountWhileLoop {
        target: target.clone(),
        index: index.clone(),
        array: array.clone(),
        needle,
        match_when_equal,
        op: *op,
        left: parse_indexed_int_array_operand(left, target, &index, &array)?,
        right: parse_indexed_int_array_operand(right, target, &index, &array)?,
    })
}

fn try_exec_indexed_int_array_match_count_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_indexed_int_array_match_count_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || loop_shape.target == loop_shape.array
        || loop_shape.index == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };
    let left = match lower_indexed_int_array_operand(&loop_shape.left, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_indexed_int_array_operand(&loop_shape.right, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let end = values.len() as i64;

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let element = match values.get_value(index as usize) {
            Some(Value::Int(value)) => value,
            _ => return Ok(None),
        };
        if (element == loop_shape.needle) == loop_shape.match_when_equal {
            let left_value = eval_indexed_int_array_operand(&left, target, index, element);
            let right_value = eval_indexed_int_array_operand(&right, target, index, element);
            target = match loop_shape.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
        }
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_indexed_int_array_match_count_while_loop(
    while_stmt: &WhileStmt,
) -> Option<IndexedIntArrayMatchCountWhileLoop> {
    let (index, array) = parse_index_less_than_len_call(&while_stmt.condition)?;
    let [if_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::If(if_stmt) = if_node else {
        return None;
    };
    if if_stmt.is_suspend
        || if_stmt.let_pattern.is_some()
        || !if_stmt.elif_branches.is_empty()
        || if_stmt.else_block.is_some()
    {
        return None;
    }
    let (needle, match_when_equal) = parse_indexed_int_array_equality_condition(&if_stmt.condition, &index, &array)?;

    let [then_node] = if_stmt.then_block.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = then_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(IndexedIntArrayMatchCountWhileLoop {
        target: target.clone(),
        index: index.clone(),
        array: array.clone(),
        needle,
        match_when_equal,
        op: *op,
        left: parse_indexed_int_array_operand(left, target, &index, &array)?,
        right: parse_indexed_int_array_operand(right, target, &index, &array)?,
    })
}

fn try_exec_indexed_int_array_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_indexed_int_array_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || loop_shape.target == loop_shape.array
        || loop_shape.index == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };
    let left = match lower_indexed_int_array_operand(&loop_shape.left, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_indexed_int_array_operand(&loop_shape.right, env) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let end = values.len() as i64;

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let element = match values.get_value(index as usize) {
            Some(Value::Int(value)) => value,
            _ => return Ok(None),
        };
        let left_value = eval_indexed_int_array_operand(&left, target, index, element);
        let right_value = eval_indexed_int_array_operand(&right, target, index, element);
        target = match loop_shape.op {
            BinOp::Add => left_value.wrapping_add(right_value),
            BinOp::Sub => left_value.wrapping_sub(right_value),
            BinOp::Mul => left_value.wrapping_mul(right_value),
            _ => return Ok(None),
        };
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_indexed_int_array_while_loop(while_stmt: &WhileStmt) -> Option<IndexedIntArrayWhileLoop> {
    let (index, array) = parse_index_less_than_len_call(&while_stmt.condition)?;
    let [assignment_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::Assignment(assign) = assignment_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(IndexedIntArrayWhileLoop {
        target: target.clone(),
        index: index.clone(),
        array: array.clone(),
        op: *op,
        left: parse_indexed_int_array_operand(left, target, &index, &array)?,
        right: parse_indexed_int_array_operand(right, target, &index, &array)?,
    })
}

fn parse_index_less_than_len_call(expr: &Expr) -> Option<(String, String)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    if *op != BinOp::Lt {
        return None;
    }
    let Expr::Identifier(index) = left.as_ref() else {
        return None;
    };
    let Expr::MethodCall {
        receiver,
        method,
        args,
        generic_args,
    } = right.as_ref()
    else {
        return None;
    };
    if method != "len" || !args.is_empty() || !generic_args.is_empty() {
        return None;
    }
    let Expr::Identifier(array) = receiver.as_ref() else {
        return None;
    };
    Some((index.clone(), array.clone()))
}

fn parse_indexed_int_array_equality_condition(expr: &Expr, index: &str, array: &str) -> Option<(i64, bool)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let match_when_equal = match op {
        BinOp::Eq => true,
        BinOp::NotEq => false,
        _ => return None,
    };
    if is_indexed_array_element(left, index, array) {
        Some((parse_static_int(right)?, match_when_equal))
    } else if is_indexed_array_element(right, index, array) {
        Some((parse_static_int(left)?, match_when_equal))
    } else {
        None
    }
}

fn parse_indexed_float_array_equality_condition(expr: &Expr, index: &str, array: &str) -> Option<(f64, bool)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let match_when_equal = match op {
        BinOp::Eq => true,
        BinOp::NotEq => false,
        _ => return None,
    };
    if is_indexed_array_element(left, index, array) {
        Some((parse_static_float(right)?, match_when_equal))
    } else if is_indexed_array_element(right, index, array) {
        Some((parse_static_float(left)?, match_when_equal))
    } else {
        None
    }
}

fn parse_indexed_string_equality_condition(expr: &Expr, index: &str, text: &str) -> Option<(char, bool)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let match_when_equal = match op {
        BinOp::Eq => true,
        BinOp::NotEq => false,
        _ => return None,
    };
    if is_indexed_array_element(left, index, text) {
        Some((parse_single_static_char(right)?, match_when_equal))
    } else if is_indexed_array_element(right, index, text) {
        Some((parse_single_static_char(left)?, match_when_equal))
    } else {
        None
    }
}

fn is_indexed_array_element(expr: &Expr, index: &str, array: &str) -> bool {
    let Expr::Index {
        receiver,
        index: index_expr,
    } = expr
    else {
        return false;
    };
    matches!(receiver.as_ref(), Expr::Identifier(name) if name == array)
        && matches!(index_expr.as_ref(), Expr::Identifier(name) if name == index)
}

fn indexed_int_array_operand_uses_element(operand: &IndexedIntArrayOperand) -> bool {
    matches!(operand, IndexedIntArrayOperand::Element)
}

fn parse_indexed_int_array_operand(
    expr: &Expr,
    target: &str,
    index: &str,
    array: &str,
) -> Option<IndexedIntArrayOperand> {
    match expr {
        Expr::Identifier(name) if name == target => Some(IndexedIntArrayOperand::Target),
        Expr::Identifier(name) if name == index => Some(IndexedIntArrayOperand::Index),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(IndexedIntArrayOperand::Const(*value)),
        Expr::Index {
            receiver,
            index: index_expr,
        } => {
            if matches!(receiver.as_ref(), Expr::Identifier(name) if name == array)
                && matches!(index_expr.as_ref(), Expr::Identifier(name) if name == index)
            {
                Some(IndexedIntArrayOperand::Element)
            } else if let Expr::Identifier(dict) = receiver.as_ref() {
                let key = parse_static_string_key(index_expr)?;
                Some(IndexedIntArrayOperand::DictValue {
                    dict: dict.clone(),
                    key,
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn lower_indexed_int_array_operand(
    operand: &IndexedIntArrayOperand,
    env: &Env,
) -> Result<IndexedIntArrayOperand, CompileError> {
    match operand {
        IndexedIntArrayOperand::DictValue { dict, key } => {
            let value = match fast_path_get(env, dict) {
                Some(Value::Dict(values)) | Some(Value::FrozenDict(values)) => values.get(key),
                _ => None,
            };
            match value {
                Some(Value::Int(value)) => Ok(IndexedIntArrayOperand::Const(*value)),
                _ => Err(CompileError::runtime(format!(
                    "integer loop dict lookup `{dict}[{key}]` is not an integer"
                ))),
            }
        }
        IndexedIntArrayOperand::Target => Ok(IndexedIntArrayOperand::Target),
        IndexedIntArrayOperand::Index => Ok(IndexedIntArrayOperand::Index),
        IndexedIntArrayOperand::Element => Ok(IndexedIntArrayOperand::Element),
        IndexedIntArrayOperand::Const(value) => Ok(IndexedIntArrayOperand::Const(*value)),
    }
}

fn eval_indexed_int_array_operand(operand: &IndexedIntArrayOperand, target: i64, index: i64, element: i64) -> i64 {
    match operand {
        IndexedIntArrayOperand::Target => target,
        IndexedIntArrayOperand::Index => index,
        IndexedIntArrayOperand::Element => element,
        IndexedIntArrayOperand::DictValue { .. } => unreachable!("dict lookup operand was not lowered"),
        IndexedIntArrayOperand::Const(value) => *value,
    }
}

fn try_exec_direct_int_match_count_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_direct_int_match_count_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || inline_operand_is_env_var(&loop_shape.end, &loop_shape.target)
        || inline_operand_len_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let end = match eval_stable_inline_operand(&loop_shape.end, env, target, index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let left = match lower_stable_inline_operand(loop_shape.left, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_stable_inline_operand(loop_shape.right, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        if eval_direct_int_branch_predicate(&loop_shape.predicate, index) {
            let left_value = eval_inline_operand(&left, target, index);
            let right_value = eval_inline_operand(&right, target, index);
            target = match loop_shape.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
        }
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_direct_int_match_count_while_loop(while_stmt: &WhileStmt) -> Option<DirectIntMatchCountWhileLoop> {
    let (index, end) = parse_simple_index_less_than(&while_stmt.condition)?;
    let [if_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::If(if_stmt) = if_node else {
        return None;
    };
    if if_stmt.is_suspend
        || if_stmt.let_pattern.is_some()
        || !if_stmt.elif_branches.is_empty()
        || if_stmt.else_block.is_some()
    {
        return None;
    }
    let predicate = parse_index_branch_condition(&if_stmt.condition, &index)?;

    let [then_node] = if_stmt.then_block.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = then_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(DirectIntMatchCountWhileLoop {
        target: target.clone(),
        index,
        end,
        predicate,
        op: *op,
        left: parse_inline_call_arg(left)?,
        right: parse_inline_call_arg(right)?,
    })
}

fn try_exec_direct_int_while_loop(while_stmt: &WhileStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_direct_int_while_loop(while_stmt) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || inline_operand_is_env_var(&loop_shape.end, &loop_shape.target)
        || inline_operand_len_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let end = match eval_stable_inline_operand(&loop_shape.end, env, target, index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let left = match lower_stable_inline_operand(loop_shape.left, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_stable_inline_operand(loop_shape.right, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let left_value = eval_inline_operand(&left, target, index);
        let right_value = eval_inline_operand(&right, target, index);
        target = match loop_shape.op {
            BinOp::Add => left_value.wrapping_add(right_value),
            BinOp::Sub => left_value.wrapping_sub(right_value),
            BinOp::Mul => left_value.wrapping_mul(right_value),
            _ => return Ok(None),
        };
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn while_loop_eligible(while_stmt: &WhileStmt) -> bool {
    !while_stmt.is_suspend
        && while_stmt.let_pattern.is_none()
        && while_stmt.label.is_none()
        && while_stmt.invariants.is_empty()
        && !is_coverage_enabled()
        && !crate::interpreter::is_execution_limit_enabled()
}

fn var_is_mutable_in_env(name: &str) -> bool {
    !CONST_NAMES.with(|cell| cell.borrow().contains(name))
        && !IMMUTABLE_VARS.with(|cell| cell.borrow().contains(name))
}

fn lower_and_check_inline_steps(
    raw_steps: Vec<InlineIntStep>,
    env: &Env,
    target_var: &str,
    index: &str,
    forbidden_var: &str,
) -> Option<Vec<InlineIntStep>> {
    let mut lowered = Vec::with_capacity(raw_steps.len());
    for step in raw_steps {
        match step {
            InlineIntStep::Push(operand) => {
                if inline_operand_is_env_var(&operand, forbidden_var)
                    || inline_operand_len_receiver_conflicts(&operand, target_var, index)
                    || inline_operand_len_receiver_conflicts(&operand, forbidden_var, index)
                    || inline_operand_dict_receiver_conflicts(&operand, target_var, index)
                    || inline_operand_dict_receiver_conflicts(&operand, forbidden_var, index)
                {
                    return None;
                }
                let ok = lower_stable_inline_operand(operand, env, target_var, index).ok()?;
                lowered.push(InlineIntStep::Push(ok));
            }
            InlineIntStep::Apply(op) => lowered.push(InlineIntStep::Apply(op)),
        }
    }
    Some(lowered)
}

#[inline(always)]
fn eval_inline_int_steps(
    steps: &[InlineIntStep],
    stack: &mut [i64; INLINE_INT_STACK_MAX],
    target: i64,
    index: i64,
) -> Result<i64, CompileError> {
    let mut sp = 0usize;
    for step in steps {
        match step {
            InlineIntStep::Push(operand) => {
                stack[sp] = eval_inline_operand(operand, target, index);
                sp += 1;
            }
            InlineIntStep::Apply(op) => {
                let rhs = stack[sp - 1];
                let lhs = stack[sp - 2];
                sp -= 1;
                stack[sp - 1] = match op {
                    InlineIntArith::Add => lhs.wrapping_add(rhs),
                    InlineIntArith::Sub => lhs.wrapping_sub(rhs),
                    InlineIntArith::Mul => lhs.wrapping_mul(rhs),
                    InlineIntArith::Mod => {
                        if rhs == 0 {
                            return Err(crate::interpreter::expr::division_by_zero_error(
                                "modulo by zero",
                                "cannot perform modulo by zero",
                            ));
                        }
                        lhs.wrapping_rem(rhs)
                    }
                };
            }
        }
    }
    Ok(stack[0])
}

fn compile_expr_steps(
    expr: &Expr,
    index: &str,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<Vec<InlineIntStep>> {
    let mut raw = Vec::new();
    emit_inline_int_expr(expr, None, index, env, functions, 0, &mut raw)?;
    inline_int_steps_max_depth(&raw)?;
    Some(raw)
}

fn try_exec_array_push_int_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Result<Option<Control>, CompileError> {
    if !while_loop_eligible(while_stmt) {
        return Ok(None);
    }

    let Some((index, end)) = parse_simple_index_less_than(&while_stmt.condition) else {
        return Ok(None);
    };
    let (state_assign, push_node, increment_node) = match while_stmt.body.statements.as_slice() {
        [push_node, inc_node] => (None, push_node, inc_node),
        [Node::Assignment(state_assign), push_node, inc_node] => (Some(state_assign), push_node, inc_node),
        _ => return Ok(None),
    };

    let state_target_and_expr = if let Some(assign) = state_assign {
        if assign.op != AssignOp::Assign {
            return Ok(None);
        }
        let Expr::Identifier(state_var) = &assign.target else {
            return Ok(None);
        };
        Some((state_var.as_str(), &assign.value))
    } else {
        None
    };

    let Node::Expression(Expr::MethodCall {
        receiver,
        method,
        args,
        generic_args,
    }) = push_node
    else {
        return Ok(None);
    };
    if !generic_args.is_empty()
        || method != "push"
        || args.len() != 1
        || args[0].name.is_some()
        || args[0].label.is_some()
    {
        return Ok(None);
    }
    let Expr::Identifier(arr_name) = receiver.as_ref() else {
        return Ok(None);
    };
    let Node::Assignment(inc_assign) = increment_node else {
        return Ok(None);
    };
    if inc_assign.op != AssignOp::Assign
        || !matches!(&inc_assign.target, Expr::Identifier(name) if name == &index)
        || !is_increment_by_one(&inc_assign.value, &index)
    {
        return Ok(None);
    }

    let state_name = state_target_and_expr.map(|(s, _)| s).unwrap_or("\0");
    if arr_name == &index
        || arr_name == state_name
        || state_name == index
        || inline_operand_is_env_var(&end, arr_name)
        || inline_operand_is_env_var(&end, state_name)
        || inline_operand_len_receiver_conflicts(&end, arr_name, &index)
        || inline_operand_len_receiver_conflicts(&end, state_name, &index)
        || inline_operand_dict_receiver_conflicts(&end, arr_name, &index)
        || inline_operand_dict_receiver_conflicts(&end, state_name, &index)
        || !var_is_mutable_in_env(arr_name)
        || !var_is_mutable_in_env(&index)
        || (state_target_and_expr.is_some() && !var_is_mutable_in_env(state_name))
    {
        return Ok(None);
    }

    let Some(raw_push) = compile_expr_steps(&args[0].value, &index, env, functions) else {
        return Ok(None);
    };
    let Some(push_steps) = lower_and_check_inline_steps(raw_push, env, state_name, &index, arr_name) else {
        return Ok(None);
    };
    let state_steps = if let Some((_, state_expr)) = state_target_and_expr {
        let Some(raw_state) = compile_expr_steps(state_expr, &index, env, functions) else {
            return Ok(None);
        };
        let Some(steps) = lower_and_check_inline_steps(raw_state, env, state_name, &index, arr_name) else {
            return Ok(None);
        };
        Some(steps)
    } else {
        None
    };

    let mut index_val = match fast_path_get(env, &index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut state_val = if state_steps.is_some() {
        match fast_path_get(env, state_name) {
            Some(Value::Int(value)) => *value,
            _ => return Ok(None),
        }
    } else {
        0
    };
    let mut arr_arc = match fast_path_get(env, arr_name) {
        Some(Value::Array(arr)) => Arc::clone(arr),
        _ => return Ok(None),
    };
    let Ok(end_val) = eval_stable_inline_operand(&end, env, state_val, index_val) else {
        return Ok(None);
    };

    if index_val < end_val {
        let count = (end_val as i128 - index_val as i128) as usize;
        let vec: &mut Vec<Value> = &mut *Arc::make_mut(&mut arr_arc);
        vec.reserve(count.min(1_000_000));
        let mut stack = [0i64; INLINE_INT_STACK_MAX];
        let mut iterations = 0u64;
        while index_val < end_val {
            if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
                if state_steps.is_some() {
                    fast_path_store(env, state_name.to_string(), Value::Int(state_val));
                }
                fast_path_store(env, arr_name.clone(), Value::Array(arr_arc));
                fast_path_store(env, index, Value::Int(index_val));
                return Err(CompileError::TimeoutExceeded {
                    timeout_secs: crate::interpreter::timeout_limit_secs(),
                });
            }
            let next_state = match &state_steps {
                Some(steps) => match eval_inline_int_steps(steps, &mut stack, state_val, index_val) {
                    Ok(v) => v,
                    Err(e) => {
                        fast_path_store(env, state_name.to_string(), Value::Int(state_val));
                        fast_path_store(env, arr_name.clone(), Value::Array(arr_arc));
                        fast_path_store(env, index, Value::Int(index_val));
                        return Err(e);
                    }
                },
                None => state_val,
            };
            let pushed = match eval_inline_int_steps(&push_steps, &mut stack, next_state, index_val) {
                Ok(v) => v,
                Err(e) => {
                    if state_steps.is_some() {
                        fast_path_store(env, state_name.to_string(), Value::Int(state_val));
                    }
                    fast_path_store(env, arr_name.clone(), Value::Array(arr_arc));
                    fast_path_store(env, index, Value::Int(index_val));
                    return Err(e);
                }
            };
            state_val = next_state;
            vec.push(crate::interpreter::coerce_to_named_list_element(env, arr_name, false, Value::Int(pushed)));
            index_val = index_val.wrapping_add(1);
            iterations = iterations.wrapping_add(1);
        }
        if state_steps.is_some() {
            fast_path_store(env, state_name.to_string(), Value::Int(state_val));
        }
        fast_path_store(env, arr_name.clone(), Value::Array(arr_arc));
        fast_path_store(env, index, Value::Int(index_val));
    }
    Ok(Some(Control::Next))
}

fn try_exec_string_concat_while_loop(while_stmt: &WhileStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some((index, end)) = parse_simple_index_less_than(&while_stmt.condition) else {
        return Ok(None);
    };
    let [assign_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return Ok(None);
    };
    let Node::Assignment(assign) = assign_node else {
        return Ok(None);
    };
    if assign.op != AssignOp::Assign {
        return Ok(None);
    }
    let Expr::Identifier(target) = &assign.target else {
        return Ok(None);
    };
    let Expr::Binary {
        op: BinOp::Add,
        left,
        right,
    } = &assign.value
    else {
        return Ok(None);
    };
    let Expr::Identifier(lhs_name) = left.as_ref() else {
        return Ok(None);
    };
    if lhs_name != target {
        return Ok(None);
    }
    let Expr::String(piece) = right.as_ref() else {
        return Ok(None);
    };
    let Node::Assignment(inc_assign) = increment_node else {
        return Ok(None);
    };
    if inc_assign.op != AssignOp::Assign
        || !matches!(&inc_assign.target, Expr::Identifier(name) if name == &index)
        || !is_increment_by_one(&inc_assign.value, &index)
    {
        return Ok(None);
    }

    if target == &index
        || inline_operand_is_env_var(&end, target)
        || inline_operand_len_receiver_conflicts(&end, target, &index)
        || inline_operand_dict_receiver_conflicts(&end, target, &index)
        || CONST_NAMES.with(|cell| cell.borrow().contains(target) || cell.borrow().contains(&index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(target) || cell.borrow().contains(&index))
    {
        return Ok(None);
    }

    let index_val = match fast_path_get(env, &index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let start_str = match fast_path_get(env, target) {
        Some(Value::Str(s)) => Arc::clone(s),
        _ => return Ok(None),
    };
    let Ok(end_val) = eval_stable_inline_operand(&end, env, 0, index_val) else {
        return Ok(None);
    };

    if index_val < end_val {
        let count_i128 = end_val as i128 - index_val as i128;
        if count_i128 > 4_000_000 {
            return Ok(None);
        }
        let count = count_i128 as usize;
        let extra_bytes = match count.checked_mul(piece.len()) {
            Some(b) if b <= 64 * 1024 * 1024 => b,
            _ => return Ok(None),
        };
        let mut buf = String::with_capacity(start_str.len() + extra_bytes);
        buf.push_str(start_str.as_str());
        for iter in 0..count {
            if iter & 0xfff == 0 && crate::interpreter::is_timeout_exceeded() {
                return Err(CompileError::TimeoutExceeded {
                    timeout_secs: crate::interpreter::timeout_limit_secs(),
                });
            }
            buf.push_str(piece);
        }
        fast_path_store(env, target.clone(), Value::text(buf));
        fast_path_store(env, index, Value::Int(end_val));
    }
    Ok(Some(Control::Next))
}

fn parse_direct_int_while_loop(while_stmt: &WhileStmt) -> Option<DirectIntWhileLoop> {
    let (index, end) = parse_simple_index_less_than(&while_stmt.condition)?;
    let [assignment_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };

    let Node::Assignment(assign) = assignment_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    let left = parse_direct_int_body_operand(left, &index)?;
    let right = parse_direct_int_body_operand(right, &index)?;

    Some(DirectIntWhileLoop {
        target: target.clone(),
        index,
        end,
        op: *op,
        left,
        right,
    })
}

fn try_exec_one_arg_int_helper_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_one_arg_int_helper_loop(while_stmt, functions) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || inline_operand_is_env_var(&loop_shape.end, &loop_shape.target)
        || inline_operand_len_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let end = match eval_stable_inline_operand(&loop_shape.end, env, target, index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let left = match lower_stable_inline_operand(loop_shape.left, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_stable_inline_operand(loop_shape.right, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let left_value = eval_inline_operand(&left, target, index);
        let right_value = eval_inline_operand(&right, target, index);
        target = match loop_shape.op {
            BinOp::Add => left_value.wrapping_add(right_value),
            BinOp::Sub => left_value.wrapping_sub(right_value),
            BinOp::Mul => left_value.wrapping_mul(right_value),
            _ => return Ok(None),
        };
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    crate::perf_counters::bump(&crate::perf_counters::WHILE_INLINE_INT_ITERS, iterations);
    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_one_arg_int_helper_loop(
    while_stmt: &WhileStmt,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<OneArgIntHelperLoop> {
    let (index, end) = parse_simple_index_less_than(&while_stmt.condition)?;
    let [call_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(call_assign) = call_node else {
        return None;
    };
    if call_assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &call_assign.target else {
        return None;
    };
    let Expr::Call { callee, args } = &call_assign.value else {
        return None;
    };
    let Expr::Identifier(function_name) = callee.as_ref() else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    if arg.name.is_some() || arg.label.is_some() {
        return None;
    }

    let function = functions.get(function_name)?;
    let [param] = function.params.as_slice() else {
        return None;
    };
    if param.default.is_some() || param.variadic {
        return None;
    }

    let body_expr = match function.body.statements.as_slice() {
        [Node::Expression(expr)] => expr,
        [Node::Return(ret)] => ret.value.as_ref()?,
        _ => return None,
    };
    let Expr::Binary { op, left, right } = body_expr else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let call_arg = parse_inline_call_arg(&arg.value)?;
    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(OneArgIntHelperLoop {
        target: target.clone(),
        index,
        end,
        op: *op,
        left: substitute_one_arg_inline_operand(left, param.name.as_str(), &call_arg)?,
        right: substitute_one_arg_inline_operand(right, param.name.as_str(), &call_arg)?,
    })
}

fn try_exec_two_arg_int_helper_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_two_arg_int_helper_loop(while_stmt, functions) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || inline_operand_is_env_var(&loop_shape.end, &loop_shape.target)
        || inline_operand_len_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_len_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.left, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.right, &loop_shape.target, &loop_shape.index)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let end = match eval_stable_inline_operand(&loop_shape.end, env, target, index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let left = match lower_stable_inline_operand(loop_shape.left, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_stable_inline_operand(loop_shape.right, env, &loop_shape.target, &loop_shape.index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let left_value = eval_inline_operand(&left, target, index);
        let right_value = eval_inline_operand(&right, target, index);
        target = match loop_shape.op {
            BinOp::Add => left_value.wrapping_add(right_value),
            BinOp::Sub => left_value.wrapping_sub(right_value),
            BinOp::Mul => left_value.wrapping_mul(right_value),
            _ => return Ok(None),
        };
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    crate::perf_counters::bump(&crate::perf_counters::WHILE_INLINE_INT_ITERS, iterations);
    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_two_arg_int_helper_loop(
    while_stmt: &WhileStmt,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<TwoArgIntHelperLoop> {
    let (index, end) = parse_simple_index_less_than(&while_stmt.condition)?;
    let [call_node, increment_node] = while_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(call_assign) = call_node else {
        return None;
    };
    if call_assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &call_assign.target else {
        return None;
    };
    let Expr::Call { callee, args } = &call_assign.value else {
        return None;
    };
    let Expr::Identifier(function_name) = callee.as_ref() else {
        return None;
    };
    let [first_arg, second_arg] = args.as_slice() else {
        return None;
    };
    if first_arg.name.is_some() || first_arg.label.is_some() || second_arg.name.is_some() || second_arg.label.is_some()
    {
        return None;
    }

    let function = functions.get(function_name)?;
    let [first_param, second_param] = function.params.as_slice() else {
        return None;
    };
    if first_param.default.is_some() || first_param.variadic || second_param.default.is_some() || second_param.variadic
    {
        return None;
    }

    let body_expr = match function.body.statements.as_slice() {
        [Node::Expression(expr)] => expr,
        [Node::Return(ret)] => ret.value.as_ref()?,
        _ => return None,
    };
    let Expr::Binary { op, left, right } = body_expr else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    let call_args = [
        parse_inline_call_arg(&first_arg.value)?,
        parse_inline_call_arg(&second_arg.value)?,
    ];
    let params = [first_param.name.as_str(), second_param.name.as_str()];

    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    Some(TwoArgIntHelperLoop {
        target: target.clone(),
        index,
        end,
        op: *op,
        left: substitute_inline_operand(left, &params, &call_args)?,
        right: substitute_inline_operand(right, &params, &call_args)?,
    })
}

// ---------------------------------------------------------------------------
// Generalised inline-integer-expression while loop.
//
// The matchers above recognise an assignment whose value is *exactly* a call
// (`acc = add(acc, i)`) or *exactly* a binary of index/const operands
// (`acc = acc + i`). Neither recognises the accumulate idiom the standard
// library is written in, `acc = acc + f(i, 0)`, because the call sits inside a
// binary operand. Two loops with identical semantics therefore differed by
// ~940x on this host, measured 2026-09-12:
// doc/08_tracking/bug/interpreter_while_loop_fast_path_shape_cliff_2026-09-12.md
//
// Rather than adding one more literal shape, this matcher generalises the
// assigned value to an integer EXPRESSION TREE flattened to a post-order step
// list: leaves are the existing `InlineIntOperand`s, interior nodes are
// Add/Sub/Mul, and a call to a single-expression helper is inlined by splicing
// the steps of its arguments in for its parameters. `acc = f(acc, i)`,
// `acc = acc + f(i, 0)` and `acc = f(i, 0) + acc` are then all the same shape.
//
// Semantics preserved against the generic AST walk:
//   * Add/Sub/Mul WRAP on i64 overflow, exactly as `fast_int_binop`
//     (interpreter/expr/ops.rs:127) does on the generic path.
//   * Div/Mod are deliberately NOT inlinable: the generic path raises a
//     division-by-zero error, which a wrapping evaluator cannot reproduce.
//   * Only helpers whose whole body is one expression over their own
//     parameters and integer literals are inlined, so an inlined call can have
//     no side effects and its position in the evaluation order is unobservable.
//     A helper that reads a module global is declined outright rather than
//     resolved against the caller frame.
//   * A parameter or return type annotated as anything but a 64-bit integer is
//     declined, so a float-typed helper keeps the generic path's coercion.
//
// Pinned by test/05_perf/interp/while_loop_shape_parity_spec.spl.
// ---------------------------------------------------------------------------

/// Maximum evaluation-stack depth an inline integer expression may need.
const INLINE_INT_STACK_MAX: usize = 16;
/// Maximum helper-call nesting the inline parser follows before declining.
const INLINE_INT_MAX_CALL_DEPTH: u32 = 4;
/// Maximum number of post-order steps an inline integer expression may expand
/// to. Parameter substitution duplicates an argument's steps once per use, so
/// this bounds the expansion of shapes like `f(f(f(x)))` where `f(x) = x * x`.
const INLINE_INT_MAX_STEPS: usize = 64;

#[derive(Clone, Copy)]
enum InlineIntArith {
    Add,
    Sub,
    Mul,
    Mod,
}

#[derive(Clone)]
enum InlineIntStep {
    Push(InlineIntOperand),
    Apply(InlineIntArith),
}

struct InlineIntExprLoop {
    target: String,
    index: String,
    end: InlineIntOperand,
    steps: Vec<InlineIntStep>,
}

fn inline_int_arith(op: &BinOp) -> Option<InlineIntArith> {
    match op {
        BinOp::Add => Some(InlineIntArith::Add),
        BinOp::Sub => Some(InlineIntArith::Sub),
        BinOp::Mul => Some(InlineIntArith::Mul),
        BinOp::Mod => Some(InlineIntArith::Mod),
        _ => None,
    }
}

/// A helper is only inlinable when every annotated parameter and its return
/// type are 64-bit integers. An unannotated parameter is fine: every operand
/// this matcher can build is an integer by construction.
fn inline_int_type_is_integer(ty: &simple_parser::ast::Type) -> bool {
    matches!(ty, simple_parser::ast::Type::Simple(name) if matches!(name.as_str(), "i64" | "int"))
}

fn inline_int_signature_is_integer(function: &FunctionDef) -> bool {
    if !function.generic_params.is_empty() {
        return false;
    }
    if let Some(ret) = &function.return_type {
        if !inline_int_type_is_integer(ret) {
            return false;
        }
    }
    function
        .params
        .iter()
        .all(|param| param.ty.as_ref().is_none_or(inline_int_type_is_integer))
}

/// Flatten `expr` into post-order `out` steps, or decline.
///
/// `bindings` is `None` at the loop's own (caller) scope, where a bare
/// identifier reads a local. Inside an inlined helper body it is `Some`, and
/// then ONLY the helper's own parameters and integer literals are legal — a
/// free identifier there would be a module global that must not be resolved
/// against the caller frame.
fn emit_inline_int_expr(
    expr: &Expr,
    bindings: Option<&[(String, Vec<InlineIntStep>)]>,
    index: &str,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    depth: u32,
    out: &mut Vec<InlineIntStep>,
) -> Option<()> {
    if out.len() >= INLINE_INT_MAX_STEPS {
        return None;
    }
    match expr {
        Expr::Integer(value) | Expr::TypedInteger(value, _) => {
            out.push(InlineIntStep::Push(InlineIntOperand::Const(*value)));
            Some(())
        }
        Expr::Identifier(name) => match bindings {
            Some(binds) => {
                let (_, steps) = binds.iter().find(|(param, _)| param == name)?;
                if out.len() + steps.len() > INLINE_INT_MAX_STEPS {
                    return None;
                }
                out.extend(steps.iter().cloned());
                Some(())
            }
            None => {
                out.push(InlineIntStep::Push(InlineIntOperand::EnvVar(name.clone())));
                Some(())
            }
        },
        Expr::Binary { op, left, right } if inline_int_arith(op).is_some() => {
            let arith = inline_int_arith(op)?;
            emit_inline_int_expr(left, bindings, index, env, functions, depth, out)?;
            emit_inline_int_expr(right, bindings, index, env, functions, depth, out)?;
            if out.len() >= INLINE_INT_MAX_STEPS {
                return None;
            }
            out.push(InlineIntStep::Apply(arith));
            Some(())
        }
        Expr::Call { callee, args } => {
            if depth >= INLINE_INT_MAX_CALL_DEPTH {
                return None;
            }
            let Expr::Identifier(function_name) = callee.as_ref() else {
                return None;
            };
            // A local of the same name shadows the function; decline rather
            // than inline a body the call would never have reached.
            if env.get(function_name).is_some() {
                return None;
            }
            let function = functions.get(function_name)?;
            if function.params.is_empty() || function.params.len() != args.len() {
                return None;
            }
            if !inline_int_signature_is_integer(function) {
                return None;
            }
            let body_expr = match function.body.statements.as_slice() {
                [Node::Expression(expr)] => expr,
                [Node::Return(ret)] => ret.value.as_ref()?,
                _ => return None,
            };
            let mut binds: Vec<(String, Vec<InlineIntStep>)> = Vec::with_capacity(args.len());
            for (param, arg) in function.params.iter().zip(args.iter()) {
                if arg.name.is_some() || arg.label.is_some() {
                    return None;
                }
                if param.default.is_some() || param.variadic || param.inject || param.call_site_label.is_some() {
                    return None;
                }
                let mut arg_steps = Vec::new();
                emit_inline_int_expr(&arg.value, bindings, index, env, functions, depth + 1, &mut arg_steps)?;
                binds.push((param.name.clone(), arg_steps));
            }
            emit_inline_int_expr(body_expr, Some(&binds), index, env, functions, depth + 1, out)
        }
        // Caller-scope-only leaves: `arr.len()`, `d["key"]`, `i % k`, `i & m`.
        other => {
            if bindings.is_some() {
                return None;
            }
            let operand = parse_direct_int_body_operand(other, index)?;
            out.push(InlineIntStep::Push(operand));
            Some(())
        }
    }
}

/// Validate the step list is a well-formed post-order expression and report the
/// evaluation-stack depth it needs.
fn inline_int_steps_max_depth(steps: &[InlineIntStep]) -> Option<usize> {
    let mut sp = 0usize;
    let mut max = 0usize;
    for step in steps {
        match step {
            InlineIntStep::Push(_) => {
                sp += 1;
                if sp > max {
                    max = sp;
                }
            }
            InlineIntStep::Apply(_) => {
                if sp < 2 {
                    return None;
                }
                sp -= 1;
            }
        }
    }
    if sp == 1 {
        Some(max)
    } else {
        None
    }
}

/// Name bound by a plain immutable `val name[: i64] = ...` block-local.
fn inline_block_local_val_name(let_stmt: &simple_parser::ast::LetStmt) -> Option<String> {
    if let_stmt.mutability.is_mutable()
        || let_stmt.is_ghost
        || let_stmt.is_suspend
        || let_stmt.value.is_none()
        || !matches!(let_stmt.storage_class, simple_parser::ast::StorageClass::Auto)
        || !let_stmt.ty.as_ref().is_none_or(inline_int_type_is_integer)
    {
        return None;
    }
    match &let_stmt.pattern {
        simple_parser::ast::Pattern::Identifier(name) => Some(name.clone()),
        _ => None,
    }
}

/// Replace every read of `name` in `expr` with `replacement`. Only integer
/// literals, identifiers and binary operators are rewritten; any other form
/// declines, because it could hide a read of `name` this walk cannot see.
fn substitute_inline_int_local(expr: &Expr, name: &str, replacement: &Expr, uses: &mut usize) -> Option<Expr> {
    match expr {
        Expr::Integer(_) | Expr::TypedInteger(..) => Some(expr.clone()),
        Expr::Identifier(id) if id == name => {
            *uses += 1;
            Some(replacement.clone())
        }
        Expr::Identifier(_) => Some(expr.clone()),
        Expr::Binary { op, left, right } => Some(Expr::Binary {
            op: op.clone(),
            left: Box::new(substitute_inline_int_local(left, name, replacement, uses)?),
            right: Box::new(substitute_inline_int_local(right, name, replacement, uses)?),
        }),
        _ => None,
    }
}


fn parse_inline_int_expr_loop(
    while_stmt: &WhileStmt,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Option<InlineIntExprLoop> {
    // Optional leading block-local integer `val t = <int expr>`: `t` is pure and
    // read-only, so it is spliced into the target expression (the matched
    // no-declaration shape) instead of disqualifying the whole loop.
    // Bug: interpreter_val_decl_in_loop_body_declines_every_matcher_2026-09-13.
    let (local_val, rest) = match while_stmt.body.statements.as_slice() {
        [Node::Let(let_stmt), rest @ ..] => (Some(let_stmt), rest),
        rest => (None, rest),
    };
    let [value_node, increment_node] = rest else {
        return None;
    };
    let Node::Assignment(value_assign) = value_node else {
        return None;
    };
    if value_assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &value_assign.target else {
        return None;
    };
    let (index, end) = parse_simple_index_less_than(&while_stmt.condition)?;
    let Node::Assignment(increment_assign) = increment_node else {
        return None;
    };
    if increment_assign.op != AssignOp::Assign
        || !matches!(&increment_assign.target, Expr::Identifier(name) if name == &index)
    {
        return None;
    }
    if !is_increment_by_one(&increment_assign.value, &index) {
        return None;
    }

    let mut steps = Vec::new();
    let substituted;
    let target_expr = match local_val {
        Some(let_stmt) => {
            let name = inline_block_local_val_name(let_stmt)?;
            if name == *target || name == index {
                return None;
            }
            let mut uses = 0usize;
            substituted =
                substitute_inline_int_local(&value_assign.value, &name, let_stmt.value.as_ref()?, &mut uses)?;
            // An initializer that is never read is never evaluated once spliced,
            // so a trapping one (`val y = i % 0`) would silently stop trapping.
            // Decline: the generic path evaluates it exactly once per iteration.
            if uses == 0 {
                return None;
            }
            &substituted
        }
        None => &value_assign.value,
    };
    emit_inline_int_expr(target_expr, None, &index, env, functions, 0, &mut steps)?;
    Some(InlineIntExprLoop {
        target: target.clone(),
        index,
        end,
        steps,
    })
}

fn try_exec_inline_int_expr_while_loop(
    while_stmt: &WhileStmt,
    env: &mut Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
) -> Result<Option<Control>, CompileError> {
    if while_stmt.is_suspend
        || while_stmt.let_pattern.is_some()
        || while_stmt.label.is_some()
        || !while_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_inline_int_expr_loop(while_stmt, env, functions) else {
        return Ok(None);
    };
    if loop_shape.target == loop_shape.index
        || inline_operand_is_env_var(&loop_shape.end, &loop_shape.target)
        || inline_operand_len_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || inline_operand_dict_receiver_conflicts(&loop_shape.end, &loop_shape.target, &loop_shape.index)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.target))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.index))
    {
        return Ok(None);
    }
    for step in &loop_shape.steps {
        if let InlineIntStep::Push(operand) = step {
            if inline_operand_len_receiver_conflicts(operand, &loop_shape.target, &loop_shape.index)
                || inline_operand_dict_receiver_conflicts(operand, &loop_shape.target, &loop_shape.index)
            {
                return Ok(None);
            }
        }
    }
    let Some(needed_depth) = inline_int_steps_max_depth(&loop_shape.steps) else {
        return Ok(None);
    };
    if needed_depth > INLINE_INT_STACK_MAX {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let mut index = match fast_path_get(env, &loop_shape.index) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let end = match eval_stable_inline_operand(&loop_shape.end, env, target, index) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let mut steps = Vec::with_capacity(loop_shape.steps.len());
    for step in loop_shape.steps {
        match step {
            InlineIntStep::Push(operand) => {
                match lower_stable_inline_operand(operand, env, &loop_shape.target, &loop_shape.index) {
                    Ok(lowered) => steps.push(InlineIntStep::Push(lowered)),
                    Err(_) => return Ok(None),
                }
            }
            InlineIntStep::Apply(op) => steps.push(InlineIntStep::Apply(op)),
        }
    }

    let mut stack = [0i64; INLINE_INT_STACK_MAX];
    let mut iterations = 0u64;
    while index < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        target = match eval_inline_int_steps(&steps, &mut stack, target, index) {
            Ok(v) => v,
            Err(e) => {
                fast_path_store(env, loop_shape.target, Value::Int(target));
                fast_path_store(env, loop_shape.index, Value::Int(index));
                return Err(e);
            }
        };
        index = index.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    crate::perf_counters::bump(&crate::perf_counters::WHILE_INLINE_INT_ITERS, iterations);
    fast_path_store(env, loop_shape.target, Value::Int(target));
    fast_path_store(env, loop_shape.index, Value::Int(index));
    Ok(Some(Control::Next))
}

fn parse_simple_index_less_than(expr: &Expr) -> Option<(String, InlineIntOperand)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    if *op != BinOp::Lt {
        return None;
    }
    let Expr::Identifier(index) = left.as_ref() else {
        return None;
    };
    Some((index.clone(), parse_inline_call_arg(right)?))
}

fn parse_index_branch_condition(expr: &Expr, index: &str) -> Option<DirectIntBranchPredicate> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let match_when_equal = match op {
        BinOp::Eq => true,
        BinOp::NotEq => false,
        _ => return None,
    };
    if matches!(left.as_ref(), Expr::Identifier(name) if name == index) {
        Some(DirectIntBranchPredicate::IndexEquals {
            needle: parse_static_int(right)?,
            match_when_equal,
        })
    } else if matches!(right.as_ref(), Expr::Identifier(name) if name == index) {
        Some(DirectIntBranchPredicate::IndexEquals {
            needle: parse_static_int(left)?,
            match_when_equal,
        })
    } else if let Some((divisor, remainder)) = parse_index_modulo_static_equality(left, right, index) {
        Some(DirectIntBranchPredicate::IndexModuloEquals {
            divisor,
            remainder,
            match_when_equal,
        })
    } else if let Some((divisor, remainder)) = parse_index_modulo_static_equality(right, left, index) {
        Some(DirectIntBranchPredicate::IndexModuloEquals {
            divisor,
            remainder,
            match_when_equal,
        })
    } else if let Some((mask, expected)) = parse_index_bitand_static_equality(left, right, index) {
        Some(DirectIntBranchPredicate::IndexBitAndEquals {
            mask,
            expected,
            match_when_equal,
        })
    } else if let Some((mask, expected)) = parse_index_bitand_static_equality(right, left, index) {
        Some(DirectIntBranchPredicate::IndexBitAndEquals {
            mask,
            expected,
            match_when_equal,
        })
    } else {
        None
    }
}

fn parse_index_modulo_static_equality(mod_expr: &Expr, expected_expr: &Expr, index: &str) -> Option<(i64, i64)> {
    let Expr::Binary { op, left, right } = mod_expr else {
        return None;
    };
    if *op != BinOp::Mod || !matches!(left.as_ref(), Expr::Identifier(name) if name == index) {
        return None;
    }
    let divisor = parse_static_int(right)?;
    if divisor == 0 {
        return None;
    }
    let remainder = parse_static_int(expected_expr)?;
    Some((divisor, remainder))
}

fn parse_index_bitand_static_equality(bitand_expr: &Expr, expected_expr: &Expr, index: &str) -> Option<(i64, i64)> {
    let Expr::Binary { op, left, right } = bitand_expr else {
        return None;
    };
    if *op != BinOp::BitAnd {
        return None;
    }
    let mask = if matches!(left.as_ref(), Expr::Identifier(name) if name == index) {
        parse_static_int(right)?
    } else if matches!(right.as_ref(), Expr::Identifier(name) if name == index) {
        parse_static_int(left)?
    } else {
        return None;
    };
    let expected = parse_static_int(expected_expr)?;
    Some((mask, expected))
}

fn eval_direct_int_branch_predicate(predicate: &DirectIntBranchPredicate, index: i64) -> bool {
    match predicate {
        DirectIntBranchPredicate::IndexEquals {
            needle,
            match_when_equal,
        } => (index == *needle) == *match_when_equal,
        DirectIntBranchPredicate::IndexModuloEquals {
            divisor,
            remainder,
            match_when_equal,
        } => (index % *divisor == *remainder) == *match_when_equal,
        DirectIntBranchPredicate::IndexBitAndEquals {
            mask,
            expected,
            match_when_equal,
        } => (index & *mask == *expected) == *match_when_equal,
    }
}

// Shape fast paths read and write loop variables through `env`, but a NON-local
// name may be a module global whose live value is in MODULE_GLOBALS (or its
// owner store), which the identifier read treats as authoritative
// (interpreter/expr/literals.rs). At module top level every `var` is such a
// name, so an env-only write-back was invisible to the next read and a stale
// env copy fed the loop:
// doc/08_tracking/bug/interp_toplevel_loop_fast_path_global_writeback_2026-10-19.md.
// Locals short-circuit on `is_local`, so function-local loops run unchanged.

/// `env.get(name)`, or `None` (decline the fast path) when `name` is a
/// non-local global whose live value the identifier read would resolve to
/// something other than the `env` copy.
fn fast_path_get<'a>(env: &'a Env, name: &str) -> Option<&'a Value> {
    let value = env.get(name)?;
    if env.is_local(name) {
        return Some(value);
    }
    // Mirrors the non-local branch of the Identifier read in literals.rs.
    if env.is_refreshed_global(name) {
        if let Some((owner, source)) = env.global_binding(name) {
            if let Some(live) = crate::interpreter::owned_global(&owner, &source) {
                return (live == *value).then_some(value);
            }
        }
    }
    if let Some(live) = env.live_owned_global(name) {
        let current = env.has_overlay_entry(name) || live.map_or(true, |live| live == *value);
        return current.then_some(value);
    }
    let current =
        crate::interpreter::MODULE_GLOBALS.with(|cell| cell.borrow().get(name).map_or(true, |live| live == value));
    current.then_some(value)
}

/// Write a fast path's loop result back the way the generic identifier
/// assignment does (interpreter/node_exec.rs): `env`, plus MODULE_GLOBALS when
/// the non-local name lives there.
fn fast_path_store(env: &mut Env, name: String, value: Value) {
    crate::interpreter::sync_module_global_write(env, &name, &value);
    env.insert(name, value);
}

fn inline_operand_is_env_var(operand: &InlineIntOperand, expected: &str) -> bool {
    matches!(operand, InlineIntOperand::EnvVar(name) if name == expected)
}

fn inline_operand_len_receiver_conflicts(operand: &InlineIntOperand, target: &str, index: &str) -> bool {
    matches!(operand, InlineIntOperand::LenOf(name) if name == target || name == index)
}

fn inline_operand_dict_receiver_conflicts(operand: &InlineIntOperand, target: &str, index: &str) -> bool {
    matches!(operand, InlineIntOperand::DictValue { dict, .. } if dict == target || dict == index)
}

fn parse_inline_call_arg(expr: &Expr) -> Option<InlineIntOperand> {
    match expr {
        Expr::Identifier(name) => Some(InlineIntOperand::EnvVar(name.clone())),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(InlineIntOperand::Const(*value)),
        Expr::Index { receiver, index } => {
            let Expr::Identifier(dict) = receiver.as_ref() else {
                return None;
            };
            let key = parse_static_string_key(index)?;
            Some(InlineIntOperand::DictValue {
                dict: dict.clone(),
                key,
            })
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            generic_args,
        } if (method == "len" || method == "length") && args.is_empty() && generic_args.is_empty() => {
            let Expr::Identifier(name) = receiver.as_ref() else {
                return None;
            };
            Some(InlineIntOperand::LenOf(name.clone()))
        }
        _ => None,
    }
}

fn parse_direct_int_body_operand(expr: &Expr, index: &str) -> Option<InlineIntOperand> {
    if let Some(operand) = parse_inline_call_arg(expr) {
        return Some(operand);
    }
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    match op {
        BinOp::Add if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexPlus {
                delta: parse_static_int(right)?,
            })
        }
        BinOp::Add if matches!(right.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexPlus {
                delta: parse_static_int(left)?,
            })
        }
        BinOp::Sub if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexMinus {
                delta: parse_static_int(right)?,
            })
        }
        BinOp::Mod if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            let divisor = parse_static_int(right)?;
            if divisor == 0 {
                return None;
            }
            Some(InlineIntOperand::IndexModulo { divisor })
        }
        BinOp::Mul if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexTimes {
                factor: parse_static_int(right)?,
            })
        }
        BinOp::Mul if matches!(right.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexTimes {
                factor: parse_static_int(left)?,
            })
        }
        BinOp::BitAnd if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexBitAnd {
                mask: parse_static_int(right)?,
            })
        }
        BinOp::BitAnd if matches!(right.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexBitAnd {
                mask: parse_static_int(left)?,
            })
        }
        BinOp::BitOr if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexBitOr {
                mask: parse_static_int(right)?,
            })
        }
        BinOp::BitOr if matches!(right.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexBitOr {
                mask: parse_static_int(left)?,
            })
        }
        BinOp::BitXor if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexBitXor {
                mask: parse_static_int(right)?,
            })
        }
        BinOp::BitXor if matches!(right.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexBitXor {
                mask: parse_static_int(left)?,
            })
        }
        BinOp::ShiftLeft if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexShiftLeft {
                bits: parse_static_shift(right)?,
            })
        }
        BinOp::ShiftRight if matches!(left.as_ref(), Expr::Identifier(name) if name == index) => {
            Some(InlineIntOperand::IndexShiftRight {
                bits: parse_static_shift(right)?,
            })
        }
        _ => None,
    }
}

fn parse_static_shift(expr: &Expr) -> Option<u32> {
    let bits = parse_static_int(expr)?;
    if (0..64).contains(&bits) {
        Some(bits as u32)
    } else {
        None
    }
}

fn parse_static_string_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::String(key) | Expr::TypedString(key, _) => Some(key.clone()),
        Expr::FString { parts, .. } => {
            let mut key = String::new();
            for part in parts {
                match part {
                    simple_parser::ast::FStringPart::Literal(value) => key.push_str(value),
                    simple_parser::ast::FStringPart::Expr(_) | simple_parser::ast::FStringPart::DebugExpr(_) => {
                        return None
                    }
                }
            }
            Some(key)
        }
        _ => None,
    }
}

fn substitute_inline_operand(
    expr: &Expr,
    params: &[&str; 2],
    call_args: &[InlineIntOperand; 2],
) -> Option<InlineIntOperand> {
    match expr {
        Expr::Identifier(name) if name == params[0] => Some(call_args[0].clone()),
        Expr::Identifier(name) if name == params[1] => Some(call_args[1].clone()),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(InlineIntOperand::Const(*value)),
        _ => None,
    }
}

fn substitute_one_arg_inline_operand(
    expr: &Expr,
    param: &str,
    call_arg: &InlineIntOperand,
) -> Option<InlineIntOperand> {
    match expr {
        Expr::Identifier(name) if name == param => Some(call_arg.clone()),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(InlineIntOperand::Const(*value)),
        _ => None,
    }
}

fn is_increment_by_one(expr: &Expr, name: &str) -> bool {
    let Expr::Binary { op, left, right } = expr else {
        return false;
    };
    if *op != BinOp::Add {
        return false;
    }
    (matches!(left.as_ref(), Expr::Identifier(n) if n == name) && is_int_const(right, 1))
        || (matches!(right.as_ref(), Expr::Identifier(n) if n == name) && is_int_const(left, 1))
}

fn is_int_const(expr: &Expr, expected: i64) -> bool {
    match expr {
        Expr::Integer(value) | Expr::TypedInteger(value, _) => *value == expected,
        _ => false,
    }
}

fn lower_stable_inline_operand(
    operand: InlineIntOperand,
    env: &Env,
    target: &str,
    index: &str,
) -> Result<InlineIntOperand, CompileError> {
    match operand {
        InlineIntOperand::EnvVar(name) if name == target => Ok(InlineIntOperand::Target),
        InlineIntOperand::EnvVar(name) if name == index => Ok(InlineIntOperand::Index),
        InlineIntOperand::IndexPlus { delta } => Ok(InlineIntOperand::IndexPlus { delta }),
        InlineIntOperand::IndexMinus { delta } => Ok(InlineIntOperand::IndexMinus { delta }),
        InlineIntOperand::EnvVar(name) => match fast_path_get(env, &name) {
            Some(Value::Int(value)) => Ok(InlineIntOperand::Const(*value)),
            _ => Err(CompileError::runtime(format!(
                "integer helper loop captured non-integer `{name}`"
            ))),
        },
        InlineIntOperand::LenOf(name) => match fast_path_get(env, &name) {
            Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => {
                Ok(InlineIntOperand::Const(values.len() as i64))
            }
            Some(Value::FixedSizeArray { size, .. }) => Ok(InlineIntOperand::Const(*size as i64)),
            Some(Value::Str(value)) => Ok(InlineIntOperand::Const(value.chars().count() as i64)),
            Some(Value::Tuple(values)) => Ok(InlineIntOperand::Const(values.len() as i64)),
            _ => Err(CompileError::runtime(format!(
                "integer loop len receiver `{name}` does not have a stable length"
            ))),
        },
        InlineIntOperand::IndexModulo { divisor } => Ok(InlineIntOperand::IndexModulo { divisor }),
        InlineIntOperand::IndexTimes { factor } => Ok(InlineIntOperand::IndexTimes { factor }),
        InlineIntOperand::IndexBitAnd { mask } => Ok(InlineIntOperand::IndexBitAnd { mask }),
        InlineIntOperand::IndexBitOr { mask } => Ok(InlineIntOperand::IndexBitOr { mask }),
        InlineIntOperand::IndexBitXor { mask } => Ok(InlineIntOperand::IndexBitXor { mask }),
        InlineIntOperand::IndexShiftLeft { bits } => Ok(InlineIntOperand::IndexShiftLeft { bits }),
        InlineIntOperand::IndexShiftRight { bits } => Ok(InlineIntOperand::IndexShiftRight { bits }),
        InlineIntOperand::DictValue { dict, key } => match fast_path_get(env, &dict) {
            Some(Value::Dict(values)) | Some(Value::FrozenDict(values)) => match values.get(&key) {
                Some(Value::Int(value)) => Ok(InlineIntOperand::Const(*value)),
                _ => Err(CompileError::runtime(format!(
                    "integer loop dict lookup `{dict}[{key}]` is not an integer"
                ))),
            },
            _ => Err(CompileError::runtime(format!(
                "integer loop dict receiver `{dict}` is not a dict"
            ))),
        },
        other => Ok(other),
    }
}

fn eval_stable_inline_operand(
    operand: &InlineIntOperand,
    env: &Env,
    target: i64,
    index: i64,
) -> Result<i64, CompileError> {
    match operand {
        InlineIntOperand::Target => Ok(target),
        InlineIntOperand::Index => Ok(index),
        InlineIntOperand::IndexPlus { delta } => Ok(index.wrapping_add(*delta)),
        InlineIntOperand::IndexMinus { delta } => Ok(index.wrapping_sub(*delta)),
        InlineIntOperand::IndexModulo { divisor } => Ok(index % *divisor),
        InlineIntOperand::IndexTimes { factor } => Ok(index.wrapping_mul(*factor)),
        InlineIntOperand::IndexBitAnd { mask } => Ok(index & *mask),
        InlineIntOperand::IndexBitOr { mask } => Ok(index | *mask),
        InlineIntOperand::IndexBitXor { mask } => Ok(index ^ *mask),
        InlineIntOperand::IndexShiftLeft { bits } => Ok(index << *bits),
        InlineIntOperand::IndexShiftRight { bits } => Ok(index >> *bits),
        InlineIntOperand::Const(value) => Ok(*value),
        InlineIntOperand::EnvVar(name) => match fast_path_get(env, name) {
            Some(Value::Int(value)) => Ok(*value),
            _ => Err(CompileError::runtime(format!(
                "integer helper loop bound `{name}` is not an integer"
            ))),
        },
        InlineIntOperand::LenOf(name) => match fast_path_get(env, name) {
            Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => Ok(values.len() as i64),
            Some(Value::FixedSizeArray { size, .. }) => Ok(*size as i64),
            Some(Value::Str(value)) => Ok(value.chars().count() as i64),
            Some(Value::Tuple(values)) => Ok(values.len() as i64),
            _ => Err(CompileError::runtime(format!(
                "integer loop len receiver `{name}` does not have a stable length"
            ))),
        },
        InlineIntOperand::DictValue { dict, key } => match fast_path_get(env, dict) {
            Some(Value::Dict(values)) | Some(Value::FrozenDict(values)) => match values.get(key) {
                Some(Value::Int(value)) => Ok(*value),
                _ => Err(CompileError::runtime(format!(
                    "integer loop dict lookup `{dict}[{key}]` is not an integer"
                ))),
            },
            _ => Err(CompileError::runtime(format!(
                "integer loop dict receiver `{dict}` is not a dict"
            ))),
        },
    }
}

fn eval_inline_operand(operand: &InlineIntOperand, target: i64, index: i64) -> i64 {
    match operand {
        InlineIntOperand::Target => target,
        InlineIntOperand::Index => index,
        InlineIntOperand::IndexPlus { delta } => index.wrapping_add(*delta),
        InlineIntOperand::IndexMinus { delta } => index.wrapping_sub(*delta),
        InlineIntOperand::IndexModulo { divisor } => index % *divisor,
        InlineIntOperand::IndexTimes { factor } => index.wrapping_mul(*factor),
        InlineIntOperand::IndexBitAnd { mask } => index & *mask,
        InlineIntOperand::IndexBitOr { mask } => index | *mask,
        InlineIntOperand::IndexBitXor { mask } => index ^ *mask,
        InlineIntOperand::IndexShiftLeft { bits } => index << *bits,
        InlineIntOperand::IndexShiftRight { bits } => index >> *bits,
        InlineIntOperand::Const(value) => *value,
        InlineIntOperand::EnvVar(_) | InlineIntOperand::LenOf(_) | InlineIntOperand::DictValue { .. } => {
            unreachable!("stable integer operand was not lowered")
        }
    }
}

/// Result of analyzing a while-loop condition for loop-invariant `.len()` hoisting.
struct HoistedLenLoop<'a> {
    /// The precomputed cached length (evaluated once before loop entry).
    cached_len: i64,
    /// The non-cached side of the comparison (still evaluated each iteration).
    other_expr: &'a Expr,
    /// True if the cached value was on the right-hand side of the original Binary.
    cached_on_right: bool,
    /// Which comparison operator was used.
    op: HoistOp,
}

#[derive(Clone, Copy)]
enum HoistOp {
    Lt,
    LtEq,
    Gt,
    GtEq,
    Eq,
    NotEq,
}

/// Try to detect and precompute a loop-invariant `.len()`/`.size()`/`.count()`
/// call in the condition of a while loop.
///
/// Safe to fire ONLY if:
/// - The condition is a `Binary { op: comparison, left, right }`.
/// - Exactly one side is a `MethodCall` on a bare `Identifier(name)` receiver,
///   with method name in {len, size, count}, zero args, zero generic args.
/// - The body contains NO assignments to `name`, no mutating method calls on
///   `name` (push/pop/append/insert/remove/clear/extend/sort/reverse), no index
///   assignments to `name[_]`, and no general function calls (which could
///   mutate via aliasing — conservative bail-out).
///
/// Returns `Some(HoistedLenLoop)` with the precomputed length on success,
/// `None` to fall back to the slow path.
fn try_hoist_loop_invariant_len<'a>(
    condition: &'a Expr,
    body: &simple_parser::ast::Block,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<HoistedLenLoop<'a>>, CompileError> {
    use simple_parser::ast::BinOp;

    // Condition must be a binary comparison.
    let (op, left, right) = match condition {
        Expr::Binary { op, left, right } => (*op, left.as_ref(), right.as_ref()),
        _ => return Ok(None),
    };
    let hop = match op {
        BinOp::Lt => HoistOp::Lt,
        BinOp::LtEq => HoistOp::LtEq,
        BinOp::Gt => HoistOp::Gt,
        BinOp::GtEq => HoistOp::GtEq,
        BinOp::Eq => HoistOp::Eq,
        BinOp::NotEq => HoistOp::NotEq,
        _ => return Ok(None),
    };

    // Check if either side is a hoistable method call and capture the receiver name.
    fn as_hoistable_len_call(e: &Expr) -> Option<&str> {
        if let Expr::MethodCall {
            receiver,
            method,
            args,
            generic_args,
        } = e
        {
            if !args.is_empty() || !generic_args.is_empty() {
                return None;
            }
            if method != "len" && method != "size" && method != "count" {
                return None;
            }
            if let Expr::Identifier(name) = receiver.as_ref() {
                return Some(name.as_str());
            }
        }
        None
    }

    let (recv_name, other_expr, cached_on_right) = if let Some(name) = as_hoistable_len_call(right) {
        (name, left, true)
    } else if let Some(name) = as_hoistable_len_call(left) {
        (name, right, false)
    } else {
        return Ok(None);
    };

    // Conservative body scan: bail on any mutation of `recv_name` or any function call.
    if body_may_mutate_var(&body.statements, recv_name) {
        return Ok(None);
    }

    // Evaluate the `.len()` once. Re-use evaluate_expr on a fresh synthetic call by
    // evaluating the receiver identifier and extracting length directly. We avoid
    // re-calling evaluate_expr on the MethodCall to keep the cost minimal.
    let recv_val = match fast_path_get(env, recv_name) {
        Some(v) => v.clone(),
        None => return Ok(None),
    };
    let cached_len: i64 = match &recv_val {
        Value::Array(a) => a.len() as i64,
        Value::FrozenArray(a) => a.len() as i64,
        Value::FixedSizeArray { data, .. } => data.len() as i64,
        Value::Str(s) => s.chars().count() as i64,
        Value::Tuple(t) => t.len() as i64,
        _ => return Ok(None), // dict/other — bail; user might mean something custom
    };

    Ok(Some(HoistedLenLoop {
        cached_len,
        other_expr,
        cached_on_right,
        op: hop,
    }))
}

/// Returns true if any statement in `stmts` (recursively) may mutate the variable
/// named `var` or could call a function (worst-case aliasing).
///
/// Conservative: err on the side of returning `true` (= no hoisting).
fn body_may_mutate_var(stmts: &[simple_parser::ast::Node], var: &str) -> bool {
    use simple_parser::ast::Node;
    for s in stmts {
        if node_may_mutate_var(s, var) {
            return true;
        }
    }
    false
}

fn node_may_mutate_var(node: &simple_parser::ast::Node, var: &str) -> bool {
    use simple_parser::ast::{AssignOp, Node};
    match node {
        Node::Let(l) => {
            // Conservative: if the `let` binds a pattern that shadows `var`, treat as mutation.
            if pattern_binds_var(&l.pattern, var) {
                return true;
            }
            if let Some(v) = &l.value {
                if expr_may_mutate_var(v, var) {
                    return true;
                }
            }
            false
        }
        Node::Assignment(a) => {
            // Any assignment whose target is `var` (or `var[...]`, or a field/index of `var`)
            // or uses any AugAssign form on `var` is a mutation.
            if assign_target_touches_var(&a.target, var) {
                return true;
            }
            // += / -= etc. to anything involving var (e.g. `var += [x]`) also mutates.
            if !matches!(a.op, AssignOp::Assign) && assign_target_touches_var(&a.target, var) {
                return true;
            }
            if expr_may_mutate_var(&a.value, var) {
                return true;
            }
            false
        }
        Node::Expression(e) => expr_may_mutate_var(e, var),
        Node::Return(r) => {
            if let Some(v) = &r.value {
                expr_may_mutate_var(v, var)
            } else {
                false
            }
        }
        Node::If(iff) => {
            if expr_may_mutate_var(&iff.condition, var) {
                return true;
            }
            if body_may_mutate_var(&iff.then_block.statements, var) {
                return true;
            }
            for (_pat, cond, blk) in &iff.elif_branches {
                if expr_may_mutate_var(cond, var) {
                    return true;
                }
                if body_may_mutate_var(&blk.statements, var) {
                    return true;
                }
            }
            if let Some(eb) = &iff.else_block {
                if body_may_mutate_var(&eb.statements, var) {
                    return true;
                }
            }
            false
        }
        Node::While(w) => {
            if expr_may_mutate_var(&w.condition, var) {
                return true;
            }
            body_may_mutate_var(&w.body.statements, var)
        }
        Node::For(f) => {
            if expr_may_mutate_var(&f.iterable, var) {
                return true;
            }
            body_may_mutate_var(&f.body.statements, var)
        }
        Node::Loop(l) => body_may_mutate_var(&l.body.statements, var),
        Node::Match(m) => {
            if expr_may_mutate_var(&m.subject, var) {
                return true;
            }
            for arm in &m.arms {
                if let Some(g) = &arm.guard {
                    if expr_may_mutate_var(g, var) {
                        return true;
                    }
                }
                if body_may_mutate_var(&arm.body.statements, var) {
                    return true;
                }
            }
            false
        }
        // Anything else (Defer, complex constructs, break/continue/pass): assume unsafe.
        Node::Break(_) | Node::Continue(_) | Node::Pass(_) => false,
        _ => true,
    }
}

fn pattern_binds_var(pat: &simple_parser::ast::Pattern, var: &str) -> bool {
    use simple_parser::ast::Pattern;
    match pat {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => n == var,
        Pattern::Tuple(ps) | Pattern::Array(ps) | Pattern::Or(ps) => ps.iter().any(|p| pattern_binds_var(p, var)),
        Pattern::Struct { fields, .. } => fields.iter().any(|(_, p)| pattern_binds_var(p, var)),
        Pattern::Enum { payload: Some(ps), .. } => ps.iter().any(|p| pattern_binds_var(p, var)),
        Pattern::Typed { pattern, .. } => pattern_binds_var(pattern, var),
        _ => false,
    }
}

fn assign_target_touches_var(target: &Expr, var: &str) -> bool {
    match target {
        Expr::Identifier(n) => n == var,
        Expr::Index { receiver, .. } => assign_target_touches_var(receiver, var),
        Expr::FieldAccess { receiver, .. } => assign_target_touches_var(receiver, var),
        Expr::TupleIndex { receiver, .. } => assign_target_touches_var(receiver, var),
        _ => false,
    }
}

/// Returns true if `e` contains:
/// - any `Call { ... }` (function call — worst-case, could mutate via captured refs)
/// - any `MethodCall` on `var` with a mutating method name
/// - any `MethodCall` on anything else (conservative: could invoke user code)
/// - any reference to `var` as the receiver of a mutating op
///
/// For read-only patterns like `arr[j]` and `arr.len()` in the RHS of `sum + arr[j]`,
/// this returns false.
fn expr_may_mutate_var(e: &Expr, var: &str) -> bool {
    match e {
        // Plain reads.
        Expr::Integer(_)
        | Expr::Float(_)
        | Expr::TypedInteger(_, _)
        | Expr::TypedFloat(_, _)
        | Expr::String(_)
        | Expr::TypedString(_, _)
        | Expr::Bool(_)
        | Expr::Nil
        | Expr::Symbol(_)
        | Expr::Atom(_)
        | Expr::Identifier(_)
        | Expr::Path(_)
        | Expr::ContractResult => false,

        Expr::Binary { left, right, .. } => expr_may_mutate_var(left, var) || expr_may_mutate_var(right, var),
        Expr::Unary { operand, .. } => expr_may_mutate_var(operand, var),

        Expr::Index { receiver, index } => expr_may_mutate_var(receiver, var) || expr_may_mutate_var(index, var),
        Expr::FieldAccess { receiver, .. } => expr_may_mutate_var(receiver, var),
        Expr::TupleIndex { receiver, .. } => expr_may_mutate_var(receiver, var),

        // Any function call: conservative bail-out.
        Expr::Call { .. } => true,
        Expr::KernelLaunch { .. } => true,
        Expr::MacroInvocation { .. } => true,

        // Method calls: only allow-list read-only methods on our tracked var;
        // any other method call is assumed unsafe.
        Expr::MethodCall {
            receiver, method, args, ..
        } => {
            // Read-only methods on the tracked var that we know cannot mutate it.
            const RO: &[&str] = &["len", "size", "count", "is_empty"];
            let receiver_is_var_ident = matches!(receiver.as_ref(), Expr::Identifier(n) if n == var);
            if receiver_is_var_ident && RO.contains(&method.as_str()) && args.is_empty() {
                return false;
            }
            // Anything else: assume it might mutate or run arbitrary code.
            true
        }
        Expr::OptionalMethodCall { .. } => true,

        Expr::Array(items) | Expr::Tuple(items) | Expr::VecLiteral(items) => {
            items.iter().any(|x| expr_may_mutate_var(x, var))
        }
        Expr::ArrayRepeat { value, count } => expr_may_mutate_var(value, var) || expr_may_mutate_var(count, var),
        Expr::GenericInst { expr, .. } => expr_may_mutate_var(expr, var),
        Expr::Dict(pairs) => pairs
            .iter()
            .any(|(k, v)| expr_may_mutate_var(k, var) || expr_may_mutate_var(v, var)),

        Expr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            expr_may_mutate_var(condition, var)
                || expr_may_mutate_var(then_branch, var)
                || else_branch.as_ref().is_some_and(|e| expr_may_mutate_var(e, var))
        }

        Expr::Cast { expr, .. } => expr_may_mutate_var(expr, var),
        Expr::Range { start, end, .. } => {
            start.as_ref().is_some_and(|e| expr_may_mutate_var(e, var))
                || end.as_ref().is_some_and(|e| expr_may_mutate_var(e, var))
        }

        // Anything exotic: bail.
        _ => true,
    }
}

pub(super) fn exec_loop(
    loop_stmt: &simple_parser::ast::LoopStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    loop {
        check_interrupt!();
        check_execution_limit!();
        check_timeout!();
        let ctrl = exec_block(&loop_stmt.body, env, functions, classes, enums, impl_methods)?;
        if let Some(result) = handle_loop_control_labeled(ctrl, &loop_stmt.label) {
            return result;
        }
    }
}

pub(super) fn exec_context(
    ctx_stmt: &ContextStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    // BDD_INDENT, BDD_LAZY_VALUES, BDD_CONTEXT_DEFS are defined in interpreter_call.rs
    // which is also include!d into interpreter.rs, so they're in scope directly

    let context_obj = evaluate_expr(&ctx_stmt.context, env, functions, classes, enums, impl_methods)?;

    // Check if this is a BDD-style context (string or symbol description)
    match &context_obj {
        Value::Str(_) | Value::Symbol(_) => {
            let name = match &context_obj {
                Value::Str(name) => name.as_str(),
                Value::Symbol(name) => name.as_str(),
                _ => unreachable!(),
            };
            // BDD-style context: context "description": block
            let name_str = if matches!(context_obj, Value::Symbol(_)) {
                format!("with {}", name)
            } else {
                name.to_string()
            };

            // Check if this is a symbol referencing a context_def
            let ctx_def_blocks = if matches!(context_obj, Value::Symbol(_)) {
                BDD_CONTEXT_DEFS.with(|cell: &RefCell<HashMap<String, Vec<Value>>>| cell.borrow().get(name).cloned())
            } else {
                None
            };

            // Get current indent level
            let indent = BDD_INDENT.with(|cell: &RefCell<usize>| *cell.borrow());
            let indent_str = "  ".repeat(indent);

            // Print context name
            println!("{}{}", indent_str, name_str);

            // Increase indent for nested blocks
            BDD_INDENT.with(|cell: &RefCell<usize>| *cell.borrow_mut() += 1);

            // Open this group's `after_all` scope; drained below when the
            // group's body ends. See the same push/drain pair in
            // interpreter_call/bdd.rs and interpreter_call/block_execution.rs.
            BDD_AFTER_ALL.with(|cell: &RefCell<Vec<Vec<Value>>>| cell.borrow_mut().push(vec![]));

            // If this is a context_def reference, execute its givens first
            if let Some(ctx_blocks) = ctx_def_blocks {
                for ctx_block in ctx_blocks {
                    exec_block_value(ctx_block, env, functions, classes, enums, impl_methods)?;
                }
            }

            // Execute the block
            let result = exec_block(&ctx_stmt.body, env, functions, classes, enums, impl_methods);

            // Drain this group's `after_all` hooks in registration order now
            // that its body -- and therefore every example in it, which this
            // runner executes eagerly -- has finished. A hook error only
            // surfaces when the body itself succeeded, so it cannot mask a
            // real example failure.
            let after_all_hooks =
                BDD_AFTER_ALL.with(|cell: &RefCell<Vec<Vec<Value>>>| cell.borrow_mut().pop().unwrap_or_default());
            let mut hook_err = None;
            for hook in after_all_hooks {
                if let Err(e) = exec_block_value(hook, env, functions, classes, enums, impl_methods) {
                    if hook_err.is_none() {
                        hook_err = Some(e);
                    }
                }
            }
            let result = match (result, hook_err) {
                (Ok(v), None) => Ok(v),
                (Ok(_), Some(e)) => Err(e),
                (other, _) => other,
            };

            // Clear lazy values after context exits
            BDD_LAZY_VALUES.with(|cell: &RefCell<HashMap<String, (Value, Option<Value>)>>| cell.borrow_mut().clear());

            // Restore indent
            BDD_INDENT.with(|cell: &RefCell<usize>| *cell.borrow_mut() -= 1);

            result
        }
        _ => {
            // Non-BDD context: set context object and execute block
            // Extract variable name if context is an identifier (for mutation persistence)
            let var_name = if let Expr::Identifier(name) = &ctx_stmt.context {
                Some(name.clone())
            } else {
                None
            };

            let prev_context = CONTEXT_OBJECT.with(|cell| cell.borrow().clone());
            let prev_var_name = CONTEXT_VAR_NAME.with(|cell| cell.borrow().clone());

            CONTEXT_OBJECT.with(|cell| *cell.borrow_mut() = Some(context_obj));
            CONTEXT_VAR_NAME.with(|cell| *cell.borrow_mut() = var_name.clone());

            let result = exec_block(&ctx_stmt.body, env, functions, classes, enums, impl_methods);

            // After block execution, persist any mutations to the original variable
            if let Some(name) = &var_name {
                if let Some(updated_obj) = CONTEXT_OBJECT.with(|cell| cell.borrow().clone()) {
                    env.insert(name.clone(), updated_obj);
                }
            }

            CONTEXT_OBJECT.with(|cell| *cell.borrow_mut() = prev_context);
            CONTEXT_VAR_NAME.with(|cell| *cell.borrow_mut() = prev_var_name);
            result
        }
    }
}

/// Execute a with statement (context manager pattern)
/// with resource as name:
///     body
/// Calls __enter__ before body, __exit__ after (even on error)
pub fn exec_with(
    with_stmt: &WithStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    let resource = evaluate_expr(&with_stmt.resource, env, functions, classes, enums, impl_methods)?;

    // Call __enter__ if it exists
    let enter_result = call_method_if_exists(
        &resource,
        "__enter__",
        &[],
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )?;

    // Bind the result to the name if provided (scoped as a block local so it
    // cleanly shadows any outer binding or unimported module global).
    let prev_binding = if let Some(name) = &with_stmt.name {
        let prev = env.get(name).cloned();
        env.enter_block_local(name.clone());
        env.insert(name.clone(), enter_result.unwrap_or(resource.clone()));
        Some((name.clone(), prev))
    } else {
        None
    };

    // Execute the body
    let result = exec_block(&with_stmt.body, env, functions, classes, enums, impl_methods);

    // Always call cleanup (even if body failed)
    // First try __exit__, then fall back to close() for Resource types.
    // Support both the 1-arg `__exit__(exc)` contract and legacy 3-arg
    // `__exit__(exc_type, exc_val, exc_tb)` definitions by inspecting the
    // resolved method's non-self parameter count (clamped to 0..=3).
    let exit_param_count = {
        let class_name = match &resource {
            Value::Object { class, .. } => Some(class.as_str()),
            Value::ClassInstance(instance) => Some(instance.class()),
            _ => None,
        };
        class_name
            .and_then(|cls| {
                classes
                    .get(cls)
                    .and_then(|def| def.methods.iter().find(|m| m.name == "__exit__"))
                    .or_else(|| {
                        impl_methods
                            .get(cls)
                            .and_then(|ms| ms.iter().find(|m| m.name == "__exit__").map(|m| m.as_ref()))
                    })
            })
            .map(|m| m.params.iter().filter(|p| p.name != "self").count())
            .filter(|&n| n <= 3)
            .unwrap_or(1)
    };
    let exit_args = vec![Value::Nil; exit_param_count];
    let exit_result = call_method_if_exists(
        &resource,
        "__exit__",
        &exit_args,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    );
    if matches!(exit_result, Ok(None)) {
        // No __exit__ method found - try close() for Resource trait compatibility
        let _ = call_method_if_exists(&resource, "close", &[], env, functions, classes, enums, impl_methods);
    }

    // Restore or remove the block-local binding unconditionally — including
    // when the body or `__exit__` returned Err — matching `exec_for` so
    // `enter_block_local` never leaks.
    if let Some((name, prev)) = prev_binding {
        env.exit_block_local(&name);
        if let Some(old) = prev {
            env.insert(name, old);
        } else {
            env.remove(&name);
        }
    }

    exit_result?;
    result
}

/// Helper to execute a method body with self and fields bound
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn exec_method_body(
    method: &FunctionDef,
    receiver: &Value,
    fields: &HashMap<String, Value>,
    args: &[Value],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    publish_and_repoint(env);
    let mut local_env = captured_env_with_live_globals(method, &Env::new());
    for (k, v) in fields {
        local_env.mark_local(k.clone());
        local_env.insert(k.clone(), v.clone());
        // Flag the binding as a field PRE-BIND. Without this the field looks
        // like an ordinary local to `env.contains_key`, so the bare
        // `field = value` guard in `exec_assignment` saw
        // `is_first_assignment == false` and never fired for plain `fn`
        // methods -- the write landed on the doomed local and `self.field`
        // was silently unchanged.
        // doc/08_tracking/bug/implicit_self_field_assignment_still_silent_in_plain_fn_methods_2026-08-31.md
        local_env.mark_field_prebind(k.clone());
    }
    let mut bound = HashMap::from([("self".to_string(), receiver.clone())]);
    for (index, param) in method.params.iter().filter(|p| p.name != "self").enumerate() {
        bound.insert(param.name.clone(), args.get(index).cloned().unwrap_or(Value::Nil));
    }
    env.release_scope();
    let result = execute_function_body(
        method,
        bound,
        &mut local_env,
        functions,
        classes,
        enums,
        impl_methods,
        false,
    );
    local_env.release_scope();
    sync_owned_captured_globals(method, &local_env, env);
    result
}

/// Helper to call a method if it exists on an object
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn call_method_if_exists(
    receiver: &Value,
    method_name: &str,
    args: &[Value],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if let Value::Object { class, fields } = receiver {
        // Check if the class has the method
        if let Some(class_def) = classes.get(class).cloned() {
            if let Some(method) = class_def.methods.iter().find(|m| m.name == method_name).cloned() {
                return Ok(Some(exec_method_body(
                    &method,
                    receiver,
                    fields,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?));
            }
        }
        // Check impl_methods
        if let Some(methods) = impl_methods.get(class) {
            if let Some(method) = methods.iter().find(|m| m.name == method_name) {
                return Ok(Some(exec_method_body(
                    method,
                    receiver,
                    fields,
                    args,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?));
            }
        }
    }
    // Reference-semantics `class` receiver: look the method up the same way
    // and bind `self` to the instance itself (single-key `{"self": value}`
    // convention honoured by `exec_function_with_values_and_self`).
    if let Value::ClassInstance(instance) = receiver {
        let class = instance.class();
        let method = classes
            .get(class)
            .and_then(|class_def| class_def.methods.iter().find(|m| m.name == method_name).cloned())
            .map(Arc::new)
            .or_else(|| {
                impl_methods
                    .get(class)
                    .and_then(|ms| ms.iter().find(|m| m.name == method_name).cloned())
            });
        if let Some(method) = method {
            let mut self_fields = HashMap::new();
            self_fields.insert("self".to_string(), receiver.clone());
            let self_fields = Arc::new(self_fields);
            return Ok(Some(crate::interpreter::interpreter_call::exec_function_with_values_and_self(
                method.as_ref(),
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
                Some((class, &self_fields)),
            )?));
        }
    }
    Ok(None)
}

/// Collect every name a `for` pattern binds, so the loop's bindings can be
/// scoped to the loop.
///
/// Mirrors the shapes `bind_pattern` handles (interpreter_helpers/patterns.rs):
/// the three identifier forms and the two sequence forms, recursively. Any other
/// pattern binds nothing there, so it contributes nothing here.
fn collect_pattern_names(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => {
            out.push(name.clone())
        }
        Pattern::Tuple(patterns) | Pattern::Array(patterns) => {
            for p in patterns {
                collect_pattern_names(p, out);
            }
        }
        _ => {}
    }
}

/// Execute a `for` loop, with the loop variable SCOPED TO THE LOOP.
///
/// The loop binding used to be written straight into the caller's `Env` with no
/// scope push and no restore, so after the loop the binding survived, and if the
/// enclosing scope already had a binding of the same name it was DESTROYED —
/// even an immutable `val`:
///
/// ```text
/// val x = 100
/// for x in [1, 2, 3]: pass
/// print x        # -> 3, not 100
/// ```
///
/// `Env` (`CowEnv`) has no scope stack to push, and `exec_for` also dispatches
/// through eight specialised fast paths before the generic body, each binding
/// into `env` the same way — so a per-path fix would have to be made eight times
/// and would rot on the ninth. Instead this saves the prior value of every name
/// the pattern binds, runs the loop unchanged, and restores afterwards: names
/// that existed are put back to their old value, names that did not are removed.
/// That covers every fast path at once because they all funnel through here.
///
/// The free-variable analyser in interpreter/expr/control.rs already modelled
/// the loop correctly (mark, bind, walk, truncate); this makes the executor
/// mirror that discipline.
///
/// Audited before landing: a sweep of 26,738 deduplicated `for` loops across all
/// owned `.spl` found 16 post-loop reads of a loop variable, of which 8 are in a
/// single interpreter perf spec that deliberately PINS the leak, 1 is a spec that
/// already asserts this fix, and the rest are false positives inside docstrings.
/// Zero reliance in `src/` production code, `examples/`, or `scripts/`.
/// See doc/08_tracking/bug/for_loop_variable_leaks_into_enclosing_scope_2026-08-04.md
pub(super) fn exec_for(
    for_stmt: &simple_parser::ast::ForStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    let mut bound_names = Vec::new();
    collect_pattern_names(&for_stmt.pattern, &mut bound_names);
    // Mark the loop binding BLOCK-LOCAL for the whole loop (same precedent as
    // match-arm bindings, interpreter_control.rs `enter_block_local`). Without
    // this, `env.is_local(name)` is false for the loop variable, so a
    // same-named module global reachable through the frame's scope (e.g. a
    // wildcard-imported `val name = "Alice"`) is treated as an alias of it:
    // the globals write-back after any call in the body
    // (`sync_owned_captured_globals` / `refresh_bound_global`) overwrites the
    // live loop variable with the module global's value, and publishes the
    // loop value into that module global on the way out. See
    // doc/08_tracking/bug/seed_interpreter_module_global_clobbers_function_local_2026-08-21.md
    let saved: Vec<(String, Option<Value>)> = bound_names
        .into_iter()
        .map(|name| {
            let prior = env.get(&name).cloned();
            env.enter_block_local(name.clone());
            (name, prior)
        })
        .collect();

    let result = exec_for_inner(for_stmt, env, functions, classes, enums, impl_methods);

    // Restore unconditionally — including on the error path and on every early
    // `return` a fast path takes. `break`/`continue`/`return` inside the body all
    // come back through here as a `Control` value, so there is no escape route
    // that skips this.
    for (name, prior) in saved {
        env.exit_block_local(&name);
        match prior {
            Some(value) => {
                env.insert(name, value);
            }
            None => {
                env.remove(&name);
            }
        }
    }

    result
}

fn exec_for_inner(
    for_stmt: &simple_parser::ast::ForStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    // Shape-specialised loops run their body natively, bypassing the
    // decision/condition probes inside it; coverage runs take the generic path.
    if !is_coverage_enabled() {
        if let Some(ctrl) = try_exec_enumerated_int_array_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_string_match_count_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_string_count_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_float_array_match_count_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_float_array_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_int_array_match_count_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_int_array_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }

        if let Some(ctrl) = try_exec_int_range_for_loop(for_stmt, env)? {
            return Ok(ctrl);
        }
    }

    let iterable = evaluate_expr(&for_stmt.iterable, env, functions, classes, enums, impl_methods)?;

    // For for~ (is_suspend), await the iterable if it's a Promise
    let iterable = if for_stmt.is_suspend {
        await_value(iterable)?
    } else {
        iterable
    };

    // Use iter_to_vec to handle all iterable types uniformly
    let items = iter_to_vec(&iterable)?;

    for item in items.into_iter() {
        check_interrupt!();
        check_execution_limit!();
        check_timeout!();

        // For for~ (is_suspend), await each item if it's a Promise
        let item = if for_stmt.is_suspend { await_value(item)? } else { item };

        // A comma loop pattern is ALWAYS a tuple destructure, whatever the
        // iterable is -- `for a, b in e:` is `for (a, b) in e:`, and the
        // parser produces one `Pattern::Tuple` for both. There is no
        // enumerate shorthand: enumerate intent is `for i, x in
        // e.enumerate():`, which destructures the (index, item) pairs
        // `.enumerate()` yields, with no second wrap. See
        // doc/08_tracking/bug/
        // seed_for_loop_enumerate_shorthand_diverges_from_pure_simple_2026-09-12.md.
        if !bind_for_pattern(&for_stmt.pattern, item, env) {
            // Pattern didn't match - skip this iteration
            continue;
        }

        let ctrl = exec_block(&for_stmt.body, env, functions, classes, enums, impl_methods)?;
        if let Some(result) = handle_loop_control_labeled(ctrl, &for_stmt.label) {
            return result;
        }
    }
    Ok(Control::Next)
}

#[derive(Clone)]
enum RangeForOperand {
    LoopVar,
    Var(String),
    Const(i64),
}

struct RangeForAssign {
    target: String,
    left: RangeForOperand,
    op: BinOp,
    right: RangeForOperand,
}

struct IntRangeForLoop {
    loop_var: String,
    start: RangeForOperand,
    end: RangeForOperand,
    inclusive: bool,
    assignments: Vec<RangeForAssign>,
}

struct IntArrayForLoop {
    loop_var: String,
    array: String,
    assignment: RangeForAssign,
}

struct IntArrayMatchCountForLoop {
    loop_var: String,
    array: String,
    needle: i64,
    match_when_equal: bool,
    assignment: RangeForAssign,
}

enum EnumeratedIntArrayOperand {
    Target,
    Index,
    Item,
    Const(i64),
}

struct EnumeratedIntArrayAssign {
    target: String,
    left: EnumeratedIntArrayOperand,
    op: BinOp,
    right: EnumeratedIntArrayOperand,
}

struct EnumeratedIntArrayForLoop {
    index_var: String,
    item_var: String,
    array: String,
    assignment: EnumeratedIntArrayAssign,
}

enum FloatForOperand {
    Target,
    LoopVar,
    Const(f64),
}

struct FloatForAssign {
    target: String,
    left: FloatForOperand,
    op: BinOp,
    right: FloatForOperand,
}

struct FloatArrayForLoop {
    loop_var: String,
    array: String,
    assignment: FloatForAssign,
}

struct FloatArrayMatchCountForLoop {
    loop_var: String,
    array: String,
    needle: f64,
    match_when_equal: bool,
    assignment: RangeForAssign,
}

struct StringCountForLoop {
    loop_var: String,
    text: String,
    assignment: RangeForAssign,
}

struct StringMatchCountForLoop {
    loop_var: String,
    text: String,
    needle: char,
    match_when_equal: bool,
    assignment: RangeForAssign,
}

fn try_exec_enumerated_int_array_for_loop(for_stmt: &ForStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_enumerated_int_array_for_loop(for_stmt) else {
        return Ok(None);
    };
    if loop_shape.assignment.target == loop_shape.index_var
        || loop_shape.assignment.target == loop_shape.item_var
        || loop_shape.assignment.target == loop_shape.array
        || loop_shape.index_var == loop_shape.item_var
        || loop_shape.index_var == loop_shape.array
        || loop_shape.item_var == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.index_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.item_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.assignment.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };

    let uses_item = enumerated_int_array_operand_uses_item(&loop_shape.assignment.left)
        || enumerated_int_array_operand_uses_item(&loop_shape.assignment.right);
    let mut last_index: Option<i64> = None;
    let mut last_item: Option<Value> = None;
    let mut iterations = 0u64;
    for (idx, item) in values.values_iter().enumerate() {
        let item = &item;
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let loop_value = if uses_item {
            let Value::Int(loop_value) = item else {
                return Ok(None);
            };
            *loop_value
        } else {
            0
        };
        let index = idx as i64;
        let left_value = eval_enumerated_int_array_operand(&loop_shape.assignment.left, target, index, loop_value);
        let right_value = eval_enumerated_int_array_operand(&loop_shape.assignment.right, target, index, loop_value);
        target = match loop_shape.assignment.op {
            BinOp::Add => left_value.wrapping_add(right_value),
            BinOp::Sub => left_value.wrapping_sub(right_value),
            BinOp::Mul => left_value.wrapping_mul(right_value),
            _ => return Ok(None),
        };
        last_index = Some(index);
        last_item = Some(item.clone());
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.assignment.target, Value::Int(target));
    if let Some(value) = last_index {
        env.insert(loop_shape.index_var, Value::Int(value));
    }
    if let Some(value) = last_item {
        env.insert(loop_shape.item_var, value);
    }
    Ok(Some(Control::Next))
}

fn parse_enumerated_int_array_for_loop(for_stmt: &ForStmt) -> Option<EnumeratedIntArrayForLoop> {
    let Pattern::Tuple(patterns) = &for_stmt.pattern else {
        return None;
    };
    let [Pattern::Identifier(index_var), Pattern::Identifier(item_var)] = patterns.as_slice() else {
        return None;
    };
    // Keyed on an EXPLICIT `.enumerate()` call, which is the only spelling
    // that means "index, item" now that the bare-comma enumerate shorthand is
    // gone (doc/08_tracking/bug/
    // seed_for_loop_enumerate_shorthand_diverges_from_pure_simple_2026-09-12.md).
    // A bare `for i, x in arr:` is a tuple destructure and must NOT reach this
    // fast path, or it would answer index/item while the general path answers
    // element 0/element 1.
    let Expr::MethodCall {
        receiver,
        method,
        args,
        ..
    } = &for_stmt.iterable
    else {
        return None;
    };
    if method != "enumerate" || !args.is_empty() {
        return None;
    }
    let Expr::Identifier(array) = receiver.as_ref() else {
        return None;
    };
    let [node] = for_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    Some(EnumeratedIntArrayForLoop {
        index_var: index_var.clone(),
        item_var: item_var.clone(),
        array: array.clone(),
        assignment: EnumeratedIntArrayAssign {
            target: target.clone(),
            left: parse_enumerated_int_array_operand(left, target, index_var, item_var)?,
            op: *op,
            right: parse_enumerated_int_array_operand(right, target, index_var, item_var)?,
        },
    })
}

fn parse_enumerated_int_array_operand(
    expr: &Expr,
    target: &str,
    index_var: &str,
    item_var: &str,
) -> Option<EnumeratedIntArrayOperand> {
    match expr {
        Expr::Identifier(name) if name == target => Some(EnumeratedIntArrayOperand::Target),
        Expr::Identifier(name) if name == index_var => Some(EnumeratedIntArrayOperand::Index),
        Expr::Identifier(name) if name == item_var => Some(EnumeratedIntArrayOperand::Item),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(EnumeratedIntArrayOperand::Const(*value)),
        _ => None,
    }
}

fn eval_enumerated_int_array_operand(operand: &EnumeratedIntArrayOperand, target: i64, index: i64, item: i64) -> i64 {
    match operand {
        EnumeratedIntArrayOperand::Target => target,
        EnumeratedIntArrayOperand::Index => index,
        EnumeratedIntArrayOperand::Item => item,
        EnumeratedIntArrayOperand::Const(value) => *value,
    }
}

fn enumerated_int_array_operand_uses_item(operand: &EnumeratedIntArrayOperand) -> bool {
    matches!(operand, EnumeratedIntArrayOperand::Item)
}

fn try_exec_string_match_count_for_loop(for_stmt: &ForStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_string_match_count_for_loop(for_stmt) else {
        return Ok(None);
    };
    if loop_shape.assignment.target == loop_shape.loop_var
        || loop_shape.assignment.target == loop_shape.text
        || loop_shape.loop_var == loop_shape.text
        || range_operand_uses_loop_var(&loop_shape.assignment.left)
        || range_operand_uses_loop_var(&loop_shape.assignment.right)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.loop_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.assignment.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let text = match fast_path_get(env, &loop_shape.text) {
        Some(Value::Str(text)) => text.clone(),
        _ => return Ok(None),
    };
    let left = match lower_single_range_for_operand(
        &loop_shape.assignment.left,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_single_range_for_operand(
        &loop_shape.assignment.right,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut last_value: Option<char> = None;
    let mut iterations = 0u64;
    for ch in text.chars() {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        if (ch == loop_shape.needle) == loop_shape.match_when_equal {
            let left_value = eval_single_range_for_operand(&left, target, 0);
            let right_value = eval_single_range_for_operand(&right, target, 0);
            target = match loop_shape.assignment.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
        }
        last_value = Some(ch);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.assignment.target, Value::Int(target));
    if let Some(ch) = last_value {
        env.insert(loop_shape.loop_var, Value::text(ch.to_string()));
    }
    Ok(Some(Control::Next))
}

fn parse_string_match_count_for_loop(for_stmt: &ForStmt) -> Option<StringMatchCountForLoop> {
    let loop_var = parse_for_loop_identifier(&for_stmt.pattern)?;
    let Expr::Identifier(text) = &for_stmt.iterable else {
        return None;
    };
    let [node] = for_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::If(if_stmt) = node else {
        return None;
    };
    if if_stmt.is_suspend
        || if_stmt.let_pattern.is_some()
        || !if_stmt.elif_branches.is_empty()
        || if_stmt.else_block.is_some()
    {
        return None;
    }
    let (needle, match_when_equal) = parse_char_equality_condition(&if_stmt.condition, &loop_var)?;
    let [then_node] = if_stmt.then_block.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = then_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    Some(StringMatchCountForLoop {
        loop_var: loop_var.clone(),
        text: text.clone(),
        needle,
        match_when_equal,
        assignment: RangeForAssign {
            target: target.clone(),
            left: parse_range_for_body_operand(left, &loop_var)?,
            op: *op,
            right: parse_range_for_body_operand(right, &loop_var)?,
        },
    })
}

fn parse_char_equality_condition(expr: &Expr, loop_var: &str) -> Option<(char, bool)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let match_when_equal = match op {
        BinOp::Eq => true,
        BinOp::NotEq => false,
        _ => return None,
    };
    if matches!(left.as_ref(), Expr::Identifier(name) if name == loop_var) {
        Some((parse_single_static_char(right)?, match_when_equal))
    } else if matches!(right.as_ref(), Expr::Identifier(name) if name == loop_var) {
        Some((parse_single_static_char(left)?, match_when_equal))
    } else {
        None
    }
}

fn parse_single_static_char(expr: &Expr) -> Option<char> {
    let value = parse_static_string_key(expr)?;
    let mut chars = value.chars();
    let ch = chars.next()?;
    if chars.next().is_none() {
        Some(ch)
    } else {
        None
    }
}

fn try_exec_string_count_for_loop(for_stmt: &ForStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_string_count_for_loop(for_stmt) else {
        return Ok(None);
    };
    if loop_shape.assignment.target == loop_shape.loop_var
        || loop_shape.assignment.target == loop_shape.text
        || loop_shape.loop_var == loop_shape.text
        || range_operand_uses_loop_var(&loop_shape.assignment.left)
        || range_operand_uses_loop_var(&loop_shape.assignment.right)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.loop_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.assignment.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let text = match fast_path_get(env, &loop_shape.text) {
        Some(Value::Str(text)) => text.clone(),
        _ => return Ok(None),
    };
    let left = match lower_single_range_for_operand(
        &loop_shape.assignment.left,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_single_range_for_operand(
        &loop_shape.assignment.right,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut last_value: Option<char> = None;
    let mut iterations = 0u64;
    for ch in text.chars() {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let left_value = eval_single_range_for_operand(&left, target, 0);
        let right_value = eval_single_range_for_operand(&right, target, 0);
        target = match loop_shape.assignment.op {
            BinOp::Add => left_value.wrapping_add(right_value),
            BinOp::Sub => left_value.wrapping_sub(right_value),
            BinOp::Mul => left_value.wrapping_mul(right_value),
            _ => return Ok(None),
        };
        last_value = Some(ch);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.assignment.target, Value::Int(target));
    if let Some(ch) = last_value {
        env.insert(loop_shape.loop_var, Value::text(ch.to_string()));
    }
    Ok(Some(Control::Next))
}

fn parse_string_count_for_loop(for_stmt: &ForStmt) -> Option<StringCountForLoop> {
    let loop_var = parse_for_loop_identifier(&for_stmt.pattern)?;
    let Expr::Identifier(text) = &for_stmt.iterable else {
        return None;
    };
    let [node] = for_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    Some(StringCountForLoop {
        loop_var: loop_var.clone(),
        text: text.clone(),
        assignment: RangeForAssign {
            target: target.clone(),
            left: parse_range_for_body_operand(left, &loop_var)?,
            op: *op,
            right: parse_range_for_body_operand(right, &loop_var)?,
        },
    })
}

fn try_exec_float_array_match_count_for_loop(
    for_stmt: &ForStmt,
    env: &mut Env,
) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_float_array_match_count_for_loop(for_stmt) else {
        return Ok(None);
    };
    if loop_shape.assignment.target == loop_shape.loop_var
        || loop_shape.assignment.target == loop_shape.array
        || loop_shape.loop_var == loop_shape.array
        || range_operand_uses_loop_var(&loop_shape.assignment.left)
        || range_operand_uses_loop_var(&loop_shape.assignment.right)
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.loop_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.assignment.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };
    let left = match lower_single_range_for_operand(
        &loop_shape.assignment.left,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_single_range_for_operand(
        &loop_shape.assignment.right,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut last_value: Option<f64> = None;
    let mut iterations = 0u64;
    for item in values.values_iter() {
        let item = &item;
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let Value::Float(loop_value) = item else {
            return Ok(None);
        };
        if (*loop_value == loop_shape.needle) == loop_shape.match_when_equal {
            let left_value = eval_single_range_for_operand(&left, target, 0);
            let right_value = eval_single_range_for_operand(&right, target, 0);
            target = match loop_shape.assignment.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
        }
        last_value = Some(*loop_value);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.assignment.target, Value::Int(target));
    if let Some(value) = last_value {
        env.insert(loop_shape.loop_var, Value::Float(value));
    }
    Ok(Some(Control::Next))
}

fn parse_float_array_match_count_for_loop(for_stmt: &ForStmt) -> Option<FloatArrayMatchCountForLoop> {
    let loop_var = parse_for_loop_identifier(&for_stmt.pattern)?;
    let Expr::Identifier(array) = &for_stmt.iterable else {
        return None;
    };
    let [node] = for_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::If(if_stmt) = node else {
        return None;
    };
    if if_stmt.is_suspend
        || if_stmt.let_pattern.is_some()
        || !if_stmt.elif_branches.is_empty()
        || if_stmt.else_block.is_some()
    {
        return None;
    }
    let (needle, match_when_equal) = parse_float_equality_condition(&if_stmt.condition, &loop_var)?;
    let [then_node] = if_stmt.then_block.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = then_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    Some(FloatArrayMatchCountForLoop {
        loop_var: loop_var.clone(),
        array: array.clone(),
        needle,
        match_when_equal,
        assignment: RangeForAssign {
            target: target.clone(),
            left: parse_range_for_body_operand(left, &loop_var)?,
            op: *op,
            right: parse_range_for_body_operand(right, &loop_var)?,
        },
    })
}

fn parse_float_equality_condition(expr: &Expr, loop_var: &str) -> Option<(f64, bool)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let match_when_equal = match op {
        BinOp::Eq => true,
        BinOp::NotEq => false,
        _ => return None,
    };
    if matches!(left.as_ref(), Expr::Identifier(name) if name == loop_var) {
        Some((parse_static_float(right)?, match_when_equal))
    } else if matches!(right.as_ref(), Expr::Identifier(name) if name == loop_var) {
        Some((parse_static_float(left)?, match_when_equal))
    } else {
        None
    }
}

fn parse_static_float(expr: &Expr) -> Option<f64> {
    match expr {
        Expr::Float(value) | Expr::TypedFloat(value, _) => Some(*value),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(*value as f64),
        _ => None,
    }
}

fn try_exec_float_array_for_loop(for_stmt: &ForStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_float_array_for_loop(for_stmt) else {
        return Ok(None);
    };
    if loop_shape.assignment.target == loop_shape.loop_var
        || loop_shape.assignment.target == loop_shape.array
        || loop_shape.loop_var == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.loop_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.assignment.target) {
        Some(Value::Float(value)) => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };

    let mut last_value: Option<f64> = None;
    let mut iterations = 0u64;
    for item in values.values_iter() {
        let item = &item;
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let Value::Float(loop_value) = item else {
            return Ok(None);
        };
        let left_value = eval_float_for_operand(&loop_shape.assignment.left, target, *loop_value);
        let right_value = eval_float_for_operand(&loop_shape.assignment.right, target, *loop_value);
        target = match loop_shape.assignment.op {
            BinOp::Add => left_value + right_value,
            BinOp::Sub => left_value - right_value,
            BinOp::Mul => left_value * right_value,
            _ => return Ok(None),
        };
        last_value = Some(*loop_value);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.assignment.target, Value::Float(target));
    if let Some(value) = last_value {
        env.insert(loop_shape.loop_var, Value::Float(value));
    }
    Ok(Some(Control::Next))
}

fn parse_float_array_for_loop(for_stmt: &ForStmt) -> Option<FloatArrayForLoop> {
    let loop_var = parse_for_loop_identifier(&for_stmt.pattern)?;
    let Expr::Identifier(array) = &for_stmt.iterable else {
        return None;
    };
    let [node] = for_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    Some(FloatArrayForLoop {
        loop_var: loop_var.clone(),
        array: array.clone(),
        assignment: FloatForAssign {
            target: target.clone(),
            left: parse_float_for_operand(left, target, &loop_var)?,
            op: *op,
            right: parse_float_for_operand(right, target, &loop_var)?,
        },
    })
}

fn parse_float_for_operand(expr: &Expr, target: &str, loop_var: &str) -> Option<FloatForOperand> {
    match expr {
        Expr::Identifier(name) if name == target => Some(FloatForOperand::Target),
        Expr::Identifier(name) if name == loop_var => Some(FloatForOperand::LoopVar),
        Expr::Float(value) | Expr::TypedFloat(value, _) => Some(FloatForOperand::Const(*value)),
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(FloatForOperand::Const(*value as f64)),
        _ => None,
    }
}

fn eval_float_for_operand(operand: &FloatForOperand, target: f64, loop_value: f64) -> f64 {
    match operand {
        FloatForOperand::Target => target,
        FloatForOperand::LoopVar => loop_value,
        FloatForOperand::Const(value) => *value,
    }
}

fn try_exec_int_array_match_count_for_loop(for_stmt: &ForStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_int_array_match_count_for_loop(for_stmt) else {
        return Ok(None);
    };
    if loop_shape.assignment.target == loop_shape.loop_var
        || loop_shape.assignment.target == loop_shape.array
        || loop_shape.loop_var == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.loop_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.assignment.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };
    let left = match lower_single_range_for_operand(
        &loop_shape.assignment.left,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_single_range_for_operand(
        &loop_shape.assignment.right,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut last_value: Option<i64> = None;
    let mut iterations = 0u64;
    for item in values.values_iter() {
        let item = &item;
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let Value::Int(loop_value) = item else {
            return Ok(None);
        };
        if (*loop_value == loop_shape.needle) == loop_shape.match_when_equal {
            let left_value = eval_single_range_for_operand(&left, target, *loop_value);
            let right_value = eval_single_range_for_operand(&right, target, *loop_value);
            target = match loop_shape.assignment.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
        }
        last_value = Some(*loop_value);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.assignment.target, Value::Int(target));
    if let Some(value) = last_value {
        env.insert(loop_shape.loop_var, Value::Int(value));
    }
    Ok(Some(Control::Next))
}

fn parse_int_array_match_count_for_loop(for_stmt: &ForStmt) -> Option<IntArrayMatchCountForLoop> {
    let loop_var = parse_for_loop_identifier(&for_stmt.pattern)?;
    let Expr::Identifier(array) = &for_stmt.iterable else {
        return None;
    };
    let [node] = for_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::If(if_stmt) = node else {
        return None;
    };
    if if_stmt.is_suspend
        || if_stmt.let_pattern.is_some()
        || !if_stmt.elif_branches.is_empty()
        || if_stmt.else_block.is_some()
    {
        return None;
    }
    let (needle, match_when_equal) = parse_int_equality_condition(&if_stmt.condition, &loop_var)?;
    let [then_node] = if_stmt.then_block.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = then_node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    Some(IntArrayMatchCountForLoop {
        loop_var: loop_var.clone(),
        array: array.clone(),
        needle,
        match_when_equal,
        assignment: RangeForAssign {
            target: target.clone(),
            left: parse_range_for_body_operand(left, &loop_var)?,
            op: *op,
            right: parse_range_for_body_operand(right, &loop_var)?,
        },
    })
}

fn parse_int_equality_condition(expr: &Expr, loop_var: &str) -> Option<(i64, bool)> {
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let match_when_equal = match op {
        BinOp::Eq => true,
        BinOp::NotEq => false,
        _ => return None,
    };
    if matches!(left.as_ref(), Expr::Identifier(name) if name == loop_var) {
        Some((parse_static_int(right)?, match_when_equal))
    } else if matches!(right.as_ref(), Expr::Identifier(name) if name == loop_var) {
        Some((parse_static_int(left)?, match_when_equal))
    } else {
        None
    }
}

fn parse_static_int(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Integer(value) | Expr::TypedInteger(value, _) => Some(*value),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => parse_static_int(operand)?.checked_neg(),
        _ => None,
    }
}

fn try_exec_int_array_for_loop(for_stmt: &ForStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_int_array_for_loop(for_stmt) else {
        return Ok(None);
    };
    if loop_shape.assignment.target == loop_shape.loop_var
        || loop_shape.assignment.target == loop_shape.array
        || loop_shape.loop_var == loop_shape.array
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.loop_var))
        || CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
        || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&loop_shape.assignment.target))
    {
        return Ok(None);
    }

    let mut target = match fast_path_get(env, &loop_shape.assignment.target) {
        Some(Value::Int(value)) => *value,
        _ => return Ok(None),
    };
    let values = match fast_path_get(env, &loop_shape.array) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.clone(),
        _ => return Ok(None),
    };
    let left = match lower_single_range_for_operand(
        &loop_shape.assignment.left,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let right = match lower_single_range_for_operand(
        &loop_shape.assignment.right,
        env,
        &loop_shape.assignment.target,
        &loop_shape.loop_var,
    ) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };

    let mut last_value: Option<i64> = None;
    let mut iterations = 0u64;
    for item in values.values_iter() {
        let item = &item;
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        let Value::Int(loop_value) = item else {
            return Ok(None);
        };
        let left_value = eval_single_range_for_operand(&left, target, *loop_value);
        let right_value = eval_single_range_for_operand(&right, target, *loop_value);
        target = match loop_shape.assignment.op {
            BinOp::Add => left_value.wrapping_add(right_value),
            BinOp::Sub => left_value.wrapping_sub(right_value),
            BinOp::Mul => left_value.wrapping_mul(right_value),
            _ => return Ok(None),
        };
        last_value = Some(*loop_value);
        iterations = iterations.wrapping_add(1);
    }

    fast_path_store(env, loop_shape.assignment.target, Value::Int(target));
    if let Some(value) = last_value {
        env.insert(loop_shape.loop_var, Value::Int(value));
    }
    Ok(Some(Control::Next))
}

fn parse_int_array_for_loop(for_stmt: &ForStmt) -> Option<IntArrayForLoop> {
    let loop_var = parse_for_loop_identifier(&for_stmt.pattern)?;
    let Expr::Identifier(array) = &for_stmt.iterable else {
        return None;
    };
    let [node] = for_stmt.body.statements.as_slice() else {
        return None;
    };
    let Node::Assignment(assign) = node else {
        return None;
    };
    if assign.op != AssignOp::Assign {
        return None;
    }
    let Expr::Identifier(target) = &assign.target else {
        return None;
    };
    let Expr::Binary { op, left, right } = &assign.value else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return None;
    }

    Some(IntArrayForLoop {
        loop_var: loop_var.clone(),
        array: array.clone(),
        assignment: RangeForAssign {
            target: target.clone(),
            left: parse_range_for_body_operand(left, &loop_var)?,
            op: *op,
            right: parse_range_for_body_operand(right, &loop_var)?,
        },
    })
}

fn range_operand_uses_loop_var(operand: &RangeForOperand) -> bool {
    matches!(operand, RangeForOperand::LoopVar)
}

fn try_exec_int_range_for_loop(for_stmt: &ForStmt, env: &mut Env) -> Result<Option<Control>, CompileError> {
    if for_stmt.is_suspend
        || for_stmt.label.is_some()
        || !for_stmt.invariants.is_empty()
        || is_coverage_enabled()
        || crate::interpreter::is_execution_limit_enabled()
    {
        return Ok(None);
    }

    let Some(loop_shape) = parse_int_range_for_loop(for_stmt) else {
        return Ok(None);
    };
    if CONST_NAMES.with(|cell| cell.borrow().contains(&loop_shape.loop_var)) {
        return Ok(None);
    }

    let Ok(start) = eval_range_for_stable_operand(&loop_shape.start, env) else {
        return Ok(None);
    };
    let Ok(mut end) = eval_range_for_stable_operand(&loop_shape.end, env) else {
        return Ok(None);
    };
    if loop_shape.inclusive {
        let Some(inclusive_end) = end.checked_add(1) else {
            return Ok(None);
        };
        end = inclusive_end;
    }

    if loop_shape.assignments.len() == 1 {
        let assignment = &loop_shape.assignments[0];
        if assignment.target == loop_shape.loop_var
            || CONST_NAMES.with(|cell| cell.borrow().contains(&assignment.target))
            || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&assignment.target))
        {
            return Ok(None);
        }
        let mut target = match fast_path_get(env, &assignment.target) {
            Some(Value::Int(value)) => *value,
            _ => return Ok(None),
        };
        let Ok(left) = lower_single_range_for_operand(&assignment.left, env, &assignment.target, &loop_shape.loop_var)
        else {
            return Ok(None);
        };
        let Ok(right) =
            lower_single_range_for_operand(&assignment.right, env, &assignment.target, &loop_shape.loop_var)
        else {
            return Ok(None);
        };
        let mut current = start;
        let mut last_value: Option<i64> = None;
        let mut iterations = 0u64;
        while current < end {
            if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
                return Err(CompileError::TimeoutExceeded {
                    timeout_secs: crate::interpreter::timeout_limit_secs(),
                });
            }
            let left_value = eval_single_range_for_operand(&left, target, current);
            let right_value = eval_single_range_for_operand(&right, target, current);
            target = match assignment.op {
                BinOp::Add => left_value.wrapping_add(right_value),
                BinOp::Sub => left_value.wrapping_sub(right_value),
                BinOp::Mul => left_value.wrapping_mul(right_value),
                _ => return Ok(None),
            };
            last_value = Some(current);
            current = current.wrapping_add(1);
            iterations = iterations.wrapping_add(1);
        }
        fast_path_store(env, assignment.target.clone(), Value::Int(target));
        if let Some(value) = last_value {
            env.insert(loop_shape.loop_var, Value::Int(value));
        }
        return Ok(Some(Control::Next));
    }

    let mut locals: HashMap<String, i64> = HashMap::new();
    for assignment in &loop_shape.assignments {
        if assignment.target == loop_shape.loop_var
            || CONST_NAMES.with(|cell| cell.borrow().contains(&assignment.target))
            || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(&assignment.target))
        {
            return Ok(None);
        }
        if !locals.contains_key(&assignment.target) {
            match fast_path_get(env, &assignment.target) {
                Some(Value::Int(value)) => {
                    locals.insert(assignment.target.clone(), *value);
                }
                _ => return Ok(None),
            }
        }
        if collect_range_for_operand_var(&assignment.left, env, &mut locals, &loop_shape.loop_var).is_err() {
            return Ok(None);
        }
        if collect_range_for_operand_var(&assignment.right, env, &mut locals, &loop_shape.loop_var).is_err() {
            return Ok(None);
        }
    }

    let mut current = start;
    let mut last_value: Option<i64> = None;
    let mut iterations = 0u64;
    while current < end {
        if iterations & 0x3ff == 0 && crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
        for assignment in &loop_shape.assignments {
            let left = eval_range_for_operand(&assignment.left, &locals, current)?;
            let right = eval_range_for_operand(&assignment.right, &locals, current)?;
            let value = match assignment.op {
                BinOp::Add => left.wrapping_add(right),
                BinOp::Sub => left.wrapping_sub(right),
                BinOp::Mul => left.wrapping_mul(right),
                _ => return Ok(None),
            };
            locals.insert(assignment.target.clone(), value);
        }
        last_value = Some(current);
        current = current.wrapping_add(1);
        iterations = iterations.wrapping_add(1);
    }

    for assignment in &loop_shape.assignments {
        if let Some(value) = locals.get(&assignment.target) {
            fast_path_store(env, assignment.target.clone(), Value::Int(*value));
        }
    }
    if let Some(value) = last_value {
        env.insert(loop_shape.loop_var, Value::Int(value));
    }
    Ok(Some(Control::Next))
}

#[derive(Clone)]
enum SingleRangeForOperand {
    Target,
    LoopVar,
    Const(i64),
}

fn lower_single_range_for_operand(
    operand: &RangeForOperand,
    env: &Env,
    target: &str,
    loop_var: &str,
) -> Result<SingleRangeForOperand, CompileError> {
    match operand {
        RangeForOperand::LoopVar => Ok(SingleRangeForOperand::LoopVar),
        RangeForOperand::Const(value) => Ok(SingleRangeForOperand::Const(*value)),
        RangeForOperand::Var(name) if name == target => Ok(SingleRangeForOperand::Target),
        RangeForOperand::Var(name) if name == loop_var => Ok(SingleRangeForOperand::LoopVar),
        RangeForOperand::Var(name) => match fast_path_get(env, name) {
            Some(Value::Int(value)) => Ok(SingleRangeForOperand::Const(*value)),
            _ => Err(CompileError::runtime(format!(
                "integer range for operand `{name}` is not an integer"
            ))),
        },
    }
}

fn eval_single_range_for_operand(operand: &SingleRangeForOperand, target: i64, loop_value: i64) -> i64 {
    match operand {
        SingleRangeForOperand::Target => target,
        SingleRangeForOperand::LoopVar => loop_value,
        SingleRangeForOperand::Const(value) => *value,
    }
}

fn parse_int_range_for_loop(for_stmt: &ForStmt) -> Option<IntRangeForLoop> {
    let loop_var = parse_for_loop_identifier(&for_stmt.pattern)?;
    let Expr::Range { start, end, bound } = &for_stmt.iterable else {
        return None;
    };
    let end = parse_range_for_operand(end.as_ref()?)?;
    let start = match start {
        Some(expr) => parse_range_for_operand(expr)?,
        None => RangeForOperand::Const(0),
    };

    let mut assignments = Vec::with_capacity(for_stmt.body.statements.len());
    for node in &for_stmt.body.statements {
        let Node::Assignment(assign) = node else {
            return None;
        };
        if assign.op != AssignOp::Assign {
            return None;
        }
        let Expr::Identifier(target) = &assign.target else {
            return None;
        };
        let Expr::Binary { op, left, right } = &assign.value else {
            return None;
        };
        if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            return None;
        }
        assignments.push(RangeForAssign {
            target: target.clone(),
            left: parse_range_for_body_operand(left, &loop_var)?,
            op: *op,
            right: parse_range_for_body_operand(right, &loop_var)?,
        });
    }
    if assignments.is_empty() {
        return None;
    }

    Some(IntRangeForLoop {
        loop_var,
        start,
        end,
        inclusive: *bound == RangeBound::Inclusive,
        assignments,
    })
}

fn parse_for_loop_identifier(pattern: &Pattern) -> Option<String> {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) => Some(name.clone()),
        Pattern::Typed { pattern, .. } => parse_for_loop_identifier(pattern),
        _ => None,
    }
}

fn parse_range_for_operand(expr: &Expr) -> Option<RangeForOperand> {
    match expr {
        Expr::Identifier(name) => Some(RangeForOperand::Var(name.clone())),
        Expr::Integer(value) if *value >= 0 => Some(RangeForOperand::Const(*value)),
        Expr::TypedInteger(value, suffix)
            if !matches!(
                suffix,
                simple_parser::token::NumericSuffix::U8
                    | simple_parser::token::NumericSuffix::U16
                    | simple_parser::token::NumericSuffix::U32
                    | simple_parser::token::NumericSuffix::U64
            ) =>
        {
            Some(RangeForOperand::Const(*value))
        }
        _ => None,
    }
}

fn parse_range_for_body_operand(expr: &Expr, loop_var: &str) -> Option<RangeForOperand> {
    match expr {
        Expr::Identifier(name) if name == loop_var => Some(RangeForOperand::LoopVar),
        _ => parse_range_for_operand(expr),
    }
}

fn eval_range_for_stable_operand(operand: &RangeForOperand, env: &Env) -> Result<i64, CompileError> {
    match operand {
        RangeForOperand::Const(value) => Ok(*value),
        RangeForOperand::Var(name) => match fast_path_get(env, name) {
            Some(Value::Int(value)) => Ok(*value),
            _ => Err(CompileError::runtime(format!(
                "integer range for bound `{name}` is not an integer"
            ))),
        },
        RangeForOperand::LoopVar => Err(CompileError::runtime(
            "integer range for bound cannot use loop variable".to_string(),
        )),
    }
}

fn collect_range_for_operand_var(
    operand: &RangeForOperand,
    env: &Env,
    locals: &mut HashMap<String, i64>,
    loop_var: &str,
) -> Result<(), CompileError> {
    let RangeForOperand::Var(name) = operand else {
        return Ok(());
    };
    if name == loop_var || locals.contains_key(name) {
        return Ok(());
    }
    match fast_path_get(env, name) {
        Some(Value::Int(value)) => {
            locals.insert(name.clone(), *value);
            Ok(())
        }
        _ => Err(CompileError::runtime(format!(
            "integer range for operand `{name}` is not an integer"
        ))),
    }
}

fn eval_range_for_operand(
    operand: &RangeForOperand,
    locals: &HashMap<String, i64>,
    loop_value: i64,
) -> Result<i64, CompileError> {
    match operand {
        RangeForOperand::LoopVar => Ok(loop_value),
        RangeForOperand::Const(value) => Ok(*value),
        RangeForOperand::Var(name) => locals
            .get(name)
            .copied()
            .ok_or_else(|| CompileError::runtime(format!("integer range for missing local `{name}`"))),
    }
}

/// Core match execution logic shared between exec_match and exec_match_expr.
/// Returns (Control, Option<Value>) where the value is from the matched arm.
/// Unlike exec_match_expr, this does NOT collapse Control::Return — callers
/// that need to propagate early returns must use this function directly.
pub(crate) fn exec_match_core(
    match_stmt: &MatchStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Control, Option<Value>), CompileError> {
    // Read the subject through its place (index expressions evaluate exactly
    // once) so the post-arm payload-binding merge can write back through it.
    let (subject, subject_place) = {
        let _clear_subj_target = crate::interpreter::push_expected_target_type(None);
        crate::interpreter::interpreter_patterns::evaluate_match_subject(
            &match_stmt.subject,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )?
    };

    // Check for strong enum - disallow wildcard/catch-all patterns
    if let Value::Enum { enum_name, .. } = &subject {
        let enum_def_opt = enums
            .get(enum_name)
            .cloned()
            .or_else(|| crate::interpreter::owner_module_enum(enum_name))
            .or_else(|| crate::interpreter::GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()));
        if let Some(enum_def) = enum_def_opt {
            let is_strong = enum_def.attributes.iter().any(|attr| attr.name == ATTR_STRONG);
            if is_strong {
                for arm in &match_stmt.arms {
                    if is_catch_all_pattern(&arm.pattern) {
                        return Err(crate::error::factory::strong_enum_no_wildcard(enum_name));
                    }
                }
            }
        }
    }

    for arm in match_stmt.arms.iter() {
        crate::interpreter::check_pattern_uninitialized_block_enum(&arm.pattern, env)?;
        let mut bindings = HashMap::new();
        if crate::interpreter::interpreter_patterns::match_arm_matches_in_env(&arm.pattern, &subject, &mut bindings, enums, classes, env)? {
            if let Some(guard) = &arm.guard {
                let mut guard_env = env.clone();
                for (name, value) in &bindings {
                    guard_env.enter_block_local(name.clone());
                    guard_env.insert(name.clone(), value.clone());
                }
                let guard_val = {
                    let _clear_guard_target = crate::interpreter::push_expected_target_type(None);
                    eval_decision_cond(
                        guard,
                        arm.span.line,
                        arm.span.column,
                        SUB_GUARD,
                        &mut guard_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?
                };
                // COVERAGE: a guard is a decision (an unguarded arm is not; the
                // old "arm taken" probe could only ever record `true`).
                let guard_result = is_condition_present(guard, &guard_val);
                record_decision_site(arm.span.line, arm.span.column, SUB_GUARD, guard_result);
                if !guard_result {
                    continue;
                }
            }

            // Scope arm bindings to the arm body: remember what each binding
            // name shadowed so it can be restored after the arm runs. Without
            // this, a `case Ctor(x)` binding leaked into (and corrupted) a
            // same-named function parameter or outer variable after the match.
            let mut shadowed: Vec<(String, Option<Value>)> = Vec::with_capacity(bindings.len());
            for (name, value) in bindings {
                let prev = env.insert(name.clone(), value);
                // Mark the arm binding LOCAL: without this, reads of the
                // binding prefer MODULE_GLOBALS (see literals.rs stale-read
                // path), so `case Ok(engine):` resolved `engine` to an
                // imported module's namespace dict instead of the payload.
                env.enter_block_local(name.clone());
                shadowed.push((name, prev));
            }

            // Execute the match arm body and capture both flow and value
            let result = exec_block_fn(&arm.body, env, functions, classes, enums, impl_methods);

            // Carry container mutations made through this arm's payload
            // bindings back into the match subject BEFORE the shadowed
            // bindings are restored (restoring drops the mutated payload
            // binding). Only shared containers move — scalar writes through a
            // by-value payload binding keep value semantics. See
            // doc/08_tracking/bug/seed_interpreter_cross_module_struct_field_read_zero_2026-11-05.md.
            crate::interpreter::interpreter_patterns::merge_arm_bindings_into_subject(
                subject_place.as_ref(),
                &subject,
                &arm.pattern,
                env,
                classes,
            );

            // Restore shadowed values (or remove arm-only bindings) even on error
            for (name, prev) in shadowed.into_iter().rev() {
                env.exit_block_local(&name);
                match prev {
                    Some(v) => {
                        env.insert(name, v);
                    }
                    None => {
                        env.remove(&name);
                    }
                }
            }

            let (flow, last_val) = result?;
            return Ok((flow, last_val));
        }
    }

    // No arm matched: a match STATEMENT fails closed exactly like a match
    // expression (owner decision 2026-11-14) instead of silently doing nothing.
    Err(match_no_arm_error("statement", &subject, &match_stmt.arms))
}

/// The single "no arm matched" runtime error for both match forms. `form` is
/// `"statement"` or `"expression"`; the message names the scrutinee's type and
/// value plus every arm's location and pattern.
pub(crate) fn match_no_arm_error(form: &str, subject: &Value, arms: &[simple_parser::ast::MatchArm]) -> CompileError {
    let ctx = crate::error::ErrorContext::new()
        .with_code(crate::error::codes::INVALID_PATTERN)
        .with_help("add a wildcard pattern (_) or another pattern to handle this case");
    let arm_patterns = arms
        .iter()
        .map(|arm| format!("{}:{} {:?}", arm.span.line, arm.span.column, arm.pattern))
        .collect::<Vec<_>>()
        .join(", ");
    CompileError::semantic_with_context(
        format!(
            "invalid pattern: match {} exhausted without matching any pattern for {} value {}; arms [{}]",
            form,
            subject.type_name(),
            subject.to_display_string(),
            arm_patterns
        ),
        ctx,
    )
}

pub(super) fn exec_match(
    match_stmt: &MatchStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    let _clear_expected = crate::interpreter::push_expected_target_type(None);
    let (flow, _last_val) = exec_match_core(match_stmt, env, functions, classes, enums, impl_methods)?;
    match flow {
        Control::Return(_) | Control::Break(..) | Control::Continue(_) => Ok(flow),
        Control::Next => {
            // Match arm completed normally - continue after match
            // Note: implicit return from match arms should NOT return from function
            Ok(Control::Next)
        }
    }
}

/// Execute an if statement, returning (Control, Value).
/// Unlike exec_if_expr, this preserves Control::Return/Break/Continue so that
/// early returns nested inside match arms (or other block contexts) propagate
/// correctly up to the enclosing function.
pub(crate) fn exec_if_core(
    if_stmt: &IfStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<(Control, Value), CompileError> {
    // Handle if-let: if let PATTERN = EXPR:
    if let Some(pattern) = &if_stmt.let_pattern {
        // `if val IDENT = expr:` is an optional-binding — try `optional_let_binding`
        // first (bug #188a). `pattern_matches` alone always matches a bare
        // identifier pattern, even against nil/None, so relying on it directly
        // wrongly takes this branch when the value is absent. This is the
        // `exec_if_core` sibling of the fix already landed in `exec_if` — `if val`
        // reaches THIS function instead whenever the `if` is the last statement
        // of a function/block body (implicit-return / value position).
        let value = {
            let _clear_cond = crate::interpreter::push_expected_target_type(None);
            evaluate_expr(&if_stmt.condition, env, functions, classes, enums, impl_methods)?
        };
        match optional_let_binding_condition(pattern, &value, &if_stmt.condition)? {
            LetBind::Bind(name, inner) => {
                // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                // `is_local(NAME)` false, and the identifier read in
                // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                // NON-local binding. A bound name that also exists as a module
                // global therefore read back as the GLOBAL — in the bootstrap
                // closure `if val get_value = …` returned `<fn:get_value>`.
                let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), env);
                record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                let branch = exec_block_fn(&if_stmt.then_block, env, functions, classes, enums, impl_methods);
                crate::interpreter::restore_block_scope_shadows(saved, env);
                let (flow, last_val) = branch?;
                return match flow {
                    Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                    other => Ok((other, Value::Nil)),
                };
            }
            LetBind::Skip => {}
            LetBind::MatchNoBind => {
                record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                let (flow, last_val) = exec_block_fn(&if_stmt.then_block, env, functions, classes, enums, impl_methods)?;
                return match flow {
                    Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                    other => Ok((other, Value::Nil)),
                };
            }
            LetBind::NotApplicable => {
                let mut bindings = HashMap::new();
                if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                    let saved = crate::interpreter::bind_block_scope_shadows(bindings, env);
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, true);
                    let branch = exec_block_fn(&if_stmt.then_block, env, functions, classes, enums, impl_methods);
                    crate::interpreter::restore_block_scope_shadows(saved, env);
                    let (flow, last_val) = branch?;
                    return match flow {
                        Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                        other => Ok((other, Value::Nil)),
                    };
                }
                // Pattern didn't match - fall through to elif branches / else below.
                // (Previously this returned the else block directly, silently skipping
                // every `elif`/`elif val ...` branch in if-expression position.)
            }
        }
        record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, false);
    } else {
        // Normal if condition
        let cond_val = {
            let _clear_cond = crate::interpreter::push_expected_target_type(None);
            eval_decision_cond(
                &if_stmt.condition,
                if_stmt.span.line,
                if_stmt.span.column,
                SUB_STMT,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
        };
        let cond_val = if if_stmt.is_suspend {
            await_value(cond_val)?
        } else {
            cond_val
        };

        // `is_condition_present` (not plain `.truthy()`): see its doc
        // comment in this file -- an `.?` condition's presence was already
        // decided inside `.?`'s own evaluation and must not be re-decided
        // from the payload's truthiness (the "0 is falsy" landmine).
        let decision_result = is_condition_present(&if_stmt.condition, &cond_val);
        // COVERAGE: `exec_if_core` is the implicit-return/value-position twin
        // of `exec_if` (dispatched by `exec_block_fn` whenever this `if` is
        // the LAST statement of its enclosing block — extremely common for
        // short fn bodies, e.g. `fn f(x): if cond: a else: b`). It never
        // recorded a decision at all, so any branch expressed in that shape
        // reported zero coverage regardless of how it was exercised. Mirrors
        // `exec_if`'s recording exactly (see also block_execution.rs's two
        // `Node::If` sites, which had the same gap for a different reason).
        record_decision_site(if_stmt.span.line, if_stmt.span.column, SUB_STMT, decision_result);
        if decision_result {
            let (flow, last_val) = exec_block_fn(&if_stmt.then_block, env, functions, classes, enums, impl_methods)?;
            return match flow {
                Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                other => Ok((other, Value::Nil)),
            };
        }
    }

    for (elif_idx, (pattern, cond, block)) in if_stmt.elif_branches.iter().enumerate() {
        if let Some(pattern) = pattern {
            let value = {
                let _clear_cond = crate::interpreter::push_expected_target_type(None);
                evaluate_expr(cond, env, functions, classes, enums, impl_methods)?
            };
            match optional_let_binding_condition(pattern, &value, cond)? {
                LetBind::Bind(name, inner) => {
                    // An `if val NAME = …` binding is a LOCAL of this frame. Marking it
                    // so is load-bearing, not cosmetic: `Env::insert` alone leaves
                    // `is_local(NAME)` false, and the identifier read in
                    // interpreter/expr/literals.rs prefers MODULE_GLOBALS over any
                    // NON-local binding. A bound name that also exists as a module
                    // global therefore read back as the GLOBAL — in the bootstrap
                    // closure `if val get_value = …` returned `<fn:get_value>`.
                    let saved = crate::interpreter::bind_block_scope_shadows(std::collections::HashMap::from([(name, inner)]), env);
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(elif_idx), true);
                    let branch = exec_block_fn(block, env, functions, classes, enums, impl_methods);
                    crate::interpreter::restore_block_scope_shadows(saved, env);
                    let (flow, last_val) = branch?;
                    return match flow {
                        Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                        other => Ok((other, Value::Nil)),
                    };
                }
                LetBind::Skip => {}
                LetBind::MatchNoBind => {
                    record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(elif_idx), true);
                    let (flow, last_val) = exec_block_fn(block, env, functions, classes, enums, impl_methods)?;
                    return match flow {
                        Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                        other => Ok((other, Value::Nil)),
                    };
                }
                LetBind::NotApplicable => {
                    let mut bindings = HashMap::new();
                    if pattern_matches(pattern, &value, &mut bindings, enums, classes)? {
                        let saved = crate::interpreter::bind_block_scope_shadows(bindings, env);
                        record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(elif_idx), true);
                        let branch = exec_block_fn(block, env, functions, classes, enums, impl_methods);
                        crate::interpreter::restore_block_scope_shadows(saved, env);
                        let (flow, last_val) = branch?;
                        return match flow {
                            Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                            other => Ok((other, Value::Nil)),
                        };
                    }
                }
            }
            record_decision_site(if_stmt.span.line, if_stmt.span.column, sub_elif(elif_idx), false);
        } else {
            let elif_val = {
                let _clear_cond = crate::interpreter::push_expected_target_type(None);
                eval_decision_cond(
                    cond,
                    if_stmt.span.line,
                    if_stmt.span.column,
                    sub_elif(elif_idx),
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?
            };
            let elif_val = if if_stmt.is_suspend {
                await_value(elif_val)?
            } else {
                elif_val
            };
            let elif_decision = is_condition_present(cond, &elif_val);
            record_decision_site(
                if_stmt.span.line,
                if_stmt.span.column,
                sub_elif(elif_idx),
                elif_decision,
            );
            if elif_decision {
                let (flow, last_val) = exec_block_fn(block, env, functions, classes, enums, impl_methods)?;
                return match flow {
                    Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
                    other => Ok((other, Value::Nil)),
                };
            }
        }
    }

    if let Some(block) = &if_stmt.else_block {
        let (flow, last_val) = exec_block_fn(block, env, functions, classes, enums, impl_methods)?;
        return match flow {
            Control::Next => Ok((Control::Next, last_val.unwrap_or(Value::Nil))),
            other => Ok((other, Value::Nil)),
        };
    }

    Ok((Control::Next, Value::Nil))
}

#[cfg(test)]
mod exec_if_core_tests {
    use super::*;
    use simple_parser::Parser;

    /// Parse `src` (must define `fn probe(): ...`) and return the LAST statement
    /// of its body as an `IfStmt` — the shape `exec_block_fn` dispatches to
    /// `exec_if_core` for (an `if` used in value/implicit-return position).
    fn parse_trailing_if(src: &str) -> IfStmt {
        let mut parser = Parser::new(src);
        let module = parser.parse().expect("parse probe");
        let body = module
            .items
            .iter()
            .find_map(|node| match node {
                Node::Function(function) if function.name == "probe" => Some(function.body.statements.clone()),
                _ => None,
            })
            .expect("probe function");
        match body.last().cloned().expect("body has statements") {
            Node::If(if_stmt) => if_stmt,
            other => panic!("expected trailing If statement, got {:?}", other),
        }
    }

    /// Bug #188a: `if val v = x:` in VALUE POSITION — an `if` that is the last
    /// statement of a function body is executed by `exec_if_core` (not `exec_if`,
    /// which was already fixed). `exec_if_core` had its own copy of the pre-fix
    /// `pattern_matches`-only logic, which always matches a bare identifier
    /// pattern — even against nil/None — so the branch was wrongly TAKEN when
    /// the value is absent. It must be SKIPPED instead.
    #[test]
    fn exec_if_core_skips_if_val_when_absent() {
        let if_stmt =
            parse_trailing_if("fn probe():\n    if val v = x:\n        \"TAKEN\"\n    else:\n        \"SKIPPED\"\n");
        let mut env = Env::new();
        env.insert("x".to_string(), Value::Nil);
        let (flow, value) = exec_if_core(
            &if_stmt,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_if_core");
        assert!(matches!(flow, Control::Next));
        assert_eq!(value.to_display_string(), "SKIPPED");
    }

    /// Companion case: a genuinely present value must still take the branch,
    /// with the identifier bound to the (unwrapped) value.
    #[test]
    fn exec_if_core_takes_if_val_when_present() {
        let if_stmt = parse_trailing_if("fn probe():\n    if val v = x:\n        v\n    else:\n        99\n");
        let mut env = Env::new();
        env.insert("x".to_string(), Value::Int(42));
        let (flow, value) = exec_if_core(
            &if_stmt,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_if_core");
        assert!(matches!(flow, Control::Next));
        assert_eq!(value.as_int().expect("int"), 42);
    }

    /// Regression test for `if val v = expr.?:` (the documented idiom in
    /// `doc/07_guide/quick_reference/syntax_quick_reference.md`, "Existence
    /// Check (`.?`)"). This must bind `v` to the *unwrapped* value of `expr`
    /// (here `42`). `Expr::ExistsCheck`'s evaluation (`interpreter/expr.rs`)
    /// already returns "the value if present, `Value::Nil` if absent" (not a
    /// bool), so plain `optional_let_binding` on that result binds correctly
    /// with no special-casing needed here -- this guards that continuing to
    /// be true.
    #[test]
    fn exec_if_core_if_val_with_exists_check_binds_unwrapped_value() {
        let if_stmt = parse_trailing_if("fn probe():\n    if val v = x.?:\n        v\n    else:\n        99\n");
        let mut env = Env::new();
        env.insert("x".to_string(), Value::Int(42));
        let (flow, value) = exec_if_core(
            &if_stmt,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_if_core");
        assert!(matches!(flow, Control::Next));
        assert_eq!(value.as_int().expect("int (not a bool!)"), 42);
    }

    /// Companion regression test: `if val v = expr.?:` must still SKIP for
    /// an empty (bare, non-Option) string, matching `.?`'s own
    /// non-empty-means-present rule
    /// (`test/03_system/feature/usage/exists_check_value_return_spec.spl`'s
    /// "skips binding for empty string"). `Expr::ExistsCheck` itself already
    /// applies the emptiness check and returns `Value::Nil` for `""`, which
    /// `optional_let_binding` correctly treats as `LetBind::Skip` -- this
    /// guards that a future change doesn't collapse `.?`'s emptiness check
    /// (e.g. by having it return the bare payload's truthiness instead of a
    /// presence-aware `Value::Nil`).
    #[test]
    fn exec_if_core_if_val_with_exists_check_skips_empty_string() {
        let if_stmt =
            parse_trailing_if("fn probe():\n    if val v = x.?:\n        \"TAKEN\"\n    else:\n        \"SKIPPED\"\n");
        let mut env = Env::new();
        env.insert("x".to_string(), Value::text(""));
        let (flow, value) = exec_if_core(
            &if_stmt,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_if_core");
        assert!(matches!(flow, Control::Next));
        assert_eq!(value.to_display_string(), "SKIPPED");
    }

    /// Regression test for the "0 is falsy" `.?` landmine
    /// (doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md):
    /// `if opt.?:` on `Some(0)` must take the `then` branch. `Expr::ExistsCheck`
    /// (interpreter/expr.rs) correctly evaluates `Some(0)` as present and
    /// returns the unwrapped payload `Value::Int(0)` (not `Value::Nil`) --
    /// that part was never wrong. The bug was in the CALLER
    /// (`exec_if_core`'s plain-condition branch): it used to run that
    /// returned value through generic `Value::truthy()`, which is `false`
    /// for `0`, silently re-deciding "absent" from the payload's own
    /// truthiness and discarding `.?`'s already-correct presence decision.
    /// The fix is `is_condition_present` (this file): for an `.?`
    /// (`Expr::ExistsCheck`) condition, "true" means "not `Value::Nil`",
    /// not generic truthiness.
    #[test]
    fn exec_if_core_takes_then_branch_for_some_zero_via_exists_check() {
        use crate::value::enum_names;

        let if_stmt =
            parse_trailing_if("fn probe():\n    if x.?:\n        \"present\"\n    else:\n        \"absent\"\n");
        let mut env = Env::new();
        env.insert(
            "x".to_string(),
            Value::Enum {
                enum_name: enum_names::OPTION.to_string(),
                variant: enum_names::SOME.to_string(),
                payload: Some(Box::new(Value::Int(0))),
            },
        );
        let (flow, value) = exec_if_core(
            &if_stmt,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_if_core");
        assert!(matches!(flow, Control::Next));
        assert_eq!(value.to_display_string(), "present");
    }

    /// Companion case: `None` via `.?` must still take the `else` branch.
    #[test]
    fn exec_if_core_takes_else_branch_for_none_via_exists_check() {
        use crate::value::enum_names;

        let if_stmt =
            parse_trailing_if("fn probe():\n    if x.?:\n        \"present\"\n    else:\n        \"absent\"\n");
        let mut env = Env::new();
        env.insert(
            "x".to_string(),
            Value::Enum {
                enum_name: enum_names::OPTION.to_string(),
                variant: enum_names::NONE.to_string(),
                payload: None,
            },
        );
        let (flow, value) = exec_if_core(
            &if_stmt,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_if_core");
        assert!(matches!(flow, Control::Next));
        assert_eq!(value.to_display_string(), "absent");
    }
}

/// Execute an if statement as an expression, returning the branch's implicit value.
/// Used for implicit return when if is the last statement in a function.
/// NOTE: This collapses Control::Return into the return value. Only use this
/// when the if-statement is truly being used as a pure expression (not when
/// it may contain early returns that need to propagate).
pub(crate) fn exec_if_expr(
    if_stmt: &IfStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let (flow, val) = exec_if_core(if_stmt, env, functions, classes, enums, impl_methods)?;
    match flow {
        Control::Return(v) => Ok(v),
        _ => Ok(val),
    }
}

/// Execute a match statement as an expression, returning the match arm's value.
/// Used for implicit return when match is the last statement in a function.
pub(crate) fn exec_match_expr(
    match_stmt: &MatchStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let (flow, last_val) = exec_match_core(match_stmt, env, functions, classes, enums, impl_methods)?;
    match flow {
        Control::Return(v) => Ok(v),
        Control::Break(..) | Control::Continue(_) => Ok(Value::Nil),
        Control::Next => {
            // Return the implicit value from the match arm
            Ok(last_val.unwrap_or(Value::Nil))
        }
    }
}

#[cfg(test)]
mod if_val_binding_locality_tests {
    use crate::value::{Env, Value};

    /// `Env::insert` alone does NOT mark a name local. This is the trap the
    /// `if val` sites fell into: the identifier read in
    /// `interpreter/expr/literals.rs` prefers `MODULE_GLOBALS` for any name
    /// the frame does not report as local, so an inserted-but-unmarked binding
    /// read back as the module global.
    #[test]
    fn plain_insert_does_not_mark_a_name_local() {
        let mut env = Env::new();
        env.insert("get_value".to_string(), Value::Int(7));
        assert!(
            !env.is_local("get_value"),
            "Env::insert must not silently imply locality; the if val sites are \
             required to call mark_local, and this test pins why"
        );
    }

    /// What every `if val` binding site now does: mark, then insert. The name
    /// must be local so the global-preference branch is skipped and the bound
    /// payload wins.
    #[test]
    fn mark_local_then_insert_makes_the_binding_local() {
        let mut env = Env::new();
        env.mark_local("get_value".to_string());
        env.insert("get_value".to_string(), Value::Int(7));
        assert!(env.is_local("get_value"));
        assert!(matches!(env.get("get_value"), Some(Value::Int(7))));
    }

    /// Reproduce for
    /// doc/08_tracking/bug/implicit_self_field_assignment_still_silent_in_plain_fn_methods_2026-08-31.md
    ///
    /// `exec_method_body` pre-binds every receiver field as a frame local, so
    /// `contains_key` (which is all `is_first_assignment` in
    /// `interpreter/node_exec.rs` ever consulted) reports the field as ALREADY
    /// bound and the bare-`field = ...` trap was skipped for plain `fn`
    /// methods. `is_field_prebind` is the discriminator that restores it.
    /// Before the fix this assertion fails: the pre-bind was indistinguishable
    /// from an ordinary local.
    #[test]
    fn field_prebind_is_distinguishable_from_an_ordinary_local() {
        let mut env = Env::new();
        env.mark_local("flag".to_string());
        env.insert("flag".to_string(), Value::Bool(false));
        env.mark_field_prebind("flag".to_string());
        assert!(env.contains_key("flag"), "the pre-bind is a real binding");
        assert!(
            env.is_field_prebind("flag"),
            "a method-entry field pre-bind must be recognisable, or the bare \
             `field = ...` guard stays dead for plain `fn` methods"
        );
    }

    /// The discriminator must not fire for a genuine local that merely shares a
    /// field's name — otherwise the fix trades a silent no-op for a false
    /// rejection of legal shadowing.
    #[test]
    fn a_genuine_local_declaration_clears_the_field_prebind_flag() {
        let mut env = Env::new();
        env.mark_local("flag".to_string());
        env.insert("flag".to_string(), Value::Bool(false));
        env.mark_field_prebind("flag".to_string());
        // `val flag = ...` inside the method body re-declares the name.
        env.mark_local("flag".to_string());
        env.insert("flag".to_string(), Value::Int(1));
        assert!(!env.is_field_prebind("flag"));

        // Loop variables take the block-local path instead.
        let mut env2 = Env::new();
        env2.mark_local("flag".to_string());
        env2.mark_field_prebind("flag".to_string());
        env2.enter_block_local("flag".to_string());
        assert!(!env2.is_field_prebind("flag"));
    }

    /// `exec_with` must unconditionally exit its `enter_block_local` scope and
    /// restore any shadowed outer binding even when `__exit__` fails or the
    /// `with` body fails.
    #[test]
    fn exec_with_restores_block_local_when_exit_or_body_errors() {
        use super::exec_with;
        use simple_parser::{Node, Parser};
        use std::collections::HashMap;
        use std::sync::Arc;
        let src = "\
class FailExit:
    fn __enter__() -> i64:
        42
    fn __exit__(exc):
        val bad = unknown_exit_symbol
        bad

fn probe():
    with FailExit() as x:
        val y = x
";
        let module = Parser::new(src).parse().expect("parse");
        let mut classes = HashMap::new();
        let mut with_stmt = None;
        for item in &module.items {
            match item {
                Node::Class(c) => {
                    classes.insert(c.name.clone(), Arc::new(c.clone()));
                }
                Node::Function(f) if f.name == "probe" => {
                    for s in &f.body.statements {
                        if let Node::With(w) = s {
                            with_stmt = Some(w.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        let with_stmt = with_stmt.expect("with_stmt");
        let mut env = Env::new();
        env.insert("x".to_string(), Value::Int(99));
        let mut functions = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let err = exec_with(
            &with_stmt,
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        );
        assert!(err.is_err(), "expected __exit__ error");
        assert!(
            !env.is_local("x"),
            "enter_block_local must not leak after __exit__ error"
        );
        assert!(
            matches!(env.get("x"), Some(Value::Int(99))),
            "outer binding `x` must be restored after __exit__ error, got {:?}",
            env.get("x")
        );
    }
}
