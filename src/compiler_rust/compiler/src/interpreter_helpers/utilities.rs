//! Utility functions (index normalization, slicing, control flow, comprehensions, effects, futures)

use std::sync::Arc;
use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{Env, FutureValue, Value};
use simple_parser::ast::{ClassDef, EnumDef, Expr, FunctionDef, Pattern};
use std::collections::HashMap;

use super::super::{evaluate_expr, exec_block, exec_function, Control, Enums, ImplMethods};
use super::collections::iter_to_vec;
use super::patterns::{bind_pattern, collect_pattern_binding_names};

/// Trust `.?`'s own presence decision instead of re-testing the payload's
/// truthiness. `expr.?` (`Expr::ExistsCheck`) already evaluates to "the
/// unwrapped value if present, `Value::Nil` if absent" -- feeding that value
/// back through generic `Value::truthy()` re-decides presence a second time,
/// this time from the *payload's* truthiness, and wrongly rejects
/// `Some(0)`/`Some(false)`/etc. Mirrors N2's `is_condition_present`
/// (interpreter_control.rs, if/elif/while/match-guard sites; see
/// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
/// applied here to comprehension `if` filter conditions.
fn is_condition_present(condition_expr: &Expr, val: &Value) -> bool {
    if matches!(condition_expr, Expr::ExistsCheck(_)) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

pub(crate) fn normalize_index(idx: i64, len: i64) -> i64 {
    if idx < 0 {
        (len + idx).max(0)
    } else {
        idx.min(len)
    }
}

/// Slice a collection with Python-style semantics
pub(crate) fn slice_collection<T: Clone>(items: &[T], start: i64, end: i64, step: i64) -> Vec<T> {
    slice_collection_by(items.len(), |i| items[i].clone(), start, end, step)
}

/// `slice_collection` over an element accessor, so a packed array is sliced
/// element by element instead of through its boxed `Deref` view.
pub(crate) fn slice_collection_by<T>(n: usize, get: impl Fn(usize) -> T, start: i64, end: i64, step: i64) -> Vec<T> {
    let len = n as i64;

    if step > 0 {
        let mut result = Vec::new();
        let mut i = start;
        while i < end && i < len {
            if i >= 0 {
                result.push(get(i as usize));
            }
            i += step;
        }
        result
    } else {
        // Negative step: go backwards
        let mut result = Vec::new();
        let actual_start = if start == 0 { len - 1 } else { start.min(len - 1) };
        let actual_end = if end == len { -1 } else { end };
        let mut i = actual_start;
        while i > actual_end && i >= 0 {
            if (i as usize) < n {
                result.push(get(i as usize));
            }
            i += step;
        }
        result
    }
}

/// Convert a Control result to a Value result for function return.
/// This is used by multiple interpreter modules to handle function return values.
pub(crate) fn control_to_value(result: Result<Control, CompileError>) -> Result<Value, CompileError> {
    match result {
        Ok(Control::Return(v)) => Ok(v),
        Ok(Control::Next) => Ok(Value::Nil),
        Ok(Control::Break(..)) => {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help("break can only be used inside a loop");
            Err(CompileError::semantic_with_context(
                "break outside loop".to_string(),
                ctx,
            ))
        }
        Ok(Control::Continue(_)) => {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help("continue can only be used inside a loop");
            Err(CompileError::semantic_with_context(
                "continue outside loop".to_string(),
                ctx,
            ))
        }
        Err(e) => Err(e),
    }
}

/// Iterate over items with pattern binding and optional condition filtering,
/// running `body` on each accepted item's scope BEFORE the next item is bound
/// or filtered (per-item order: filter(1), body(1), filter(2), body(2), ...),
/// matching the pure-Simple desugar and the JIT. Used by both ListComprehension
/// and DictComprehension. Each item gets a child env clone, so the loop
/// variable never leaks, and its names are marked local so they shadow a
/// same-named module global (the identifier read otherwise prefers
/// MODULE_GLOBALS for non-local names).
/// Bug: doc/08_tracking/bug/seed_interp_list_comprehension_eval_order_and_shadow_2026-11-06.md
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn comprehension_for_each<F>(
    iterable: &Value,
    pattern: &Pattern,
    condition: &Option<Box<Expr>>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    mut body: F,
) -> Result<(), CompileError>
where
    F: FnMut(
        &mut Env,
        &mut HashMap<String, Arc<FunctionDef>>,
        &mut HashMap<String, Arc<ClassDef>>,
    ) -> Result<(), CompileError>,
{
    let items = iter_to_vec(iterable)?;
    let mut names = Vec::new();
    collect_pattern_binding_names(pattern, &mut names);

    for item in items {
        // Create a new scope with the pattern binding; discard any outer
        // local-`use` metadata on the clone BEFORE binding so `mark_local`
        // never flushes a comprehension item into an outer module global.
        let mut inner_env = env.clone();
        for name in &names {
            inner_env.discard_local_use_override(name);
        }
        if !bind_pattern(pattern, &item, &mut inner_env) {
            continue;
        }
        for name in &names {
            inner_env.mark_local(name.clone());
        }

        // Check condition if present
        if let Some(cond) = condition {
            let cond_val = evaluate_expr(cond, &mut inner_env, functions, classes, enums, impl_methods)?;
            if !is_condition_present(cond, &cond_val) {
                continue;
            }
        }

        body(&mut inner_env, functions, classes)?;
    }

    Ok(())
}

// ============================================================================
// Effect management helpers
// ============================================================================

/// Execute a closure with the given function's effect context.
/// Saves the current effects, sets the function's effects if present,
/// executes the closure, and restores the previous effects.
pub(crate) fn with_effect_context<F, T>(func_effects: &[simple_parser::ast::Effect], f: F) -> T
where
    F: FnOnce() -> T,
{
    use crate::effects::{restore_effects, set_current_effects};

    // Only change context if function has explicit effects
    if func_effects.is_empty() {
        return f();
    }

    let prev_effects = set_current_effects(func_effects);
    let result = f();
    restore_effects(prev_effects);
    result
}

// ============================================================================
// Async execution helpers (reduce duplication in spawn_isolated, async, pool.submit)
// ============================================================================

/// Cloned interpreter context for async execution.
/// Used to pass execution context across thread boundaries.
#[derive(Clone)]
struct ClonedContext {
    functions: HashMap<String, Arc<FunctionDef>>,
    classes: HashMap<String, Arc<ClassDef>>,
    enums: Enums,
    impl_methods: ImplMethods,
}

impl ClonedContext {
    /// Clone context from references
    fn from_refs(
        functions: &mut HashMap<String, Arc<FunctionDef>>,
        classes: &mut HashMap<String, Arc<ClassDef>>,
        enums: &Enums,
        impl_methods: &ImplMethods,
    ) -> Self {
        Self {
            functions: functions.clone(),
            classes: classes.clone(),
            enums: enums.clone(),
            impl_methods: impl_methods.clone(),
        }
    }
}

/// Execute a callable (Function or Lambda) with a single argument.
/// If base_env is provided, it's used as the base environment (for spawn_isolated).
/// Otherwise, the callable's captured_env is used (for pool.submit).
/// Returns Ok(value) or Err(error_message).
fn execute_callable_with_arg(
    callable: Value,
    arg: Value,
    base_env: Option<&Env>,
    ctx: &mut ClonedContext,
) -> Result<Value, String> {
    match callable {
        Value::Function {
            ref def,
            ref captured_env,
            ..
        } => {
            // Use base_env if provided (spawn_isolated), otherwise use captured_env (pool.submit)
            let mut local_env = base_env.cloned().unwrap_or_else(|| Env::clone(captured_env));
            if let Some(first_param) = def.params.first() {
                local_env.mark_local(first_param.name.clone());
                local_env.insert(first_param.name.clone(), arg);
            }
            match exec_block(
                &def.body,
                &mut local_env,
                &mut ctx.functions,
                &mut ctx.classes,
                &ctx.enums,
                &ctx.impl_methods,
            ) {
                Ok(Control::Return(v)) => Ok(v),
                Ok(_) => Ok(Value::Nil),
                Err(e) => Err(format!("{:?}", e)),
            }
        }
        Value::Lambda {
            ref params,
            ref body,
            ref env,
        } => {
            // For lambdas, always use the captured env (they are closures)
            let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(env);
            let mut local_env = super::lambda_body::bind_lambda_params(
                env,
                params,
                &[arg],
                &mut ctx.functions,
                &mut ctx.classes,
                &ctx.enums,
                &ctx.impl_methods,
            ).map_err(|e| format!("{:?}", e))?;
            super::lambda_body::eval_lambda_body(
                body,
                params.return_type(),
                &mut local_env,
                &mut ctx.functions,
                &mut ctx.classes,
                &ctx.enums,
                &ctx.impl_methods,
            )
            .map_err(|e| format!("{:?}", e))
        }
        _ => Err("expected a function or lambda".into()),
    }
}

/// Create a FutureValue that executes a callable with an argument.
/// Uses the callable's captured environment.
/// Clones all necessary context for thread-safe execution.
pub(crate) fn spawn_future_with_callable(
    callable: Value,
    arg: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> FutureValue {
    let mut ctx = ClonedContext::from_refs(functions, classes, enums, impl_methods);
    FutureValue::new(move || execute_callable_with_arg(callable, arg, None, &mut ctx))
}

/// Create a FutureValue that executes a callable with an argument and outer environment.
/// Uses the outer environment as the base (for spawn_isolated semantics).
/// Clones all necessary context for thread-safe execution.
pub(crate) fn spawn_future_with_callable_and_env(
    callable: Value,
    arg: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> FutureValue {
    let mut env_clone = env.clone();
    let mut ctx = ClonedContext::from_refs(functions, classes, enums, impl_methods);
    FutureValue::new(move || execute_callable_with_arg(callable, arg, Some(&env_clone), &mut ctx))
}

/// Create a FutureValue that evaluates an expression.
/// Clones all necessary context for thread-safe execution.
pub(crate) fn spawn_future_with_expr(
    expr: Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> FutureValue {
    let mut env_clone = env.clone();
    let mut ctx = ClonedContext::from_refs(functions, classes, enums, impl_methods);
    FutureValue::new(move || {
        evaluate_expr(
            &expr,
            &mut env_clone,
            &mut ctx.functions,
            &mut ctx.classes,
            &ctx.enums,
            &ctx.impl_methods,
        )
        .map_err(|e| format!("{:?}", e))
    })
}

// Lane C10 regression coverage: comprehension `if` filter conditions must
// trust `.?`'s own presence decision instead of re-testing the unwrapped
// payload's truthiness. See
// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md
// ("Known follow-up") and N2's `is_condition_present` (interpreter_control.rs).
#[cfg(test)]
mod is_condition_present_tests {
    use super::*;

    fn exists_check_cond() -> Expr {
        Expr::ExistsCheck(Box::new(Expr::Identifier("x".to_string())))
    }

    #[test]
    fn trusts_exists_check_presence_for_falsy_payload() {
        // `[x for x in opts if x.?]` must keep a `Some(0)` item.
        let cond = exists_check_cond();
        assert!(is_condition_present(&cond, &Value::Int(0)));
        assert!(is_condition_present(&cond, &Value::Bool(false)));
    }

    #[test]
    fn trusts_exists_check_absence_for_nil() {
        let cond = exists_check_cond();
        assert!(!is_condition_present(&cond, &Value::Nil));
    }

    #[test]
    fn falls_back_to_generic_truthy_for_non_exists_check() {
        let cond = Expr::Integer(0);
        assert!(!is_condition_present(&cond, &Value::Int(0)));
        assert!(is_condition_present(&cond, &Value::Int(1)));
    }
}
