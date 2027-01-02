//! Collection operations (map, filter, reduce, etc.)

use std::borrow::Cow;
use std::sync::Arc;
use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{Env, LambdaParams, Value, BUILTIN_RANGE};
use simple_parser::ast::{ClassDef, EnumDef, Expr, FunctionDef, LambdaParam, Pattern};
use std::collections::HashMap;

use super::super::{evaluate_expr, exec_function, Control, Enums, ImplMethods};
use super::lambda_body::{bind_lambda_params, eval_lambda_body};
use super::args::apply_lambda_to_vec;
use super::patterns::bind_pattern;
use crate::interpreter::interpreter_call::exec_function_with_values;

pub(crate) fn eval_array_map(
    arr: &[Value],
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let results = apply_lambda_to_vec(arr, &func, functions, classes, enums, impl_methods)?;
    Ok(Value::array(results))
}

/// Trust `.?`'s own presence decision instead of re-testing the payload's
/// truthiness. `expr.?` (`Expr::ExistsCheck`) already evaluates to "the
/// unwrapped value if present, `Value::Nil` if absent" -- feeding that value
/// back through generic `Value::truthy()` re-decides presence a second time,
/// this time from the *payload's* truthiness, and wrongly rejects
/// `Some(0)`/`Some(false)`/etc. Mirrors N2's `is_condition_present`
/// (interpreter_control.rs, if/elif/while/match-guard sites; see
/// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
/// applied here to lambda-predicate bodies (filter/find/any/all/dict-filter).
fn is_condition_present(condition_expr: &Expr, val: &Value) -> bool {
    if matches!(condition_expr, Expr::ExistsCheck(_)) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

/// Setup environment with single parameter binding for a lambda
fn bind_lambda_param(
    captured: &Env,
    params: &LambdaParams,
    value: &Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Env, CompileError> {
    let args = std::slice::from_ref(value);
    bind_lambda_params(captured, params, args, functions, classes, enums, impl_methods)
}

/// Helper for array predicate operations (filter, find, any, all)
fn with_lambda_predicate<F>(func: Value, operation: &str, mut process: F) -> Result<Value, CompileError>
where
    F: FnMut(&LambdaParams, &Expr, &Env) -> Result<Value, CompileError>,
{
    if let Value::Lambda {
        params,
        body,
        env: captured,
    } = func
    {
        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
        process(&params, &body, &captured)
    } else {
        Err(crate::error::factory::expects_lambda(operation))
    }
}

/// Array filter: keep elements where lambda/function returns truthy
pub(crate) fn eval_array_filter(
    arr: &[Value],
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    match func {
        Value::Function {
            ref def,
            ref captured_env,
            ..
        } => {
            let mut results = Vec::new();
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut call_env = Env::clone(captured_env);
                let val = exec_function_with_values(
                    def,
                    std::slice::from_ref(item),
                    &mut call_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if val.truthy() {
                    results.push(item.clone());
                }
            }
            Ok(Value::array(results))
        }
        _ => with_lambda_predicate(func, "filter", |params, body, captured| {
            let mut results = Vec::new();
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut local_env = bind_lambda_param(captured, params, item, functions, classes, enums, impl_methods)?;
                let pred_val = eval_lambda_body(body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)?;
                if is_condition_present(body, &pred_val) {
                    results.push(item.clone());
                }
            }
            Ok(Value::array(results))
        }),
    }
}

/// Array reduce: fold over elements with accumulator
pub(crate) fn eval_array_reduce(
    arr: &[Value],
    init: Value,
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    match func {
        Value::Function {
            ref def,
            ref captured_env,
            ..
        } => {
            let mut acc = init;
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut call_env = Env::clone(captured_env);
                acc = exec_function_with_values(
                    def,
                    &[acc, item.clone()],
                    &mut call_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
            }
            Ok(acc)
        }
        Value::Lambda {
            params,
            body,
            env: captured,
        } => {
            let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
            let mut acc = init;
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut local_env = if params.len() >= 2 {
                    bind_lambda_params(
                        &captured,
                        &params,
                        &[acc, item.clone()],
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?
                } else {
                    bind_lambda_params(
                        &captured,
                        &params,
                        std::slice::from_ref(item),
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?
                };
                acc = eval_lambda_body(&body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)?;
            }
            Ok(acc)
        }
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                .with_help("reduce requires a lambda expression or named function as argument");
            Err(CompileError::semantic_with_context(
                "reduce expects lambda or function argument".to_string(),
                ctx,
            ))
        }
    }
}

/// Array find: return first element where lambda/function is truthy
pub(crate) fn eval_array_find(
    arr: &[Value],
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    match func {
        Value::Function {
            ref def,
            ref captured_env,
            ..
        } => {
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut call_env = Env::clone(captured_env);
                let val = exec_function_with_values(
                    def,
                    std::slice::from_ref(item),
                    &mut call_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if val.truthy() {
                    return Ok(item.clone());
                }
            }
            Ok(Value::Nil)
        }
        _ => with_lambda_predicate(func, "find", |params, body, captured| {
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut local_env = bind_lambda_param(captured, params, item, functions, classes, enums, impl_methods)?;
                let pred_val = eval_lambda_body(body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)?;
                if is_condition_present(body, &pred_val) {
                    return Ok(item.clone());
                }
            }
            Ok(Value::Nil)
        }),
    }
}

/// Array any: return true if any element satisfies lambda/function
pub(crate) fn eval_array_any(
    arr: &[Value],
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    match func {
        Value::Function {
            ref def,
            ref captured_env,
            ..
        } => {
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut call_env = Env::clone(captured_env);
                let val = exec_function_with_values(
                    def,
                    std::slice::from_ref(item),
                    &mut call_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if val.truthy() {
                    return Ok(Value::Bool(true));
                }
            }
            Ok(Value::Bool(false))
        }
        _ => with_lambda_predicate(func, "any", |params, body, captured| {
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut local_env = bind_lambda_param(captured, params, item, functions, classes, enums, impl_methods)?;
                let pred_val = eval_lambda_body(body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)?;
                if is_condition_present(body, &pred_val) {
                    return Ok(Value::Bool(true));
                }
            }
            Ok(Value::Bool(false))
        }),
    }
}

/// Array all: return true if all elements satisfy lambda/function
pub(crate) fn eval_array_all(
    arr: &[Value],
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    match func {
        Value::Function {
            ref def,
            ref captured_env,
            ..
        } => {
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut call_env = Env::clone(captured_env);
                let val = exec_function_with_values(
                    def,
                    std::slice::from_ref(item),
                    &mut call_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                if !val.truthy() {
                    return Ok(Value::Bool(false));
                }
            }
            Ok(Value::Bool(true))
        }
        _ => with_lambda_predicate(func, "all", |params, body, captured| {
            for item in arr {
                crate::interpreter::check_execution_limit()?;
                let mut local_env = bind_lambda_param(captured, params, item, functions, classes, enums, impl_methods)?;
                let pred_val = eval_lambda_body(body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)?;
                if !is_condition_present(body, &pred_val) {
                    return Ok(Value::Bool(false));
                }
            }
            Ok(Value::Bool(true))
        }),
    }
}

/// Helper for dict operations with lambda
fn with_dict_lambda<F>(func: Value, operation: &str, process: F) -> Result<Value, CompileError>
where
    F: FnOnce(&LambdaParams, &Expr, &Env) -> Result<Value, CompileError>,
{
    if let Value::Lambda {
        params,
        body,
        env: captured,
    } = func
    {
        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
        process(&params, &body, &captured)
    } else {
        Err(crate::error::factory::expects_lambda(operation))
    }
}

/// Dict map_values: apply lambda to each value
pub(crate) fn eval_dict_map_values(
    map: &crate::value::DictMap,
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    with_dict_lambda(func, "map_values", |params, body, captured| {
        let mut new_map = crate::value::DictMap::new();
        for (k, v) in map {
            crate::interpreter::check_execution_limit()?;
            let mut local_env = bind_lambda_param(
                captured,
                params,
                Value::dict_entry_value_ref(v),
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let new_val = eval_lambda_body(body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)?;
            new_map.insert(k.clone(), Value::rewrap_dict_entry(v, new_val));
        }
        Ok(Value::Dict(Arc::new(new_map)))
    })
}

/// Dict filter: keep entries where lambda returns truthy
pub(crate) fn eval_dict_filter(
    map: &crate::value::DictMap,
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    with_dict_lambda(func, "filter", |params, body, captured| {
        let mut new_map = crate::value::DictMap::new();
        for (k, v) in map {
            crate::interpreter::check_execution_limit()?;
            let mut local_env = if params.len() >= 2 {
                bind_lambda_params(
                    captured,
                    params,
                    &[ Value::dict_entry_key_for_iteration(v, k), Value::dict_entry_value_for_iteration(v), ],
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?
            } else {
                bind_lambda_params(
                    captured,
                    params,
                    &[Value::dict_entry_value_for_iteration(v)],
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?
            };
            let pred_val = eval_lambda_body(body, params.return_type(), &mut local_env, functions, classes, enums, impl_methods)?;
            if is_condition_present(body, &pred_val) {
                new_map.insert(k.clone(), v.clone());
            }
        }
        Ok(Value::Dict(Arc::new(new_map)))
    })
}

/// Dict `for_each`/`each`: invoke the lambda once per entry for its side
/// effects, discarding the result. Returns the receiver unchanged so the call
/// can sit in expression position.
///
/// Visits entries in `dict_entries_ordered` order — the SAME order as
/// `for (k, v) in dict`, `keys()`, `values()` and `entries()` — so a traversal
/// written with `for_each` and one written with a `for` loop agree. Keys are
/// recovered through `dict_entry_key_for_iteration`, so a composite
/// (struct/enum/tuple) key arrives as the original value rather than the
/// internal map string, matching `entries()`.
/// Unlike `filter`/`map_values`, which build a NEW collection from each
/// lambda's return value, `for_each` exists ONLY for its side effects — the
/// canonical use is accumulating into a variable of the enclosing scope
/// (`map.for_each(\k, v: total = total + v)`). Evaluating the body against a
/// CLONE of the lambda's captured env, the way the pure `filter`/`map_values`
/// helpers do, would discard exactly that accumulation and make every such
/// call a silent no-op. So the body runs against the CALLER's `env`, with the
/// parameter names bound for the duration of each entry and restored
/// afterwards, so an assignment inside the body lands where the author wrote
/// it. Captured names the caller's scope does not already define are layered
/// in temporarily and removed again, so a capture cannot leak out of the call.
pub(crate) fn eval_dict_for_each(
    map: &crate::value::DictMap,
    func: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let (params, body, captured) = match func {
        Value::Lambda { params, body, env } => (params, body, env),
        _ => return Err(crate::error::factory::expects_lambda("for_each")),
    };
    let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);

    // Layer in captured names the caller's scope does not already bind, so the
    // body can still READ its closure environment. A name the caller already
    // binds is deliberately NOT shadowed — the caller's binding is the one an
    // assignment in the body must reach.
    let mut injected: Vec<String> = Vec::new();
    for (name, value) in captured.iter() {
        if env.get(name).is_none() {
            env.insert(name.clone(), value.clone());
            injected.push(name.clone());
        }
    }

    let bound: Vec<String> = params.to_vec();
    // Remember what the parameter names meant before the call (including
    // outer local-`use` metadata) so the binding cannot outlive the traversal
    // and satisfies `is_active_user_local` inside it.
    let saved: Vec<crate::interpreter::ScopedUserShadow> = bound
        .iter()
        .map(|n| crate::interpreter::capture_scoped_user_shadow(n.clone(), env))
        .collect();

    let result = (|| -> Result<(), CompileError> {
        for (k, stored) in crate::value::dict_entries_ordered(map) {
            crate::interpreter::check_execution_limit()?;
            // A two-param lambda takes (key, value); a one-param lambda takes
            // the value alone, matching `filter`/`map_values` above.
            if params.len() >= 2 {
                env.insert(params[0].clone(), Value::dict_entry_key_for_iteration(stored, k));
                env.insert(params[1].clone(), Value::dict_entry_value_for_iteration(stored));
                for (i, extra) in params.iter().enumerate().skip(2) {
                    let val = match params.default_of(i) {
                        Some(default) => eval_lambda_body(default, None, env, functions, classes, enums, impl_methods)?,
                        None => Value::Nil,
                    };
                    env.insert(extra.clone(), val);
                }
            } else if let Some(param) = params.first() {
                env.insert(param.clone(), Value::dict_entry_value_for_iteration(stored));
            }
            // A MULTI-LINE lambda body parses to `Expr::DoBlock` (see
            // parser `parse_lambda_body`), and evaluating a `DoBlock` as an
            // expression yields an unforced `Value::BlockClosure`
            // (interpreter/expr/control.rs) rather than running it — so the
            // body's statements would never execute and the traversal would be
            // a silent no-op. Execute the statements directly against `env`
            // instead. A single-line body is an ordinary expression.
            match body.as_ref() {
                Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => {
                    for node in nodes {
                        crate::interpreter::exec_node(node, env, functions, classes, enums, impl_methods)?;
                    }
                }
                other => {
                    evaluate_expr(other, env, functions, classes, enums, impl_methods)?;
                }
            }
        }
        Ok(())
    })();

    // Restore on BOTH the success and the error path — an error mid-traversal
    // must not leave the caller's scope carrying the loop variables.
    crate::interpreter::restore_scoped_user_shadows(saved, env);
    for name in injected {
        env.remove(&name);
    }
    result?;
    Ok(Value::Dict(Arc::new(map.clone())))
}

// === Helper functions for comprehensions and slicing ===

// Option and Result helpers from a separate module
#[path = "../interpreter_helpers_option_result.rs"]
mod interpreter_helpers_option_result;
pub(crate) use interpreter_helpers_option_result::*;

/// Convert a value to an iterable vector (for comprehensions)
pub(crate) fn iter_to_vec(val: &Value) -> Result<Vec<Value>, CompileError> {
    // `List<T>` is a plain class whose payload is the `items` array.
    if val.aggregate_class() == Some("List") {
        if let Some(items @ (Value::Array(_) | Value::FrozenArray(_))) = val.aggregate_field("items") {
            return iter_to_vec(&items);
        }
    }
    match val {
        Value::Array(arr) => Ok(arr.to_vec()),
        Value::FrozenArray(arr) => Ok(arr.to_vec()),
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Ok(Value::byte_array_values(bytes)),
        Value::FixedSizeArray { data, .. } => Ok(data.clone()),
        Value::Tuple(tup) => Ok(tup.clone()),
        Value::Str(s) => Ok(s.chars().map(|c| Value::text(c.to_string())).collect()),
        // Generator functions (`gen f(): yield ...`) evaluate eagerly: calling
        // them returns a Value::Generator holding all yielded values. Iterating
        // it (e.g. `for x in counter()`) drains the collected yields in order.
        // Mirrors block_execution::get_iterator_values so module-scope and
        // function-body for-loops behave identically.
        Value::Generator(gen) => Ok(gen.collect_remaining()),
        // Recover the original (key, value) pair for each entry. Scalar
        // (self-describing) keys keep today's behavior exactly
        // (`Value::text(k)`); composite keys (struct/enum/tuple/array) yield
        // the real original key instead of the internal map string, fixing
        // the type corruption in dict_struct_key_iteration_single_entry_2026-06-13.
        // Sorted-by-key canonical order, matching `keys()`/`values()`/`entries()`
        // -- `for (k, v) in dict` must visit entries in the same order those do.
        Value::Dict(map) => {
            // A layered module value iterates its whole visible surface.
            let is_namespace = crate::interpreter::is_module_namespace_dict(map);
            let flat = crate::interpreter::module_dict_flat(map);
            let map = flat.as_ref().unwrap_or(map);
            if is_namespace {
                crate::interpreter::interpreter_call::gate_namespace_private_entries(map)?;
            }
            Ok(crate::value::dict_entries_ordered(map)
            .into_iter()
            .map(|(k, v)| {
                Value::Tuple(vec![
                    Value::dict_entry_key_for_iteration(v, k),
                    Value::dict_entry_value_for_iteration(v),
                ])
            })
            .collect())
        }
        Value::FrozenDict(map) => Ok(crate::value::dict_entries_ordered(map)
            .into_iter()
            .map(|(k, v)| {
                Value::Tuple(vec![
                    Value::dict_entry_key_for_iteration(v, k),
                    Value::dict_entry_value_for_iteration(v),
                ])
            })
            .collect()),
        Value::Object { class, fields } if class == BUILTIN_RANGE => {
            // Range object (handles both signed i64 and unsigned u64 bounds)
            if !fields.contains_key("end") {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_OPERATION)
                    .with_help("give the range an end, or use it in a `for` loop that breaks");
                return Err(CompileError::semantic_with_context(
                    "cannot collect the values of a range without an end".to_string(),
                    ctx,
                ));
            }
            Ok(range_fields_values(fields))
        }
        other => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("iteration requires array, tuple, dict, string, or range types");
            Err(CompileError::semantic_with_context(
                format!("cannot iterate over this type: {other:?}"),
                ctx,
            ))
        }
    }
}

/// The values a `for` loop over `1..` visits, one at a time: such a range has
/// no end to collect up to. `None` for everything else, also for a range with
/// an end, which the callers collect as before.
/// Bug: seed_empty_accessor_reads_zero_and_index_pop_refused_2026-12-24.
pub(crate) fn open_range_values(iterable: &Value) -> Option<Box<dyn Iterator<Item = Value>>> {
    let Value::Object { class, fields } = iterable else {
        return None;
    };
    if class != BUILTIN_RANGE || fields.contains_key("end") {
        return None;
    }
    let step = match fields.get("step").and_then(|v| v.as_int().ok()) {
        None | Some(0) => 1,
        Some(step) => step,
    };
    Some(match fields.get("start") {
        Some(Value::UInt { value, width }) => {
            let (width, max) = (*width, if *width >= 64 { u64::MAX } else { (1u64 << *width) - 1 });
            let next = move |n: &u64| n.checked_add_signed(step).filter(|n| *n <= max);
            Box::new(std::iter::successors(Some(*value), next).map(move |value| Value::UInt { value, width }))
        }
        start => {
            let start = start.and_then(|v| v.as_int().ok()).unwrap_or(0);
            Box::new(std::iter::successors(Some(start), move |n| n.checked_add(step)).map(Value::Int))
        }
    })
}

/// Materialise a range object from its `fields` map, preserving unsigned
/// `Value::UInt` endpoints (including `u64` values >= 2^63) via `i128`
/// comparisons and stepping so high-bit unsigned bounds never wrap negative.
pub(crate) fn range_fields_values(fields: &HashMap<String, Value>) -> Vec<Value> {
    let start_val = fields.get("start");
    let end_val = fields.get("end");
    let inclusive = fields.get("inclusive").map(|v| v.truthy()).unwrap_or(false);
    let step = fields.get("step").and_then(|v| v.as_int().ok()).unwrap_or(1);
    let unsigned_width = match (start_val, end_val) {
        (Some(Value::UInt { width: w1, .. }), Some(Value::UInt { width: w2, .. })) => Some((*w1).max(*w2)),
        (Some(Value::UInt { width, .. }), _) | (_, Some(Value::UInt { width, .. })) => Some(*width),
        _ => None,
    };
    let Some(width) = unsigned_width else {
        let start = start_val.and_then(|v| v.as_int().ok()).unwrap_or(0);
        let end = end_val.and_then(|v| v.as_int().ok()).unwrap_or(0);
        return range_object_values(start, end, inclusive, step);
    };
    let to_i128 = |v: Option<&Value>| -> i128 {
        match v {
            Some(Value::UInt { value, .. }) => i128::from(*value),
            Some(Value::Int(n)) => i128::from(*n),
            Some(other) => i128::from(other.as_int().unwrap_or(0)),
            None => 0,
        }
    };
    let start = to_i128(start_val);
    let end = to_i128(end_val);
    let step = i128::from(if step == 0 { 1 } else { step });
    let mut values = Vec::new();
    let mut i = start;
    let max_for_width: i128 = if width >= 64 { i128::from(u64::MAX) } else { (1i128 << width) - 1 };
    let make_val = |n: i128| -> Value {
        if n >= 0 && n <= max_for_width {
            Value::UInt { value: n as u64, width }
        } else if n > i128::from(i64::MAX) && n <= i128::from(u64::MAX) {
            Value::UInt { value: n as u64, width: 64 }
        } else {
            Value::Int(n as i64)
        }
    };
    if step > 0 {
        while if inclusive { i <= end } else { i < end } {
            values.push(make_val(i));
            i += step;
        }
    } else {
        while if inclusive { i >= end } else { i > end } {
            values.push(make_val(i));
            i += step;
        }
    }
    values
}

/// Materialise a range object's integer sequence, honouring an optional `step`.
///
/// A missing `step` field means 1 (every range literal `a..b` / `a..=b`).
/// `range(start, end, step)` stores an explicit, possibly negative, step; a
/// zero step is rejected at construction, so it is treated as 1 here.
pub(crate) fn range_object_values(start: i64, end: i64, inclusive: bool, step: i64) -> Vec<Value> {
    let step = if step == 0 { 1 } else { step };
    let mut values = Vec::new();
    let mut i = start;
    if step > 0 {
        while if inclusive { i <= end } else { i < end } {
            values.push(Value::Int(i));
            match i.checked_add(step) {
                Some(next) => i = next,
                None => break,
            }
        }
    } else {
        while if inclusive { i >= end } else { i > end } {
            values.push(Value::Int(i));
            match i.checked_add(step) {
                Some(next) => i = next,
                None => break,
            }
        }
    }
    values
}

/// Helper for binding sequence patterns (Tuple and Array) during comprehensions
pub(crate) fn bind_sequence_pattern(value: &Value, patterns: &[Pattern], env: &mut Env, allow_tuple: bool) -> bool {
    let values: Cow<'_, [Value]> = match value {
        Value::Tuple(vals) if allow_tuple => Cow::Borrowed(vals.as_slice()),
        Value::Array(vals) | Value::FrozenArray(vals) => Cow::Borrowed(vals.as_slice()),
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Cow::Owned(Value::byte_array_values(bytes)),
        _ => return false,
    };

    if patterns.len() != values.len() {
        return false;
    }

    for (pat, val) in patterns.iter().zip(values.iter()) {
        if !bind_pattern(pat, val, env) {
            return false;
        }
    }
    true
}

// Lane C10 regression coverage: filter/find/any/all/dict-filter lambda
// predicates must trust `.?`'s own presence decision instead of re-testing
// the unwrapped payload's truthiness. See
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
        // A filter/find/any/all predicate lambda body of literally `|x| x.?`
        // on a `Some(0)` item must keep the item (present), not drop it.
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

#[cfg(test)]
mod iter_to_vec_list_tests {
    use super::*;

    // Regression for interp_for_over_list_generic_2026-07-02 after the
    // 2026-11-04 ClassInstance storage flip: a `List<T>` value is a
    // `Value::ClassInstance` (not `Value::Object`) whose payload is the plain
    // `items` array. Iteration must yield those elements -- the defect raised
    // "cannot iterate over this type: ClassInstance" on the interpreter lane.
    // Acceptance spec: test/01_unit/compiler/interpreter/for_over_list_class_spec.spl.
    #[test]
    fn iter_to_vec_iterates_class_instance_list_items() {
        let items = Value::array(vec![Value::Int(1), Value::Int(2), Value::Int(4)]);
        let mut fields = HashMap::new();
        fields.insert("items".to_string(), items);
        let list = Value::aggregate("List".to_string(), fields, false);
        assert!(
            matches!(list, Value::ClassInstance(_)),
            "List aggregate should use ClassInstance storage by default (2026-11-04 flip)"
        );

        let values = iter_to_vec(&list).expect("List<T> ClassInstance must be iterable");
        assert_eq!(values, vec![Value::Int(1), Value::Int(2), Value::Int(4)]);
    }

    #[test]
    fn iter_to_vec_rejects_non_list_class_instance() {
        let mut fields = HashMap::new();
        fields.insert("v".to_string(), Value::Int(1));
        let other = Value::aggregate("Widget".to_string(), fields, false);
        assert!(
            iter_to_vec(&other).is_err(),
            "an arbitrary ClassInstance is not iterable"
        );
    }

    #[test]
    fn range_fields_values_handles_u64_above_i64_max() {
        let empty = super::super::objects::create_range_object_values(
            Some(Value::UInt {
                value: u64::MAX,
                width: 64,
            }),
            Some(Value::UInt { value: 3, width: 64 }),
            simple_parser::ast::RangeBound::Exclusive,
        );
        assert_eq!(iter_to_vec(&empty).unwrap(), Vec::<Value>::new());

        let top_excl = super::super::objects::create_range_object_values(
            Some(Value::UInt {
                value: u64::MAX - 2,
                width: 64,
            }),
            Some(Value::UInt {
                value: u64::MAX,
                width: 64,
            }),
            simple_parser::ast::RangeBound::Exclusive,
        );
        assert_eq!(
            iter_to_vec(&top_excl).unwrap(),
            vec![
                Value::UInt {
                    value: u64::MAX - 2,
                    width: 64
                },
                Value::UInt {
                    value: u64::MAX - 1,
                    width: 64
                },
            ]
        );

        let top_incl = super::super::objects::create_range_object_values(
            Some(Value::UInt {
                value: u64::MAX - 1,
                width: 64,
            }),
            Some(Value::UInt {
                value: u64::MAX,
                width: 64,
            }),
            simple_parser::ast::RangeBound::Inclusive,
        );
        assert_eq!(
            iter_to_vec(&top_incl).unwrap(),
            vec![
                Value::UInt {
                    value: u64::MAX - 1,
                    width: 64
                },
                Value::UInt {
                    value: u64::MAX,
                    width: 64
                },
            ]
        );
    }
}
