//! Argument evaluation utilities

use std::sync::Arc;
use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{Env, Value};
use simple_parser::ast::{ClassDef, EnumDef, Expr, FunctionDef};
use std::collections::HashMap;

use super::super::{evaluate_expr, Enums, ImplMethods};
use crate::interpreter::interpreter_call::exec_function_with_values;

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn eval_arg(
    args: &[simple_parser::ast::Argument],
    idx: usize,
    default: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let value = args
        .get(idx)
        .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
        .transpose()?
        .unwrap_or(default);
    // Builtin higher-order methods (`map`, `filter`, `reduce`, `sort_by`,
    // `Option.map`, `Dict.filter`, etc.) invoke the evaluated callable without
    // going through `exec_function`'s publish step. Publish frame global writes
    // here only when the evaluated argument is actually a callable, so plain
    // field/index arguments like `xs.contains(row.key)` pay zero publish cost.
    if env.nonlocal_overlay_len() != 0
        && matches!(
            value,
            Value::Lambda { .. } | Value::BlockClosure { .. } | Value::Function { .. } | Value::NativeFunction(_)
        )
    {
        crate::interpreter::interpreter_call::publish_before_block_clone(env);
    }
    Ok(value)
}

/// Evaluate an argument as i64 with default
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn eval_arg_int(
    args: &[simple_parser::ast::Argument],
    idx: usize,
    default: i64,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<i64, CompileError> {
    eval_arg(
        args,
        idx,
        Value::Int(default),
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )?
    .as_int()
}

/// Evaluate an argument as usize with default
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn eval_arg_usize(
    args: &[simple_parser::ast::Argument],
    idx: usize,
    default: usize,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<usize, CompileError> {
    // Saturate negatives to 0 rather than letting `as usize` wrap them.
    // A bare `as usize` turned `-5` into 18446744073709551611, which every
    // caller then treated as a real length: `"ab".pad_left(-5)` reached
    // `repeat_n(pad_char, huge)` and PANICKED the interpreter with "capacity
    // overflow". Every caller passes a count or a width, so a negative argument
    // means "none". An index does not come through here: 0 is the first element.
    let raw = eval_arg_int(args, idx, default as i64, env, functions, classes, enums, impl_methods)?;
    Ok(if raw < 0 { 0 } else { raw as usize })
}

/// `raw` counted from the end when it is negative. A position before the first
/// element wraps to a number that no container length reaches.
pub(crate) fn counted_from_end(raw: i64, len: usize) -> usize {
    (if raw < 0 { len as i64 + raw } else { raw }) as usize
}

/// The error of a read or write outside a container of `len` elements.
pub(crate) fn index_out_of_bounds(index: i64, len: usize) -> CompileError {
    CompileError::semantic_with_context(
        format!("array index out of bounds: index is {index} but length is {len}"),
        ErrorContext::new()
            .with_code(codes::INDEX_OUT_OF_BOUNDS)
            .with_help("use push(..) to add an element"),
    )
}

/// The element that `xs[raw] = v` writes: the one that `xs[raw]` reads.
pub(crate) fn write_index(raw: i64, len: usize) -> Result<usize, CompileError> {
    let idx = counted_from_end(raw, len);
    if idx < len {
        Ok(idx)
    } else {
        Err(index_out_of_bounds(raw, len))
    }
}

/// Resolve an evaluated index value for an array/byte-array store (`xs[i] = v`).
///
/// Rejects non-integers (`bool`, `f64`, `f32`, `text`, structs, enums, `nil`)
/// with the same `"must be an integer"` contract as the compiled MIR lane,
/// never lets an unsigned `Value::UInt` wrap to a negative count-from-end, and
/// bounds-checks against `len`.
///
/// Bug: doc/08_tracking/bug/seed_interpreter_takes_bool_as_array_index_2026-12-24.md
pub(crate) fn write_index_value(index: &Value, len: usize) -> Result<usize, CompileError> {
    match index {
        Value::Int(raw) => write_index(*raw, len),
        Value::UInt { value: u, .. } => {
            if (*u as u128) < (len as u128) {
                Ok(*u as usize)
            } else {
                Err(CompileError::semantic_with_context(
                    format!("array index out of bounds: index is {u} but length is {len}"),
                    ErrorContext::new()
                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                        .with_help("use push(..) to add an element"),
                ))
            }
        }
        _ => Err(CompileError::semantic_with_context(
            format!(
                "the index of an array store must be an integer, got {}",
                index.type_name()
            ),
            ErrorContext::new()
                .with_code(codes::INVALID_INDEX_TYPE)
                .with_help("array indices must be integers"),
        )),
    }
}

/// Resolve an evaluated index value for a fixed-size array, tuple, or
/// `arr[i].field = v` store: rejects non-integers with `"must be an integer"`
/// and keeps unsigned `Value::UInt` indices non-negative (never counting from
/// the end). Returns `usize::MAX` for an overflowing unsigned index so the
/// caller's `idx >= len` bounds check triggers cleanly.
pub(crate) fn counted_store_index(index: &Value, len: usize, container: &str) -> Result<usize, CompileError> {
    match index {
        Value::Int(raw) => Ok(counted_from_end(*raw, len)),
        Value::UInt { value: u, .. } => Ok(usize::try_from(*u).unwrap_or(usize::MAX)),
        _ => {
            let article = if container.starts_with('a') { "an" } else { "a" };
            Err(CompileError::semantic_with_context(
                format!(
                    "the index of {article} {container} store must be an integer, got {}",
                    index.type_name()
                ),
                ErrorContext::new()
                    .with_code(codes::INVALID_INDEX_TYPE)
                    .with_help(format!("{container} indices must be integers")),
            ))
        }
    }
}

/// Apply a lambda or named function to each item in an array, returning Vec of results.
pub(crate) fn apply_lambda_to_vec(
    arr: &[Value],
    lambda_val: &Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Vec<Value>, CompileError> {
    match lambda_val {
        Value::Lambda {
            params,
            body,
            env: captured,
        } => {
            let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
            let mut results = Vec::new();
            for item in arr {
                let mut local_env = super::lambda_body::bind_lambda_params(
                    captured,
                    params,
                    std::slice::from_ref(item),
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                let result = super::lambda_body::eval_lambda_body(
                    body,
                    params.return_type(),
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                results.push(result);
            }
            Ok(results)
        }
        Value::Function { def, captured_env, .. } => {
            let mut results = Vec::new();
            for item in arr {
                let mut call_env = Env::clone(captured_env);
                let result = exec_function_with_values(
                    def,
                    std::slice::from_ref(item),
                    &mut call_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                results.push(result);
            }
            Ok(results)
        }
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                .with_help("provide a lambda expression or named function as argument");
            Err(CompileError::semantic_with_context(
                "expected lambda or function argument".to_string(),
                ctx,
            ))
        }
    }
}
