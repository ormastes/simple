// Lambda execution support

use std::sync::Arc;
use super::function_exec::{is_value_type_struct, merge_shared_collection_fields};
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{await_value, evaluate_expr};
use crate::value::*;
use simple_parser::ast::{Argument, ClassDef, EnumDef, Expr, FunctionDef};
use simple_runtime::value::diagram_sffi;
use std::collections::HashMap;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn exec_lambda(
    params: &crate::value::LambdaParams,
    body: &simple_parser::ast::Expr,
    args: &[Argument],
    call_env: &mut Env,
    captured_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    exec_lambda_impl(params, body, args, None, call_env, captured_env, functions, classes, enums, impl_methods)
}

/// `exec_lambda` for arguments the caller has ALREADY evaluated (one value per
/// `args` entry, in order). `args` still supplies names and write-back places;
/// no argument expression is evaluated again.
/// Bug: seed_call_arg_double_eval_after_overload_probe_2026-11-28.
#[allow(clippy::too_many_arguments)] // reason: mirrors exec_lambda with pre-evaluated values
pub(crate) fn exec_lambda_with_values(
    params: &crate::value::LambdaParams,
    body: &simple_parser::ast::Expr,
    args: &[Argument],
    values: &[Value],
    call_env: &mut Env,
    captured_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    exec_lambda_impl(params, body, args, Some(values), call_env, captured_env, functions, classes, enums, impl_methods)
}

#[allow(clippy::too_many_arguments)] // reason: shared core of exec_lambda and exec_lambda_with_values
fn exec_lambda_impl(
    params: &crate::value::LambdaParams,
    body: &simple_parser::ast::Expr,
    args: &[Argument],
    values: Option<&[Value]>,
    call_env: &mut Env,
    captured_env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    use super::super::block_execution::exec_block_closure_into_with_return_type;
    use super::function_exec::{
        mark_nodes_locals, publish_and_repoint, refresh_live_bound_globals, sync_live_bound_globals,
    };

    // Diagram tracing for lambda execution
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call("<lambda>");
    }

    publish_and_repoint(call_env);
    let mut local_env = captured_env.clone();
    refresh_live_bound_globals(&mut local_env);
    let mut positional_idx = 0usize;

    for param in params.iter() {
        local_env.mark_local(param.clone());
    }

    let mut bound_params: Vec<String> = Vec::with_capacity(args.len());
    for (arg_idx, arg) in args.iter().enumerate() {
        let val = match values.and_then(|v| v.get(arg_idx)) {
            Some(pre) => pre.clone(),
            None => {
                let _arg_expected_guard = crate::interpreter::push_expected_target_type(None);
                evaluate_expr(&arg.value, call_env, functions, classes, enums, impl_methods)?
            }
        };
        // Automatically await Promise arguments
        let val = await_value(val)?;
        if let Some(name) = &arg.name {
            local_env.mark_local(name.clone());
            local_env.insert(name.clone(), val);
            bound_params.push(name.clone());
        } else {
            if positional_idx >= params.len() {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help(format!("lambda expects {} argument(s)", params.len()));
                return Err(CompileError::semantic_with_context(
                    "too many arguments to lambda".to_string(),
                    ctx,
                ));
            }
            let param_name = &params[positional_idx];
            local_env.insert(param_name.clone(), val);
            bound_params.push(param_name.clone());
            positional_idx += 1;
        }
    }

    call_env.release_scope();
    // The body and the parameter defaults run as the module that wrote them,
    // not as the frame invoking them. The arguments above and the write-back
    // below are the invoker's code.
    let closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(captured_env);
    for (i, param) in params.iter().enumerate() {
        if !bound_params.iter().any(|b| b == param) {
            let val = match params.default_of(i) {
                Some(default) => crate::interpreter::interpreter_helpers::eval_lambda_body(
                    default,
                    None,
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?,
                None => Value::Nil,
            };
            local_env.insert(param.clone(), val);
        }
    }
    let return_type = params.return_type();
    let _lambda_return_guard = crate::interpreter::push_current_fn_return_type(return_type.cloned());
    let _lambda_expected_guard = crate::interpreter::push_expected_target_type(return_type.cloned());
    let result = if let Expr::DoBlock(nodes) = body {
        mark_nodes_locals(nodes, &mut local_env);
        // Run the block against local_env in place (same statement semantics as the
        // clone-isolated wrapper) so a `me`-method's mutation to an object argument
        // is observable for write-back below.
        match exec_block_closure_into_with_return_type(
            nodes,
            &mut local_env,
            functions,
            classes,
            enums,
            impl_methods,
            return_type.cloned(),
        ) {
            // A `return` inside this lambda's block body (bug #188b) exits THIS
            // lambda call, yielding the returned value as the call's result — it
            // must not escape further as an error. See `CompileError::BlockReturn`.
            Err(CompileError::BlockReturn(value)) => Ok(value),
            Err(CompileError::ArmReturn(value)) => Ok(*value),
            other => other,
        }
    } else {
        match evaluate_expr(body, &mut local_env, functions, classes, enums, impl_methods) {
            Err(CompileError::ArmReturn(value)) => Ok(*value),
            other => other,
        }
    };
    let result = result.map(|val| {
        crate::interpreter::interpreter_helpers::convert_lambda_return_value(val, return_type)
    });
    drop(_lambda_expected_guard);
    drop(_lambda_return_guard);
    drop(closure_origin);
    local_env.release_scope();
    sync_live_bound_globals(&local_env, call_env);

    // Write back mutated container arguments to the caller's bindings, mirroring the
    // function-call write-back in `core::function_exec` (Bug #19). A lambda parameter
    // lives only in this throwaway local_env, so without this a mutation a `me`-method
    // performed on an Object/Array/Dict/Tuple argument would be lost to the caller.
    // Only identifier and `obj.field` arguments map 1:1 to a caller binding; primitives
    // keep value semantics. (Higher-order builtins like map/filter invoke lambdas via a
    // separate value-based path, not exec_lambda, so they never reach this.)
    if result.is_ok() {
        let mut positional_idx = 0usize;
        for arg in args {
            let param_name = if let Some(name) = &arg.name {
                name.clone()
            } else {
                let p = match params.get(positional_idx) {
                    Some(p) => p.clone(),
                    None => {
                        positional_idx += 1;
                        continue;
                    }
                };
                positional_idx += 1;
                p
            };
            match &arg.value {
                Expr::Identifier(caller_name) => {
                    if let Some(callee_val) = local_env.get(&param_name) {
                        if is_value_type_struct(callee_val, classes) {
                            let taken = call_env.take_frame_owned(caller_name);
                            let took = taken.is_some();
                            if let Some(mut caller_val) = taken.or_else(|| call_env.get(caller_name).cloned()) {
                                if merge_shared_collection_fields(&mut caller_val, callee_val) {
                                    call_env.insert(caller_name.clone(), caller_val);
                                    if !call_env.is_local(caller_name) {
                                        crate::interpreter::place::sync_module_global(call_env, caller_name);
                                    }
                                } else if took {
                                    call_env.restore_frame_owned(caller_name.clone(), caller_val);
                                }
                            }
                        } else if matches!(
                            callee_val,
                            Value::Array(_)
                                | Value::ByteArray(_)
                                | Value::Dict(_)
                                | Value::Object { .. }
                                | Value::Tuple(_)
                        ) && call_env.contains_key(caller_name)
                        {
                            let new_val = callee_val.clone();
                            call_env.insert(caller_name.clone(), new_val);
                            if !call_env.is_local(caller_name) {
                                crate::interpreter::place::sync_module_global(call_env, caller_name);
                            }
                        }
                    }
                }
                Expr::FieldAccess { receiver, field } => {
                    if let Expr::Identifier(obj_name) = receiver.as_ref() {
                        if let Some(callee_val) = local_env.get(&param_name).cloned() {
                            if is_value_type_struct(&callee_val, classes) {
                                let taken = call_env.take_frame_owned(obj_name);
                                let took = taken.is_some();
                                match taken.or_else(|| call_env.get(obj_name).cloned()) {
                                    Some(Value::ClassInstance(instance)) => {
                                        instance.field_mut(field, |fval| {
                                            merge_shared_collection_fields(fval, &callee_val);
                                        });
                                        if took {
                                            call_env.restore_frame_owned(
                                                obj_name.clone(),
                                                Value::ClassInstance(instance),
                                            );
                                        }
                                    }
                                    Some(mut obj_val) => {
                                        let merged = match &mut obj_val {
                                            Value::Object { fields, .. } if fields.contains_key(field) => {
                                                let fval = Arc::make_mut(fields)
                                                    .get_mut(field)
                                                    .expect("field presence checked");
                                                merge_shared_collection_fields(fval, &callee_val)
                                            }
                                            _ => false,
                                        };
                                        if merged {
                                            call_env.insert(obj_name.clone(), obj_val);
                                            if !call_env.is_local(obj_name) {
                                                crate::interpreter::place::sync_module_global(call_env, obj_name);
                                            }
                                        } else if took {
                                            call_env.restore_frame_owned(obj_name.clone(), obj_val);
                                        }
                                    }
                                    None => {}
                                }
                            } else if matches!(
                                callee_val,
                                Value::Array(_)
                                    | Value::ByteArray(_)
                                    | Value::Dict(_)
                                    | Value::Object { .. }
                                    | Value::Tuple(_)
                            ) {
                                // Same dead-alias copy-on-write the named-fn
                                // write-back had (function_exec.rs): with
                                // `get().cloned()` the frame still holds the
                                // other handle, so `Arc::make_mut` copies the
                                // object's whole field map on every lambda
                                // `obj.field` write-back.
                                let taken = call_env.take_frame_owned(obj_name);
                                let took = taken.is_some();
                                match taken.or_else(|| call_env.get(obj_name).cloned()) {
                                    Some(Value::Object { class, mut fields }) => {
                                        Arc::make_mut(&mut fields).insert(field.clone(), callee_val);
                                        call_env.insert(obj_name.clone(), Value::Object { class, fields });
                                        if !call_env.is_local(obj_name) {
                                            crate::interpreter::place::sync_module_global(call_env, obj_name);
                                        }
                                    }
                                    Some(Value::ClassInstance(instance)) => {
                                        instance.set_field(field.clone(), callee_val);
                                        if took {
                                            call_env.restore_frame_owned(
                                                obj_name.clone(),
                                                Value::ClassInstance(instance),
                                            );
                                        }
                                    }
                                    Some(other) if took => {
                                        call_env.restore_frame_owned(obj_name.clone(), other);
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    result
}
