// Built-in functions for interpreter
// Range, Option, Result, Actor primitives, Futures, Generators, etc.

use std::sync::Arc;
use super::core::{eval_arg, eval_arg_int};
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{
    check_effect_violations, create_range_object, create_range_object_step, evaluate_expr, exec_block_fn,
    message_to_value, spawn_actor_with_expr, spawn_future_with_callable_and_env, spawn_future_with_expr, ACTOR_INBOX,
    ACTOR_OUTBOX, GENERATOR_YIELDS,
};
use crate::value::*;
use simple_common::actor::Message;
use simple_parser::ast::{Argument, Block, ClassDef, EnumDef, Expr, FunctionDef, RangeBound};
use simple_runtime::host_gpu_lane;
use simple_runtime::value::diagram_sffi;
use std::collections::HashMap;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

pub(super) fn eval_builtin(
    name: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Diagram tracing for builtin function calls
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call(name);
    }

    match name {
        "gpu" | "host" if matches!(args.last().map(|arg| &arg.value), Some(Expr::Lambda { .. })) => {
            if args.len() > 1 {
                for arg in &args[..args.len() - 1] {
                    evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?;
                }
            }

            let lane_code = if name == "gpu" {
                host_gpu_lane::RT_HOST_GPU_LANE_GPU
            } else {
                host_gpu_lane::RT_HOST_GPU_LANE_HOST
            };
            host_gpu_lane::record_host_gpu_lane_event(lane_code, host_gpu_lane::RT_HOST_GPU_PHASE_BEGIN);
            if lane_code == host_gpu_lane::RT_HOST_GPU_LANE_GPU {
                host_gpu_lane::rt_host_gpu_queue_emit(lane_code, 1, 0, 0);
            }

            let _fn_return_guard = crate::interpreter::push_current_fn_return_type(None);
            let _expected_target_guard = crate::interpreter::push_expected_target_type(None);
            let body_result: Result<Value, CompileError> = match &args[args.len() - 1].value {
                Expr::Lambda { body, .. } => match body.as_ref() {
                    Expr::DoBlock(statements) => {
                        let block = Block {
                            statements: statements.clone(),
                            ..Block::default()
                        };
                        match exec_block_fn(&block, env, functions, classes, enums, impl_methods) {
                            Ok((control, last_value)) => match control {
                                crate::interpreter::Control::Next => Ok(last_value.unwrap_or(Value::Nil)),
                                crate::interpreter::Control::Return(value) => Ok(value),
                                crate::interpreter::Control::Break(_, _) | crate::interpreter::Control::Continue(_) => {
                                    Err(CompileError::Runtime(
                                        "host/GPU lane body cannot break or continue outside a loop".to_string(),
                                    ))
                                }
                            },
                            Err(err) => Err(err),
                        }
                    }
                    other => evaluate_expr(other, env, functions, classes, enums, impl_methods),
                },
                _ => unreachable!("lane marker builtin only matches lambda arguments"),
            };

            host_gpu_lane::record_host_gpu_lane_event(lane_code, host_gpu_lane::RT_HOST_GPU_PHASE_END);
            Ok(Some(body_result?))
        }
        "range" => {
            // Handle range(n) as range(0, n) and range(start, end)
            let (start, end) = if args.len() == 1 {
                // Single argument: range(n) means range(0, n)
                let n = eval_arg_int(
                    args,
                    0,
                    0,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    "builtin function",
                )?;
                (0, n)
            } else {
                // Two arguments: range(start, end)
                let start = eval_arg_int(
                    args,
                    0,
                    0,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    "builtin function",
                )?;
                let end = eval_arg_int(
                    args,
                    1,
                    0,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    "builtin function",
                )?;
                (start, end)
            };
            // Third argument is the STEP, matching `range(start, end, step)` as
            // documented in doc/08_tracking/bug/range_builtin_missing_step_argument_2026-07-20.md.
            // It used to be read as an inclusive-bound flag, which silently
            // turned `range(0, 10, 2)` into `0..10` and `range(5, 0, -1)` into
            // an empty range.
            let step = if args.len() >= 3 {
                eval_arg_int(
                    args,
                    2,
                    1,
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                    "builtin function",
                )?
            } else {
                1
            };
            if step == 0 {
                return Err(CompileError::runtime("range() step argument must not be zero"));
            }
            Ok(Some(create_range_object_step(start, end, RangeBound::Exclusive, step)))
        }
        "Some" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Ok(Some(Value::some(val)))
        }
        "None" => Ok(Some(Value::none())),
        "Ok" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Ok(Some(Value::ok(val)))
        }
        "Err" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Ok(Some(Value::err(val)))
        }
        "sys_env_bool" => {
            let Value::Str(key) = eval_arg(
                args,
                0,
                Value::text(String::new()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
            else {
                return Err(CompileError::runtime("sys_env_bool expects string argument"));
            };
            let value = std::env::var(key.as_str()).unwrap_or_default().to_ascii_lowercase();
            Ok(Some(Value::Bool(matches!(value.as_str(), "1" | "true" | "yes" | "on"))))
        }
        // Callable spelling of the assertion statement: `assert(COND[, MSG])`.
        //
        // The lexer keeps `assert(` an ordinary identifier call (so a user
        // `fn assert` stays callable; see test/fixtures/compiler/
        // native_callable_assert_shadow.spl), and `evaluate_call`'s Priority-2
        // gate only reaches this arm when no user `fn assert` exists. A local
        // *value* named `assert` (a lambda in scope) is left to the ordinary
        // callable-value path below, mirroring the HIR gate in
        // hir/lower/stmt_lowering.rs (`ctx.lookup("assert")`). The pure-Simple
        // front end desugars both `assert COND[, MSG]` and `assert(COND[, MSG])`
        // to the single `__assert` builtin (parser_stmts.spl), where MSG is any
        // expression evaluated only on failure; this arm is the interpreter
        // half of that parity (the keyword form is `Node::Assert`).
        "assert" => {
            if env.get("assert").is_some() {
                return Ok(None);
            }
            let Some(condition) = args.first() else {
                return Err(assert_call_shape_error());
            };
            if args.len() > 2 || args.iter().any(|arg| arg.name.is_some()) {
                return Err(assert_call_shape_error());
            }
            let value = evaluate_expr(&condition.value, env, functions, classes, enums, impl_methods)?;
            if super::super::interpreter_control::is_condition_present(&condition.value, &value) {
                return Ok(Some(Value::Nil));
            }
            // Evaluate the message only on failure, as `__assert` does.
            let message = match args.get(1) {
                Some(msg) => {
                    Some(evaluate_expr(&msg.value, env, functions, classes, enums, impl_methods)?.to_display_string())
                }
                None => None,
            };
            Err(super::super::interpreter_control::assert_failure(
                message.as_deref(),
                &value,
                condition.span,
            ))
        }
        "len" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            match val {
                Value::Array(a) => Ok(Some(Value::Int(a.len() as i64))),
                Value::ByteArray(a) | Value::FrozenByteArray(a) => Ok(Some(Value::Int(a.len() as i64))),
                Value::Tuple(t) => Ok(Some(Value::Int(t.len() as i64))),
                Value::LabeledTuple { values, .. } => Ok(Some(Value::Int(values.len() as i64))),
                Value::Dict(d) => Ok(Some(Value::Int(crate::interpreter::module_dict_len(&d) as i64))),
                Value::Str(s) => Ok(Some(Value::Int(crate::interpreter::text_cp_len(&s) as i64))),
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::INVALID_OPERATION)
                        .with_help("len() can only be used with arrays, tuples, dicts, or strings");
                    Err(CompileError::semantic_with_context(
                        "len expects array, tuple, dict, or string argument".to_string(),
                        ctx,
                    ))
                }
            }
        }
        "freeze" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            match val {
                Value::Array(arc) => {
                    // Create immutable frozen copy of array (Arc is shared)
                    Ok(Some(Value::FrozenArray(arc)))
                }
                Value::ByteArray(arc) => Ok(Some(Value::FrozenByteArray(arc))),
                Value::Dict(map) => {
                    // Create immutable frozen copy of dict (map is already Arc<HashMap>)
                    Ok(Some(Value::FrozenDict(map)))
                }
                Value::FrozenArray(_) | Value::FrozenByteArray(_) | Value::FrozenDict(_) => {
                    // Already frozen, return as-is
                    Ok(Some(val))
                }
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::INVALID_OPERATION)
                        .with_help("freeze() can only be used with arrays or dicts");
                    Err(CompileError::semantic_with_context(
                        "freeze expects array or dict argument".to_string(),
                        ctx,
                    ))
                }
            }
        }
        "send" => {
            let target = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("send() requires an actor handle as first argument");
                CompileError::semantic_with_context("send() expects actor handle".to_string(), ctx)
            })?;
            let msg_arg = args.get(1).ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("send() requires a message as second argument");
                CompileError::semantic_with_context("send() expects message".to_string(), ctx)
            })?;
            let target_val = evaluate_expr(&target.value, env, functions, classes, enums, impl_methods)?;
            let msg_val = evaluate_expr(&msg_arg.value, env, functions, classes, enums, impl_methods)?;
            if let Value::Actor(handle) = target_val {
                handle.send(Message::Value(msg_val.to_display_string())).map_err(|e| {
                    // E1201 - Actor Send Failed
                    let ctx = ErrorContext::new()
                        .with_code(codes::ACTOR_SEND_FAILED)
                        .with_help("check that the actor is still running")
                        .with_note(format!("send error: {}", e));
                    CompileError::semantic_with_context("failed to send message to actor".to_string(), ctx)
                })?;
                return Ok(Some(Value::Nil));
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("send() requires an actor handle as first argument");
            Err(CompileError::semantic_with_context(
                "send target must be an actor".to_string(),
                ctx,
            ))
        }
        "recv" => {
            check_effect_violations("recv")?;
            if args.is_empty() {
                let msg = ACTOR_INBOX.with(|cell| {
                    cell.borrow()
                        .as_ref()
                        .ok_or_else(|| {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_CONTEXT)
                                .with_help("recv() must be called within an actor context");
                            CompileError::semantic_with_context("recv() called outside actor".to_string(), ctx)
                        })
                        .and_then(|rx| {
                            rx.lock()
                                .map_err(|_| {
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::INVALID_CONTEXT)
                                        .with_help("actor inbox lock was poisoned");
                                    CompileError::semantic_with_context("actor inbox lock poisoned".to_string(), ctx)
                                })
                                .and_then(|receiver| {
                                    receiver.recv_timeout(std::time::Duration::from_secs(5)).map_err(|e| {
                                        // E1202 - Actor Recv Failed
                                        let ctx = ErrorContext::new()
                                            .with_code(codes::ACTOR_RECV_FAILED)
                                            .with_help("check that the actor is still running")
                                            .with_note(format!("recv error: {}", e));
                                        CompileError::semantic_with_context(
                                            "failed to receive message from actor".to_string(),
                                            ctx,
                                        )
                                    })
                                })
                        })
                })?;
                Ok(Some(message_to_value(msg)))
            } else {
                let handle_val = evaluate_expr(&args[0].value, env, functions, classes, enums, impl_methods)?;
                if let Value::Actor(handle) = handle_val {
                    let msg = handle.recv_timeout(std::time::Duration::from_secs(5)).map_err(|e| {
                        // E1202 - Actor Recv Failed
                        let ctx = ErrorContext::new()
                            .with_code(codes::ACTOR_RECV_FAILED)
                            .with_help("check that the actor is still running")
                            .with_note(format!("recv error: {}", e));
                        CompileError::semantic_with_context("failed to receive message from actor".to_string(), ctx)
                    })?;
                    return Ok(Some(message_to_value(msg)));
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("recv() requires an actor handle as argument");
                Err(CompileError::semantic_with_context(
                    "recv expects actor handle".to_string(),
                    ctx,
                ))
            }
        }
        "reply" => {
            let msg_arg = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("reply() requires a message as argument");
                CompileError::semantic_with_context("reply() expects message".to_string(), ctx)
            })?;
            let msg_val = evaluate_expr(&msg_arg.value, env, functions, classes, enums, impl_methods)?;
            ACTOR_OUTBOX.with(|cell| {
                cell.borrow()
                    .as_ref()
                    .ok_or_else(|| {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_CONTEXT)
                            .with_help("reply() must be called within an actor context");
                        CompileError::semantic_with_context("reply() called outside actor".to_string(), ctx)
                    })
                    .and_then(|tx| {
                        tx.try_send(Message::Value(msg_val.to_display_string())).map_err(|e| {
                            // E1201 - Actor Send Failed
                            let ctx = ErrorContext::new()
                                .with_code(codes::ACTOR_SEND_FAILED)
                                .with_help("check that the bounded reply channel is active and has capacity")
                                .with_note(format!("reply error: {}", e));
                            CompileError::semantic_with_context("failed to send reply to actor".to_string(), ctx)
                        })
                    })
            })?;
            Ok(Some(Value::Nil))
        }
        "join" => {
            check_effect_violations("join")?;
            let handle_arg = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("join() requires an actor handle as argument");
                CompileError::semantic_with_context("join() expects actor handle".to_string(), ctx)
            })?;
            let handle_val = evaluate_expr(&handle_arg.value, env, functions, classes, enums, impl_methods)?;
            if let Value::Actor(handle) = handle_val {
                handle.join().map_err(|e| {
                    let ctx = ErrorContext::new()
                        .with_code(codes::ACTOR_JOIN_FAILED)
                        .with_help("check that the actor completed successfully")
                        .with_note(format!("join error: {}", e));
                    CompileError::semantic_with_context("failed to join actor".to_string(), ctx)
                })?;
                return Ok(Some(Value::Int(1)));
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("join() requires an actor handle as argument");
            Err(CompileError::semantic_with_context(
                "join target must be an actor".to_string(),
                ctx,
            ))
        }
        "spawn" => {
            let inner_expr = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("spawn() requires a thunk (lambda) as argument");
                CompileError::semantic_with_context("spawn() expects a thunk".to_string(), ctx)
            })?;
            Ok(Some(spawn_actor_with_expr(
                &inner_expr.value,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )))
        }
        "spawn_isolated" => {
            let func_arg = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("spawn_isolated() requires a function as argument");
                CompileError::semantic_with_context("spawn_isolated() expects a function".to_string(), ctx)
            })?;
            let func_val = evaluate_expr(&func_arg.value, env, functions, classes, enums, impl_methods)?;
            let arg_val = if args.len() > 1 {
                evaluate_expr(&args[1].value, env, functions, classes, enums, impl_methods)?
            } else {
                Value::Nil
            };
            let future =
                spawn_future_with_callable_and_env(func_val, arg_val, env, functions, classes, enums, impl_methods);
            Ok(Some(Value::Future(future)))
        }
        "async" | "future" => {
            let inner_expr = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("async/future requires an expression as argument");
                CompileError::semantic_with_context("async/future expects an expression".to_string(), ctx)
            })?;
            let future = spawn_future_with_expr(inner_expr.value.clone(), env, functions, classes, enums, impl_methods);
            Ok(Some(Value::Future(future)))
        }
        "is_ready" => {
            let future_arg = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("is_ready() requires a future as argument");
                CompileError::semantic_with_context("is_ready() expects a future".to_string(), ctx)
            })?;
            let val = evaluate_expr(&future_arg.value, env, functions, classes, enums, impl_methods)?;
            if let Value::Future(f) = val {
                return Ok(Some(Value::Bool(f.is_ready())));
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("is_ready() requires a Future value");
            Err(CompileError::semantic_with_context(
                "is_ready expects a future".to_string(),
                ctx,
            ))
        }
        "async_mode" => {
            if args.is_empty() {
                let mode = if simple_runtime::is_manual_mode() {
                    "manual"
                } else {
                    "threaded"
                };
                return Ok(Some(Value::text(mode.to_string())));
            }
            let mode_arg = eval_arg(
                args,
                0,
                Value::text("threaded".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            match mode_arg {
                Value::Str(s) => {
                    match s.as_str() {
                        "threaded" => simple_runtime::configure_async_mode(simple_runtime::AsyncMode::Threaded),
                        "manual" | "embedded" => {
                            simple_runtime::configure_async_mode(simple_runtime::AsyncMode::Manual)
                        }
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_OPERATION)
                                .with_help("valid async modes are 'threaded' or 'manual'");
                            return Err(CompileError::semantic_with_context(
                                format!("async_mode: invalid mode '{}', expected 'threaded' or 'manual'", s),
                                ctx,
                            ));
                        }
                    }
                    Ok(Some(Value::Nil))
                }
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("async_mode() requires a string argument");
                    Err(CompileError::semantic_with_context(
                        "async_mode expects a string".to_string(),
                        ctx,
                    ))
                }
            }
        }
        "async_workers" => {
            let count = eval_arg_int(
                args,
                0,
                4,
                env,
                functions,
                classes,
                enums,
                impl_methods,
                "builtin function",
            )?;
            simple_runtime::configure_worker_count(count as usize);
            Ok(Some(Value::Nil))
        }
        "poll_future" => {
            let future_arg = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("poll_future() requires a future as argument");
                CompileError::semantic_with_context("poll_future() expects a future".to_string(), ctx)
            })?;
            let val = evaluate_expr(&future_arg.value, env, functions, classes, enums, impl_methods)?;
            if let Value::Future(f) = val {
                return Ok(Some(Value::Bool(f.poll())));
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("poll_future() requires a Future value");
            Err(CompileError::semantic_with_context(
                "poll_future expects a future".to_string(),
                ctx,
            ))
        }
        "poll_all_futures" => {
            let count = simple_runtime::poll_all();
            Ok(Some(Value::Int(count as i64)))
        }
        "pending_futures" => {
            let count = simple_runtime::pending_count();
            Ok(Some(Value::Int(count as i64)))
        }
        "resolved" => {
            let value = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Ok(Some(Value::Future(FutureValue::resolved(value))))
        }
        "rejected" => {
            let error = eval_arg(
                args,
                0,
                Value::text("error".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let error_str = error.to_display_string();
            Ok(Some(Value::Future(FutureValue::rejected(error_str))))
        }
        "generator" => {
            // A user-defined `fn generator(...)` (e.g. std.generator's
            // state-machine constructor) must shadow this lambda-based builtin;
            // otherwise any binding named `generator` is unreachable and calls
            // fail with "generator expects a lambda". Fall through to normal
            // function dispatch when a user definition exists.
            if functions.contains_key("generator") {
                return Ok(None);
            }
            let inner_expr = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("generator() requires a lambda function as argument");
                CompileError::semantic_with_context("generator() expects a lambda".to_string(), ctx)
            })?;
            let val = evaluate_expr(&inner_expr.value, env, functions, classes, enums, impl_methods)?;
            if let Value::Lambda {
                params,
                body,
                env: captured,
            } = val
            {
                let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                let mut captured_clone = crate::interpreter::interpreter_helpers::bind_lambda_params(
                    &captured,
                    &params,
                    &[],
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                GENERATOR_YIELDS.with(|cell| *cell.borrow_mut() = Some(Vec::new()));
                let _ = crate::interpreter::interpreter_helpers::eval_lambda_body(
                    &body,
                    params.return_type(),
                    &mut captured_clone,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                );
                let yields = GENERATOR_YIELDS.with(|cell| cell.borrow_mut().take().unwrap_or_default());
                let gen = GeneratorValue::new_with_values(yields);
                return Ok(Some(Value::Generator(gen)));
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("generator() requires a lambda function");
            Err(CompileError::semantic_with_context(
                "generator expects a lambda".to_string(),
                ctx,
            ))
        }
        "next" => {
            let gen_arg = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("next() requires a generator as argument");
                CompileError::semantic_with_context("next() expects a generator".to_string(), ctx)
            })?;
            let val = evaluate_expr(&gen_arg.value, env, functions, classes, enums, impl_methods)?;
            if let Value::Generator(gen) = val {
                return Ok(Some(gen.next().unwrap_or(Value::Nil)));
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("next() requires a Generator value");
            Err(CompileError::semantic_with_context(
                "next expects a generator".to_string(),
                ctx,
            ))
        }
        "collect" => {
            let gen_arg = args.first().ok_or_else(|| {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("collect() requires a generator or array as argument");
                CompileError::semantic_with_context("collect() expects a generator".to_string(), ctx)
            })?;
            let val = evaluate_expr(&gen_arg.value, env, functions, classes, enums, impl_methods)?;
            if let Value::Generator(gen) = val {
                return Ok(Some(Value::array(gen.collect_remaining())));
            }
            if let Value::Array(arr) = val {
                return Ok(Some(Value::Array(arr))); // already Arc-wrapped
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("collect() requires a Generator or Array value");
            Err(CompileError::semantic_with_context(
                "collect expects a generator or array".to_string(),
                ctx,
            ))
        }
        "ThreadPool" => {
            let workers = args
                .iter()
                .find_map(|arg| {
                    if arg.name.as_deref() == Some("workers") {
                        evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)
                            .ok()
                            .and_then(|v| v.as_int().ok())
                            .map(|n| n as usize)
                    } else {
                        None
                    }
                })
                .unwrap_or(4);
            Ok(Some(Value::ThreadPool(ThreadPoolValue::new(workers))))
        }
        // Type conversion functions
        "i64" | "int" => {
            let val = eval_arg(args, 0, Value::Int(0), env, functions, classes, enums, impl_methods)?;
            match val {
                Value::Int(n) => Ok(Some(Value::Int(n))),
                // Same bits as `x as i64`, which compiled code uses here.
                Value::UInt { value, .. } => Ok(Some(Value::Int(value as i64))),
                Value::Float(f) => Ok(Some(Value::Int(f as i64))),
                Value::Float32(f) => Ok(Some(Value::Int(f as i64))),
                // Task #118: int(text) is a TOTAL function everywhere — it never
                // errors. Parse the longest leading run of decimal digits (after
                // optional whitespace + sign) and stop at the first non-digit, so
                // "4.2" -> 4 (truncates at '.'); "abc"/"" -> 0. This mirrors the C
                // runtime's strtoll-based rt_string_to_int() used by both compiled
                // backends (cranelift_codegen_adapter.spl and codegen/instr/basic_ops.rs),
                // so interpret mode and compiled mode agree. See
                // doc/07_guide/quick_reference/syntax_quick_reference.md
                // "int(text) semantics" and `.parse_int()` (Option-returning) for
                // the checked alternative.
                Value::Str(s) => Ok(Some(Value::Int(parse_int_lenient(&s)))),
                Value::Bool(b) => Ok(Some(Value::Int(if b { 1 } else { 0 }))),
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("i64() requires an int, float, string, or bool");
                    Err(CompileError::semantic_with_context(
                        "cannot convert value to i64".to_string(),
                        ctx,
                    ))
                }
            }
        }
        "f64" | "float" => {
            let val = eval_arg(args, 0, Value::Float(0.0), env, functions, classes, enums, impl_methods)?;
            match val {
                Value::Float(f) => Ok(Some(Value::Float(f))),
                Value::Float32(f) => Ok(Some(Value::Float(f64::from(f)))),
                Value::Int(n) => Ok(Some(Value::Float(n as f64))),
                Value::UInt { value, .. } => Ok(Some(Value::Float(value as f64))),
                // Total, like native `T(text)` (`rt_string_to_float` +
                // `rt_value_as_float`) and `text.to_float()`: an unparsable
                // text is 0.0, not an error
                // (float_parse_call_failure_value_differs_from_seed_2026-10-10).
                Value::Str(s) => Ok(Some(Value::Float(s.trim().parse::<f64>().unwrap_or(0.0)))),
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("f64() requires a float, int, or string");
                    Err(CompileError::semantic_with_context(
                        "cannot convert value to f64".to_string(),
                        ctx,
                    ))
                }
            }
        }
        // Narrow-width conversion calls `i32(x)`, `u8(text)`, ...: native lowers
        // `T(x)` (HirExprKind.ConvertCall) to an `as T` cast, parsing text
        // first with the same total integer parse as `i64(text)`. They were
        // `function not found` here
        // (float_parse_call_failure_value_differs_from_seed_2026-10-10).
        "i8" | "i16" | "i32" | "u8" | "u16" | "u32" | "u64" if args.len() == 1 && args[0].name.is_none() => {
            let val = eval_arg(args, 0, Value::Int(0), env, functions, classes, enums, impl_methods)?;
            let raw = match val {
                Value::Int(n) => n,
                Value::UInt { value, .. } => value as i64,
                Value::Float(f) => f as i64,
                Value::Float32(f) => f as i64,
                Value::Str(s) => parse_int_lenient(&s),
                Value::Bool(b) => i64::from(b),
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help(format!("{name}() requires an int, float, string, or bool"));
                    return Err(CompileError::semantic_with_context(
                        format!("cannot convert value to {name}"),
                        ctx,
                    ));
                }
            };
            let ty = simple_parser::ast::Type::Simple(name.to_string());
            Ok(Some(crate::interpreter::coerce_to_declared_type(Value::Int(raw), Some(&ty))))
        }
        "str" | "string" => {
            let val = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            Ok(Some(Value::text(val.to_display_string())))
        }
        "bool" => {
            let val = eval_arg(
                args,
                0,
                Value::Bool(false),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            Ok(Some(Value::Bool(val.truthy())))
        }
        // pass_todo, pass_do_nothing, pass_dn, todo: no-op builtins (accept optional rationale)
        "pass_todo" | "pass_do_nothing" | "pass_dn" | "todo" => Ok(Some(Value::Nil)),
        _ => Ok(None),
    }
}

/// Task #118 canonical `int(text)` semantics: a TOTAL, non-erroring parse.
/// Skips leading whitespace, an optional `+`/`-` sign, then reads the longest
/// run of leading ASCII decimal digits and stops at the first non-digit (so
/// "4.2" -> 4, truncating at '.'). Returns 0 if no digits are found at all
/// ("abc", ""). Mirrors the C runtime's strtoll-based `rt_string_to_int()`
/// used by both compiled backends, so this seed interpreter agrees with
/// compiled mode and with the pure-Simple flat-AST interpreter
/// (eval_builtins.spl's `eval_int_parse_lenient`).
/// Arity/shape error for the callable `assert(...)` spelling. Same wording as
/// the pure-Simple parser's rejection (parser_stmts.spl, `assert` desugar).
fn assert_call_shape_error() -> CompileError {
    let ctx = ErrorContext::new()
        .with_code(codes::INVALID_OPERATION)
        .with_help("use `assert(condition)` or `assert(condition, message)`");
    CompileError::semantic_with_context(
        "assert requires a condition and at most one message".to_string(),
        ctx,
    )
}

fn parse_int_lenient(s: &str) -> i64 {
    let t = s.trim();
    let mut chars = t.chars().peekable();
    let mut negative = false;
    if let Some(&c) = chars.peek() {
        if c == '-' || c == '+' {
            negative = c == '-';
            chars.next();
        }
    }
    let mut result: i64 = 0;
    let mut any_digit = false;
    for c in chars {
        match c.to_digit(10) {
            Some(d) => {
                any_digit = true;
                result = result.saturating_mul(10).saturating_add(d as i64);
            }
            None => break,
        }
    }
    if !any_digit {
        return 0;
    }
    if negative {
        -result
    } else {
        result
    }
}

#[cfg(test)]
mod conversion_call_tests {
    //! float_parse_call_failure_value_differs_from_seed_2026-10-10: `f64(text)`
    //! is total (unparsable -> 0.0) and `i8/i16/i32/u8/...(x)` are callable.
    use crate::interpreter::evaluate_module;
    use simple_parser::Parser;

    fn run(src: &str) -> i32 {
        evaluate_module(&Parser::new(src).parse().expect("parse").items).expect("evaluate")
    }

    #[test]
    fn f64_of_unparsable_text_is_zero() {
        assert_eq!(run("fn probe() -> i64:\n    if f64(\"x\") == 0.0:\n        return 1\n    0\nmain = probe()\n"), 1);
    }

    #[test]
    fn narrow_int_conversion_calls_parse_and_wrap() {
        assert_eq!(run("main = i32(\"5\") + i8(\"7\") + i16(\"9\") + u8(\"200\")\n"), 221);
        assert_eq!(run("main = i8(300)\n"), 44);
    }
}
