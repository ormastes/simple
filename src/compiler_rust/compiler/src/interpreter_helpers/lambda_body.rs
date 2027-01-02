//! Shared "evaluate a lambda BODY" helper.
//!
//! A multi-line lambda body parses to `Expr::DoBlock` (parser
//! `parse_lambda_body`, `parser/src/expressions/helpers.rs`), and evaluating a
//! `DoBlock` as an ordinary expression yields an *unforced*
//! `Value::BlockClosure` (`interpreter/expr/control.rs`) instead of running the
//! statements. Every collection helper that called `evaluate_expr(body, ..)`
//! therefore got a closure object back — always-truthy, never executed — so
//! `filter` kept every element, `map` stored closures, and side effects never
//! happened, all with no diagnostic. See
//! `doc/08_tracking/bug/multiline_lambda_body_unforced_blockclosure_2026-08-21.md`.
//!
//! The fix is one shared entry point rather than a patch per method: force the
//! block against the environment the caller already prepared (so effects land
//! where the author wrote them) and yield its last value (so pure helpers get
//! the predicate's result), and evaluate anything else exactly as before.

use std::collections::HashMap;
use std::sync::Arc;

use crate::error::CompileError;
use crate::value::{Env, LambdaParams, Value};
use simple_parser::ast::{Block, ClassDef, Expr, FunctionDef, Type};

use super::super::{evaluate_expr, Control, Enums, ImplMethods};

/// Build a fresh lambda execution environment from `captured`, marking every
/// parameter in `params` as local (so lambda parameters ALWAYS shadow imported
/// or module-level functions and globals of the same name) and binding each
/// parameter to the corresponding argument in `args`. An omitted one gets its
/// default, evaluated with the parameters before it bound, or `Value::Nil`.
///
/// Bug: `lambda_parameter_loses_against_function_imported_by_caller_2026-12-24`.
#[allow(clippy::too_many_arguments)] // reason: interpreter context threaded as in eval_lambda_body
pub(crate) fn bind_lambda_params(
    captured: &Env,
    params: &LambdaParams,
    args: &[Value],
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Env, CompileError> {
    let mut local_env = captured.clone();
    for (i, param) in params.iter().enumerate() {
        local_env.mark_local(param.clone());
        let val = match (args.get(i), params.default_of(i)) {
            (Some(arg), _) => arg.clone(),
            (None, Some(default)) => {
                eval_lambda_body(default, None, &mut local_env, functions, classes, enums, impl_methods)?
            }
            (None, None) => Value::Nil,
        };
        local_env.insert(param.clone(), val);
    }
    Ok(local_env)
}

fn coerce_lambda_value_for_type(value: Value, ty: &Type) -> Value {
    let resolved = crate::interpreter::resolve_declared_type_alias(ty);
    let mut ty = &resolved;
    while let Type::Capability { inner, .. } = ty {
        ty = inner.as_ref();
    }
    let result = crate::interpreter::coerce_to_declared_signed_type(value, Some(ty));
    let result = crate::interpreter::coerce_to_declared_unsigned(result, Some(ty));
    let result = crate::interpreter::coerce_to_declared_float(result, Some(ty));
    match ty {
        Type::Tuple(_) | Type::Array { .. } => crate::interpreter::coerce_to_declared_type(result, Some(ty)),
        Type::Generic { name, args } if matches!(name.as_str(), "Dict" | "HashMap") && args.len() == 2 => {
            crate::interpreter::coerce_to_declared_type(result, Some(ty))
        }
        Type::Simple(name) if name == "text" && matches!(result, Value::Symbol(_)) => {
            crate::interpreter::coerce_to_declared_type(result, Some(ty))
        }
        _ => result,
    }
}

/// Convert a lambda's evaluated return value to its declared return type
/// (`fn(...) -> RetType: ...`), matching named-function return semantics in
/// `interpreter_call/core/function_exec.rs`:
/// - `-> T?` / `-> Option<T>` (except `any?`): wrap non-Option values in
///   `Option::Some(...)` and `nil` in `Option::None`, then coerce the payload.
/// - Concrete non-optional `-> T`: unwrap single-layer `Option::Some(v)` -> `v`.
/// - Numeric/composite coercions: signed/unsigned width wrap, int->float /
///   f64<->f32, tuple/array/dict element coercion, symbol->text.
/// Bug: `seed_interpreter_lambda_result_not_converted_2026-12-31`.
pub(crate) fn convert_lambda_return_value(value: Value, return_type: Option<&Type>) -> Value {
    let Some(raw_ty) = return_type else {
        return value;
    };
    let resolved = crate::interpreter::resolve_declared_type_alias(raw_ty);
    let mut ty = &resolved;
    while let Type::Capability { inner, .. } = ty {
        ty = inner.as_ref();
    }
    let optional_inner = match ty {
        Type::Optional(inner) => Some(inner.as_ref()),
        Type::Generic { name, args }
            if (name == "Option" || name == "Optional") && args.len() == 1 =>
        {
            Some(&args[0])
        }
        _ => None,
    };
    if let Some(inner) = optional_inner {
        let inner_is_any = matches!(inner, Type::Simple(name) if name == "any" || name == "Any");
        if inner_is_any {
            return value;
        }
        return match value {
            Value::Enum {
                enum_name,
                variant,
                payload: Some(payload),
            } if enum_name == "Option" => Value::Enum {
                enum_name,
                variant,
                payload: Some(Box::new(coerce_lambda_value_for_type(*payload, inner))),
            },
            Value::Enum { ref enum_name, .. } if enum_name == "Option" => value,
            Value::Nil => Value::Enum {
                enum_name: "Option".to_string(),
                variant: "None".to_string(),
                payload: None,
            },
            other => {
                let coerced = coerce_lambda_value_for_type(other, inner);
                crate::interpreter::note_enum_payload_function(
                    "lambda-return-some-wrap",
                    "Option",
                    "Some",
                    0,
                    &coerced,
                );
                Value::Enum {
                    enum_name: "Option".to_string(),
                    variant: "Some".to_string(),
                    payload: Some(Box::new(coerced)),
                }
            }
        };
    }
    let unwrapped = if let Value::Enum {
        ref enum_name,
        ref variant,
        ref payload,
    } = value
    {
        if enum_name == "Option"
            && variant == "Some"
            && crate::interpreter::interpreter_call::return_type_unwraps_option_some(ty)
        {
            match payload {
                Some(inner) => (**inner).clone(),
                None => value,
            }
        } else {
            value
        }
    } else {
        value
    };
    coerce_lambda_value_for_type(unwrapped, ty)
}

/// Evaluate a lambda body in `env`, forcing a multi-line (`DoBlock` /
/// `UnsafeBlock`) body instead of reifying it into a `Value::BlockClosure`,
/// and converting the result to the lambda's declared `return_type` if present.
#[allow(clippy::too_many_arguments)] // reason: interpreter context plus optional declared return type
pub(crate) fn eval_lambda_body(
    body: &Expr,
    return_type: Option<&Type>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let _fn_return_guard = crate::interpreter::push_current_fn_return_type(return_type.cloned());
    let _expected_target_guard = crate::interpreter::push_expected_target_type(return_type.cloned());
    let nodes = match body {
        Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => nodes,
        _ => {
            let res = match evaluate_expr(body, env, functions, classes, enums, impl_methods) {
                Err(CompileError::ArmReturn(v)) => Ok(*v),
                other => other,
            };
            crate::interpreter::interpreter_call::publish_live_bound_globals(env);
            return res.map(|v| convert_lambda_return_value(v, return_type));
        }
    };
    let block = Block {
        statements: nodes.clone(),
        ..Default::default()
    };
    let (flow, last_val) =
        match crate::interpreter::block_exec::exec_block_fn(&block, env, functions, classes, enums, impl_methods) {
            Ok(pair) => {
                crate::interpreter::interpreter_call::publish_live_bound_globals(env);
                pair
            }
            Err(CompileError::ArmReturn(v)) => {
                crate::interpreter::interpreter_call::publish_live_bound_globals(env);
                return Ok(convert_lambda_return_value(*v, return_type));
            }
            Err(err) => return Err(err),
        };
    let raw = match flow {
        // A `return` (bare or valued) inside a lambda body leaves THIS lambda,
        // yielding its value (Nil for bare `return`) to the collection/caller,
        // matching `exec_lambda_impl` and the Cranelift JIT.
        // (`TryError` still propagates via `?` above.)
        Control::Return(v) => v,
        _ => last_val.unwrap_or(Value::Nil),
    };
    Ok(convert_lambda_return_value(raw, return_type))
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_parser::ast::{IfStmt, Node, ReturnStmt};
    use simple_parser::token::Span;

    fn dummy_span() -> Span {
        Span::new(0, 0, 1, 1)
    }

    fn return_node(value: Option<Expr>) -> Node {
        Node::Return(ReturnStmt {
            span: dummy_span(),
            value,
        })
    }

    #[test]
    fn bare_return_in_lambda_body_yields_nil_not_arm_return() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let body = Expr::DoBlock(vec![
            return_node(None),
            Node::Expression(Expr::Bool(true)),
        ]);
        let res = eval_lambda_body(&body, None, &mut env, &mut functions, &mut classes, &enums, &impl_methods);
        assert_eq!(res.expect("bare return in lambda must not escape enclosing fn"), Value::Nil);
    }

    #[test]
    fn valued_return_in_lambda_body_yields_value_not_arm_return() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let body = Expr::DoBlock(vec![
            Node::If(IfStmt {
                span: dummy_span(),
                is_suspend: false,
                let_pattern: None,
                condition: Expr::Bool(true),
                then_block: Block {
                    statements: vec![return_node(Some(Expr::Bool(true)))],
                    ..Default::default()
                },
                elif_branches: vec![],
                else_block: None,
            }),
            Node::Expression(Expr::Bool(false)),
        ]);
        let res = eval_lambda_body(&body, None, &mut env, &mut functions, &mut classes, &enums, &impl_methods);
        assert_eq!(res.expect("valued return in lambda must return from lambda"), Value::Bool(true));
    }

    #[test]
    fn arm_return_in_lambda_expression_yields_value_not_arm_return() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let body = Expr::If {
            let_pattern: None,
            condition: Box::new(Expr::Bool(true)),
            then_branch: Box::new(Expr::DoBlock(vec![return_node(Some(Expr::Integer(42)))])),
            else_branch: Some(Box::new(Expr::Integer(0))),
        };
        let res = eval_lambda_body(&body, None, &mut env, &mut functions, &mut classes, &enums, &impl_methods);
        assert_eq!(res.expect("arm return in lambda must return from lambda"), Value::Int(42));
    }
}
