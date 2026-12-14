//! Context method dispatch (part of interpreter module)
//!
//! Handles method dispatch for context objects, including method_missing hooks
//! and value-to-expression conversion.

use std::sync::Arc;
use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{Env, Value};
use simple_parser::ast::{Argument, ClassDef, Expr, FunctionDef};
use std::collections::HashMap;

// Import parent interpreter types and functions
use super::interpreter_helpers::{find_and_exec_method, try_method_missing};
use super::interpreter_method::find_and_exec_method_with_self;
use super::{call_callable_field, evaluate_expr, Enums, ImplMethods, CONTEXT_OBJECT};

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(super) fn dispatch_context_method(
    ctx: &Value,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    if let Value::Object { class, fields } = ctx {
        // Try to find and execute the method, tracking self updates
        if let Some((result, updated_self)) = find_and_exec_method_with_self(
            method,
            args,
            class.as_str(),
            fields,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )? {
            // Update the context object with the modified self
            CONTEXT_OBJECT.with(|cell| *cell.borrow_mut() = Some(updated_self));
            return Ok(result);
        }
        // Try method_missing hook if direct method not found
        if let Some(result) = try_method_missing(
            method,
            args,
            class.as_str(),
            fields,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )? {
            return Ok(result);
        }
    } else if let Value::ClassInstance(instance) = ctx {
        // Reference-identity `class` instances mutate behind a shared RwLock:
        // bind `self` to the ClassInstance itself (the single-key `{"self": value}`
        // convention honoured by `exec_function_inner`), so `self.field` reads and
        // `me` writes keep reference semantics instead of wrapping the instance in
        // a fresh `Value::Object`.
        let class_name = instance.class();
        let self_fields = Arc::new(HashMap::from([("self".to_string(), ctx.clone())]));
        if let Some(result) = find_and_exec_method(
            method,
            args,
            class_name,
            &self_fields,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )? {
            return Ok(result);
        }
        if let Some(field_value) = instance.field(method) {
            if let Some(result) =
                call_callable_field(&field_value, args, env, functions, classes, enums, impl_methods)?
            {
                return Ok(result);
            }
        }
        if let Some(result) = try_method_missing(
            method,
            args,
            class_name,
            &self_fields,
            env,
            functions,
            classes,
            enums,
            impl_methods,
        )? {
            return Ok(result);
        }
    } else {
        let recv_expr = value_to_expr(ctx)?;
        let method_call = Expr::MethodCall {
            receiver: Box::new(recv_expr),
            method: method.to_string(),
            args: args.to_vec(),
            generic_args: vec![],
        };
        return evaluate_expr(&method_call, env, functions, classes, enums, impl_methods);
    }

    // E3009 - Method Not Found
    let err_ctx = ErrorContext::new()
        .with_code(codes::METHOD_NOT_FOUND)
        .with_help("check that the method is defined for this context type")
        .with_note("ensure the method name is spelled correctly");
    Err(CompileError::semantic_with_context(
        format!("context object has no method `{}`", method),
        err_ctx,
    ))
}

fn value_to_expr(val: &Value) -> Result<Expr, CompileError> {
    Ok(match val {
        Value::Int(i) => Expr::Integer(*i),
        Value::Bool(b) => Expr::Bool(*b),
        Value::Str(s) => Expr::String(s.as_ref().clone()),
        Value::Symbol(s) => Expr::Symbol(s.clone()),
        Value::Nil => Expr::Nil,
        Value::Array(items) => {
            let exprs: Result<Vec<_>, _> = items.iter().map(value_to_expr).collect();
            Expr::Array(exprs?)
        }
        Value::Tuple(items) => {
            let exprs: Result<Vec<_>, _> = items.iter().map(value_to_expr).collect();
            Expr::Tuple(exprs?)
        }
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("Only primitive values and collections (Array, Tuple) can be converted to expressions");
            return Err(CompileError::semantic_with_context(
                format!("cannot convert {} value to expression", val.type_name()),
                ctx,
            ));
        }
    })
}
