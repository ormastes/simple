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
use simple_parser::ast::{Block, ClassDef, Expr, FunctionDef};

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
                eval_lambda_body(default, &mut local_env, functions, classes, enums, impl_methods)?
            }
            (None, None) => Value::Nil,
        };
        local_env.insert(param.clone(), val);
    }
    Ok(local_env)
}

/// Evaluate a lambda body in `env`, forcing a multi-line (`DoBlock` /
/// `UnsafeBlock`) body instead of reifying it into a `Value::BlockClosure`.
pub(crate) fn eval_lambda_body(
    body: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let _expected_target_guard = crate::interpreter::push_expected_target_type(None);
    let nodes = match body {
        Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => nodes,
        _ => {
            let res = match evaluate_expr(body, env, functions, classes, enums, impl_methods) {
                Err(CompileError::ArmReturn(v)) => Ok(*v),
                other => other,
            };
            crate::interpreter::interpreter_call::publish_live_bound_globals(env);
            return res;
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
                return Ok(*v);
            }
            Err(err) => return Err(err),
        };
    match flow {
        // A `return` (bare or valued) inside a lambda body leaves THIS lambda,
        // yielding its value (Nil for bare `return`) to the collection/caller,
        // matching `exec_lambda_impl` and the Cranelift JIT.
        // (`TryError` still propagates via `?` above.)
        Control::Return(v) => Ok(v),
        _ => Ok(last_val.unwrap_or(Value::Nil)),
    }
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
        let res = eval_lambda_body(&body, &mut env, &mut functions, &mut classes, &enums, &impl_methods);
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
        let res = eval_lambda_body(&body, &mut env, &mut functions, &mut classes, &enums, &impl_methods);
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
        let res = eval_lambda_body(&body, &mut env, &mut functions, &mut classes, &enums, &impl_methods);
        assert_eq!(res.expect("arm return in lambda must return from lambda"), Value::Int(42));
    }
}
