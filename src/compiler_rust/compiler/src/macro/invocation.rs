use std::sync::Arc;
use super::expansion::expand_user_macro;
use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::{evaluate_expr, Enums, ImplMethods};
use crate::value::{Env, Value};
use simple_parser::ast::{BinOp, ClassDef, Expr, FunctionDef, MacroArg};
use std::collections::HashMap;

/// Trust `.?`'s own presence decision instead of re-testing the payload's
/// truthiness. `expr.?` (`Expr::ExistsCheck`) already evaluates to "the
/// unwrapped value if present, `Value::Nil` if absent" -- feeding that value
/// back through generic `Value::truthy()` re-decides presence a second time,
/// this time from the *payload's* truthiness, and wrongly rejects
/// `Some(0)`/`Some(false)`/etc. Mirrors N2's `is_condition_present`
/// (interpreter_control.rs, if/elif/while/match-guard sites; see
/// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
/// applied here to the `assert!(expr)` macro's condition argument (sibling of
/// interpreter_macro_invocation.rs's copy of this same builtin).
fn is_condition_present(condition_expr: &Expr, val: &Value) -> bool {
    if matches!(condition_expr, Expr::ExistsCheck(_)) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

/// Convert an expression to its source code string representation
fn expr_to_source_string(expr: &Expr) -> String {
    match expr {
        Expr::Integer(i) => i.to_string(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::String(s) => format!("\"{}\"", s),
        Expr::Identifier(name) => name.clone(),
        Expr::Binary { op, left, right } => {
            let op_str = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::Eq => "==",
                BinOp::NotEq => "!=",
                BinOp::Lt => "<",
                BinOp::LtEq => "<=",
                BinOp::Gt => ">",
                BinOp::GtEq => ">=",
                BinOp::And => "and",
                BinOp::Or => "or",
                _ => "?",
            };
            format!(
                "({} {} {})",
                expr_to_source_string(left),
                op_str,
                expr_to_source_string(right)
            )
        }
        Expr::Unary { op, operand } => {
            let op_str = match op {
                simple_parser::ast::UnaryOp::Neg => "-",
                simple_parser::ast::UnaryOp::Not => "not ",
                _ => "?",
            };
            format!("{}{}", op_str, expr_to_source_string(operand))
        }
        Expr::Call { callee, args } => {
            let args_str: Vec<String> = args.iter().map(|a| expr_to_source_string(&a.value)).collect();
            format!("{}({})", expr_to_source_string(callee), args_str.join(", "))
        }
        Expr::MethodCall {
            receiver, method, args, ..
        } => {
            let args_str: Vec<String> = args.iter().map(|a| expr_to_source_string(&a.value)).collect();
            format!(
                "{}.{}({})",
                expr_to_source_string(receiver),
                method,
                args_str.join(", ")
            )
        }
        Expr::FieldAccess { receiver, field } => {
            format!("{}.{}", expr_to_source_string(receiver), field)
        }
        Expr::Index { receiver, index } => {
            format!("{}[{}]", expr_to_source_string(receiver), expr_to_source_string(index))
        }
        Expr::Array(items) => {
            let items_str: Vec<String> = items.iter().map(expr_to_source_string).collect();
            format!("[{}]", items_str.join(", "))
        }
        Expr::Tuple(items) => {
            let items_str: Vec<String> = items.iter().map(expr_to_source_string).collect();
            format!("({})", items_str.join(", "))
        }
        Expr::Lambda { params, .. } => {
            let params_str: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
            format!("fn({}) -> ...", params_str.join(", "))
        }
        Expr::If {
            condition, else_branch, ..
        } => {
            let else_str = else_branch
                .as_ref()
                .map(|e| format!(" else {}", expr_to_source_string(e)))
                .unwrap_or_default();
            format!("if {}: ...{}", expr_to_source_string(condition), else_str)
        }
        Expr::Nil => "nil".to_string(),
        _ => format!("{:?}", expr), // Fallback for complex expressions
    }
}

/// Arguments whose values the macro may read from the calling scope.
pub(crate) fn macro_value_args<'a>(name: &str, args: &'a [MacroArg]) -> &'a [MacroArg] {
    match name {
        "stringify" => &[],
        "assert" | "dbg" | "panic" => &args[..args.len().min(1)],
        "assert_eq" | "assert_unit" => args.get(..2).unwrap_or(&[]),
        _ => args,
    }
}

pub(crate) fn evaluate_macro_invocation(
    name: &str,
    macro_args: &[MacroArg],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    match name {
        "println" => {
            let mut output = String::new();
            for arg in macro_args {
                let MacroArg::Expr(e) = arg;
                let val = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                output.push_str(&val.to_display_string());
            }
            println!("{}", output);
            Ok(Value::Nil)
        }
        "print" => {
            for arg in macro_args {
                let MacroArg::Expr(e) = arg;
                let val = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                print!("{}", val.to_display_string());
            }
            Ok(Value::Nil)
        }
        "vec" => {
            let mut items = Vec::new();
            for arg in macro_args {
                let MacroArg::Expr(e) = arg;
                items.push(evaluate_expr(e, env, functions, classes, enums, impl_methods)?);
            }
            Ok(Value::array(items))
        }
        "assert" => {
            if let Some(MacroArg::Expr(e)) = macro_args.first() {
                let val = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                if !is_condition_present(e, &val) {
                    let ctx = ErrorContext::new()
                        .with_code(codes::ASSERTION_FAILED)
                        .with_help("the assertion condition evaluated to false");
                    return Err(CompileError::semantic_with_context("assertion failed", ctx));
                }
            }
            Ok(Value::Nil)
        }
        "assert_eq" => {
            if macro_args.len() >= 2 {
                let (MacroArg::Expr(left), MacroArg::Expr(right)) = (&macro_args[0], &macro_args[1]);
                let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                if left_val != right_val {
                    return Err(crate::error::factory::assertion_failed(&left_val, &right_val));
                }
            }
            Ok(Value::Nil)
        }
        "assert_unit" => {
            // assert_unit!(value, "unit_type") - validate value is of expected unit type
            if macro_args.len() >= 2 {
                let (MacroArg::Expr(value_expr), MacroArg::Expr(type_expr)) = (&macro_args[0], &macro_args[1]);
                let value = evaluate_expr(value_expr, env, functions, classes, enums, impl_methods)?;
                let type_val = evaluate_expr(type_expr, env, functions, classes, enums, impl_methods)?;

                // Extract type name from string or symbol
                let type_name = match &type_val {
                    Value::Str(s) => s.as_ref().clone(),
                    Value::Symbol(s) => s.clone(),
                    _ => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_OPERATION)
                            .with_help("provide a string or symbol representing the unit type");
                        return Err(CompileError::semantic_with_context(
                            "assert_unit: second argument must be a string or symbol representing the unit type",
                            ctx,
                        ));
                    }
                };

                // Check if the type is a valid unit type
                if !crate::interpreter::is_unit_type(&type_name) {
                    return Err(crate::error::factory::invalid_unit_type(&type_name));
                }

                // Validate the value against the unit type
                if let Err(e) = crate::interpreter::validate_unit_type(&value, &type_name) {
                    return Err(crate::error::factory::unit_assertion_failed(&e));
                }
            } else {
                let ctx = ErrorContext::new()
                    .with_code(codes::ARGUMENT_COUNT_MISMATCH)
                    .with_help("assert_unit requires two arguments: value and unit type");
                return Err(CompileError::semantic_with_context(
                    "assert_unit requires two arguments: assert_unit!(value, \"unit_type\")",
                    ctx,
                ));
            }
            Ok(Value::Nil)
        }
        "panic" => {
            let msg = macro_args
                .first()
                .map(|arg| {
                    if let MacroArg::Expr(e) = arg {
                        evaluate_expr(e, env, functions, classes, enums, impl_methods)
                            .map(|v| v.to_display_string())
                            .unwrap_or_else(|_| "panic".into())
                    } else {
                        "panic".into()
                    }
                })
                .unwrap_or_else(|| "explicit panic".into());
            Err(crate::error::factory::panic_macro(&msg))
        }
        "format" => {
            let mut output = String::new();
            for arg in macro_args {
                let MacroArg::Expr(e) = arg;
                let val = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                output.push_str(&val.to_display_string());
            }
            Ok(Value::text(output))
        }
        "dbg" => {
            if let Some(MacroArg::Expr(e)) = macro_args.first() {
                let val = evaluate_expr(e, env, functions, classes, enums, impl_methods)?;
                eprintln!("[dbg] {:?}", val);
                Ok(val)
            } else {
                Ok(Value::Nil)
            }
        }
        "stringify" => {
            // Convert expression to its source code string representation
            if let Some(MacroArg::Expr(e)) = macro_args.first() {
                Ok(Value::text(expr_to_source_string(e)))
            } else {
                Ok(Value::text(String::new()))
            }
        }
        _ => {
            let macro_def = crate::interpreter::USER_MACROS.with(|cell| cell.borrow().get(name).cloned());
            if let Some(m) = macro_def {
                expand_user_macro(&m, macro_args, env, functions, classes, enums, impl_methods)
            } else {
                // E1401 - Macro Undefined
                let ctx = ErrorContext::new()
                    .with_code(codes::MACRO_UNDEFINED)
                    .with_help("check that the macro is defined and in scope")
                    .with_note("ensure the macro name is spelled correctly");
                Err(CompileError::semantic_with_context(
                    format!("macro `{}!` is not defined", name),
                    ctx,
                ))
            }
        }
    }
}

// Lane C10 regression coverage: the `assert!(expr)` macro's condition
// argument must trust `.?`'s own presence decision instead of re-testing
// the unwrapped payload's truthiness (sibling of
// interpreter_macro_invocation.rs's copy of this same builtin). See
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
