// Mock library for interpreter
// Matchers: mock, spy, any, eq, be, gt, lt, contains, etc.

use std::sync::Arc;
use super::core::{eval_arg, eval_arg_int};
use crate::error::{CompileError, ErrorContext, codes};
use crate::interpreter::evaluate_expr;
use crate::value::*;
use simple_parser::ast::{Argument, ClassDef, EnumDef, FunctionDef};
use std::collections::HashMap;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

/// Every name `eval_mock_builtin` answers. Kept beside the match so the two
/// cannot drift; `mock_names_cover_builtin_arms` pins it.
pub(super) const MOCK_BUILTIN_NAMES: &[&str] = &[
    "mock", "spy", "any", "eq", "be", "be_gt", "be_lt", "be_gte", "be_lte", "be_nil", "be_empty", "include",
    "start_with", "end_with", "gt", "lt", "gte", "lte", "contains", "starts_with", "ends_with", "of_type",
];

pub(super) fn eval_mock_builtin(
    name: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    match name {
        "mock" => {
            let type_name = eval_arg(
                args,
                0,
                Value::text("Mock".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let type_str = match &type_name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s.clone(),
                _ => "Mock".to_string(),
            };
            Ok(Some(Value::Mock(crate::value::MockValue::new(type_str))))
        }
        "spy" => {
            let type_name = eval_arg(
                args,
                0,
                Value::text("Spy".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let type_str = match &type_name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s.clone(),
                _ => "Spy".to_string(),
            };
            Ok(Some(Value::Mock(crate::value::MockValue::new_spy(type_str))))
        }
        "any" => Ok(Some(Value::Matcher(crate::value::MatcherValue::Any))),
        "eq" | "be" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::Exact(Box::new(val)))))
        }
        "be_gt" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::GreaterThan(n))))
        }
        "be_lt" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::LessThan(n))))
        }
        "be_gte" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::GreaterOrEqual(n))))
        }
        "be_lte" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::LessOrEqual(n))))
        }
        "be_nil" => Ok(Some(Value::Matcher(crate::value::MatcherValue::Exact(Box::new(
            Value::Nil,
        ))))),
        "be_empty" => Ok(Some(Value::Matcher(crate::value::MatcherValue::Custom(Box::new(
            Value::Nil,
        ))))),
        "include" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            match &val {
                Value::Str(s) => Ok(Some(Value::Matcher(crate::value::MatcherValue::Contains(
                    s.as_ref().clone(),
                )))),
                _ => Ok(Some(Value::Matcher(crate::value::MatcherValue::Exact(Box::new(val))))),
            }
        }
        "start_with" => {
            let s = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let s_str = match &s {
                Value::Str(s) => s.as_ref().clone(),
                _ => "".to_string(),
            };
            Ok(Some(Value::Matcher(crate::value::MatcherValue::StartsWith(s_str))))
        }
        "end_with" => {
            let s = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let s_str = match &s {
                Value::Str(s) => s.as_ref().clone(),
                _ => "".to_string(),
            };
            Ok(Some(Value::Matcher(crate::value::MatcherValue::EndsWith(s_str))))
        }
        "gt" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::GreaterThan(n))))
        }
        "lt" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::LessThan(n))))
        }
        "gte" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::GreaterOrEqual(n))))
        }
        "lte" => {
            let n = eval_arg_int(args, 0, 0, env, functions, classes, enums, impl_methods, "mock matcher")?;
            Ok(Some(Value::Matcher(crate::value::MatcherValue::LessOrEqual(n))))
        }
        "contains" => {
            let s = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let s_str = match &s {
                Value::Str(s) => s.as_ref().clone(),
                _ => "".to_string(),
            };
            Ok(Some(Value::Matcher(crate::value::MatcherValue::Contains(s_str))))
        }
        "starts_with" => {
            let s = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let s_str = match &s {
                Value::Str(s) => s.as_ref().clone(),
                _ => "".to_string(),
            };
            Ok(Some(Value::Matcher(crate::value::MatcherValue::StartsWith(s_str))))
        }
        "ends_with" => {
            let s = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let s_str = match &s {
                Value::Str(s) => s.as_ref().clone(),
                _ => "".to_string(),
            };
            Ok(Some(Value::Matcher(crate::value::MatcherValue::EndsWith(s_str))))
        }
        "of_type" => {
            let type_name = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let type_str = match &type_name {
                Value::Str(s) => s.as_ref().clone(),
                _ => "".to_string(),
            };
            Ok(Some(Value::Matcher(crate::value::MatcherValue::OfType(type_str))))
        }
        _ => Ok(None),
    }
}

#[cfg(test)]
mod mock_name_tests {
    use super::MOCK_BUILTIN_NAMES;

    #[test]
    fn mock_names_cover_builtin_arms() {
        let src = include_str!("mock.rs");
        let body = &src[src.find("    match name {").expect("match")..src.find("        _ => Ok(None),").expect("fallback")];
        for line in body.lines() {
            let line = line.trim_start();
            if !line.starts_with('"') || !line.contains("=>") {
                continue;
            }
            for arm in line.split("=>").next().unwrap().split('|') {
                let arm = arm.trim().trim_matches('"');
                assert!(MOCK_BUILTIN_NAMES.contains(&arm), "mock arm `{arm}` missing from MOCK_BUILTIN_NAMES");
            }
        }
    }
}
