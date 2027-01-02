//! Method dispatch and method_missing hooks

use crate::error::{codes, CompileError, ErrorContext};
use crate::semantics::{cast_float_to_numeric, cast_int_to_numeric, CastNumericResult, NumericType};
use crate::value::{format_f32_display, format_f64_display, Env, OptionVariant, ResultVariant, Value, METHOD_MISSING};
use simple_parser::ast::{Argument, ClassDef, EnumDef, Expr, FunctionDef};
use std::collections::HashMap;
use std::sync::Arc;

use super::super::{
    evaluate_expr, evaluate_method_call_with_self_update, exec_function, Control, Enums, ImplMethods,
    BLANKET_IMPL_METHODS, TRAIT_IMPLS,
};
use crate::interpreter::interpreter_call::{exec_function_with_values, exec_function_with_values_and_self};

/// Trust `.?`'s own presence decision instead of re-testing the payload's
/// truthiness. `expr.?` (`Expr::ExistsCheck`) already evaluates to "the
/// unwrapped value if present, `Value::Nil` if absent" -- feeding that value
/// back through generic `Value::truthy()` re-decides presence a second time,
/// this time from the *payload's* truthiness, and wrongly rejects
/// `Some(0)`/`Some(false)`/etc. Mirrors N2's `is_condition_present`
/// (interpreter_control.rs, if/elif/while/match-guard sites; see
/// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
/// applied here to lambda-predicate bodies (filter/any/all dispatch).
fn is_condition_present(condition_expr: &Expr, val: &Value) -> bool {
    if matches!(condition_expr, Expr::ExistsCheck(_)) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn call_method_on_value(
    recv_val: Value,
    method: &str,
    _args: &[Value],
    _env: &mut Env,
    _functions: &mut HashMap<String, Arc<FunctionDef>>,
    _classes: &mut HashMap<String, Arc<ClassDef>>,
    _enums: &Enums,
    _impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    call_method_on_value_with_args(
        recv_val,
        method,
        _args,
        None,
        _env,
        _functions,
        _classes,
        _enums,
        _impl_methods,
    )
}

#[allow(clippy::too_many_arguments)]
fn exec_method_with_values_and_self_checked(
    func: &FunctionDef,
    args: &[Value],
    arg_exprs: Option<&[Argument]>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
    self_ctx: Option<(&str, &Arc<HashMap<String, Value>>)>,
) -> Result<Value, CompileError> {
    if let Some(exprs) = arg_exprs {
        crate::interpreter::interpreter_call::reject_accessor_args(&func.name, &func.params, exprs, env, functions, classes, enums)?;
        crate::interpreter::interpreter_call::reject_typed_literal_args_with_self(
            &func.params,
            exprs,
            self_ctx.is_some(),
        )
        .map_err(|e| crate::interpreter::interpreter_call::name_callee(e, func))?;
    }
    exec_function_with_values_and_self(
        func,
        args,
        env,
        functions,
        classes,
        enums,
        impl_methods,
        self_ctx,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn call_method_on_value_with_args(
    recv_val: Value,
    method: &str,
    _args: &[Value],
    arg_exprs: Option<&[Argument]>,
    _env: &mut Env,
    _functions: &mut HashMap<String, Arc<FunctionDef>>,
    _classes: &mut HashMap<String, Arc<ClassDef>>,
    _enums: &Enums,
    _impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let recv_val = recv_val.deref_pointer();

    if _env.nonlocal_overlay_len() != 0
        && _args.iter().any(|val| {
            matches!(
                val,
                Value::Lambda { .. }
                    | Value::BlockClosure { .. }
                    | Value::Function { .. }
                    | Value::NativeFunction(_)
            )
        })
    {
        crate::interpreter::interpreter_call::publish_before_block_clone(_env);
    }

    // Packed `[u8]` in chained position (e.g. `result.unwrap().len()`): answer
    // the metadata ops without widening, and give every other method the same
    // boxed `u8` elements the Array arms below handle. Before `[u8]` bindings
    // became packed this receiver was rare; it errored "method 'len' not found
    // on value of type array in nested call context".
    if let Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) = &recv_val {
        match method {
            "len" | "length" => return Ok(Value::Int(bytes.len() as i64)),
            "is_empty" => return Ok(Value::Bool(bytes.is_empty())),
            _ => {}
        }
        let elements: Vec<Value> = bytes
            .iter()
            .map(|byte| Value::UInt {
                value: u64::from(*byte),
                width: 8,
            })
            .collect();
        let widened = if matches!(recv_val, Value::FrozenByteArray(_)) {
            Value::frozen_array(elements)
        } else {
            Value::array(elements)
        };
        return call_method_on_value_with_args(
            widened,
            method,
            _args,
            arg_exprs,
            _env,
            _functions,
            _classes,
            _enums,
            _impl_methods,
        );
    }

    // Raw-byte text fragment in chained position (`x.slice(a, b).byte_at(i)`
    // where the cut split a codepoint): same byte-transparent fast paths as
    // the direct StrBytes arm in interpreter_method/mod.rs, then the same
    // lossy display-boundary fallback for string-shaped methods. Without this
    // arm every method on a nested StrBytes receiver fell to METHOD_NOT_FOUND.
    if let Value::StrBytes(bytes) = &recv_val {
        match method {
            "len" | "length" | "byte_len" => return Ok(Value::Int(bytes.len() as i64)),
            "is_empty" => return Ok(Value::Bool(bytes.is_empty())),
            "byte_at" => {
                // Raw byte at a byte index; negative/out-of-range read as 0,
                // matching the direct arm (interpreter_method/string.rs).
                let idx = _args.first().and_then(|v| v.as_int().ok()).unwrap_or(-1);
                if idx < 0 {
                    return Ok(Value::Int(0));
                }
                return Ok(Value::Int(bytes.get(idx as usize).map_or(0, |b| *b as i64)));
            }
            "bytes" | "to_bytes" => {
                return Ok(Value::array(bytes.iter().map(|b| Value::Int(*b as i64)).collect::<Vec<Value>>()));
            }
            _ => {}
        }
        let widened = Value::text(String::from_utf8_lossy(bytes).into_owned());
        return call_method_on_value_with_args(
            widened,
            method,
            _args,
            arg_exprs,
            _env,
            _functions,
            _classes,
            _enums,
            _impl_methods,
        );
    }

    // Handle common methods for chained calls
    match &recv_val {
        // String methods
        Value::Str(s) => match method {
            "len" | "length" | "char_count" => return Ok(Value::Int(crate::interpreter::text_cp_len(s) as i64)),
            // Mirrors interpreter_method/string.rs: UTF-8 byte count. Missing here,
            // `x.f().byte_len()` hit METHOD_NOT_FOUND "in nested call context".
            "byte_len" => return Ok(Value::Int(s.len() as i64)),
            "char_code_at" => {
                let idx = _args.first().and_then(|v| v.as_int().ok()).unwrap_or(-1);
                if idx < 0 {
                    return Ok(Value::Int(0));
                }
                return Ok(Value::Int(s.chars().nth(idx as usize).map_or(0, |c| c as i64)));
            }
            // Mirrors interpreter_method/string.rs: raw BYTE at a BYTE index,
            // 0 for a negative or out-of-range index. Missing here,
            // `value.slice(1, 4).byte_at(2)` hit METHOD_NOT_FOUND "in nested
            // call context" (todo row 934 item a; the text_slice_substring_spec
            // embedded-NUL case).
            "byte_at" => {
                let idx = _args.first().and_then(|v| v.as_int().ok()).unwrap_or(-1);
                if idx < 0 {
                    return Ok(Value::Int(0));
                }
                return Ok(Value::Int(s.as_bytes().get(idx as usize).map_or(0, |b| *b as i64)));
            }
            "char_at" | "at" => {
                let idx = _args.first().and_then(|v| v.as_int().ok()).unwrap_or(-1);
                if idx < 0 {
                    return Ok(Value::text(String::new()));
                }
                return Ok(Value::text(s.chars().nth(idx as usize).map(|c| c.to_string()).unwrap_or_default()));
            }
            "is_empty" => return Ok(Value::Bool(s.is_empty())),
            "to_string" => return Ok(Value::shared_text(s.clone())),
            "chars" => return Ok(Value::array(s.chars().map(|c| Value::text(c.to_string())).collect::<Vec<Value>>())),
            // Same shape as the direct-receiver arm (interpreter_method/string.rs)
            // and `rt_string_bytes`: one Int per UTF-8 byte, never per char.
            "bytes" | "to_bytes" => return Ok(Value::array(s.bytes().map(|b| Value::Int(b as i64)).collect::<Vec<Value>>())),
            "trim" | "strip" => return Ok(Value::text(s.trim().to_string())),
            "to_upper" | "upper" | "uppercase" => return Ok(Value::text(s.to_uppercase())),
            "to_lower" | "lower" | "lowercase" => return Ok(Value::text(s.to_lowercase())),
            "contains" | "includes" => {
                if let Some(Value::Str(needle)) = _args.first() {
                    return Ok(Value::Bool(s.contains(needle.as_str())));
                }
                return Ok(Value::Bool(false));
            }
            "starts_with" => {
                if let Some(Value::Str(needle)) = _args.first() {
                    return Ok(Value::Bool(s.starts_with(needle.as_str())));
                }
                return Ok(Value::Bool(false));
            }
            "ends_with" => {
                if let Some(Value::Str(needle)) = _args.first() {
                    return Ok(Value::Bool(s.ends_with(needle.as_str())));
                }
                return Ok(Value::Bool(false));
            }
            "replace" => {
                let old = _args.first().map(Value::to_key_string).unwrap_or_default();
                let new = _args.get(1).map(Value::to_key_string).unwrap_or_default();
                return Ok(Value::text(s.replace(&old, &new)));
            }
            "replace_first" => {
                let old = _args.first().map(Value::to_key_string).unwrap_or_default();
                let new = _args.get(1).map(Value::to_key_string).unwrap_or_default();
                return Ok(Value::text(s.replacen(&old, &new, 1)));
            }
            "split" => {
                let sep = _args
                    .first()
                    .map(Value::to_key_string)
                    .unwrap_or_else(|| " ".to_string());
                let limit = match _args.get(1) {
                    Some(value) => value.as_int().unwrap_or(0),
                    None => 0,
                };
                let raw_parts: Vec<String> = if limit > 0 && sep.is_empty() {
                    let chars: Vec<char> = s.chars().collect();
                    if limit == 1 {
                        vec![s.to_string()]
                    } else {
                        let head = ((limit - 1) as usize).min(chars.len());
                        let mut bounded: Vec<String> = chars[..head].iter().map(char::to_string).collect();
                        bounded.push(chars[head..].iter().collect());
                        bounded
                    }
                } else if limit > 0 {
                    s.splitn(limit as usize, &sep).map(str::to_string).collect()
                } else {
                    s.split(&sep).map(str::to_string).collect()
                };
                return Ok(Value::array(raw_parts.into_iter().map(Value::text).collect::<Vec<Value>>()));
            }
            "find_str" | "find" | "index_of" => {
                // Keep nested temporary-text dispatch aligned with the ordinary
                // string-method path. All three aliases consume the optional
                // byte offset `(needle, start)`; `find`/`find_str` used to drop
                // it silently and answer from position 0. Without these aliases,
                // `source.substring(start).find(needle)` reached METHOD_NOT_FOUND
                // even though binding the substring first dispatched correctly.
                if let Some(Value::Str(needle)) = _args.first() {
                    let start_raw = _args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(0);
                    let start = start_raw.max(0) as usize;
                    let bytes = s.as_bytes();
                    let nb = needle.as_bytes();
                    if nb.is_empty() {
                        return Ok(Value::Int(start.min(bytes.len()) as i64));
                    }
                    if start >= bytes.len() {
                        return Ok(Value::Int(-1));
                    }
                    return Ok(match bytes[start..].windows(nb.len()).position(|w| w == nb) {
                        Some(idx) => Value::Int((start + idx) as i64),
                        None => Value::Int(-1),
                    });
                }
                return Ok(Value::Int(-1));
            }
            "slice" | "substring" => {
                // Same BYTE-indexed contract as the ordinary string-method path
                // (interpreter_method/string.rs) and the native `rt_slice`:
                // `raw.trim().substring(n)` used to hit METHOD_NOT_FOUND here
                // although binding the trimmed text first dispatched correctly.
                let bytes = s.as_bytes();
                let start_raw = _args.first().and_then(|v| v.as_int().ok()).unwrap_or(0);
                let end_raw = _args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(bytes.len() as i64);
                let end = (end_raw.max(0) as usize).min(bytes.len());
                let start = (start_raw.max(0) as usize).min(end);
                if start == 0 && end == bytes.len() {
                    return Ok(Value::shared_text(s.clone()));
                }
                return Ok(Value::text_from_bytes(bytes[start..end].to_vec()));
            }
            "last_index_of" | "rfind" => {
                // Match `interpreter_method/string.rs` (`seed_nested_call_rfind_missing_2026-11-15`):
                // return the last UTF-8 byte offset or -1 so chained receivers like
                // `entry.replace("\\", "/").rfind("/")` do not fall through to METHOD_NOT_FOUND.
                let needle = _args.first().map(Value::to_key_string).unwrap_or_default();
                return Ok(match s.rfind(&needle) {
                    Some(idx) => Value::Int(idx as i64),
                    None => Value::Int(-1),
                });
            }
            "to_i64" | "to_i32" | "to_i16" | "to_i8" => {
                // Same conversion as the direct string arm (interpreter_method/string.rs).
                // This arm used to map a parse failure to nil (`"a".trim().to_i64()` -> nil
                // while `t.to_i64()` -> 97) and had no to_i32/to_i16/to_i8 arm at all
                // (METHOD_NOT_FOUND in nested call context).
                // interp_chained_receiver_to_i64_returns_nil_2026-12-16.
                return Ok(Value::Int(crate::interpreter::interpreter_method::text_to_fixed_width_int(s)));
            }
            "to_int" => {
                return Ok(match s.trim().parse::<i64>() {
                    Ok(n) => Value::some(Value::Int(n)),
                    Err(_) => Value::none(),
                });
            }
            _ => {}
        },

        // Option methods (most common in chained calls)
        Value::Enum {
            enum_name,
            variant,
            payload,
        } if enum_name == "Option" => {
            let opt_variant = OptionVariant::from_name(variant);
            match method {
                "is_some" => return Ok(Value::Bool(opt_variant == Some(OptionVariant::Some))),
                "is_none" => return Ok(Value::Bool(opt_variant == Some(OptionVariant::None))),
                "unwrap" => {
                    if opt_variant == Some(OptionVariant::Some) {
                        if let Some(val) = payload {
                            return Ok(val.as_ref().clone());
                        }
                    }
                    let ctx = ErrorContext::new()
                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                        .with_help("check that the Option contains Some before calling unwrap");
                    return Err(CompileError::semantic_with_context(
                        "called unwrap on None".to_string(),
                        ctx,
                    ));
                }
                "expect" => {
                    if opt_variant == Some(OptionVariant::Some) {
                        if let Some(val) = payload {
                            return Ok(val.as_ref().clone());
                        }
                    }
                    let msg = _args
                        .first()
                        .map(Value::to_display_string)
                        .unwrap_or_else(|| "Option was None".to_string());
                    let ctx = ErrorContext::new()
                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                        .with_help("check that the Option contains Some before calling expect");
                    return Err(CompileError::semantic_with_context(msg, ctx));
                }
                "unwrap_or" => {
                    if opt_variant == Some(OptionVariant::Some) {
                        if let Some(val) = payload {
                            return Ok(val.as_ref().clone());
                        }
                    }
                    // Return the default value from args if provided
                    if let Some(default) = _args.first() {
                        return Ok(default.clone());
                    }
                    return Ok(Value::Nil);
                }
                _ => {}
            }
        }

        // Result methods
        Value::Enum {
            enum_name,
            variant,
            payload,
        } if enum_name == "Result" => {
            let res_variant = ResultVariant::from_name(variant);
            match method {
                "is_ok" => return Ok(Value::Bool(res_variant == Some(ResultVariant::Ok))),
                "is_err" => return Ok(Value::Bool(res_variant == Some(ResultVariant::Err))),
                // Result -> Option conversion. Mirrors handle_result_methods in
                // interpreter_method/special/types.rs; without it a chained
                // `Type.static_fn(x).ok().unwrap()` fell through to
                // "method 'ok' not found on value of type enum in nested call
                // context" because this dispatcher only knew is_ok/is_err/unwrap.
                "ok" => {
                    if res_variant == Some(ResultVariant::Ok) {
                        return Ok(payload
                            .as_ref()
                            .map(|p| Value::some(p.as_ref().clone()))
                            .unwrap_or_else(Value::none));
                    }
                    return Ok(Value::none());
                }
                "err" => {
                    if res_variant == Some(ResultVariant::Err) {
                        return Ok(payload
                            .as_ref()
                            .map(|p| Value::some(p.as_ref().clone()))
                            .unwrap_or_else(Value::none));
                    }
                    return Ok(Value::none());
                }
                "unwrap" => {
                    if res_variant == Some(ResultVariant::Ok) {
                        if let Some(val) = payload {
                            return Ok(val.as_ref().clone());
                        }
                    }
                    if let Some(err_val) = payload {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INDEX_OUT_OF_BOUNDS)
                            .with_help("check that the Result is Ok before calling unwrap");
                        return Err(CompileError::semantic_with_context(
                            format!("called unwrap on Err: {}", err_val.to_display_string()),
                            ctx,
                        ));
                    }
                    let ctx = ErrorContext::new()
                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                        .with_help("check that the Result is Ok before calling unwrap");
                    return Err(CompileError::semantic_with_context(
                        "called unwrap on Err".to_string(),
                        ctx,
                    ));
                }
                "expect" => {
                    if res_variant == Some(ResultVariant::Ok) {
                        if let Some(val) = payload {
                            return Ok(val.as_ref().clone());
                        }
                    }
                    let msg = _args
                        .first()
                        .map(Value::to_display_string)
                        .unwrap_or_else(|| "Result was Err".to_string());
                    let ctx = ErrorContext::new()
                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                        .with_help("check that the Result is Ok before calling expect");
                    return Err(CompileError::semantic_with_context(msg, ctx));
                }
                "unwrap_err" => {
                    if res_variant == Some(ResultVariant::Err) {
                        if let Some(val) = payload {
                            return Ok(val.as_ref().clone());
                        }
                    }
                    let ctx = ErrorContext::new()
                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                        .with_help("check that the Result is Err before calling unwrap_err");
                    return Err(CompileError::semantic_with_context(
                        "called unwrap_err on Ok".to_string(),
                        ctx,
                    ));
                }
                _ => {}
            }
        }

        // Array methods
        Value::Array(arr) | Value::FrozenArray(arr) => {
            if matches!(&recv_val, Value::FrozenArray(_))
                && matches!(
                    method,
                    "push" | "append" | "pop" | "insert" | "remove" | "clear" | "reverse" | "sort"
                )
            {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_OPERATION)
                    .with_help("Cannot mutate a frozen array. Use freeze() to create immutable copies.");
                return Err(CompileError::semantic_with_context(
                    format!("Cannot call {}() on frozen array", method),
                    ctx,
                ));
            }
            match method {
            "push" | "append" => {
                return Ok(crate::interpreter::interpreter_method::collections::array_push_value(
                    arr,
                    _args.first().cloned().unwrap_or(Value::Nil),
                ));
            }
            "len" | "length" => return Ok(Value::Int(arr.len() as i64)),
            "is_empty" => return Ok(Value::Bool(arr.is_empty())),
            "first" => {
                return Ok(arr.first().map(|v| Value::some(v.clone())).unwrap_or_else(Value::none));
            }
            "last" => {
                return Ok(arr.last().map(|v| Value::some(v.clone())).unwrap_or_else(Value::none));
            }
            "contains" | "includes" => {
                if let Some(needle) = _args.first() {
                    return Ok(Value::Bool(arr.contains(needle)));
                }
                return Ok(Value::Bool(false));
            }
            "slice" => {
                // Mirror interpreter_method/collections.rs so chained calls such as
                // `w.bytes().slice(1, 4)` work in nested call context as well as
                // on a named binding.
                let len = arr.len() as i64;
                let start = _args.first().and_then(|v| v.as_int().ok()).unwrap_or(0);
                let end = _args.get(1).and_then(|v| v.as_int().ok()).unwrap_or(len);
                let start = super::normalize_index(start, len);
                let end = super::normalize_index(end, len).max(start);
                return Ok(Value::array(arr[start as usize..end as usize].to_vec()));
            }
            "join" => {
                // Decision 39: join takes text elements only; non-text elements stop
                // with the same error as the self-hosted interpreter and native lanes.
                let sep = _args
                    .first()
                    .and_then(|v| match v {
                        Value::Str(s) => Some(s.as_str()),
                        _ => None,
                    })
                    .unwrap_or(",");
                let mut joined: Vec<u8> = Vec::new();
                for (i, v) in arr.iter().enumerate() {
                    if i > 0 {
                        joined.extend_from_slice(sep.as_bytes());
                    }
                    match v.text_bytes_view() {
                        Some(b) => joined.extend_from_slice(b),
                        None => return Err(CompileError::runtime("join needs text elements")),
                    }
                }
                return Ok(Value::text_from_bytes(joined));
            }
            "reverse" | "reversed" => {
                let mut rev = arr.to_vec();
                rev.reverse();
                return Ok(Value::array(rev));
            }
            "concat" => {
                if let Some(other) = _args.first() {
                    if let Some(other_arr) =
                        crate::interpreter::interpreter_method::collections::generic_array_values(other)
                    {
                        let mut new_arr = arr.to_vec();
                        new_arr.extend(other_arr);
                        return Ok(Value::array(new_arr));
                    }
                }
                return Err(CompileError::semantic_with_context(
                    "concat expects an array argument",
                    ErrorContext::new().with_code(codes::TYPE_MISMATCH),
                ));
            }
            "map" => {
                match _args.first() {
                    Some(Value::Function { def, captured_env, .. }) => {
                        let mut result = Vec::new();
                        for item in arr.iter() {
                            let mut call_env = Env::clone(captured_env);
                            let val = exec_function_with_values(
                                def,
                                std::slice::from_ref(item),
                                &mut call_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            result.push(val);
                        }
                        return Ok(Value::array(result));
                    }
                    Some(Value::Lambda {
                        params,
                        body,
                        env: captured,
                    }) => {
                        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                        let mut result = Vec::new();
                        for item in arr.iter() {
                            let mut local_env = super::lambda_body::bind_lambda_params(
                                captured,
                                params,
                                std::slice::from_ref(item),
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            let val = super::lambda_body::eval_lambda_body(
                                body,
                                params.return_type(),
                                &mut local_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            result.push(val);
                        }
                        return Ok(Value::array(result));
                    }
                    _ => {}
                }
                return Ok(Value::array(arr.to_vec()));
            }
            "filter" => {
                match _args.first() {
                    Some(Value::Function { def, captured_env, .. }) => {
                        let mut result = Vec::new();
                        for item in arr.iter() {
                            let mut call_env = Env::clone(captured_env);
                            let val = exec_function_with_values(
                                def,
                                std::slice::from_ref(item),
                                &mut call_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if val.truthy() {
                                result.push(item.clone());
                            }
                        }
                        return Ok(Value::array(result));
                    }
                    Some(Value::Lambda {
                        params,
                        body,
                        env: captured,
                    }) => {
                        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                        let mut result = Vec::new();
                        for item in arr.iter() {
                            let mut local_env = super::lambda_body::bind_lambda_params(
                                captured,
                                params,
                                std::slice::from_ref(item),
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            let val = super::lambda_body::eval_lambda_body(
                                body,
                                params.return_type(),
                                &mut local_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if is_condition_present(body, &val) {
                                result.push(item.clone());
                            }
                        }
                        return Ok(Value::array(result));
                    }
                    _ => {}
                }
                return Ok(Value::array(arr.to_vec()));
            }
            "flat_map" | "flatmap" => {
                match _args.first() {
                    Some(Value::Function { def, captured_env, .. }) => {
                        let mut result = Vec::new();
                        for item in arr.iter() {
                            let mut call_env = Env::clone(captured_env);
                            let val = exec_function_with_values(
                                def,
                                std::slice::from_ref(item),
                                &mut call_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if let Value::Array(inner) = val {
                                result.extend(inner.iter().cloned());
                            } else {
                                result.push(val);
                            }
                        }
                        return Ok(Value::array(result));
                    }
                    Some(Value::Lambda {
                        params,
                        body,
                        env: captured,
                    }) => {
                        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                        let mut result = Vec::new();
                        for item in arr.iter() {
                            let mut local_env = super::lambda_body::bind_lambda_params(
                                captured,
                                params,
                                std::slice::from_ref(item),
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            let val = super::lambda_body::eval_lambda_body(
                                body,
                                params.return_type(),
                                &mut local_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if let Value::Array(inner) = val {
                                result.extend(inner.iter().cloned());
                            } else {
                                result.push(val);
                            }
                        }
                        return Ok(Value::array(result));
                    }
                    _ => {}
                }
                return Ok(Value::array(arr.to_vec()));
            }
            "sort" | "sorted" => {
                let mut sorted = arr.to_vec();
                sorted.sort_by(|a, b| match (a, b) {
                    (Value::Int(x), Value::Int(y)) => x.cmp(y),
                    (Value::UInt { value: x, .. }, Value::UInt { value: y, .. }) => x.cmp(y),
                    (Value::Int(x), Value::UInt { value: y, .. }) => {
                        if *x < 0 {
                            std::cmp::Ordering::Less
                        } else {
                            (*x as u64).cmp(y)
                        }
                    }
                    (Value::UInt { value: x, .. }, Value::Int(y)) => {
                        if *y < 0 {
                            std::cmp::Ordering::Greater
                        } else {
                            x.cmp(&(*y as u64))
                        }
                    }
                    (Value::Float(x), Value::Float(y)) => x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal),
                    (Value::Str(x), Value::Str(y)) => x.cmp(y),
                    _ => std::cmp::Ordering::Equal,
                });
                return Ok(Value::array(sorted));
            }
            "sum" => {
                return Ok(crate::interpreter::interpreter_method::collections::sum_array_values(arr));
            }
            "any" => {
                match _args.first() {
                    Some(Value::Function { def, captured_env, .. }) => {
                        for item in arr.iter() {
                            let mut call_env = Env::clone(captured_env);
                            let val = exec_function_with_values(
                                def,
                                std::slice::from_ref(item),
                                &mut call_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if val.truthy() {
                                return Ok(Value::Bool(true));
                            }
                        }
                        return Ok(Value::Bool(false));
                    }
                    Some(Value::Lambda {
                        params,
                        body,
                        env: captured,
                    }) => {
                        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                        for item in arr.iter() {
                            let mut local_env = super::lambda_body::bind_lambda_params(
                                captured,
                                params,
                                std::slice::from_ref(item),
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            let val = super::lambda_body::eval_lambda_body(
                                body,
                                params.return_type(),
                                &mut local_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if is_condition_present(body, &val) {
                                return Ok(Value::Bool(true));
                            }
                        }
                        return Ok(Value::Bool(false));
                    }
                    _ => {}
                }
                return Ok(Value::Bool(!arr.is_empty()));
            }
            "all" => {
                match _args.first() {
                    Some(Value::Function { def, captured_env, .. }) => {
                        for item in arr.iter() {
                            let mut call_env = Env::clone(captured_env);
                            let val = exec_function_with_values(
                                def,
                                std::slice::from_ref(item),
                                &mut call_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if !val.truthy() {
                                return Ok(Value::Bool(false));
                            }
                        }
                        return Ok(Value::Bool(true));
                    }
                    Some(Value::Lambda {
                        params,
                        body,
                        env: captured,
                    }) => {
                        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                        for item in arr.iter() {
                            let mut local_env = super::lambda_body::bind_lambda_params(
                                captured,
                                params,
                                std::slice::from_ref(item),
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            let val = super::lambda_body::eval_lambda_body(
                                body,
                                params.return_type(),
                                &mut local_env,
                                _functions,
                                _classes,
                                _enums,
                                _impl_methods,
                            )?;
                            if !is_condition_present(body, &val) {
                                return Ok(Value::Bool(false));
                            }
                        }
                        return Ok(Value::Bool(true));
                    }
                    _ => {}
                }
                return Ok(Value::Bool(true));
            }
            "enumerate" => {
                let result: Vec<Value> = arr
                    .iter()
                    .enumerate()
                    .map(|(i, v)| Value::Tuple(vec![Value::Int(i as i64), v.clone()]))
                    .collect();
                return Ok(Value::array(result));
            }
            "zip" => {
                if let Some(Value::Array(other)) = _args.first() {
                    let result: Vec<Value> = arr
                        .iter()
                        .zip(other.iter())
                        .map(|(a, b)| Value::Tuple(vec![a.clone(), b.clone()]))
                        .collect();
                    return Ok(Value::array(result));
                }
                return Ok(Value::array(arr.to_vec()));
            }
            "unwrap_or" => {
                if let Some(default) = _args.first() {
                    if arr.is_empty() {
                        return Ok(default.clone());
                    }
                }
                return Ok(Value::array(arr.to_vec()));
            }
            _ => {}
        }},

        // Integer methods: the same list as a direct call, so that a method
        // is not missing here only (`(line - 1).max(0).min(n)`).
        Value::Int(_) | Value::UInt { .. } => {
            use crate::interpreter::interpreter_method::primitives;
            let result = match &recv_val {
                Value::UInt { value, width } if method != "times" => {
                    primitives::handle_uint_method_values(*value, *width, method, _args)?
                }
                _ if method == "times" => {
                    let count = recv_val.as_int()?;
                    let func = _args.first().cloned().unwrap_or(Value::Nil);
                    Some(primitives::int_times(count, func, _functions, _classes, _enums, _impl_methods)?)
                }
                _ => primitives::handle_int_method_values(recv_val.as_int()?, method, _args)?,
            };
            if let Some(result) = result {
                return Ok(result);
            }
        }

        // Float methods
        Value::Float(f) => match method {
            "abs" => return Ok(Value::Float(f.abs())),
            "floor" => return Ok(Value::Float(f.floor())),
            "ceil" => return Ok(Value::Float(f.ceil())),
            "round" => return Ok(Value::Float(f.round())),
            "to_string" | "to_text" => return Ok(Value::text(format_f64_display(*f))),
            "to_int" | "truncate" => return Ok(Value::Int(f.trunc() as i64)),
            "to_float" | "to_f64" => return Ok(Value::Float(*f)),
            "to_f32" => return Ok(Value::Float32(*f as f32)),
            // HIR types `to_u64()` as U64 for every receiver; the result must be a
            // `UInt` so it matches unsigned patterns and compares as unsigned.
            "to_u64" => return Ok(Value::UInt { value: *f as u64, width: 64 }),
            "to_i8" | "to_i16" | "to_i32" | "to_i64" | "to_u8" | "to_u16" | "to_u32" => {
                let tname = &method[3..];
                let nt = NumericType::from_name(tname).expect("handled above");
                return Ok(match cast_float_to_numeric(*f, nt) {
                    CastNumericResult::Int(v) => Value::Int(v),
                    CastNumericResult::Float(v) => Value::Float(v),
                });
            }
            // Zero-arg and 1-2 arg float methods (`sqrt`, `pow`, `min`, `max`,
            // `atan2`, `clamp`, ...): delegate via `handle_float_method_values`
            // so chained calls match direct calls cleanly.
            _ => {
                if let Some(v) =
                    crate::interpreter::interpreter_method::primitives::handle_float_method_values(*f, method, _args)?
                {
                    return Ok(v);
                }
            }
        },

        // Float32 methods (mirror W5-I UInt arm — preserve f32 precision through
        // unary methods; widen to f64 only for explicit `.to_f64()` cast).
        Value::Float32(f) => match method {
            "abs" => return Ok(Value::Float32(f.abs())),
            "floor" => return Ok(Value::Float32(f.floor())),
            "ceil" => return Ok(Value::Float32(f.ceil())),
            "round" => return Ok(Value::Float32(f.round())),
            "to_string" | "to_text" => return Ok(Value::text(format_f32_display(*f))),
            "to_int" | "truncate" => return Ok(Value::Int(f.trunc() as i64)),
            "to_float" | "to_f64" => return Ok(Value::Float(*f as f64)),
            "to_f32" => return Ok(Value::Float32(*f)),
            "to_u64" => return Ok(Value::UInt { value: *f as u64, width: 64 }),
            "to_i8" | "to_i16" | "to_i32" | "to_i64" | "to_u8" | "to_u16" | "to_u32" => {
                let tname = &method[3..];
                let nt = NumericType::from_name(tname).expect("handled above");
                return Ok(match cast_float_to_numeric(*f as f64, nt) {
                    CastNumericResult::Int(v) => Value::Int(v),
                    CastNumericResult::Float(v) => Value::Float(v),
                });
            }
            _ => {
                if let Some(v) = crate::interpreter::interpreter_method::primitives::handle_float32_method_values(
                    *f, method, _args,
                )? {
                    return Ok(v);
                }
            }
        },

        // Custom class methods - enable method chaining on user-defined classes
        Value::Object { class, fields } => {
            // Search for method in class definition. The instance carries only
            // its bare class name; when same-named classes are loaded, the
            // definition whose fields are exactly this instance's fields wins.
            if let Some(class_def) = crate::interpreter::resolve_class_for_instance(_classes, class, fields) {
                if let Some(func) = class_def.methods.iter().find(|m| m.name == method) {
                    // Call method with self context
                    return exec_method_with_values_and_self_checked(
                        func,
                        _args,
                        arg_exprs,
                        _env,
                        _functions,
                        _classes,
                        _enums,
                        _impl_methods,
                        Some((class, fields)),
                    );
                }
            }

            // Search for method in impl blocks (local first, then GLOBAL_IMPL_METHODS fallback)
            if let Some(methods) = _impl_methods.get(class) {
                if let Some(func) = methods.iter().find(|m| m.name == method) {
                    return exec_method_with_values_and_self_checked(
                        func,
                        _args,
                        arg_exprs,
                        _env,
                        _functions,
                        _classes,
                        _enums,
                        _impl_methods,
                        Some((class, fields)),
                    );
                }
            }
            let global_impl = crate::interpreter::GLOBAL_IMPL_METHODS.with(|cell| {
                cell.borrow()
                    .get(class)
                    .and_then(|methods| methods.iter().find(|m| m.name == method).cloned())
            });
            if let Some(func) = global_impl {
                return exec_method_with_values_and_self_checked(
                    &func,
                    _args,
                    arg_exprs,
                    _env,
                    _functions,
                    _classes,
                    _enums,
                    _impl_methods,
                    Some((class, fields)),
                );
            }

            // Method not found, fall through to error
        }

        // Enum methods in chained/nested position (e.g. `t.arch().to_string()`).
        // The primary method evaluator handles enum receivers, but this
        // nested-call dispatcher previously skipped them and errored with
        // "method '...' not found on value of type enum in nested call context".
        // Mirror the primary path: enum impl-block methods, then methods on the
        // enum body (local enums map, then GLOBAL_ENUMS for cross-module enums).
        Value::Enum { enum_name, .. } => {
            if let Some(methods) = _impl_methods.get(enum_name) {
                if let Some(func) = methods.iter().find(|m| m.name == method) {
                    let mut enum_fields = HashMap::new();
                    enum_fields.insert("self".to_string(), recv_val.clone());
                    let enum_fields = Arc::new(enum_fields);
                    return exec_method_with_values_and_self_checked(
                        func,
                        _args,
                        arg_exprs,
                        _env,
                        _functions,
                        _classes,
                        _enums,
                        _impl_methods,
                        Some((enum_name, &enum_fields)),
                    );
                }
            }
            let enum_def_opt = _enums
                .get(enum_name)
                .cloned()
                .or_else(|| crate::interpreter::GLOBAL_ENUMS.with(|cell| cell.borrow().get(enum_name).cloned()));
            if let Some(enum_def) = enum_def_opt {
                if let Some(func) = enum_def.methods.iter().find(|m| m.name == method) {
                    let mut enum_fields = HashMap::new();
                    enum_fields.insert("self".to_string(), recv_val.clone());
                    let enum_fields = Arc::new(enum_fields);
                    return exec_method_with_values_and_self_checked(
                        func,
                        _args,
                        arg_exprs,
                        _env,
                        _functions,
                        _classes,
                        _enums,
                        _impl_methods,
                        Some((enum_name, &enum_fields)),
                    );
                }
            }
            // Not found — fall through to trait/UFCS/error below.
        }

        // Mutable class instances in chained/nested position (e.g.
        // `LlvmBackend.create(...).with_llvm_ir()`). The primary method
        // evaluator handles Value::ClassInstance receivers, but this
        // nested-call dispatcher previously had no arm for them and errored
        // with "method '...' not found on value of type object in nested call
        // context" (type_name() reports ClassInstance as "object"). Mirror the
        // primary path: class-body methods, then impl-block methods (local map,
        // then GLOBAL_IMPL_METHODS for cross-module classes), then TRAIT_IMPLS.
        Value::ClassInstance(instance) => {
            let class_name = instance.class().to_string();
            let method_def: Option<Arc<simple_parser::ast::FunctionDef>> = _classes
                .get(class_name.as_str())
                .and_then(|class_def| {
                    class_def
                        .methods
                        .iter()
                        .find(|candidate| candidate.name == method)
                        .cloned()
                })
                .map(Arc::new)
                .or_else(|| {
                    _impl_methods
                        .get(class_name.as_str())
                        .and_then(|methods| methods.iter().find(|candidate| candidate.name == method).cloned())
                })
                .or_else(|| {
                    crate::interpreter::GLOBAL_IMPL_METHODS.with(|cell| {
                        cell.borrow()
                            .get(class_name.as_str())
                            .and_then(|methods| methods.iter().find(|candidate| candidate.name == method).cloned())
                    })
                })
                .or_else(|| {
                    TRAIT_IMPLS.with(|cell| {
                        cell.borrow().iter().find_map(|((_trait_name, type_name), methods)| {
                            (type_name == &class_name)
                                .then(|| methods.iter().find(|candidate| candidate.name == method).cloned())
                                .flatten()
                        })
                    })
                });
            if let Some(method_def) = method_def {
                // Bind `self` to the ClassInstance value directly via the
                // single-entry "self" fields convention (same as the Enum arm).
                let mut self_fields = HashMap::new();
                self_fields.insert("self".to_string(), recv_val.clone());
                let self_fields = Arc::new(self_fields);
                return exec_method_with_values_and_self_checked(
                    method_def.as_ref(),
                    _args,
                    arg_exprs,
                    _env,
                    _functions,
                    _classes,
                    _enums,
                    _impl_methods,
                    Some((class_name.as_str(), &self_fields)),
                );
            }
            // Not found — fall through to trait/UFCS/error below.
        }

        // Read-only dict methods on a chained receiver
        // (`plan.unwrap().contains_key("--confirm")`). Mirrors the read arms of
        // `handle_dict_methods` (interpreter_method/collections.rs) over the
        // already-evaluated arguments; anything else falls through to the
        // trait/UFCS/error path below.
        // Bug: seed_nested_call_dict_methods_missing_2026-11-28.
        Value::Dict(map) if crate::interpreter::is_module_namespace_dict(map) => {
            if !crate::interpreter::module_dict_contains(map, method) {
                return Err(crate::interpreter::interpreter_call::missing_module_function(None, map, method));
            }
        }
        Value::Dict(map) | Value::FrozenDict(map) => {
            if let Some(result) = crate::interpreter::dict_read_method_on_values(map, method, _args)? {
                return Ok(result);
            }
        }

        _ => {}
    }

    // Postfix BDD matchers on a chained-call receiver (`xs.len().to_equal(3)`,
    // `xs.len().to_be_greater_than(2)`, `s.trim().to_contain(...)`, etc.):
    // must run BEFORE TRAIT_IMPLS / UFCS so spec.spl's synthetic
    // `ExpectScalarMatcher for i64` (which indexes `_expect_helper_slots[0]`)
    // does not hijack bare chained `xs.len().to_*()` calls.
    // Bug: ml_kem_postfix_to_equal_chained_call_not_found_2026-07-20.
    if let Some(res) = crate::interpreter::eval_bdd_matcher_on_values(
        &recv_val,
        method,
        _args.first(),
        _env,
        _functions,
        _classes,
        _enums,
        _impl_methods,
    )? {
        return Ok(res);
    }

    // Trait impl dispatch fallback for built-in types in chained calls.
    // Check TRAIT_IMPLS for user-defined trait implementations on built-in types.
    {
        let type_names: &[&str] = match &recv_val {
            Value::Str(_) => &["text", "str", "String"],
            Value::Int(_) => &["i64", "i32", "int"],
            Value::Float(_) => &["f64", "float"],
            Value::Float32(_) => &["f32", "float"],
            Value::Bool(_) => &["bool"],
            Value::Array(_) | Value::FrozenArray(_) | Value::FixedSizeArray { .. } => &["array", "Array"],
            Value::Dict(_) | Value::FrozenDict(_) => &["dict", "Dict"],
            Value::Tuple(_) => &["tuple", "Tuple"],
            _ => &[],
        };

        if !type_names.is_empty() {
            let trait_method: Option<Arc<simple_parser::ast::FunctionDef>> = TRAIT_IMPLS.with(|cell| {
                let trait_impls = cell.borrow();
                for type_alias in type_names {
                    for ((_trait_name, impl_type), methods) in trait_impls.iter() {
                        if impl_type == type_alias {
                            if let Some(func) = methods.iter().find(|m| m.name == method) {
                                return Some(func.clone());
                            }
                        }
                    }
                }
                None
            });

            if let Some(func) = trait_method {
                let mut self_fields = HashMap::new();
                self_fields.insert("self".to_string(), recv_val.clone());
                let self_fields = Arc::new(self_fields);
                let type_name = type_names[0];
                return exec_method_with_values_and_self_checked(
                    &func,
                    _args,
                    arg_exprs,
                    _env,
                    _functions,
                    _classes,
                    _enums,
                    _impl_methods,
                    Some((type_name, &self_fields)),
                );
            }

            // Also check blanket impls
            let blanket_method: Option<Arc<simple_parser::ast::FunctionDef>> = BLANKET_IMPL_METHODS.with(|cell| {
                let blanket_impls = cell.borrow();
                for (_trait_name, methods) in blanket_impls.iter() {
                    if let Some(func) = methods.iter().find(|m| m.name == method) {
                        return Some(func.clone());
                    }
                }
                None
            });

            if let Some(func) = blanket_method {
                let mut self_fields = HashMap::new();
                self_fields.insert("self".to_string(), recv_val.clone());
                let self_fields = Arc::new(self_fields);
                let type_name = type_names[0];
                return exec_method_with_values_and_self_checked(
                    &func,
                    _args,
                    arg_exprs,
                    _env,
                    _functions,
                    _classes,
                    _enums,
                    _impl_methods,
                    Some((type_name, &self_fields)),
                );
            }
        }
    }

    // UFCS Fallback: Try to find a free function with the method name
    // This allows both len(x) and x.len() syntax to work in chained calls
    if let Some(func) = _functions
        .get(method)
        .filter(|func| crate::interpreter::interpreter_call::ufcs_receiver_accepted(func, &recv_val, _classes, _enums))
        .filter(|func| {
            !(matches!(
                method,
                "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "is_some" | "is_none"
            ) && !func.params.iter().any(|p| p.variadic)
                && 1 + _args.len() > func.params.len())
        })
        .cloned()
    {
        if let (Some(rest), Some(exprs)) = (func.params.get(1..), arg_exprs) {
            crate::interpreter::interpreter_call::reject_accessor_args(&func.name, rest, exprs, _env, _functions, _classes, _enums)?;
            crate::interpreter::interpreter_call::reject_typed_literal_args_for_slice(rest, exprs)
                .map_err(|e| crate::interpreter::interpreter_call::name_callee(e, &func))?;
        }
        // Prepend receiver to the arguments
        let mut arg_values = vec![recv_val.clone()];
        arg_values.extend(_args.iter().cloned());
        // Call the function with receiver as first argument
        return exec_function_with_values(&func, &arg_values, _env, _functions, _classes, _enums, _impl_methods);
    }

    // Bare-payload Option/Result convention: a present Some(x)/Ok(x) is stored as
    // the bare value x. In a chained/nested call (e.g. `obj.get().unwrap()`), these
    // Option/Result methods on a present value reduce to the value itself or a
    // constant, so they never need the (already-evaluated) args. Absent `None` is
    // `Value::Nil`, which mirrors `interpreter_method/mod.rs` directly below.
    // ponytail: covers payload-returning + predicate methods; map/and_then on a
    // present Option in nested position would need the AST closure arg — add only
    // if a real case needs it.
    if !matches!(recv_val, Value::Nil) {
        match method {
            "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" => return Ok(recv_val),
            "is_some" | "is_ok" => return Ok(Value::Bool(true)),
            "is_none" | "is_err" => return Ok(Value::Bool(false)),
            _ => {}
        }
    } else {
        match method {
            "map" | "and_then" | "flat_map" => return Ok(Value::Nil),
            "unwrap_or" => return Ok(_args.first().cloned().unwrap_or(Value::Nil)),
            "is_some" | "is_present" => return Ok(Value::Bool(false)),
            "is_none" | "is_null" => return Ok(Value::Bool(true)),
            "ok_or" => return Ok(Value::err(_args.first().cloned().unwrap_or(Value::Nil))),
            "unwrap" => {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_OPERATION)
                    .with_help("use unwrap_or(default) or check with is_some() first");
                return Err(CompileError::semantic_with_context(
                    "called unwrap() on None/nil value".to_string(),
                    ctx,
                ));
            }
            "expect" => {
                let msg = _args
                    .first()
                    .map(Value::to_display_string)
                    .unwrap_or_else(|| "expected Some value".to_string());
                let ctx = ErrorContext::new().with_code(codes::INVALID_OPERATION);
                return Err(CompileError::semantic_with_context(
                    format!("expect() failed: {msg}"),
                    ctx,
                ));
            }
            "or_else" | "unwrap_or_else" => {
                if let Some(Value::Lambda {
                    params,
                    body,
                    env: captured,
                }) = _args.first()
                {
                    let _closure_origin =
                        crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(captured);
                    let mut local_env = super::lambda_body::bind_lambda_params(
                        captured,
                        params,
                        &[],
                        _functions,
                        _classes,
                        _enums,
                        _impl_methods,
                    )?;
                    return super::lambda_body::eval_lambda_body(
                        body,
                        params.return_type(),
                        &mut local_env,
                        _functions,
                        _classes,
                        _enums,
                        _impl_methods,
                    );
                }
                return Ok(Value::Nil);
            }
            _ => {}
        }
    }

    // Unit receivers in chained position (`opt.unwrap().value()`): mirror the
    // value/suffix/family/to_string/to_text arms of handle_unit_methods and
    // forward builtin numeric methods (`to_i64`, `abs`, ...) to the inner value.
    if let Value::Unit { value, suffix, family } = &recv_val {
        match method {
            "value" => return Ok((**value).clone()),
            "suffix" => return Ok(Value::text(suffix.to_string())),
            "family" => return Ok(family.clone().map_or(Value::Nil, Value::text_owned)),
            "to_string" => return Ok(Value::text(format!("{}_{}", value.to_display_string(), suffix))),
            "to_text" => return Ok(Value::text(value.to_display_string())),
            // Unit-to-unit `to_<suffix>` (e.g. `opt.unwrap().to_mps()`): reuse the
            // direct-receiver conversion path. It returns None for builtin numeric
            // targets (`to_i64`, `to_f64`, ...), which fall through to the inner value.
            other if other.starts_with("to_") && _args.is_empty() => {
                if let Some(converted) = crate::interpreter::interpreter_method::special::handle_unit_methods(
                    value,
                    suffix,
                    family,
                    other,
                    &[],
                    _env,
                    _functions,
                    _classes,
                    _enums,
                    _impl_methods,
                )? {
                    return Ok(converted);
                }
                return call_method_on_value_with_args(
                    (**value).clone(),
                    method,
                    _args,
                    arg_exprs,
                    _env,
                    _functions,
                    _classes,
                    _enums,
                    _impl_methods,
                );
            }
            _ => {
                return call_method_on_value_with_args(
                    (**value).clone(),
                    method,
                    _args,
                    arg_exprs,
                    _env,
                    _functions,
                    _classes,
                    _enums,
                    _impl_methods,
                );
            }
        }
    }

    if std::env::var("SIMPLE_DEBUG_NESTED_DISPATCH").is_ok() {
        let variant = match &recv_val {
            Value::Object { class, .. } => format!("Object(class={})", class),
            other => format!("variant={:?}", std::mem::discriminant(other)),
        };
        eprintln!(
            "[nested-dispatch] method='{}' recv={} type_name={} classes_len={}",
            method,
            variant,
            recv_val.type_name(),
            _classes.len()
        );
    }
    if method == "is_nil" {
        let diag = crate::hir::lower::IS_NIL_BUILTIN_DIAGNOSTIC;
        let ctx = ErrorContext::new()
            .with_code(codes::METHOD_NOT_FOUND)
            .with_help(diag);
        return Err(CompileError::semantic_with_context(
            format!(
                "method '{}' not found on value of type {} in nested call context ({})",
                method,
                recv_val.type_name(),
                diag
            ),
            ctx,
        ));
    }
    let ctx = ErrorContext::new()
        .with_code(codes::METHOD_NOT_FOUND)
        .with_help("check that the method is defined on this type");
    Err(CompileError::semantic_with_context(
        format!(
            "method '{}' not found on value of type {} in nested call context",
            method,
            recv_val.type_name()
        ),
        ctx,
    ))
}

/// Build method_missing arguments from method name and original args
pub(crate) fn build_method_missing_args(
    method: &str,
    args: &[simple_parser::ast::Argument],
) -> Vec<simple_parser::ast::Argument> {
    vec![
        simple_parser::ast::Argument::new(None, Expr::Symbol(method.to_string())),
        simple_parser::ast::Argument::new(None, Expr::Array(args.iter().map(|a| a.value.clone()).collect())),
        simple_parser::ast::Argument::new(None, Expr::Nil),
    ]
}

/// Internal helper: find and execute a method by name on a class/struct object.
/// Searches in class_def methods first, then impl_methods, then blanket impls.
/// Returns Ok(Some(value)) if method found, Ok(None) if not found.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn find_method_and_exec(
    method_name: &str,
    args: &[simple_parser::ast::Argument],
    class: &str,
    fields: &Arc<HashMap<String, Value>>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Check class methods
    if let Some(class_def) = crate::interpreter::resolve_class_for_receiver(classes, class, fields) {
        if let Some(func) = class_def.methods.iter().find(|m| m.name == method_name) {
            return Ok(Some(exec_function(
                func,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
                Some((class, fields)),
            )?));
        }
    }
    // Check impl methods (local first, then GLOBAL_IMPL_METHODS fallback)
    if let Some(methods) = impl_methods.get(class) {
        if let Some(func) = methods.iter().find(|m| m.name == method_name) {
            return Ok(Some(exec_function(
                func,
                args,
                env,
                functions,
                classes,
                enums,
                impl_methods,
                Some((class, fields)),
            )?));
        }
    }
    let global_impl = crate::interpreter::GLOBAL_IMPL_METHODS.with(|cell| {
        cell.borrow()
            .get(class)
            .and_then(|methods| methods.iter().find(|m| m.name == method_name).cloned())
    });
    if let Some(func) = global_impl {
        return Ok(Some(exec_function(
            &func,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
            Some((class, fields)),
        )?));
    }

    // Check trait implementations - search TRAIT_IMPLS for this specific type
    let trait_method: Option<Arc<FunctionDef>> = TRAIT_IMPLS.with(|cell| {
        let trait_impls = cell.borrow();
        // Search through all trait implementations for this type
        for ((trait_name, type_name), methods) in trait_impls.iter() {
            if type_name == class {
                if let Some(func) = methods.iter().find(|m| m.name == method_name) {
                    return Some(func.clone());
                }
            }
        }
        None
    });

    if let Some(func) = trait_method {
        return Ok(Some(exec_function(
            &func,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
            Some((class, fields)),
        )?));
    }

    // Check blanket impls - search all registered blanket impls for the method
    // Blanket impls apply to any type that doesn't have a concrete impl
    let blanket_method: Option<Arc<FunctionDef>> = BLANKET_IMPL_METHODS.with(|cell| {
        let blanket_impls = cell.borrow();
        // Search through all blanket impls (keyed by trait name)
        for (_trait_name, methods) in blanket_impls.iter() {
            if let Some(func) = methods.iter().find(|m| m.name == method_name) {
                return Some(func.clone());
            }
        }
        None
    });

    if let Some(func) = blanket_method {
        return Ok(Some(exec_function(
            &func,
            args,
            env,
            functions,
            classes,
            enums,
            impl_methods,
            Some((class, fields)),
        )?));
    }

    Ok(None)
}

/// Find and execute a method on a class/struct object.
/// Searches in class_def methods first, then impl_methods.
/// Returns Ok(Some(value)) if method found, Ok(None) if not found.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn find_and_exec_method(
    method: &str,
    args: &[simple_parser::ast::Argument],
    class: &str,
    fields: &Arc<HashMap<String, Value>>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    find_method_and_exec(
        method,
        args,
        class,
        fields,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_string_replace_dispatches_on_temporary_string() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let first = call_method_on_value(
            Value::text("hello".to_string()),
            "replace",
            &[Value::text("h".to_string()), Value::text("H".to_string())],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("first replace should dispatch");

        let chained = call_method_on_value(
            first,
            "replace",
            &[Value::text("e".to_string()), Value::text("E".to_string())],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained replace should dispatch");

        assert_eq!(chained, Value::text("HEllo".to_string()));
    }

    #[test]
    fn nested_substring_dispatches_byte_indexed_on_temporary_text() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut call = |recv: Value, method: &str, args: &[Value]| {
            call_method_on_value(recv, method, args, &mut env, &mut functions, &mut classes, &enums, &impl_methods)
                .expect("nested text slice should dispatch")
        };

        let trimmed = call(Value::text("  # Re-exported from a.spl ".to_string()), "trim", &[]);
        assert_eq!(call(trimmed.clone(), "substring", &[Value::Int(19)]), Value::text("a.spl".to_string()));
        assert_eq!(call(trimmed.clone(), "slice", &[Value::Int(2), Value::Int(4)]), Value::text("Re".to_string()));
        assert_eq!(call(trimmed.clone(), "substring", &[Value::Int(50)]), Value::text(String::new()));
        assert_eq!(call(trimmed.clone(), "substring", &[Value::Int(-3)]), trimmed);
        // Byte offsets, matching `len`/`index_of` and native `rt_slice`.
        assert_eq!(call(Value::text("caféZ".to_string()), "substring", &[Value::Int(5)]), Value::text("Z".to_string()));
    }

    #[test]
    fn nested_text_fixed_width_int_matches_direct_conversion() {
        // interp_chained_receiver_to_i64_returns_nil_2026-12-16: the nested arm
        // returned nil for to_i64 parse failures and had no to_i32 arm.
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut call = |recv: Value, method: &str| {
            call_method_on_value(recv, method, &[], &mut env, &mut functions, &mut classes, &enums, &impl_methods)
                .expect("nested text int conversion should dispatch")
        };
        for method in ["to_i64", "to_i32", "to_i16", "to_i8"] {
            for (input, want) in [("a", 97), (" 7", 7), ("42", 42), ("", 0), ("x", 120)] {
                let got = call(Value::text(input.to_string()), method);
                assert_eq!(got, Value::Int(want), "{method} on {input:?}");
                assert_eq!(
                    got,
                    Value::Int(crate::interpreter::interpreter_method::text_to_fixed_width_int(input)),
                    "{method} on {input:?} must match the direct arm"
                );
            }
        }
    }

    /// todo row 934 item (a): `value.slice(1, 4).byte_at(2)` died with
    /// METHOD_NOT_FOUND "method 'byte_at' not found on value of type str in
    /// nested call context" — `byte_at` existed only in the direct-receiver
    /// table (the text_slice_substring_spec embedded-NUL case). The raw-byte
    /// StrBytes fragment path had no nested arm at all.
    #[test]
    fn nested_byte_at_dispatches_on_temporary_and_fragment_text() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut call = |recv: Value, method: &str, args: &[Value]| {
            call_method_on_value(recv, method, args, &mut env, &mut functions, &mut classes, &enums, &impl_methods)
                .expect("nested byte_at family should dispatch")
        };

        // Valid-UTF-8 slice result (Str): the exact spec shape.
        let sliced = call(Value::text("ab\0cd".to_string()), "slice", &[Value::Int(1), Value::Int(4)]);
        assert_eq!(call(sliced.clone(), "byte_len", &[]), Value::Int(3));
        assert_eq!(call(sliced, "byte_at", &[Value::Int(2)]), Value::Int(99));

        // Mid-codepoint cut (StrBytes fragment): byte-transparent reads keep
        // the fragment's own bytes, not the U+FFFD replacement's.
        let frag = call(Value::text("café".to_string()), "slice", &[Value::Int(3), Value::Int(4)]);
        assert_eq!(call(frag.clone(), "byte_len", &[]), Value::Int(1));
        assert_eq!(call(frag.clone(), "byte_at", &[Value::Int(0)]), Value::Int(195));
        assert_eq!(
            call(frag, "bytes", &[]),
            Value::array(vec![Value::Int(195)])
        );

        // Negative and out-of-range indexes read as 0, matching the direct arm.
        assert_eq!(call(Value::text("abc".to_string()), "byte_at", &[Value::Int(-1)]), Value::Int(0));
        assert_eq!(call(Value::text("abc".to_string()), "byte_at", &[Value::Int(9)]), Value::Int(0));
    }

    #[test]
    fn nested_rfind_and_last_index_of_dispatch_on_temporary_text() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut call = |recv: Value, method: &str, args: &[Value]| {
            call_method_on_value(recv, method, args, &mut env, &mut functions, &mut classes, &enums, &impl_methods)
                .expect("nested rfind/last_index_of should dispatch")
        };

        let normalized = call(
            Value::text(r"src\compiler\50.mir\mod.spl".to_string()),
            "replace",
            &[Value::text(r"\".to_string()), Value::text("/".to_string())],
        );
        assert_eq!(call(normalized.clone(), "rfind", &[Value::text("/".to_string())]), Value::Int(19));
        assert_eq!(
            call(normalized.clone(), "last_index_of", &[Value::text("/".to_string())]),
            Value::Int(19)
        );
        assert_eq!(call(normalized, "rfind", &[Value::text(":".to_string())]), Value::Int(-1));
        assert_eq!(call(Value::text("café/a/b".to_string()), "rfind", &[Value::text("/".to_string())]), Value::Int(7));
    }

    /// `plan.unwrap().contains_key(k)`: a dict in chained position used to
    /// fail "method 'contains_key' not found on value of type dict in nested
    /// call context" (seed_nested_call_dict_methods_missing_2026-11-28).
    #[test]
    fn nested_dict_read_methods_dispatch_on_temporary_dict() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut map = crate::value::DictMap::new();
        map.insert("a".to_string(), Value::text("1".to_string()));
        for dict in [Value::Dict(Arc::new(map.clone())), Value::FrozenDict(Arc::new(map))] {
            let mut call = |method: &str, args: &[Value]| {
                call_method_on_value(dict.clone(), method, args, &mut env, &mut functions, &mut classes, &enums, &impl_methods)
                    .expect("nested dict read method should dispatch")
            };
            let a = Value::text("a".to_string());
            let z = Value::text("z".to_string());
            for m in ["contains_key", "has", "contains"] {
                assert_eq!(call(m, &[a.clone()]), Value::Bool(true), "{m}");
                assert_eq!(call(m, &[z.clone()]), Value::Bool(false), "{m}");
            }
            assert_eq!(call("len", &[]), Value::Int(1));
            assert_eq!(call("is_empty", &[]), Value::Bool(false));
            assert_eq!(call("get", &[a.clone()]), Value::text("1".to_string()));
            assert_eq!(call("get", &[z.clone()]), Value::Nil);
            assert_eq!(call("get_or", &[z, Value::Int(7)]), Value::Int(7));
            assert_eq!(call("keys", &[]), Value::array(vec![a]));
            assert_eq!(call("values", &[]), Value::array(vec![Value::text("1".to_string())]));
        }
    }

    #[test]
    fn nested_text_bytes_and_to_bytes_return_utf8_byte_ints() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        // 3 chars, 4 UTF-8 bytes: a C3 A9 z.
        let expected = Value::array(vec![Value::Int(97), Value::Int(195), Value::Int(169), Value::Int(122)]);
        for method in ["bytes", "to_bytes"] {
            let got = call_method_on_value(
                Value::text("a\u{E9}z"),
                method,
                &[],
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .expect("nested text byte view should dispatch");
            assert_eq!(got, expected, "nested `{method}` must return one int per UTF-8 byte");
        }
    }

    #[test]
    fn nested_text_codepoint_len_char_count_and_char_code_at_parity() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut call = |recv: Value, method: &str, args: &[Value]| {
            call_method_on_value(recv, method, args, &mut env, &mut functions, &mut classes, &enums, &impl_methods)
                .expect("nested text codepoint method should dispatch")
        };

        let sample = Value::text("héllo€😀");
        assert_eq!(call(sample.clone(), "len", &[]), Value::Int(7));
        assert_eq!(call(sample.clone(), "length", &[]), Value::Int(7));
        assert_eq!(call(sample.clone(), "char_count", &[]), Value::Int(7));
        assert_eq!(call(sample.clone(), "byte_len", &[]), Value::Int(13));
        assert_eq!(call(sample.clone(), "char_code_at", &[Value::Int(1)]), Value::Int(0xE9));
        assert_eq!(call(sample.clone(), "char_code_at", &[Value::Int(6)]), Value::Int(0x1F600));
        assert_eq!(call(sample.clone(), "char_code_at", &[Value::Int(-1)]), Value::Int(0));
        assert_eq!(call(sample, "char_code_at", &[Value::Int(99)]), Value::Int(0));
    }

    #[test]
    fn string_split_honors_limit_and_unicode_empty_separator() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let bounded = call_method_on_value(
            Value::text("a:b:c"),
            "split",
            &[Value::text(":"), Value::Int(2)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("bounded split should dispatch");
        assert_eq!(bounded, Value::array(vec![Value::text("a"), Value::text("b:c")]));

        let unicode = call_method_on_value(
            Value::text("한글끝"),
            "split",
            &[Value::text(""), Value::Int(2)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("unicode character split should dispatch");
        assert_eq!(unicode, Value::array(vec![Value::text("한"), Value::text("글끝")]));
    }

    #[test]
    fn option_and_result_expect_win_over_ufcs_free_function() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let span = simple_parser::Span::new(0, 0, 1, 1);
        functions.insert(
            "expect".to_string(),
            Arc::new(FunctionDef {
                span,
                name: "expect".to_string(),
                generic_params: vec![],
                where_clause: vec![],
                params: vec![],
                return_type: None,
                return_constraint: None,
                body: simple_parser::ast::Block { span, statements: vec![] },
                effects: vec![],
                decorators: vec![],
                visibility: simple_parser::ast::Visibility::Public,
                bounds_block: None,
                attributes: vec![],
                doc_comment: None,
                is_static: false,
                is_abstract: false,
                is_me_method: false,
                is_sync: false,
                is_generator: false,
                contract: None,
                is_generic_template: false,
                specialization_of: None,
                type_bindings: HashMap::new(),
            }),
        );
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let opt_some = Value::some(Value::Int(42));
        let got_opt = call_method_on_value(
            opt_some,
            "expect",
            &[Value::text("valid".to_string())],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("Option.Some.expect should dispatch before UFCS");
        assert_eq!(got_opt, Value::Int(42));

        let res_ok = Value::ok(Value::Int(7));
        let got_res = call_method_on_value(
            res_ok,
            "expect",
            &[Value::text("valid".to_string())],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("Result.Ok.expect should dispatch before UFCS");
        assert_eq!(got_res, Value::Int(7));

        let err = call_method_on_value(
            Value::none(),
            "expect",
            &[Value::text("missing value".to_string())],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect_err("Option.None.expect should error");
        assert!(format!("{err:?}").contains("missing value"));
    }
}

/// Whether the receiver's `method_missing` hook accepts the trailing `block`
/// argument (`method_missing(name, args, block)`). Two-parameter hooks
/// (`method_missing(name, args)`, with or without an explicit `self`) receive
/// only `(name, args)`. Defaults to `true` when no hook is declared so
/// `find_method_and_exec` keeps its existing lookup behaviour.
fn method_missing_accepts_block(
    class: &str,
    fields: &Arc<HashMap<String, Value>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    impl_methods: &ImplMethods,
) -> bool {
    let accepts = |func: &FunctionDef| {
        let bindable: Vec<_> = func.params.iter().filter(|p| p.name != "self").collect();
        bindable.len() >= 3 || bindable.iter().any(|p| p.variadic)
    };
    if let Some(class_def) = crate::interpreter::resolve_class_for_receiver(classes, class, fields) {
        if let Some(func) = class_def.methods.iter().find(|m| m.name == METHOD_MISSING) {
            return accepts(func);
        }
    }
    if let Some(func) = impl_methods.get(class).and_then(|ms| ms.iter().find(|m| m.name == METHOD_MISSING)) {
        return accepts(func);
    }
    if let Some(func) = crate::interpreter::GLOBAL_IMPL_METHODS.with(|cell| {
        cell.borrow()
            .get(class)
            .and_then(|ms| ms.iter().find(|m| m.name == METHOD_MISSING).cloned())
    }) {
        return accepts(&func);
    }
    if let Some(func) = TRAIT_IMPLS.with(|cell| {
        cell.borrow().iter().find_map(|((_, type_name), ms)| {
            if type_name == class {
                ms.iter().find(|m| m.name == METHOD_MISSING).cloned()
            } else {
                None
            }
        })
    }) {
        return accepts(&func);
    }
    if let Some(func) = BLANKET_IMPL_METHODS.with(|cell| {
        cell.borrow()
            .values()
            .find_map(|ms| ms.iter().find(|m| m.name == METHOD_MISSING).cloned())
    }) {
        return accepts(&func);
    }
    true
}

/// Try to call method_missing hook on a class/struct object.
/// Returns Ok(Some(value)) if method_missing found, Ok(None) if not found.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(crate) fn try_method_missing(
    method: &str,
    args: &[simple_parser::ast::Argument],
    class: &str,
    fields: &Arc<HashMap<String, Value>>,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let mut mm_args = build_method_missing_args(method, args);
    if !method_missing_accepts_block(class, fields, classes, impl_methods) {
        mm_args.truncate(2);
    }
    find_method_and_exec(
        METHOD_MISSING,
        &mm_args,
        class,
        fields,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )
}

// Lane C10 regression coverage: the filter/any/all dispatch paths' lambda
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
mod chained_sum_and_float_tests {
    use super::*;

    #[test]
    fn chained_array_sum_matches_direct_sum_for_wrapping_and_float32() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let wrapped = call_method_on_value(
            Value::array(vec![Value::Int(i64::MAX), Value::Int(1)]),
            "sum",
            &[],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained int wrapping sum");
        assert_eq!(wrapped, Value::Int(i64::MIN));

        let mixed = call_method_on_value(
            Value::array(vec![Value::Int(2), Value::Float32(1.5)]),
            "sum",
            &[],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained mixed float32 sum");
        assert_eq!(mixed, Value::Float(3.5));
    }

    #[test]
    fn chained_float_and_float32_methods_accept_one_and_two_args() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let p = call_method_on_value(
            Value::Float(2.0),
            "pow",
            &[Value::Float(3.0)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained Float.pow");
        assert_eq!(p, Value::Float(8.0));

        let c = call_method_on_value(
            Value::Float(5.0),
            "clamp",
            &[Value::Float(0.0), Value::Float(2.5)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained Float.clamp");
        assert_eq!(c, Value::Float(2.5));

        let f32_min = call_method_on_value(
            Value::Float32(4.0),
            "min",
            &[Value::Float32(1.5)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained Float32.min");
        assert_eq!(f32_min, Value::Float32(1.5));

        let f32_clamp = call_method_on_value(
            Value::Float32(10.0),
            "clamp",
            &[Value::Float32(1.0), Value::Float32(3.5)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained Float32.clamp");
        assert_eq!(f32_clamp, Value::Float32(3.5));

        let f32_pow = call_method_on_value(
            Value::Float32(3.0),
            "pow",
            &[Value::Float32(2.0)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained Float32.pow");
        assert_eq!(f32_pow, Value::Float32(9.0));

        let f64_atan2 = call_method_on_value(
            Value::Float(0.0),
            "atan2",
            &[Value::Float(1.0)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("chained Float.atan2");
        assert_eq!(f64_atan2, Value::Float(0.0));
    }
}
