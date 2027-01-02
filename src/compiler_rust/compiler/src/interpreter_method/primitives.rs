// Primitive type methods: Int, Float, Bool

use std::sync::Arc;
use super::super::{eval_arg, eval_arg_int, eval_arg_usize, evaluate_expr, Enums, ImplMethods};
use crate::error::CompileError;
use crate::semantics::{cast_float_to_numeric, cast_int_to_numeric, CastNumericResult, NumericType};
use crate::value::{format_f64_display, Env, Value};
use simple_parser::ast::{Argument, ClassDef, FunctionDef};
use std::collections::HashMap;

/// The arguments of an integer method, evaluated: only as many as it reads.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn int_method_args(
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Vec<Value>, CompileError> {
    let arity = match method {
        "clamp" => 2,
        "min" | "max" | "pow" | "up_to" | "down_to" | "gcd" | "lcm" | "digits" | "fdiv" => 1,
        _ => 0,
    };
    let mut evaluated = Vec::with_capacity(arity);
    for arg in args.iter().take(arity) {
        evaluated.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
    }
    Ok(evaluated)
}

/// Handle Int methods
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_int_methods(
    n: i64,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if method == "times" {
        let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
        return int_times(n, func, functions, classes, enums, impl_methods).map(Some);
    }
    let values = int_method_args(method, args, env, functions, classes, enums, impl_methods)?;
    handle_int_method_values(n, method, &values)
}

/// Handle the methods of an unsigned integer
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_uint_methods(
    value: u64,
    width: u8,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if method == "times" {
        return handle_int_methods(value as i64, method, args, env, functions, classes, enums, impl_methods);
    }
    let values = int_method_args(method, args, env, functions, classes, enums, impl_methods)?;
    handle_uint_method_values(value, width, method, &values)
}

/// `n.times(f)`: calls `f` with 0 to n - 1 and gives the array of the results.
pub(crate) fn int_times(
    n: i64,
    func: Value,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Call a function n times, returning array of results
    let mut results = Vec::new();
    if let Value::Lambda {
        params,
        body,
        env: captured,
    } = func
    {
        let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
        for i in 0..n.max(0) {
            let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                &captured,
                &params,
                &[Value::Int(i)],
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let result = crate::interpreter::interpreter_helpers::eval_lambda_body(
                &body,
                params.return_type(),
                &mut local_env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            results.push(result);
        }
    }
    Ok(Value::array(results))
}

/// Integer methods on arguments that are values already: the one list for a
/// direct call (`handle_int_methods`) and for a call on the result of another
/// call (`method_dispatch`). `times` calls a function and is `int_times`.
/// Bug: seed_interp_chained_int_methods_missing_2026-12-23
pub(crate) fn handle_int_method_values(n: i64, method: &str, args: &[Value]) -> Result<Option<Value>, CompileError> {
    let arg_int = |index: usize, default: i64| args.get(index).and_then(|v| v.as_int().ok()).unwrap_or(default);
    let result = match method {
        "abs" => Value::Int(n.abs()),
        "sign" | "signum" => Value::Int(n.signum()),
        "is_positive" => Value::Bool(n > 0),
        "is_negative" => Value::Bool(n < 0),
        "is_zero" => Value::Bool(n == 0),
        "is_even" => Value::Bool(n % 2 == 0),
        "is_odd" => Value::Bool(n % 2 != 0),
        "to_float" | "to_f64" => Value::Float(n as f64),
        "to_f32" => Value::Float32(n as f32),
        // `to_u64` keeps the unsigned view so comparisons, division, shifts
        // and display treat bit 63 as magnitude, not sign (mirrors the MIR
        // lowering, which types the result as U64).
        "to_u64" => Value::UInt { value: n as u64, width: 64 },
        "to_i8" | "to_i16" | "to_i32" | "to_i64" | "to_u8" | "to_u16" | "to_u32" => {
            // Strip "to_" prefix -> numeric type name. Reuse the same cast
            // rules as `expr as <T>` so behavior is consistent.
            let tname = &method[3..];
            let nt = NumericType::from_name(tname).expect("handled by match arm above");
            match cast_int_to_numeric(n, nt) {
                CastNumericResult::Int(v) => Value::Int(v),
                CastNumericResult::Float(v) => Value::Float(v),
            }
        }
        "to_string" | "to_text" => Value::text(n.to_string()),
        "clamp" => {
            let min = arg_int(0, i64::MIN);
            let max = arg_int(1, i64::MAX);
            Value::Int(n.clamp(min, max))
        }
        "min" => {
            let other = arg_int(0, n);
            Value::Int(n.min(other))
        }
        "max" => {
            let other = arg_int(0, n);
            Value::Int(n.max(other))
        }
        "pow" => {
            let exp = arg_int(0, 1) as u32;
            Value::Int(n.saturating_pow(exp))
        }
        "bit_count" | "count_ones" => Value::Int(n.count_ones() as i64),
        "leading_zeros" => Value::Int(n.leading_zeros() as i64),
        "trailing_zeros" => Value::Int(n.trailing_zeros() as i64),
        "to_hex" => Value::text(format!("{:x}", n)),
        "to_bin" => Value::text(format!("{:b}", n)),
        "to_oct" => Value::text(format!("{:o}", n)),
        "up_to" => {
            // Create range from self to n (exclusive)
            let end = arg_int(0, n);
            let range: Vec<Value> = (n..end).map(Value::Int).collect();
            Value::array(range)
        }
        "down_to" => {
            // Create range from self down to n (exclusive)
            let end = arg_int(0, 0);
            let range: Vec<Value> = (end..n).rev().map(Value::Int).collect();
            Value::array(range)
        }
        "gcd" => {
            // Greatest common divisor
            let other = arg_int(0, 0);
            fn gcd(mut a: i64, mut b: i64) -> i64 {
                // Use Euclidean algorithm
                a = a.abs();
                b = b.abs();
                while b != 0 {
                    let temp = b;
                    b = a % b;
                    a = temp;
                }
                a
            }
            Value::Int(gcd(n, other))
        }
        "lcm" => {
            // Least common multiple
            let other = arg_int(0, 0);
            fn gcd(mut a: i64, mut b: i64) -> i64 {
                a = a.abs();
                b = b.abs();
                while b != 0 {
                    let temp = b;
                    b = a % b;
                    a = temp;
                }
                a
            }
            if n == 0 || other == 0 {
                Value::Int(0)
            } else {
                let gcd_val = gcd(n, other);
                Value::Int((n.abs() / gcd_val) * other.abs())
            }
        }
        "digits" => {
            // Return array of digits (least significant first)
            // Optional base argument (default 10)
            let base = arg_int(0, 10);

            if base < 2 {
                return Err(CompileError::Runtime(format!("base must be >= 2, got {}", base)));
            }

            if n < 0 {
                return Err(CompileError::Runtime(format!(
                    "digits() requires non-negative integer, got {}",
                    n
                )));
            }

            if n == 0 {
                Value::array(vec![Value::Int(0)])
            } else {
                let mut digits = Vec::new();
                let mut num = n;
                while num > 0 {
                    digits.push(Value::Int(num % base));
                    num /= base;
                }
                Value::array(digits)
            }
        }
        "bit_length" => {
            // Number of bits needed to represent this number
            // For negative numbers, returns bits needed for absolute value
            if n == 0 {
                Value::Int(0)
            } else {
                let abs_n = n.abs();
                Value::Int(64 - abs_n.leading_zeros() as i64)
            }
        }
        "chr" | "to_char" => {
            // Convert to Unicode character. `to_char` is an alias for `chr`
            // (T-07, x25519mlkem768 campaign): the LLVM native-codegen
            // backend already treats them as synonyms
            // (`matches!(method, "chr" | "to_char")` in
            // codegen/llvm/{emitter,functions,functions/calls}.rs), but this
            // interpreter dispatch — shared by the tree-walk interpreter AND
            // the Cranelift JIT's unresolved-method fallback — only matched
            // "chr", so `i64.to_char()` raised "method `to_char` not found
            // on type `i64`" on both engines. See
            // doc/08_tracking/bug/i64_to_char_missing_outside_llvm_backend_2026-08-05.md.
            if !(0..=0x10FFFF).contains(&n) {
                Value::text(String::new())
            } else {
                match char::from_u32(n as u32) {
                    Some(c) => Value::text(c.to_string()),
                    None => Value::text(String::new()),
                }
            }
        }
        "fdiv" => {
            // Floor division - rounds towards negative infinity
            let divisor = arg_int(0, 1);

            if divisor == 0 {
                return Err(CompileError::Runtime("division by zero in fdiv".to_string()));
            }

            let q = n / divisor;
            let r = n % divisor;

            // If remainder is non-zero and signs differ, adjust quotient down
            if r != 0 && ((n < 0) != (divisor < 0)) {
                Value::Int(q - 1)
            } else {
                Value::Int(q)
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}

/// [`handle_int_method_values`] for an unsigned receiver. What depends on the
/// sign bit or on the width is answered here; the rest is the signed list.
pub(crate) fn handle_uint_method_values(
    value: u64,
    width: u8,
    method: &str,
    args: &[Value],
) -> Result<Option<Value>, CompileError> {
    let same_width = |value: u64| Value::UInt { value, width };
    // `min`, `max` and `clamp` compare as numbers: `u64::MAX.min(5)` is 5, and a
    // negative argument is below every receiver. The result has the width of
    // the receiver; an argument that does not fit it keeps its own value.
    let number = |index: usize| match args.get(index) {
        Some(Value::UInt { value, .. }) => Some(i128::from(*value)),
        Some(other) => other.as_int().ok().map(i128::from),
        None => None,
    };
    let ranged = |result: i128| {
        let max = if width >= 64 { i128::from(u64::MAX) } else { (1i128 << width) - 1 };
        if (0..=max).contains(&result) {
            same_width(result as u64)
        } else {
            Value::Int(result as i64)
        }
    };
    let own = i128::from(value);
    let result = match method {
        "abs" => same_width(value),
        "sign" | "signum" => same_width(u64::from(value != 0)),
        "is_positive" => Value::Bool(value > 0),
        "is_negative" => Value::Bool(false),
        "is_zero" => Value::Bool(value == 0),
        "is_even" => Value::Bool(value % 2 == 0),
        "is_odd" => Value::Bool(value % 2 != 0),
        "min" => ranged(own.min(number(0).unwrap_or(own))),
        "max" => ranged(own.max(number(0).unwrap_or(own))),
        "clamp" => ranged(own.max(number(0).unwrap_or(own)).min(number(1).unwrap_or(i128::MAX))),
        "to_float" | "to_f64" => Value::Float(value as f64),
        "to_f32" => Value::Float32(value as f32),
        "to_u8" => Value::UInt { value: u64::from(value as u8), width: 8 },
        "to_u16" => Value::UInt { value: u64::from(value as u16), width: 16 },
        "to_u32" => Value::UInt { value: u64::from(value as u32), width: 32 },
        "to_u64" => Value::UInt { value, width: 64 },
        "to_string" | "to_text" => Value::text(value.to_string()),
        "bit_count" | "count_ones" => Value::Int(i64::from(value.count_ones())),
        "leading_zeros" => Value::Int(i64::from(value.leading_zeros())),
        "trailing_zeros" => Value::Int(i64::from(value.trailing_zeros())),
        _ => return handle_int_method_values(value as i64, method, args),
    };
    Ok(Some(result))
}

/// Shared float method dispatch operating on pre-evaluated argument values,
/// used by both direct (`handle_float_methods`) and chained (`method_dispatch`).
pub(crate) fn handle_float_method_values(f: f64, method: &str, args: &[Value]) -> Result<Option<Value>, CompileError> {
    let result = match method {
        "abs" => Value::Float(f.abs()),
        "sign" | "signum" => Value::Float(f.signum()),
        "is_positive" => Value::Bool(f > 0.0),
        "is_negative" => Value::Bool(f < 0.0),
        "is_zero" => Value::Bool(f == 0.0),
        "is_nan" => Value::Bool(f.is_nan()),
        "is_infinite" => Value::Bool(f.is_infinite()),
        "is_finite" => Value::Bool(f.is_finite()),
        "to_int" | "truncate" => Value::Int(f.trunc() as i64),
        "to_float" | "to_f64" => Value::Float(f),
        "to_f32" => Value::Float32(f as f32),
        // HIR types `to_u64()` as U64 for every receiver (see method_dispatch.rs).
        "to_u64" => Value::UInt { value: f as u64, width: 64 },
        "to_i8" | "to_i16" | "to_i32" | "to_i64" | "to_u8" | "to_u16" | "to_u32" => {
            let tname = &method[3..];
            let nt = NumericType::from_name(tname).expect("handled by match arm above");
            match cast_float_to_numeric(f, nt) {
                CastNumericResult::Int(v) => Value::Int(v),
                CastNumericResult::Float(v) => Value::Float(v),
            }
        }
        "to_string" | "to_text" => Value::text(format_f64_display(f)),
        "floor" => Value::Float(f.floor()),
        "ceil" => Value::Float(f.ceil()),
        "round" => Value::Float(f.round()),
        "trunc" => Value::Float(f.trunc()),
        "fract" => Value::Float(f.fract()),
        "sqrt" => Value::Float(f.sqrt()),
        "cbrt" => Value::Float(f.cbrt()),
        "exp" => Value::Float(f.exp()),
        "exp2" => Value::Float(f.exp2()),
        "ln" => Value::Float(f.ln()),
        "log2" => Value::Float(f.log2()),
        "log10" => Value::Float(f.log10()),
        "sin" => Value::Float(f.sin()),
        "cos" => Value::Float(f.cos()),
        "tan" => Value::Float(f.tan()),
        "asin" => Value::Float(f.asin()),
        "acos" => Value::Float(f.acos()),
        "atan" => Value::Float(f.atan()),
        "sinh" => Value::Float(f.sinh()),
        "cosh" => Value::Float(f.cosh()),
        "tanh" => Value::Float(f.tanh()),
        "clamp" => {
            let min = args.first().and_then(|v| v.as_float().ok()).unwrap_or(f64::MIN);
            let max = args.get(1).and_then(|v| v.as_float().ok()).unwrap_or(f64::MAX);
            Value::Float(f.clamp(min, max))
        }
        "min" => {
            let other = args.first().and_then(|v| v.as_float().ok()).unwrap_or(f);
            Value::Float(f.min(other))
        }
        "max" => {
            let other = args.first().and_then(|v| v.as_float().ok()).unwrap_or(f);
            Value::Float(f.max(other))
        }
        "pow" | "powf" => {
            let exp = args.first().and_then(|v| v.as_float().ok()).unwrap_or(1.0);
            Value::Float(f.powf(exp))
        }
        "powi" => {
            let exp = args.first().and_then(|v| v.as_int().ok()).unwrap_or(1) as i32;
            Value::Float(f.powi(exp))
        }
        "log" => {
            let base = args
                .first()
                .and_then(|v| v.as_float().ok())
                .unwrap_or(std::f64::consts::E);
            Value::Float(f.log(base))
        }
        "atan2" => {
            let other = args.first().and_then(|v| v.as_float().ok()).unwrap_or(1.0);
            Value::Float(f.atan2(other))
        }
        "hypot" => {
            let other = args.first().and_then(|v| v.as_float().ok()).unwrap_or(0.0);
            Value::Float(f.hypot(other))
        }
        "to_degrees" => Value::Float(f.to_degrees()),
        "to_radians" => Value::Float(f.to_radians()),
        "round_to" => {
            let places = args.first().and_then(|v| v.as_int().ok()).unwrap_or(0) as i32;
            let multiplier = 10f64.powi(places);
            Value::Float((f * multiplier).round() / multiplier)
        }
        "is_integer" => {
            // Check if float has no fractional part
            Value::Bool(f.fract() == 0.0 && f.is_finite())
        }
        "as_integer_ratio" => {
            // Return [numerator, denominator] array representing the float as a fraction
            // Works for finite floats only
            if !f.is_finite() {
                return Err(CompileError::Runtime(format!(
                    "as_integer_ratio() requires finite float, got {}",
                    f
                )));
            }

            // Simple implementation: multiply by powers of 10 until no fractional part
            // Then simplify using GCD
            let mut numerator = f;
            let mut denominator = 1i64;

            // Handle negative numbers
            let sign = if numerator < 0.0 { -1 } else { 1 };
            numerator = numerator.abs();

            // Multiply until we get an integer (up to 15 decimal places)
            for _ in 0..15 {
                if numerator.fract() == 0.0 {
                    break;
                }
                numerator *= 10.0;
                denominator *= 10;
            }

            let mut num = (numerator.round() as i64) * sign;
            let mut den = denominator;

            // Simplify using GCD
            fn gcd(mut a: i64, mut b: i64) -> i64 {
                a = a.abs();
                b = b.abs();
                while b != 0 {
                    let temp = b;
                    b = a % b;
                    a = temp;
                }
                a
            }

            let g = gcd(num, den);
            if g != 0 {
                num /= g;
                den /= g;
            }

            Value::array(vec![Value::Int(num), Value::Int(den)])
        }
        "fdiv" => {
            // Floor division for floats - rounds towards negative infinity
            let divisor = args.first().and_then(|v| v.as_float().ok()).unwrap_or(1.0);

            if divisor == 0.0 {
                return Err(CompileError::Runtime("division by zero in fdiv".to_string()));
            }

            Value::Float((f / divisor).floor())
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}

/// `f32` twin of [`handle_float_method_values`]: the result is always
/// narrowed back to `Value::Float32`. Like the native `f32` math lowering
/// (`codegen/instr/methods.rs`), inexact ops (`sqrt`, `sin`, `pow`, ...) run
/// through the `f64` libm entry and demote to `f32`, so interpreter and JIT
/// agree bit-for-bit.
pub(crate) fn handle_float32_method_values(f: f32, method: &str, args: &[Value]) -> Result<Option<Value>, CompileError> {
    let d = f as f64;
    let arg_f64 = |i: usize, default: f64| args.get(i).and_then(|v| v.as_float().ok()).unwrap_or(default);
    let narrowed = match method {
        "sqrt" => d.sqrt(),
        "cbrt" => d.cbrt(),
        "exp" => d.exp(),
        "exp2" => d.exp2(),
        "ln" => d.ln(),
        "log2" => d.log2(),
        "log10" => d.log10(),
        "sin" => d.sin(),
        "cos" => d.cos(),
        "tan" => d.tan(),
        "asin" => d.asin(),
        "acos" => d.acos(),
        "atan" => d.atan(),
        "sinh" => d.sinh(),
        "cosh" => d.cosh(),
        "tanh" => d.tanh(),
        "pow" | "powf" => d.powf(arg_f64(0, 1.0)),
        "powi" => d.powi(args.first().and_then(|v| v.as_int().ok()).unwrap_or(1) as i32),
        "log" => d.log(arg_f64(0, std::f64::consts::E)),
        "atan2" => d.atan2(arg_f64(0, 1.0)),
        "hypot" => d.hypot(arg_f64(0, 0.0)),
        "to_degrees" => d.to_degrees(),
        "to_radians" => d.to_radians(),
        "round_to" => {
            let places = args.first().and_then(|v| v.as_int().ok()).unwrap_or(0) as i32;
            let multiplier = 10f64.powi(places);
            (d * multiplier).round() / multiplier
        }
        "fdiv" => {
            let divisor = arg_f64(0, 1.0);
            if divisor == 0.0 {
                return Err(CompileError::Runtime("division by zero in fdiv".to_string()));
            }
            (d / divisor).floor()
        }
        _ => {
            return Ok(handle_float_method_values(d, method, args)?.map(|v| match v {
                Value::Float(x) => Value::Float32(x as f32),
                other => other,
            }));
        }
    };
    Ok(Some(Value::Float32(narrowed as f32)))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn handle_float32_methods(
    f: f32,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let arity = match method {
        "clamp" => 2,
        "min" | "max" | "pow" | "powf" | "powi" | "log" | "atan2" | "hypot" | "round_to" | "fdiv" => 1,
        _ => 0,
    };
    let mut evaluated = Vec::with_capacity(arity);
    for arg in args.iter().take(arity) {
        evaluated.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
    }
    handle_float32_method_values(f, method, &evaluated)
}

/// Handle Float methods
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_float_methods(
    f: f64,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let arity = match method {
        "clamp" => 2,
        "min" | "max" | "pow" | "powf" | "powi" | "log" | "atan2" | "hypot" | "round_to" | "fdiv" => 1,
        _ => 0,
    };
    let mut evaluated = Vec::with_capacity(arity);
    for arg in args.iter().take(arity) {
        evaluated.push(evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?);
    }
    handle_float_method_values(f, method, &evaluated)
}

/// Handle Bool methods
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub fn handle_bool_methods(
    b: bool,
    method: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    let result = match method {
        "to_int" => Value::Int(if b { 1 } else { 0 }),
        "to_string" | "to_text" => Value::text(b.to_string()),
        "is_public" => Value::Bool(b),
        "then" => {
            // Returns Some(result) if true, None if false
            if b {
                let func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
                if let Value::Lambda {
                    params,
                    body,
                    env: captured,
                } = func
                {
                    let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                    let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                        &captured,
                        &params,
                        &[],
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    let result = crate::interpreter::interpreter_helpers::eval_lambda_body(
                        &body,
                        params.return_type(),
                        &mut local_env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    return Ok(Some(Value::some(result)));
                }
                return Ok(Some(Value::some(Value::Nil)));
            }
            return Ok(Some(Value::none()));
        }
        "then_else" => {
            let then_func = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let else_func = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let func = if b { then_func } else { else_func };
            if let Value::Lambda {
                params,
                body,
                env: captured,
            } = func
            {
                let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
                let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                    &captured,
                    &params,
                    &[],
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?;
                return Ok(Some(crate::interpreter::interpreter_helpers::eval_lambda_body(
                    &body,
                    params.return_type(),
                    &mut local_env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?));
            }
            return Ok(Some(Value::Nil));
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}
