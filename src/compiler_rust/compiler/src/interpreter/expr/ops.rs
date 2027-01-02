use std::cmp::Ordering;
use std::collections::HashMap;

use simple_parser::ast::{BinOp, Expr, PointerKind, UnaryOp};

use super::casting::cast_value;
use super::evaluate_expr;
use super::units::{evaluate_unit_binary_inner, evaluate_unit_unary_inner};
use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{
    BorrowMutValue, BorrowValue, ManualHandleValue, ManualSharedValue, ManualUniqueValue, ManualWeakValue, Value,
};

use super::super::{await_value, check_unit_binary_op, check_unit_unary_op, ClassDef, Enums, Env, FunctionDef, ImplMethods};
use super::super::core_types::get_identifier_name;
use super::super::interpreter_state::{CONST_NAMES, IMMUTABLE_VARS};
use std::sync::Arc;

/// Detect the wrap-width of a binary unsigned-arithmetic op.
///
/// If at least one operand is `Value::UInt`, returns `Some(width)` so the caller
/// can apply modulo-2^width wrap to produce a `Value::UInt` result. When both
/// sides are UInt with different widths, the wider one wins (i.e., the result
/// uses the maximum width). When neither side is UInt, returns `None` so the
/// caller falls through to signed `Value::Int` semantics.
///
/// See doc/08_tracking/bug/interpreter_u32_wrap_subtraction_2026-05-01.md.
fn uint_wrap_width(left: &Value, right: &Value) -> Option<u8> {
    match (left, right) {
        (Value::UInt { width: a, .. }, Value::UInt { width: b, .. }) => Some(*a.max(b)),
        (Value::UInt { width, .. }, _) | (_, Value::UInt { width, .. }) => Some(*width),
        _ => None,
    }
}

/// Width selection for binary arithmetic, division, modulo, power, and bitwise
/// ops involving `Value::UInt`.
///
/// A plain `Value::Int` adopts a narrow (`u8`/`u16`/`u32`) unsigned peer's
/// width only when the `Int` comes from an untyped integer literal whose value
/// fits in that narrow unsigned range (`200u8 + 100`, `0 + b`, `x * 2`). Any
/// computed or variable `Value::Int` — including widened `u8 << n` / `u16 << n`
/// results and `i64` bindings — stays signed `i64` without narrowing to the
/// narrow unsigned peer (`(b << 1) + 255u8 == 257`, `~((b << 1) | c) == -4`,
/// `18u8 * 65536 == 1179653`, `200u8 / -3 == -66`). `u64` peers keep 64-bit
/// unsigned arithmetic.
///
/// See doc/08_tracking/bug/seed_interp_widened_u8_shift_is_unsigned_2026-12-23.sdn.
fn uint_arith_wrap_width(left_expr: &Expr, left: &Value, right_expr: &Expr, right: &Value) -> Option<u8> {
    fn fits_narrow_literal(width: u8, expr: &Expr, v: &Value) -> bool {
        match (width, expr, v) {
            (64, _, _) => true,
            (w, Expr::Integer(_), Value::Int(n)) if w < 64 => *n >= 0 && (*n as u64) < (1u64 << w),
            (w, _, Value::Int(_)) if w < 64 => false,
            _ => true,
        }
    }
    match (left, right) {
        (Value::UInt { width, .. }, other @ Value::Int(_))
            if !fits_narrow_literal(*width, right_expr, other) =>
        {
            None
        }
        (other @ Value::Int(_), Value::UInt { width, .. })
            if !fits_narrow_literal(*width, left_expr, other) =>
        {
            None
        }
        _ => uint_wrap_width(left, right),
    }
}

/// Compare integer values without routing `u64` through signed `i64` storage.
///
/// `Value::as_int()` intentionally exposes the raw machine word as `i64` for
/// bitwise operations, but ordering is semantic: every high-bit `u64` is
/// greater than every non-negative `i64`, not negative. Keep this owner next
/// to unsigned arithmetic dispatch so all four relational operators share the
/// same signed/unsigned boundary policy.
fn integer_ordering(left: &Value, right: &Value) -> Option<Ordering> {
    match (left, right) {
        (Value::Int(a), Value::Int(b)) => Some(a.cmp(b)),
        (Value::UInt { value: a, .. }, Value::UInt { value: b, .. }) => Some(a.cmp(b)),
        (Value::Int(a), Value::UInt { value: b, .. }) => {
            if *a < 0 {
                Some(Ordering::Less)
            } else {
                Some((*a as u64).cmp(b))
            }
        }
        (Value::UInt { value: a, .. }, Value::Int(b)) => {
            if *b < 0 {
                Some(Ordering::Greater)
            } else {
                Some(a.cmp(&(*b as u64)))
            }
        }
        _ => None,
    }
}

/// Apply modulo-2^width wrap to a u64 result and produce `Value::UInt`.
pub(in crate::interpreter) fn wrap_uint(value: u64, width: u8) -> Value {
    let masked = match width {
        8 => (value as u8) as u64,
        16 => (value as u16) as u64,
        32 => (value as u32) as u64,
        64 => value,
        _ => value, // unknown width — pass through unchanged
    };
    Value::UInt { value: masked, width }
}

/// Determine the float-precision dispatch for a binary op:
///   - `Some(true)` => use `f32` (both sides float-kind, neither is `f64`)
///   - `Some(false)` => use `f64` (at least one side is `Value::Float`)
///   - `None` => not float-dispatch (caller falls through to int/uint path)
///
/// Mirrors the W5-I `uint_wrap_width` helper. Without this, `f32` arithmetic
/// silently widened to `f64` and produced wrong precision (e.g. the LZMA-style
/// `0.1f32 + 0.2f32 - 0.3f32` returned the f64 error 5.55e-17 instead of `0.0`).
fn float_kind(left: &Value, right: &Value) -> Option<bool> {
    let l_f64 = matches!(left, Value::Float(_));
    let r_f64 = matches!(right, Value::Float(_));
    let l_f32 = matches!(left, Value::Float32(_));
    let r_f32 = matches!(right, Value::Float32(_));
    if l_f64 || r_f64 {
        Some(false) // f64 dispatch
    } else if l_f32 || r_f32 {
        Some(true) // f32 dispatch
    } else {
        None
    }
}

fn concat_text(left: &str, right: &str) -> String {
    let mut text = String::with_capacity(left.len() + right.len());
    text.push_str(left);
    text.push_str(right);
    text
}

/// Read a value as `f32`, widening from `Float32` natively or from int kinds.
/// Used for `f32`-precision arithmetic; never widens through f64.
fn as_f32(v: &Value) -> Result<f32, CompileError> {
    match v {
        Value::Float32(f) => Ok(*f),
        Value::Int(i) => Ok(*i as f32),
        Value::UInt { value, .. } => Ok(*value as f32),
        Value::Bool(b) => Ok(if *b { 1.0 } else { 0.0 }),
        Value::Float(f) => Ok(*f as f32),
        _ => v.as_float().map(|x| x as f32),
    }
}

/// Division/modulo by zero carries the evaluating node's position in the
/// message text itself, not only in the error context: the CLI renders
/// `file:line:col`, and the documented span contract for this diagnostic is
/// the literal `line N` phrase (gap 3, error-location reporting;
/// doc/08_tracking/bug/compiler_interpreter_integration_real_gaps_found_2026-09-06.md).
pub(crate) fn division_by_zero_error(message: &'static str, help: &'static str) -> CompileError {
    let message = match crate::interpreter::get_current_node_span() {
        Some(span) => format!("{message} (at line {}, column {})", span.line, span.column),
        None => message.to_string(),
    };
    let ctx = ErrorContext::new()
        .with_code(codes::DIVISION_BY_ZERO)
        .with_help(help)
        .with_note("check that the divisor is not zero before the operation");
    CompileError::semantic_with_context(message, ctx)
}

/// Static integer width of an expression, as the pure-Simple type checker
/// assigns it: an untyped literal adopts the typed operand, so `m + 1` with
/// `m: i32` is i32. `Value::Int` carries no width, so the interpreter reads
/// it from the declaration (`Env::declared_int_width`), a cast, or a suffix.
/// Bug: doc/08_tracking/bug/seed_i32_overflow_interp_vs_jit_divergence_2026-11-05.md
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum StaticIntWidth {
    /// An unsuffixed integer literal: takes the other operand's width.
    Literal,
    /// A declared i8/i16/i32 value.
    Narrow(u8),
    /// i64, unknown, or not an integer: no narrowing.
    Wide,
}

pub(crate) fn static_int_width(expr: &Expr, env: &Env) -> StaticIntWidth {
    static_int_width_with_fns(expr, env, None)
}

fn optional_inner_narrow_width(ty: &simple_parser::ast::Type) -> Option<u8> {
    use simple_parser::ast::Type;
    let resolved = crate::interpreter::resolve_generic_type_in_scope(ty);
    match &resolved {
        Type::Optional(inner) => Env::narrow_signed_width_of(Some(inner)),
        Type::Generic { name, args } if name == "Option" || name == "Result" => {
            args.first().and_then(|inner| Env::narrow_signed_width_of(Some(inner)))
        }
        Type::Capability { inner, .. } => optional_inner_narrow_width(inner),
        _ => None,
    }
}

fn call_return_narrow_width(
    callee: &Expr,
    args: &[simple_parser::ast::Argument],
    env: &Env,
    functions: Option<&HashMap<String, Arc<FunctionDef>>>,
    unwrap_optional: bool,
) -> StaticIntWidth {
    use simple_parser::ast::Type;
    let Some(functions) = functions else {
        return StaticIntWidth::Wide;
    };
    let Expr::Identifier(fn_name) = callee else {
        return StaticIntWidth::Wide;
    };
    let Some(func) = functions.get(fn_name) else {
        return StaticIntWidth::Wide;
    };
    let Some(ret_ty) = func.return_type.as_ref() else {
        return StaticIntWidth::Wide;
    };
    if unwrap_optional {
        if let Some(w) = optional_inner_narrow_width(ret_ty) {
            return StaticIntWidth::Narrow(w);
        }
    } else if let Some(w) = Env::narrow_signed_width_of(Some(ret_ty)) {
        return StaticIntWidth::Narrow(w);
    }
    // Generic function whose return type is a type parameter `T` (or `T?` when
    // unwrapping): infer width from the matching argument's static width.
    let target_tp = if unwrap_optional {
        match ret_ty {
            Type::Optional(inner) => match inner.as_ref() {
                Type::Simple(tp) if func.generic_params.iter().any(|gp| gp == tp) => Some(tp.as_str()),
                _ => None,
            },
            Type::Generic { name, args: targs } if name == "Option" || name == "Result" => {
                targs.first().and_then(|inner| match inner {
                    Type::Simple(tp) if func.generic_params.iter().any(|gp| gp == tp) => Some(tp.as_str()),
                    _ => None,
                })
            }
            _ => None,
        }
    } else {
        match ret_ty {
            Type::Simple(tp) if func.generic_params.iter().any(|gp| gp == tp) => Some(tp.as_str()),
            _ => None,
        }
    };
    let Some(tp) = target_tp else {
        return StaticIntWidth::Wide;
    };
    for (idx, param) in func.params.iter().enumerate() {
        let param_matches = matches!(param.ty.as_ref(), Some(Type::Simple(pt)) if pt == tp);
        if !param_matches {
            continue;
        }
        let arg_expr = args
            .iter()
            .find(|a| a.name.as_deref() == Some(param.name.as_str()))
            .or_else(|| args.get(idx))
            .map(|a| &a.value);
        if let Some(arg_expr) = arg_expr {
            let w = static_int_width_with_fns(arg_expr, env, Some(functions));
            if matches!(w, StaticIntWidth::Narrow(_)) {
                return w;
            }
        }
    }
    StaticIntWidth::Wide
}

fn tuple_slot_narrow_width(
    receiver: &Expr,
    index: usize,
    env: &Env,
    functions: Option<&HashMap<String, Arc<FunctionDef>>>,
) -> StaticIntWidth {
    use simple_parser::ast::Type;
    match receiver {
        Expr::Tuple(elems) => elems
            .get(index)
            .map_or(StaticIntWidth::Wide, |e| static_int_width_with_fns(e, env, functions)),
        Expr::Identifier(name) => match env.declared_slot_type(name) {
            Some(Type::Tuple(elem_tys)) => Env::narrow_signed_width_of(elem_tys.get(index))
                .map_or(StaticIntWidth::Wide, StaticIntWidth::Narrow),
            _ => StaticIntWidth::Wide,
        },
        _ => StaticIntWidth::Wide,
    }
}

pub(crate) fn static_int_width_with_fns(
    expr: &Expr,
    env: &Env,
    functions: Option<&HashMap<String, Arc<FunctionDef>>>,
) -> StaticIntWidth {
    use simple_parser::NumericSuffix;
    match expr {
        Expr::Integer(_) => StaticIntWidth::Literal,
        Expr::TypedInteger(_, NumericSuffix::I8) => StaticIntWidth::Narrow(8),
        Expr::TypedInteger(_, NumericSuffix::I16) => StaticIntWidth::Narrow(16),
        Expr::TypedInteger(_, NumericSuffix::I32) => StaticIntWidth::Narrow(32),
        Expr::Identifier(name) => env
            .declared_int_width(name)
            .map_or(StaticIntWidth::Wide, StaticIntWidth::Narrow),
        Expr::Cast { target_type, .. } => {
            let resolved = crate::interpreter::resolve_generic_type_in_scope(target_type);
            Env::narrow_signed_width_of(Some(&resolved)).map_or(StaticIntWidth::Wide, StaticIntWidth::Narrow)
        }
        Expr::UnwrapOrReturn { expr: inner, .. }
        | Expr::Coalesce { expr: inner, .. }
        | Expr::UnwrapOr { expr: inner, .. }
        | Expr::UnwrapElse { expr: inner, .. } => {
            let unwrapped = match inner.as_ref() {
                Expr::Identifier(name) => env
                    .declared_slot_type(name)
                    .and_then(optional_inner_narrow_width)
                    .map_or(StaticIntWidth::Wide, StaticIntWidth::Narrow),
                Expr::Call { callee, args } => call_return_narrow_width(callee, args, env, functions, true),
                other => static_int_width_with_fns(other, env, functions),
            };
            if matches!(unwrapped, StaticIntWidth::Narrow(_)) {
                unwrapped
            } else if let Expr::Coalesce { default, .. } | Expr::UnwrapOr { default, .. } = expr {
                let default_width = static_int_width_with_fns(default, env, functions);
                if matches!(default_width, StaticIntWidth::Narrow(_)) || matches!(inner.as_ref(), Expr::Nil) {
                    default_width
                } else {
                    StaticIntWidth::Wide
                }
            } else {
                StaticIntWidth::Wide
            }
        }
        Expr::Call { callee, args } => call_return_narrow_width(callee, args, env, functions, false),
        Expr::TupleIndex { receiver, index } => tuple_slot_narrow_width(receiver, *index, env, functions),
        Expr::FieldAccess { receiver, field } => field
            .parse::<usize>()
            .ok()
            .map_or(StaticIntWidth::Wide, |idx| tuple_slot_narrow_width(receiver, idx, env, functions)),
        Expr::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => match (
            static_int_width_with_fns(then_branch, env, functions),
            static_int_width_with_fns(else_branch, env, functions),
        ) {
            (StaticIntWidth::Narrow(w), StaticIntWidth::Literal)
            | (StaticIntWidth::Literal, StaticIntWidth::Narrow(w)) => StaticIntWidth::Narrow(w),
            (StaticIntWidth::Narrow(a), StaticIntWidth::Narrow(b)) if a == b => StaticIntWidth::Narrow(a),
            _ => StaticIntWidth::Wide,
        },
        Expr::DoBlock(stmts) => match stmts.last() {
            Some(simple_parser::ast::Node::Expression(e)) => static_int_width_with_fns(e, env, functions),
            _ => StaticIntWidth::Wide,
        },
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::BitNot,
            operand,
        } => static_int_width_with_fns(operand, env, functions),
        // A shift has the type of its left operand.
        Expr::Binary {
            op: BinOp::ShiftLeft | BinOp::ShiftRight,
            left,
            ..
        } => static_int_width_with_fns(left, env, functions),
        Expr::Binary {
            op:
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::Pow
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor,
            left,
            right,
        } => match (
            static_int_width_with_fns(left, env, functions),
            static_int_width_with_fns(right, env, functions),
        ) {
            (StaticIntWidth::Literal, StaticIntWidth::Literal) => StaticIntWidth::Literal,
            (StaticIntWidth::Narrow(w), StaticIntWidth::Literal)
            | (StaticIntWidth::Literal, StaticIntWidth::Narrow(w)) => StaticIntWidth::Narrow(w),
            (StaticIntWidth::Narrow(a), StaticIntWidth::Narrow(b)) if a == b => StaticIntWidth::Narrow(a),
            _ => StaticIntWidth::Wide,
        },
        _ => StaticIntWidth::Wide,
    }
}

/// Two's-complement wrap of `v` to a signed `width`-bit integer, sign-extended
/// back to i64 (what a native `i32` add/sub/mul produces).
pub(crate) fn wrap_signed(v: i64, width: u8) -> i64 {
    let shift = 64 - u32::from(width);
    (v << shift) >> shift
}

fn fast_int_binop(op: &BinOp, left: i64, right: i64) -> Result<Option<Value>, CompileError> {
    let value = match op {
        BinOp::Add => Value::Int(left.wrapping_add(right)),
        BinOp::Sub => Value::Int(left.wrapping_sub(right)),
        BinOp::Mul | BinOp::MatMul => Value::Int(left.wrapping_mul(right)),
        BinOp::Div => {
            if right == 0 {
                return Err(division_by_zero_error("division by zero", "cannot divide by zero"));
            }
            Value::Int(left.wrapping_div(right))
        }
        BinOp::Mod => {
            if right == 0 {
                return Err(division_by_zero_error(
                    "modulo by zero",
                    "cannot perform modulo by zero",
                ));
            }
            Value::Int(left.wrapping_rem(right))
        }
        BinOp::Lt => Value::Bool(left < right),
        BinOp::Gt => Value::Bool(left > right),
        BinOp::LtEq => Value::Bool(left <= right),
        BinOp::GtEq => Value::Bool(left >= right),
        BinOp::Eq | BinOp::Is => Value::Bool(left == right),
        BinOp::NotEq => Value::Bool(left != right),
        BinOp::Pow => {
            if right < 0 {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_OPERATION)
                    .with_help("use float exponentiation for negative exponents");
                return Err(CompileError::semantic_with_context(
                    "invalid operation: negative exponent not supported for integers",
                    ctx,
                ));
            }
            Value::Int(crate::semantics::wrapping_int_pow(left, right as u64))
        }
        BinOp::BitAnd => Value::Int(left & right),
        BinOp::BitOr => Value::Int(left | right),
        BinOp::BitXor => Value::Int(left ^ right),
        BinOp::ShiftLeft => Value::Int(left.wrapping_shl(right as u32)),
        BinOp::ShiftRight => Value::Int(left.wrapping_shr(right as u32)),
        _ => return Ok(None),
    };
    Ok(Some(value))
}

/// Unwrap single-layer `Option::Some(...)` on one or both sides when at
/// least one operand is `Option::Some(...)` and neither unwrapped payload is
/// nil-like, so `Some(CustomEq) == Some(CustomEq)` (and `!=`) dispatches to
/// the inner class's `__eq__`/`__ne__` method just like `nullable_eq`.
fn unwrap_option_some_pair<'a>(left: &'a Value, right: &'a Value) -> Option<(&'a Value, &'a Value)> {
    let l = left.unwrap_option_payload();
    let r = right.unwrap_option_payload();
    if (std::ptr::eq(l, left) && std::ptr::eq(r, right)) || l.is_nil_like() || r.is_nil_like() {
        None
    } else {
        Some((l, r))
    }
}

/// Try to dispatch a binary operator to a method on an Object value.
/// Returns None if the left value is not an Object or doesn't have the method.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn try_object_binop_method(
    method_name: &str,
    left: &Value,
    right: &Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Option<Result<Value, CompileError>> {
    if let Value::Object { class, fields } = left {
        let method = classes
            .get(class.as_str())
            .and_then(|cd| cd.methods.iter().find(|m| m.name == method_name).cloned())
            .map(Arc::new)
            .or_else(|| {
                impl_methods
                    .get(class.as_str())
                    .and_then(|ms| ms.iter().find(|m| m.name == method_name).cloned())
            });
        if let Some(method) = method {
            let self_ctx = Some((class.as_str(), fields));
            return Some(super::super::interpreter_call::exec_function_with_values_and_self(
                &method,
                std::slice::from_ref(right),
                env,
                functions,
                classes,
                enums,
                impl_methods,
                self_ctx,
            ));
        }
    } else if let Value::ClassInstance(instance) = left {
        let class_name = instance.class();
        let method = classes
            .get(class_name)
            .and_then(|cd| cd.methods.iter().find(|m| m.name == method_name).cloned())
            .map(Arc::new)
            .or_else(|| {
                impl_methods
                    .get(class_name)
                    .and_then(|ms| ms.iter().find(|m| m.name == method_name).cloned())
            });
        if let Some(method) = method {
            let mut self_fields = HashMap::new();
            self_fields.insert("self".to_string(), left.clone());
            let self_fields = Arc::new(self_fields);
            let self_ctx = Some((class_name, &self_fields));
            return Some(super::super::interpreter_call::exec_function_with_values_and_self(
                &method,
                std::slice::from_ref(right),
                env,
                functions,
                classes,
                enums,
                impl_methods,
                self_ctx,
            ));
        }
    }
    None
}
/// Try to dispatch a unary operator to a dunder method on an Object value.
/// Returns None if the value is not an Object or doesn't have the method.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn try_dunder_unaryop(
    dunder_name: &str,
    operand: &Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Option<Result<Value, CompileError>> {
    if let Value::Object { class, fields } = operand {
        let method = classes
            .get(class.as_str())
            .and_then(|cd| cd.methods.iter().find(|m| m.name == dunder_name).cloned())
            .map(Arc::new)
            .or_else(|| {
                impl_methods
                    .get(class.as_str())
                    .and_then(|ms| ms.iter().find(|m| m.name == dunder_name).cloned())
            });
        if let Some(method) = method {
            let self_ctx = Some((class.as_str(), fields));
            return Some(super::super::interpreter_call::exec_function_with_values_and_self(
                &method,
                &[],
                env,
                functions,
                classes,
                enums,
                impl_methods,
                self_ctx,
            ));
        }
    }
    None
}

/// True when `expr` is an unsuffixed integer literal above `i64::MAX`, which
/// the lexer encodes as a negative `Expr::Integer(n)` (negative source literals
/// parse as `Expr::Unary { op: UnaryOp::Neg, .. }`).
pub(crate) fn is_high_bit_unsuffixed_int_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Integer(n) if *n < 0)
}

/// Equality between a 64-bit `Value::UInt` and a NEGATIVE `Value::Int`
/// produced specifically by an unsuffixed literal above `i64::MAX`.
///
/// An unsuffixed literal above `i64::MAX` (`0xFFFF_FFFF_FFFF_FFF0`) lexes to
/// its 64-bit pattern stored as a negative `Expr::Integer(-16)`, so
/// `u64_field == 0xFFFF...` compares the bit patterns as compiled lanes do
/// (interp_u64_above_i64_max_signed_compare_and_print_2026-11-03). A signed
/// `i64` variable or expression (`val n: i64 = 0 - 1; n == u64_max`) is NOT an
/// unsuffixed high-bit literal and must compare mathematically (`false`).
pub(crate) fn uint64_literal_word_eq(
    left_expr: &Expr,
    left: &Value,
    right_expr: &Expr,
    right: &Value,
) -> Option<bool> {
    match (left, right) {
        (Value::UInt { value, width: 64 }, Value::Int(i))
            if *i < 0 && is_high_bit_unsuffixed_int_literal(right_expr) =>
        {
            Some(*value == *i as u64)
        }
        (Value::Int(i), Value::UInt { value, width: 64 })
            if *i < 0 && is_high_bit_unsuffixed_int_literal(left_expr) =>
        {
            Some(*value == *i as u64)
        }
        _ => None,
    }
}

/// Equality between a 64-bit `Value::UInt` and a NEGATIVE `Value::Int`
/// (value-only helper for explicit high-bit literal matcher checks).
pub(crate) fn uint64_word_eq(left: &Value, right: &Value) -> Option<bool> {
    match (left, right) {
        (Value::UInt { value, width: 64 }, Value::Int(i)) | (Value::Int(i), Value::UInt { value, width: 64 })
            if *i < 0 =>
        {
            Some(*value == *i as u64)
        }
        _ => None,
    }
}

/// Mixed int/float `==` / `!=` promotes numerically exactly like `<` / `<=` /
/// `>` / `>=` (`float_kind` + `as_float`, widening `f32` exactly to `f64`), so
/// `Int(-5) == Float(-5.0)` and `UInt(1 << 63) == Float(9223372036854775808.0)`
/// hold. Returns `None` unless at least one side is a float and BOTH sides are
/// numeric scalars (`Int`, `UInt`, `Float`, `Float32`); bool/text/option
/// equality is left to `Value` equality.
pub(crate) fn numeric_float_equality(left: &Value, right: &Value) -> Option<bool> {
    let is_numeric = |v: &Value| matches!(v, Value::Int(_) | Value::UInt { .. } | Value::Float(_) | Value::Float32(_));
    if !is_numeric(left) || !is_numeric(right) || float_kind(left, right).is_none() {
        return None;
    }
    Some(left.as_float().ok()? == right.as_float().ok()?)
}

/// Ordering for comparisons where at least one side is an UNSIGNED integer
/// (`Value::UInt`), returning `None` when neither side is unsigned so the
/// caller falls through to its existing arms.
///
/// Without this, every ordering arm (`<`, `>`, `<=`, `>=`) ended at
/// `left_val.as_int()? OP right_val.as_int()?`, which reinterprets a `u64`
/// as `i64`. Any `u64` at or above `2^63` therefore compared as a NEGATIVE
/// number, so `0x8000_0000_0000_0000u64 > 0u64` evaluated to `false` while
/// the JIT and native lanes said `true` — identical source, opposite result
/// per engine. Storage and `to_text()` were always correct; only the
/// comparison was signed, which is why the corruption looked like it lived
/// somewhere else entirely (it was originally filed as a `u64` field being
/// destroyed by `Option` unwrapping: the failed narrowing in
/// `if val f = find_valid(...)` was a downstream CONSEQUENCE of the guard
/// `frame.checksum > 0u64` wrongly evaluating to `false`, not a defect in
/// `Option` at all).
/// See `doc/08_tracking/bug/interp_u64_high_bit_option_unwrap_corruption_2026-07-11.md`.
///
/// Mixed `UInt`/`Int` is well-defined rather than delegated: a negative
/// signed value is less than every unsigned value (it cannot be represented
/// as one), and a non-negative signed value compares as its `u64` widening.
/// Deferring to Rust's own `u64`/`i64` mixed comparison is not possible —
/// there isn't one — and casting either way reintroduces the exact wrap this
/// function exists to prevent.
fn unsigned_ordering(left: &Value, right: &Value) -> Option<std::cmp::Ordering> {
    use std::cmp::Ordering;
    match (left, right) {
        (Value::UInt { value: a, .. }, Value::UInt { value: b, .. }) => Some(a.cmp(b)),
        (Value::UInt { value: a, .. }, Value::Int(b)) => {
            Some(if *b < 0 { Ordering::Greater } else { a.cmp(&(*b as u64)) })
        }
        (Value::Int(a), Value::UInt { value: b, .. }) => Some(if *a < 0 { Ordering::Less } else { (*a as u64).cmp(b) }),
        _ => None,
    }
}

/// Check if a variable name refers to an immutable binding
fn is_variable_immutable(name: &str) -> bool {
    CONST_NAMES.with(|cell| cell.borrow().contains(name)) || IMMUTABLE_VARS.with(|cell| cell.borrow().contains(name))
}

/// Check if an array is 2D (array of arrays)
fn is_2d_array(arr: &[Value]) -> bool {
    !arr.is_empty() && arr.iter().all(|v| matches!(v, Value::Array(_) | Value::FrozenArray(_)))
}

/// Check if a value is a pointer type (can be dereferenced)
/// A borrowed aggregate parameter binds as the plain value (see
/// `unwrap_aggregate_borrow`), so `*p` on it is the value itself.
fn operand_is_borrow_param(operand: &Expr, env: &Env) -> bool {
    matches!(operand, Expr::Identifier(name)
        if env.contains_key(&crate::interpreter::place::borrow_param_marker(name)))
}

fn is_pointer_type(val: &Value) -> bool {
    matches!(
        val,
        Value::Unique(_)
            | Value::Shared(_)
            | Value::Weak(_)
            | Value::Handle(_)
            | Value::Borrow(_)
            | Value::BorrowMut(_)
    )
}

/// Trust `.?`'s own presence decision instead of re-testing the payload's
/// truthiness. `expr.?` (`Expr::ExistsCheck`) already evaluates to "the
/// unwrapped value if present, `Value::Nil` if absent" -- feeding that value
/// back through generic `Value::truthy()` re-decides presence a second time,
/// this time from the *payload's* truthiness, and wrongly rejects
/// `Some(0)`/`Some(false)`/etc. Mirrors N2's `is_condition_present`
/// (interpreter_control.rs, if/elif/while/match-guard sites; see
/// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
/// applied here to `and`/`or`/`not` boolean-operator operands.
fn is_condition_present(condition_expr: &Expr, val: &Value) -> bool {
    if matches!(condition_expr, Expr::ExistsCheck(_)) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

/// `default` of parameter `i` of `inner` as a function that runs where `inner`
/// runs it, and how many of the arguments before it the default may read: a
/// lambda's reads them all, a `fn`'s none.
fn inner_default_alone(inner: &Value, i: usize, default: &Expr) -> (Value, usize) {
    match inner {
        Value::Function { name, def, captured_env } => {
            let mut alone = FunctionDef::clone(def);
            alone.params.clear();
            alone.return_type = None;
            alone.return_constraint = None;
            alone.contract = None;
            alone.is_generator = false;
            alone.body.statements = vec![simple_parser::ast::Node::Expression(default.clone())];
            if let Some(owner) = crate::interpreter::interpreter_call::function_module_owner(def) {
                crate::interpreter::tag_function_module_owner(&mut alone, &owner);
            }
            let alone = Value::Function {
                name: name.clone(),
                def: Arc::new(alone),
                captured_env: Arc::clone(captured_env),
            };
            (alone, 0)
        }
        Value::Lambda { params, env, .. } => {
            let alone = Value::Lambda {
                params: Arc::new(params[..i].to_vec().into()),
                body: Box::new(default.clone()),
                env: Arc::clone(env),
            };
            (alone, i)
        }
        _ => unreachable!("only a function or a lambda has a default"),
    }
}

pub(super) fn eval_op_expr(
    expr: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    match expr {
        Expr::New { expr, .. } => {
            // Phase 1 stub: evaluate inner expression, ignore allocator spec
            // Future phases will use the pointer kind for actual allocation
            let inner = evaluate_expr(expr, env, functions, classes, enums, impl_methods)?;
            Ok(Some(inner))
        }
        Expr::Binary { op, left, right } => {
            // Handle suspension boolean operators specially (lazy evaluation with await)
            // and~ : evaluate left, if truthy then await right and return logical AND
            // or~  : evaluate left, if truthy return true, else await right and return result
            // Operands a special form already evaluated and then fell through
            // (a `>>`/`<<` that is not a composition): never evaluated twice.
            let mut pre_evaluated: Option<(Value, Value)> = None;
            match op {
                BinOp::AndSuspend => {
                    let _clear = crate::interpreter::push_expected_target_type(None);
                    let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    let left_result = is_condition_present(left, &left_val);

                    if !left_result {
                        // Short-circuit: left is falsy, don't evaluate right
                        return Ok(Some(Value::Bool(false)));
                    }
                    // Left is truthy, await right and return logical AND
                    let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                    let awaited_right = await_value(right_val)?;
                    let right_result = is_condition_present(right, &awaited_right);

                    return Ok(Some(Value::Bool(right_result)));
                }
                BinOp::OrSuspend => {
                    let _clear = crate::interpreter::push_expected_target_type(None);
                    let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    let left_result = is_condition_present(left, &left_val);

                    if left_result {
                        // Short-circuit: left is truthy, don't evaluate right
                        return Ok(Some(Value::Bool(true)));
                    }
                    // Left is falsy, await right and return its truthiness
                    let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                    let awaited_right = await_value(right_val)?;
                    let right_result = is_condition_present(right, &awaited_right);

                    return Ok(Some(Value::Bool(right_result)));
                }
                BinOp::And | BinOp::Or if crate::interpreter::is_coverage_enabled() => {
                    let _clear = crate::interpreter::push_expected_target_type(None);
                    // A standalone `and`/`or` is its own decision; record its
                    // operands as conditions. Same short-circuit semantics.
                    return crate::interpreter::eval_and_or_decision(
                        expr,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )
                    .map(Some);
                }
                BinOp::And => {
                    let _clear = crate::interpreter::push_expected_target_type(None);
                    let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    if !is_condition_present(left, &left_val) {
                        return Ok(Some(Value::Bool(false)));
                    }
                    let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                    return Ok(Some(Value::Bool(is_condition_present(right, &right_val))));
                }
                BinOp::Or => {
                    let _clear = crate::interpreter::push_expected_target_type(None);
                    let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    if is_condition_present(left, &left_val) {
                        return Ok(Some(Value::Bool(true)));
                    }
                    let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                    return Ok(Some(Value::Bool(is_condition_present(right, &right_val))));
                }
                BinOp::ShiftRight | BinOp::ShiftLeft | BinOp::Compose => {
                    let _clear = crate::interpreter::push_expected_target_type(None);
                    // Compose operators: f >> g → \__c0..: g(f(__c0..)),
                    // f << g → \__c0..: f(g(__c0..)). The lambda takes what the
                    // inner function takes (todo 1126).
                    let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                    let arity = |v: &Value| match v {
                        Value::Function { def, .. } => Some(def.params.len()),
                        Value::Lambda { params, .. } => Some(params.len()),
                        Value::NativeFunction(_) => Some(1),
                        _ => None,
                    };
                    if let (Some(left_arity), Some(right_arity)) = (arity(&left_val), arity(&right_val)) {
                        let backward = matches!(op, BinOp::ShiftLeft);
                        let (inner, outer, inner_arity) = if backward {
                            ("__compose_g", "__compose_f", right_arity)
                        } else {
                            ("__compose_f", "__compose_g", left_arity)
                        };
                        let params: Vec<String> = (0..inner_arity.max(1)).map(|i| format!("__c{i}")).collect();
                        // An omitted argument of the composition takes the inner
                        // default. One that reads other names runs where the inner
                        // function runs it: `__compose_d<i>` is that default as a
                        // function of the arguments before it.
                        let mut captured_env: Env = Env::new();
                        let inner_value = if backward { &right_val } else { &left_val };
                        let mut defaults: Vec<Option<Expr>> = Vec::with_capacity(params.len());
                        for i in 0..params.len() {
                            let default = match inner_value {
                                Value::Lambda { params, .. } => params.default_of(i),
                                Value::Function { def, .. } => def.params.get(i).and_then(|p| p.default.as_ref()),
                                _ => None,
                            };
                            let Some(default) = default.filter(|d| !super::control::collect_free_vars(d).is_empty()) else {
                                defaults.push(default.cloned());
                                continue;
                            };
                            let (alone, given) = inner_default_alone(inner_value, i, default);
                            let name = format!("__compose_d{i}");
                            defaults.push(Some(Expr::Call {
                                callee: Box::new(Expr::Identifier(name.clone())),
                                args: params[..given]
                                    .iter()
                                    .map(|p| simple_parser::ast::Argument::new(None, Expr::Identifier(p.clone())))
                                    .collect(),
                            }));
                            captured_env.insert(name, alone);
                        }
                        let inner_call = Expr::Call {
                            callee: Box::new(Expr::Identifier(inner.to_string())),
                            args: params
                                .iter()
                                .map(|p| simple_parser::ast::Argument::new(None, Expr::Identifier(p.clone())))
                                .collect(),
                        };
                        let outer_call = Expr::Call {
                            callee: Box::new(Expr::Identifier(outer.to_string())),
                            args: vec![simple_parser::ast::Argument::new(None, inner_call)],
                        };
                        captured_env.insert("__compose_f".to_string(), left_val);
                        captured_env.insert("__compose_g".to_string(), right_val);
                        return Ok(Some(Value::Lambda {
                            params: Arc::new(crate::value::LambdaParams::new(params, defaults)),
                            body: Box::new(outer_call),
                            env: Arc::new(captured_env),
                        }));
                    }
                    // Fall through to the integer shift for non-function operands
                    pre_evaluated = Some((left_val, right_val));
                }
                BinOp::PipeForward => {
                    let _clear = crate::interpreter::push_expected_target_type(None);
                    // Pipe forward: x |> f → f(x), x |> f(a) → f(x, a)
                    // Must intercept BEFORE evaluating right side to prepend left as first arg
                    let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    match right.as_ref() {
                        Expr::Call { callee, args } => {
                            // x |> f(a, b) → f(x, a, b) — prepend left as first arg
                            let callee_val = evaluate_expr(callee, env, functions, classes, enums, impl_methods)?;
                            let mut all_args = vec![left_val];
                            for arg in args {
                                let arg_val = evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?;
                                all_args.push(arg_val);
                            }
                            match callee_val {
                                Value::Function { def, captured_env, .. } => {
                                    let mut env_clone = Env::clone(&captured_env);
                                    return Ok(Some(super::super::exec_function_with_values(
                                        &def,
                                        &all_args,
                                        &mut env_clone,
                                        functions,
                                        classes,
                                        enums,
                                        impl_methods,
                                    )?));
                                }
                                Value::Lambda {
                                    params,
                                    body,
                                    env: lambda_env,
                                } => {
                                    let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&lambda_env);
                                    let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                                        &lambda_env,
                                        &params,
                                        &all_args,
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
                                    return Ok(Some(result));
                                }
                                _ => {
                                    // Try looking up function by name
                                    if let Expr::Identifier(name) = callee.as_ref() {
                                        if let Some(func_def) = crate::interpreter::interpreter_call::caller_bound_function(name, functions) {
                                            crate::interpreter::interpreter_call::gate_private_call(&func_def.name, &func_def)?;
                                            let mut env_clone = env.clone();
                                            return Ok(Some(super::super::exec_function_with_values(
                                                &func_def,
                                                &all_args,
                                                &mut env_clone,
                                                functions,
                                                classes,
                                                enums,
                                                impl_methods,
                                            )?));
                                        }
                                    }
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::TYPE_MISMATCH)
                                        .with_help("pipe forward |> requires a callable on the right side");
                                    return Err(CompileError::semantic_with_context(
                                        "pipe forward: callee is not a function",
                                        ctx,
                                    ));
                                }
                            }
                        }
                        _ => {
                            // x |> f → f(x) — simple case
                            let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                            match right_val {
                                Value::Function { def, captured_env, .. } => {
                                    let mut env_clone = Env::clone(&captured_env);
                                    return Ok(Some(super::super::exec_function_with_values(
                                        &def,
                                        &[left_val],
                                        &mut env_clone,
                                        functions,
                                        classes,
                                        enums,
                                        impl_methods,
                                    )?));
                                }
                                Value::Lambda {
                                    params,
                                    body,
                                    env: lambda_env,
                                } => {
                                    let _closure_origin = crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&lambda_env);
                                    let mut local_env = crate::interpreter::interpreter_helpers::bind_lambda_params(
                                        &lambda_env,
                                        &params,
                                        &[left_val],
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
                                    return Ok(Some(result));
                                }
                                _ => {
                                    // Try looking up function by name from the right expression
                                    if let Expr::Identifier(name) = right.as_ref() {
                                        if let Some(func_def) = crate::interpreter::interpreter_call::caller_bound_function(name, functions) {
                                            crate::interpreter::interpreter_call::gate_private_call(&func_def.name, &func_def)?;
                                            let mut env_clone = env.clone();
                                            return Ok(Some(super::super::exec_function_with_values(
                                                &func_def,
                                                &[left_val],
                                                &mut env_clone,
                                                functions,
                                                classes,
                                                enums,
                                                impl_methods,
                                            )?));
                                        }
                                    }
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::TYPE_MISMATCH)
                                        .with_help("pipe forward operator |> requires a function on the right side");
                                    return Err(CompileError::semantic_with_context(
                                        format!("cannot pipe to non-function: {}", right_val.type_name()),
                                        ctx,
                                    ));
                                }
                            }
                        }
                    }
                }
                _ => {} // Fall through to normal handling
            }

            // `==`, `!=`, `is` and the presence operators take an absent value.
            let needs_present = !matches!(
                op,
                BinOp::Eq | BinOp::NotEq | BinOp::Is | BinOp::In | BinOp::NotIn | BinOp::And | BinOp::Or
            );
            let (mut left_val, mut right_val) = match pre_evaluated {
                Some(values) => values,
                None if !matches!(left.as_ref(), Expr::Float(_)) && !matches!(right.as_ref(), Expr::Float(_)) => {
                    let _g = crate::interpreter::push_expected_target_type(None);
                    let lv = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    if needs_present {
                        crate::interpreter::interpreter_call::stop_absent_accessor(left, &lv, env, functions, classes)?;
                    }
                    let rv = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                    (lv, rv)
                }
                None => {
                    // An untyped float literal beside an `f32` operand takes the
                    // `f32` width, matching HIR literal typing on the JIT/native
                    // lanes (`acc: f32 = acc + 0.05`). An explicit `0.05f64`
                    // stays `Expr::TypedFloat` and still widens to `f64`.
                    let f32_expected = || Some(simple_parser::ast::Type::Simple("f32".to_string()));
                    let expected_f32 = matches!(
                        crate::interpreter::current_expected_target_type(),
                        Some(simple_parser::ast::Type::Simple(ref n)) if n == "f32"
                    );
                    let static_f32 = |e: &Expr| match e {
                        Expr::TypedFloat(_, simple_parser::token::NumericSuffix::F32) => true,
                        Expr::Cast { target_type, .. } => {
                            matches!(target_type, simple_parser::ast::Type::Simple(n) if n == "f32")
                        }
                        Expr::Identifier(name) => {
                            env.is_declared_f32(name) || matches!(env.get(name), Some(Value::Float32(_)))
                        }
                        _ => false,
                    };
                    let left_is_f32 = static_f32(left);
                    let left_val = if matches!(left.as_ref(), Expr::Float(_)) && (expected_f32 || static_f32(right)) {
                        let _g = crate::interpreter::push_expected_target_type(f32_expected());
                        evaluate_expr(left, env, functions, classes, enums, impl_methods)?
                    } else {
                        let _g = crate::interpreter::push_expected_target_type(None);
                        evaluate_expr(left, env, functions, classes, enums, impl_methods)?
                    };
                    let left_now_f32 = left_is_f32 || matches!(left_val, Value::Float32(_));
                    let right_val = if matches!(right.as_ref(), Expr::Float(_)) && (expected_f32 || left_now_f32) {
                        let _g = crate::interpreter::push_expected_target_type(f32_expected());
                        evaluate_expr(right, env, functions, classes, enums, impl_methods)?
                    } else {
                        let _g = crate::interpreter::push_expected_target_type(None);
                        evaluate_expr(right, env, functions, classes, enums, impl_methods)?
                    };
                    (left_val, right_val)
                }
            };
            if needs_present {
                for (operand, value) in [(left, &left_val), (right, &right_val)] {
                    crate::interpreter::interpreter_call::stop_absent_accessor(operand, value, env, functions, classes)?;
                }
            }
            if matches!(op, BinOp::Eq | BinOp::NotEq) {
                if let Some(equal) = crate::interpreter::numeric_array::indexed_integer_equality(
                    (left, &left_val), (right, &right_val), env, functions, classes,
                ) {
                    return Ok(Some(Value::Bool(if *op == BinOp::Eq { equal } else { !equal })));
                }
            }
            // Cross-unit / unit-vs-bare-scalar deny (mirrors the pure-Simple matrix in
            // `compiler/30.types/units/unit_ops.spl`, code SPL-UNIT-002). Only
            // `unit`/numeric-`newtype` record classes take part; ordinary classes and
            // structs are untouched.
            {
                let unit_class_of = |v: &Value| -> Option<String> {
                    let name = match v {
                        Value::Object { class, fields } if fields.len() == 1 && fields.contains_key("value") => {
                            class.as_str()
                        }
                        Value::ClassInstance(inst) => inst.class(),
                        _ => return None,
                    };
                    crate::interpreter_unit::is_record_unit_class(name).then(|| name.to_string())
                };
                let is_scalar = |v: &Value| matches!(v, Value::Int(_) | Value::UInt { .. } | Value::Float(_));
                let cmp = matches!(
                    op,
                    BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq
                );
                let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod);
                let op_sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Mod => "%",
                    BinOp::Eq => "==",
                    BinOp::NotEq => "!=",
                    BinOp::Lt => "<",
                    BinOp::Gt => ">",
                    BinOp::LtEq => "<=",
                    BinOp::GtEq => ">=",
                    _ => "?",
                };
                if arith || cmp {
                    let lu = unit_class_of(&left_val);
                    let ru = unit_class_of(&right_val);
                    let deny = match (&lu, &ru) {
                        (Some(l), Some(r)) if l != r => {
                            Some(format!("`{} {} {}`: distinct units never mix implicitly", l, op_sym, r))
                        }
                        (Some(l), None) if is_scalar(&right_val) && (cmp || matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mod)) => {
                            Some(format!(
                                "`{} {} <scalar>`: no implicit arithmetic between a unit and a raw scalar; convert explicitly",
                                l, op_sym
                            ))
                        }
                        (None, Some(r)) if is_scalar(&left_val) && (cmp || matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mod)) => {
                            Some(format!(
                                "`<scalar> {} {}`: no implicit arithmetic between a unit and a raw scalar; convert explicitly",
                                op_sym, r
                            ))
                        }
                        _ => None,
                    };
                    if let Some(why) = deny {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_OPERATION)
                            .with_help("convert explicitly through `.value`, or construct the intended unit");
                        return Err(CompileError::semantic_with_context(
                            format!("SPL-UNIT-002: {} is not an approved unit operation", why),
                            ctx,
                        ));
                    }
                }
            }


            // Newtype/`unit` shape: a registered unit/newtype record class instance (or struct object) whose
            // only field is `value` (cross-unit mixes were already denied above). Rules:
            //   U (+|-|%) U -> U        U * U, U / U -> the bare scalar
            //   U * n, n * U, U / n -> U      comparisons unwrap through `as_int`.
            let newtype_wrap_class: Option<String>;
            let newtype_as_instance: bool;
            {
                let shape = |v: &Value| -> Option<(String, Value, bool)> {
                    match v {
                        Value::Object { class, fields } if fields.len() == 1 => {
                            fields.get("value").map(|x| (class.clone(), x.clone(), false))
                        }
                        Value::ClassInstance(inst)
                            if crate::interpreter_unit::is_record_unit_class(inst.class()) =>
                        {
                            inst.with_fields(|f| {
                                if f.len() == 1 {
                                    f.get("value").map(|x| (inst.class().to_string(), x.clone(), true))
                                } else {
                                    None
                                }
                            })
                        }
                        _ => None,
                    }
                };
                let is_scalar = |v: &Value| matches!(v, Value::Int(_) | Value::UInt { .. } | Value::Float(_));
                let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod);
                let scale = matches!(op, BinOp::Mul | BinOp::Div);
                match (shape(&left_val), shape(&right_val)) {
                    (Some((lc, lv, li)), Some((rc, rv, _))) if lc == rc && arith => {
                        left_val = lv;
                        right_val = rv;
                        newtype_as_instance = li;
                        newtype_wrap_class = if scale { None } else { Some(lc) };
                    }
                    (Some((lc, lv, li)), None) if scale && is_scalar(&right_val) => {
                        left_val = lv;
                        newtype_as_instance = li;
                        newtype_wrap_class = Some(lc);
                    }
                    (None, Some((rc, rv, ri))) if matches!(op, BinOp::Mul) && is_scalar(&left_val) => {
                        right_val = rv;
                        newtype_as_instance = ri;
                        newtype_wrap_class = Some(rc);
                    }
                    _ => {
                        newtype_as_instance = false;
                        newtype_wrap_class = None;
                    }
                }
            }

            // Check for unit arithmetic type safety
            match (&left_val, &right_val) {
                (
                    Value::Unit {
                        value: lv,
                        suffix: ls,
                        family: lf,
                    },
                    Value::Unit {
                        value: rv,
                        suffix: rs,
                        family: rf,
                    },
                ) => {
                    // Both operands are units - check if operation is allowed
                    let left_family = lf.as_ref().map(|s| s.as_str()).unwrap_or(ls.as_str());
                    let right_family = rf.as_ref().map(|s| s.as_str()).unwrap_or(rs.as_str());

                    match check_unit_binary_op(left_family, right_family, *op) {
                        Ok(result_family) => {
                            // Operation allowed - perform it on inner values
                            let result_val = evaluate_unit_binary_inner(lv, rv, *op)?;
                            // Comparisons yield a plain bool, and U * U / U / U on a
                            // nominal `unit Name: T` yield the underlying scalar
                            // (pure-Simple `unit_op_verdict`), never a unit.
                            if matches!(
                                op,
                                BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq
                            ) || (matches!(op, BinOp::Mul | BinOp::Div)
                                && left_family == right_family
                                && crate::interpreter_unit::is_record_unit_class(left_family))
                            {
                                return Ok(Some(result_val));
                            }
                            // Return unit with result family (or left family if same-family operation).
                            //
                            // The result SUFFIX is the left operand's suffix whenever the
                            // operation stays in the same family (`42_ms + 2_ms` is still
                            // `ms`). Only a derived family — `length / time = velocity`,
                            // where no operand suffix names the result — falls back to the
                            // family name. Using the family name unconditionally made
                            // `(a + b).suffix()` report the family instead of the unit.
                            let result_suffix = match result_family {
                                Some(ref fam) if Some(fam.as_str()) != Some(left_family) => fam.clone(),
                                _ => ls.clone(),
                            };
                            return Ok(Some(Value::Unit {
                                value: Box::new(result_val),
                                suffix: result_suffix,
                                family: result_family.or_else(|| lf.clone()),
                            }));
                        }
                        Err(err) => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_OPERATION)
                                .with_help("check that the operation is valid for the unit types");
                            return Err(CompileError::semantic_with_context(
                                format!("invalid operation: {}", err),
                                ctx,
                            ));
                        }
                    }
                }
                // Scaling needs a numeric scalar: `text * 1_sfx` (the `(expr)_sfx`
                // desugar) used to repeat the text and wrap it as a numeric unit.
                // Bug: paren_expr_unit_suffix_parsed_as_call_2026-11-16.
                (Value::Unit { suffix, .. }, other) | (other, Value::Unit { suffix, .. })
                    if matches!(op, BinOp::Mul | BinOp::Div)
                        && !matches!(
                            other,
                            Value::Int(_) | Value::UInt { .. } | Value::Float(_) | Value::Float32(_)
                        ) =>
                {
                    let ctx = ErrorContext::new().with_code(codes::INVALID_OPERATION).with_help(format!(
                        "for a text-based unit use the literal form \"...\"_{}",
                        suffix
                    ));
                    return Err(CompileError::semantic_with_context(
                        format!(
                            "unit suffix `_{}` needs a numeric value (got {})",
                            suffix,
                            other.type_name()
                        ),
                        ctx,
                    ));
                }
                // Mixed unit/non-unit operations: allow scaling (mul/div)
                (Value::Unit { value, suffix, family }, other) | (other, Value::Unit { value, suffix, family })
                    if matches!(op, BinOp::Mul | BinOp::Div) =>
                {
                    // Scaling: unit * scalar or scalar * unit (or division)
                    let inner_result = evaluate_unit_binary_inner(value, other, *op)?;
                    return Ok(Some(Value::Unit {
                        value: Box::new(inner_result),
                        suffix: suffix.clone(),
                        family: family.clone(),
                    }));
                }
                // Mixed unit/non-unit for non-scaling ops is an error
                (Value::Unit { suffix: ls, .. }, _) => {
                    if !matches!(op, BinOp::Eq | BinOp::NotEq) {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_OPERATION)
                            .with_help(format!(
                                "unit '{}' operations require both operands to be compatible units or scalar values",
                                ls
                            ));
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "invalid operation: cannot apply {:?} between unit '{}' and non-unit value",
                                op, ls
                            ),
                            ctx,
                        ));
                    }
                    // Fall through for equality comparison
                }
                (_, Value::Unit { suffix: rs, .. }) => {
                    if !matches!(op, BinOp::Eq | BinOp::NotEq) {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_OPERATION)
                            .with_help(format!(
                                "unit '{}' operations require both operands to be compatible units or scalar values",
                                rs
                            ));
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "invalid operation: cannot apply {:?} between non-unit value and unit '{}'",
                                op, rs
                            ),
                            ctx,
                        ));
                    }
                    // Fall through for equality comparison
                }
                _ => {} // Neither is a unit - fall through to normal handling
            }

            // Standard binary operation handling (for non-unit operations)
            // Helper to determine if we should use float arithmetic.
            // `use_f32` is true when both sides are f32-kind (neither is f64);
            // `use_float` covers both — true if any side is float-kind.
            // Skip the int fast-path when this is newtype arithmetic: it must
            // fall through to the `result = match op {...}` handling below so
            // the raw Int result gets re-wrapped into the newtype Object (see
            // "Re-wrap newtype" below). Otherwise `a + b` on i64 newtypes
            // returns a bare i64 instead of Object { class, value }.
            if newtype_wrap_class.is_none() {
                if let (Value::Int(left), Value::Int(right)) = (&left_val, &right_val) {
                    if let Some(value) = fast_int_binop(op, *left, *right)? {
                        // A result inside i8 is unchanged by any narrow wrap, so
                        // the static width walk runs only off the hot small-int path.
                        if let Value::Int(r) = value {
                            if !(i8::MIN as i64..=i8::MAX as i64).contains(&r) {
                                if let StaticIntWidth::Narrow(w) =
                                    static_int_width_with_fns(expr, env, Some(functions))
                                {
                                    return Ok(Some(Value::Int(wrap_signed(r, w))));
                                }
                            }
                        }
                        return Ok(Some(value));
                    }
                }
            }

            let f_kind = float_kind(&left_val, &right_val);
            let use_f32 = matches!(f_kind, Some(true));
            let use_float = f_kind.is_some();

            let result = match op {
                BinOp::Add => match (&left_val, &right_val) {
                    (Value::Str(a), Value::Str(b)) => Ok(Value::text(concat_text(a, b))),
                    // Raw-fragment text concat: byte-concatenate and
                    // re-validate, so mid-codepoint slice fragments collapse
                    // back to Str the moment they form valid UTF-8.
                    (a @ (Value::Str(_) | Value::StrBytes(_)), b @ (Value::Str(_) | Value::StrBytes(_))) => {
                        let mut joined = a.text_bytes_view().unwrap_or(&[]).to_vec();
                        joined.extend_from_slice(b.text_bytes_view().unwrap_or(&[]));
                        Ok(Value::text_from_bytes(joined))
                    }
                    (Value::Str(a), b) => {
                        let b = b.to_display_string();
                        Ok(Value::text(concat_text(a, &b)))
                    }
                    (a, Value::Str(b)) => {
                        let a = a.to_display_string();
                        Ok(Value::text(concat_text(&a, b)))
                    }
                    // Array concatenation: [a, b] + [c, d] => [a, b, c, d]
                    (Value::Array(a), Value::Array(b)) => {
                        let mut arc = Arc::clone(a);
                        Arc::make_mut(&mut arc).extend(b.iter().cloned());
                        Ok(Value::Array(arc))
                    }
                    // Packed byte-array concatenation: without these arms
                    // ByteArray fell through to the numeric-coercion fallback
                    // and errored "cannot convert array to int" (bug:
                    // seed_optional_query_comparison_divergence_2026-08-16.md
                    // § Divergence D). The mixed arms cover `var acc: [u8] = []`
                    // — an empty array LITERAL lowers to a generic Array, so
                    // the first `acc + bytes` in a loop mixes representations.
                    (
                        Value::ByteArray(a) | Value::FrozenByteArray(a),
                        Value::ByteArray(b) | Value::FrozenByteArray(b),
                    ) => {
                        let mut joined = a.as_ref().clone();
                        joined.extend_from_slice(b);
                        Ok(Value::ByteArray(Arc::new(joined)))
                    }
                    (Value::Array(a), Value::ByteArray(b) | Value::FrozenByteArray(b)) => {
                        if a.iter().all(|v| matches!(v.as_int(), Ok(0..=255))) {
                            let mut joined: Vec<u8> = a.iter().map(|v| v.as_int().unwrap_or(0) as u8).collect();
                            joined.extend_from_slice(b);
                            Ok(Value::ByteArray(Arc::new(joined)))
                        } else {
                            let mut joined = a.to_vec();
                            joined.extend(Value::byte_array_values(b));
                            Ok(Value::array(joined))
                        }
                    }
                    (Value::ByteArray(a) | Value::FrozenByteArray(a), Value::Array(b)) => {
                        if b.iter().all(|v| matches!(v.as_int(), Ok(0..=255))) {
                            let mut joined = a.as_ref().clone();
                            joined.extend(b.iter().map(|v| v.as_int().unwrap_or(0) as u8));
                            Ok(Value::ByteArray(Arc::new(joined)))
                        } else {
                            let mut joined = Value::byte_array_values(a);
                            joined.extend(b.iter().cloned());
                            Ok(Value::array(joined))
                        }
                    }
                    _ if use_f32 => Ok(Value::Float32(as_f32(&left_val)? + as_f32(&right_val)?)),
                    _ if use_float => Ok(Value::Float(left_val.as_float()? + right_val.as_float()?)),
                    _ => {
                        if let Some(result) = try_object_binop_method(
                            "add_scalar",
                            &left_val,
                            &right_val,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            result
                        } else if let Some(result) = try_object_binop_method(
                            "__add__",
                            &left_val,
                            &right_val,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            result
                        } else if let Some(width) = uint_arith_wrap_width(left, &left_val, right, &right_val) {
                            // Unsigned wrap: u32/u16/u8/u64 + ... applies modulo-2^width.
                            let lhs = left_val.as_int()? as u64;
                            let rhs = right_val.as_int()? as u64;
                            Ok(wrap_uint(lhs.wrapping_add(rhs), width))
                        } else {
                            Ok(Value::Int(left_val.as_int()?.wrapping_add(right_val.as_int()?)))
                        }
                    }
                },
                BinOp::Sub => {
                    if use_f32 {
                        Ok(Value::Float32(as_f32(&left_val)? - as_f32(&right_val)?))
                    } else if use_float {
                        Ok(Value::Float(left_val.as_float()? - right_val.as_float()?))
                    } else if let Some(result) = try_object_binop_method(
                        "sub_scalar",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result
                    } else if let Some(result) = try_object_binop_method(
                        "__sub__",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result
                    } else if let Some(width) = uint_arith_wrap_width(left, &left_val, right, &right_val) {
                        // Unsigned wrap: 0u32 - 1u32 yields 0xFFFFFFFF, not -1.
                        let lhs = left_val.as_int()? as u64;
                        let rhs = right_val.as_int()? as u64;
                        Ok(wrap_uint(lhs.wrapping_sub(rhs), width))
                    } else {
                        Ok(Value::Int(left_val.as_int()?.wrapping_sub(right_val.as_int()?)))
                    }
                }
                BinOp::Mul => {
                    // String repetition: "a" * 3 -> "aaa" or 3 * "a" -> "aaa"
                    match (&left_val, &right_val) {
                        (Value::Str(s), Value::Int(n)) => {
                            if *n <= 0 {
                                Ok(Value::text(String::new()))
                            } else {
                                Ok(Value::text(s.repeat(*n as usize)))
                            }
                        }
                        (Value::Int(n), Value::Str(s)) => {
                            if *n <= 0 {
                                Ok(Value::text(String::new()))
                            } else {
                                Ok(Value::text(s.repeat(*n as usize)))
                            }
                        }
                        _ if use_f32 => Ok(Value::Float32(as_f32(&left_val)? * as_f32(&right_val)?)),
                        _ if use_float => Ok(Value::Float(left_val.as_float()? * right_val.as_float()?)),
                        _ => {
                            if let Some(result) = try_object_binop_method(
                                "mul_scalar",
                                &left_val,
                                &right_val,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            ) {
                                result
                            } else if let Some(result) = try_object_binop_method(
                                "__mul__",
                                &left_val,
                                &right_val,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            ) {
                                result
                            } else if let Some(width) = uint_arith_wrap_width(left, &left_val, right, &right_val) {
                                let lhs = left_val.as_int()? as u64;
                                let rhs = right_val.as_int()? as u64;
                                Ok(wrap_uint(lhs.wrapping_mul(rhs), width))
                            } else {
                                Ok(Value::Int(left_val.as_int()?.wrapping_mul(right_val.as_int()?)))
                            }
                        }
                    }
                }
                BinOp::Div => {
                    if use_f32 {
                        // IEEE 754: float division by zero is NOT an error —
                        // it yields NaN (0.0/0.0) or signed infinity
                        // (nonzero/0.0). Only integer division by zero raises.
                        Ok(Value::Float32(as_f32(&left_val)? / as_f32(&right_val)?))
                    } else if use_float {
                        // IEEE 754: float division by zero is NOT an error —
                        // it yields NaN (0.0/0.0) or signed infinity
                        // (nonzero/0.0). Only integer division by zero raises.
                        Ok(Value::Float(left_val.as_float()? / right_val.as_float()?))
                    } else if let Some(result) = try_object_binop_method(
                        "div_scalar",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result
                    } else if let Some(result) = try_object_binop_method(
                        "__div__",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result
                    } else {
                        let r = right_val.as_int()?;
                        if r == 0 {
                            // E3001 - Division By Zero
                            let ctx = ErrorContext::new()
                                .with_code(codes::DIVISION_BY_ZERO)
                                .with_help("cannot divide by zero")
                                .with_note("check that the divisor is not zero before division");
                            Err(CompileError::semantic_with_context("division by zero".to_string(), ctx))
                        } else {
                            // Unsigned operands divide as u64: `u64::MAX / 2` must not be `-1 / 2 == 0`.
                            Ok(match uint_arith_wrap_width(left, &left_val, right, &right_val) {
                                Some(width) => wrap_uint((left_val.as_int()? as u64) / (r as u64), width),
                                None => Value::Int(left_val.as_int()?.wrapping_div(r)),
                            })
                        }
                    }
                }
                BinOp::Mod => {
                    if use_f32 {
                        // IEEE 754: float remainder by zero yields NaN (not an
                        // error), matching float division and the JIT/self-hosted
                        // compiler. Only integer modulo by zero raises.
                        Ok(Value::Float32(as_f32(&left_val)? % as_f32(&right_val)?))
                    } else if use_float {
                        // IEEE 754: float remainder by zero yields NaN (not an
                        // error), matching float division and the JIT/self-hosted
                        // compiler. Only integer modulo by zero raises.
                        Ok(Value::Float(left_val.as_float()? % right_val.as_float()?))
                    } else if let Some(result) = try_object_binop_method(
                        "__mod__",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result
                    } else {
                        let r = right_val.as_int()?;
                        if r == 0 {
                            // E3001 - Division By Zero (includes modulo)
                            let ctx = ErrorContext::new()
                                .with_code(codes::DIVISION_BY_ZERO)
                                .with_help("cannot perform modulo by zero")
                                .with_note("check that the divisor is not zero before modulo operation");
                            Err(CompileError::semantic_with_context("modulo by zero".to_string(), ctx))
                        } else {
                            Ok(match uint_arith_wrap_width(left, &left_val, right, &right_val) {
                                Some(width) => wrap_uint((left_val.as_int()? as u64) % (r as u64), width),
                                None => Value::Int(left_val.as_int()?.wrapping_rem(r)),
                            })
                        }
                    }
                }
                BinOp::Eq => {
                    // `nil` literal (Value::Nil) and `Option::None` are distinct
                    // runtime representations of the same "absent" concept. Bridge
                    // them so `opt == nil` works whether `opt` is a bare nil or a
                    // function-returned Option::None. Checked before __eq__ so a
                    // user enum's operator overload can't shadow nil semantics.
                    if let Some(eq) = uint64_literal_word_eq(left, &left_val, right, &right_val) {
                        Ok(Value::Bool(eq))
                    } else if left_val.is_nil_like() || right_val.is_nil_like() {
                        Ok(Value::Bool(left_val.is_nil_like() && right_val.is_nil_like()))
                    } else if let Some(result) = unwrap_option_some_pair(&left_val, &right_val).and_then(|(l, r)| {
                        try_object_binop_method("__eq__", l, r, env, functions, classes, enums, impl_methods)
                    }) {
                        result
                    } else if let Some(result) = try_object_binop_method(
                        "__eq__",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result
                    } else {
                        // A nullable `T?` also splits into bare-payload vs
                        // `Option::Some(payload)`; bridge it the same way the
                        // nil/`Option::None` check above bridges absence.
                        // Unwrapping only here (not before `__eq__`) keeps a
                        // user enum's operator overload seeing the enum itself.
                        Ok(Value::Bool(left_val.nullable_eq(&right_val)))
                    }
                }
                BinOp::NotEq => {
                    // See BinOp::Eq above: nil literal and Option::None compare equal.
                    if let Some(eq) = uint64_literal_word_eq(left, &left_val, right, &right_val) {
                        Ok(Value::Bool(!eq))
                    } else if left_val.is_nil_like() || right_val.is_nil_like() {
                        Ok(Value::Bool(!(left_val.is_nil_like() && right_val.is_nil_like())))
                    } else if let Some(result) = unwrap_option_some_pair(&left_val, &right_val).and_then(|(l, r)| {
                        try_object_binop_method("__ne__", l, r, env, functions, classes, enums, impl_methods)
                            .or_else(|| {
                                try_object_binop_method("__eq__", l, r, env, functions, classes, enums, impl_methods)
                                    .map(|res| res.map(|v| Value::Bool(!v.truthy())))
                            })
                    }) {
                        result
                    } else if let Some(result) = try_object_binop_method(
                        "__ne__",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result
                    } else if let Some(result) = try_object_binop_method(
                        "__eq__",
                        &left_val,
                        &right_val,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ) {
                        result.map(|v| Value::Bool(!v.truthy()))
                    } else {
                        // See BinOp::Eq above: also bridge Some(payload) vs payload.
                        Ok(Value::Bool(!left_val.nullable_eq(&right_val)))
                    }
                }
                // NOTE: `unsigned_ordering` (defined below) must be consulted
                // FIRST in every ordering arm — see its doc comment.
                BinOp::Lt => match (&left_val, &right_val) {
                    _ if unsigned_ordering(&left_val, &right_val).is_some() => Ok(Value::Bool(
                        unsigned_ordering(&left_val, &right_val).unwrap() == std::cmp::Ordering::Less,
                    )),
                    (Value::Str(a), Value::Str(b)) => Ok(Value::Bool(a < b)),
                    (a @ (Value::Str(_) | Value::StrBytes(_)), b @ (Value::Str(_) | Value::StrBytes(_))) => Ok(
                        Value::Bool(a.text_bytes_view().unwrap_or(&[]) < b.text_bytes_view().unwrap_or(&[])),
                    ),
                    (Value::Str(_), Value::Int(n)) | (Value::Int(n), Value::Str(_)) => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::TYPE_MISMATCH)
                            .with_help(format!("cannot compare string with integer {n} — use .ord() to get the character code, or compare with a string literal instead"));
                        Err(CompileError::semantic_with_context(
                            "type mismatch: comparing string with integer".to_string(),
                            ctx,
                        ))
                    }
                    _ if use_float => Ok(Value::Bool(left_val.as_float()? < right_val.as_float()?)),
                    _ => {
                        if let Some(ordering) = integer_ordering(&left_val, &right_val) {
                            Ok(Value::Bool(ordering.is_lt()))
                        } else if let Some(result) = try_object_binop_method(
                            "__lt__",
                            &left_val,
                            &right_val,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            result
                        } else {
                            Ok(Value::Bool(left_val.as_int()? < right_val.as_int()?))
                        }
                    }
                },
                BinOp::Gt => match (&left_val, &right_val) {
                    _ if unsigned_ordering(&left_val, &right_val).is_some() => Ok(Value::Bool(
                        unsigned_ordering(&left_val, &right_val).unwrap() == std::cmp::Ordering::Greater,
                    )),
                    (Value::Str(a), Value::Str(b)) => Ok(Value::Bool(a > b)),
                    (a @ (Value::Str(_) | Value::StrBytes(_)), b @ (Value::Str(_) | Value::StrBytes(_))) => Ok(
                        Value::Bool(a.text_bytes_view().unwrap_or(&[]) > b.text_bytes_view().unwrap_or(&[])),
                    ),
                    (Value::Str(_), Value::Int(n)) | (Value::Int(n), Value::Str(_)) => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::TYPE_MISMATCH)
                            .with_help(format!("cannot compare string with integer {n} — use .ord() to get the character code, or compare with a string literal instead"));
                        Err(CompileError::semantic_with_context(
                            "type mismatch: comparing string with integer".to_string(),
                            ctx,
                        ))
                    }
                    _ if use_float => Ok(Value::Bool(left_val.as_float()? > right_val.as_float()?)),
                    _ => {
                        if let Some(ordering) = integer_ordering(&left_val, &right_val) {
                            Ok(Value::Bool(ordering.is_gt()))
                        } else if let Some(result) = try_object_binop_method(
                            "__gt__",
                            &left_val,
                            &right_val,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            result
                        } else {
                            Ok(Value::Bool(left_val.as_int()? > right_val.as_int()?))
                        }
                    }
                },
                BinOp::LtEq => match (&left_val, &right_val) {
                    _ if unsigned_ordering(&left_val, &right_val).is_some() => Ok(Value::Bool(
                        unsigned_ordering(&left_val, &right_val).unwrap() != std::cmp::Ordering::Greater,
                    )),
                    (Value::Str(a), Value::Str(b)) => Ok(Value::Bool(a <= b)),
                    (a @ (Value::Str(_) | Value::StrBytes(_)), b @ (Value::Str(_) | Value::StrBytes(_))) => Ok(
                        Value::Bool(a.text_bytes_view().unwrap_or(&[]) <= b.text_bytes_view().unwrap_or(&[])),
                    ),
                    (Value::Str(_), Value::Int(n)) | (Value::Int(n), Value::Str(_)) => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::TYPE_MISMATCH)
                            .with_help(format!("cannot compare string with integer {n} — use .ord() to get the character code, or compare with a string literal instead"));
                        Err(CompileError::semantic_with_context(
                            "type mismatch: comparing string with integer".to_string(),
                            ctx,
                        ))
                    }
                    _ if use_float => Ok(Value::Bool(left_val.as_float()? <= right_val.as_float()?)),
                    _ => {
                        if let Some(ordering) = integer_ordering(&left_val, &right_val) {
                            Ok(Value::Bool(ordering.is_lt() || ordering.is_eq()))
                        } else if let Some(result) = try_object_binop_method(
                            "__le__",
                            &left_val,
                            &right_val,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            result
                        } else {
                            Ok(Value::Bool(left_val.as_int()? <= right_val.as_int()?))
                        }
                    }
                },
                BinOp::GtEq => match (&left_val, &right_val) {
                    _ if unsigned_ordering(&left_val, &right_val).is_some() => Ok(Value::Bool(
                        unsigned_ordering(&left_val, &right_val).unwrap() != std::cmp::Ordering::Less,
                    )),
                    (Value::Str(a), Value::Str(b)) => Ok(Value::Bool(a >= b)),
                    (a @ (Value::Str(_) | Value::StrBytes(_)), b @ (Value::Str(_) | Value::StrBytes(_))) => Ok(
                        Value::Bool(a.text_bytes_view().unwrap_or(&[]) >= b.text_bytes_view().unwrap_or(&[])),
                    ),
                    (Value::Str(_), Value::Int(n)) | (Value::Int(n), Value::Str(_)) => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::TYPE_MISMATCH)
                            .with_help(format!("cannot compare string with integer {n} — use .ord() to get the character code, or compare with a string literal instead"));
                        Err(CompileError::semantic_with_context(
                            "type mismatch: comparing string with integer".to_string(),
                            ctx,
                        ))
                    }
                    _ if use_float => Ok(Value::Bool(left_val.as_float()? >= right_val.as_float()?)),
                    _ => {
                        if let Some(ordering) = integer_ordering(&left_val, &right_val) {
                            Ok(Value::Bool(ordering.is_gt() || ordering.is_eq()))
                        } else if let Some(result) = try_object_binop_method(
                            "__ge__",
                            &left_val,
                            &right_val,
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        ) {
                            result
                        } else {
                            Ok(Value::Bool(left_val.as_int()? >= right_val.as_int()?))
                        }
                    }
                },
                BinOp::Is => {
                    // `x is nil` mirrors `x == nil`: bridge nil literal / Option::None.
                    if left_val.is_nil_like() || right_val.is_nil_like() {
                        Ok(Value::Bool(left_val.is_nil_like() && right_val.is_nil_like()))
                    } else if let Value::EnumVariantConstructor {
                        enum_name: ref re,
                        variant_name: ref rv,
                    } = right_val
                    {
                        // `x is EnumName.Variant` where the variant carries a payload:
                        // the RHS evaluates to EnumVariantConstructor (not a Value::Enum),
                        // so structural equality would always be false.  Check only the
                        // discriminant (enum_name + variant name), ignoring payload — this
                        // matches `match` semantics.
                        Ok(Value::Bool(matches!(
                            &left_val,
                            Value::Enum { enum_name: le, variant: lv, .. }
                                if le == re && lv == rv
                        )))
                    } else {
                        Ok(Value::Bool(left_val == right_val))
                    }
                }
                BinOp::And | BinOp::AndSuspend => {
                    let left_result = left_val.truthy();
                    let right_result = right_val.truthy();
                    let combined = left_result && right_result;

                    Ok(Value::Bool(combined))
                }
                BinOp::Or | BinOp::OrSuspend => {
                    let left_result = left_val.truthy();
                    let right_result = right_val.truthy();
                    let combined = left_result || right_result;

                    Ok(Value::Bool(combined))
                }
                BinOp::Pow => {
                    if use_f32 {
                        Ok(Value::Float32(as_f32(&left_val)?.powf(as_f32(&right_val)?)))
                    } else if use_float {
                        Ok(Value::Float(left_val.as_float()?.powf(right_val.as_float()?)))
                    } else {
                        let base = left_val.as_int()?;
                        let exp = right_val.as_int()?;
                        // `as_int` shows a u64 of 2^63 or more as a negative number.
                        if exp < 0 && !matches!(right_val, Value::UInt { .. }) {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_OPERATION)
                                .with_help("use float exponentiation for negative exponents");
                            Err(CompileError::semantic_with_context(
                                "invalid operation: negative exponent not supported for integers",
                                ctx,
                            ))
                        } else if let Some(width) = uint_arith_wrap_width(left, &left_val, right, &right_val) {
                            Ok(wrap_uint(crate::semantics::wrapping_int_pow(base, exp as u64) as u64, width))
                        } else {
                            Ok(Value::Int(crate::semantics::wrapping_int_pow(base, exp as u64)))
                        }
                    }
                }
                BinOp::BitAnd => {
                    if let Some(width) = uint_arith_wrap_width(left, &left_val, right, &right_val) {
                        let lhs = left_val.as_int()? as u64;
                        let rhs = right_val.as_int()? as u64;
                        Ok(wrap_uint(lhs & rhs, width))
                    } else {
                        Ok(Value::Int(left_val.as_int()? & right_val.as_int()?))
                    }
                }
                BinOp::BitOr => {
                    if let Some(width) = uint_arith_wrap_width(left, &left_val, right, &right_val) {
                        let lhs = left_val.as_int()? as u64;
                        let rhs = right_val.as_int()? as u64;
                        Ok(wrap_uint(lhs | rhs, width))
                    } else {
                        Ok(Value::Int(left_val.as_int()? | right_val.as_int()?))
                    }
                }
                BinOp::BitXor => {
                    if let Some(width) = uint_arith_wrap_width(left, &left_val, right, &right_val) {
                        let lhs = left_val.as_int()? as u64;
                        let rhs = right_val.as_int()? as u64;
                        Ok(wrap_uint(lhs ^ rhs, width))
                    } else {
                        Ok(Value::Int(left_val.as_int()? ^ right_val.as_int()?))
                    }
                }
                BinOp::ShiftLeft => {
                    // Shift width is always derived from LHS (the value being shifted).
                    // u8/u16 widen to signed `i64` (matching HIR, the seed JIT, and
                    // the self-hosted compiler) so `-(b << 8)`, `(b << 8) - 40000`,
                    // `(b << 1) / 2 - 200`, and `~((b << 8) | c)` stay signed i64,
                    // while `uint_arith_wrap_width` prevents `(b << 1) + 255u8` from
                    // re-narrowing to u8.
                    if let Value::UInt { value: lv, width } = &left_val {
                        let rhs = right_val.as_int()? as u64;
                        if *width < 32 {
                            Ok(Value::Int(lv.wrapping_shl(rhs as u32) as i64))
                        } else {
                            Ok(wrap_uint(lv.wrapping_shl(rhs as u32), *width))
                        }
                    } else {
                        Ok(Value::Int(left_val.as_int()?.wrapping_shl(right_val.as_int()? as u32)))
                    }
                }
                BinOp::ShiftRight => {
                    // For unsigned LHS, perform a logical (zero-fill) shift to preserve
                    // unsigned semantics — `0x80000000u32 >> 31u32` should be `1`, not
                    // `-1` from signed sign-extension.
                    if let Value::UInt { value: lv, width } = &left_val {
                        let rhs = right_val.as_int()? as u64;
                        Ok(wrap_uint(lv.wrapping_shr(rhs as u32), *width))
                    } else {
                        Ok(Value::Int(left_val.as_int()? >> right_val.as_int()?))
                    }
                }
                BinOp::In | BinOp::NotIn => {
                    // Membership test: check if left is in right (array, tuple, dict, or string)
                    let negate = matches!(op, BinOp::NotIn);
                    let result = match right_val {
                        Value::Array(arr) => {
                            let found = if !arr.is_empty() && matches!(left_val, Value::Int(_) | Value::UInt { .. }) {
                                use crate::interpreter::numeric_array::{float_integer_eq, static_kind, NumericKind};
                                let typed_lookup = static_kind(right, env, functions, classes)
                                    .and_then(|kind| kind.float_element())
                                    .is_some()
                                    && static_kind(left, env, functions, classes) == Some(NumericKind::INTEGER);
                                if typed_lookup {
                                    arr.iter().any(|item| float_integer_eq(item, &left_val) == Some(true))
                                } else {
                                    arr.contains(&left_val)
                                }
                            } else {
                                arr.contains(&left_val)
                            };
                            Ok(Value::Bool(found ^ negate))
                        }
                        Value::Tuple(tup) | Value::LabeledTuple { values: tup, .. } => {
                            Ok(Value::Bool(tup.contains(&left_val) ^ negate))
                        }
                        Value::Dict(dict) => {
                            let key = left_val.to_key_string();
                            Ok(Value::Bool(crate::interpreter::module_dict_contains(&dict, &key) ^ negate))
                        }
                        Value::Str(s) => {
                            let needle = left_val.to_key_string();
                            Ok(Value::Bool(s.contains(&needle) ^ negate))
                        }
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::TYPE_MISMATCH)
                                .with_help("'in' operator requires array, tuple, dict, or string");
                            Err(CompileError::semantic_with_context(
                                format!(
                                    "'in' operator requires array, tuple, dict, or string; got {}",
                                    right_val.type_name()
                                ),
                                ctx,
                            ))
                        }
                    };
                    result
                }
                BinOp::MatMul => {
                    // Matrix multiplication (@) - Simple Math #1930-#1939
                    match (&left_val, &right_val) {
                        // Scalar @ Scalar - backward compatibility
                        (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a * b)),
                        (Value::Float(a), Value::Float(b)) => Ok(Value::Float(a * b)),
                        (Value::Int(a), Value::Float(b)) => Ok(Value::Float(*a as f64 * b)),
                        (Value::Float(a), Value::Int(b)) => Ok(Value::Float(a * *b as f64)),
                        // f32 scalar arms — preserve Float32 precision; mixed Float32/Float64 widens to Float64.
                        (Value::Float32(a), Value::Float32(b)) => Ok(Value::Float32(a * b)),
                        (Value::Int(a), Value::Float32(b)) => Ok(Value::Float32(*a as f32 * b)),
                        (Value::Float32(a), Value::Int(b)) => Ok(Value::Float32(a * *b as f32)),
                        (Value::Float(a), Value::Float32(b)) => Ok(Value::Float(a * (*b as f64))),
                        (Value::Float32(a), Value::Float(b)) => Ok(Value::Float((*a as f64) * b)),

                        // Array @ Array - proper matrix multiplication
                        (Value::Array(a), Value::Array(b)) => {
                            if a.is_empty() || b.is_empty() {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::INVALID_OPERATION)
                                    .with_help("matrix multiplication requires non-empty arrays");
                                return Err(CompileError::semantic_with_context(
                                    "matrix multiplication requires non-empty arrays",
                                    ctx,
                                ));
                            }

                            let is_a_2d = is_2d_array(a);
                            let is_b_2d = is_2d_array(b);

                            match (is_a_2d, is_b_2d) {
                                (false, false) => matmul_dot_product_1d(a, b),
                                (true, true) => matmul_matrix_multiply_2d(a, b),
                                (true, false) => matmul_matrix_vector(a, b),
                                (false, true) => matmul_vector_matrix(a, b),
                            }
                        }

                        _ => {
                            if let Some(result) = try_object_binop_method(
                                "__matmul__",
                                &left_val,
                                &right_val,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            ) {
                                result
                            } else {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::TYPE_MISMATCH)
                                    .with_help("matrix multiplication requires arrays or scalars");
                                Err(CompileError::semantic_with_context(
                                    format!(
                                        "@ operator requires numeric or array types, got {} @ {}",
                                        left_val.type_name(),
                                        right_val.type_name()
                                    ),
                                    ctx,
                                ))
                            }
                        }
                    }
                }
                BinOp::PipeForward => {
                    // Handled in early-return block above (before evaluating both sides)
                    unreachable!("PipeForward should be handled before evaluating both sides")
                }
                BinOp::Parallel => {
                    // Parallel execution: f // g
                    // For now, execute sequentially (true parallelism requires async runtime)
                    // Returns array of results from concurrent execution
                    match (&left_val, &right_val) {
                        (Value::Function { .. }, Value::Function { .. }) => {
                            // Execute both functions (sequentially for now)
                            // TODO: Integrate with async runtime for true parallelism
                            let mut results = Vec::new();

                            // Execute left function
                            if let Value::Function { def, captured_env, .. } = left_val {
                                let mut captured_env_clone = Env::clone(&captured_env);
                                let left_result = super::super::exec_function_with_values(
                                    &def,
                                    &[],
                                    &mut captured_env_clone,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                )?;
                                results.push(left_result);
                            }

                            // Execute right function
                            if let Value::Function { def, captured_env, .. } = right_val {
                                let mut captured_env_clone = Env::clone(&captured_env);
                                let right_result = super::super::exec_function_with_values(
                                    &def,
                                    &[],
                                    &mut captured_env_clone,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                )?;
                                results.push(right_result);
                            }

                            Ok(Value::array(results))
                        }
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::TYPE_MISMATCH)
                                .with_help("// operator requires function operands for parallel execution");
                            Err(CompileError::semantic_with_context(
                                format!(
                                    "// operator requires functions, got {} // {}",
                                    left_val.type_name(),
                                    right_val.type_name()
                                ),
                                ctx,
                            ))
                        }
                    }
                }
                BinOp::Compose => {
                    // Compose (>>): handled in early-return block above for function operands.
                    // If we reach here, operands are non-function integers — fall through like ShiftRight.
                    Ok(Value::Int(left_val.as_int()? >> right_val.as_int()?))
                }
                BinOp::LayerConnect => {
                    // LayerConnect (~>): l1 ~> l2 connects neural network layers
                    // Requires ML runtime support
                    let ctx = ErrorContext::new()
                        .with_code(codes::INVALID_OPERATION)
                        .with_help("~> (layer connect) requires ML runtime support");
                    Err(CompileError::semantic_with_context(
                        "~> (layer connect) operator not yet supported in interpreter".to_string(),
                        ctx,
                    ))
                }
            };

            let mut final_value = result?;
            // Re-wrap newtype: turn raw Int/Float result back into Object { class, value }.
            if let Some(wrap_class) = newtype_wrap_class {
                if matches!(final_value, Value::Int(_) | Value::UInt { .. } | Value::Float(_)) {
                    let mut field_map: std::collections::HashMap<String, Value> =
                        std::collections::HashMap::with_capacity(1);
                    field_map.insert("value".to_string(), final_value);
                    final_value = if newtype_as_instance {
                        Value::ClassInstance(std::sync::Arc::new(crate::value::ClassInstance::new(
                            wrap_class, field_map,
                        )))
                    } else {
                        Value::Object {
                            class: wrap_class,
                            fields: std::sync::Arc::new(field_map),
                        }
                    };
                }
            }
            Ok(Some(final_value))
        }
        Expr::Unary { op, operand } => {
            // E1053 - Cannot Borrow Immutable (check before evaluating operand)
            if matches!(op, UnaryOp::RefMut) {
                if let Some(var_name) = get_identifier_name(operand) {
                    if is_variable_immutable(var_name) {
                        let ctx = ErrorContext::new()
                            .with_code(codes::CANNOT_BORROW_IMMUTABLE)
                            .with_help("cannot take a mutable borrow of an immutable variable")
                            .with_note("consider declaring the variable as mutable with `let mut` or `var`");
                        return Err(CompileError::semantic_with_context(
                            format!("cannot borrow `{}` as mutable because it is immutable", var_name),
                            ctx,
                        ));
                    }
                }
            }

            // `&mut a[f()]` names one element: resolve it once and keep it, so
            // the call's write-back reaches that element without running f again.
            if matches!(op, UnaryOp::RefMut) && crate::interpreter::place::place_has_index(operand) {
                use crate::interpreter::place::{place_slot_ref, resolve_place, Projection};
                if let Some(place) = resolve_place(operand, env, functions, classes, enums, impl_methods)? {
                    let slot = place_slot_ref(env, &place).cloned();
                    let current = match (slot, place.projections.last(), operand.as_ref()) {
                        (Some(value), _, _) => Some(value),
                        // A packed array's scalar elements have no slot to borrow.
                        (None, Some(Projection::Index(Value::Int(index))), Expr::Index { receiver, .. }) => {
                            let frozen = Expr::Index {
                                receiver: receiver.clone(),
                                index: Box::new(Expr::Integer(*index)),
                            };
                            Some(evaluate_expr(&frozen, env, functions, classes, enums, impl_methods)?)
                        }
                        _ => None,
                    };
                    if let Some(current) = current {
                        return Ok(Some(Value::BorrowMut(BorrowMutValue::at_place(current, place))));
                    }
                }
            }

            let val = if matches!(op, UnaryOp::Neg) {
                evaluate_expr(operand, env, functions, classes, enums, impl_methods)?
            } else {
                let _clear = crate::interpreter::push_expected_target_type(None);
                evaluate_expr(operand, env, functions, classes, enums, impl_methods)?
            };
            if matches!(op, UnaryOp::Neg | UnaryOp::BitNot) {
                crate::interpreter::interpreter_call::stop_absent_accessor(operand, &val, env, functions, classes)?;
            }

            // Check for unit type safety
            if let Value::Unit { value, suffix, family } = &val {
                match op {
                    UnaryOp::Neg => {
                        // Check if negation is allowed for this unit family
                        let unit_family = family.as_ref().map(|s| s.as_str()).unwrap_or(suffix.as_str());
                        match check_unit_unary_op(unit_family, *op) {
                            Ok(_result_family) => {
                                // Negation allowed - perform it on inner value
                                let inner_result = evaluate_unit_unary_inner(value, *op)?;
                                return Ok(Some(Value::Unit {
                                    value: Box::new(inner_result),
                                    suffix: suffix.clone(),
                                    family: family.clone(),
                                }));
                            }
                            Err(err) => {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::INVALID_OPERATION)
                                    .with_help("check that this unary operation is supported for this unit type");
                                return Err(CompileError::semantic_with_context(
                                    format!("invalid operation: {}", err),
                                    ctx,
                                ));
                            }
                        }
                    }
                    UnaryOp::Not | UnaryOp::BitNot => {
                        // E1041 - Invalid Unary Op
                        let op_name = match op {
                            UnaryOp::Not => "!",
                            UnaryOp::BitNot => "~",
                            _ => "operator",
                        };
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_UNARY_OP)
                            .with_help(format!("operator `{}` cannot be applied to unit values", op_name));

                        return Err(CompileError::semantic_with_context(
                            format!("cannot apply operator `{}` to type `Unit<{}>`", op_name, suffix),
                            ctx,
                        ));
                    }
                    UnaryOp::Ref => {
                        return Ok(Some(Value::Borrow(BorrowValue::new(val))));
                    }
                    UnaryOp::RefMut => {
                        return Ok(Some(Value::BorrowMut(BorrowMutValue::new(val))));
                    }
                    UnaryOp::Deref => {
                        // E1054 - Invalid Dereference
                        if !is_pointer_type(&val) && !operand_is_borrow_param(operand, env) {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_DEREFERENCE)
                                .with_help("dereference operator (*) can only be applied to pointer types")
                                .with_note("pointer types include: unique, shared, weak, handle, borrow references");
                            return Err(CompileError::semantic_with_context(
                                format!("cannot dereference value of type `{}`", val.type_name()),
                                ctx,
                            ));
                        }
                        return Ok(Some(val.deref_pointer()));
                    }
                    UnaryOp::ChannelRecv => {
                        // E1041 - Invalid Unary Op
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_UNARY_OP)
                            .with_help("channel receive operator cannot be applied to unit values");

                        return Err(CompileError::semantic_with_context(
                            format!("cannot apply operator `<-` to type `Unit<{}>`", suffix),
                            ctx,
                        ));
                    }
                    UnaryOp::Move => {
                        // Move is a semantic marker for ownership transfer
                        // For unit types, just return the value unchanged
                        return Ok(Some(val));
                    }
                }
            }

            // E1054 - Invalid Dereference (check for non-unit types)
            if matches!(op, UnaryOp::Deref) && !is_pointer_type(&val) && !operand_is_borrow_param(operand, env) {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_DEREFERENCE)
                    .with_help("dereference operator (*) can only be applied to pointer types")
                    .with_note("pointer types include: unique, shared, weak, handle, borrow references");
                return Err(CompileError::semantic_with_context(
                    format!("cannot dereference value of type `{}`", val.type_name()),
                    ctx,
                ));
            }

            let result = match op {
                UnaryOp::Neg => {
                    // Preserve float type for negation (Float32 stays f32)
                    if let Value::Float32(f) = val {
                        Value::Float32(-f)
                    } else if matches!(val, Value::Float(_)) {
                        Value::Float(-val.as_float()?)
                    } else if let Some(result) =
                        try_dunder_unaryop("__neg__", &val, env, functions, classes, enums, impl_methods)
                    {
                        result?
                    } else if let Value::UInt { value, width } = &val {
                        // Unsigned negation: 0u32.wrapping_sub(x) wraps modulo-2^width.
                        Value::UInt {
                            value: match *width {
                                8 => (0u8.wrapping_sub(*value as u8)) as u64,
                                16 => (0u16.wrapping_sub(*value as u16)) as u64,
                                32 => (0u32.wrapping_sub(*value as u32)) as u64,
                                64 => 0u64.wrapping_sub(*value),
                                _ => 0u64.wrapping_sub(*value),
                            },
                            width: *width,
                        }
                    } else {
                        // Wrapping negation, consistent with the rest of i64
                        // arithmetic (which wraps: max+1 → i64::MIN, a+a → -2).
                        // Only i64::MIN differs: wrapping_neg(MIN) == MIN, which
                        // makes the literal `-9223372036854775808` (i64::MIN,
                        // whose magnitude 2^63 overflows i64) evaluate correctly
                        // instead of raising "integer negation overflow".
                        let int_value = val.as_int()?;
                        let negated = int_value.wrapping_neg();
                        Value::Int(match static_int_width_with_fns(operand, env, Some(functions)) {
                            StaticIntWidth::Narrow(width) => wrap_signed(negated, width),
                            _ => negated,
                        })
                    }
                }
                UnaryOp::Not => Value::Bool(!is_condition_present(operand, &val)),
                UnaryOp::BitNot => match &val {
                    Value::UInt { value, width } => Value::UInt {
                        value: match *width {
                            8 => (!(*value as u8)) as u64,
                            16 => (!(*value as u16)) as u64,
                            32 => (!(*value as u32)) as u64,
                            64 => !*value,
                            _ => !*value,
                        },
                        width: *width,
                    },
                    _ => {
                        let inverted = !val.as_int()?;
                        Value::Int(match static_int_width_with_fns(operand, env, Some(functions)) {
                            StaticIntWidth::Narrow(width) => wrap_signed(inverted, width),
                            _ => inverted,
                        })
                    }
                },
                UnaryOp::Ref => Value::Borrow(BorrowValue::new(val)),
                UnaryOp::RefMut => Value::BorrowMut(BorrowMutValue::new(val)),
                UnaryOp::Deref => val.deref_pointer(),
                UnaryOp::ChannelRecv => {
                    // Channel receive: block until value is available
                    match val {
                        Value::Channel(channel) => channel.recv().map_err(|e| {
                            // E1203 - Channel Closed
                            let ctx = ErrorContext::new()
                                .with_code(codes::CHANNEL_CLOSED)
                                .with_help("check that the channel sender has not been dropped")
                                .with_note(format!("channel error: {}", e));
                            CompileError::semantic_with_context("channel closed or disconnected".to_string(), ctx)
                        })?,
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_OPERATION)
                                .with_help("channel receive operator (<-) can only be used on channel values");
                            return Err(CompileError::semantic_with_context(
                                format!(
                                    "invalid operation: cannot receive from non-channel value of type `{}`",
                                    val.type_name()
                                ),
                                ctx,
                            ));
                        }
                    }
                }
                UnaryOp::Move => {
                    // Move is a semantic marker for ownership transfer
                    // Just return the value unchanged - ownership tracking is compile-time only
                    val
                }
            };
            Ok(Some(result))
        }
        Expr::Cast {
            expr: inner,
            target_type,
        } => {
            let val = evaluate_expr(inner, env, functions, classes, enums, impl_methods)?;
            Ok(Some(cast_value(val, target_type, enums)?))
        }
        _ => Ok(None),
    }
}

//==============================================================================
// Matrix Multiplication Helper Functions (Simple Math #1930-#1939)
//==============================================================================

/// Compute dot product of two 1D arrays
fn matmul_dot_product_1d(a: &[Value], b: &[Value]) -> Result<Value, CompileError> {
    if a.len() != b.len() {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_OPERATION)
            .with_help(format!(
                "dot product requires equal length arrays: {} != {}",
                a.len(),
                b.len()
            ));
        return Err(CompileError::semantic_with_context(
            format!("dimension mismatch for dot product: {} != {}", a.len(), b.len()),
            ctx,
        ));
    }

    let mut sum = Value::Int(0);
    let mut is_float = false;
    let mut is_f32 = false;

    for (ai, bi) in a.iter().zip(b.iter()) {
        // Check precision mode: Float64 wins over Float32 (matches scalar Add/Sub/Mul).
        if matches!(ai, Value::Float(_)) || matches!(bi, Value::Float(_)) {
            is_float = true;
        }
        if matches!(ai, Value::Float32(_)) || matches!(bi, Value::Float32(_)) {
            is_f32 = true;
        }

        let prod = match (ai, bi) {
            (Value::Int(x), Value::Int(y)) => Value::Int(x * y),
            (Value::Float(x), Value::Float(y)) => Value::Float(x * y),
            (Value::Int(x), Value::Float(y)) => Value::Float(*x as f64 * y),
            (Value::Float(x), Value::Int(y)) => Value::Float(x * *y as f64),
            // f32 arms — preserve precision; widen to f64 when mixed with Float.
            (Value::Float32(x), Value::Float32(y)) => Value::Float32(x * y),
            (Value::Int(x), Value::Float32(y)) => Value::Float32(*x as f32 * y),
            (Value::Float32(x), Value::Int(y)) => Value::Float32(x * *y as f32),
            (Value::Float(x), Value::Float32(y)) => Value::Float(x * (*y as f64)),
            (Value::Float32(x), Value::Float(y)) => Value::Float((*x as f64) * y),
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("dot product requires numeric array elements");
                return Err(CompileError::semantic_with_context(
                    format!("cannot multiply {} and {}", ai.type_name(), bi.type_name()),
                    ctx,
                ));
            }
        };

        sum = match (sum, prod) {
            (Value::Int(s), Value::Int(p)) => Value::Int(s + p),
            (Value::Float(s), Value::Float(p)) => Value::Float(s + p),
            (Value::Int(s), Value::Float(p)) => Value::Float(s as f64 + p),
            (Value::Float(s), Value::Int(p)) => Value::Float(s + p as f64),
            // f32 sum arms.
            (Value::Float32(s), Value::Float32(p)) => Value::Float32(s + p),
            (Value::Int(s), Value::Float32(p)) => Value::Float32(s as f32 + p),
            (Value::Float32(s), Value::Int(p)) => Value::Float32(s + p as f32),
            // Mixed Float32/Float — widen to Float64.
            (Value::Float(s), Value::Float32(p)) => Value::Float(s + p as f64),
            (Value::Float32(s), Value::Float(p)) => Value::Float(s as f64 + p),
            _ => unreachable!(),
        };
    }

    // Convert to float if needed. Float64 wins over Float32 in mixed mode.
    if is_float {
        if matches!(sum, Value::Int(_)) {
            sum = Value::Float(sum.as_int()? as f64);
        } else if let Value::Float32(f) = sum {
            sum = Value::Float(f as f64);
        }
    } else if is_f32 && matches!(sum, Value::Int(_)) {
        sum = Value::Float32(sum.as_int()? as f32);
    }

    Ok(sum)
}

/// Multiply two 2D matrices
fn matmul_matrix_multiply_2d(a: &[Value], b: &[Value]) -> Result<Value, CompileError> {
    // Extract dimensions
    let m = a.len();
    let n = match &a[0] {
        Value::Array(row) => row.len(),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("matrix multiplication requires 2D arrays (array of arrays)");
            return Err(CompileError::semantic_with_context(
                "first operand is not a 2D matrix",
                ctx,
            ));
        }
    };

    let p = b.len();
    let q = match &b[0] {
        Value::Array(row) => row.len(),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("matrix multiplication requires 2D arrays (array of arrays)");
            return Err(CompileError::semantic_with_context(
                "second operand is not a 2D matrix",
                ctx,
            ));
        }
    };

    if n != p {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_OPERATION)
            .with_help("inner dimensions must match: A(m,n) @ B(n,q) = C(m,q)");
        return Err(CompileError::semantic_with_context(
            format!("incompatible matrix dimensions: ({}, {}) @ ({}, {})", m, n, p, q),
            ctx,
        ));
    }

    let mut result = Vec::with_capacity(m);
    for a_item in a.iter().take(m) {
        let a_row = match a_item {
            Value::Array(row) => row,
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("matrix must have uniform rows");
                return Err(CompileError::semantic_with_context("matrix row is not an array", ctx));
            }
        };
        let mut row = Vec::with_capacity(q);

        for j in 0..q {
            let mut sum = Value::Int(0);
            let mut is_float = false;
            let mut is_f32 = false;

            for k in 0..n {
                let a_ik = &a_row[k];
                let b_row = match &b[k] {
                    Value::Array(row) => row,
                    _ => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::TYPE_MISMATCH)
                            .with_help("matrix must have uniform rows");
                        return Err(CompileError::semantic_with_context("matrix row is not an array", ctx));
                    }
                };
                let b_kj = &b_row[j];

                // Check precision mode: Float64 wins over Float32.
                if matches!(a_ik, Value::Float(_)) || matches!(b_kj, Value::Float(_)) {
                    is_float = true;
                }
                if matches!(a_ik, Value::Float32(_)) || matches!(b_kj, Value::Float32(_)) {
                    is_f32 = true;
                }

                let prod = match (a_ik, b_kj) {
                    (Value::Int(x), Value::Int(y)) => Value::Int(x * y),
                    (Value::Float(x), Value::Float(y)) => Value::Float(x * y),
                    (Value::Int(x), Value::Float(y)) => Value::Float(*x as f64 * y),
                    (Value::Float(x), Value::Int(y)) => Value::Float(x * *y as f64),
                    // f32 arms.
                    (Value::Float32(x), Value::Float32(y)) => Value::Float32(x * y),
                    (Value::Int(x), Value::Float32(y)) => Value::Float32(*x as f32 * y),
                    (Value::Float32(x), Value::Int(y)) => Value::Float32(x * *y as f32),
                    (Value::Float(x), Value::Float32(y)) => Value::Float(x * (*y as f64)),
                    (Value::Float32(x), Value::Float(y)) => Value::Float((*x as f64) * y),
                    _ => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::TYPE_MISMATCH)
                            .with_help("matrix multiplication requires numeric elements");
                        return Err(CompileError::semantic_with_context(
                            format!("cannot multiply {} and {}", a_ik.type_name(), b_kj.type_name()),
                            ctx,
                        ));
                    }
                };

                sum = match (sum, prod) {
                    (Value::Int(s), Value::Int(p)) => Value::Int(s + p),
                    (Value::Float(s), Value::Float(p)) => Value::Float(s + p),
                    (Value::Int(s), Value::Float(p)) => Value::Float(s as f64 + p),
                    (Value::Float(s), Value::Int(p)) => Value::Float(s + p as f64),
                    // f32 sum arms.
                    (Value::Float32(s), Value::Float32(p)) => Value::Float32(s + p),
                    (Value::Int(s), Value::Float32(p)) => Value::Float32(s as f32 + p),
                    (Value::Float32(s), Value::Int(p)) => Value::Float32(s + p as f32),
                    // Mixed Float32/Float — widen to Float64.
                    (Value::Float(s), Value::Float32(p)) => Value::Float(s + p as f64),
                    (Value::Float32(s), Value::Float(p)) => Value::Float(s as f64 + p),
                    _ => unreachable!(),
                };
            }

            // Convert to float if needed. Float64 wins over Float32 in mixed mode.
            if is_float {
                if matches!(sum, Value::Int(_)) {
                    sum = Value::Float(sum.as_int()? as f64);
                } else if let Value::Float32(f) = sum {
                    sum = Value::Float(f as f64);
                }
            } else if is_f32 && matches!(sum, Value::Int(_)) {
                sum = Value::Float32(sum.as_int()? as f32);
            }

            row.push(sum);
        }
        result.push(Value::array(row));
    }

    Ok(Value::array(result))
}

/// Multiply 2D matrix by 1D vector
fn matmul_matrix_vector(a: &[Value], b: &[Value]) -> Result<Value, CompileError> {
    let m = a.len();
    let n = match &a[0] {
        Value::Array(row) => row.len(),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("matrix-vector multiplication requires 2D matrix");
            return Err(CompileError::semantic_with_context(
                "first operand is not a 2D matrix",
                ctx,
            ));
        }
    };

    if n != b.len() {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_OPERATION)
            .with_help(format!("matrix columns ({}) must match vector length ({})", n, b.len()));
        return Err(CompileError::semantic_with_context(
            format!("incompatible dimensions: ({}, {}) @ {}", m, n, b.len()),
            ctx,
        ));
    }

    let mut result = Vec::with_capacity(m);
    for a_item in a.iter().take(m) {
        let a_row = match a_item {
            Value::Array(row) => row,
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("matrix must have uniform rows");
                return Err(CompileError::semantic_with_context("matrix row is not an array", ctx));
            }
        };
        let mut sum = Value::Int(0);
        let mut is_float = false;
        let mut is_f32 = false;

        for k in 0..n {
            let a_ik = &a_row[k];
            let b_k = &b[k];

            if matches!(a_ik, Value::Float(_)) || matches!(b_k, Value::Float(_)) {
                is_float = true;
            }
            if matches!(a_ik, Value::Float32(_)) || matches!(b_k, Value::Float32(_)) {
                is_f32 = true;
            }

            let prod = match (a_ik, b_k) {
                (Value::Int(x), Value::Int(y)) => Value::Int(x * y),
                (Value::Float(x), Value::Float(y)) => Value::Float(x * y),
                (Value::Int(x), Value::Float(y)) => Value::Float(*x as f64 * y),
                (Value::Float(x), Value::Int(y)) => Value::Float(x * *y as f64),
                // f32 arms.
                (Value::Float32(x), Value::Float32(y)) => Value::Float32(x * y),
                (Value::Int(x), Value::Float32(y)) => Value::Float32(*x as f32 * y),
                (Value::Float32(x), Value::Int(y)) => Value::Float32(x * *y as f32),
                (Value::Float(x), Value::Float32(y)) => Value::Float(x * (*y as f64)),
                (Value::Float32(x), Value::Float(y)) => Value::Float((*x as f64) * y),
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("matrix-vector multiplication requires numeric elements");
                    return Err(CompileError::semantic_with_context(
                        format!("cannot multiply {} and {}", a_ik.type_name(), b_k.type_name()),
                        ctx,
                    ));
                }
            };

            sum = match (sum, prod) {
                (Value::Int(s), Value::Int(p)) => Value::Int(s + p),
                (Value::Float(s), Value::Float(p)) => Value::Float(s + p),
                (Value::Int(s), Value::Float(p)) => Value::Float(s as f64 + p),
                (Value::Float(s), Value::Int(p)) => Value::Float(s + p as f64),
                // f32 sum arms.
                (Value::Float32(s), Value::Float32(p)) => Value::Float32(s + p),
                (Value::Int(s), Value::Float32(p)) => Value::Float32(s as f32 + p),
                (Value::Float32(s), Value::Int(p)) => Value::Float32(s + p as f32),
                // Mixed Float32/Float — widen to Float64.
                (Value::Float(s), Value::Float32(p)) => Value::Float(s + p as f64),
                (Value::Float32(s), Value::Float(p)) => Value::Float(s as f64 + p),
                _ => unreachable!(),
            };
        }

        if is_float {
            if matches!(sum, Value::Int(_)) {
                sum = Value::Float(sum.as_int()? as f64);
            } else if let Value::Float32(f) = sum {
                sum = Value::Float(f as f64);
            }
        } else if is_f32 && matches!(sum, Value::Int(_)) {
            sum = Value::Float32(sum.as_int()? as f32);
        }

        result.push(sum);
    }

    Ok(Value::array(result))
}

/// Multiply 1D vector by 2D matrix
fn matmul_vector_matrix(a: &[Value], b: &[Value]) -> Result<Value, CompileError> {
    let m = a.len();
    let p = b.len();
    let q = match &b[0] {
        Value::Array(row) => row.len(),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("vector-matrix multiplication requires 2D matrix");
            return Err(CompileError::semantic_with_context(
                "second operand is not a 2D matrix",
                ctx,
            ));
        }
    };

    if m != p {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_OPERATION)
            .with_help(format!("vector length ({}) must match matrix rows ({})", m, p));
        return Err(CompileError::semantic_with_context(
            format!("incompatible dimensions: {} @ ({}, {})", m, p, q),
            ctx,
        ));
    }

    let mut result = Vec::with_capacity(q);
    for j in 0..q {
        let mut sum = Value::Int(0);
        let mut is_float = false;
        let mut is_f32 = false;

        for k in 0..m {
            let a_k = &a[k];
            let b_row = match &b[k] {
                Value::Array(row) => row,
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("matrix must have uniform rows");
                    return Err(CompileError::semantic_with_context("matrix row is not an array", ctx));
                }
            };
            let b_kj = &b_row[j];

            if matches!(a_k, Value::Float(_)) || matches!(b_kj, Value::Float(_)) {
                is_float = true;
            }
            if matches!(a_k, Value::Float32(_)) || matches!(b_kj, Value::Float32(_)) {
                is_f32 = true;
            }

            let prod = match (a_k, b_kj) {
                (Value::Int(x), Value::Int(y)) => Value::Int(x * y),
                (Value::Float(x), Value::Float(y)) => Value::Float(x * y),
                (Value::Int(x), Value::Float(y)) => Value::Float(*x as f64 * y),
                (Value::Float(x), Value::Int(y)) => Value::Float(x * *y as f64),
                // f32 arms.
                (Value::Float32(x), Value::Float32(y)) => Value::Float32(x * y),
                (Value::Int(x), Value::Float32(y)) => Value::Float32(*x as f32 * y),
                (Value::Float32(x), Value::Int(y)) => Value::Float32(x * *y as f32),
                (Value::Float(x), Value::Float32(y)) => Value::Float(x * (*y as f64)),
                (Value::Float32(x), Value::Float(y)) => Value::Float((*x as f64) * y),
                _ => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::TYPE_MISMATCH)
                        .with_help("vector-matrix multiplication requires numeric elements");
                    return Err(CompileError::semantic_with_context(
                        format!("cannot multiply {} and {}", a_k.type_name(), b_kj.type_name()),
                        ctx,
                    ));
                }
            };

            sum = match (sum, prod) {
                (Value::Int(s), Value::Int(p)) => Value::Int(s + p),
                (Value::Float(s), Value::Float(p)) => Value::Float(s + p),
                (Value::Int(s), Value::Float(p)) => Value::Float(s as f64 + p),
                (Value::Float(s), Value::Int(p)) => Value::Float(s + p as f64),
                // f32 sum arms.
                (Value::Float32(s), Value::Float32(p)) => Value::Float32(s + p),
                (Value::Int(s), Value::Float32(p)) => Value::Float32(s as f32 + p),
                (Value::Float32(s), Value::Int(p)) => Value::Float32(s + p as f32),
                // Mixed Float32/Float — widen to Float64.
                (Value::Float(s), Value::Float32(p)) => Value::Float(s + p as f64),
                (Value::Float32(s), Value::Float(p)) => Value::Float(s as f64 + p),
                _ => unreachable!(),
            };
        }

        if is_float {
            if matches!(sum, Value::Int(_)) {
                sum = Value::Float(sum.as_int()? as f64);
            } else if let Value::Float32(f) = sum {
                sum = Value::Float(f as f64);
            }
        } else if is_f32 && matches!(sum, Value::Int(_)) {
            sum = Value::Float32(sum.as_int()? as f32);
        }

        result.push(sum);
    }

    Ok(Value::array(result))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fast_value(op: BinOp, left: i64, right: i64) -> Value {
        fast_int_binop(&op, left, right)
            .expect("fast int operation should not fail")
            .expect("operator should be handled by fast int path")
    }

    #[test]
    fn fast_int_binop_handles_hot_arithmetic_and_bit_ops() {
        assert_eq!(fast_value(BinOp::Add, 7, 5), Value::Int(12));
        assert_eq!(fast_value(BinOp::Sub, 7, 5), Value::Int(2));
        assert_eq!(fast_value(BinOp::Mul, 7, 5), Value::Int(35));
        assert_eq!(fast_value(BinOp::MatMul, 7, 5), Value::Int(35));
        assert_eq!(fast_value(BinOp::Div, 35, 5), Value::Int(7));
        assert_eq!(fast_value(BinOp::Mod, 37, 5), Value::Int(2));
        assert_eq!(fast_value(BinOp::BitAnd, 0b1100, 0b1010), Value::Int(0b1000));
        assert_eq!(fast_value(BinOp::BitOr, 0b1100, 0b1010), Value::Int(0b1110));
        assert_eq!(fast_value(BinOp::BitXor, 0b1100, 0b1010), Value::Int(0b0110));
        assert_eq!(fast_value(BinOp::ShiftLeft, 3, 4), Value::Int(48));
        assert_eq!(fast_value(BinOp::ShiftRight, 48, 4), Value::Int(3));
    }

    #[test]
    fn fast_int_binop_handles_hot_comparisons() {
        assert_eq!(fast_value(BinOp::Lt, 4, 9), Value::Bool(true));
        assert_eq!(fast_value(BinOp::Gt, 4, 9), Value::Bool(false));
        assert_eq!(fast_value(BinOp::LtEq, 4, 4), Value::Bool(true));
        assert_eq!(fast_value(BinOp::GtEq, 4, 5), Value::Bool(false));
        assert_eq!(fast_value(BinOp::Eq, 7, 7), Value::Bool(true));
        assert_eq!(fast_value(BinOp::Is, 7, 8), Value::Bool(false));
        assert_eq!(fast_value(BinOp::NotEq, 7, 8), Value::Bool(true));
    }

    #[test]
    fn integer_ordering_preserves_u64_high_bit_domain() {
        let below = Value::UInt {
            value: (1u64 << 63) - 1,
            width: 64,
        };
        let edge = Value::UInt {
            value: 1u64 << 63,
            width: 64,
        };
        let above = Value::UInt {
            value: (1u64 << 63) + 1,
            width: 64,
        };
        let max = Value::UInt {
            value: u64::MAX,
            width: 64,
        };
        let zero = Value::UInt { value: 0, width: 64 };

        assert_eq!(integer_ordering(&below, &zero), Some(Ordering::Greater));
        assert_eq!(integer_ordering(&edge, &zero), Some(Ordering::Greater));
        assert_eq!(integer_ordering(&above, &edge), Some(Ordering::Greater));
        assert_eq!(integer_ordering(&max, &above), Some(Ordering::Greater));
    }

    #[test]
    fn integer_ordering_handles_mixed_signed_boundaries() {
        let max = Value::UInt {
            value: u64::MAX,
            width: 64,
        };
        assert_eq!(integer_ordering(&max, &Value::Int(i64::MAX)), Some(Ordering::Greater));
        assert_eq!(integer_ordering(&Value::Int(-1), &max), Some(Ordering::Less));
        assert_eq!(
            integer_ordering(&Value::Int(7), &Value::UInt { value: 7, width: 64 },),
            Some(Ordering::Equal)
        );
    }

    #[test]
    fn fast_int_binop_preserves_error_paths() {
        assert!(fast_int_binop(&BinOp::Div, 1, 0).is_err());
        assert!(fast_int_binop(&BinOp::Mod, 1, 0).is_err());
        assert!(fast_int_binop(&BinOp::Pow, 2, -1).is_err());
        assert_eq!(fast_value(BinOp::Pow, 2, 10), Value::Int(1024));
    }

    #[test]
    fn fast_int_binop_wraps_integer_overflow_in_debug_builds() {
        assert_eq!(fast_value(BinOp::Add, i64::MAX, 1), Value::Int(i64::MIN));
        assert_eq!(fast_value(BinOp::Sub, i64::MIN, 1), Value::Int(i64::MAX));
        assert_eq!(fast_value(BinOp::Mul, i64::MAX, 2), Value::Int(-2));
        assert_eq!(fast_value(BinOp::MatMul, i64::MAX, 2), Value::Int(-2));
        assert_eq!(fast_value(BinOp::Div, i64::MIN, -1), Value::Int(i64::MIN));
        assert_eq!(fast_value(BinOp::Mod, i64::MIN, -1), Value::Int(0));
        assert_eq!(fast_value(BinOp::Pow, i64::MAX, 2), Value::Int(1));
        assert_eq!(fast_value(BinOp::ShiftLeft, 1, 65), Value::Int(2));
    }

    #[test]
    fn fast_int_binop_declines_non_integer_special_forms() {
        assert!(matches!(fast_int_binop(&BinOp::In, 1, 2), Ok(None)));
        assert!(matches!(fast_int_binop(&BinOp::NotIn, 1, 2), Ok(None)));
    }
}

// Lane C10 regression coverage: `and`/`or`/`not` must trust `.?`'s own
// presence decision instead of re-testing the unwrapped payload's
// truthiness. See doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md
// ("Known follow-up") and N2's `is_condition_present` (interpreter_control.rs).
#[cfg(test)]
mod is_condition_present_tests {
    use super::*;

    fn exists_check_cond() -> Expr {
        Expr::ExistsCheck(Box::new(Expr::Identifier("x".to_string())))
    }

    #[test]
    fn trusts_exists_check_presence_for_falsy_payload() {
        // Some(0)/Some(false) -- `.?` already decided "present"; must not
        // be re-tested via generic truthy() on the falsy payload. (Note:
        // Some("") is a different case -- ExistsCheck's own empty-string
        // rule already collapses it to Nil before this helper ever sees
        // it; see interpreter/expr.rs's ExistsCheck arm.)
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
        // A plain (non-`.?`) operand keeps ordinary truthiness semantics.
        let cond = Expr::Integer(0);
        assert!(!is_condition_present(&cond, &Value::Int(0)));
        assert!(is_condition_present(&cond, &Value::Int(1)));
    }

    // --- declared narrow signed width on arithmetic ---
    // Bug: doc/08_tracking/bug/seed_i32_overflow_interp_vs_jit_divergence_2026-11-05.md
    // `m + 1` with `m: i32` is typed i32 by the pure-Simple compiler (the
    // literal adopts the typed operand), so native code wraps at 32 bits on
    // BOTH edges. The interpreter promoted to i64 instead.

    fn run_main(src: &str) -> i32 {
        let module = simple_parser::Parser::new(src).parse().expect("parse");
        crate::interpreter::evaluate_module(&module.items).expect("evaluate")
    }

    #[test]
    fn i32_declared_arithmetic_wraps_on_both_edges() {
        let src = "\
fn probe() -> i64:
    var r = 0
    val m: i32 = 2147483647
    if m + 1 == -2147483648:
        r = r + 1
    val k: i32 = -2147483648
    if k - 1 == 2147483647:
        r = r + 2
    val n = m + 1
    if n == -2147483648:
        r = r + 4
    if n - 1 == 2147483647:
        r = r + 8
    var c: i32 = 2147483647
    c += 1
    if c == -2147483648:
        r = r + 16
    val b: i8 = 127
    if b + 1 == -128:
        r = r + 32
    if (m as i32) * 2 == -2:
        r = r + 64
    r
main = probe()
";
        assert_eq!(run_main(src), 127);
    }

    #[test]
    fn i32_param_arithmetic_wraps() {
        let src = "fn inc(x: i32) -> i64:\n    x + 1\nfn probe() -> i64:\n    if inc(2147483647) == -2147483648:\n        return 1\n    0\nmain = probe()\n";
        assert_eq!(run_main(src), 1);
    }

    #[test]
    fn untyped_and_i64_arithmetic_still_promotes() {
        let src = "\
fn probe() -> i64:
    var r = 0
    val big = 2147483647
    if big + 1 == 2147483648:
        r = r + 1
    val w: i64 = 2147483647
    if w + 1 == 2147483648:
        r = r + 2
    val m: i32 = 2147483647
    if (m as i64) + 1 == 2147483648:
        r = r + 4
    r
main = probe()
";
        assert_eq!(run_main(src), 7);
    }

    #[test]
    fn u64_high_bit_range_and_mixed_i64_equality_are_unsigned() {
        let src = "\
fn probe() -> i64:
    var r = 0
    val a: u64 = 18446744073709551615u64
    val b: u64 = 10u64
    if min(a, b) == 10u64 and max(a, b) == a:
        r = r + 1
    var from_top = 0
    for i in a..3u64:
        from_top = from_top + 1
    if from_top == 0:
        r = r + 2
    var to_top = 0
    for i in (a - 2u64)..a:
        to_top = to_top + 1
    if to_top == 2:
        r = r + 4
    var inc_top = 0
    for i in (a - 2u64)..=a:
        inc_top = inc_top + 1
    if inc_top == 3:
        r = r + 8
    val n: i64 = 0 - 1
    if not (n == a) and (n != a):
        r = r + 16
    if not (-1 == a) and (-1 != a):
        r = r + 32
    if a == 0xFFFF_FFFF_FFFF_FFFF:
        r = r + 64
    var lit_top = 0
    for i in 18446744073709551615u64..3u64:
        lit_top = lit_top + 1
    if lit_top == 0:
        r = r + 128
    r
main = probe()
";
        assert_eq!(run_main(src), 255);
    }

    #[test]
    fn u8_into_i64_list_and_narrow_array_fill_span_coerce_elements() {
        let src = "\
struct BoxI64:
    xs: [i64]
class HolderI64:
    xs: [i64]
fn probe() -> i64:
    var r = 0
    var xs: [i64] = []
    xs.push(200u8)
    if xs[0] + 100 == 300:
        r = r + 1
    var ys: [i64] = [1]
    ys.insert(0, 200u8)
    if ys[0] + 100 == 300:
        r = r + 2
    var zs: [i64] = [1]
    zs[0] = 200u8
    if zs[0] + 100 == 300:
        r = r + 4
    var fs: [i64] = [1]
    fs.fill_span(0, 1, 200u8)
    if fs[0] + 100 == 300:
        r = r + 8
    var bx = BoxI64(xs: [1])
    bx.xs.push(200u8)
    bx.xs.fill_span(0, 1, 200u8)
    if bx.xs[0] + 100 == 300 and bx.xs[1] + 100 == 300:
        r = r + 16
    var h = HolderI64(xs: [1])
    h.xs.push(200u8)
    h.xs.fill_span(0, 1, 200u8)
    if h.xs[0] + 100 == 300 and h.xs[1] + 100 == 300:
        r = r + 32
    var bytes: [u8] = [1, 2]
    val n: i64 = 300
    bytes.fill_span(0, 1, n)
    if (bytes[0] as i64) == 44:
        r = r + 64
    r
main = probe()
";
        assert_eq!(run_main(src), 127);
    }

    #[test]
    fn widened_u8_and_u16_shifts_produce_signed_i64_and_do_not_renarrow() {
        let src = "\
fn probe() -> i64:
    var r = 0
    val b: u8 = 129
    val c: u8 = 1
    if (b << 8) - 40000 == -6976 and \"{((b << 8) - 40000)}\" == \"-6976\":
        r = r + 1
    if -(b << 8) == -33024 and \"{-(b << 8)}\" == \"-33024\":
        r = r + 2
    if (b << 1) / 2 - 200 == -71 and \"{(b << 1) / 2 - 200}\" == \"-71\":
        r = r + 4
    if ~(b << 8) == -33025 and \"{~(b << 8)}\" == \"-33025\":
        r = r + 8
    if ~((b << 8) | c) == -33026 and \"{~((b << 8) | c)}\" == \"-33026\":
        r = r + 16
    val small: u8 = 1
    if (small << 1) + 255u8 == 257:
        r = r + 32
    val saved = small << 1
    if saved + 255u8 == 257:
        r = r + 64
    if ~((small << 1) | c) == -4 and \"{~((small << 1) | c)}\" == \"-4\":
        r = r + 128
    val w: u16 = 300
    if (w << 8) - 100000 == -23200 and -(w << 8) == -76800:
        r = r + 256
    val w1: u16 = 1
    if (w1 << 1) + 65535u16 == 65537:
        r = r + 512
    # Regression guard: fitting literals with narrow unsigned still wrap.
    val x: u8 = 200u8
    val thirty: u8 = 30u8
    if x + 100 == 44 and x * 2 == 144 and (0 + thirty) * 10 == 44 and (thirty + 0) * 10 == 44:
        r = r + 1024
    # Regression guard: u32 << n stays unsigned 32-bit.
    val u: u32 = 1u32
    if \"{-(u << 31)}\" == \"2147483648\":
        r = r + 2048
    r
main = probe()
";
        assert_eq!(run_main(src), 4095);
    }
}
