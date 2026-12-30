use simple_parser::ast::Type;

use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::core_types::Enums;
use crate::interpreter::interpreter_state::BLOCK_SCOPED_ENUMS;
use crate::semantics::{
    bool_cast, cast_bool_to_numeric, cast_float_to_numeric, cast_int_to_numeric, cast_uint_to_numeric, string_cast,
    CastNumericResult, NumericType,
};
use crate::value::Value;

// Value casting functions for interpreter_expr module
// Uses unified cast rules from crate::semantics::cast_rules

/// Cast a value to a target type
pub(super) fn cast_value(val: Value, target_type: &Type, enums: &Enums) -> Result<Value, CompileError> {
    let resolved_type = crate::interpreter::resolve_generic_type_in_scope(target_type);
    let target_type = &resolved_type;
    match target_type {
        Type::Simple(type_name) => cast_to_simple_type(val, type_name, enums),
        Type::Generic { name, .. } => cast_to_simple_type(val, name, enums),
        Type::Optional(inner) => {
            // Optional values follow the interpreter's bare-payload convention:
            // `None` is `Value::Nil`, a present optional is its bare payload (see
            // interpreter_method::try_bare_some_option_method and the
            // `Value::Nil => ...` Option arm). Wrapping a present value in
            // `Value::Enum{Option, Some}` here broke `unwrap_or`/`is_some`/... on
            // typed optionals (`i32?`), which never reached those handlers.
            if matches!(val, Value::Nil) {
                Ok(Value::Nil)
            } else {
                cast_value(val, inner, enums)
            }
        }
        Type::Array { element, size: None } => cast_to_dynamic_array(val, element),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("supported cast targets: simple types (bool, str, i64, f64, etc.) and optional types");
            Err(CompileError::semantic_with_context(
                format!("type mismatch: unsupported cast target type: {:?}", target_type),
                ctx,
            ))
        }
    }
}

/// Runtime array type assertion used by heterogeneous SFFI descriptors.
///
/// A checked signing descriptor stores a packed byte array in an `[Any]` slot.
/// Extracting that slot as `[u8]` is an identity assertion, not a conversion or
/// copy. Keep packed storage intact so the lift adds no per-byte work.
fn cast_to_dynamic_array(val: Value, element: &Type) -> Result<Value, CompileError> {
    match (element, val) {
        (Type::Simple(name), value @ (Value::ByteArray(_) | Value::FrozenByteArray(_))) if name == "u8" => Ok(value),
        (_, value @ (Value::Array(_) | Value::FrozenArray(_))) => Ok(value),
        (_, value) => {
            let actual = value.type_name();
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("array casts require an existing array value with compatible packed storage");
            Err(CompileError::semantic_with_context(
                format!("type mismatch: cannot cast {actual} to array"),
                ctx,
            ))
        }
    }
}

/// Cast a value to a simple (named) type
fn cast_to_simple_type(val: Value, type_name: &str, enums: &Enums) -> Result<Value, CompileError> {
    // Check for numeric types first (handles i8-i64, u8-u64, f32, f64)
    if let Some(numeric_type) = NumericType::from_name(type_name) {
        return cast_to_numeric(val, numeric_type, enums);
    }

    match type_name {
        // Boolean
        "bool" => cast_to_bool(val),
        // String (Simple uses "text", Rust uses "str"/"String")
        "str" | "String" | "text" => cast_to_string(val),
        // Char (i64 code point to single-char string)
        "char" => cast_to_char(val),
        // For other types, check if it's already that type
        other => {
            // Type assertion - check if value is already that type
            let actual_type = val.type_name();
            if actual_type == other {
                Ok(val)
            } else if let Some(suffix) = crate::interpreter_unit::standalone_unit_suffix(other) {
                // `raw as Unit` for a standalone `unit Name: T as sfx`.
                crate::interpreter_unit::construct_standalone_unit(other, &suffix, val).map_err(|msg| {
                    CompileError::semantic_with_context(msg, ErrorContext::new().with_code(codes::TYPE_MISMATCH))
                })
            } else {
                let ctx = ErrorContext::new().with_code(codes::TYPE_MISMATCH).with_help(format!(
                    "cannot convert {} to {} through type assertion",
                    actual_type, other
                ));
                Err(CompileError::semantic_with_context(
                    format!("type mismatch: cannot cast {} to {}", actual_type, other),
                    ctx,
                ))
            }
        }
    }
}

/// Map a CastNumericResult into the right Value variant, preserving u8/u16/u32/u64 width
/// so subsequent arithmetic in ops.rs can apply modulo wrap semantics.
fn finalize_numeric_cast(result: CastNumericResult, target: NumericType) -> Value {
    match result {
        CastNumericResult::Int(v) => match target {
            NumericType::U8 => Value::UInt {
                value: (v as u8) as u64,
                width: 8,
            },
            NumericType::U16 => Value::UInt {
                value: (v as u16) as u64,
                width: 16,
            },
            NumericType::U32 => Value::UInt {
                value: (v as u32) as u64,
                width: 32,
            },
            NumericType::U64 => Value::UInt {
                value: v as u64,
                width: 64,
            },
            _ => Value::Int(v),
        },
        CastNumericResult::Float(v) => match target {
            // f32 cast must round once to single precision so subsequent
            // arithmetic preserves IEEE 754 f32 semantics. Without this,
            // `1.5_f64.to_f32()` would still hold f64 precision and
            // `(1.0e30_f32).to_f32() * (1.0e30_f32).to_f32()` wouldn't overflow.
            NumericType::F32 => Value::Float32(v as f32),
            _ => Value::Float(v),
        },
    }
}

/// Cast a value to a numeric type using unified cast rules.
fn cast_to_numeric(val: Value, target: NumericType, enums: &Enums) -> Result<Value, CompileError> {
    match val {
        Value::Int(i) => Ok(finalize_numeric_cast(cast_int_to_numeric(i, target), target)),
        Value::UInt { value, .. } => Ok(finalize_numeric_cast(cast_uint_to_numeric(value, target), target)),
        Value::Float(f) => Ok(finalize_numeric_cast(cast_float_to_numeric(f, target), target)),
        Value::Float32(f) => Ok(finalize_numeric_cast(cast_float_to_numeric(f as f64, target), target)),
        Value::Bool(b) => Ok(finalize_numeric_cast(cast_bool_to_numeric(b, target), target)),
        // Single-character string to integer code point (never float: Fable 2026-12-25)
        Value::Str(ref s) if s.chars().count() == 1 && !matches!(target, NumericType::F32 | NumericType::F64) => {
            let code_point = s.chars().next().unwrap() as i64;
            Ok(finalize_numeric_cast(cast_int_to_numeric(code_point, target), target))
        }
        // A boxed optional (`Option.Some(payload)` — how a function-returned
        // `T?` arrives here) is NOT an enum ordinal. The arm below used to
        // turn `mk() as u64` into the position of `Some` (0) and silently
        // zero every payload (bug optional_as_cast_yields_zero_2026_11_09).
        // The HIR lowerer rejects this cast at compile time; this runtime
        // arm is the fail-closed twin for the tree-walking lane.
        Value::Enum { ref enum_name, .. } if enum_name == "Option" => {
            let ctx = ErrorContext::new().with_code(codes::TYPE_MISMATCH).with_help(
                "narrow the optional first with `?? <default>`, `if val x = ...`, or `match`; \
                 `T? as T` is not allowed outside `unsafe` (nil-only-in-unsafe, ERR-01)",
            );
            Err(CompileError::semantic_with_context(
                format!("type mismatch: cannot cast an optional `T?` to {}", target.name()),
                ctx,
            ))
        }
        // Enum variant to numeric (declared discriminant value, defaulting to ordinal position)
        Value::Enum {
            ref enum_name,
            ref variant,
            ..
        }
        | Value::EnumVariantConstructor {
            ref enum_name,
            variant_name: ref variant,
            ..
        } => {
            let short_name = enum_name.rsplit('.').next().unwrap_or(enum_name);
            let ordinal = BLOCK_SCOPED_ENUMS
                .with(|cell| {
                    let map = cell.borrow();
                    map.get(enum_name)
                        .or_else(|| map.get(short_name))
                        .and_then(|edef| {
                            crate::hir::compute_enum_variant_int_values(&edef.variants)
                                .get(variant)
                                .copied()
                        })
                })
                .or_else(|| {
                    enums
                        .get(enum_name)
                        .or_else(|| enums.get(short_name))
                        .and_then(|edef| {
                            crate::hir::compute_enum_variant_int_values(&edef.variants)
                                .get(variant)
                                .copied()
                        })
                })
                .unwrap_or(0);
            Ok(finalize_numeric_cast(cast_int_to_numeric(ordinal, target), target))
        }
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("only int, float, bool, and single-char strings can be cast to numeric types".to_string());
            Err(CompileError::semantic_with_context(
                format!("type mismatch: cannot cast {} to {}", val.type_name(), target.name()),
                ctx,
            ))
        }
    }
}

fn cast_to_bool(val: Value) -> Result<Value, CompileError> {
    match val {
        Value::Int(i) => Ok(Value::Bool(bool_cast::from_int(i))),
        Value::UInt { value, .. } => Ok(Value::Bool(value != 0)),
        Value::Float(f) => Ok(Value::Bool(bool_cast::from_float(f))),
        Value::Float32(f) => Ok(Value::Bool(bool_cast::from_float(f as f64))),
        Value::Bool(b) => Ok(Value::Bool(b)),
        Value::Str(ref s) => Ok(Value::Bool(bool_cast::from_str(s))),
        Value::Nil => Ok(Value::Bool(false)),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("only int, float, string, and nil can be cast to bool");
            Err(CompileError::semantic_with_context(
                format!("type mismatch: cannot cast {} to bool", val.type_name()),
                ctx,
            ))
        }
    }
}

fn cast_to_string(val: Value) -> Result<Value, CompileError> {
    match val {
        Value::Int(i) => Ok(Value::text(string_cast::from_int(i))),
        Value::UInt { value, .. } => Ok(Value::text(value.to_string())),
        Value::Float(f) => Ok(Value::text(string_cast::from_float(f))),
        Value::Float32(f) => Ok(Value::text(string_cast::from_float(f as f64))),
        Value::Bool(b) => Ok(Value::text(string_cast::from_bool(b))),
        Value::Str(s) => Ok(Value::Str(s)),
        Value::Symbol(s) => Ok(Value::text(s)),
        Value::Nil => Ok(Value::text("nil".to_string())),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("only int, float, bool, string, symbol, and nil can be cast to String");
            Err(CompileError::semantic_with_context(
                format!("type mismatch: cannot cast {} to String", val.type_name()),
                ctx,
            ))
        }
    }
}

/// Cast an integer to a single-character string (char from code point)
fn cast_to_char(val: Value) -> Result<Value, CompileError> {
    match val {
        Value::Int(i) => {
            if (0..=0x10FFFF).contains(&i) {
                if let Some(c) = char::from_u32(i as u32) {
                    return Ok(Value::text(c.to_string()));
                }
            }
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("integer must be a valid Unicode code point (0-0x10FFFF)");
            Err(CompileError::semantic_with_context(
                format!("type mismatch: {} is not a valid Unicode code point", i),
                ctx,
            ))
        }
        // Single-char string is already a char
        Value::Str(s) if s.chars().count() == 1 => Ok(Value::Str(s)),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("only integers (code points) can be cast to char");
            Err(CompileError::semantic_with_context(
                format!("type mismatch: cannot cast {} to char", val.type_name()),
                ctx,
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uint_to_float_uses_unsigned_magnitude() {
        let empty = Enums::new();
        let umax = Value::UInt {
            value: u64::MAX,
            width: 64,
        };
        assert_eq!(
            cast_value(umax.clone(), &Type::Simple("f64".to_string()), &empty).unwrap(),
            Value::Float(18446744073709551616.0)
        );
        assert_eq!(
            cast_value(umax, &Type::Simple("f32".to_string()), &empty).unwrap(),
            Value::Float32(18446744073709551616.0 as f32)
        );
        let high_bit = Value::UInt {
            value: 1u64 << 63,
            width: 64,
        };
        assert_eq!(
            cast_value(high_bit, &Type::Simple("f64".to_string()), &empty).unwrap(),
            Value::Float(9223372036854775808.0)
        );
    }

    #[test]
    fn packed_u8_array_type_assertion_is_zero_copy() {
        let empty = Enums::new();
        let original = Value::byte_array(vec![1, 2, 3]);
        let target = Type::Array {
            element: Box::new(Type::Simple("u8".to_string())),
            size: None,
        };
        let cast = cast_value(original, &target, &empty).expect("packed byte array assertion");
        assert_eq!(cast.byte_array_view(), Some(&[1, 2, 3][..]));
    }

    #[test]
    fn text_and_nil_to_float_are_errors_and_module_enum_cast_honors_discriminants() {
        let empty = Enums::new();
        assert!(cast_value(Value::Str("q".to_string().into()), &Type::Simple("f64".to_string()), &empty).is_err());
        assert!(cast_value(Value::Str("q".to_string().into()), &Type::Simple("f32".to_string()), &empty).is_err());
        assert!(cast_value(Value::Nil, &Type::Simple("f64".to_string()), &empty).is_err());
        assert!(cast_value(Value::Nil, &Type::Simple("f32".to_string()), &empty).is_err());
        assert_eq!(
            cast_value(Value::Bool(true), &Type::Simple("f64".to_string()), &empty).unwrap(),
            Value::Float(1.0)
        );
        assert_eq!(
            cast_value(Value::Bool(false), &Type::Simple("f64".to_string()), &empty).unwrap(),
            Value::Float(0.0)
        );

        let ast = simple_parser::Parser::new("enum E:\n    A = 5\n    B\n    C = 9\n")
            .parse()
            .expect("enum parses");
        let edef = match ast.items.into_iter().next().unwrap() {
            simple_parser::ast::Node::Enum(e) => std::sync::Arc::new(e),
            _ => panic!("expected enum"),
        };
        let mut enums = Enums::new();
        enums.insert("E".to_string(), edef);
        for (variant, expected) in [("A", 5), ("B", 6), ("C", 9)] {
            let v = Value::Enum {
                enum_name: "E".to_string(),
                variant: variant.to_string(),
                payload: None,
            };
            assert_eq!(
                cast_value(v, &Type::Simple("i64".to_string()), &enums).unwrap(),
                Value::Int(expected)
            );
        }
    }
}

#[cfg(test)]
mod optional_cast_tests {
    use super::*;

    /// optional_as_cast_yields_zero_2026_11_09: a boxed `Option.Some(payload)`
    /// reaching a numeric cast used to be treated as an enum ordinal and
    /// yield 0. It must be a type error; a plain enum ordinal cast and the
    /// `nil` rejection are unchanged.
    #[test]
    fn boxed_option_some_to_numeric_is_an_error_not_zero() {
        let some = Value::Enum {
            enum_name: "Option".to_string(),
            variant: "Some".to_string(),
            payload: Some(Box::new(Value::UInt { value: 4275044352, width: 64 })),
        };
        let empty = Enums::new();
        for target in ["u64", "i64", "u32", "f64"] {
            let err = cast_value(some.clone(), &Type::Simple(target.to_string()), &empty)
                .expect_err("Option.Some as numeric must fail, never yield the ordinal");
            let msg = format!("{err}");
            assert!(msg.contains("optional"), "{target}: {msg}");
        }
        assert!(cast_value(Value::Nil, &Type::Simple("u64".to_string()), &empty).is_err());
    }
}

#[cfg(test)]
mod generic_cast_tests {
    use super::*;
    use std::collections::{HashMap, HashSet};

    #[test]
    fn generic_cast_resolves_bound_type_param_and_optional() {
        let empty = Enums::new();
        let mut updates = HashMap::new();
        updates.insert("T".to_string(), Type::Simple("i32".to_string()));
        {
            let _guard = crate::interpreter::GenericTypeBindingsGuard::enter(updates);
            let cast_int = cast_value(Value::Float(3.9), &Type::Simple("T".to_string()), &empty)
                .expect("bound T -> i32 must cast float to i32");
            assert_eq!(cast_int, Value::Int(3));

            let cast_opt = cast_value(Value::Float(7.2), &Type::Optional(Box::new(Type::Simple("T".to_string()))), &empty)
                .expect("bound T? -> i32? must cast float to i32");
            assert_eq!(cast_opt, Value::Int(7));
        }

        let err = cast_value(Value::Float(2.0), &Type::Simple("T".to_string()), &empty)
            .expect_err("unbound T must still fail");
        assert!(format!("{err}").contains("cannot cast f64 to T"), "{err}");
    }

    #[test]
    fn unify_generic_type_value_infers_element_from_array() {
        let params: HashSet<String> = ["T".to_string()].into_iter().collect();
        let mut bindings = HashMap::new();
        let field_ty = Type::Array {
            element: Box::new(Type::Simple("T".to_string())),
            size: None,
        };
        let arr_val = Value::array(vec![Value::Float(4.0), Value::Float(16.0)]);
        crate::interpreter::unify_generic_type_value(&field_ty, &arr_val, &params, &mut bindings);
        assert_eq!(bindings.get("T"), Some(&Type::Simple("f64".to_string())));
    }
}
