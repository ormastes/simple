// Node execution logic - statement and expression evaluation

use std::collections::HashMap;
use std::sync::Arc;
use simple_parser::ast::{
    AssignOp, BinOp, BitfieldDef, BitfieldField, ClassDef, Expr, FunctionDef, ImportTarget, Node, Type,
};
use crate::error::{codes, CompileError, ErrorContext};
use crate::value::{strict_mem_enabled, Env, Value};
use super::core_types::{
    Control, Enums, ImplMethods, get_identifier_name, get_pattern_name, is_immutable_by_pattern,
    visit_pattern_binding_names,
};
use super::async_support::await_value;
use super::expr::evaluate_expr;
use super::interpreter_helpers::{
    bind_pattern_value, counted_store_index, handle_functional_update, handle_method_call_with_self_update,
    write_index_value,
};
use super::interpreter_control::{
    assert_stmt_failure, exec_if, exec_while, exec_loop, exec_for, exec_match, exec_context, exec_with,
    is_condition_present,
};
use super::interpreter_state::{
    mark_as_moved, BLOCK_SCOPED_ENUMS, CONST_NAMES, GLOBAL_ENUMS, IMMUTABLE_VARS, MODULE_GLOBALS,
};
use super::coverage_helpers::{record_node_coverage, extract_node_location};
use crate::interpreter_unit::{
    is_unit_type, register_standalone_unit_locals, register_unit_family_locals, validate_unit_constraints,
    validate_unit_type,
};
use simple_runtime::debug;

fn check_unit_field_write(class_name: &str, field: &str) -> Result<(), CompileError> {
    if crate::interpreter_unit::is_record_unit_class(class_name) {
        return Err(CompileError::semantic(format!(
            "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{class_name}` in place (a write in place skips constraint checks); store a new value, `p = {class_name}(...)`"
        )));
    }
    Ok(())
}

fn checked_write_place(env: &mut Env, place: &super::place::Place, value: Value) -> Result<bool, CompileError> {
    super::place::validate_place_index_types(env, place)?;
    if let Some((class_name, field)) = super::place::find_unit_field_write_target(env, place) {
        check_unit_field_write(&class_name, &field)?;
    }
    let value = match super::place::find_float_array_write_target(env, place) {
        Some(kind) => kind.check_runtime_float_value(value)?,
        None => value,
    };
    Ok(super::place::write_place(env, place, value))
}

/// Apply a binding's declared type to its value so later operations see the
/// static type rather than the evaluated literal's default `i64`.
///
/// - `u8`/`u16`/`u32`/`u64`: a plain `Value::Int` becomes `Value::UInt` at the
///   declared width (masked), so comparisons, division, remainder, and right
///   shifts on it are unsigned. A `u64` value >= 2^63 otherwise stays a
///   negative `Int` and compares SIGNED.
/// - `[u8]`: an empty boxed array, or one whose elements are all integers in
///   0..=255, becomes packed `Value::ByteArray` storage, so the binding has
///   the contiguous bytes `rt_array_data_ptr` needs. Element reads yield `u8`,
///   which is the declared element type.
/// - `f32` / `f64`: integers widen to the declared float width, and an `f32`
///   slot narrows a `Value::Float` to `Value::Float32`.
///
/// Every interpreter binding site with a declared type uses this: local and
/// module-level `val`/`var`, `const`, `static`, and declared function returns
/// (scalars only there; see `function_exec.rs`).
/// Bug: doc/08_tracking/bug/seed_u64_signed_compare_and_u8_data_ptr_2026-10-19.md
/// Let-binding coercion: a `bool`-declared local initialised by `expr.?`
/// takes presence exactly like a `bool` parameter (`present_value_as_bool_arg`),
/// so `val has: bool = Some(0).?` is true; everything else goes through
/// [`coerce_to_declared_type`].
pub(crate) fn coerce_let_value(value: Value, ty: Option<&Type>, init: Option<&simple_parser::ast::Expr>) -> Value {
    if matches!(init, Some(simple_parser::ast::Expr::ExistsCheck(_))) {
        if let Some(b) = crate::interpreter::interpreter_call::present_value_as_bool_arg(&value, ty) {
            return b;
        }
    }
    coerce_to_declared_type(value, ty)
}

fn reject_absent_accessor_into_plain(
    value: &Value,
    ty: Option<&Type>,
    rhs: Option<&Expr>,
) -> Result<(), CompileError> {
    let Some(Expr::MethodCall { method, args, .. }) = rhs else {
        return Ok(());
    };
    if !args.is_empty() || !matches!(method.as_str(), "last" | "first" | "pop") {
        return Ok(());
    }
    let Some(ty) = ty else {
        return Ok(());
    };
    let resolved = super::resolve_declared_type_alias(ty);
    if crate::hir::lower::is_optional_ast_type(&resolved)
        || matches!(resolved, Type::Simple(ref n) if matches!(n.as_str(), "any" | "Any" | "bool"))
    {
        return Ok(());
    }
    if value.is_nil_like() {
        return Err(CompileError::semantic(format!("{method}: element is None")));
    }
    Ok(())
}

/// `val n: i64 = o` and `P(x: o)` with a present `o: i64?` take the payload,
/// as a parameter does. Not bool, which takes the presence.
pub(crate) fn open_present_option(value: Value, ty: Option<&Type>) -> Value {
    let mut ty = ty;
    while let Some(Type::Capability { inner, .. }) = ty {
        ty = Some(inner.as_ref());
    }
    let Some(Type::Simple(name)) = ty else { return value };
    let scalar = matches!(
        name.as_str(),
        "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64" | "text"
    );
    match &value {
        Value::Enum { enum_name, variant, payload: Some(inner) } if scalar && enum_name == "Option" && variant == "Some" => {
            (**inner).clone()
        }
        _ => value,
    }
}

/// A `Result` stored in a slot declared `Result<T, E>?` is `Some(result)`, as a
/// declared `-> Result<T, E>?` return already is, so `slot?.is_err()` navigates
/// to the `Result` (JIT and self-hosted) instead of returning its `Err`.
fn wrap_result_into_optional(value: Value, ty: Option<&Type>) -> Value {
    if !ty.is_some_and(is_optional_result_type) {
        return value;
    }
    match &value {
        Value::Enum { enum_name, .. } if enum_name == "Result" => Value::some(value),
        _ => value,
    }
}

pub(crate) fn coerce_to_declared_type(value: Value, ty: Option<&Type>) -> Value {
    let resolved_ty = ty.map(super::resolve_declared_type_alias);
    let mut ty = resolved_ty.as_ref();
    while let Some(Type::Capability { inner, .. }) = ty {
        ty = Some(inner.as_ref());
    }
    let value = wrap_result_into_optional(open_present_option(value, ty), ty);
    match ty {
        // A `bool`-declared binding: absent (`Value::Nil`) is false and an
        // Option wrapper is its presence. Other payloads pass through (an
        // extern's bool-as-Int keeps its value); a `.?` initializer is
        // handled by `coerce_let_value`, which knows the expression.
        // Bug: stage2_dotq_presence_value_is_nil_sentinel_2026-11-03.
        Some(Type::Simple(name)) if name == "bool" => match &value {
            Value::Nil => Value::Bool(false),
            Value::Enum { enum_name, variant, .. } if enum_name == "Option" => Value::Bool(variant == "Some"),
            _ => value,
        },
        // Integer -> float widening and f64 -> f32 narrowing for a
        // float-declared binding/parameter
        // (bug: seed_constructor_static_method_no_literal_coercion_2026-07-20).
        Some(Type::Simple(name)) if name == "f64" || name == "f32" => coerce_to_declared_float(value, ty),
        Some(Type::Optional(inner)) if is_float_type(inner) => coerce_to_declared_float(value, ty),
        Some(Type::Generic { name, args }) if name == "Option" && args.len() == 1 && is_float_type(&args[0]) => {
            coerce_to_declared_float(value, ty)
        }
        // A `:symbol` bound into a `text` slot becomes its bare text (the same
        // spelling `.to_text()` produces), so `method_missing(name: text, ...)`
        // interpolates `name` without a leading `:`.
        Some(Type::Simple(name)) if name == "text" && matches!(value, Value::Symbol(_)) => match value {
            Value::Symbol(s) => Value::text(s),
            other => other,
        },
        Some(Type::Simple(name)) if matches!(name.as_str(), "i8" | "i16" | "i32" | "i64") => {
            coerce_to_declared_signed(value, name)
        }
        Some(Type::Optional(inner)) if is_signed_int_type(inner) => {
            coerce_to_declared_signed_optional(value, inner)
        }
        Some(Type::Optional(inner)) if is_unsigned_int_type(inner) => coerce_to_declared_unsigned(value, ty),
        Some(Type::Simple(_)) => coerce_to_declared_unsigned(value, ty),
        Some(Type::Array { element, size: None }) if matches!(element.as_ref(), Type::Simple(name) if name == "u8") => {
            pack_u8_array(value)
        }
        Some(Type::Array { element, .. }) if has_coercible_slot_type(element) => {
            coerce_to_declared_array(value, element)
        }
        Some(Type::Tuple(elem_tys)) => match value {
            Value::Tuple(items) if items.len() == elem_tys.len() => Value::Tuple(
                items
                    .into_iter()
                    .zip(elem_tys.iter())
                    .map(|(item, elem_ty)| coerce_to_declared_type(item, Some(elem_ty)))
                    .collect(),
            ),
            other => other,
        },
        Some(Type::Generic { name, args })
            if matches!(name.as_str(), "Dict" | "HashMap") && args.len() == 2 =>
        {
            match value {
                Value::Dict(map) => {
                    let val_ty = &args[1];
                    let coerced: indexmap::IndexMap<String, Value> = map
                        .iter()
                        .map(|(k, v)| (k.clone(), coerce_to_declared_type(v.clone(), Some(val_ty))))
                        .collect();
                    Value::Dict(Arc::new(coerced))
                }
                other => other,
            }
        }
        _ => value,
    }
}

fn optional_type_inner(ty: &Type) -> Option<&Type> {
    match ty {
        Type::Optional(inner) => Some(inner.as_ref()),
        Type::Generic { name, args } if name == "Option" && args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

fn is_optional_result_type(ty: &Type) -> bool {
    matches!(optional_type_inner(ty), Some(Type::Generic { name, .. }) if name == "Result")
}

/// Inner type `T` of a single-layer optional element type `T?` / `Option<T>`
/// (excluding nested `T??`, where `Some(None)` must remain distinct from `nil`,
/// and `Result<T, E>?`, where `?.` must see the optional and not the `Result`).
pub(crate) fn flat_optional_inner(ty: &Type) -> Option<&Type> {
    let inner = optional_type_inner(ty)?;
    if optional_type_inner(inner).is_some() || is_optional_result_type(ty) {
        return None;
    }
    Some(inner)
}

/// Canonical element stored in a declared `[T?]` list (decided 2026-12-23,
/// bug seed_optional_array_some_element_not_equal_2026-12-23): `Some(x)` is
/// stored bare like `x`, and `None` is stored as `Value::Nil`.
pub(crate) fn normalize_optional_array_element(value: Value, inner: &Type) -> Value {
    match value {
        Value::Nil => Value::Nil,
        Value::Enum {
            enum_name,
            variant,
            payload,
        } if enum_name == "Option" => {
            if variant == "Some" {
                match payload {
                    Some(p) => coerce_to_declared_type(*p, Some(inner)),
                    None => Value::Nil,
                }
            } else {
                Value::Nil
            }
        }
        other => coerce_to_declared_type(other, Some(inner)),
    }
}

/// True when `ty` (or a value nested inside `Option`, `Array`, or capability)
/// requires runtime value coercion on assignment or array element stores.
pub(crate) fn has_coercible_slot_type(ty: &Type) -> bool {
    fn check(ty: &Type) -> bool {
        match ty {
            ty if is_optional_result_type(ty) => true,
            Type::Capability { inner, .. } | Type::Optional(inner) => check(inner),
            Type::Array { element: inner, .. } => flat_optional_inner(inner).is_some() || check(inner),
            Type::Tuple(elems) => elems.iter().any(check),
            Type::Generic { name, args } if name == "Option" && args.len() == 1 => check(&args[0]),
            Type::Generic { name, args } if matches!(name.as_str(), "Dict" | "HashMap") && args.len() == 2 => {
                check(&args[1])
            }
            Type::Simple(name) => matches!(
                name.as_str(),
                "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "f32" | "f64" | "text"
            ),
            _ => false,
        }
    }
    let resolved = super::resolve_declared_type_alias(ty);
    check(&resolved)
}

/// True when a declared binding/parameter/global slot type must be retained
/// for either runtime coercion (`has_coercible_slot_type`) or E1003 literal
/// range checks (`has_narrow_integer_payload`, including `fn(...) -> u8`).
pub(crate) fn should_record_declared_slot_type(ty: &Type) -> bool {
    let resolved = super::resolve_declared_type_alias(ty);
    has_coercible_slot_type(&resolved)
        || matches!(&resolved, Type::Simple(name) if matches!(name.as_str(), "bool" | "any" | "Any"))
        || crate::impl_duplicate_check::has_narrow_integer_payload(&resolved)
        || crate::hir::lower::is_optional_ast_type(&resolved)
        || crate::hir::lower::collection_element_is_optional_ast_type(&resolved)
        || matches!(&resolved, Type::Tuple(elems) if elems.iter().any(|e| Env::narrow_signed_width_of(Some(e)).is_some()))
}

/// Map a declared array element type to its `ArrayData::clean_mask` bit, or `0`
/// if the element type is compound and cannot be represented in the bitmask.
fn clean_bit_for_declared_element(element: &Type) -> u32 {
    use crate::value::{
        ARRAY_CLEAN_BOOL, ARRAY_CLEAN_F32, ARRAY_CLEAN_F64, ARRAY_CLEAN_I16, ARRAY_CLEAN_I32, ARRAY_CLEAN_I64,
        ARRAY_CLEAN_I8, ARRAY_CLEAN_OPT_NO_ENUM, ARRAY_CLEAN_OPT_SHIFT, ARRAY_CLEAN_TEXT, ARRAY_CLEAN_U16,
        ARRAY_CLEAN_U32, ARRAY_CLEAN_U64, ARRAY_CLEAN_U8,
    };
    let simple_bit = |name: &str| -> u32 {
        match name {
            "bool" => ARRAY_CLEAN_BOOL,
            "i8" => ARRAY_CLEAN_I8,
            "i16" => ARRAY_CLEAN_I16,
            "i32" => ARRAY_CLEAN_I32,
            "i64" => ARRAY_CLEAN_I64,
            "u8" => ARRAY_CLEAN_U8,
            "u16" => ARRAY_CLEAN_U16,
            "u32" => ARRAY_CLEAN_U32,
            "u64" => ARRAY_CLEAN_U64,
            "f32" => ARRAY_CLEAN_F32,
            "f64" => ARRAY_CLEAN_F64,
            "text" => ARRAY_CLEAN_TEXT,
            _ => 0,
        }
    };
    if let Some(mut inner) = flat_optional_inner(element) {
        while let Type::Capability { inner: next, .. } = inner {
            inner = next.as_ref();
        }
        return match inner {
            Type::Simple(name) => {
                let b = simple_bit(name);
                if b != 0 {
                    b << ARRAY_CLEAN_OPT_SHIFT
                } else {
                    ARRAY_CLEAN_OPT_NO_ENUM
                }
            }
            _ => 0,
        };
    }
    let mut ty = element;
    while let Type::Capability { inner, .. } = ty {
        ty = inner.as_ref();
    }
    match ty {
        Type::Simple(name) => simple_bit(name),
        _ => 0,
    }
}

fn value_needs_declared_coercion(value: &Value, ty: &Type) -> bool {
    let mut ty = ty;
    while let Type::Capability { inner, .. } = ty {
        ty = inner.as_ref();
    }
    match ty {
        ty if is_optional_result_type(ty) => matches!(value, Value::Enum { enum_name, .. } if enum_name == "Result"),
        Type::Simple(name) => match (name.as_str(), value) {
            ("bool", Value::Nil) => true,
            ("bool", Value::Enum { enum_name, .. }) if enum_name == "Option" => true,
            (
                "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64" | "text",
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(_),
                },
            ) if enum_name == "Option" && variant == "Some" => true,
            ("f32", Value::Int(_) | Value::UInt { .. } | Value::Float(_)) => true,
            ("f64", Value::Int(_) | Value::UInt { .. } | Value::Float32(_)) => true,
            ("text", Value::Symbol(_)) => true,
            ("u8", Value::UInt { width: 8, .. }) => false,
            ("u16", Value::UInt { width: 16, .. }) => false,
            ("u32", Value::UInt { width: 32, .. }) => false,
            ("u64", Value::UInt { width: 64, .. }) => false,
            ("u8" | "u16" | "u32" | "u64", Value::Int(_) | Value::UInt { .. } | Value::Float(_) | Value::Float32(_)) => true,
            ("i8", Value::Int(i)) => (*i as i8 as i64) != *i,
            ("i16", Value::Int(i)) => (*i as i16 as i64) != *i,
            ("i32", Value::Int(i)) => (*i as i32 as i64) != *i,
            ("i64", Value::Int(_)) => false,
            ("i8" | "i16" | "i32" | "i64", Value::Int(_) | Value::UInt { .. } | Value::Float(_) | Value::Float32(_)) => true,
            _ => false,
        },
        Type::Optional(inner) => match value {
            Value::Nil => false,
            Value::Enum {
                enum_name,
                payload: Some(payload),
                ..
            } if enum_name == "Option" => value_needs_declared_coercion(payload, inner),
            Value::Enum { enum_name, .. } if enum_name == "Option" => false,
            other => value_needs_declared_coercion(other, inner),
        },
        Type::Array { element, size: None } if matches!(element.as_ref(), Type::Simple(name) if name == "u8") => {
            !matches!(value, Value::ByteArray(_))
        }
        Type::Array { element, .. } => match value {
            Value::Array(items) => {
                let clean_bit = clean_bit_for_declared_element(element);
                if let Some(inner) = flat_optional_inner(element) {
                    if clean_bit != 0 && items.is_coercion_clean(clean_bit) {
                        return false;
                    }
                    let needs = items.iter().any(|elem| {
                        matches!(elem, Value::Enum { enum_name, .. } if enum_name == "Option")
                            || (!matches!(elem, Value::Nil) && value_needs_declared_coercion(elem, inner))
                    });
                    if !needs && clean_bit != 0 {
                        items.mark_coercion_clean(clean_bit);
                    }
                    return needs;
                }
                if let Type::Simple(name) = element.as_ref() {
                    if matches!(name.as_str(), "f32" | "f64") && items.float_kind().is_none() {
                        return true;
                    }
                    if items.is_packed_all(name) {
                        return false;
                    }
                }
                if clean_bit != 0 && items.is_coercion_clean(clean_bit) {
                    return false;
                }
                let needs = items.iter().any(|elem| value_needs_declared_coercion(elem, element));
                if !needs && clean_bit != 0 {
                    items.mark_coercion_clean(clean_bit);
                }
                needs
            }
            Value::FixedSizeArray { data, .. } => {
                if let Some(inner) = flat_optional_inner(element) {
                    return data.iter().any(|elem| {
                        matches!(elem, Value::Enum { enum_name, .. } if enum_name == "Option")
                            || (!matches!(elem, Value::Nil) && value_needs_declared_coercion(elem, inner))
                    });
                }
                data.iter().any(|elem| value_needs_declared_coercion(elem, element))
            }
            _ => false,
        },
        _ => false,
    }
}

/// A value that `push`, `insert`, `set` or `extend` stores into the list `name`
/// takes the element type the list was declared with, as `name[i] = value`
/// does. Without it the list holds a value of another form, and the next typed
/// return or assignment copies the whole list to convert it: a new handle, so
/// `p = append(p, x)` looks like a new list for the parameter `p`.
pub(crate) fn coerce_to_array_element_type(ty: Option<&Type>, whole_list: bool, value: Value) -> Value {
    let mut ty = ty;
    while let Some(Type::Capability { inner, .. }) = ty {
        ty = Some(inner);
    }
    let Some(resolved) = ty.map(super::resolve_declared_type_alias) else {
        return value;
    };
    let Type::Array { ref element, .. } = resolved else {
        return value;
    };
    // Float arrays validate and widen via `NumericKind::checked_element` (and
    // `ArrayData::float_kind` for unannotated receivers) so an integer behind
    // `any` is never silently converted here.
    if !whole_list && matches!(element.as_ref(), Type::Simple(name) if name == "f32" || name == "f64") {
        return value;
    }
    if !whole_list {
        if let Some(inner) = flat_optional_inner(element) {
            return normalize_optional_array_element(value, inner);
        }
    }
    let target = if whole_list { &resolved } else { element.as_ref() };
    if !value_needs_declared_coercion(&value, target) {
        return value;
    }
    coerce_to_declared_type(value, Some(target))
}

pub(crate) fn coerce_to_named_list_element(env: &Env, name: &str, whole_list: bool, value: Value) -> Value {
    let slot_ty = env
        .declared_slot_type(name)
        .cloned()
        .or_else(|| super::global_declared_slot_type(env, name));
    coerce_to_array_element_type(slot_ty.as_ref(), whole_list, value)
}

fn coerce_to_declared_array(value: Value, element: &Type) -> Value {
    let float_kind = match element {
        Type::Simple(name) if name == "f32" => Some(crate::value::FloatArrayKind::F32),
        Type::Simple(name) if name == "f64" => Some(crate::value::FloatArrayKind::F64),
        _ => None,
    };
    let flat_opt_inner = flat_optional_inner(element);
    match value {
        Value::Array(items) => {
            let clean_bit = clean_bit_for_declared_element(element);
            if let Some(inner) = flat_opt_inner {
                if clean_bit != 0 && items.is_coercion_clean(clean_bit) {
                    return Value::Array(items);
                }
                let needs = items.iter().any(|elem| {
                    matches!(elem, Value::Enum { enum_name, .. } if enum_name == "Option")
                        || (!matches!(elem, Value::Nil) && value_needs_declared_coercion(elem, inner))
                });
                if !needs {
                    if clean_bit != 0 {
                        items.mark_coercion_clean(clean_bit);
                    }
                    return Value::Array(items);
                }
                let mut mask = crate::value::ARRAY_CLEAN_ALL;
                let coerced: Vec<Value> = items
                    .iter()
                    .map(|elem| {
                        let out = normalize_optional_array_element(elem.clone(), inner);
                        mask &= crate::value::ArrayData::elem_clean_mask(&out);
                        out
                    })
                    .collect();
                return Value::Array(Arc::new(crate::value::ArrayData::from(coerced).with_clean_mask(mask)));
            }
            if let Type::Simple(name) = element {
                if items.is_packed_all(name) {
                    return Value::Array(items);
                }
            }
            let needs_float_tag = float_kind.is_some() && items.float_kind() != float_kind;
            if !needs_float_tag && clean_bit != 0 && items.is_coercion_clean(clean_bit) {
                return Value::Array(items);
            }
            if !needs_float_tag && !items.iter().any(|elem| value_needs_declared_coercion(elem, element)) {
                if clean_bit != 0 {
                    items.mark_coercion_clean(clean_bit);
                }
                return Value::Array(items);
            }
            // For `[f32]` / `[f64]`, preserve existing elements without silently
            // converting erased integers — static literals already widened in
            // `Expr::Array` — and attach the runtime `float_kind` guard.
            let mut mask = crate::value::ARRAY_CLEAN_ALL;
            let coerced: Vec<Value> = if float_kind.is_some() {
                items
                    .iter()
                    .map(|elem| {
                        let inner = match elem {
                            Value::Enum {
                                enum_name,
                                variant,
                                payload: Some(p),
                            } if enum_name == "Option"
                                && variant == "Some"
                                && matches!(p.as_ref(), Value::Float(_) | Value::Float32(_)) =>
                            {
                                p.as_ref()
                            }
                            other => other,
                        };
                        let out = match (float_kind, inner) {
                            (Some(crate::value::FloatArrayKind::F32), Value::Float(f)) => Value::Float32(*f as f32),
                            (Some(crate::value::FloatArrayKind::F64), Value::Float32(f)) => Value::Float(f64::from(*f)),
                            _ => inner.clone(),
                        };
                        mask &= crate::value::ArrayData::elem_clean_mask(&out);
                        out
                    })
                    .collect()
            } else {
                items
                    .iter()
                    .map(|elem| {
                        let out = coerce_to_declared_type(elem.clone(), Some(element));
                        mask &= crate::value::ArrayData::elem_clean_mask(&out);
                        out
                    })
                    .collect()
            };
            Value::Array(Arc::new(
                crate::value::ArrayData::from(coerced)
                    .with_float_kind(float_kind)
                    .with_clean_mask(mask),
            ))
        }
        Value::FixedSizeArray { size, data } => {
            if let Some(inner) = flat_opt_inner {
                let needs = data.iter().any(|elem| {
                    matches!(elem, Value::Enum { enum_name, .. } if enum_name == "Option")
                        || (!matches!(elem, Value::Nil) && value_needs_declared_coercion(elem, inner))
                });
                if !needs {
                    return Value::FixedSizeArray { size, data };
                }
                let coerced: Vec<Value> = data
                    .into_iter()
                    .map(|elem| normalize_optional_array_element(elem, inner))
                    .collect();
                return Value::FixedSizeArray { size, data: coerced };
            }
            if !data.iter().any(|elem| value_needs_declared_coercion(elem, element)) {
                return Value::FixedSizeArray { size, data };
            }
            let coerced: Vec<Value> = data
                .into_iter()
                .map(|elem| coerce_to_declared_type(elem, Some(element)))
                .collect();
            Value::FixedSizeArray { size, data: coerced }
        }
        other => other,
    }
}

/// The identifier a `let` pattern binds when it is a plain (optionally typed
/// or `mut`) name; destructuring patterns yield `None`.
fn plain_binding_name(pattern: &simple_parser::ast::Pattern) -> Option<&str> {
    use simple_parser::ast::Pattern;
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) => Some(name.as_str()),
        Pattern::Typed { pattern, .. } => match pattern.as_ref() {
            Pattern::Identifier(name) | Pattern::MutIdentifier(name) => Some(name.as_str()),
            _ => None,
        },
        _ => None,
    }
}

/// Record a `let`'s declared narrow SIGNED width (i8/i16/i32) beside the
/// value it binds. `Value::Int` carries no width, and `impl Trait for i32`
/// dispatch on `y.m()` keys on the receiver's STATIC type exactly as the
/// pure-Simple resolver does (`CowEnv::declared_int_widths`). The width comes
/// from the annotation (`val y: i32`, `val y: i32 = ...` typed pattern) or,
/// for an unannotated binding, from a cast initializer (`val w = x as i32`);
/// any other re-declaration of the name clears the entry. Every Let executor
/// must call this — there are two (`exec_node` and the block-body path in
/// `interpreter_call/block_execution.rs`).
pub(crate) fn record_let_declared_width(let_stmt: &simple_parser::ast::LetStmt, env: &mut Env, functions: &HashMap<String, Arc<FunctionDef>>, classes: &HashMap<String, Arc<ClassDef>>) {
    record_let_binding(let_stmt, env, functions, classes, |env, name, mark| env.set_declared_int_width(name, mark));
}

/// A block let also declares its name local. Resolve the initializer in the
/// enclosing scope before installing the new binding, including for shadows.
pub(crate) fn mark_local_let(let_stmt: &simple_parser::ast::LetStmt, env: &mut Env, functions: &HashMap<String, Arc<FunctionDef>>, classes: &HashMap<String, Arc<ClassDef>>) {
    record_let_binding(let_stmt, env, functions, classes, |env, name, mark| env.mark_local_with_width(name, mark));
}

fn record_let_binding(
    let_stmt: &simple_parser::ast::LetStmt,
    env: &mut Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    store: impl Fn(&mut Env, &str, Option<u8>),
) {
    let Some(name) = plain_binding_name(&let_stmt.pattern) else {
        // A destructuring Let (`val (q, r) = ..`, `val [q, r] = ..`) rebinds
        // every name it binds without a declared mark of its own: clear them.
        visit_pattern_binding_names(&let_stmt.pattern, &mut |n| {
            store(env, n, None);
            env.set_declared_slot_type(n, None);
        });
        return;
    };
    let annotation: Option<&Type> = match &let_stmt.ty {
        Some(ty) => Some(ty),
        None => match &let_stmt.pattern {
            simple_parser::ast::Pattern::Typed { ty, .. } => Some(ty),
            _ => None,
        },
    };
    let resolved_annotation = annotation.map(super::resolve_declared_type_alias);
    let annotation = resolved_annotation.as_ref();
    // Unannotated: the initializer's static width (`val w = x as i32`,
    // `val n = m + 1` with `m: i32`), so later arithmetic on `w`/`n` wraps
    // at the same width the pure-Simple compiler types it with.
    let width = match annotation {
        Some(_) if !env.track_array_provenance => Env::declared_scalar_mark_of(annotation),
        Some(_) => Env::declared_binding_mark_of(annotation),
        None => match let_stmt
            .value
            .as_ref()
            .map(|v| super::expr::static_int_width_with_fns(v, env, Some(functions)))
        {
            Some(super::expr::StaticIntWidth::Narrow(w)) => Some(w),
            _ if !env.track_array_provenance => None,
            _ => let_stmt.value.as_ref().and_then(|v| super::numeric_array::static_kind(v, env, functions, classes)).map(|kind| kind.mark()),
        },
    };
    // Resolve before publishing the new mark so an alias sees its source.
    let nominal = if !env.track_array_provenance || width.is_some() { None } else {
        match annotation {
            Some(Type::Simple(name)) => classes.get(name).cloned(),
            Some(_) => None,
            None => let_stmt.value.as_ref().and_then(|expr| super::numeric_array::static_class(expr, env, functions, classes)),
        }
    };
    let slot_type = annotation
        .filter(|ty| should_record_declared_slot_type(ty))
        .cloned()
        .or_else(|| {
            if annotation.is_some() {
                return None;
            }
            if let Some(Expr::Tuple(elems)) = let_stmt.value.as_ref() {
                let widths: Vec<super::expr::StaticIntWidth> = elems
                    .iter()
                    .map(|e| super::expr::static_int_width_with_fns(e, env, Some(functions)))
                    .collect();
                if widths.iter().any(|w| matches!(w, super::expr::StaticIntWidth::Narrow(_))) {
                    let elem_tys = widths
                        .into_iter()
                        .map(|w| match w {
                            super::expr::StaticIntWidth::Narrow(8) => Type::Simple("i8".to_string()),
                            super::expr::StaticIntWidth::Narrow(16) => Type::Simple("i16".to_string()),
                            super::expr::StaticIntWidth::Narrow(32) => Type::Simple("i32".to_string()),
                            _ => Type::Simple("i64".to_string()),
                        })
                        .collect();
                    return Some(Type::Tuple(elem_tys));
                }
            }
            let_stmt
                .value
                .as_ref()
                .and_then(|init| infer_optional_scalar_expr_type(init, env, functions, classes, None))
        });
    store(env, name, width);
    env.set_declared_slot_type(name, slot_type);
    if let Some(class) = nominal { env.record_binding_class(name, &class); }
}

/// Scalar half of [`coerce_to_declared_type`]: only the unsigned widths.
/// Signed counterpart of [`coerce_to_declared_unsigned`]: a value bound to a
/// declared `i8`/`i16`/`i32`/`i64` (parameter, typed `val`) takes that width's
/// two's-complement value, as native lowering stores it. A `Value::UInt`
/// argument bound to an `i64` parameter used to stay unsigned, so `x - 10`
/// with `x = 5u64` wrapped to 18446744073709551611
/// (follow-up of 2026-10-30_seed_uint_scrutinee_never_matches_int_patterns.md),
/// and `val x: i32 = 3000000000` kept the i64
/// (follow-up of seed_i32_overflow_interp_vs_jit_divergence_2026-11-05.md).
/// An f64/f32 initializer honours the declared integer annotation exactly like
/// the explicit `as iN` cast (and the JIT path): truncate toward zero, then
/// narrow. Without this the RHS type won, so `var i: i64 = 0.0` stayed f64 and
/// `arr[i]` failed with "cannot index array with type 'f64'"
/// (engine_specs_spec_runner_interpreter_divergence_2026-09-16, shape 4).
pub(crate) fn coerce_to_declared_signed(value: Value, type_name: &str) -> Value {
    if let Some(f) = match &value {
        Value::Float(f) => Some(*f),
        Value::Float32(f) => Some(*f as f64),
        _ => None,
    } {
        let target = crate::semantics::NumericType::from_name(type_name).unwrap_or(crate::semantics::NumericType::I64);
        return match crate::semantics::cast_float_to_numeric(f, target) {
            crate::semantics::CastNumericResult::Int(v) => Value::Int(v),
            crate::semantics::CastNumericResult::Float(v) => Value::Float(v),
        };
    }
    let raw: i64 = match value {
        Value::Int(i) => i,
        Value::UInt { value, .. } => value as i64,
        other => return other,
    };
    Value::Int(match type_name {
        "i8" => raw as i8 as i64,
        "i16" => raw as i16 as i64,
        "i32" => raw as i32 as i64,
        _ => raw,
    })
}

/// Float half of [`coerce_to_declared_type`]: an `f32`-declared slot narrows a
/// `Value::Float` (e.g. an untyped literal or an `f64` intermediate) to
/// `Value::Float32`, and an `f64`-declared slot widens `Value::Float32`.
///
/// A `f64?` / `f32?` slot converts the value it holds, bare or in `Some`; an
/// absent value stays absent (seed_int_into_optional_float_reads_zero_2026-12-23).
pub(crate) fn coerce_to_declared_float(value: Value, ty: Option<&Type>) -> Value {
    match ty {
        Some(Type::Optional(inner)) if is_float_type(inner) => match value {
            Value::Enum {
                enum_name,
                variant,
                payload: Some(payload),
            } if enum_name == "Option" => Value::Enum {
                enum_name,
                variant,
                payload: Some(Box::new(coerce_to_declared_float(*payload, Some(inner)))),
            },
            other => coerce_to_declared_float(other, Some(inner)),
        },
        Some(Type::Generic { name, args }) if name == "Option" && args.len() == 1 && is_float_type(&args[0]) => {
            match value {
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(payload),
                } if enum_name == "Option" => Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(Box::new(coerce_to_declared_float(*payload, Some(&args[0])))),
                },
                other => coerce_to_declared_float(other, Some(&args[0])),
            }
        }
        Some(Type::Simple(name)) if name == "f32" => match value {
            Value::Int(i) => Value::Float32(i as f32),
            Value::UInt { value, .. } => Value::Float32(value as f32),
            Value::Float(f) => Value::Float32(f as f32),
            other => other,
        },
        Some(Type::Simple(name)) if name == "f64" => match value {
            Value::Int(i) => Value::Float(i as f64),
            Value::UInt { value, .. } => Value::Float(value as f64),
            Value::Float32(f) => Value::Float(f as f64),
            other => other,
        },
        _ => value,
    }
}

fn is_float_type(ty: &Type) -> bool {
    matches!(ty, Type::Simple(name) if name == "f64" || name == "f32")
}

fn is_unsigned_int_type(ty: &Type) -> bool {
    matches!(ty, Type::Simple(name) if matches!(name.as_str(), "u8" | "u16" | "u32" | "u64"))
}

fn is_signed_int_type(ty: &Type) -> bool {
    matches!(ty, Type::Simple(name) if matches!(name.as_str(), "i8" | "i16" | "i32" | "i64"))
}

fn coerce_to_declared_signed_optional(value: Value, inner: &Type) -> Value {
    let Type::Simple(type_name) = inner else {
        return value;
    };
    match value {
        Value::Nil => Value::Nil,
        Value::Enum {
            enum_name,
            variant,
            payload: Some(payload),
        } if enum_name == "Option" => Value::Enum {
            enum_name,
            variant,
            payload: Some(Box::new(coerce_to_declared_signed(*payload, type_name))),
        },
        Value::Enum { ref enum_name, .. } if enum_name == "Option" => value,
        other => coerce_to_declared_signed(other, type_name),
    }
}

pub(crate) fn coerce_to_declared_signed_type(value: Value, ty: Option<&Type>) -> Value {
    let resolved_ty = ty.map(super::resolve_declared_type_alias);
    let mut ty = resolved_ty.as_ref();
    while let Some(Type::Capability { inner, .. }) = ty {
        ty = Some(inner.as_ref());
    }
    match ty {
        Some(Type::Optional(inner)) if is_signed_int_type(inner) => {
            coerce_to_declared_signed_optional(value, inner)
        }
        Some(Type::Generic { name, args })
            if (name == "Option" || name == "Optional") && args.len() == 1 && is_signed_int_type(&args[0]) =>
        {
            coerce_to_declared_signed_optional(value, &args[0])
        }
        Some(Type::Simple(name)) if matches!(name.as_str(), "i8" | "i16" | "i32" | "i64") => {
            coerce_to_declared_signed(value, name)
        }
        _ => value,
    }
}

pub(crate) fn coerce_to_declared_unsigned(value: Value, ty: Option<&Type>) -> Value {
    let resolved_ty = ty.map(super::resolve_declared_type_alias);
    let mut ty = resolved_ty.as_ref();
    while let Some(Type::Capability { inner, .. }) = ty {
        ty = Some(inner.as_ref());
    }
    let type_name = match ty {
        Some(Type::Optional(inner)) if is_unsigned_int_type(inner) => {
            return match value {
                Value::Nil => Value::Nil,
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(payload),
                } if enum_name == "Option" => Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(Box::new(coerce_to_declared_unsigned(*payload, Some(inner)))),
                },
                Value::Enum { ref enum_name, .. } if enum_name == "Option" => value,
                other => coerce_to_declared_unsigned(other, Some(inner)),
            };
        }
        Some(Type::Generic { name, args })
            if (name == "Option" || name == "Optional") && args.len() == 1 && is_unsigned_int_type(&args[0]) =>
        {
            return match value {
                Value::Nil => Value::Nil,
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(payload),
                } if enum_name == "Option" => Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(Box::new(coerce_to_declared_unsigned(*payload, Some(&args[0])))),
                },
                Value::Enum { ref enum_name, .. } if enum_name == "Option" => value,
                other => coerce_to_declared_unsigned(other, Some(&args[0])),
            };
        }
        Some(Type::Simple(type_name)) => type_name,
        _ => return value,
    };
    let width: u8 = match type_name.as_str() {
        "u8" => 8,
        "u16" => 16,
        "u32" => 32,
        "u64" => 64,
        _ => return value,
    };
    match value {
        Value::Int(i) => super::expr::wrap_uint(i as u64, width),
        Value::UInt { value, .. } => super::expr::wrap_uint(value, width),
        // f64/f32 initialisers honour the declared width exactly like the
        // explicit `as uN` cast (and the JIT path); see the note on
        // [`coerce_to_declared_signed`].
        Value::Float(f) => float_to_declared_unsigned(f, width),
        Value::Float32(f) => float_to_declared_unsigned(f as f64, width),
        // Non-integers (e.g. object newtypes around u32) pass through.
        other => other,
    }
}

/// f64 half of the float arms of [`coerce_to_declared_unsigned`]: truncate
/// toward zero and mask to the declared width through the unified cast rules,
/// so an annotated binding converts identically to an explicit `as uN` cast.
fn float_to_declared_unsigned(f: f64, width: u8) -> Value {
    let target = match width {
        8 => crate::semantics::NumericType::U8,
        16 => crate::semantics::NumericType::U16,
        32 => crate::semantics::NumericType::U32,
        _ => crate::semantics::NumericType::U64,
    };
    let crate::semantics::CastNumericResult::Int(v) = crate::semantics::cast_float_to_numeric(f, target) else {
        unreachable!("integer cast target never yields a float result")
    };
    Value::UInt { value: v as u64, width }
}

/// Field half of [`coerce_to_declared_unsigned`]: a value stored into a class
/// or struct field whose DECLARED type is an unsigned width is coerced to
/// `Value::UInt` of that width, exactly as a `val x: u64 = ...` local is.
///
/// Both class-field stores — construction (`Hdr(magic: expr)`, defaults) and
/// assignment (`h.magic = expr`, `self.magic = expr`, `arr[i].magic = expr`,
/// `a.b.magic = expr`) — used to insert the raw `Value::Int`, so a `u64` field
/// holding a value >= 2^63 stayed a NEGATIVE `i64`. Comparing it with a `u64`
/// produced by a byte-parse (`Value::UInt`) then went through the mixed
/// `Int`/`UInt` ordering, where a negative `Int` is less than every `UInt`:
/// `p.module_hash == h.module_hash` was false for the same 64 bits
/// (`src/compiler/70.backend/linker/test/smf_layout_parity_spec.spl` 5/7).
/// Coercion at the declared-type boundary is the existing policy for every
/// other binding site (locals, consts, statics, args, returns); widening the
/// comparison instead would make `-1 == 0xFFFF_FFFF_FFFF_FFFF` true for
/// genuinely signed operands. Unknown class or field: the value passes
/// through unchanged (dynamic field, bitfield, or an un-registered class).
/// Bug: seed_interp_u64_field_store_not_coerced_2026-11-03 (bug_db.sdn); spec
/// test/01_unit/compiler/95.interp/interpreter/u64_field_store_coerces_to_declared_width_spec.spl
/// Coerce a value stored into a declared field (`decl.ty`) at an explicit
/// initialization or assignment site (`init = Some(expr)`), or an omitted
/// undefaulted slot (`init = None`).
///
/// Mirrors `coerce_let_value` for `bool` fields: when `init` is `.?`
/// (`Expr::ExistsCheck`), presence converts via `present_value_as_bool_arg`
/// (`nil -> false`, `Some/present -> true`); when `init` is another explicit
/// expression, `nil` and `Option` map to `bool` while leaving other payloads
/// and non-`bool` / `Option<...>` fields intact. When `init` is `None`,
/// omitted undefaulted `class` fields preserve `Value::Nil`.
fn coerce_field_value(value: Value, ty: &Type, init: Option<&Expr>) -> Value {
    let resolved = super::resolve_declared_type_alias(ty);
    let mut ty = &resolved;
    while let Type::Capability { inner, .. } = ty {
        ty = inner.as_ref();
    }
    let value = wrap_result_into_optional(open_present_option(value, Some(ty)), Some(ty));
    if init.is_some() {
        if matches!(init, Some(Expr::ExistsCheck(_))) {
            if let Some(b) = crate::interpreter::interpreter_call::present_value_as_bool_arg(&value, Some(ty)) {
                return b;
            }
        }
        if matches!(ty, Type::Simple(name) if name == "bool") {
            return match &value {
                Value::Nil => Value::Bool(false),
                Value::Enum { enum_name, variant, .. } if enum_name == "Option" => Value::Bool(variant == "Some"),
                _ => value,
            };
        }
    }
    match ty {
        Type::Array { element, size: None } if matches!(element.as_ref(), Type::Simple(name) if name == "u8") => {
            pack_u8_array(value)
        }
        Type::Array { element, .. } if has_coercible_slot_type(element) => {
            coerce_to_declared_array(value, element)
        }
        Type::Simple(name) if matches!(name.as_str(), "i8" | "i16" | "i32" | "i64") => {
            coerce_to_declared_signed(value, name)
        }
        Type::Optional(inner) if is_signed_int_type(inner) => coerce_to_declared_signed_optional(value, inner),
        _ => {
            let value = coerce_to_declared_unsigned(value, Some(ty));
            coerce_to_declared_float(value, Some(ty))
        }
    }
}

pub(crate) fn coerce_to_declared_field_init(
    class_name: &str,
    field: &str,
    value: Value,
    classes: &HashMap<String, Arc<ClassDef>>,
    init: Option<&Expr>,
) -> Value {
    match classes.get(class_name) {
        Some(class_def) => coerce_to_declared_field_init_of(class_def, field, value, init),
        None => value,
    }
}

pub(crate) fn coerce_to_declared_field(
    class_name: &str,
    field: &str,
    value: Value,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> Value {
    coerce_to_declared_field_init(class_name, field, value, classes, None)
}

/// [`coerce_to_declared_field`] with the class definition already in hand
/// (construction, where the picked `ClassDef` may be a same-name overload).
pub(crate) fn coerce_to_declared_field_init_of(
    class_def: &ClassDef,
    field: &str,
    value: Value,
    init: Option<&Expr>,
) -> Value {
    match class_def.fields.iter().find(|f| f.name == field) {
        Some(decl) => coerce_field_value(value, &decl.ty, init),
        None => value,
    }
}

pub(crate) fn coerce_to_declared_field_of(class_def: &ClassDef, field: &str, value: Value) -> Value {
    coerce_to_declared_field_init_of(class_def, field, value, None)
}

/// Class name of the object stored at `owner` (a class instance or object).
fn owner_class_name(env: &Env, owner: &super::place::Place) -> Option<String> {
    // `place_slot_ref` cannot borrow through a shared `ClassInstance` hop, so a
    // three-level `a.b.c.f = v` owner (`a.b.c`) resolved to None and the store
    // skipped u64 coercion. Walk owned values instead; a ClassInstance field
    // hop reads through `field()`.
    let mut slot = env.get(&owner.root)?.clone();
    for projection in &owner.projections {
        slot = match (&slot, projection) {
            (Value::ClassInstance(inst), super::place::Projection::Field(name)) => inst.field(name)?,
            _ => super::place::step_ref(&slot, projection)?.clone(),
        };
    }
    match &slot {
        Value::ClassInstance(inst) => Some(inst.class().to_string()),
        Value::Object { class, .. } => Some(class.clone()),
        _ => None,
    }
}

/// Coerce `value` for a store into the declared field `field_place` (a place
/// ending in `Field(f)`): the field's own declared unsigned width, or, when
/// `element` is true, the declared element type of a `[uN]` field
/// (`o.f[i] = v`). Unknown owner/field: unchanged. Covers the place-based
/// store paths (`a.b.f = v`, `arr[i].f = v`, `self.rows[i].f = v`) that
/// `write_place` serves.
fn coerce_store_at_field_place_init(
    env: &Env,
    field_place: &super::place::Place,
    element: bool,
    value: Value,
    classes: &HashMap<String, Arc<ClassDef>>,
    init: Option<&Expr>,
) -> Value {
    let Some((super::place::Projection::Field(field), owner_projs)) = field_place.projections.split_last() else {
        return value;
    };
    let owner = super::place::Place {
        root: field_place.root.clone(),
        root_instance: field_place.root_instance.clone(),
        projections: owner_projs.to_vec(),
    };
    let Some(class_name) = owner_class_name(env, &owner) else {
        return value;
    };
    if !element {
        return coerce_to_declared_field_init(&class_name, field, value, classes, init);
    }
    let Some(class_def) = classes.get(&class_name) else {
        return value;
    };
    match class_def.fields.iter().find(|f| &f.name == field).map(|f| &f.ty) {
        Some(Type::Array { element: elem, .. }) => coerce_field_value(value, elem.as_ref(), init),
        _ => value,
    }
}

/// [`coerce_store_at_field_place_init`] for a complete assignment-target place:
/// a trailing `Index` means an element store into the preceding field.
fn coerce_store_at_place_init(
    env: &Env,
    place: &super::place::Place,
    value: Value,
    classes: &HashMap<String, Arc<ClassDef>>,
    init: Option<&Expr>,
) -> Value {
    match place.projections.last() {
        Some(super::place::Projection::Field(_)) => {
            coerce_store_at_field_place_init(env, place, false, value, classes, init)
        }
        Some(super::place::Projection::Index(_)) => {
            let mut field_place = place.clone();
            field_place.projections.pop();
            coerce_store_at_field_place_init(env, &field_place, true, value, classes, init)
        }
        Some(super::place::Projection::Unwrap) | None => value,
    }
}

fn coerce_store_at_place(
    env: &Env,
    place: &super::place::Place,
    value: Value,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> Value {
    coerce_store_at_place_init(env, place, value, classes, None)
}

/// True for place expressions whose evaluation has no side effects, so
/// resolving them an extra time (only to read a declared type) is harmless.
/// An index must be a bound name or a literal: a nested index (`x[o[1]]`)
/// can dispatch a user `__getitem__`, which an extra resolution would run
/// again. (Today the receiver-first route guarded by `index_may_have_effects`
/// takes every such place first, so this keeps the predicate honest rather
/// than closing a live double run.) `resolve_place` only evaluates index
/// expressions and never reads through a receiver, so the receiver side
/// needs no further check.
/// Bug: doc/08_tracking/bug/seed_place_expr_nested_index_runs_getitem_twice_2026-12-01.md
fn is_pure_place_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Identifier(_) | Expr::Integer(_) => true,
        Expr::FieldAccess { receiver, .. } => is_pure_place_expr(receiver),
        Expr::Index { receiver, index } => {
            is_pure_place_expr(receiver)
                && matches!(
                    index.as_ref(),
                    Expr::Identifier(_) | Expr::Integer(_) | Expr::TypedInteger(..) | Expr::String(_) | Expr::Bool(_)
                )
        }
        _ => false,
    }
}

/// True when some index subexpression on the place path may run user code
/// (anything but an identifier or a literal). Only such places need the
/// receiver-first place route; side-effect-free paths keep their old route.
fn index_may_have_effects(expr: &Expr) -> bool {
    fn effect_free(index: &Expr) -> bool {
        matches!(
            index,
            Expr::Identifier(_) | Expr::Integer(_) | Expr::TypedInteger(..) | Expr::String(_) | Expr::Bool(_)
        )
    }
    match expr {
        Expr::FieldAccess { receiver, .. } => index_may_have_effects(receiver),
        Expr::Index { receiver, index } => !effect_free(index) || index_may_have_effects(receiver),
        _ => false,
    }
}

/// Zero element for an initializer-less `[T; N]` declaration.
pub(crate) fn fixed_array_zero_element(element: &Type) -> Value {
    match element {
        Type::Simple(t) if t == "bool" => Value::Bool(false),
        Type::Simple(t) if t.starts_with('i') || t.starts_with('u') => {
            coerce_to_declared_type(Value::Int(0), Some(element))
        }
        Type::Simple(t) if t == "f64" || t == "f32" => Value::Float(0.0),
        _ => Value::Nil,
    }
}

/// `var a: [T; N]` (no initializer) -> zero-filled `FixedSizeArray`, or `None`
/// when the declaration is not a sized array.
fn zero_filled_fixed_array_decl(
    let_stmt: &simple_parser::ast::LetStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Option<Value> {
    let ty = match (&let_stmt.ty, &let_stmt.pattern) {
        (Some(ty), _) => ty,
        (None, simple_parser::ast::Pattern::Typed { ty, .. }) => ty,
        _ => return None,
    };
    let Type::Array { element, size: Some(size_expr) } = ty else {
        return None;
    };
    let Ok(Value::Int(n)) = evaluate_expr(size_expr, env, functions, classes, enums, impl_methods) else {
        return None;
    };
    if n < 0 {
        return None;
    }
    Some(Value::FixedSizeArray {
        size: n as usize,
        data: vec![fixed_array_zero_element(element); n as usize],
    })
}

/// Declared named-type default for an initializer-less `var`/`val` (see
/// `class_instantiation::noinit_named_type_default`).
pub(crate) fn noinit_named_type_default_decl(
    let_stmt: &simple_parser::ast::LetStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Option<Value> {
    let ty = match (&let_stmt.ty, &let_stmt.pattern) {
        (Some(ty), _) => ty,
        (None, simple_parser::ast::Pattern::Typed { ty, .. }) => ty,
        _ => return None,
    };
    super::interpreter_call::noinit_named_type_default(
        ty, env, functions, classes, enums, impl_methods,
    )
}

fn pack_u8_array(value: Value) -> Value {
    let Value::Array(data) = &value else {
        return value;
    };
    let mut bytes = Vec::with_capacity(data.len());
    for element in data.iter() {
        let element = match element {
            Value::Enum {
                enum_name,
                variant,
                payload: Some(inner),
            } if enum_name == "Option" && variant == "Some" => inner.as_ref(),
            other => other,
        };
        match element {
            // Truncate numeric elements to u8 (modulo 256), matching
            // `coerce_to_declared_unsigned` for scalar `u8` and `[u16]`/`[u32]`
            // element-by-element coercion. Non-numeric values bail out unchanged.
            Value::UInt { value: byte, .. } => bytes.push(*byte as u8),
            Value::Int(byte) => bytes.push(*byte as u8),
            Value::Float(f) => {
                let crate::semantics::CastNumericResult::Int(v) =
                    crate::semantics::cast_float_to_numeric(*f, crate::semantics::NumericType::U8)
                else {
                    return value;
                };
                bytes.push(v as u8);
            }
            Value::Float32(f) => {
                let crate::semantics::CastNumericResult::Int(v) =
                    crate::semantics::cast_float_to_numeric(*f as f64, crate::semantics::NumericType::U8)
                else {
                    return value;
                };
                bytes.push(v as u8);
            }
            _ => return value,
        }
    }
    Value::ByteArray(Arc::new(bytes))
}

/// Check if the watchdog timeout has been exceeded (single atomic load, negligible overhead).
macro_rules! check_timeout {
    () => {
        if crate::interpreter::is_timeout_exceeded() {
            return Err(CompileError::TimeoutExceeded {
                timeout_secs: crate::interpreter::timeout_limit_secs(),
            });
        }
    };
}

/// Env key of the block-local enums visible in a scope: a shared `Value::Dict`
/// from enum name to its static group (a `Value::Dict` from static name to the
/// static). Not a valid identifier, so no program can name it.
pub(crate) const BLOCK_ENUMS: &str = "\u{1}block_enums";

/// Bind an enum declared in a function body or block into the scope's
/// [`BLOCK_ENUMS`] table. Its statics never enter the module-wide function
/// table: under the bare `Enum__m` they clobbered a module-level enum's
/// statics and another scope's same-named enum, and outlived the scope.
/// `Enum.m(..)` and `Enum__m(..)` resolve them with one env lookup and run
/// them like a module static, in a frame that carries only the declaring
/// scope's lexical block-enum table ([`block_enum_frame`]); see
/// [`block_enum_static`].
///
/// An enum without statics is bound with an empty group: an explicit shadow
/// entry, so lookup stops at the innermost declaration instead of reaching an
/// outer block enum or the module enum of the same name ([`block_enum_visible`]).
pub(crate) fn bind_block_enum_statics(e: &simple_parser::ast::EnumDef, env: &mut Env) {
    let first = e.methods.iter().find(|m| is_enum_static(m));
    if env.is_local(BLOCK_ENUMS) {
        if let Some(Value::Dict(table)) = env.get(BLOCK_ENUMS) {
            if let Some(Value::Dict(group)) = table.get(&e.name) {
                let bound = match first {
                    Some(first) => {
                        matches!(group.get(&first.name), Some(Value::Function { def, .. }) if def.span == first.span)
                    }
                    None => group.is_empty(),
                };
                if bound && env.block_enum_def(&e.name).is_some_and(|d| d.span == e.span) {
                    return;
                }
            }
        }
    }
    let mut outer_table = match env.get(BLOCK_ENUMS) {
        Some(Value::Dict(table)) => (**table).clone(),
        _ => crate::value::DictMap::default(),
    };
    outer_table.shift_remove(&e.name);
    let outer_defs = env
        .block_enum_defs_snapshot()
        .map(|defs| {
            let mut m = (*defs).clone();
            m.remove(&e.name);
            Arc::new(m)
        })
        .filter(|m| !m.is_empty());
    let outer_env = if outer_table.is_empty() && outer_defs.is_none() {
        Env::shared_empty()
    } else {
        let mut frame = block_enum_frame(&Arc::new(outer_table.clone()));
        frame.set_block_enum_defs(outer_defs.clone());
        Arc::new(frame)
    };
    let group: crate::value::DictMap = e
        .methods
        .iter()
        .filter(|method| is_enum_static(method))
        .map(|method| {
            let member = Value::Function {
                name: format!("{}__{}", e.name, method.name),
                def: Arc::new(FunctionDef { is_static: true, ..method.clone() }),
                captured_env: Arc::clone(&outer_env),
            };
            (method.name.clone(), member)
        })
        .collect();
    let group_arc = Arc::new(group);
    let mut table = outer_table.clone();
    table.insert(e.name.clone(), Value::Dict(Arc::clone(&group_arc)));
    env.mark_local(BLOCK_ENUMS);
    env.insert_str(BLOCK_ENUMS, Value::Dict(Arc::new(table)));
    let def_arc = Arc::new(e.clone());
    env.insert_block_enum_def(e.name.clone(), Arc::clone(&def_arc));
    if let Some(cell) = env.block_enum_cell().cloned() {
        let outer_table_opt = (!outer_table.is_empty()).then(|| Arc::new(outer_table));
        if let Ok(mut guard) = cell.write() {
            guard.ready.insert(e.name.clone(), (def_arc, group_arc, outer_table_opt, outer_defs));
        }
    }
}

/// Execute a block-local `enum` declaration statement: registers variants in
/// thread-local `BLOCK_SCOPED_ENUMS` (and `GLOBAL_ENUMS` when `register_global`
/// is set for block-closure `it` bodies), binds `EnumName` in `env`, and binds
/// its lexical statics / ready state.
pub(crate) fn exec_block_enum_decl(e: &simple_parser::ast::EnumDef, env: &mut Env, register_global: bool) {
    let def_arc = Arc::new(e.clone());
    crate::interpreter::insert_block_scoped_enum(e.name.clone(), Arc::clone(&def_arc));
    if register_global {
        crate::interpreter::insert_block_global_enum(e.name.clone(), def_arc);
    }
    env.insert(
        e.name.clone(),
        Value::EnumType {
            enum_name: e.name.clone(),
        },
    );
    bind_block_enum_statics(e, env);
}

/// A method of an enum that is called on the enum, not on a value.
pub(crate) fn is_enum_static(method: &FunctionDef) -> bool {
    method.is_static || !method.params.iter().any(|p| p.name == "self")
}

/// The callee frame seed of a block-enum static: the block-enum table of its
/// declaring lexical scope, and nothing else (a module static's frame starts
/// empty).
pub(crate) fn block_enum_frame(table: &Arc<crate::value::DictMap>) -> Env {
    let mut frame = Env::new();
    frame.mark_local(BLOCK_ENUMS);
    frame.insert_str(BLOCK_ENUMS, Value::Dict(Arc::clone(table)));
    frame
}

type ReadyBlockEnumEntry = (
    Arc<simple_parser::ast::EnumDef>,
    Arc<crate::value::DictMap>,
    Option<Arc<crate::value::DictMap>>,
    Option<Arc<HashMap<String, Arc<simple_parser::ast::EnumDef>>>>,
);

fn block_enum_ready_in_cell(env: &Env, name: &str) -> Option<ReadyBlockEnumEntry> {
    let mut cur = env.block_enum_cell().cloned();
    while let Some(cell_arc) = cur {
        let Ok(cell) = cell_arc.read() else {
            break;
        };
        if cell.declared.contains(name) {
            return cell.ready.get(name).cloned();
        }
        cur = cell.parent.clone();
    }
    None
}

/// True when `name` is a block-local enum declared in the active lexical
/// block chain whose `enum` statement has not yet executed (TDZ).
pub(crate) fn block_enum_uninitialized(env: &Env, name: &str) -> bool {
    let mut cur = env.block_enum_cell().cloned();
    while let Some(cell_arc) = cur {
        let Ok(cell) = cell_arc.read() else {
            break;
        };
        if cell.declared.contains(name) {
            return !cell.ready.contains_key(name);
        }
        cur = cell.parent.clone();
    }
    false
}

/// Error raised when a block-local enum is referenced before its declaration
/// statement has executed.
pub(crate) fn block_enum_uninitialized_error(name: &str) -> CompileError {
    CompileError::semantic(format!("block-local enum `{name}` used before its declaration"))
}

/// For a mangled `Enum__m` name, returns `Some(Enum)` if `Enum` is an
/// uninitialized block-local enum in `env`.
pub(crate) fn block_enum_uninitialized_named<'a>(env: &Env, name: &'a str) -> Option<&'a str> {
    if env.block_enum_cell().is_none() {
        return None;
    }
    name.match_indices("__")
        .map(|(at, _)| &name[..at])
        .find(|enum_name| block_enum_uninitialized(env, enum_name))
}

/// The lexical `EnumDef` of a visible block-local enum `name` in `env`.
pub(crate) fn block_enum_def_in_scope(env: &Env, name: &str) -> Option<Arc<simple_parser::ast::EnumDef>> {
    if block_enum_uninitialized(env, name) {
        return None;
    }
    env.block_enum_def(name)
        .or_else(|| block_enum_ready_in_cell(env, name).map(|(def, _, _, _)| def))
}

/// Whether `env` sees an initialized block-local enum named `name`, with or
/// without statics (an enum without statics is an empty shadow entry).
pub(crate) fn block_enum_visible(env: &Env, name: &str) -> bool {
    if block_enum_uninitialized(env, name) {
        return false;
    }
    (env.is_local(BLOCK_ENUMS) && matches!(env.get(BLOCK_ENUMS), Some(Value::Dict(table)) if table.contains_key(name)))
        || block_enum_ready_in_cell(env, name).is_some()
}

fn block_enum_static_with_defs(
    env: &Env,
    enum_name: &str,
    method: &str,
) -> Option<(
    Arc<FunctionDef>,
    Arc<crate::value::DictMap>,
    Option<Arc<HashMap<String, Arc<simple_parser::ast::EnumDef>>>>,
)> {
    if block_enum_uninitialized(env, enum_name) {
        return None;
    }
    if env.is_local(BLOCK_ENUMS) {
        if let Some(Value::Dict(table)) = env.get(BLOCK_ENUMS) {
            if let Some(Value::Dict(group)) = table.get(enum_name) {
                if let Some(Value::Function { def, captured_env, .. }) = group.get(method) {
                    let lexical_table = match captured_env.get(BLOCK_ENUMS) {
                        Some(Value::Dict(outer)) if !outer.is_empty() => {
                            let mut merged = (**outer).clone();
                            merged.insert(enum_name.to_string(), Value::Dict(Arc::clone(group)));
                            Arc::new(merged)
                        }
                        _ if table.len() == 1 => Arc::clone(table),
                        _ => {
                            let mut only_self = crate::value::DictMap::default();
                            only_self.insert(enum_name.to_string(), Value::Dict(Arc::clone(group)));
                            Arc::new(only_self)
                        }
                    };
                    let mut lexical_defs = captured_env
                        .block_enum_defs_snapshot()
                        .map(|m| (*m).clone())
                        .unwrap_or_default();
                    if let Some(self_def) = block_enum_def_in_scope(env, enum_name) {
                        lexical_defs.insert(enum_name.to_string(), self_def);
                    }
                    let defs_opt = (!lexical_defs.is_empty()).then(|| Arc::new(lexical_defs));
                    return Some((Arc::clone(def), lexical_table, defs_opt));
                }
                return None;
            }
        }
    }
    let (self_def, group, outer_table_opt, outer_defs_opt) = block_enum_ready_in_cell(env, enum_name)?;
    let Value::Function { def, .. } = group.get(method)? else {
        return None;
    };
    let mut merged = outer_table_opt.as_deref().cloned().unwrap_or_default();
    merged.insert(enum_name.to_string(), Value::Dict(Arc::clone(&group)));
    let mut lexical_defs = outer_defs_opt.as_deref().cloned().unwrap_or_default();
    lexical_defs.insert(enum_name.to_string(), self_def);
    Some((Arc::clone(def), Arc::new(merged), Some(Arc::new(lexical_defs))))
}

/// The static `method` of the block-local enum `enum_name` visible from `env`,
/// with the declaring scope's block-enum table its frame starts from.
pub(crate) fn block_enum_static(
    env: &Env,
    enum_name: &str,
    method: &str,
) -> Option<(Arc<FunctionDef>, Arc<crate::value::DictMap>)> {
    block_enum_static_with_defs(env, enum_name, method).map(|(def, table, _)| (def, table))
}

/// [`block_enum_static`] paired with a ready-to-run lexical callee frame
/// carrying both the declaring scope's `BLOCK_ENUMS` table and its
/// `block_enum_defs`.
pub(crate) fn block_enum_static_frame(env: &Env, enum_name: &str, method: &str) -> Option<(Arc<FunctionDef>, Env)> {
    let (def, table, defs) = block_enum_static_with_defs(env, enum_name, method)?;
    let mut frame = block_enum_frame(&table);
    frame.set_block_enum_defs(defs);
    Some((def, frame))
}

/// The enum of a mangled `Enum__m` name whose block-local declaration is
/// visible from `env`: the name is masked, so it must not reach a module `Enum__m`.
pub(crate) fn block_enum_masked_named<'a>(env: &Env, name: &'a str) -> Option<(&'a str, &'a str)> {
    if !env.is_local(BLOCK_ENUMS) && env.block_enum_cell().is_none() {
        return None;
    }
    name.match_indices("__")
        .map(|(at, _)| (&name[..at], &name[at + 2..]))
        .find(|(enum_name, _)| block_enum_visible(env, enum_name))
}

/// [`block_enum_static`] for a mangled `Enum__m` name. Every `__` is tried as
/// the separator, so an enum or static whose own name contains `__` resolves.
pub(crate) fn block_enum_static_named(env: &Env, name: &str) -> Option<(Arc<FunctionDef>, Arc<crate::value::DictMap>)> {
    if !env.is_local(BLOCK_ENUMS) && env.block_enum_cell().is_none() {
        return None;
    }
    name.match_indices("__")
        .find_map(|(at, _)| block_enum_static(env, &name[..at], &name[at + 2..]))
}

/// [`block_enum_static_frame`] for a mangled `Enum__m` name.
pub(crate) fn block_enum_static_frame_named(env: &Env, name: &str) -> Option<(Arc<FunctionDef>, Env)> {
    if !env.is_local(BLOCK_ENUMS) && env.block_enum_cell().is_none() {
        return None;
    }
    name.match_indices("__")
        .find_map(|(at, _)| block_enum_static_frame(env, &name[..at], &name[at + 2..]))
}

/// Fail if `pattern` qualifies an enum variant (`Enum.Variant`) with a
/// block-local enum declared in the current block whose declaration has not yet
/// run.
pub(crate) fn check_pattern_uninitialized_block_enum(
    pattern: &simple_parser::ast::Pattern,
    env: &Env,
) -> Result<(), CompileError> {
    if env.block_enum_cell().is_none() {
        return Ok(());
    }
    use simple_parser::ast::Pattern;
    match pattern {
        Pattern::Enum { name, payload, .. } => {
            if name != "_" && block_enum_uninitialized(env, name) {
                return Err(block_enum_uninitialized_error(name));
            }
            if let Some(sub) = payload {
                for p in sub {
                    check_pattern_uninitialized_block_enum(p, env)?;
                }
            }
        }
        Pattern::Or(alts) | Pattern::Tuple(alts) | Pattern::Array(alts) => {
            for p in alts {
                check_pattern_uninitialized_block_enum(p, env)?;
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                check_pattern_uninitialized_block_enum(p, env)?;
            }
        }
        Pattern::Typed { pattern: inner, .. } => check_pattern_uninitialized_block_enum(inner, env)?,
        _ => {}
    }
    Ok(())
}

pub(crate) fn exec_node(
    node: &Node,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    // Catch statement-level hangs (module init, deep call chains).
    check_timeout!();

    // COVERAGE: Record line execution for this statement
    if super::coverage_helpers::is_coverage_enabled() {
        record_node_coverage(node);
    }

    // DEBUG: Check if debugger wants to pause at this statement
    if debug::is_debug_active_fast() {
        if let Some((file, line, _col)) = extract_node_location(node) {
            let mut ds = debug::debug_state();
            if ds.active {
                let line32 = line as u32;
                ds.update_top_frame_location(line32, 0);
                if ds.should_stop(&file, line32) {
                    // Capture locals from current env for inspection
                    let locals: Vec<(String, String, String)> = env
                        .iter()
                        .take(50)
                        .map(|(k, v)| (k.clone(), format!("{:?}", v), v.type_name().to_string()))
                        .collect();
                    ds.set_top_frame_locals(locals);
                    ds.step_mode = debug::StepMode::Continue;
                }
            }
        }
    }

    match node {
        Node::Bitfield(bitfield) => {
            super::register_bitfield(bitfield);
            Ok(Control::Next)
        }
        Node::Let(let_stmt) => {
            if let Some(message) = crate::impl_duplicate_check::interpreted_let_literal_mismatch(let_stmt) {
                return Err(CompileError::semantic(message));
            }
            if let Some(value_expr) = &let_stmt.value {
                // Validate unit type annotation if present
                // Type can come from either let_stmt.ty OR from a typed pattern (x: Type)
                // Borrowed, not cloned: this runs on EVERY execution of the
                // statement (per loop iteration), and a generic annotation such
                // as `Dict<text, i64>` is a Vec plus several Strings to clone.
                let type_annotation: Option<&Type> = match &let_stmt.ty {
                    Some(ty) => Some(ty),
                    None => match &let_stmt.pattern {
                        simple_parser::ast::Pattern::Typed { ty, .. } => Some(ty),
                        _ => None,
                    },
                };
                // Handle method calls on objects - need to persist mutations to self
                let _expected_target_guard = super::push_expected_target_type(type_annotation.cloned());
                let (value, update) =
                    handle_method_call_with_self_update(value_expr, env, functions, classes, enums, impl_methods)?;
                drop(_expected_target_guard);
                if let Some((obj_name, new_self)) = update {
                    env.insert(obj_name, new_self);
                }

                // Move semantics for unique pointers:
                // If binding a unique pointer from a simple identifier, mark source as moved
                if matches!(value, Value::Unique(_)) {
                    if let Some(source_name) = get_identifier_name(value_expr) {
                        mark_as_moved(source_name);
                    }
                }

                // Handle suspension operator (~=): await futures and promises
                let value = if let_stmt.is_suspend {
                    await_value(value)?
                } else {
                    value
                };

                // Helper to extract variable name for error messages
                let get_var_name = |pattern: &simple_parser::ast::Pattern| -> String {
                    match pattern {
                        simple_parser::ast::Pattern::Identifier(name) => name.clone(),
                        simple_parser::ast::Pattern::MutIdentifier(name) => name.clone(),
                        simple_parser::ast::Pattern::Typed { pattern, .. } => match pattern.as_ref() {
                            simple_parser::ast::Pattern::Identifier(name) => name.clone(),
                            simple_parser::ast::Pattern::MutIdentifier(name) => name.clone(),
                            _ => "<pattern>".to_string(),
                        },
                        _ => "<pattern>".to_string(),
                    }
                };
                // A function/type value can never be an enum value: twin of
                // the HIR typed-`val` check (reject_callable_for_enum_slot).
                // Bug: match_on_callable_scrutinee_silently_takes_first_arm_2026-11-14
                if let Some(e) =
                    crate::interpreter::interpreter_call::reject_callable_for_enum_param(&value, type_annotation, enums)
                {
                    return Err(CompileError::semantic_with_context(
                        format!("type mismatch: binding `{}` {}", get_var_name(&let_stmt.pattern), e),
                        crate::error::ErrorContext::new()
                            .with_code(crate::error::codes::TYPE_MISMATCH)
                            .with_help("bind a variant of the enum; a function or type value can never be an enum value"),
                    ));
                }
                // Validate and constrain value based on type annotation
                reject_absent_accessor_into_plain(&value, type_annotation, let_stmt.value.as_ref())?;
                let value = open_present_option(value, type_annotation);
                let value = match type_annotation {
                    // `bool` locals take `.?` presence (see `coerce_to_declared_type`).
                    Some(ty @ Type::Simple(type_name)) if matches!(type_name.as_str(), "bool" | "f64" | "f32") => {
                        coerce_let_value(value, Some(ty), let_stmt.value.as_ref())
                    }
                    // Coerce to Value::UInt when the annotation is an unsigned integer type
                    // so subsequent arithmetic on the bound variable applies modulo-2^width
                    // wrap. See doc/08_tracking/bug/interpreter_u32_wrap_subtraction_2026-05-01.md.
                    Some(ty @ Type::Simple(type_name))
                        if matches!(type_name.as_str(), "u8" | "u16" | "u32" | "u64") =>
                    {
                        coerce_to_declared_unsigned(value, Some(ty))
                    }
                    Some(Type::Simple(type_name)) if matches!(type_name.as_str(), "i8" | "i16" | "i32" | "i64") => {
                        coerce_to_declared_signed(value, type_name)
                    }
                    // `[u8]` bindings get packed byte storage (see
                    // `coerce_to_declared_type`).
                    Some(ty @ Type::Array { size: None, .. }) => coerce_to_declared_type(value, Some(ty)),
                    Some(Type::Simple(type_name)) if is_unit_type(type_name) => {
                        if let Err(e) = validate_unit_type(&value, type_name) {
                            let var_name = get_var_name(&let_stmt.pattern);
                            return Err(crate::error::factory::let_binding_failed(&var_name, &e));
                        }
                        value
                    }
                    Some(Type::UnitWithRepr { name, constraints, .. }) => {
                        // Validate and apply unit type constraints (range, overflow behavior)
                        match validate_unit_constraints(value, name, constraints) {
                            Ok(constrained_value) => constrained_value,
                            Err(e) => {
                                let var_name = get_var_name(&let_stmt.pattern);
                                return Err(crate::error::factory::let_binding_failed(&var_name, &e));
                            }
                        }
                    }
                    Some(Type::Array {
                        element,
                        size: Some(size_expr),
                    }) => {
                        // Fixed-size array: [T; N]
                        // Evaluate the size expression to get a concrete integer
                        let size_value = evaluate_expr(size_expr, env, functions, classes, enums, impl_methods)?;
                        let size = match size_value {
                            Value::Int(n) if n >= 0 => n as usize,
                            _ => {
                                let var_name = get_var_name(&let_stmt.pattern);
                                return Err(CompileError::semantic(format!(
                                    "Fixed-size array size must be a non-negative integer, got {:?}",
                                    size_value
                                )));
                            }
                        };

                        // Convert Array to FixedSizeArray
                        match value {
                            Value::Array(arc_data) => {
                                if arc_data.len() != size {
                                    let var_name = get_var_name(&let_stmt.pattern);
                                    return Err(CompileError::semantic(format!(
                                        "Fixed-size array `{}` size mismatch: expected {}, got {}",
                                        var_name,
                                        size,
                                        arc_data.len()
                                    )));
                                }
                                let data = Arc::unwrap_or_clone(arc_data).into_vec();
                                let fixed = Value::FixedSizeArray { size, data };
                                if has_coercible_slot_type(element) {
                                    coerce_to_declared_array(fixed, element)
                                } else {
                                    fixed
                                }
                            }
                            _ => {
                                let var_name = get_var_name(&let_stmt.pattern);
                                return Err(CompileError::semantic(format!(
                                    "Expected array for fixed-size array binding `{}`, got {:?}",
                                    var_name, value
                                )));
                            }
                        }
                    }
                    _ => coerce_let_value(value, type_annotation, let_stmt.value.as_ref()),
                };

                // Coerce to TraitObject if type annotation is `dyn Trait`
                let value = if let Some(Type::DynTrait(trait_name)) = &let_stmt.ty {
                    Value::TraitObject {
                        trait_name: trait_name.clone(),
                        inner: Box::new(value),
                    }
                } else {
                    value
                };
                // Record the binding's declared narrow SIGNED width (i8/i16/i32)
                // beside the value: `Value::Int` carries no width, and
                // `impl Trait for i32` dispatch on `y.m()` keys on the static
                // type exactly as the pure-Simple resolver does
                // (`CowEnv::declared_int_widths`). A `val w = x as i32` takes the
                // cast's target; any other re-declaration clears the entry.
                record_let_declared_width(let_stmt, env, functions, classes);
                let is_mutable = let_stmt.mutability.is_mutable();
                bind_pattern_value(&let_stmt.pattern, value, is_mutable, env);
            } else {
                if let Some(value) =
                    zero_filled_fixed_array_decl(let_stmt, env, functions, classes, enums, impl_methods)
                {
                    // `var a: [T; N]` with no initializer is zero-filled storage, the
                    // same as the module evaluator's binding. Imported non-std
                    // modules are flattened into the entry program and reach their
                    // module-level `var`s here, so without this the name was never
                    // bound ("variable `q_active` not found",
                    // os_namespace_uninitialized_array_module_var_not_found_2026-08-02).
                    let is_mutable = let_stmt.mutability.is_mutable();
                    bind_pattern_value(&let_stmt.pattern, value, is_mutable, env);
                } else if let Some(value) =
                    noinit_named_type_default_decl(let_stmt, env, functions, classes, enums, impl_methods)
                {
                    // `var g: SomeEnum` / `var g: SomeClass` with no initializer
                    // (owner decision 2026-11-09): first variant / default
                    // construction, never nil (bug
                    // noinit_module_var_nonlocal_type_nil_fallback_needs_hir_zero_2026-11-09).
                    let is_mutable = let_stmt.mutability.is_mutable();
                    bind_pattern_value(&let_stmt.pattern, value, is_mutable, env);
                } else if strict_mem_enabled() {
                    // strict-mem (plan M5 §2): an initializer-less `let` binds no
                    // value at all today — the name is indistinguishable from one
                    // never declared, so a read can silently shadow-miss into an
                    // unrelated enclosing/global/function binding. Mark the
                    // pattern's name(s) uninit (no overlay entry) so a strict-mode
                    // read traps before that fallback cascade runs.
                    visit_pattern_binding_names(&let_stmt.pattern, &mut |name| {
                        env.mark_uninit(name);
                    });
                }
                record_let_declared_width(let_stmt, env, functions, classes);
            }
            Ok(Control::Next)
        }
        Node::Const(const_stmt) => {
            crate::impl_duplicate_check::check_declared_integer_literal(const_stmt.ty.as_ref(), &const_stmt.value)
                .map_err(CompileError::semantic)?;
            // E1024 - Const Eval Failed
            let value =
                evaluate_expr(&const_stmt.value, env, functions, classes, enums, impl_methods).map_err(|e| {
                    let ctx = ErrorContext::new()
                        .with_code(codes::CONST_EVAL_FAILED)
                        .with_help("constant expressions must be evaluable at compile time")
                        .with_note(format!(
                            "error occurred while evaluating constant `{}`",
                            const_stmt.name
                        ));
                    CompileError::semantic_with_context(
                        format!("failed to evaluate constant `{}`: {}", const_stmt.name, e),
                        ctx,
                    )
                })?;
            let value = coerce_to_declared_type(value, const_stmt.ty.as_ref());
            env.insert(const_stmt.name.clone(), value);
            crate::interpreter::const_trace("node_exec:const-insert", &const_stmt.name);
            CONST_NAMES.with(|cell| cell.borrow_mut().insert(const_stmt.name.clone()));
            Ok(Control::Next)
        }
        Node::Static(static_stmt) => {
            crate::impl_duplicate_check::check_declared_integer_literal(static_stmt.ty.as_ref(), &static_stmt.value)
                .map_err(CompileError::semantic)?;
            let value = evaluate_expr(&static_stmt.value, env, functions, classes, enums, impl_methods)?;
            let value = coerce_to_declared_type(value, static_stmt.ty.as_ref());
            env.insert(static_stmt.name.clone(), value);
            if !static_stmt.mutability.is_mutable() {
                crate::interpreter::const_trace("node_exec:static-insert", &static_stmt.name);
                CONST_NAMES.with(|cell| cell.borrow_mut().insert(static_stmt.name.clone()));
            }
            Ok(Control::Next)
        }
        Node::Assignment(assign) if assign.op == AssignOp::Assign => {
            let _clear_expected = super::push_expected_target_type(None);
            exec_assignment(assign, env, functions, classes, enums, impl_methods)
        }
        // Handle augmented assignments (+=, -=, *=, /=) and suspension variants (~+=, ~-=, etc.)
        Node::Assignment(assign) => {
            let _clear_expected = super::push_expected_target_type(None);
            exec_augmented_assignment(assign, env, functions, classes, enums, impl_methods)
        }
        Node::If(if_stmt) => exec_if(if_stmt, env, functions, classes, enums, impl_methods),
        Node::While(while_stmt) => exec_while(while_stmt, env, functions, classes, enums, impl_methods),
        Node::Loop(loop_stmt) => exec_loop(loop_stmt, env, functions, classes, enums, impl_methods),
        Node::For(for_stmt) => exec_for(for_stmt, env, functions, classes, enums, impl_methods),
        Node::Return(ret) => {
            if let Some(expr) = &ret.value {
                let fn_ret_ty = super::current_fn_return_type();
                crate::impl_duplicate_check::check_declared_integer_literal(fn_ret_ty.as_ref(), expr)
                    .map_err(CompileError::semantic)?;
            }
            let value = if let Some(expr) = &ret.value {
                let _expected_guard = super::push_expected_target_type(super::current_fn_return_type());
                // Handle method calls on objects - need to persist mutations to self
                let (val, update) =
                    handle_method_call_with_self_update(expr, env, functions, classes, enums, impl_methods)?;
                drop(_expected_guard);
                if let Some((name, new_self)) = update {
                    env.insert(name, new_self);
                }
                val
            } else {
                Value::Nil
            };
            Ok(Control::Return(value))
        }
        Node::Break(b) => {
            let value = if let Some(expr) = &b.value {
                Some(evaluate_expr(expr, env, functions, classes, enums, impl_methods)?)
            } else {
                None
            };
            Ok(Control::Break(value, b.label.clone()))
        }
        Node::Continue(c) => Ok(Control::Continue(c.label.clone())),
        Node::Assert(assert_stmt) => {
            // A bare `assert <cond>` inside a plain `fn` body reaches this
            // executor.  Without this arm it fell through to the catch-all at the
            // bottom of `exec_node` and did nothing at all — silently inert, so a
            // violated in-language contract check simply continued.  The
            // block-closure executors (`interpreter_call/block_execution.rs`) had
            // the same hole for lambda / BDD `it`-block bodies.
            let condition_value = evaluate_expr(&assert_stmt.condition, env, functions, classes, enums, impl_methods)?;
            if !is_condition_present(&assert_stmt.condition, &condition_value) {
                return Err(assert_stmt_failure(assert_stmt, &condition_value));
            }
            Ok(Control::Next)
        }
        Node::Pass(_) => Ok(Control::Next), // No-op, just continue to next statement
        Node::Defer(defer_stmt) => {
            // Defer statement: queue the body for execution when the current scope exits
            // The body is converted to a Block and queued via the tail injection mechanism
            use simple_parser::ast::{Block, DeferBody};
            use crate::r#macro::queue_tail_injection;

            let block = match &defer_stmt.body {
                DeferBody::Expr(expr) => {
                    // Convert single expression to a block with one statement
                    Block {
                        span: defer_stmt.span,
                        statements: vec![Node::Expression(expr.clone())],
                    }
                }
                DeferBody::Block(block) => block.clone(),
            };

            queue_tail_injection(block);
            Ok(Control::Next)
        }
        Node::ErrDefer(_errdefer_stmt) => {
            // Errdefer: only runs when scope exits with error.
            // In the Rust bootstrap interpreter, errdefer is registered but
            // error-conditional execution is handled by the Simple self-hosted compiler.
            // For bootstrap, treat as no-op (the self-hosted interpreter has full support).
            Ok(Control::Next)
        }
        Node::Guard(guard_stmt) => {
            // Guard clause: ? condition -> result
            // If condition is Some and true, or if condition is None (else), return the result
            let should_return = match &guard_stmt.condition {
                Some(cond_expr) => {
                    let _clear_cond = super::push_expected_target_type(None);
                    let cond = evaluate_expr(cond_expr, env, functions, classes, enums, impl_methods)?;
                    // `is_condition_present` (not plain `.truthy()`): see its
                    // doc comment in `interpreter_control.rs` -- an `.?`
                    // condition's presence must not be re-decided from the
                    // payload's truthiness (the "0 is falsy" landmine).
                    is_condition_present(cond_expr, &cond)
                }
                None => true, // `? else -> result` always matches
            };
            if should_return {
                let fn_ret_ty = super::current_fn_return_type();
                crate::impl_duplicate_check::check_declared_integer_literal(fn_ret_ty.as_ref(), &guard_stmt.result)
                    .map_err(CompileError::semantic)?;
                let _expected_guard = super::push_expected_target_type(fn_ret_ty);
                let result = evaluate_expr(&guard_stmt.result, env, functions, classes, enums, impl_methods)?;
                Ok(Control::Return(result))
            } else {
                Ok(Control::Next)
            }
        }
        Node::Match(match_stmt) => exec_match(match_stmt, env, functions, classes, enums, impl_methods),
        Node::Context(ctx_stmt) => exec_context(ctx_stmt, env, functions, classes, enums, impl_methods),
        Node::With(with_stmt) => exec_with(with_stmt, env, functions, classes, enums, impl_methods),
        Node::Expression(expr) => {
            let _clear_expected = super::push_expected_target_type(None);
            if let Expr::UnsafeBlock(nodes, _) = expr {
                let (flow, _) = super::exec_unsafe_block(nodes, env, functions, classes, enums, impl_methods)?;
                return Ok(flow);
            }
            if let Expr::FunctionalUpdate { target, method, args } = expr {
                if let Some((name, new_value)) =
                    handle_functional_update(target, method, args, env, functions, classes, enums, impl_methods)?
                {
                    sync_module_global_write(env, &name, &new_value);
                    env.insert(name, new_value);
                    return Ok(Control::Next);
                }
            }
            // Handle method calls on objects - need to persist mutations to self
            let (_, update) = handle_method_call_with_self_update(expr, env, functions, classes, enums, impl_methods)?;
            if let Some((name, new_self)) = update {
                env.insert(name, new_self);
            }
            Ok(Control::Next)
        }
        Node::Function(f) => {
            // Nested function definition - treat as a closure that captures the current scope
            // Store as a Function with the captured env embedded for closure semantics
            let plain = Value::Function {
                name: f.name.clone(),
                def: Arc::new(f.clone()),
                // Capture current scope, stamped with its lexical origin.
                captured_env: Arc::new(crate::interpreter::interpreter_module::capture_env_with_origin(env)),
            };
            env.insert(f.name.clone(), plain.clone());
            // A user-defined (non-directive) decorator rebinds the name to
            // `dec(original)`.
            if let Some(decorated) = crate::decorator_apply::apply_runtime_decorators(
                f,
                plain,
                false,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                // Keep the plain definition in `functions` so the original body
                // can still recurse; the sentinel makes `evaluate_call` prefer
                // the wrapper for calls from outside it.
                crate::decorator_apply::mark_decorated_fn_bound();
                env.insert(crate::decorator_apply::decorated_fn_key(&f.name), Value::Bool(true));
                env.insert(f.name.clone(), decorated);
            }
            Ok(Control::Next)
        }
        Node::LiteralFunction(lit_fn) => {
            // Register literal function for custom string suffix handling
            // This enables syntax like: "value"_suffix -> LiteralFn.call("value")
            use super::interpreter_state::{LITERAL_FUNCTIONS, LiteralFunctionInfo};
            LITERAL_FUNCTIONS.with(
                |cell: &std::cell::RefCell<std::collections::HashMap<String, LiteralFunctionInfo>>| {
                    cell.borrow_mut().insert(
                        lit_fn.suffix.clone(),
                        LiteralFunctionInfo {
                            suffix: lit_fn.suffix.clone(),
                            return_type: lit_fn.return_type.clone(),
                            param_name: lit_fn.param_name.clone(),
                            body: lit_fn.body.clone(),
                        },
                    );
                },
            );
            Ok(Control::Next)
        }
        Node::Struct(s) => {
            // Register struct constructor in local scope
            env.insert(
                s.name.clone(),
                Value::Constructor {
                    class_name: s.name.clone(),
                },
            );
            classes.insert(
                s.name.clone(),
                Arc::new(crate::interpreter::core_types::struct_def_to_class_def(s)),
            );
            // Register static methods as mangled free functions (StructName__method)
            for method in &s.methods {
                let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                if is_static {
                    let mangled = format!("{}__{}", s.name, method.name);
                    let arc_method = Arc::new(method.clone());
                    functions.insert(mangled.clone(), Arc::clone(&arc_method));
                    env.insert(
                        mangled.clone(),
                        Value::Function {
                            name: mangled,
                            def: arc_method,
                            captured_env: Arc::new(Env::new()),
                        },
                    );
                }
            }
            Ok(Control::Next)
        }
        Node::Class(c) => {
            // Register class constructor in local scope
            classes.insert(c.name.clone(), Arc::new(c.clone()));
            env.insert(
                c.name.clone(),
                Value::Constructor {
                    class_name: c.name.clone(),
                },
            );
            // Register static methods as mangled free functions (ClassName__method)
            for method in &c.methods {
                let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                if is_static {
                    let mangled = format!("{}__{}", c.name, method.name);
                    let arc_method = Arc::new(method.clone());
                    functions.insert(mangled.clone(), Arc::clone(&arc_method));
                    env.insert(
                        mangled.clone(),
                        Value::Function {
                            name: mangled,
                            def: arc_method,
                            captured_env: Arc::new(Env::new()),
                        },
                    );
                }
            }
            Ok(Control::Next)
        }
        // A `unit` declared inside a block (e.g. within a `describe`/`it` body)
        // must register in the same thread-local registries the module-level
        // declaration pass uses; otherwise its suffixes are invisible and
        // literals silently fall back to the preloaded on-disk unit tree.
        Node::Unit(u) => {
            register_standalone_unit_locals(u);
            if let Some(class) = crate::interpreter_unit::unit_constructor_class(u) {
                crate::interpreter_unit::register_record_unit_class(&u.name);
                classes.insert(u.name.clone(), Arc::new(class));
                env.insert(
                    u.name.clone(),
                    Value::Constructor {
                        class_name: u.name.clone(),
                    },
                );
            } else {
                env.insert(u.name.clone(), Value::Nil);
            }
            Ok(Control::Next)
        }
        Node::UnitFamily(uf) => {
            register_unit_family_locals(uf);
            env.insert(uf.name.clone(), Value::Nil);
            Ok(Control::Next)
        }
        Node::Newtype(nt) => {
            // Newtype `Name = T` is lowered to an internal class `Name { value: T }`.
            // Constructor `Name(value: x)` and field access `.value` then route through
            // the existing class machinery. Operators on the wrapped value still need
            // dunder dispatch — handled separately if/when added.
            let synth_field = simple_parser::ast::Field {
                span: nt.span,
                name: "value".to_string(),
                ty: nt.inner_type.clone(),
                default: None,
                mutability: simple_parser::ast::Mutability::Immutable,
                visibility: simple_parser::ast::Visibility::Public,
                bit_width: None,
            };
            let synth_class = ClassDef {
                span: nt.span,
                name: nt.name.clone(),
                generic_params: Vec::new(),
                where_clause: vec![],
                fields: vec![synth_field],
                methods: vec![],
                parent: None,
                visibility: nt.visibility,
                effects: Vec::new(),
                attributes: Vec::new(),
                doc_comment: nt.doc_comment.clone(),
                invariant: None,
                macro_invocations: vec![],
                mixins: vec![],
                is_generic_template: false,
                specialization_of: None,
                type_bindings: std::collections::HashMap::new(),
                is_value_type: false,
            };
            crate::interpreter_unit::register_record_unit_class(&nt.name);
            classes.insert(nt.name.clone(), Arc::new(synth_class));
            env.insert(
                nt.name.clone(),
                Value::Constructor {
                    class_name: nt.name.clone(),
                },
            );
            Ok(Control::Next)
        }
        Node::Enum(e) => {
            // Register enum type in local scope via thread-local and env (restored on block/match exit)
            exec_block_enum_decl(e, env, false);
            Ok(Control::Next)
        }
        // A `use` written inside a function body or any block. Without this arm
        // it falls into the catch-all below, which silently returns
        // `Control::Next`: the statement parses, nothing is registered, and the
        // imported symbol never enters scope. The call site then fails with a
        // "function not found" naming the CALLEE rather than the import, which
        // reads as a missing or unexported function and has misdiagnosed this
        // bug repeatedly. Module-scope `use` was always handled (in
        // interpreter_eval); only this block-scoped position was missing, which
        // left real stdlib code (e.g. std.crypto.sha1, whose body-scoped
        // imports never resolved) unable to run at all.
        // See doc/08_tracking/bug/block_scoped_use_no_op_symbol_resolution_2026-08-18.md
        Node::UseStmt(use_stmt) => {
            exec_local_use_stmt(use_stmt, env, functions, classes, enums)?;
            Ok(Control::Next)
        }
        _ => Ok(Control::Next),
    }
}

/// Shared execution for a function- or block-scoped `use` statement (`node_exec`,
/// `exec_block_closure_into`, and `exec_block_closure_mut_inner`).
pub(crate) fn exec_local_use_stmt(
    use_stmt: &simple_parser::ast::UseStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
) -> Result<(), CompileError> {
    let exec_owner = crate::interpreter::lexical_exec_owner(env);
    let current_file = if exec_owner.as_ref() != "<entry>" {
        Some(std::path::PathBuf::from(exec_owner.as_ref()))
    } else {
        super::get_current_file()
    };
    let mut merged_enums = enums.clone();
    // Pass a scratch function map so loading a function-local `use` target does
    // not clobber the caller's live `functions` map before precedence filtering
    // (or leak function-local imports into sibling functions).
    let mut scratch_functions = functions.clone();
    let loaded = crate::interpreter::interpreter_module::load_and_merge_module(
        use_stmt,
        current_file.as_deref(),
        &mut scratch_functions,
        classes,
        &mut merged_enums,
    )?;
    GLOBAL_ENUMS.with(|cell| {
        let mut registry = cell.borrow_mut();
        for (enum_name, enum_def) in merged_enums.iter() {
            if !enums.contains_key(enum_name) {
                registry.insert(enum_name.clone(), Arc::clone(enum_def));
            }
        }
    });
    let source_owner = crate::interpreter::module_cache::module_exports_owner(&loaded);
    if let Value::Dict(exports) = &loaded {
        let is_glob = matches!(&use_stmt.target, ImportTarget::Glob);
        let mut bindings: Vec<(String, String, Value)> = Vec::new();
        match &use_stmt.target {
            ImportTarget::Group(items) => {
                for item_target in items {
                    match item_target {
                        ImportTarget::Single(name) => {
                            if let Some(v) = crate::interpreter::module_dict_get(exports, name) {
                                bindings.push((name.clone(), name.clone(), v));
                            }
                        }
                        ImportTarget::Aliased { name, alias } => {
                            if let Some(v) = crate::interpreter::module_dict_get(exports, name) {
                                bindings.push((alias.clone(), name.clone(), v));
                            }
                        }
                        _ => {}
                    }
                }
            }
            ImportTarget::Glob => {
                if let Some(owner) = &source_owner {
                    env.record_local_use_glob(Arc::clone(owner));
                }
                let caller_key: Option<Arc<str>> = current_file
                    .as_deref()
                    .map(crate::interpreter::module_cache::module_owner_key);
                crate::interpreter::module_dict_for_each_visible(exports, |name, value| {
                    if matches!(value, Value::Function { .. }) {
                        if name == "main" {
                            return;
                        }
                        if let (Some(owner), Some(caller)) = (&source_owner, &caller_key) {
                            if crate::interpreter::interpreter_module::check_private_call_visibility(
                                name, owner, caller,
                            )
                            .is_err()
                            {
                                return;
                            }
                        }
                    }
                    bindings.push((name.clone(), name.clone(), value.clone()));
                });
            }
            ImportTarget::Single(_) | ImportTarget::Aliased { .. } => {}
        }
        for (name, source_name, value) in bindings {
            if !is_glob {
                if let Some(owner) = &source_owner {
                    env.record_local_use_explicit(name.clone(), (Arc::clone(owner), source_name.clone()));
                }
            }
            if let Value::Function { def, .. } = &value {
                if is_glob {
                    // Tier 1 (function-body explicit `use m.{name}`) always beats
                    // any function-body glob import in the same scope.
                    if env.local_use_explicit(&name).is_some() {
                        continue;
                    }
                    let incoming_owner = crate::interpreter::interpreter_call::function_module_owner(def)
                        .or_else(|| source_owner.clone());
                    let incoming_is_private = incoming_owner.as_ref().is_some_and(|owner| {
                        crate::interpreter::interpreter_module::is_private_fn_of(owner, &def.name)
                    });
                    // Tier 2 (non-private function-body glob) beats module-level
                    // own/explicit/glob definitions. Tier 3: an incoming private
                    // function-body glob NEVER overwrites caller's own fn or any
                    // existing module-level explicit / non-private callable (even
                    // if brought in via a pending `use lazy` glob!).
                    if incoming_is_private {
                        crate::interpreter::interpreter_module::force_all_lazy_imports_for_name(
                            &name, env, functions, classes,
                        )?;
                        let has_module_explicit = crate::interpreter::owner_bindings(&exec_owner)
                            .is_some_and(|b| b.explicit(&name).is_some());
                        let env_has_higher_fn = match env.get(&name) {
                            Some(Value::Function { def: existing_def, .. }) => {
                                match crate::interpreter::interpreter_call::function_module_owner(existing_def) {
                                    Some(existing_owner) => {
                                        existing_owner == exec_owner
                                            || !crate::interpreter::interpreter_module::is_private_fn_of(
                                                &existing_owner,
                                                &existing_def.name,
                                            )
                                    }
                                    None => true,
                                }
                            }
                            _ => false,
                        };
                        let owner_has_non_private_fn = crate::interpreter::owner_bindings(&exec_owner)
                            .and_then(|b| b.get(&name).map(std::borrow::Cow::into_owned))
                            .is_some_and(|(existing_owner, existing_src)| {
                                existing_owner == exec_owner
                                    || !crate::interpreter::interpreter_module::is_private_fn_of(
                                        &existing_owner,
                                        &existing_src,
                                    )
                            });
                        let glob_has_higher_fn = functions.get(&name).is_some_and(|existing_def| {
                            match crate::interpreter::interpreter_call::function_module_owner(existing_def) {
                                Some(existing_owner) => {
                                    existing_owner == exec_owner
                                        || (!crate::interpreter::interpreter_module::is_private_fn_of(
                                            &existing_owner,
                                            &existing_def.name,
                                        ) && crate::interpreter::owner_glob_sources(&exec_owner)
                                            .iter()
                                            .any(|g| g == &existing_owner))
                                }
                                None => exec_owner.as_ref() == "<entry>",
                            }
                        });
                        if has_module_explicit || env_has_higher_fn || owner_has_non_private_fn || glob_has_higher_fn {
                            continue;
                        }
                    }
                }
                // Bind function/block-local `use` callables into the local `env`
                // only (block-scoped via `bind_local_use_value`, never clobbering
                // an active user param/local and never leaking into `functions`,
                // `MODULE_GLOBALS`, or enclosing blocks).
                if !env.is_active_user_local(&name) {
                    env.bind_local_use_value(name, value);
                }
                continue;
            }
            let global_declarers = source_owner
                .as_ref()
                .map(|owner| crate::interpreter::global_declarers_from([(Arc::clone(owner), source_name.clone())]))
                .unwrap_or_default();
            if !global_declarers.is_empty() {
                if is_glob && env.local_use_explicit(&name).is_some() {
                    continue;
                }
                if global_declarers.len() == 1 && !env.is_active_user_local(&name) {
                    let (decl_owner, decl_name) = &global_declarers[0];
                    if env.holds_unpublished_global(&name) {
                        if let (Some((prev_owner, prev_src)), Some(prev_val)) =
                            (env.global_binding(&name), env.get(&name).cloned())
                        {
                            crate::interpreter::set_owned_global(&prev_owner, &prev_src, prev_val.clone(), false);
                            env.forward_globals(prev_owner, [(prev_src, prev_val)]);
                        }
                    }
                    let live = crate::interpreter::owned_global(decl_owner, decl_name).unwrap_or(value);
                    env.bind_global_for_local_use(name.clone(), Arc::clone(decl_owner), decl_name.clone());
                    env.refresh_globals([(name, live)]);
                }
                continue;
            }
            // Bind non-global local `use` exports (classes, enums, constructors)
            // into the local `env` only (never clobbering an active user
            // param/local and never leaking into `MODULE_GLOBALS` or enclosing
            // blocks).
            if !env.is_active_user_local(&name) {
                env.bind_local_use_value(name, value);
            }
        }
    }
    Ok(())
}

/// Mutate an indexed same-file module global in its authoritative store.
///
/// `MODULE_GLOBALS.get(...).cloned()` followed by `Arc::make_mut` keeps the
/// store's Arc alive and therefore copies the entire array/dict on every
/// write. Borrowing the value mutably in the store means only the first write
/// may copy against the required module-load Env snapshot; later writes see
/// the now-unique authoritative Arc and update in place. A real user alias
/// likewise retains COW value semantics. `Ok(Some(value))` means the container
/// needs the general path (currently object `__setitem__` or an invalid type).
fn try_assign_module_global_index(
    container_name: &str,
    index_val: &Value,
    value: Value,
    env: &mut Env,
) -> Result<Option<Value>, CompileError> {
    let mut synced_container: Option<Value> = None;
    let result = MODULE_GLOBALS.with(|cell| {
        let mut globals = cell.borrow_mut();
        let Some(container) = globals.get_mut(container_name) else {
            return Ok(Some(value));
        };
        match container {
            Value::Array(arc) => {
                let arr = Arc::make_mut(arc);
                let idx = write_index_value(index_val, arr.len())?;
                arr.checked_assign_index(idx, value)?;
                synced_container = Some(container.clone());
                Ok(None)
            }
            Value::Dict(dict) => {
                let key = index_val.to_key_string();
                let stored = Value::wrap_dict_entry(index_val, value);
                crate::interpreter::interpreter_call::namespace_make_mut_for_write(dict)?.insert(key, stored);
                synced_container = Some(container.clone());
                Ok(None)
            }
            Value::Tuple(tuple) => {
                let idx = counted_store_index(index_val, tuple.len(), "tuple")?;
                if idx >= tuple.len() {
                    let ctx = ErrorContext::new()
                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                        .with_help(format!("tuple has {} element(s)", tuple.len()))
                        .with_note(format!("index {} is out of bounds", idx));
                    return Err(CompileError::semantic_with_context(
                        format!(
                            "index out of bounds: tuple index {} out of bounds (len={})",
                            idx,
                            tuple.len()
                        ),
                        ctx,
                    ));
                }
                tuple[idx] = value;
                synced_container = Some(container.clone());
                Ok(None)
            }
            _ => Ok(Some(value)),
        }
    })?;
    if let Some(updated) = synced_container {
        // Entry-script functions are tagged `<entry>` and read globals from
        // `MODULE_GLOBALS_BY_OWNER`, while module functions read from their
        // `CURRENT_EXEC_MODULE` store. Keep that owned store in step with the
        // flat map so `dict[k] = v` / `arr[i] = v` inside a spec `it` block
        // persists to helper functions in the same file.
        let owner = crate::interpreter::CURRENT_EXEC_MODULE
            .with(|cell| cell.borrow().clone())
            .unwrap_or_else(|| Arc::from("<entry>"));
        let (target_owner, target_name) = if crate::interpreter::owned_global(&owner, container_name).is_some() {
            (owner, container_name.to_string())
        } else if let Some((bound_owner, bound_name)) = crate::interpreter::owner_bindings(&owner)
            .and_then(|b| b.get(container_name).map(std::borrow::Cow::into_owned))
        {
            (bound_owner, bound_name)
        } else {
            (owner, container_name.to_string())
        };
        crate::interpreter::set_owned_global(&target_owner, &target_name, updated, false);
        if env.scope().is_some() {
            env.refresh_scope(crate::interpreter::owned_globals_snapshot());
        }
    }
    Ok(result)
}

/// The class of `obj_name` when it is a class/struct value with no field
/// `field` (so `obj.field` can only be a getter/setter property). `None` for
/// `_`-prefixed names, real fields and unknown receivers.
fn field_less_class(
    obj_name: &str,
    field: &str,
    env: &Env,
    classes: &HashMap<String, Arc<ClassDef>>,
) -> Option<(String, Arc<ClassDef>)> {
    if field.starts_with('_') {
        return None;
    }
    let current = match env.get(obj_name).cloned() {
        Some(v) => Some(v),
        None => MODULE_GLOBALS.with(|cell| cell.borrow().get(obj_name).cloned()),
    };
    let (class_name, has_field) = match current.map(Value::into_option_payload) {
        Some(Value::ClassInstance(ref inst)) => (inst.class().to_string(), inst.field(field).is_some()),
        Some(Value::Object { ref class, ref fields }) => (class.clone(), fields.contains_key(field)),
        _ => return None,
    };
    if has_field {
        return None;
    }
    let class_def = classes.get(class_name.as_str()).cloned()?;
    if class_def.fields.iter().any(|f| f.name == field) {
        return None;
    }
    Some((class_name, class_def))
}

fn class_has_method(class_name: &str, class_def: &ClassDef, impl_methods: &ImplMethods, method: &str) -> bool {
    class_def.methods.iter().any(|m| m.name == method)
        || impl_methods
            .get(class_name)
            .is_some_and(|ms| ms.iter().any(|m| m.name == method))
}

/// `obj.prop op= rhs` where `prop` is a getter/setter pair (no field `prop`):
/// one getter read, then one setter write, after the already-evaluated RHS
/// (owner contract 2026-11-06). Returns `None` when `obj.prop` is not such a
/// property, leaving the field paths in charge.
/// Bug: doc/08_tracking/bug/compound_assign_through_property_setter_fails_seed_2026-11-06.md
#[allow(clippy::too_many_arguments)]
fn augmented_through_setter(
    obj_name: &str,
    field: &str,
    op: BinOp,
    rhs_value: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Control>, CompileError> {
    let Some((class_name, class_def)) = field_less_class(obj_name, field, env, classes) else {
        return Ok(None);
    };
    if !class_has_method(&class_name, &class_def, impl_methods, &format!("set_{field}")) {
        return Ok(None);
    }
    // The read goes through the ordinary field-access path, which forwards a
    // missing field to `get_<field>()` / `is_<field>()` exactly as a plain
    // read of `obj.prop` does.
    let read = Expr::FieldAccess {
        receiver: Box::new(Expr::Identifier(obj_name.to_string())),
        field: field.to_string(),
    };
    let current = evaluate_expr(&read, env, functions, classes, enums, impl_methods)?;
    let old_temp = "\u{0}setter_old".to_string();
    let rhs_temp = "\u{0}setter_rhs".to_string();
    env.insert(old_temp.clone(), current);
    env.insert(rhs_temp.clone(), rhs_value);
    let binary = Expr::Binary {
        op,
        left: Box::new(Expr::Identifier(old_temp.clone())),
        right: Box::new(Expr::Identifier(rhs_temp.clone())),
    };
    let combined = evaluate_expr(&binary, env, functions, classes, enums, impl_methods);
    env.remove(&old_temp);
    env.remove(&rhs_temp);
    let combined = combined?;
    forward_field_setter(obj_name, field, &combined, env, functions, classes, enums, impl_methods)?;
    Ok(Some(Control::Next))
}

// Helper function for regular assignment
/// `obj.name = v` where `name` is not a field of `obj`'s class: forward to
/// `obj.set_name(v)` when that method exists (the setter half of the
/// get_/is_/no-paren getter forwarding in expr/calls.rs), otherwise a hard
/// E1012 "undefined field" error. Before this, the write silently created a
/// dynamic field and the setter never ran (wrong result, exit 0).
/// Returns Ok(true) when the assignment was handled by the setter.
/// `_`-prefixed names keep their auto-backing-field semantics (mirrors the
/// getter's `_` auto-zero), and receivers whose class is unknown are left to
/// the existing paths.
#[allow(clippy::too_many_arguments)]
fn forward_field_setter(
    obj_name: &str,
    field: &str,
    value: &Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<bool, CompileError> {
    let Some((class_name, class_def)) = field_less_class(obj_name, field, env, classes) else {
        return Ok(false);
    };
    let setter = format!("set_{field}");
    let has_setter = class_has_method(&class_name, &class_def, impl_methods, &setter);
    if !has_setter {
        let ctx = ErrorContext::new().with_code(codes::UNDEFINED_FIELD).with_help(format!(
            "declare field '{field}' or a setter 'fn {setter}(v)' on {class_name}"
        ));
        return Err(CompileError::semantic_with_context(
            format!("undefined field '{field}': class {class_name} has no such field or setter"),
            ctx,
        ));
    }
    // NUL-prefixed: no Simple program can spell (and so clobber) this binding.
    let tmp = "\u{0}setter_arg".to_string();
    env.insert(tmp.clone(), value.clone());
    let call = Expr::MethodCall {
        receiver: Box::new(Expr::Identifier(obj_name.to_string())),
        method: setter,
        args: vec![simple_parser::ast::Argument::new(None, Expr::Identifier(tmp.clone()))],
        generic_args: vec![],
    };
    let result = handle_method_call_with_self_update(&call, env, functions, classes, enums, impl_methods);
    env.remove(&tmp);
    let (_, update) = result?;
    if let Some((upd_name, new_self)) = update {
        if env.contains_key(&upd_name) {
            env.insert(upd_name, new_self);
        } else {
            MODULE_GLOBALS.with(|cell| {
                cell.borrow_mut().insert(upd_name, new_self);
            });
        }
    }
    Ok(true)
}

/// Write `value` through a place whose call-result root was already bound by
/// `place::bind_call_root`; the indices on the path are evaluated here, after
/// the root.
#[allow(clippy::too_many_arguments)]
fn write_rebound_place(
    target: &Expr,
    value: Value,
    value_expr: Option<&Expr>,
    err_msg: &str,
    err_help: &str,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    if let Some(place) = super::place::resolve_place(target, env, functions, classes, enums, impl_methods)? {
        super::place::refuse_shared_call_root(env, &place)?;
        if let Expr::FieldAccess { receiver, field } = target {
            if let Expr::Identifier(obj_name) = receiver.as_ref() {
                if forward_field_setter(obj_name, field, &value, env, functions, classes, enums, impl_methods)? {
                    return Ok(Control::Next);
                }
            }
        }
        let value = coerce_store_at_place_init(env, &place, value, classes, value_expr);
        if checked_write_place(env, &place, value)? {
            return Ok(Control::Next);
        }
    }
    let ctx = ErrorContext::new()
        .with_code(codes::INVALID_ASSIGNMENT)
        .with_help(err_help);
    Err(CompileError::semantic_with_context(err_msg, ctx))
}

/// A target rooted at a name of a pending `use lazy` of this module
/// (`counter = 5`, `counter += 1`, `items[0] = 9`) loads it first, so the
/// write reaches the owner instead of creating an importer-local copy.
pub(crate) fn lazy_assign_target(
    target: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    if let Expr::Tuple(targets) = target {
        for sub in targets {
            lazy_assign_target(sub, env, functions, classes)?;
        }
        return Ok(());
    }
    match crate::interpreter::expr::receiver_root_identifier(target) {
        Some(name) => {
            crate::interpreter::interpreter_module::force_all_lazy_imports_for_private_global(
                name, env, functions, classes,
            )?;
            crate::interpreter::interpreter_module::force_lazy_import_bound_here(name, env, functions, classes)
        }
        None => Ok(()),
    }
}

fn peek_place_value(expr: &Expr, env: &Env) -> Option<Value> {
    match expr {
        Expr::Identifier(name) => env
            .get(name)
            .cloned()
            .or_else(|| {
                (!env.is_local(name))
                    .then(|| MODULE_GLOBALS.with(|cell| cell.borrow().get(name).cloned()))
                    .flatten()
            })
            .map(Value::into_option_payload),
        Expr::FieldAccess { receiver, field } => {
            let base = peek_place_value(receiver, env)?;
            match base {
                Value::Object { fields, .. } => fields.get(field).cloned().map(Value::into_option_payload),
                Value::ClassInstance(inst) => inst.field(field).map(Value::into_option_payload),
                _ => None,
            }
        }
        Expr::Index { receiver, index } => {
            let base = peek_place_value(receiver, env)?;
            let idx = match index.as_ref() {
                Expr::Integer(i) => *i,
                _ => return None,
            };
            match base {
                Value::Array(arr) => {
                    let len = arr.len() as i64;
                    let i = if idx < 0 { len + idx } else { idx };
                    (i >= 0 && i < len).then(|| arr.get(i as usize).cloned()).flatten()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn resolve_place_class_name(expr: &Expr, env: &Env) -> Option<String> {
    if let Expr::Identifier(name) = expr {
        if let Some(class_def) = env.declared_binding_class(name) {
            return Some(class_def.name.clone());
        }
    }
    match peek_place_value(expr, env)? {
        Value::Object { class, .. } => Some(class),
        Value::ClassInstance(inst) => Some(inst.class().to_string()),
        _ => None,
    }
}

pub(crate) fn is_optional_scalar_ast_type(ty: &Type) -> bool {
    let resolved = super::resolve_declared_type_alias(ty);
    let mut ty_ref = &resolved;
    while let Type::Capability { inner, .. } = ty_ref {
        ty_ref = inner.as_ref();
    }
    let Type::Optional(inner) = ty_ref else {
        return false;
    };
    let resolved_inner = super::resolve_declared_type_alias(inner);
    let mut inner_ref = &resolved_inner;
    while let Type::Capability { inner: i, .. } = inner_ref {
        inner_ref = i.as_ref();
    }
    matches!(
        inner_ref,
        Type::Simple(name) if matches!(
            name.as_str(),
            "bool"
                | "i8" | "i16" | "i32" | "i64" | "isize" | "int"
                | "u8" | "u16" | "u32" | "u64" | "usize" | "uint"
                | "f32" | "f64" | "float"
        )
    )
}

fn find_method_return_type(
    class_name: &str,
    method: &str,
    classes: &HashMap<String, Arc<ClassDef>>,
    impl_methods: Option<&ImplMethods>,
) -> Option<Type> {
    if let Some(class_def) = classes.get(class_name) {
        if let Some(m) = class_def.methods.iter().find(|m| m.name == method) {
            return m.return_type.clone();
        }
    }
    if let Some(impls) = impl_methods.and_then(|im| im.get(class_name)) {
        if let Some(m) = impls.iter().find(|m| m.name == method) {
            return m.return_type.clone();
        }
    }
    None
}

/// Infer the declared scalar-optional type `T?` of an expression for bare
/// display (`{x}` / `print x`, owner decision 2026-12-05). Deliberately
/// excludes `Expr::Index` (`[T?]` elements keep their stored value),
/// `Option<T>` generic annotations, and `any`/`any?` slots so interpreter and
/// MIR/JIT agree on every boundary.
pub(crate) fn infer_optional_scalar_expr_type(
    expr: &Expr,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    impl_methods: Option<&ImplMethods>,
) -> Option<Type> {
    match expr {
        Expr::Identifier(name) => env
            .declared_slot_type(name)
            .cloned()
            .or_else(|| super::global_declared_slot_type(env, name))
            .filter(is_optional_scalar_ast_type),
        Expr::FieldAccess { receiver, field } => {
            let class_name = resolve_place_class_name(receiver, env).or_else(|| match receiver.as_ref() {
                Expr::Call { callee, .. } => match callee.as_ref() {
                    Expr::Identifier(cls) if classes.contains_key(cls) => Some(cls.clone()),
                    _ => None,
                },
                _ => None,
            })?;
            let class_def = classes.get(class_name.as_str())?;
            class_def
                .fields
                .iter()
                .find(|f| f.name == *field)
                .map(|f| f.ty.clone())
                .filter(is_optional_scalar_ast_type)
        }
        Expr::Call { callee, .. } => {
            let ret = match callee.as_ref() {
                Expr::Identifier(name) => functions
                    .get(name)
                    .and_then(|f| f.return_type.clone())
                    .or_else(|| match env.get(name) {
                        Some(Value::Function { def, .. }) => def.return_type.clone(),
                        Some(Value::Lambda { params, .. }) => params.return_type().cloned(),
                        _ => None,
                    }),
                Expr::Lambda { return_type, .. } => return_type.as_deref().cloned(),
                Expr::FieldAccess { receiver, field } => match receiver.as_ref() {
                    Expr::Identifier(cls) => find_method_return_type(cls, field, classes, impl_methods).or_else(|| {
                        let class_name = resolve_place_class_name(receiver, env)?;
                        let class_def = classes.get(class_name.as_str())?;
                        match class_def.fields.iter().find(|f| f.name == *field)?.ty {
                            Type::Function { ret: Some(ref ret), .. } => Some((**ret).clone()),
                            _ => None,
                        }
                    }),
                    _ => None,
                },
                _ => None,
            }?;
            is_optional_scalar_ast_type(&ret).then_some(ret)
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            if args.is_empty() {
                match method.as_str() {
                    "parse_int" | "parse_i64" | "parse_i32" | "parse_i16" | "parse_i8" | "parse_u64"
                    | "parse_u32" | "parse_u16" | "parse_u8" => {
                        return Some(Type::Optional(Box::new(Type::Simple("i64".to_string()))));
                    }
                    "parse_float" | "parse_f64" => {
                        return Some(Type::Optional(Box::new(Type::Simple("f64".to_string()))));
                    }
                    "parse_f32" => {
                        return Some(Type::Optional(Box::new(Type::Simple("f32".to_string()))));
                    }
                    _ => {}
                }
            }
            let class_name = match receiver.as_ref() {
                Expr::Identifier(cls) if classes.contains_key(cls) => Some(cls.clone()),
                Expr::Call { callee, .. } => match callee.as_ref() {
                    Expr::Identifier(cls) if classes.contains_key(cls) => Some(cls.clone()),
                    _ => None,
                },
                _ => resolve_place_class_name(receiver, env),
            }?;
            let ret = find_method_return_type(&class_name, method, classes, impl_methods)?;
            is_optional_scalar_ast_type(&ret).then_some(ret)
        }
        Expr::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => infer_optional_scalar_expr_type(then_branch, env, functions, classes, impl_methods)
            .or_else(|| infer_optional_scalar_expr_type(else_branch, env, functions, classes, impl_methods)),
        _ => None,
    }
}

pub(crate) fn expr_is_optional_scalar_for_bare_display(
    expr: &Expr,
    env: &Env,
    functions: &HashMap<String, Arc<FunctionDef>>,
    classes: &HashMap<String, Arc<ClassDef>>,
    impl_methods: &ImplMethods,
) -> bool {
    infer_optional_scalar_expr_type(expr, env, functions, classes, Some(impl_methods)).is_some()
}

/// Unwrap canonical `Option::Some(v)` -> `v` and `Option::None` -> `Value::Nil`
/// for bare display of a scalar `T?` expression in `{x}` and `print x`.
pub(crate) fn unwrap_optional_scalar_for_bare_display(value: Value) -> Value {
    match value {
        Value::Enum {
            enum_name,
            variant,
            payload,
        } if enum_name == "Option" => {
            if variant == "Some" {
                payload.map(|p| *p).unwrap_or(Value::Nil)
            } else {
                Value::Nil
            }
        }
        other => other,
    }
}

pub(crate) fn resolve_assign_slot_type(target: &Expr, env: &Env, classes: &HashMap<String, Arc<ClassDef>>) -> Option<Type> {
    match target {
        Expr::Identifier(name) => env
            .declared_slot_type(name)
            .cloned()
            .or_else(|| super::global_declared_slot_type(env, name)),
        Expr::FieldAccess { receiver, field } => {
            let class_name = resolve_place_class_name(receiver, env)?;
            let class_def = classes.get(class_name.as_str())?;
            class_def.fields.iter().find(|f| f.name == *field).map(|f| f.ty.clone())
        }
        Expr::Index { receiver, index } => {
            let base_ty = resolve_assign_slot_type(receiver, env, classes)?;
            let inner_base = match base_ty {
                Type::Capability { inner, .. } => *inner,
                other => other,
            };
            match inner_base {
                Type::Array { element, .. } => {
                    if matches!(index.as_ref(), Expr::Range { .. }) {
                        Some(Type::Array { element, size: None })
                    } else {
                        Some(*element)
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Sync a non-local variable write to `MODULE_GLOBALS` (and, at module top level
/// where `env.scope().is_none()`, to `MODULE_GLOBALS_BY_OWNER[owner]` via
/// `sync_flat_global`).
///
/// Inside a function frame (`env.scope().is_some()`), only `MODULE_GLOBALS` is
/// updated (and only when `name` already lives there, to avoid bumping the
/// globals generation on every local write); the frame's owned globals are
/// published via `sync_owned_captured_globals`.
pub(crate) fn sync_module_global_write(env: &mut Env, name: &str, value: &Value) {
    if env.is_active_user_local(name) {
        return;
    }
    if let Some((owner, source_name)) = env.explicit_global_binding(name) {
        crate::interpreter::set_owned_global(&owner, &source_name, value.clone(), false);
        env.forward_globals(owner, [(source_name, value.clone())]);
        return;
    }
    if env.is_local(name) {
        return;
    }
    if env.scope().is_none() {
        if let Some((owner, source_name)) = env.global_binding(name) {
            crate::interpreter::set_owned_global(&owner, &source_name, value.clone(), false);
            return;
        }
        super::interpreter_helpers::sync_flat_global(name, value);
        return;
    }
    MODULE_GLOBALS.with(|cell| {
        // Peek before taking the write borrow: `borrow_mut()` on this
        // generation-tracked cell invalidates every owned-env template,
        // and this path runs on EVERY local assignment. Until 2026-08-21
        // that made each intra-module call rebuild its env (~5 ms in a
        // driver module) -- see bootstrap_main_native_build_stalls_after_source_closure_2026-08-21.md
        if !cell.borrow().contains_key(name) {
            return;
        }
        cell.borrow_mut().insert(name.to_string(), value.clone());
    });
}

pub(crate) fn exec_assignment(
    assign: &simple_parser::ast::AssignmentStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    lazy_assign_target(&assign.target, env, functions, classes)?;
    if let Some(root) = super::expr::receiver_root_identifier(&assign.target) {
        crate::interpreter::check_ambiguous_private_global(root, env)?;
    }
    if assign.op == AssignOp::Assign {
        if let Some(slot_ty) = resolve_assign_slot_type(&assign.target, env, classes) {
            crate::impl_duplicate_check::check_declared_integer_literal(Some(&slot_ty), &assign.value)
                .map_err(CompileError::semantic)?;
        }
    }
    let _array_target = if matches!(&assign.value, Expr::Array(_) | Expr::ArrayRepeat { .. }) {
        super::numeric_array::static_kind(&assign.target, env, functions, classes)
            .and_then(|kind| kind.float_or_erased_array_type())
            .map(|ty| super::push_expected_target_type(Some(ty)))
    } else {
        None
    };
    if let Expr::Identifier(name) = &assign.target {
        if !env.is_local(name) {
            crate::interpreter::check_unlisted_selective_global(name, env)?;
        }
        // Check if this is a first-time assignment (implicit declaration)
        let is_first_assignment =
            !env.contains_key(name) && !crate::interpreter::is_bound_imported_global(name, env);

        let is_const = CONST_NAMES.with(|cell| cell.borrow().contains(name));
        if is_const {
            crate::interpreter::const_trace("node_exec:enforce-const-hit", name);
            return Err(crate::error::factory::cannot_assign_to_const(name));
        }

        // Inside a method body, a bare `field = value` (no `self.`) would fall
        // through to the implicit-declaration path below and mint a *fresh
        // local* that shadows the receiver's field, leaving `self.field`
        // untouched -- a silent wrong result. Every other lane already rejects
        // this shape (HIR lowering: "unresolved name", MIR lowering:
        // "assignment target has no local binding", native codegen: "llvm
        // global store referenced undeclared symbol"), and the pure-Simple
        // interpreter errors with "undefined variable"; only this AST
        // interpreter silently no-opped. Reject it here so the trap is loud
        // and the engines agree. Note the read path already errors (E1001),
        // so this only restores read/write symmetry.
        // See doc/08_tracking/bug/interp_implicit_self_field_assignment_silent_noop_2026-07-17.md
        // `is_first_assignment` alone is not sufficient: method dispatch
        // pre-binds every receiver field as a local (`exec_method_body`), so a
        // plain `fn` method's bare `field = ...` was NOT a first assignment and
        // slipped through. `is_field_prebind` recognises exactly those
        // pre-bound bindings and is cleared by any genuine local declaration.
        // doc/08_tracking/bug/implicit_self_field_assignment_still_silent_in_plain_fn_methods_2026-08-31.md
        if is_first_assignment || env.is_field_prebind(name) {
            let shadowed_class = match env.get("self") {
                Some(Value::Object { class, fields }) if fields.contains_key(name) => Some(class.clone()),
                Some(Value::ClassInstance(instance)) if instance.field(name).is_some() => Some(instance.class().to_string()),
                _ => None,
            };
            if let Some(class) = shadowed_class {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help(format!(
                        "write `self.{name} = ...` to assign the field; `self` is implicit only in the parameter list, not in field access"
                    ));
                return Err(CompileError::semantic_with_context(
                    format!(
                        "invalid assignment: `{name}` is a field of `{class}`; a bare `{name} = ...` creates a new local and leaves `self.{name}` unchanged"
                    ),
                    ctx,
                ));
            }
        }

        // Check immutability for reassignments (not first assignment)
        if !is_first_assignment {
            let is_immutable = IMMUTABLE_VARS.with(|cell| cell.borrow().contains(name));
            if is_immutable && !name.ends_with('_') {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help(format!(
                    "consider using '{name}_' for a mutable variable, or use '{name}->method()' for functional updates"
                ));
                return Err(CompileError::semantic_with_context(
                    format!("invalid assignment: cannot reassign to immutable variable '{}'", name),
                    ctx,
                ));
            }
        }

        // Fast path: `arr = arr + [e1, e2, ...]` on a Value::Array — push elements
        // in place instead of allocating a fresh array and copying both sides.
        // Mirrors the `arr += [..]` AugAssign fast path so the plain-assign form
        // has the same amortized O(N) behavior. See `try_array_append_in_place`.
        // Also handles `s = s + rhs` on Value::Str via try_string_append_in_place.
        if let Expr::Binary {
            op: BinOp::Add,
            left,
            right,
        } = &assign.value
        {
            if let Expr::Identifier(lname) = left.as_ref() {
                if lname == name {
                    // A function may have written this module variable since
                    // `env` took its copy; append to the current value. A frame
                    // without a copy (a method) reads the live value anyway, and
                    // one put there would count as a new immutable name below.
                    if !is_first_assignment {
                        super::place::refresh_module_global_root(env, name);
                    }
                    let items: Option<&[Expr]> = match right.as_ref() {
                        Expr::Array(v) | Expr::VecLiteral(v) => Some(v.as_slice()),
                        _ => None,
                    };
                    if let Some(items) = items {
                        // The append changes the list in place: keep the old
                        // one of a by-value parameter for its caller.
                        crate::interpreter::interpreter_call::note_receiver_field_replacement(&assign.target, env, None);
                        if try_array_append_in_place(name, items, env, functions, classes, enums, impl_methods)? {
                            if let Some(v) = env.get(name).cloned() {
                                sync_module_global_write(env, name, &v);
                            }
                            return Ok(Control::Next);
                        }
                    }
                    // String fast path: `s = s + rhs` where LHS is a Value::Str
                    // and RHS evaluates to a Value::Str. If the helper returns
                    // None, the in-place append fired. If it returns Some(val),
                    // the RHS wasn't a string — but we've still evaluated it
                    // exactly once, so complete the plain assignment using the
                    // value to preserve side-effect ordering with the slow path.
                    if matches!(env.get(name), Some(Value::Str(_))) {
                        match try_string_append_in_place(
                            name,
                            right.as_ref(),
                            env,
                            functions,
                            classes,
                            enums,
                            impl_methods,
                        )? {
                            None => {
                                if let Some(v) = env.get(name).cloned() {
                                    sync_module_global_write(env, name, &v);
                                }
                                return Ok(Control::Next);
                            }
                            Some(rhs_val) => {
                                // Non-string RHS: fall back to generic `lhs + rhs`.
                                // LHS is still the Value::Str that was there before.
                                // Compute `lhs + rhs_val` using the binary op evaluator
                                // via a temporary variable binding so side effects of
                                // the RHS don't run twice.
                                let temp_name = "__plain_rhs_temp__".to_string();
                                env.insert(temp_name.clone(), rhs_val);
                                let binary_expr = Expr::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr::Identifier(name.clone())),
                                    right: Box::new(Expr::Identifier(temp_name.clone())),
                                };
                                let result = evaluate_expr(&binary_expr, env, functions, classes, enums, impl_methods)?;
                                env.remove(&temp_name);
                                sync_module_global_write(env, name, &result);
                                env.insert(name.clone(), result);
                                return Ok(Control::Next);
                            }
                        }
                    }
                }
            }
        }

        // Handle method calls on objects - need to persist mutations to self
        let slot_ty = resolve_assign_slot_type(&assign.target, env, classes);
        let declared_f32_ty = env
            .is_declared_f32(name)
            .then(|| Type::Simple("f32".to_string()));
        let expected_ty = declared_f32_ty.clone().or_else(|| slot_ty.clone());
        let (value, update) = {
            let _expected_guard = super::push_expected_target_type(expected_ty);
            handle_method_call_with_self_update(&assign.value, env, functions, classes, enums, impl_methods)?
        };
        let value = coerce_to_declared_float(value, declared_f32_ty.as_ref());
        let value = if assign.op == AssignOp::Assign {
            reject_absent_accessor_into_plain(&value, slot_ty.as_ref(), Some(&assign.value))?;
            coerce_to_declared_type(value, slot_ty.as_ref())
        } else {
            value
        };
        // `self = ..` in a plain method, or `p = ..` of a by-value struct
        // parameter: keep the value it replaces, so the caller's write-back
        // never sees the new one (no-op for any other binding).
        // doc/08_tracking/bug/seed_plain_fn_receiver_container_replacement_reaches_caller_2026-12-15.md,
        // doc/08_tracking/bug/db/seed_by_value_param_whole_reassignment_reaches_caller_2026-12-16.sdn
        crate::interpreter::interpreter_call::note_receiver_field_replacement(&assign.target, env, Some(&value));
        // Apply side effects from 'me' methods to the receiver object
        // But always do the explicit assignment - the user's assignment takes precedence
        if let Some((ref obj_name, ref new_self)) = update {
            // Only apply side effect if the receiver is different from the target
            // If they're the same, the assignment below will set the correct value
            if obj_name != name {
                env.insert(obj_name.clone(), new_self.clone());
            }
        }
        {
            // Check if this is a module-level global variable (for function access)
            let is_global = MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(name));
            if is_global && !env.contains_key(name) {
                // Update module-level global. Write the per-module owner store
                // too, not only the flat map: `g = g.me_method()` reaches here
                // after the receiver path removed `g` from the frame and synced
                // the OLD receiver into the owner store, and a function frame
                // republishes the owner store on exit -- a flat-only write was
                // silently reverted (interpreter only; JIT was correct).
                super::interpreter_helpers::sync_flat_global(name, &value);
            } else {
                if is_first_assignment {
                    env.mark_local(name.clone());
                    env.clear_local_use_override(name);
                }
                env.insert_str(name, value);

                // If this is a first-time assignment (implicit declaration),
                // track its mutability based on naming pattern
                if is_first_assignment {
                    let immutable_by_pattern = is_immutable_by_pattern(name);
                    let is_all_caps = name.chars().all(|c| c.is_uppercase() || c.is_numeric() || c == '_')
                        && name.chars().any(|c| c.is_alphabetic());

                    if immutable_by_pattern {
                        if is_all_caps {
                            // ALL_CAPS = constant
                            crate::interpreter::const_trace("node_exec:implicit-caps-insert", name);
                            CONST_NAMES.with(|cell| cell.borrow_mut().insert(name.clone()));
                        } else {
                            // Lowercase = immutable (supports functional updates)
                            IMMUTABLE_VARS.with(|cell| cell.borrow_mut().insert(name.clone()));
                        }
                    }
                    // else: ends with _ = mutable, no tracking needed
                }

                // Also sync to MODULE_GLOBALS / owner store if it exists there (for module-level assignments)
                if let Some(v) = env.get(name).cloned() {
                    sync_module_global_write(env, name, &v);
                }
            }
        }
        Ok(Control::Next)
    } else if let Expr::FieldAccess { receiver, field } = &assign.target {
        // Handle field assignment: obj.field = value
        let field_expected_ty = if assign.op == AssignOp::Assign {
            resolve_assign_slot_type(&assign.target, env, classes)
        } else {
            None
        };
        let value = {
            let _expected_guard = super::push_expected_target_type(field_expected_ty);
            evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?
        };
        // A plain method's value receiver: keep a container / nested struct
        // this store replaces, so it does not reach the caller (no-op unless
        // the target is a `self.f...` chain inside such a method frame).
        crate::interpreter::interpreter_call::note_receiver_field_replacement(&assign.target, env, Some(&value));
        // A call-result root (`box().n = v`, `outer().row.n = v`, `boxes()[0].n = v`):
        // evaluate the call once after the RHS, then any indices, and write through.
        if let Some((target, binding)) =
            super::place::bind_call_root(&assign.target, env, functions, classes, enums, impl_methods)?
        {
            let written = write_rebound_place(
                &target,
                value,
                Some(&assign.value),
                "invalid assignment: field assignment target is not a place",
                "field assignment requires a place: a variable or call result followed by field/index projections",
                env,
                functions,
                classes,
                enums,
                impl_methods,
            );
            super::place::unbind_call_root(env, binding);
            return written;
        }
        // Get the object name (must be an identifier for now)
        if let Expr::Identifier(obj_name) = receiver.as_ref() {
            if !env.is_local(obj_name) {
                crate::interpreter::check_unlisted_selective_global(obj_name, env)?;
            }
            if forward_field_setter(obj_name, field, &value, env, functions, classes, enums, impl_methods)? {
                return Ok(Control::Next);
            }
            if let Some(obj_val) = env.remove(obj_name).map(Value::into_option_payload) {
                match obj_val {
                    Value::ClassInstance(instance) => {
                        if let Err(err) = check_unit_field_write(instance.class(), field) {
                            env.insert(obj_name.clone(), Value::ClassInstance(instance));
                            return Err(err);
                        }
                        let value = coerce_to_declared_field_init(
                            instance.class(),
                            field,
                            value,
                            classes,
                            Some(&assign.value),
                        );
                        instance.set_field(field.clone(), value);
                        env.insert(obj_name.clone(), Value::ClassInstance(instance));
                    }
                    Value::Object { class, mut fields } => {
                        if let Err(err) = check_unit_field_write(&class, field) {
                            env.insert(obj_name.clone(), Value::Object { class, fields });
                            return Err(err);
                        }
                        {
                            let bf_check = Value::Object {
                                class: class.clone(),
                                fields: Arc::clone(&fields),
                            };
                            if let Some(updated) = super::update_bitfield_field(&bf_check, field, value.clone()) {
                                env.insert(obj_name.clone(), updated);
                                return Ok(Control::Next);
                            }
                        }
                        let value = coerce_to_declared_field_init(&class, field, value, classes, Some(&assign.value));
                        Arc::make_mut(&mut fields).insert(field.clone(), value);
                        env.insert(obj_name.clone(), Value::Object { class, fields });
                    }
                    Value::Unit { value: uv, suffix, family } => {
                        let unit_name = family.clone().unwrap_or_else(|| suffix.clone());
                        env.insert(obj_name.clone(), Value::Unit { value: uv, suffix, family });
                        return Err(CompileError::semantic(format!(
                            "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                        )));
                    }
                    other => {
                        env.insert(obj_name.clone(), other);
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_ASSIGNMENT)
                            .with_help("field assignment requires an object with mutable access");
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "invalid assignment: cannot assign field on non-object value (obj `{}`, field `{}`)",
                                obj_name, field
                            ),
                            ctx,
                        ));
                    }
                }
                Ok(Control::Next)
            } else {
                let global_obj = MODULE_GLOBALS.with(|cell| cell.borrow().get(obj_name).cloned());
                if let Some(obj_val) = global_obj.map(Value::into_option_payload) {
                    match obj_val {
                        Value::ClassInstance(instance) => {
                            check_unit_field_write(instance.class(), field)?;
                            let value = coerce_to_declared_field_init(
                                instance.class(),
                                field,
                                value,
                                classes,
                                Some(&assign.value),
                            );
                            instance.set_field(field.clone(), value);
                            MODULE_GLOBALS.with(|cell| {
                                cell.borrow_mut()
                                    .insert(obj_name.clone(), Value::ClassInstance(instance));
                            });
                            Ok(Control::Next)
                        }
                        Value::Object { class, mut fields } => {
                            check_unit_field_write(&class, field)?;
                            {
                                let bf_check = Value::Object {
                                    class: class.clone(),
                                    fields: Arc::clone(&fields),
                                };
                                if let Some(updated) = super::update_bitfield_field(&bf_check, field, value.clone()) {
                                    MODULE_GLOBALS.with(|cell| {
                                        cell.borrow_mut().insert(obj_name.clone(), updated);
                                    });
                                    return Ok(Control::Next);
                                }
                            }
                            let value = coerce_to_declared_field_init(&class, field, value, classes, Some(&assign.value));
                            Arc::make_mut(&mut fields).insert(field.clone(), value);
                            MODULE_GLOBALS.with(|cell| {
                                cell.borrow_mut()
                                    .insert(obj_name.clone(), Value::Object { class, fields });
                            });
                            Ok(Control::Next)
                        }
                        Value::Unit { suffix, family, .. } => {
                            let unit_name = family.unwrap_or(suffix);
                            Err(CompileError::semantic(format!(
                                "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                            )))
                        }
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_ASSIGNMENT)
                                .with_help("field assignment requires an object with mutable access");
                            Err(CompileError::semantic_with_context(
                                format!("invalid assignment: cannot assign field on non-object value (obj `{}`, field `{}`)", obj_name, field),
                                ctx,
                            ))
                        }
                    }
                } else {
                    // Collect all known names for typo suggestion
                    let known_names: Vec<&str> = env
                        .keys()
                        .map(|s| s.as_str())
                        .chain(functions.keys().map(|s| s.as_str()))
                        .chain(classes.keys().map(|s| s.as_str()))
                        .collect();
                    // E1001 - Undefined Variable
                    let suggestion = crate::error::typo::suggest_name(obj_name, known_names.clone());
                    let mut ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("check that the variable is defined and in scope");

                    if let Some(best_match) = suggestion {
                        ctx = ctx.with_help(format!("did you mean `{}`?", best_match));
                    }

                    Err(CompileError::semantic_with_context(
                        format!("variable `{}` not found", obj_name),
                        ctx,
                    ))
                }
            }
        }
        // Case 2: Indexed object field: arr[index].field = value
        else if let Expr::Index {
            receiver: array_expr,
            index,
        } = receiver.as_ref()
        {
            if let Expr::Identifier(array_name) = array_expr.as_ref() {
                let index_value = evaluate_expr(index, env, functions, classes, enums, impl_methods)?;
                if let Some(Value::Array(mut values)) = env.get(array_name).cloned() {
                    // The integer conversion belongs to the ARRAY arm only: it
                    // used to run first, so `d["k"].v = 2` on a dict died with
                    // "cannot convert string to int" before the place path
                    // below could handle it.
                    let items = Arc::make_mut(&mut values);
                    let idx = counted_store_index(&index_value, items.len(), "array")?;
                    if idx >= items.len() {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_ASSIGNMENT)
                            .with_help("check that the array index is in bounds");
                        return Err(CompileError::semantic_with_context(
                            format!("invalid assignment: array index {} is out of bounds", idx),
                            ctx,
                        ));
                    }
                    match items[idx].clone() {
                        Value::ClassInstance(instance) => {
                            check_unit_field_write(instance.class(), field)?;
                            let value = coerce_to_declared_field_init(
                                instance.class(),
                                field,
                                value,
                                classes,
                                Some(&assign.value),
                            );
                            instance.set_field(field.clone(), value);
                            items[idx] = Value::ClassInstance(instance);
                            env.insert(array_name.clone(), Value::Array(values));
                            Ok(Control::Next)
                        }
                        Value::Object { class, mut fields } => {
                            check_unit_field_write(&class, field)?;
                            let value = coerce_to_declared_field_init(&class, field, value, classes, Some(&assign.value));
                            Arc::make_mut(&mut fields).insert(field.clone(), value);
                            items[idx] = Value::Object { class, fields };
                            env.insert(array_name.clone(), Value::Array(values));
                            Ok(Control::Next)
                        }
                        Value::Unit { suffix, family, .. } => {
                            let unit_name = family.unwrap_or(suffix);
                            Err(CompileError::semantic(format!(
                                "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                            )))
                        }
                        other => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_ASSIGNMENT)
                                .with_help("indexed field assignment requires an object element");
                            Err(CompileError::semantic_with_context(
                                format!(
                                    "invalid assignment: cannot set field on {} array element",
                                    other.type_name()
                                ),
                                ctx,
                            ))
                        }
                    }
                } else {
                    // Not a local array binding (dict-rooted, module global,
                    // class instance, ...). It may still be a writable place:
                    // the index is already evaluated, so build the place
                    // directly instead of re-running the index expression.
                    if env.contains_key(array_name) {
                        let place = super::place::Place {
                            root: array_name.clone(),
                            root_instance: None,
                            projections: vec![
                                super::place::Projection::Index(index_value),
                                super::place::Projection::Field(field.clone()),
                            ],
                        };
                        let value = coerce_store_at_place_init(env, &place, value, classes, Some(&assign.value));
                        if checked_write_place(env, &place, value)? {
                            return Ok(Control::Next);
                        }
                    }
                    let ctx = ErrorContext::new()
                        .with_code(codes::INVALID_ASSIGNMENT)
                        .with_help("indexed field assignment requires an array identifier");
                    Err(CompileError::semantic_with_context(
                        "invalid assignment: indexed field receiver is not an array",
                        ctx,
                    ))
                }
            } else {
                // The indexed receiver is itself a projection (`self.rows[i].f = v`,
                // `a.b[i].c = v`, `grid[i][j].c = v`). These are ordinary places;
                // `place::resolve_place` + `write_place` walk an arbitrary
                // projection chain with `Arc::make_mut`, preserving the COW
                // value-semantics contract. Rejecting them forced a
                // read-modify-write workaround whose intermediate binding
                // aliases the inner container, making every write O(n).
                if let Some(place) =
                    super::place::resolve_place(&assign.target, env, functions, classes, enums, impl_methods)?
                {
                    let value = coerce_store_at_place_init(env, &place, value, classes, Some(&assign.value));
                    if checked_write_place(env, &place, value)? {
                        return Ok(Control::Next);
                    }
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("indexed field assignment requires a variable followed by field/index projections");
                Err(CompileError::semantic_with_context(
                    "invalid assignment: indexed field assignment target is not a writable place",
                    ctx,
                ))
            }
        }
        // Case 3: Nested field access: obj.inner.field = value
        else if let Expr::FieldAccess {
            receiver: inner_receiver,
            field: inner_field,
        } = receiver.as_ref()
        {
            if let Expr::Identifier(obj_name) = inner_receiver.as_ref() {
                if let Some(obj_val) = env.remove(obj_name).map(Value::into_option_payload) {
                    match obj_val {
                        Value::Object { class, mut fields } => {
                            // Get the inner object
                            if let Some(inner_val) = fields.get(inner_field).cloned() {
                                match inner_val {
                                    Value::Object {
                                        class: inner_class,
                                        fields: inner_fields,
                                    } => {
                                        // Set the field on the inner object
                                        let mut inner_fields = inner_fields;
                                        let value = coerce_to_declared_field_init(
                                            &inner_class,
                                            field,
                                            value,
                                            classes,
                                            Some(&assign.value),
                                        );
                                        Arc::make_mut(&mut inner_fields).insert(field.clone(), value);
                                        // Update the inner object in the outer object
                                        Arc::make_mut(&mut fields).insert(
                                            inner_field.clone(),
                                            Value::Object {
                                                class: inner_class,
                                                fields: inner_fields,
                                            },
                                        );
                                        // Update the outer object in env
                                        env.insert(obj_name.clone(), Value::Object { class, fields });
                                        Ok(Control::Next)
                                    }
                                    // A class-typed field of a struct holds a shared
                                    // reference (SIMPLE_INTERP_CLASS_REF carrier): mutate
                                    // the instance in place so every alias observes it.
                                    Value::ClassInstance(inner_inst) => {
                                        if let Err(err) = check_unit_field_write(inner_inst.class(), field) {
                                            env.insert(obj_name.clone(), Value::Object { class, fields });
                                            return Err(err);
                                        }
                                        let value = coerce_to_declared_field_init(
                                            inner_inst.class(),
                                            field,
                                            value,
                                            classes,
                                            Some(&assign.value),
                                        );
                                        inner_inst.set_field(field.clone(), value);
                                        env.insert(obj_name.clone(), Value::Object { class, fields });
                                        Ok(Control::Next)
                                    }
                                    Value::Unit { suffix, family, .. } => {
                                        let unit_name = family.unwrap_or(suffix);
                                        env.insert(obj_name.clone(), Value::Object { class, fields });
                                        Err(CompileError::semantic(format!(
                                            "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                                        )))
                                    }
                                    _ => {
                                        let ctx = ErrorContext::new()
                                            .with_code(codes::INVALID_ASSIGNMENT)
                                            .with_help("nested field assignment requires inner value to be an object");
                                        Err(CompileError::semantic_with_context(
                                            format!(
                                                "invalid assignment: cannot assign field '{}' on non-object field '{}'",
                                                field, inner_field
                                            ),
                                            ctx,
                                        ))
                                    }
                                }
                            } else {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::UNDEFINED_FIELD)
                                    .with_help("check the field name");
                                Err(CompileError::semantic_with_context(
                                    format!("field '{}' not found on object", inner_field),
                                    ctx,
                                ))
                            }
                        }
                        // Class instances (`self` inside methods, any class-typed
                        // variable) use shared interior mutability: mutate the
                        // inner value through the instance's field lock.
                        Value::ClassInstance(instance) => {
                            let inner_val = instance.field(inner_field);
                            let result = match inner_val {
                                Some(Value::ClassInstance(inner_inst)) => {
                                    check_unit_field_write(inner_inst.class(), field)?;
                                    let value = coerce_to_declared_field_init(
                                        inner_inst.class(),
                                        field,
                                        value,
                                        classes,
                                        Some(&assign.value),
                                    );
                                    inner_inst.set_field(field.clone(), value);
                                    Ok(Control::Next)
                                }
                                Some(Value::Object {
                                    class: inner_class,
                                    fields: inner_fields,
                                }) => {
                                    check_unit_field_write(&inner_class, field)?;
                                    let mut inner_fields = inner_fields;
                                    let value = coerce_to_declared_field_init(
                                        &inner_class,
                                        field,
                                        value,
                                        classes,
                                        Some(&assign.value),
                                    );
                                    Arc::make_mut(&mut inner_fields).insert(field.clone(), value);
                                    instance.set_field(
                                        inner_field.clone(),
                                        Value::Object {
                                            class: inner_class,
                                            fields: inner_fields,
                                        },
                                    );
                                    Ok(Control::Next)
                                }
                                Some(Value::Unit { suffix, family, .. }) => {
                                    let unit_name = family.unwrap_or(suffix);
                                    Err(CompileError::semantic(format!(
                                        "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                                    )))
                                }
                                Some(_) => {
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::INVALID_ASSIGNMENT)
                                        .with_help("nested field assignment requires inner value to be an object");
                                    Err(CompileError::semantic_with_context(
                                        format!(
                                            "invalid assignment: cannot assign field '{}' on non-object field '{}'",
                                            field, inner_field
                                        ),
                                        ctx,
                                    ))
                                }
                                None => {
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::UNDEFINED_FIELD)
                                        .with_help("check the field name");
                                    Err(CompileError::semantic_with_context(
                                        format!("field '{}' not found on object", inner_field),
                                        ctx,
                                    ))
                                }
                            };
                            env.insert(obj_name.clone(), Value::ClassInstance(instance));
                            result
                        }
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_ASSIGNMENT)
                                .with_help("nested field assignment requires an object");
                            Err(CompileError::semantic_with_context(
                                format!("invalid assignment: cannot assign field on non-object value (obj `{}`, field `{}`)", obj_name, field),
                                ctx,
                            ))
                        }
                    }
                } else {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("check that the variable is defined and in scope");
                    Err(CompileError::semantic_with_context(
                        format!("variable '{}' not found", obj_name),
                        ctx,
                    ))
                }
            } else {
                // Deeper than the hand-written two-level cases (e.g.
                // `a.b.c.d = v`, `a[i].b.c = v`). Resolve the general place and
                // write through it. This is what used to be rejected with
                // "deeply nested field access requires intermediate variables".
                if let Some(place) =
                    super::place::resolve_place(&assign.target, env, functions, classes, enums, impl_methods)?
                {
                    let value = coerce_store_at_place_init(env, &place, value, classes, Some(&assign.value));
                    if checked_write_place(env, &place, value)? {
                        return Ok(Control::Next);
                    }
                }
                let ctx = ErrorContext::new().with_code(codes::INVALID_ASSIGNMENT).with_help(
                    "the assignment target is not a writable place; check that every field and index on the path exists",
                );
                Err(CompileError::semantic_with_context(
                    "invalid assignment: nested field assignment target is not a writable place",
                    ctx,
                ))
            }
        } else {
            // The object of the field access is neither an identifier nor a
            // simple nested field/index access. It may still be a place
            // (arbitrary projection chains are supported); only genuine
            // temporaries fall through to the error.
            if let Some(place) =
                super::place::resolve_place(&assign.target, env, functions, classes, enums, impl_methods)?
            {
                let value = coerce_store_at_place_init(env, &place, value, classes, Some(&assign.value));
                if checked_write_place(env, &place, value)? {
                    return Ok(Control::Next);
                }
            }
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_ASSIGNMENT)
                .with_help("field assignment requires a place: a variable followed by field/index projections");
            Err(CompileError::semantic_with_context(
                "invalid assignment: field assignment target is not a place",
                ctx,
            ))
        }
    } else if let Expr::Index { receiver, index } = &assign.target {
        // Handle index assignment: arr[i] = value or dict["key"] = value or self.dict[key] = value
        let mut value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
        let receiver_numeric_elem = super::numeric_array::static_kind(receiver, env, functions, classes)
            .and_then(|kind| kind.element());
        let receiver_is_float_array = receiver_numeric_elem
            .is_some_and(|elem| matches!(elem, super::numeric_array::NumericKind::F32 | super::numeric_array::NumericKind::F64));
        if let Some(elem) = receiver_numeric_elem {
            let allow_int_widen = matches!(
                &assign.value,
                Expr::Integer(_) | Expr::TypedInteger(_, _)
            ) || super::numeric_array::static_kind(&assign.value, env, functions, classes)
                == Some(super::numeric_array::NumericKind::INTEGER);
            value = elem.checked_element(value, allow_int_widen)?;
        }
        if assign.op == AssignOp::Assign && !receiver_is_float_array {
            if let Some(slot_ty) = resolve_assign_slot_type(&assign.target, env, classes) {
                let resolved_slot = super::resolve_declared_type_alias(&slot_ty);
                if let Some(inner) = flat_optional_inner(&resolved_slot) {
                    value = normalize_optional_array_element(value, inner);
                } else {
                    value = coerce_to_declared_type(value, Some(&slot_ty));
                }
            }
        }
        // A call-result root (`get()[i()] = v`): evaluate the call once after
        // the RHS, then the indices, and write through the bound result.
        if let Some((target, binding)) =
            super::place::bind_call_root(&assign.target, env, functions, classes, enums, impl_methods)?
        {
            let written = write_rebound_place(
                &target,
                value,
                Some(&assign.value),
                "invalid assignment: invalid index assignment",
                "the indexed place does not exist or cannot be written",
                env,
                functions,
                classes,
                enums,
                impl_methods,
            );
            super::place::unbind_call_root(env, binding);
            return written;
        }
        // Evaluation order contract (owner decision 2026-11-06, data plan W2a):
        // RHS first, then the place — receiver, then index subexpressions
        // outer to inner — each exactly once. A receiver whose path holds an
        // index subexpression (`boxes[r()].items[i()]`, `grid[r()][i()]`) is
        // resolved as a place so its indices run before this one.
        if index_may_have_effects(receiver) {
            if let Some(place) =
                super::place::resolve_place(&assign.target, env, functions, classes, enums, impl_methods)?
            {
                super::place::refresh_module_global_root(env, &place.root);
                if checked_write_place(env, &place, value)? {
                    return Ok(Control::Next);
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("the indexed place does not exist or cannot be written");
                return Err(CompileError::semantic_with_context("invalid assignment: invalid index assignment", ctx));
            }
        }
        let index_val = evaluate_expr(index, env, functions, classes, enums, impl_methods)?;

        // `o.f[i] = v` / `a.b.f[i] = v` where `f` is declared `[uN]`: coerce the
        // element to the declared width (bug
        // seed_interp_u64_field_store_not_coerced_2026-11-03). Done once up
        // front because the container paths below are many and bespoke.
        if matches!(receiver.as_ref(), Expr::FieldAccess { .. }) && is_pure_place_expr(receiver) {
            if let Some(field_place) =
                super::place::resolve_place(receiver, env, functions, classes, enums, impl_methods)?
            {
                value = coerce_store_at_field_place_init(
                    env,
                    &field_place,
                    true,
                    value,
                    classes,
                    Some(&assign.value),
                );
            }
        }

        // Case 1: Plain identifier: arr[i] = value
        if let Expr::Identifier(container_name) = receiver.as_ref() {
            if !env.is_local(container_name) {
                crate::interpreter::check_unlisted_selective_global(container_name, env)?;
            }
            // Same-file module variables live in both the evaluation env and
            // MODULE_GLOBALS. Identifier reads deliberately treat
            // MODULE_GLOBALS as authoritative for a non-local binding (see
            // expr/literals.rs), so classify this BEFORE the local in-place
            // path. Otherwise the first global COW write leaves a uniquely
            // owned stale Env snapshot, and the next loop iteration mutates
            // that snapshot then returns without publishing.
            //
            // A true local may shadow a same-named module global, while an
            // owner-qualified imported global belongs to its owner store;
            // keep both on the existing Env path. Check the allocation-free
            // flat-store membership first so unrelated writes do not clone
            // owner/name metadata through `global_binding`.
            let is_module_global = !env.is_local(container_name)
                && MODULE_GLOBALS.with(|cell| cell.borrow().contains_key(container_name))
                && env.global_binding(container_name).is_none();

            if is_module_global {
                if let Some(unhandled_value) = try_assign_module_global_index(container_name, &index_val, value, env)? {
                    value = unhandled_value;
                } else {
                    return Ok(Control::Next);
                }
            }

            // An owner-bound module-global array written from a function
            // (`val_ints[idx] = n` in value.spl) is not `is_module_global`
            // (it has a `global_binding`), so it took the generic path below,
            // whose `env.get(..).cloned()` + `Arc::make_mut` deep-copied the
            // WHOLE array on every element write: the live owner store and the
            // flat MODULE_GLOBALS mirror both pin the same Arc. That made
            // arena-style interpreters (`core_interpret`) quadratic in their
            // value count. Park the store copies exactly as the `g.push(x)`
            // path does (`release_global_aliases`), mutate the now-unique Arc
            // in place, then re-publish it to both stores. Only for a binding
            // the executing module owns under the same name; any other
            // binding keeps the generic copy-and-publish path.
            // doc/08_tracking/bug/seed_interp_global_array_index_store_cow_quadratic_2026-11-13.md
            if !is_module_global
                && matches!(env.get(container_name), Some(Value::Array(_)))
                && super::interpreter_helpers::owns_global_binding(container_name, env)
            {
                let len = match env.get(container_name) {
                    Some(Value::Array(items)) => items.len(),
                    _ => 0,
                };
                let idx = write_index_value(&index_val, len)?;
                if super::interpreter_helpers::release_global_aliases(container_name, env) {
                    if let Some(Value::Array(arc)) = env.get_mut(container_name) {
                        crate::perf_counters::bump(&crate::perf_counters::INDEX_STORE_GLOBAL_IN_PLACE, 1);
                        let res = Arc::make_mut(arc).checked_assign_index(idx, value);
                        let current = Value::Array(Arc::clone(arc));
                        super::interpreter_helpers::sync_flat_global(container_name, &current);
                        env.refresh_scope(crate::interpreter::owned_globals_snapshot());
                        res?;
                        return Ok(Control::Next);
                    }
                    // Unreachable (release promoted the binding), but never
                    // leave the stores parked.
                    if let Some(current) = env.get(container_name).cloned() {
                        super::interpreter_helpers::sync_flat_global(container_name, &current);
                    }
                    env.refresh_scope(crate::interpreter::owned_globals_snapshot());
                }
            }

            // Fast in-place path for a local array/dict that is PROVABLY
            // unaliased (Arc strong_count == 1, no weak refs): mutate in place,
            // avoiding the O(n) copy-on-write clone the `.cloned()` path below
            // performs on every element write. When the container is shared
            // (another variable aliases it) we fall through to the clone path,
            // preserving value semantics. Globals/tuples/__setitem__ also fall
            // through.
            let case1_unique = match env.get(container_name) {
                Some(Value::Array(arc)) => Arc::strong_count(arc) == 1 && Arc::weak_count(arc) == 0,
                Some(Value::Dict(arc)) => Arc::strong_count(arc) == 1 && Arc::weak_count(arc) == 0,
                Some(Value::ByteArray(arc)) => Arc::strong_count(arc) == 1 && Arc::weak_count(arc) == 0,
                _ => false,
            };
            if !is_module_global && case1_unique {
                if let Some(slot) = env.get_mut(container_name) {
                    match slot {
                        Value::ByteArray(arc) => {
                            if let Some(bytes) = Arc::get_mut(arc) {
                                let byte = value.as_int()? as u8;
                                let idx = write_index_value(&index_val, bytes.len())?;
                                bytes[idx] = byte;
                                return Ok(Control::Next);
                            }
                        }
                        Value::Array(arc) => {
                            if let Some(arr) = Arc::get_mut(arc) {
                                let idx = write_index_value(&index_val, arr.len())?;
                                arr.checked_assign_index(idx, value)?;
                                return Ok(Control::Next);
                            }
                        }
                        Value::Dict(dict) => {
                            if let Some(map) = Arc::get_mut(dict) {
                                map.insert(index_val.to_key_string(), Value::wrap_dict_entry(&index_val, value));
                                return Ok(Control::Next);
                            }
                        }
                        _ => {}
                    }
                }
            }
            let env_container = env.get(container_name).cloned();
            let container = if is_module_global {
                env_container.or_else(|| MODULE_GLOBALS.with(|cell| cell.borrow().get(container_name).cloned()))
            } else {
                env_container
            };

            if let Some(container) = container {
                let new_container = match container {
                    Value::Array(mut arc) => {
                        if crate::perf_counters::enabled() && Arc::strong_count(&arc) > 1 {
                            crate::perf_counters::bump(&crate::perf_counters::INDEX_STORE_COW_CLONES, 1);
                            crate::perf_counters::bump(
                                &crate::perf_counters::INDEX_STORE_COW_ELEMS_CLONED,
                                arc.len() as u64,
                            );
                            crate::perf_counters::trace_array("index_store_cow", container_name, arc.len());
                        }
                        let arr = Arc::make_mut(&mut arc);
                        let idx = write_index_value(&index_val, arr.len())?;
                        arr.checked_assign_index(idx, value)?;
                        Value::Array(arc)
                    }
                    // Fixed-size array module state (`var t: [T; N]`): in-bounds
                    // element write only; the size is part of the type.
                    Value::FixedSizeArray { size, mut data } => {
                        let idx = counted_store_index(&index_val, data.len(), "array")?;
                        if idx >= data.len() {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INDEX_OUT_OF_BOUNDS)
                                .with_help(format!("fixed-size array has {} element(s)", data.len()))
                                .with_note(format!("index {} is out of bounds", idx));
                            return Err(CompileError::semantic_with_context(
                                format!(
                                    "index out of bounds: array index {} out of bounds (len={})",
                                    idx,
                                    data.len()
                                ),
                                ctx,
                            ));
                        }
                        data[idx] = value;
                        Value::FixedSizeArray { size, data }
                    }
                    // `rt_bytes_alloc` / `rt_byte_array_new` hand back a packed
                    // `Value::ByteArray`; `var buf = rt_bytes_alloc(n); buf[i] = b`
                    // must work like the field paths below. Frozen stays rejected.
                    Value::ByteArray(mut arc) => {
                        let byte = value.as_int()? as u8;
                        let bytes = Arc::make_mut(&mut arc);
                        let idx = write_index_value(&index_val, bytes.len())?;
                        bytes[idx] = byte;
                        Value::ByteArray(arc)
                    }
                    Value::Dict(mut dict) => {
                        let key = index_val.to_key_string();
                        let stored = Value::wrap_dict_entry(&index_val, value);
                        crate::interpreter::interpreter_call::namespace_make_mut_for_write(&mut dict)?.insert(key, stored);
                        Value::Dict(dict)
                    }
                    Value::Tuple(mut tup) => {
                        let idx = counted_store_index(&index_val, tup.len(), "tuple")?;
                        if idx < tup.len() {
                            tup[idx] = value;
                            Value::Tuple(tup)
                        } else {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INDEX_OUT_OF_BOUNDS)
                                .with_help(format!("tuple has {} element(s)", tup.len()))
                                .with_note(format!("index {} is out of bounds", idx));
                            return Err(CompileError::semantic_with_context(
                                format!(
                                    "index out of bounds: tuple index {} out of bounds (len={})",
                                    idx,
                                    tup.len()
                                ),
                                ctx,
                            ));
                        }
                    }
                    // __setitem__ dispatch for Object types (e.g., GpuBuffer, List)
                    Value::Object {
                        ref class, ref fields, ..
                    } => {
                        let setitem_method = classes
                            .get(class.as_str())
                            .and_then(|cd| cd.methods.iter().find(|m| m.name == "__setitem__").cloned())
                            .map(Arc::new)
                            .or_else(|| {
                                impl_methods
                                    .get(class.as_str())
                                    .and_then(|ms| ms.iter().find(|m| m.name == "__setitem__").cloned())
                            });
                        if let Some(method) = setitem_method {
                            let self_ctx = Some((class.as_str(), fields));
                            crate::interpreter::interpreter_call::exec_function_with_values_and_self(
                                &method,
                                &[index_val, value],
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                                self_ctx,
                            )?;
                            // Re-read the container to get updated self (me methods mutate)
                            // For mutable methods (me), the object may have been updated in env
                            container.clone()
                        } else {
                            let ctx = ErrorContext::new().with_code(codes::INVALID_ASSIGNMENT).with_help(
                                "index assignment requires an array, dict, tuple, or object with __setitem__",
                            );
                            return Err(CompileError::semantic_with_context(
                                format!(
                                    "invalid assignment: cannot index assign value of type {}",
                                    container.type_name()
                                ),
                                ctx,
                            ));
                        }
                    }
                    _ => {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_ASSIGNMENT)
                            .with_help("index assignment requires an array, dict, tuple, or object with __setitem__");
                        return Err(CompileError::semantic_with_context(
                            format!(
                                "invalid assignment: cannot index assign value of type {}",
                                container.type_name()
                            ),
                            ctx,
                        ));
                    }
                };

                // Update the correct storage
                if is_module_global {
                    // Publish to both MODULE_GLOBALS and the owning store (`<entry>`
                    // or CURRENT_EXEC_MODULE). The non-local env entry remains as
                    // the module-load name-precedence snapshot.
                    super::interpreter_helpers::sync_flat_global(container_name, &new_container);
                    if env.scope().is_some() {
                        env.refresh_scope(crate::interpreter::owned_globals_snapshot());
                    }
                } else {
                    env.insert(container_name.clone(), new_container);
                }
                Ok(Control::Next)
            } else {
                // E1001 - Undefined Variable
                let ctx = ErrorContext::new()
                    .with_code(codes::UNDEFINED_VARIABLE)
                    .with_help("check that the variable is defined and in scope");
                Err(CompileError::semantic_with_context(
                    format!("variable `{}` not found", container_name),
                    ctx,
                ))
            }
        }
        // Case 2: Field access: self.dict[key] = value or obj.arr[i] = value
        else if let Expr::FieldAccess {
            receiver: obj_expr,
            field: field_name,
        } = receiver.as_ref()
        {
            if let Expr::Identifier(obj_name) = obj_expr.as_ref() {
                // Fast in-place path for the hot `self.buf[i] = color` raster
                // loop: mutate the field array in place only when it is PROVABLY
                // unaliased (Arc strong_count == 1, checked again via
                // Arc::get_mut), avoiding the O(n) clone the `.cloned()` path
                // below does on every write. A shared array (e.g. captured by
                // another variable) falls through to the clone path, preserving
                // value semantics.
                let case2_unique = match env.get(obj_name) {
                    Some(Value::Object { fields, .. }) => match fields.get(field_name) {
                        Some(Value::Array(arc)) => Arc::strong_count(arc) == 1 && Arc::weak_count(arc) == 0,
                        Some(Value::Dict(arc)) => Arc::strong_count(arc) == 1 && Arc::weak_count(arc) == 0,
                        Some(Value::ByteArray(arc)) => Arc::strong_count(arc) == 1 && Arc::weak_count(arc) == 0,
                        _ => false,
                    },
                    _ => false,
                };
                if case2_unique {
                    if let Some(Value::Object { fields, .. }) = env.get_mut(obj_name) {
                        if let Some(fmap) = Arc::get_mut(fields) {
                            if let Some(slot) = fmap.get_mut(field_name) {
                                match slot {
                                    Value::Array(arc) => {
                                        if let Some(arr) = Arc::get_mut(arc) {
                                            let idx = write_index_value(&index_val, arr.len())?;
                                            arr.checked_assign_index(idx, value)?;
                                            return Ok(Control::Next);
                                        }
                                    }
                                    // Packed `[u8]` (`rt_bytes_alloc`): same write as the
                                    // `Value::Object` slow path below (`as_int() as u8`,
                                    // zero-fill on growth), minus its per-write clone of
                                    // the whole buffer -- O(n) per byte, which turned a
                                    // 33 MB fill loop into a hang.
                                    Value::ByteArray(arc) => {
                                        if let Some(bytes) = Arc::get_mut(arc) {
                                            let byte = value.as_int()? as u8;
                                            let idx = write_index_value(&index_val, bytes.len())?;
                                            bytes[idx] = byte;
                                            return Ok(Control::Next);
                                        }
                                    }
                                    Value::Dict(dict) => {
                                        if let Some(map) = Arc::get_mut(dict) {
                                            map.insert(
                                                index_val.to_key_string(),
                                                Value::wrap_dict_entry(&index_val, value),
                                            );
                                            return Ok(Control::Next);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                if let Some(obj_val) = env.get(obj_name).cloned() {
                    match obj_val {
                        Value::ClassInstance(instance) => {
                            // Mutate in place under the instance's field lock so hot
                            // raster loops (`self.buf[i] = color`) do not clone the
                            // whole container per write. Resolve the index/key BEFORE
                            // taking the field lock: index_val could reference this
                            // same instance, and re-entering its RwLock inside
                            // field_mut would deadlock.
                            let pre_key = index_val.to_key_string();
                            let mutated = instance.field_mut(field_name, |slot| -> Result<(), CompileError> {
                                match slot {
                                    Value::Array(arc) => {
                                        let arr = Arc::make_mut(arc);
                                        let idx = write_index_value(&index_val, arr.len())?;
                                        arr.checked_assign_index(idx, value.clone())?;
                                        Ok(())
                                    }
                                    // A buffer handed back by a runtime allocator
                                    // (`rt_byte_array_new`, `rt_bytes_alloc`) is a
                                    // `Value::ByteArray`, not a `Value::Array`, so
                                    // without this arm `self.buf[i] = v` fell to the
                                    // catch-all and failed with "cannot index assign
                                    // to field `buf` of type array" — a message that
                                    // names the type it just refused. Every
                                    // preallocate-then-fill module was pushed onto a
                                    // dead path by that. See
                                    // doc/08_tracking/bug/interpreter_raw_array_and_glob_import_gaps_2026-08-21.md item 1.
                                    // Frozen variants are deliberately NOT accepted:
                                    // rejecting a write to a frozen buffer is correct.
                                    Value::ByteArray(arc) => {
                                        let byte = value.as_int()? as u8;
                                        let bytes = Arc::make_mut(arc);
                                        let idx = write_index_value(&index_val, bytes.len())?;
                                        bytes[idx] = byte;
                                        Ok(())
                                    }
                                    // A fixed-size array has a declared length that an
                                    // index assignment must not change, so an
                                    // out-of-range index is an error rather than a grow.
                                    Value::FixedSizeArray { data, .. } => {
                                        let idx = counted_store_index(&index_val, data.len(), "array")?;
                                        if idx < data.len() {
                                            data[idx] = value.clone();
                                            Ok(())
                                        } else {
                                            let ctx = ErrorContext::new()
                                                .with_code(codes::INDEX_OUT_OF_BOUNDS)
                                                .with_help(format!("array has {} element(s)", data.len()))
                                                .with_note(format!("index {} is out of bounds", idx));
                                            Err(CompileError::semantic_with_context(
                                                format!(
                                                    "index out of bounds: array index {} out of bounds (len={})",
                                                    idx,
                                                    data.len()
                                                ),
                                                ctx,
                                            ))
                                        }
                                    }
                                    Value::Dict(dict) => {
                                        let stored = Value::wrap_dict_entry(&index_val, value.clone());
                                        crate::interpreter::interpreter_call::namespace_make_mut_for_write(dict)?.insert(pre_key.clone(), stored);
                                        Ok(())
                                    }
                                    Value::Tuple(tup) => {
                                        let idx = counted_store_index(&index_val, tup.len(), "tuple")?;
                                        if idx < tup.len() {
                                            tup[idx] = value.clone();
                                            Ok(())
                                        } else {
                                            let ctx = ErrorContext::new()
                                                .with_code(codes::INDEX_OUT_OF_BOUNDS)
                                                .with_help(format!("tuple has {} element(s)", tup.len()))
                                                .with_note(format!("index {} is out of bounds", idx));
                                            Err(CompileError::semantic_with_context(
                                                format!(
                                                    "index out of bounds: tuple index {} out of bounds (len={})",
                                                    idx,
                                                    tup.len()
                                                ),
                                                ctx,
                                            ))
                                        }
                                    }
                                    other => {
                                        let ctx = ErrorContext::new()
                                            .with_code(codes::INVALID_ASSIGNMENT)
                                            .with_help("index assignment requires an array, dict, or tuple");
                                        Err(CompileError::semantic_with_context(
                                            format!(
                                                "invalid assignment: cannot index assign to field `{}` of type {}",
                                                field_name,
                                                other.type_name()
                                            ),
                                            ctx,
                                        ))
                                    }
                                }
                            });
                            match mutated {
                                Some(result) => {
                                    result?;
                                    Ok(Control::Next)
                                }
                                None => {
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::INVALID_ASSIGNMENT)
                                        .with_help("field does not exist on this object");
                                    Err(CompileError::semantic_with_context(
                                        format!("invalid assignment: field `{}` not found on object", field_name),
                                        ctx,
                                    ))
                                }
                            }
                        }
                        Value::Object { class, fields } => {
                            let mut fields = fields;
                            if let Some(container) = fields.get(field_name).cloned() {
                                let new_container = match container {
                                    Value::Array(mut arc) => {
                                        let arr = Arc::make_mut(&mut arc);
                                        let idx = write_index_value(&index_val, arr.len())?;
                                        arr.checked_assign_index(idx, value)?;
                                        Value::Array(arc)
                                    }
                                    // Same runtime-allocator buffer case as the
                                    // ClassInstance path above (`rt_byte_array_new` /
                                    // `rt_bytes_alloc` hand back a `Value::ByteArray`,
                                    // not a `Value::Array`). Frozen variants stay
                                    // rejected on purpose.
                                    Value::ByteArray(mut arc) => {
                                        let byte = value.as_int()? as u8;
                                        let bytes = Arc::make_mut(&mut arc);
                                        let idx = write_index_value(&index_val, bytes.len())?;
                                        bytes[idx] = byte;
                                        Value::ByteArray(arc)
                                    }
                                    Value::FixedSizeArray { mut data, size } => {
                                        let idx = counted_store_index(&index_val, data.len(), "array")?;
                                        if idx < data.len() {
                                            data[idx] = value;
                                            Value::FixedSizeArray { data, size }
                                        } else {
                                            let ctx = ErrorContext::new()
                                                .with_code(codes::INDEX_OUT_OF_BOUNDS)
                                                .with_help(format!("array has {} element(s)", data.len()))
                                                .with_note(format!("index {} is out of bounds", idx));
                                            return Err(CompileError::semantic_with_context(
                                                format!(
                                                    "index out of bounds: array index {} out of bounds (len={})",
                                                    idx,
                                                    data.len()
                                                ),
                                                ctx,
                                            ));
                                        }
                                    }
                                    Value::Dict(mut dict) => {
                                        let key = index_val.to_key_string();
                                        let stored = Value::wrap_dict_entry(&index_val, value);
                                        crate::interpreter::interpreter_call::namespace_make_mut_for_write(&mut dict)?.insert(key, stored);
                                        Value::Dict(dict)
                                    }
                                    Value::Tuple(mut tup) => {
                                        let idx = counted_store_index(&index_val, tup.len(), "tuple")?;
                                        if idx < tup.len() {
                                            tup[idx] = value;
                                            Value::Tuple(tup)
                                        } else {
                                            let ctx = ErrorContext::new()
                                                .with_code(codes::INDEX_OUT_OF_BOUNDS)
                                                .with_help(format!("tuple has {} element(s)", tup.len()))
                                                .with_note(format!("index {} is out of bounds", idx));
                                            return Err(CompileError::semantic_with_context(
                                                format!(
                                                    "index out of bounds: tuple index {} out of bounds (len={})",
                                                    idx,
                                                    tup.len()
                                                ),
                                                ctx,
                                            ));
                                        }
                                    }
                                    _ => {
                                        let ctx = ErrorContext::new()
                                            .with_code(codes::INVALID_ASSIGNMENT)
                                            .with_help("index assignment requires an array, dict, or tuple");
                                        return Err(CompileError::semantic_with_context(
                                            format!(
                                                "invalid assignment: cannot index assign to field `{}` of type {}",
                                                field_name,
                                                container.type_name()
                                            ),
                                            ctx,
                                        ));
                                    }
                                };
                                Arc::make_mut(&mut fields).insert(field_name.clone(), new_container);
                                env.insert(obj_name.clone(), Value::Object { class, fields });
                                Ok(Control::Next)
                            } else {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::INVALID_ASSIGNMENT)
                                    .with_help("field does not exist on this object");
                                Err(CompileError::semantic_with_context(
                                    format!("invalid assignment: field `{}` not found on object", field_name),
                                    ctx,
                                ))
                            }
                        }
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_ASSIGNMENT)
                                .with_help("field assignment requires an object with mutable access");
                            Err(CompileError::semantic_with_context(
                                "invalid assignment: cannot assign field index on non-object value",
                                ctx,
                            ))
                        }
                    }
                } else {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("check that the variable is defined and in scope");
                    Err(CompileError::semantic_with_context(
                        format!("variable `{}` not found", obj_name),
                        ctx,
                    ))
                }
            } else if let Expr::FieldAccess {
                receiver: inner_obj_expr,
                field: inner_field_name,
            } = obj_expr.as_ref()
            {
                // Handle nested field access: self.ctx.dict[key] = value
                // This is obj.field1.field2[index] = value
                if let Expr::Identifier(root_name) = inner_obj_expr.as_ref() {
                    // Walk root -> inner -> leaf through `env.get_mut` with
                    // `Arc::make_mut` at each hop, instead of cloning each level
                    // out of `env` first. The previous shape cloned the root
                    // object, then the inner object, then the leaf container --
                    // so the leaf `Arc` was ALIASED and the `Arc::make_mut` in the
                    // arms below deep-copied the WHOLE dict/array on every single
                    // write. `self.inner.d[k] = v` was therefore quadratic
                    // (12,497,500 entries copied over 5,000 writes at n = 5,000)
                    // while its one-level sibling `self.d[k] = v` was O(1). Every
                    // arm below is unchanged, including the array/byte-array
                    // auto-extend and both out-of-range errors; only *where* the
                    // container lives while it is mutated is different, and
                    // `Arc::make_mut` keeps the copy-on-write contract intact at
                    // each hop (a genuinely aliased object/dict/array still
                    // deep-copies exactly once, before it is touched).
                    let container_slot = match env.get_mut(root_name) {
                        Some(Value::Object {
                            fields: root_fields, ..
                        }) => match Arc::make_mut(root_fields).get_mut(inner_field_name) {
                            Some(Value::Object {
                                fields: inner_fields, ..
                            }) => Arc::make_mut(inner_fields).get_mut(field_name),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(slot) = container_slot {
                        match slot {
                            Value::Array(arc) => {
                                let arr = Arc::make_mut(arc);
                                let idx = write_index_value(&index_val, arr.len())?;
                                arr.checked_assign_index(idx, value)?;
                            }
                            // Same runtime-allocator buffer case as the
                            // ClassInstance path above (`rt_byte_array_new` /
                            // `rt_bytes_alloc` hand back a `Value::ByteArray`,
                            // not a `Value::Array`). Frozen variants stay
                            // rejected on purpose.
                            Value::ByteArray(arc) => {
                                let byte = value.as_int()? as u8;
                                let bytes = Arc::make_mut(arc);
                                let idx = write_index_value(&index_val, bytes.len())?;
                                bytes[idx] = byte;
                            }
                            Value::FixedSizeArray { data, .. } => {
                                let idx = counted_store_index(&index_val, data.len(), "array")?;
                                if idx < data.len() {
                                    data[idx] = value;
                                } else {
                                    let ctx = ErrorContext::new()
                                        .with_code(codes::INDEX_OUT_OF_BOUNDS)
                                        .with_help(format!("array has {} element(s)", data.len()))
                                        .with_note(format!("index {} is out of bounds", idx));
                                    return Err(CompileError::semantic_with_context(
                                        format!(
                                            "index out of bounds: array index {} out of bounds (len={})",
                                            idx,
                                            data.len()
                                        ),
                                        ctx,
                                    ));
                                }
                            }
                            Value::Dict(dict) => {
                                let key = index_val.to_key_string();
                                let stored = Value::wrap_dict_entry(&index_val, value);
                                crate::interpreter::interpreter_call::namespace_make_mut_for_write(dict)?.insert(key, stored);
                            }
                            other => {
                                let ctx = ErrorContext::new()
                                    .with_code(codes::INVALID_ASSIGNMENT)
                                    .with_help("nested index assignment requires an array or dict");
                                return Err(CompileError::semantic_with_context(
                                    format!(
                                        "invalid assignment: cannot index assign to field `{}` of type {}",
                                        field_name,
                                        other.type_name()
                                    ),
                                    ctx,
                                ));
                            }
                        }
                        return Ok(Control::Next);
                    }
                }

                // General place fallback: an arbitrary projection chain rooted at a
                // variable (`self.a[i].b[k] = v`, `self.rows[i].cols[j] = v`).
                // `place::resolve_place` + `write_place` already walk any depth with
                // `Arc::make_mut`, so this is the same copy-on-write contract the
                // hand-written two-level cases use — a uniquely-owned container
                // mutates in place, a genuinely aliased one deep-copies first. The
                // hand-written cases above stop at `ident[i]` and `ident.field[i]`;
                // anything deeper used to be rejected outright, forcing callers into
                // a read-modify-write round trip (`var row = self.rows[i]; row.x[k]
                // = v; self.rows[i] = row`) whose intermediate binding ALIASES the
                // inner container and therefore pays a full O(n) COW clone on every
                // single write.
                // `receiver` is resolved as the place and the ALREADY-EVALUATED
                // `index_val` is appended, so no index expression is evaluated twice.
                if let Some(mut place) =
                    super::place::resolve_place(receiver, env, functions, classes, enums, impl_methods)?
                {
                    place.projections.push(super::place::Projection::Index(index_val));
                    if checked_write_place(env, &place, value)? {
                        return Ok(Control::Next);
                    }
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("nested field access index assignment requires a simple identifier chain");
                Err(CompileError::semantic_with_context(
                    "invalid assignment: nested field access not fully supported",
                    ctx,
                ))
            } else {
                // General place fallback: an arbitrary projection chain rooted at a
                // variable (`self.a[i].b[k] = v`, `self.rows[i].cols[j] = v`).
                // `place::resolve_place` + `write_place` already walk any depth with
                // `Arc::make_mut`, so this is the same copy-on-write contract the
                // hand-written two-level cases use — a uniquely-owned container
                // mutates in place, a genuinely aliased one deep-copies first. The
                // hand-written cases above stop at `ident[i]` and `ident.field[i]`;
                // anything deeper used to be rejected outright, forcing callers into
                // a read-modify-write round trip (`var row = self.rows[i]; row.x[k]
                // = v; self.rows[i] = row`) whose intermediate binding ALIASES the
                // inner container and therefore pays a full O(n) COW clone on every
                // single write.
                // `receiver` is resolved as the place and the ALREADY-EVALUATED
                // `index_val` is appended, so no index expression is evaluated twice.
                if let Some(mut place) =
                    super::place::resolve_place(receiver, env, functions, classes, enums, impl_methods)?
                {
                    place.projections.push(super::place::Projection::Index(index_val));
                    if checked_write_place(env, &place, value)? {
                        return Ok(Control::Next);
                    }
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("index assignment on field access requires an identifier as the object");
                Err(CompileError::semantic_with_context(
                    "invalid assignment: complex field access not supported",
                    ctx,
                ))
            }
        } else {
            // General place fallback: an arbitrary projection chain rooted at a
            // variable (`self.a[i].b[k] = v`, `self.rows[i].cols[j] = v`).
            // `place::resolve_place` + `write_place` already walk any depth with
            // `Arc::make_mut`, so this is the same copy-on-write contract the
            // hand-written two-level cases use — a uniquely-owned container
            // mutates in place, a genuinely aliased one deep-copies first. The
            // hand-written cases above stop at `ident[i]` and `ident.field[i]`;
            // anything deeper used to be rejected outright, forcing callers into
            // a read-modify-write round trip (`var row = self.rows[i]; row.x[k]
            // = v; self.rows[i] = row`) whose intermediate binding ALIASES the
            // inner container and therefore pays a full O(n) COW clone on every
            // single write.
            // `receiver` is resolved as the place and the ALREADY-EVALUATED
            // `index_val` is appended, so no index expression is evaluated twice.
            if let Some(mut place) =
                super::place::resolve_place(receiver, env, functions, classes, enums, impl_methods)?
            {
                place.projections.push(super::place::Projection::Index(index_val));
                if checked_write_place(env, &place, value)? {
                    return Ok(Control::Next);
                }
            }
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_ASSIGNMENT)
                .with_help("index assignment requires an identifier or field access as the container");
            Err(CompileError::semantic_with_context(
                "invalid assignment: index assignment requires identifier or field access as container",
                ctx,
            ))
        }
    } else if let Expr::Tuple(targets) = &assign.target {
        // Handle tuple unpacking: (a, b) = (x, y) (including nested tuples)
        let value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
        assign_tuple_targets(targets, value, env, functions, classes)?;
        Ok(Control::Next)
    } else {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_LHS_ASSIGNMENT)
            .with_help("assignment target must be a variable, field, or array index");
        Err(CompileError::semantic_with_context(
            "invalid assignment: unsupported assignment target",
            ctx,
        ))
    }
}

fn assign_tuple_targets(
    targets: &[Expr],
    value: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
) -> Result<(), CompileError> {
    let values: Vec<Value> = match value {
        Value::Tuple(v) => v,
        Value::Array(arc) => Arc::unwrap_or_clone(arc).into_vec(),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("tuple unpacking requires a tuple or array on the right side");
            return Err(CompileError::semantic_with_context(
                format!(
                    "type mismatch: tuple unpacking requires tuple or array, got {}",
                    value.type_name()
                ),
                ctx,
            ));
        }
    };
    if targets.len() != values.len() {
        let ctx = ErrorContext::new()
            .with_code(codes::ARGUMENT_COUNT_MISMATCH)
            .with_help("ensure the right side has the same number of elements as the left side");
        return Err(CompileError::semantic_with_context(
            format!(
                "argument count mismatch: tuple unpacking expected {}, got {}",
                targets.len(),
                values.len()
            ),
            ctx,
        ));
    }
    for (target_expr, val) in targets.iter().zip(values.into_iter()) {
        match target_expr {
            Expr::Identifier(name) => {
                crate::interpreter::interpreter_module::force_all_lazy_imports_for_private_global(
                    name, env, functions, classes,
                )?;
                crate::interpreter::interpreter_module::force_lazy_import_bound_here(name, env, functions, classes)?;
                crate::interpreter::check_ambiguous_private_global(name, env)?;
                if !env.is_local(name) {
                    crate::interpreter::check_unlisted_selective_global(name, env)?;
                }
                let is_first_assignment =
                    !env.contains_key(name) && !crate::interpreter::is_bound_imported_global(name, env);
                let is_const = CONST_NAMES.with(|cell| cell.borrow().contains(name));
                if is_const {
                    crate::interpreter::const_trace("node_exec:enforce-const-hit", name);
                    return Err(crate::error::factory::cannot_assign_to_const(name));
                }
                if !is_first_assignment {
                    let is_immutable = IMMUTABLE_VARS.with(|cell| cell.borrow().contains(name));
                    if is_immutable && !name.ends_with('_') {
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_ASSIGNMENT)
                            .with_help(format!(
                                "consider using '{name}_' for a mutable variable, or use '{name}->method()' for functional updates"
                            ));
                        return Err(CompileError::semantic_with_context(
                            format!("invalid assignment: cannot reassign to immutable variable '{}'", name),
                            ctx,
                        ));
                    }
                }
                env.insert(name.clone(), val.clone());
                sync_module_global_write(env, name, &val);
            }
            Expr::Tuple(sub_targets) => {
                assign_tuple_targets(sub_targets, val, env, functions, classes)?;
            }
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("tuple unpacking targets must be identifiers");
                return Err(CompileError::semantic_with_context(
                    "invalid assignment: tuple unpacking target must be identifier",
                    ctx,
                ));
            }
        }
    }
    Ok(())
}

/// Fast-path helper: `arr = arr + [e1, e2, ...]` / `arr += [e1, e2, ...]` on a
/// `Value::Array` — push elements in place instead of allocating a fresh array
/// and copying both sides. Turns the idiomatic append loop from O(N^2) into
/// amortized O(N). Shared by both `exec_assignment` (plain assign) and
/// `exec_augmented_assignment` (AddAssign).
///
/// Returns `Ok(true)` if the fast path fired (caller is done), `Ok(false)` if
/// the shape didn't match (caller should take its normal path), or an error if
/// one of the RHS element evaluations failed.
fn try_array_append_in_place(
    name: &str,
    items: &[Expr],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<bool, CompileError> {
    // Reject array literals containing spread elements — they need the slow path.
    if items.iter().any(|e| matches!(e, Expr::Spread(_))) {
        return Ok(false);
    }
    // Only fire when the current binding is a Value::Array.
    match env.get(name) {
        Some(Value::Array(arr)) if arr.float_kind().is_none() => {}
        _ => return Ok(false),
    }
    if env
        .numeric_kind(name)
        .and_then(|kind| kind.float_element())
        .is_some()
    {
        return Ok(false);
    }
    // Evaluate all RHS elements first (so any side effects run before we take
    // ownership of the LHS array).
    let mut evaluated: Vec<Value> = Vec::with_capacity(items.len());
    for item in items {
        let val = evaluate_expr(item, env, functions, classes, enums, impl_methods)?;
        evaluated.push(coerce_to_named_list_element(env, name, false, val));
    }
    // Re-check after side effects in case RHS evaluation rebound `name`.
    if let Some(Value::Array(arc)) = env.remove(name) {
        let mut arc = arc;
        let v = Arc::make_mut(&mut arc);
        v.reserve(evaluated.len());
        for val in evaluated {
            v.push(val);
        }
        env.insert(name.to_string(), Value::Array(arc));
        return Ok(true);
    }
    Ok(false)
}

/// Fast-path helper: `s = s + rhs` / `s += rhs` on a `Value::Str` — append the
/// RHS string in place instead of allocating a fresh `String` via `format!`.
/// Turns the idiomatic `while: s += "x"` loop from O(N^2) into amortized O(N).
/// Shared by both `exec_assignment` (plain assign) and `exec_augmented_assignment`
/// (AddAssign).
///
/// `rhs` is an arbitrary expression and may have side effects — they are
/// evaluated before we take ownership of the LHS. Returns `Ok(Some(rhs_value))`
/// if the RHS did not evaluate to a `Value::Str` (caller should take its normal
/// path using the already-evaluated value), `Ok(None)` if the fast path fired
/// (caller is done), or an error if RHS evaluation failed.
fn try_string_append_in_place(
    name: &str,
    rhs: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    // Only fire when the current binding is a Value::Str.
    if !matches!(env.get(name), Some(Value::Str(_))) {
        return Ok(Some(evaluate_expr(rhs, env, functions, classes, enums, impl_methods)?));
    }
    // Evaluate RHS first so any side effects run before we take ownership of
    // the LHS string.
    let rhs_val = evaluate_expr(rhs, env, functions, classes, enums, impl_methods)?;
    let Value::Str(rhs_str) = rhs_val else {
        // Not a string-string concat — the generic path needs to handle the
        // non-string-plus-string cases (e.g. `s + i` → display coercion).
        return Ok(Some(rhs_val));
    };
    // Re-check after side effects in case RHS evaluation rebound `name`.
    if let Some(Value::Str(s)) = env.remove(name) {
        // `env.remove` above took the binding OUT of the environment, so when
        // this variable is the only holder the Arc strong count is now 1 and
        // `try_unwrap` hands back the owned `String` — we then `push_str` into
        // its existing buffer, which grows with `String`'s amortized doubling.
        // That is what makes a repeated `s = s + x` loop O(N) total instead of
        // O(N^2).
        //
        // Before 2026-08-21 this unconditionally did `s.as_ref().clone()`,
        // deep-copying the whole string on EVERY append, so the "fast path"
        // still allocated a fresh N-byte buffer per iteration and the loop
        // stayed quadratic — 40k appends took ~56 s and drove ~450 MB RSS to
        // build a 40 KB string, 94% of it kernel time servicing page faults for
        // buffers that could never be reused (each request was 2 bytes larger
        // than the last, defeating size-class reuse).
        // See doc/08_tracking/bug/seed_interpreter_raw_throughput_2026-08-21.md
        //
        // The aliased case is unchanged: if another holder still references the
        // string, `try_unwrap` fails and we copy exactly as before, so value
        // semantics are preserved.
        let mut result = Arc::try_unwrap(s).unwrap_or_else(|shared| shared.as_ref().clone());
        result.push_str(rhs_str.as_str());
        env.insert(name.to_string(), Value::text(result));
        Ok(None)
    } else {
        // RHS side effect rebound `name` to a non-string. Return the RHS value
        // so the caller can fall back to the generic combine path.
        Ok(Some(Value::Str(rhs_str)))
    }
}

// Helper function for augmented assignment
/// `place op= rhs` through the general place model: the RHS (already
/// evaluated) first, then the place resolved once (receiver, then index
/// subexpressions outer to inner), then one read and one write. Returns
/// `Ok(None)` when the target is not a place, so the caller keeps its error.
fn augmented_through_place(
    assign: &simple_parser::ast::AssignmentStmt,
    bin_op: Option<BinOp>,
    rhs_value: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Control>, CompileError> {
    let Some(place) = super::place::resolve_place(&assign.target, env, functions, classes, enums, impl_methods)? else {
        return Ok(None);
    };
    super::place::refuse_shared_call_root(env, &place)?;
    super::place::refresh_module_global_root(env, &place.root);
    if let Expr::FieldAccess { receiver, field } = &assign.target {
        if let Expr::Identifier(obj_name) = receiver.as_ref() {
            if let Some(op) = bin_op {
                if let Some(control) = augmented_through_setter(
                    obj_name,
                    field,
                    op,
                    rhs_value.clone(),
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(Some(control));
                }
            } else if forward_field_setter(
                obj_name,
                field,
                &rhs_value,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )? {
                return Ok(Some(Control::Next));
            }
        }
    }
    let new_value = match bin_op {
        Some(op) => {
            let Some(old_value) = super::place::place_read(env, &place) else {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("the place must exist before an augmented assignment");
                return Err(CompileError::semantic_with_context(
                    "invalid assignment: augmented assignment to a missing place",
                    ctx,
                ));
            };
            let old_temp = "__aug_place_old__".to_string();
            let rhs_temp = "__aug_place_rhs__".to_string();
            let saved_old = env.get(&old_temp).cloned();
            let saved_rhs = env.get(&rhs_temp).cloned();
            env.insert(old_temp.clone(), old_value);
            env.insert(rhs_temp.clone(), rhs_value);
            let binary = Expr::Binary {
                op,
                left: Box::new(Expr::Identifier(old_temp.clone())),
                right: Box::new(Expr::Identifier(rhs_temp.clone())),
            };
            let result = evaluate_expr(&binary, env, functions, classes, enums, impl_methods);
            match saved_old {
                Some(v) => env.insert(old_temp, v),
                None => env.remove(&old_temp),
            };
            match saved_rhs {
                Some(v) => env.insert(rhs_temp, v),
                None => env.remove(&rhs_temp),
            };
            result?
        }
        None => rhs_value,
    };
    let new_value = coerce_store_at_place(env, &place, new_value, classes);
    if checked_write_place(env, &place, new_value)? {
        return Ok(Some(Control::Next));
    }
    let ctx = ErrorContext::new()
        .with_code(codes::INVALID_ASSIGNMENT)
        .with_help("the place does not exist or cannot be written");
    Err(CompileError::semantic_with_context("invalid assignment: augmented place write failed", ctx))
}

pub(crate) fn exec_augmented_assignment(
    assign: &simple_parser::ast::AssignmentStmt,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Control, CompileError> {
    lazy_assign_target(&assign.target, env, functions, classes)?;
    if let Some(root) = super::expr::receiver_root_identifier(&assign.target) {
        crate::interpreter::check_ambiguous_private_global(root, env)?;
    }
    // `self.items += [v]` in a plain method and `p += [v]` of a by-value
    // parameter replace the container (the JIT builds a new array): keep the
    // old handle before any in-place append.
    if matches!(&assign.target, Expr::FieldAccess { .. } | Expr::Identifier(_)) {
        crate::interpreter::interpreter_call::note_receiver_field_replacement(&assign.target, env, None);
    }
    // Check if this is a suspension assignment that needs await
    let is_suspend = matches!(
        assign.op,
        AssignOp::SuspendAssign
            | AssignOp::SuspendAddAssign
            | AssignOp::SuspendSubAssign
            | AssignOp::SuspendMulAssign
            | AssignOp::SuspendDivAssign
    );

    // Get the binary operation corresponding to the augmented assign op
    let bin_op = match assign.op {
        AssignOp::AddAssign | AssignOp::SuspendAddAssign => Some(BinOp::Add),
        AssignOp::SubAssign | AssignOp::SuspendSubAssign => Some(BinOp::Sub),
        AssignOp::MulAssign | AssignOp::SuspendMulAssign => Some(BinOp::Mul),
        AssignOp::DivAssign | AssignOp::SuspendDivAssign => Some(BinOp::Div),
        AssignOp::ModAssign => Some(BinOp::Mod),
        AssignOp::SuspendAssign => None, // ~= is simple await assignment
        AssignOp::Assign => {
            let ctx = ErrorContext::new()
                .with_code(codes::INVALID_OPERATION)
                .with_help("plain assignment (=) should be handled by the standard assignment function");
            return Err(CompileError::semantic_with_context(
                "invalid operation: plain assignment should be handled elsewhere",
                ctx,
            ));
        }
    };

    // Handle identifier targets: x += 1 or x ~+= promise
    if let Expr::Identifier(name) = &assign.target {
        if !env.is_local(name) {
            crate::interpreter::check_unlisted_selective_global(name, env)?;
        }
        let is_const = CONST_NAMES.with(|cell| cell.borrow().contains(name));
        if is_const {
            return Err(crate::error::factory::cannot_assign_to_const(name));
        }

        // Fast path: `arr += [e1, e2, ...]` on a Value::Array — push elements in place
        // instead of allocating a fresh array and copying both sides. This turns the
        // idiomatic `arr += [item]` loop from O(N^2) into amortized O(N).
        // Only the non-suspending AddAssign case qualifies: the semantics of `~+=`
        // on arrays are not defined and field/index targets are handled below.
        if matches!(assign.op, AssignOp::AddAssign) {
            // As in `exec_assignment`: append to the current module value.
            super::place::refresh_module_global_root(env, name);
            let items: Option<&[Expr]> = match &assign.value {
                Expr::Array(v) | Expr::VecLiteral(v) => Some(v.as_slice()),
                _ => None,
            };
            if let Some(items) = items {
                if try_array_append_in_place(name, items, env, functions, classes, enums, impl_methods)? {
                    if let Some(v) = env.get(name).cloned() {
                        sync_module_global_write(env, name, &v);
                    }
                    return Ok(Control::Next);
                }
            }
        }

        // Fast path: `s += expr` on a Value::Str — append in place (O(N)) if
        // the RHS evaluates to a Value::Str. Otherwise we get back the
        // already-evaluated RHS value so we don't double-run side effects.
        let mut pre_evaluated_rhs: Option<Value> = None;
        if matches!(assign.op, AssignOp::AddAssign) {
            match try_string_append_in_place(name, &assign.value, env, functions, classes, enums, impl_methods)? {
                None => {
                    if let Some(v) = env.get(name).cloned() {
                        sync_module_global_write(env, name, &v);
                    }
                    return Ok(Control::Next);
                }
                Some(val) => {
                    // Only stash if the LHS was a string (meaning RHS was already
                    // evaluated). If LHS wasn't a string, the helper returned the
                    // freshly evaluated RHS too, but we can't easily distinguish.
                    // Since evaluate_expr below would re-run side effects, we must
                    // always use the returned value.
                    pre_evaluated_rhs = Some(val);
                }
            }
        }

        // Evaluate the RHS (unless the string fast path already did it)
        let slot_ty = resolve_assign_slot_type(&assign.target, env, classes);
        let declared_f32_ty = env
            .is_declared_f32(name)
            .then(|| Type::Simple("f32".to_string()));
        let expected_ty = declared_f32_ty.clone().or_else(|| slot_ty.clone());
        let mut rhs_value = match pre_evaluated_rhs {
            Some(v) => v,
            None => {
                let _expected_guard = super::push_expected_target_type(expected_ty);
                evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?
            }
        };

        // If suspension, await the value
        if is_suspend {
            rhs_value = await_value(rhs_value)?;
        }

        // If compound assignment, combine with current value
        let new_value = if let Some(op) = bin_op {
            // Create a binary expression and evaluate it
            let current = env.get(name).cloned().ok_or_else(|| {
                // E1001 - Undefined Variable
                let ctx = ErrorContext::new()
                    .with_code(codes::UNDEFINED_VARIABLE)
                    .with_help("check that the variable is defined and in scope");
                CompileError::semantic_with_context(format!("variable `{}` not found", name), ctx)
            })?;
            // Insert rhs as temp var, create binary expr, evaluate
            let temp_name = "__rhs_temp__".to_string();
            env.insert(temp_name.clone(), rhs_value);
            let binary_expr = Expr::Binary {
                op,
                left: Box::new(assign.target.clone()),
                right: Box::new(Expr::Identifier(temp_name.clone())),
            };
            let result = evaluate_expr(&binary_expr, env, functions, classes, enums, impl_methods)?;
            env.remove(&temp_name);
            // `x op= rhs` has the type of `x`: wrap to its declared narrow
            // signed width (the RHS temp hides it from the binary-op wrap).
            // Bug: seed_i32_overflow_interp_vs_jit_divergence_2026-11-05.
            match (result, env.declared_int_width(name)) {
                (Value::Int(r), Some(w)) => Value::Int(super::expr::wrap_signed(r, w)),
                (other, _) => other,
            }
        } else {
            // Simple ~= assignment
            rhs_value
        };
        let new_value = coerce_to_declared_float(new_value, declared_f32_ty.as_ref());
        let new_value = coerce_to_declared_type(new_value, slot_ty.as_ref());

        // A non-local name that lives in MODULE_GLOBALS (every top-level `var`)
        // is read back from there (expr/literals.rs), so sync it like the plain
        // `=` path does; an env-only write made top-level `i += 1` a no-op.
        sync_module_global_write(env, name, &new_value);
        env.insert(name.clone(), new_value);
        Ok(Control::Next)
    }
    // Handle field access targets: obj.field += 1
    else if let Expr::FieldAccess { receiver, field } = &assign.target {
        // A call-result root (`box().n += v`, `outer().row.n += v`, `boxes()[0].n += v`):
        // RHS first, then the root call once, then any indices, then read-modify-write.
        if super::place::has_call_root(&assign.target) {
            let mut rhs_value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
            if is_suspend {
                rhs_value = await_value(rhs_value)?;
            }
            if let Some((target, binding)) =
                super::place::bind_call_root(&assign.target, env, functions, classes, enums, impl_methods)?
            {
                let rebound = simple_parser::ast::AssignmentStmt {
                    span: assign.span,
                    target,
                    op: assign.op,
                    value: Expr::Nil,
                };
                let result =
                    augmented_through_place(&rebound, bin_op, rhs_value, env, functions, classes, enums, impl_methods);
                super::place::unbind_call_root(env, binding);
                return match result? {
                    Some(control) => Ok(control),
                    None => {
                        let ctx = ErrorContext::new().with_code(codes::INVALID_ASSIGNMENT).with_help(
                            "augmented field assignment requires a place: a variable or call result followed by field/index projections",
                        );
                        Err(CompileError::semantic_with_context(
                            "invalid assignment: augmented field assignment target is not a place",
                            ctx,
                        ))
                    }
                };
            }
        }
        if let Expr::Identifier(obj_name) = receiver.as_ref() {
            // Evaluate RHS while object is still in env (RHS may reference self.field)
            let mut rhs_value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
            if is_suspend {
                rhs_value = await_value(rhs_value)?;
            }
            if let Some(op) = bin_op {
                if let Some(control) = augmented_through_setter(
                    obj_name,
                    field,
                    op,
                    rhs_value.clone(),
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(control);
                }
            }
            if let Some(obj_val) = env.remove(obj_name).map(Value::into_option_payload) {
                match obj_val {
                    Value::Object { class, mut fields } => {
                        if let Err(err) = check_unit_field_write(&class, field) {
                            env.insert(obj_name.clone(), Value::Object { class, fields });
                            return Err(err);
                        }
                        let new_value = if let Some(op) = bin_op {
                            let current = fields
                                .get(field)
                                .cloned()
                                .ok_or_else(|| crate::error::factory::undefined_field(field))?;
                            let temp_lhs = "__lhs_temp__".to_string();
                            let temp_rhs = "__rhs_temp__".to_string();
                            env.insert(temp_lhs.clone(), current);
                            env.insert(temp_rhs.clone(), rhs_value);
                            let binary_expr = Expr::Binary {
                                op,
                                left: Box::new(Expr::Identifier(temp_lhs.clone())),
                                right: Box::new(Expr::Identifier(temp_rhs.clone())),
                            };
                            let result = evaluate_expr(&binary_expr, env, functions, classes, enums, impl_methods)?;
                            env.remove(&temp_lhs);
                            env.remove(&temp_rhs);
                            result
                        } else {
                            rhs_value
                        };

                        let new_value = coerce_to_declared_field(&class, field, new_value, classes);
                        Arc::make_mut(&mut fields).insert(field.clone(), new_value);
                        env.insert(obj_name.clone(), Value::Object { class, fields });
                        Ok(Control::Next)
                    }
                    Value::ClassInstance(instance) => {
                        if let Err(err) = check_unit_field_write(instance.class(), field) {
                            env.insert(obj_name.clone(), Value::ClassInstance(instance));
                            return Err(err);
                        }
                        let new_value = if let Some(op) = bin_op {
                            let current = instance
                                .field(field)
                                .ok_or_else(|| crate::error::factory::undefined_field(field))?;
                            let temp_lhs = "__lhs_temp__".to_string();
                            let temp_rhs = "__rhs_temp__".to_string();
                            env.insert(temp_lhs.clone(), current);
                            env.insert(temp_rhs.clone(), rhs_value);
                            let binary_expr = Expr::Binary {
                                op,
                                left: Box::new(Expr::Identifier(temp_lhs.clone())),
                                right: Box::new(Expr::Identifier(temp_rhs.clone())),
                            };
                            let result = evaluate_expr(&binary_expr, env, functions, classes, enums, impl_methods)?;
                            env.remove(&temp_lhs);
                            env.remove(&temp_rhs);
                            result
                        } else {
                            rhs_value
                        };
                        let new_value = coerce_to_declared_field(instance.class(), field, new_value, classes);
                        instance.set_field(field.clone(), new_value);
                        env.insert(obj_name.clone(), Value::ClassInstance(instance));
                        Ok(Control::Next)
                    }
                    Value::Unit { value: uv, suffix, family } => {
                        let unit_name = family.clone().unwrap_or_else(|| suffix.clone());
                        env.insert(obj_name.clone(), Value::Unit { value: uv, suffix, family });
                        Err(CompileError::semantic(format!(
                            "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                        )))
                    }
                    other => {
                        env.insert(obj_name.clone(), other);
                        let ctx = ErrorContext::new()
                            .with_code(codes::INVALID_ASSIGNMENT)
                            .with_help("augmented assignment on fields requires an object value");
                        Err(CompileError::semantic_with_context(
                            "invalid assignment: cannot use augmented assignment on non-object value",
                            ctx,
                        ))
                    }
                }
            } else {
                let global_obj = MODULE_GLOBALS.with(|cell| cell.borrow().get(obj_name).cloned());
                if let Some(obj_val) = global_obj.map(Value::into_option_payload) {
                    match obj_val {
                        Value::Object { class, mut fields } => {
                            check_unit_field_write(&class, field)?;
                            let new_value = if let Some(op) = bin_op {
                                let current = fields
                                    .get(field)
                                    .cloned()
                                    .ok_or_else(|| crate::error::factory::undefined_field(field))?;
                                let temp_lhs = "__lhs_temp__".to_string();
                                let temp_rhs = "__rhs_temp__".to_string();
                                env.insert(temp_lhs.clone(), current);
                                env.insert(temp_rhs.clone(), rhs_value);
                                let binary_expr = Expr::Binary {
                                    op,
                                    left: Box::new(Expr::Identifier(temp_lhs.clone())),
                                    right: Box::new(Expr::Identifier(temp_rhs.clone())),
                                };
                                let result = evaluate_expr(&binary_expr, env, functions, classes, enums, impl_methods)?;
                                env.remove(&temp_lhs);
                                env.remove(&temp_rhs);
                                result
                            } else {
                                rhs_value
                            };

                            let new_value = coerce_to_declared_field(&class, field, new_value, classes);
                            Arc::make_mut(&mut fields).insert(field.clone(), new_value);
                            MODULE_GLOBALS.with(|cell| {
                                cell.borrow_mut()
                                    .insert(obj_name.clone(), Value::Object { class, fields });
                            });
                            Ok(Control::Next)
                        }
                        Value::ClassInstance(instance) => {
                            check_unit_field_write(instance.class(), field)?;
                            let new_value = if let Some(op) = bin_op {
                                let current = instance
                                    .field(field)
                                    .ok_or_else(|| crate::error::factory::undefined_field(field))?;
                                let temp_lhs = "__lhs_temp__".to_string();
                                let temp_rhs = "__rhs_temp__".to_string();
                                env.insert(temp_lhs.clone(), current);
                                env.insert(temp_rhs.clone(), rhs_value);
                                let binary_expr = Expr::Binary {
                                    op,
                                    left: Box::new(Expr::Identifier(temp_lhs.clone())),
                                    right: Box::new(Expr::Identifier(temp_rhs.clone())),
                                };
                                let result = evaluate_expr(&binary_expr, env, functions, classes, enums, impl_methods)?;
                                env.remove(&temp_lhs);
                                env.remove(&temp_rhs);
                                result
                            } else {
                                rhs_value
                            };
                            let new_value = coerce_to_declared_field(instance.class(), field, new_value, classes);
                            instance.set_field(field.clone(), new_value);
                            MODULE_GLOBALS.with(|cell| {
                                cell.borrow_mut()
                                    .insert(obj_name.clone(), Value::ClassInstance(instance));
                            });
                            Ok(Control::Next)
                        }
                        Value::Unit { suffix, family, .. } => {
                            let unit_name = family.unwrap_or(suffix);
                            Err(CompileError::semantic(format!(
                                "[W-UNIT-WRITE] cannot write field `{field}` of unit/newtype `{unit_name}` in place (a write in place skips constraint checks); store a new value, `p = {unit_name}(...)`"
                            )))
                        }
                        _ => {
                            let ctx = ErrorContext::new()
                                .with_code(codes::INVALID_ASSIGNMENT)
                                .with_help("augmented assignment on fields requires an object value");
                            Err(CompileError::semantic_with_context(
                                "invalid assignment: cannot use augmented assignment on non-object value",
                                ctx,
                            ))
                        }
                    }
                } else {
                    // E1001 - Undefined Variable
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("check that the variable is defined and in scope");
                    Err(CompileError::semantic_with_context(
                        format!("variable `{}` not found", obj_name),
                        ctx,
                    ))
                }
            }
        }
        // Case 2: Nested field access: obj.inner.field += value
        else if let Expr::FieldAccess {
            receiver: inner_receiver,
            field: _,
        } = receiver.as_ref()
        {
            if let Expr::Identifier(obj_name) = inner_receiver.as_ref() {
                // `obj.inner.field op= rhs`: RHS first, then the place once,
                // through the general place model (a snapshot taken before the
                // RHS would drop any write the RHS makes to `obj`).
                if !env.contains_key(obj_name) {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("check that the variable is defined and in scope");
                    return Err(CompileError::semantic_with_context(
                        format!("variable '{}' not found", obj_name),
                        ctx,
                    ));
                }
                let mut rhs_value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
                if is_suspend {
                    rhs_value = await_value(rhs_value)?;
                }
                if let Some(control) =
                    augmented_through_place(assign, bin_op, rhs_value, env, functions, classes, enums, impl_methods)?
                {
                    return Ok(control);
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("nested augmented field assignment requires an object");
                Err(CompileError::semantic_with_context(
                    "invalid assignment: nested augmented field assignment requires inner value to be an object",
                    ctx,
                ))
            } else {
                // Deeper field paths (`a.b.c.x += 1`): RHS first, then the
                // place once, through the general place model (pure-Simple
                // accepts any depth).
                let mut rhs_value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
                if is_suspend {
                    rhs_value = await_value(rhs_value)?;
                }
                if let Some(control) =
                    augmented_through_place(assign, bin_op, rhs_value, env, functions, classes, enums, impl_methods)?
                {
                    return Ok(control);
                }
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_ASSIGNMENT)
                    .with_help("augmented field assignment requires a place: a variable or a path of fields and indexes from one");
                Err(CompileError::semantic_with_context(
                    "invalid assignment: augmented field assignment target is not a place",
                    ctx,
                ))
            }
        } else {
            // Any other field place (`boxes[r()].x += v`): RHS first, then the
            // place once, through the general place model.
            let mut rhs_value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
            if is_suspend {
                rhs_value = await_value(rhs_value)?;
            }
            if let Some(control) =
                augmented_through_place(assign, bin_op, rhs_value, env, functions, classes, enums, impl_methods)?
            {
                return Ok(control);
            }
            let ctx = ErrorContext::new().with_code(codes::INVALID_ASSIGNMENT).with_help(
                "augmented field assignment requires a place: a variable or a path of fields and indexes from one",
            );
            Err(CompileError::semantic_with_context(
                "invalid assignment: augmented field assignment target is not a place",
                ctx,
            ))
        }
    }
    // Handle indexed targets: arr[i] += 1, dict[k] += 1, obj.field[i] += 1
    //
    // Bug: doc/08_tracking/bug/spec_runner_indexed_augmented_assignment_unsupported_2026-08-15.md
    // Previously this fell through to the catch-all below and reported
    // "unsupported augmented assignment target" for every indexed lvalue.
    //
    // Strategy: desugar `recv[idx] op= rhs` into a PLAIN assignment
    // `recv[__idx_temp__] = recv[__idx_temp__] op __rhs_temp__` and delegate to
    // `exec_assignment`, which already owns the full indexed-store path
    // (arrays, dicts, nested field receivers, writeback). The index expression
    // is evaluated exactly ONCE into a temp binding so that side-effecting
    // subscripts (`arr[next()] += 1`) do not run twice.
    else if let Expr::Index { receiver, index } = &assign.target {
        // Evaluation order contract: RHS first, then the place once.
        let mut rhs_value = evaluate_expr(&assign.value, env, functions, classes, enums, impl_methods)?;
        if is_suspend {
            rhs_value = await_value(rhs_value)?;
        }
        // A call-result root (`get()[i()] += v`): the root call runs once,
        // after the RHS and before the indices.
        // Bug: doc/08_tracking/bug/seed_interp_call_root_place_order_2026-11-06.md
        if let Some((target, binding)) =
            super::place::bind_call_root(&assign.target, env, functions, classes, enums, impl_methods)?
        {
            let rebound = simple_parser::ast::AssignmentStmt {
                span: assign.span,
                target,
                op: assign.op,
                value: Expr::Nil,
            };
            let result = augmented_through_place(&rebound, bin_op, rhs_value, env, functions, classes, enums, impl_methods);
            super::place::unbind_call_root(env, binding);
            return match result? {
                Some(control) => Ok(control),
                None => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::INVALID_ASSIGNMENT)
                        .with_help("the indexed place does not exist or cannot be written");
                    Err(CompileError::semantic_with_context("invalid assignment: invalid index assignment", ctx))
                }
            };
        }
        if index_may_have_effects(receiver) {
            if let Some(control) =
                augmented_through_place(assign, bin_op, rhs_value.clone(), env, functions, classes, enums, impl_methods)?
            {
                return Ok(control);
            }
        }
        let idx_value = evaluate_expr(index, env, functions, classes, enums, impl_methods)?;
        let idx_temp = "__aug_idx_temp__".to_string();
        let rhs_temp = "__aug_rhs_temp__".to_string();

        // Save/restore any shadowed bindings so the temps never leak.
        let saved_idx = env.get(&idx_temp).cloned();
        let saved_rhs = env.get(&rhs_temp).cloned();
        env.insert(idx_temp.clone(), idx_value);
        env.insert(rhs_temp.clone(), rhs_value);

        let stable_target = Expr::Index {
            receiver: receiver.clone(),
            index: Box::new(Expr::Identifier(idx_temp.clone())),
        };
        let value_expr = match bin_op {
            Some(op) => Expr::Binary {
                op,
                left: Box::new(stable_target.clone()),
                right: Box::new(Expr::Identifier(rhs_temp.clone())),
            },
            // `~=` is a plain (awaited) assignment.
            None => Expr::Identifier(rhs_temp.clone()),
        };
        let plain = simple_parser::ast::AssignmentStmt {
            span: assign.span,
            target: stable_target,
            op: AssignOp::Assign,
            value: value_expr,
        };
        let result = exec_assignment(&plain, env, functions, classes, enums, impl_methods);

        match saved_idx {
            Some(v) => env.insert(idx_temp, v),
            None => env.remove(&idx_temp),
        };
        match saved_rhs {
            Some(v) => env.insert(rhs_temp, v),
            None => env.remove(&rhs_temp),
        };
        result
    } else {
        let ctx = ErrorContext::new()
            .with_code(codes::INVALID_ASSIGNMENT)
            .with_help("augmented assignment target must be a variable, field, or array index");
        Err(CompileError::semantic_with_context(
            "invalid assignment: unsupported augmented assignment target",
            ctx,
        ))
    }
}

/// Regression coverage for a module-level collection indexed from script
/// control flow. Same-file module variables have a non-local snapshot in the
/// evaluator Env plus an authoritative entry in MODULE_GLOBALS. Before the
/// fix, `arr[i] = value` selected the snapshot merely because `env.get(arr)`
/// succeeded, then wrote only that snapshot. Identifier reads select
/// MODULE_GLOBALS, so the mutation was observably dropped.
#[cfg(test)]
mod module_global_index_assignment_tests {
    use super::*;
    use simple_parser::ast::{Block, ForStmt, Pattern};
    use simple_parser::{Parser, Span};

    fn install_module_snapshot(env: &mut Env, name: &str, value: Value) {
        env.insert(name.to_string(), value.clone());
        MODULE_GLOBALS.with(|cell| {
            cell.borrow_mut().insert(name.to_string(), value);
        });
    }

    fn global_value(name: &str) -> Value {
        MODULE_GLOBALS.with(|cell| cell.borrow().get(name).cloned().expect("module global"))
    }

    fn array_elem(value: &Value, index: usize) -> i64 {
        match value {
            Value::Array(items) => items[index].as_int().expect("integer array element"),
            other => panic!("expected array, got {:?}", other),
        }
    }

    fn index_expr(name: &str, index: i64) -> Expr {
        Expr::Index {
            receiver: Box::new(Expr::Identifier(name.to_string())),
            index: Box::new(Expr::Integer(index)),
        }
    }

    fn assignment(name: &str, index: i64, op: AssignOp, value: Expr) -> simple_parser::ast::AssignmentStmt {
        simple_parser::ast::AssignmentStmt {
            span: Span::new(0, 0, 0, 0),
            target: index_expr(name, index),
            op,
            value,
        }
    }

    fn exec(stmt: &simple_parser::ast::AssignmentStmt, env: &mut Env) -> Result<Control, CompileError> {
        match stmt.op {
            AssignOp::Assign => exec_assignment(
                stmt,
                env,
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            ),
            _ => exec_augmented_assignment(
                stmt,
                env,
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            ),
        }
    }

    #[test]
    fn top_level_index_assignment_in_for_loop_updates_authoritative_global() {
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
        let mut env = Env::new();
        install_module_snapshot(&mut env, "hist", Value::array(vec![Value::Int(0)]));
        let alias = env.get("hist").expect("module-load snapshot").clone();
        env.mark_local("original");
        env.insert("original".to_string(), alias);

        let increment = assignment(
            "hist",
            0,
            AssignOp::Assign,
            Expr::Binary {
                op: BinOp::Add,
                left: Box::new(index_expr("hist", 0)),
                right: Box::new(Expr::Integer(1)),
            },
        );
        let loop_node = Node::For(ForStmt {
            span: Span::new(0, 0, 0, 0),
            pattern: Pattern::Identifier("item".to_string()),
            iterable: Expr::Array(vec![Expr::Integer(10), Expr::Integer(11), Expr::Integer(12)]),
            body: Block {
                span: Span::new(0, 0, 0, 0),
                statements: vec![Node::Assignment(increment)],
            },
            simd_requested: false,
            is_suspend: false,
            invariants: vec![],
            label: None,
        });

        exec_node(
            &loop_node,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("top-level for loop");

        assert_eq!(
            array_elem(&global_value("hist"), 0),
            3,
            "all loop writes must be published"
        );
        assert_eq!(
            array_elem(env.get("original").expect("value-semantics alias"), 0),
            0,
            "publishing a module write must not mutate a genuine value alias"
        );
        assert_eq!(
            array_elem(env.get("hist").expect("module-load name-precedence snapshot"), 0),
            0,
            "the non-local snapshot must remain bound so it continues to shadow same-named callables and types"
        );

        let parsed = Parser::new("class hist:\n    value: i64\n")
            .parse()
            .expect("colliding class fixture");
        let class = parsed
            .items
            .into_iter()
            .find_map(|node| match node {
                Node::Class(def) => Some(def),
                _ => None,
            })
            .expect("class definition");
        let mut colliding_classes = HashMap::new();
        colliding_classes.insert("hist".to_string(), Arc::new(class));
        let resolved = evaluate_expr(
            &Expr::Identifier("hist".to_string()),
            &mut env,
            &mut HashMap::new(),
            &mut colliding_classes,
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("module collection must resolve ahead of same-named class");
        assert_eq!(
            array_elem(&resolved, 0),
            3,
            "reads must use the authoritative global value"
        );
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    }

    #[test]
    fn local_shadow_does_not_write_same_named_module_global() {
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
        let mut env = Env::new();
        MODULE_GLOBALS.with(|cell| {
            cell.borrow_mut()
                .insert("hist".to_string(), Value::array(vec![Value::Int(90)]));
        });
        env.mark_local("hist");
        env.insert("hist".to_string(), Value::array(vec![Value::Int(10)]));

        exec(&assignment("hist", 0, AssignOp::Assign, Expr::Integer(11)), &mut env).expect("local indexed assignment");

        assert_eq!(array_elem(env.get("hist").expect("local shadow"), 0), 11);
        assert_eq!(
            array_elem(&global_value("hist"), 0),
            90,
            "local shadow must isolate the global"
        );
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    }

    #[test]
    fn augmented_index_assignment_uses_the_same_global_publication_path() {
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
        let mut env = Env::new();
        install_module_snapshot(&mut env, "counts", Value::array(vec![Value::Int(5)]));

        exec(
            &assignment("counts", 0, AssignOp::AddAssign, Expr::Integer(2)),
            &mut env,
        )
        .expect("module-global augmented indexed assignment");

        assert_eq!(array_elem(&global_value("counts"), 0), 7);
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    }

    #[test]
    fn missing_container_and_tuple_bounds_errors_publish_nothing() {
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
        let mut env = Env::new();
        let missing = exec(&assignment("missing", 0, AssignOp::Assign, Expr::Integer(1)), &mut env);
        assert!(missing.is_err(), "an unknown container must remain an error");
        assert!(
            MODULE_GLOBALS.with(|cell| cell.borrow().is_empty()),
            "a failed lookup must not create a module global"
        );

        install_module_snapshot(&mut env, "pair", Value::Tuple(vec![Value::Int(4), Value::Int(5)]));
        let out_of_bounds = exec(&assignment("pair", 2, AssignOp::Assign, Expr::Integer(9)), &mut env);
        assert!(out_of_bounds.is_err(), "tuple out-of-bounds must remain an error");
        assert_eq!(
            global_value("pair"),
            Value::Tuple(vec![Value::Int(4), Value::Int(5)]),
            "a rejected indexed write must not publish a partial value"
        );
        assert_eq!(
            env.get("pair").expect("tuple name-precedence snapshot"),
            &Value::Tuple(vec![Value::Int(4), Value::Int(5)]),
            "a rejected bounds check must not change Env lookup state"
        );

        install_module_snapshot(&mut env, "numbers", Value::array(vec![Value::Int(8)]));
        let invalid_index = simple_parser::ast::AssignmentStmt {
            span: Span::new(0, 0, 0, 0),
            target: Expr::Index {
                receiver: Box::new(Expr::Identifier("numbers".to_string())),
                index: Box::new(Expr::String("not-an-index".to_string())),
            },
            op: AssignOp::Assign,
            value: Expr::Integer(9),
        };
        assert!(
            exec(&invalid_index, &mut env).is_err(),
            "invalid array index conversion must fail"
        );
        assert_eq!(array_elem(&global_value("numbers"), 0), 8);
        assert_eq!(
            array_elem(env.get("numbers").expect("array name-precedence snapshot"), 0),
            8,
            "a rejected index conversion must not change Env lookup state"
        );
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    }

    #[test]
    fn it_block_dict_and_array_index_assign_syncs_entry_owned_store() {
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
        let entry_owner: Arc<str> = Arc::from("<entry>");
        let init_dict = Value::dict(HashMap::new());
        let init_arr = Value::array(vec![Value::Int(0), Value::Int(0), Value::Int(0)]);
        let mut env = Env::new();
        install_module_snapshot(&mut env, "_it_dict", init_dict.clone());
        install_module_snapshot(&mut env, "_it_arr", init_arr.clone());
        crate::interpreter::set_owned_global(&entry_owner, "_it_dict", init_dict, true);
        crate::interpreter::set_owned_global(&entry_owner, "_it_arr", init_arr, true);

        let mut test_env = env.clone();
        let dict_assign = simple_parser::ast::AssignmentStmt {
            span: Span::new(0, 0, 0, 0),
            target: Expr::Index {
                receiver: Box::new(Expr::Identifier("_it_dict".to_string())),
                index: Box::new(Expr::String("k".to_string())),
            },
            op: AssignOp::Assign,
            value: Expr::Integer(2),
        };
        let arr_assign = assignment("_it_arr", 1, AssignOp::Assign, Expr::Integer(7));
        exec(&dict_assign, &mut test_env).expect("dict index assign inside it env");
        exec(&arr_assign, &mut test_env).expect("array index assign inside it env");

        let owned_dict = crate::interpreter::owned_global(&entry_owner, "_it_dict")
            .expect("entry owned _it_dict");
        match owned_dict {
            Value::Dict(map) => {
                assert_eq!(map.get("k"), Some(&Value::Int(2)));
            }
            other => panic!("expected dict, got {:?}", other),
        }
        let owned_arr = crate::interpreter::owned_global(&entry_owner, "_it_arr")
            .expect("entry owned _it_arr");
        assert_eq!(array_elem(&owned_arr, 1), 7);
        MODULE_GLOBALS.with(|cell| cell.borrow_mut().clear());
    }
}

#[cfg(test)]
mod struct_local_alias_cow_tests {
    use super::*;
    use simple_parser::Span;

    /// Bug #187 (reported): "var b = a; b.x = 41" was claimed to leak the
    /// mutation into `a` under the interpreter, mirroring the native MIR
    /// pointer-aliasing bug fixed in `ad31f0554cd` ("fix(mir): copy struct
    /// value on local-alias bind instead of aliasing"). That native bug is
    /// specific to the pointer-represented struct model on the native/LLVM
    /// path — the interpreter's `Value::Object { fields: Arc<HashMap<..>>, .. }`
    /// representation is a different animal. Field assignment (the
    /// `Value::Object` arm of `exec_assignment` above) already does
    /// `Arc::make_mut(&mut fields)` before mutating, which clones the field
    /// map whenever it is shared (Arc strong_count > 1, e.g. right after
    /// `var b = a`). This gives struct local-aliases correct copy-on-write
    /// value semantics with NO explicit bind-time copy needed — confirmed by
    /// manual repro (direct field assign, nested struct field, array-element
    /// alias, param-then-local-alias, and reverse-order mutation) all showing
    /// no leak. This test locks that guarantee in: aliasing a struct to a
    /// second local name and mutating through the alias must not be visible
    /// through the original name (and vice versa).
    #[test]
    fn field_assignment_cow_protects_struct_local_alias() {
        let mut fields = HashMap::new();
        fields.insert("x".to_string(), Value::Int(10));
        let a_value = Value::Object {
            class: "Point".to_string(),
            fields: Arc::new(fields),
        };

        let mut env = Env::new();
        env.insert("a".to_string(), a_value.clone());
        // `var b = a` — a cheap Arc-clone of the SAME underlying field map
        // (strong_count now 2), exactly like the interpreter's `Node::Let`
        // binding (`bind_pattern_value`, which does not deep-copy Object values).
        env.insert("b".to_string(), a_value);

        // b.x = 41
        let span = Span::new(0, 0, 0, 0);
        let assign = simple_parser::ast::AssignmentStmt {
            span,
            target: Expr::FieldAccess {
                receiver: Box::new(Expr::Identifier("b".to_string())),
                field: "x".to_string(),
            },
            op: AssignOp::Assign,
            value: Expr::Integer(41),
        };
        exec_assignment(
            &assign,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_assignment");

        let a_x = match env.get("a").expect("a") {
            Value::Object { fields, .. } => fields.get("x").expect("a.x").as_int().expect("int"),
            other => panic!("a must remain an Object, got {:?}", other),
        };
        let b_x = match env.get("b").expect("b") {
            Value::Object { fields, .. } => fields.get("x").expect("b.x").as_int().expect("int"),
            other => panic!("b must remain an Object, got {:?}", other),
        };
        assert_eq!(a_x, 10, "a must be unaffected by mutation through alias b");
        assert_eq!(b_x, 41, "b must observe its own mutation");
    }
}

#[cfg(test)]
mod indexed_augmented_assignment_tests {
    use super::*;
    use simple_parser::Span;

    /// Regression: `exec_augmented_assignment` had arms only for
    /// `Expr::Identifier` and `Expr::FieldAccess`, so EVERY indexed lvalue
    /// (`arr[i] += 1`, `dict[k] *= 2`, `obj.slots[i] -= 1`) hit the catch-all
    /// and raised "invalid assignment: unsupported augmented assignment
    /// target".
    /// Bug: doc/08_tracking/bug/spec_runner_indexed_augmented_assignment_unsupported_2026-08-15.md
    /// Spec: test/01_unit/compiler/interpreter/indexed_augmented_assignment_spec.spl
    fn run_indexed_aug(target_receiver: &str, index: Expr, op: AssignOp, rhs: i64, env: &mut Env) {
        let assign = simple_parser::ast::AssignmentStmt {
            span: Span::new(0, 0, 0, 0),
            target: Expr::Index {
                receiver: Box::new(Expr::Identifier(target_receiver.to_string())),
                index: Box::new(index),
            },
            op,
            value: Expr::Integer(rhs),
        };
        exec_augmented_assignment(
            &assign,
            env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("indexed augmented assignment must be supported");
    }

    fn elem(env: &Env, name: &str, i: usize) -> i64 {
        match env.get(name).expect("array binding") {
            Value::Array(items) => items[i].as_int().expect("int element"),
            other => panic!("expected an array, got {:?}", other),
        }
    }

    #[test]
    fn every_augmented_operator_applies_to_an_array_element() {
        let mut env = Env::new();
        env.insert(
            "xs".to_string(),
            Value::array(vec![
                Value::Int(10),
                Value::Int(20),
                Value::Int(30),
                Value::Int(40),
                Value::Int(50),
            ]),
        );

        run_indexed_aug("xs", Expr::Integer(0), AssignOp::AddAssign, 5, &mut env);
        run_indexed_aug("xs", Expr::Integer(1), AssignOp::SubAssign, 5, &mut env);
        run_indexed_aug("xs", Expr::Integer(2), AssignOp::MulAssign, 2, &mut env);
        run_indexed_aug("xs", Expr::Integer(3), AssignOp::DivAssign, 4, &mut env);
        run_indexed_aug("xs", Expr::Integer(4), AssignOp::ModAssign, 7, &mut env);

        assert_eq!(elem(&env, "xs", 0), 15);
        assert_eq!(elem(&env, "xs", 1), 15);
        assert_eq!(elem(&env, "xs", 2), 60);
        assert_eq!(elem(&env, "xs", 3), 10);
        assert_eq!(elem(&env, "xs", 4), 1);
    }

    #[test]
    fn the_index_expression_is_evaluated_through_a_temp_and_left_unbound() {
        let mut env = Env::new();
        env.insert(
            "xs".to_string(),
            Value::array(vec![Value::Int(1), Value::Int(2)]),
        );
        // A non-literal subscript: the desugaring must bind it to a temp,
        // then restore the environment so no `__aug_*_temp__` name leaks.
        env.insert("i".to_string(), Value::Int(1));
        run_indexed_aug(
            "xs",
            Expr::Identifier("i".to_string()),
            AssignOp::AddAssign,
            40,
            &mut env,
        );
        assert_eq!(elem(&env, "xs", 1), 42);
        assert_eq!(elem(&env, "xs", 0), 1, "other elements untouched");
        assert!(
            env.get("__aug_idx_temp__").is_none(),
            "index temp must not leak into the environment"
        );
        assert!(
            env.get("__aug_rhs_temp__").is_none(),
            "rhs temp must not leak into the environment"
        );
        assert_eq!(
            env.get("i").expect("i").as_int().expect("int"),
            1,
            "the subscript variable must be unchanged"
        );
    }
}

/// Mechanism test for the `s = s + x` in-place append fast path.
///
/// Pins the fix in `try_string_append_in_place`: `env.remove(name)` drops the
/// environment's reference so `Arc::try_unwrap` yields the owned `String`, and
/// `push_str` then grows that buffer in place with `String`'s amortized
/// doubling. The observable consequence is that the string's DATA POINTER
/// changes only O(log N) times across N appends (once per capacity doubling)
/// instead of every single append.
///
/// Before the fix the body did `s.as_ref().clone()` unconditionally, so every
/// append allocated a fresh exact-sized buffer and copied the whole string:
/// N distinct buffers, O(N^2) bytes copied. A repeated-append loop grew
/// superlinearly (measured on the interpreter lane: 40k appends 0.28s -> 0.16s,
/// 80k appends 0.96s -> 0.29s, i.e. quadratic 3.4x-per-doubling -> linear 1.8x).
///
/// This assertion is deterministic — it counts allocations, not time — so it is
/// stable on a loaded box.
/// See doc/08_tracking/bug/seed_interpreter_raw_throughput_2026-08-21.md
#[cfg(test)]
mod string_append_in_place_tests {
    use super::*;
    use simple_parser::Span;
    use std::collections::HashSet;

    fn append_loop_distinct_buffers(iterations: usize) -> (usize, String) {
        let mut env = Env::new();
        env.insert("s".to_string(), Value::text(String::new()));

        let span = Span::new(0, 0, 0, 0);
        // `s = s + "ab"`
        let assign = simple_parser::ast::AssignmentStmt {
            span,
            target: Expr::Identifier("s".to_string()),
            op: AssignOp::Assign,
            value: Expr::Binary {
                op: BinOp::Add,
                left: Box::new(Expr::Identifier("s".to_string())),
                right: Box::new(Expr::String("ab".to_string())),
            },
        };

        let mut seen: HashSet<usize> = HashSet::new();
        for _ in 0..iterations {
            exec_assignment(
                &assign,
                &mut env,
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            )
            .expect("exec_assignment");
            match env.get("s").expect("s must stay bound") {
                Value::Str(s) => {
                    seen.insert(s.as_str().as_ptr() as usize);
                }
                other => panic!("s must remain a Str, got {:?}", other),
            }
        }

        let final_text = match env.get("s").expect("s") {
            Value::Str(s) => s.as_ref().clone(),
            other => panic!("s must remain a Str, got {:?}", other),
        };
        (seen.len(), final_text)
    }

    #[test]
    fn repeated_append_reuses_its_buffer_instead_of_reallocating_each_time() {
        const N: usize = 20_000;
        let (distinct_buffers, text) = append_loop_distinct_buffers(N);

        // Correctness first: the fast path must still produce the right string.
        assert_eq!(text.len(), N * 2, "every append must land");
        assert!(text.starts_with("abab"), "content must be the appended text");
        assert!(text.ends_with("abab"), "content must be the appended text");

        // Mechanism: amortized doubling touches O(log N) buffers. Pre-fix this
        // was ~N (a fresh exact-sized allocation per append). The bound is set
        // far above log2(40_000) ~ 16 so incidental allocator address reuse or
        // a different growth factor cannot make it flaky, while still being
        // ~20x below the pre-fix value.
        assert!(
            distinct_buffers < 1_000,
            "expected O(log N) buffer reallocations for {N} appends (amortized \
             in-place growth), got {distinct_buffers}; a value near {N} means \
             try_string_append_in_place is deep-copying on every append again"
        );
    }

    #[test]
    fn aliased_string_is_not_mutated_in_place() {
        // Value semantics must survive the optimization: when another binding
        // still holds the same Arc, `try_unwrap` must fail and fall back to a
        // copy, leaving the alias untouched.
        let mut env = Env::new();
        env.insert("s".to_string(), Value::text("start".to_string()));
        let aliased = env.get("s").expect("s").clone();
        env.insert("alias".to_string(), aliased);

        let span = Span::new(0, 0, 0, 0);
        let assign = simple_parser::ast::AssignmentStmt {
            span,
            target: Expr::Identifier("s".to_string()),
            op: AssignOp::Assign,
            value: Expr::Binary {
                op: BinOp::Add,
                left: Box::new(Expr::Identifier("s".to_string())),
                right: Box::new(Expr::String("-more".to_string())),
            },
        };
        exec_assignment(
            &assign,
            &mut env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("exec_assignment");

        match env.get("alias").expect("alias") {
            Value::Str(s) => assert_eq!(s.as_str(), "start", "alias must be unaffected"),
            other => panic!("alias must remain a Str, got {:?}", other),
        }
        match env.get("s").expect("s") {
            Value::Str(s) => assert_eq!(s.as_str(), "start-more", "s must observe its own append"),
            other => panic!("s must remain a Str, got {:?}", other),
        }
    }
}

/// Nested assignment targets: `self.a[i].b[k] = v` and friends.
///
/// The index-assignment path hand-wrote exactly two shapes (`ident[i] = v` and
/// `ident.field[i] = v`) and rejected anything deeper with
/// `invalid assignment: complex field access not supported`. That is a
/// grammar-shaped hole with a real performance cost, not just an ergonomic one:
/// the workaround it forces is a read-modify-write round trip
/// (`var row = self.rows[i]; row.cols[k] = v; self.rows[i] = row`) whose
/// intermediate binding ALIASES the inner container, so the first write to it
/// deep-copies the whole container — O(n) per outer operation, O(n^2) overall.
/// `SymbolTable.define` in the self-hosted compiler pays exactly this.
///
/// The fix routes the rejected shapes through `place::resolve_place` +
/// `write_place`, which already walk an arbitrary projection chain with
/// `Arc::make_mut`. Semantics are unchanged: a uniquely-owned container mutates
/// in place, a genuinely aliased one still copies first.
#[cfg(test)]
mod nested_assignment_target_tests {
    use super::*;
    use simple_parser::Span;

    fn obj(class: &str, fields: Vec<(&str, Value)>) -> Value {
        let mut map: HashMap<String, Value> = HashMap::new();
        for (k, v) in fields {
            map.insert(k.to_string(), v);
        }
        Value::Object {
            class: class.to_string(),
            fields: Arc::new(map),
        }
    }

    fn assign(target: Expr, value: Expr) -> simple_parser::ast::AssignmentStmt {
        simple_parser::ast::AssignmentStmt {
            span: Span::new(0, 0, 0, 0),
            target,
            op: AssignOp::Assign,
            value,
        }
    }

    fn exec(stmt: &simple_parser::ast::AssignmentStmt, env: &mut Env) -> Result<Control, CompileError> {
        exec_assignment(
            stmt,
            env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
    }

    fn ident(name: &str) -> Expr {
        Expr::Identifier(name.to_string())
    }

    fn field(recv: Expr, name: &str) -> Expr {
        Expr::FieldAccess {
            receiver: Box::new(recv),
            field: name.to_string(),
        }
    }

    fn index(recv: Expr, i: Expr) -> Expr {
        Expr::Index {
            receiver: Box::new(recv),
            index: Box::new(i),
        }
    }

    fn read(env: &Env, root: &str, path: &[&str]) -> Value {
        let mut cur = env.get(root).expect("root").clone();
        for step in path {
            cur = match (&cur, step.parse::<usize>()) {
                (Value::Array(items), Ok(i)) => items[i].clone(),
                (Value::Object { fields, .. }, _) => fields.get(*step).expect("field").clone(),
                (Value::Dict(entries), _) => entries.get(*step).expect("key").clone(),
                (other, _) => panic!("cannot project {step} out of {:?}", other),
            };
        }
        cur
    }

    /// `s.rows[0].cols[1] = 42` — three projections deep, array of structs of
    /// arrays. Rejected outright before this change.
    #[test]
    fn three_deep_field_index_field_index_assignment_lands() {
        let mut env = Env::new();
        let row = obj("Row", vec![("cols", Value::array(vec![Value::Int(0), Value::Int(0)]))]);
        env.insert("s".to_string(), obj("S", vec![("rows", Value::array(vec![row]))]));
        let target = index(
            field(index(field(ident("s"), "rows"), Expr::Integer(0)), "cols"),
            Expr::Integer(1),
        );
        exec(&assign(target, Expr::Integer(42)), &mut env).expect("nested assignment must be accepted");
        assert_eq!(read(&env, "s", &["rows", "0", "cols", "1"]), Value::Int(42));
        assert_eq!(
            read(&env, "s", &["rows", "0", "cols", "0"]),
            Value::Int(0),
            "the sibling element must be untouched"
        );
    }

    /// `s.scopes[0].symbols["k"] = 7` — the exact SymbolTable.define shape:
    /// array of structs holding a dict.
    #[test]
    fn nested_dict_under_indexed_struct_assignment_lands() {
        let mut env = Env::new();
        let scope = obj("Scope", vec![("symbols", Value::Dict(Arc::new(crate::value::DictMap::new())))]);
        env.insert("s".to_string(), obj("S", vec![("scopes", Value::array(vec![scope]))]));
        let target = index(
            field(index(field(ident("s"), "scopes"), Expr::Integer(0)), "symbols"),
            Expr::String("k".to_string()),
        );
        exec(&assign(target, Expr::Integer(7)), &mut env).expect("nested dict assignment must be accepted");
        assert_eq!(read(&env, "s", &["scopes", "0", "symbols", "k"]), Value::Int(7));
    }

    /// `grid[0][1] = 5` — index-of-index, no fields at all.
    #[test]
    fn two_deep_index_of_index_assignment_lands() {
        let mut env = Env::new();
        env.insert(
            "grid".to_string(),
            Value::array(vec![Value::array(vec![Value::Int(0), Value::Int(0)])]),
        );
        let target = index(index(ident("grid"), Expr::Integer(0)), Expr::Integer(1));
        exec(&assign(target, Expr::Integer(5)), &mut env).expect("index-of-index assignment must be accepted");
        assert_eq!(read(&env, "grid", &["0", "1"]), Value::Int(5));
    }

    /// Value semantics: a live alias of an INTERMEDIATE container must still
    /// copy-on-write and must not observe the nested write.
    #[test]
    fn live_alias_of_an_intermediate_still_copies_on_write() {
        let mut env = Env::new();
        let row = obj("Row", vec![("cols", Value::array(vec![Value::Int(0), Value::Int(0)]))]);
        env.insert("s".to_string(), obj("S", vec![("rows", Value::array(vec![row]))]));
        // `alias` holds the same rows array Arc as `s.rows`.
        let alias = read(&env, "s", &["rows"]);
        env.insert("alias".to_string(), alias);

        let target = index(
            field(index(field(ident("s"), "rows"), Expr::Integer(0)), "cols"),
            Expr::Integer(1),
        );
        exec(&assign(target, Expr::Integer(42)), &mut env).expect("nested assignment must be accepted");

        assert_eq!(read(&env, "s", &["rows", "0", "cols", "1"]), Value::Int(42));
        assert_eq!(
            read(&env, "alias", &["0", "cols", "1"]),
            Value::Int(0),
            "the aliased intermediate must not observe the write — value semantics"
        );
    }

    /// A genuine non-place target must still be rejected, not silently dropped.
    #[test]
    fn non_place_index_target_is_still_rejected() {
        let mut env = Env::new();
        let target = index(
            Expr::MethodCall {
                receiver: Box::new(ident("nothing")),
                method: "f".to_string(),
                args: vec![],
                generic_args: vec![],
            },
            Expr::Integer(0),
        );
        let err = exec(&assign(target, Expr::Integer(1)), &mut env);
        assert!(
            err.is_err(),
            "a call-result index target is not a place and must be an error"
        );
    }
}

/// Regression: FIELD assignment whose receiver is an INDEX whose own receiver
/// is not a bare identifier — `self.rows[i].f = v`, `a.b[i].c = v`,
/// `grid[i][j].c = v`. `exec_assignment`'s field-target branch hand-wrote only
/// `ident[i].field = v` and rejected everything else outright with
/// "invalid assignment: complex indexed field receiver is not supported",
/// even though `place::resolve_place` already models exactly these chains.
/// One seed gap, six unrelated specs across five areas.
#[cfg(test)]
mod indexed_field_receiver_tests {
    use super::*;
    use simple_parser::Span;

    fn obj(class: &str, fields: Vec<(&str, Value)>) -> Value {
        let mut map: HashMap<String, Value> = HashMap::new();
        for (k, v) in fields {
            map.insert(k.to_string(), v);
        }
        Value::Object {
            class: class.to_string(),
            fields: Arc::new(map),
        }
    }
    fn ident(name: &str) -> Expr {
        Expr::Identifier(name.to_string())
    }
    fn field(recv: Expr, name: &str) -> Expr {
        Expr::FieldAccess {
            receiver: Box::new(recv),
            field: name.to_string(),
        }
    }
    fn index(recv: Expr, i: Expr) -> Expr {
        Expr::Index {
            receiver: Box::new(recv),
            index: Box::new(i),
        }
    }
    fn exec(target: Expr, value: Expr, env: &mut Env) -> Result<Control, CompileError> {
        let stmt = simple_parser::ast::AssignmentStmt {
            span: Span::new(0, 0, 0, 0),
            target,
            op: AssignOp::Assign,
            value,
        };
        exec_assignment(
            &stmt,
            env,
            &mut HashMap::new(),
            &mut HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        )
    }
    fn read(env: &Env, root: &str, path: &[&str]) -> Value {
        let mut cur = env.get(root).expect("root").clone();
        for step in path {
            cur = match (&cur, step.parse::<usize>()) {
                (Value::Array(items), Ok(i)) => items[i].clone(),
                (Value::Object { fields, .. }, _) => fields.get(*step).expect("field").clone(),
                (Value::Dict(entries), _) => entries.get(*step).expect("key").clone(),
                (other, _) => panic!("cannot project {step} out of {:?}", other),
            };
        }
        cur
    }

    /// `s.rows[1].n = 7` — the exact shape the rejected message named.
    #[test]
    fn field_under_indexed_field_assignment_lands() {
        let mut env = Env::new();
        let mk = |n: i64| obj("Row", vec![("n", Value::Int(n))]);
        env.insert(
            "s".to_string(),
            obj("S", vec![("rows", Value::array(vec![mk(0), mk(0)]))]),
        );
        exec(
            field(index(field(ident("s"), "rows"), Expr::Integer(1)), "n"),
            Expr::Integer(7),
            &mut env,
        )
        .expect("`s.rows[1].n = 7` must be accepted");
        assert_eq!(read(&env, "s", &["rows", "1", "n"]), Value::Int(7));
        assert_eq!(
            read(&env, "s", &["rows", "0", "n"]),
            Value::Int(0),
            "the sibling element must be untouched"
        );
    }

    /// `grid[0][1].n = 3` — index-of-index under a field write.
    #[test]
    fn field_under_index_of_index_assignment_lands() {
        let mut env = Env::new();
        let mk = |n: i64| obj("Cell", vec![("n", Value::Int(n))]);
        env.insert("grid".to_string(), Value::array(vec![Value::array(vec![mk(0), mk(0)])]));
        exec(
            field(index(index(ident("grid"), Expr::Integer(0)), Expr::Integer(1)), "n"),
            Expr::Integer(3),
            &mut env,
        )
        .expect("`grid[0][1].n = 3` must be accepted");
        assert_eq!(read(&env, "grid", &["0", "1", "n"]), Value::Int(3));
    }

    /// Value semantics: an alias of the intermediate array must NOT observe the
    /// nested write — copy-on-write is preserved, not bypassed.
    #[test]
    fn aliased_intermediate_still_copies_on_write() {
        let mut env = Env::new();
        let mk = |n: i64| obj("Row", vec![("n", Value::Int(n))]);
        env.insert("s".to_string(), obj("S", vec![("rows", Value::array(vec![mk(0)]))]));
        let alias = read(&env, "s", &["rows"]);
        env.insert("alias".to_string(), alias);
        exec(
            field(index(field(ident("s"), "rows"), Expr::Integer(0)), "n"),
            Expr::Integer(42),
            &mut env,
        )
        .expect("nested assignment must be accepted");
        assert_eq!(read(&env, "s", &["rows", "0", "n"]), Value::Int(42));
        assert_eq!(
            read(&env, "alias", &["0", "n"]),
            Value::Int(0),
            "the aliased intermediate must not observe the write — value semantics"
        );
    }

    /// A genuine non-place receiver must still be a loud error, never a
    /// silently dropped write.
    #[test]
    fn non_place_indexed_field_target_is_still_rejected() {
        let mut env = Env::new();
        let target = field(
            index(
                Expr::MethodCall {
                    receiver: Box::new(ident("nothing")),
                    method: "f".to_string(),
                    args: vec![],
                    generic_args: vec![],
                },
                Expr::Integer(0),
            ),
            "n",
        );
        assert!(
            exec(target, Expr::Integer(1), &mut env).is_err(),
            "a call-result indexed field target is not a place and must be an error"
        );
    }
}

/// os_namespace_uninitialized_array_module_var_not_found_2026-08-02: an
/// initializer-less `var a: [T; N]` binds zero-filled storage through
/// `exec_node` (the flattened-import path), matching the module evaluator.
#[cfg(test)]
mod uninit_fixed_array_let_tests {
    use super::*;
    use simple_parser::Parser;

    fn exec_let(src: &str, env: &mut Env) {
        let parsed = Parser::new(src).parse().expect("let fixture");
        for node in &parsed.items {
            exec_node(node, env, &mut HashMap::new(), &mut HashMap::new(), &HashMap::new(), &HashMap::new())
                .expect("exec let");
        }
    }

    #[test]
    fn uninit_fixed_array_is_zero_filled() {
        let cases: [(&str, Value); 3] = [
            ("var q_active: [bool; 4]\n", Value::Bool(false)),
            ("var q_count: [i64; 4]\n", Value::Int(0)),
            ("var q_ratio: [f64; 4]\n", Value::Float(0.0)),
        ];
        for (src, zero) in cases {
            let mut env = Env::new();
            exec_let(src, &mut env);
            let name = src.trim_start_matches("var ").split(':').next().unwrap();
            match env.get(name) {
                Some(Value::FixedSizeArray { size, data }) => {
                    assert_eq!(*size, 4, "{src}");
                    assert!(data.iter().all(|v| v == &zero), "{src}: {data:?}");
                }
                other => panic!("{src}: expected zero-filled FixedSizeArray, got {other:?}"),
            }
        }
    }

    #[test]
    fn uninit_unsigned_fixed_array_is_zero() {
        let mut env = Env::new();
        exec_let("var q_ids: [u64; 2]\n", &mut env);
        let Some(Value::FixedSizeArray { data, .. }) = env.get("q_ids") else {
            panic!("expected FixedSizeArray");
        };
        assert!(data.iter().all(|v| v.as_int().ok() == Some(0)), "{data:?}");
    }
}

#[cfg(test)]
mod declared_signed_binding_tests {
    //! A value bound to a declared signed width takes that width's
    //! two's-complement value, as native lowering stores it. Follow-ups of
    //! 2026-10-30_seed_uint_scrutinee_never_matches_int_patterns.md (UInt arg
    //! into an `i64` param) and seed_i32_overflow_interp_vs_jit_divergence_2026-11-05.md
    //! (out-of-range value bound to a declared `i32`).
    use crate::interpreter::evaluate_module;
    use simple_parser::Parser;

    fn run(src: &str) -> i32 {
        evaluate_module(&Parser::new(src).parse().expect("parse").items).expect("evaluate")
    }

    #[test]
    fn uint_argument_bound_to_i64_param_is_signed() {
        // `main` is truncated to i32, so compare inside the program: a UInt
        // result 18446744073709551611 truncates to the same -5.
        let src = "fn minus_ten(x: i64) -> i64:\n    x - 10\nfn probe() -> i64:\n    val u: u64 = 5\n    if minus_ten(u) < 0:\n        return 1\n    0\nmain = probe()\n";
        assert_eq!(run(src), 1);
    }

    #[test]
    fn out_of_range_value_bound_to_declared_i32_wraps() {
        // REQ-1147 rejects literals before evaluation. Use a computed i64
        // to test runtime narrowing, then divide before main truncates.
        let local = "fn probe() -> i64:\n    val x: i32 = wide()\n    x / 1000\nmain = probe()\n";
        let param = "fn echo32(x: i32) -> i64:\n    x / 1000\nmain = echo32(wide())\n";
        for source in [local, param] {
            crate::interpreter::clear_interpreter_state();
            assert_eq!(run(&format!("fn wide() -> i64:\n    3000000000\n{source}")), -1294967);
        }
    }

    #[test]
    fn out_of_range_i32_literals_are_rejected_before_narrowing() {
        for literal in ["3000000000", "-2147483649"] {
            for source in [
                format!("fn probe() -> i64:\n    val x: i32 = {literal}\n    x\nmain = probe()\n"),
                format!("fn echo32(x: i32) -> i64:\n    x\nmain = echo32({literal})\n"),
            ] {
                crate::interpreter::clear_interpreter_state();
                let module = Parser::new(&source).parse().expect("parse");
                let error = evaluate_module(&module.items).expect_err("out-of-range i32 literal").to_string();
                assert!(error.contains("E1003"), "{error}");
                assert!(error.contains(&format!("literal {literal} is out of range for i32")), "{error}");
            }
        }
    }

    #[test]
    fn untyped_sum_does_not_wrap_with_310_i32_bindings_in_frame() {
        let mut src = String::from("fn probe() -> i64:\n");
        for i in 0..310 {
            src.push_str(&format!("    val a{i}: i32 = {i}\n"));
        }
        src.push_str("    var sum = 0\n    sum = sum + 2500000000\n    sum = sum + 2500000000\n    (sum + a0 + a309 - 309) / 1000000\nmain = probe()\n");
        assert_eq!(run(&src), 5000);
    }
}

#[cfg(test)]
mod pure_place_expr_tests {
    use super::is_pure_place_expr;
    use simple_parser::ast::Expr;

    fn ident(name: &str) -> Box<Expr> {
        Box::new(Expr::Identifier(name.to_string()))
    }

    fn index(receiver: Box<Expr>, index: Box<Expr>) -> Box<Expr> {
        Box::new(Expr::Index { receiver, index })
    }

    fn field(receiver: Box<Expr>, name: &str) -> Box<Expr> {
        Box::new(Expr::FieldAccess {
            receiver,
            field: name.to_string(),
        })
    }

    // Bug: doc/08_tracking/bug/seed_place_expr_nested_index_runs_getitem_twice_2026-12-01.md
    #[test]
    fn is_pure_place_expr_rejects_nested_index() {
        // `x[o[1]].f`: `o[1]` may dispatch a user `__getitem__`.
        let nested = field(index(ident("x"), index(ident("o"), Box::new(Expr::Integer(1)))), "f");
        assert!(!is_pure_place_expr(&nested));
        // `x[i + 1].f`: an operator may dispatch a user `__add__`.
        let operator = field(
            index(
                ident("x"),
                Box::new(Expr::Binary {
                    op: simple_parser::ast::BinOp::Add,
                    left: ident("i"),
                    right: Box::new(Expr::Integer(1)),
                }),
            ),
            "f",
        );
        assert!(!is_pure_place_expr(&operator));
    }

    #[test]
    fn is_pure_place_expr_keeps_name_and_literal_indices() {
        // `a.f`, `a[i].f`, `a[0].f`, `a["k"].f` keep the u64 coercion route.
        assert!(is_pure_place_expr(&field(ident("a"), "f")));
        assert!(is_pure_place_expr(&field(index(ident("a"), ident("i")), "f")));
        assert!(is_pure_place_expr(&field(index(ident("a"), Box::new(Expr::Integer(0))), "f")));
        assert!(is_pure_place_expr(&field(
            index(ident("a"), Box::new(Expr::String("k".to_string()))),
            "f"
        )));
    }
}

/// A call into a block-enum static starts from a frame of one shared entry,
/// whatever the enum's static count or the declaring scope's size.
#[cfg(test)]
mod block_enum_static_cost_tests {
    use super::*;

    fn enum_with_statics(count: usize) -> simple_parser::ast::EnumDef {
        enum_with_statics_at(count, 0)
    }

    /// `enum_with_statics`, declared after `blank_lines` empty lines: a
    /// different declaration of the same enum.
    fn enum_with_statics_at(count: usize, blank_lines: usize) -> simple_parser::ast::EnumDef {
        let statics: String = (0..count).map(|i| format!("    static fn s{i}() -> i64:\n        {i}\n")).collect();
        let source = format!("{}enum Opt:\n    A\n    B\n{statics}", "\n".repeat(blank_lines));
        let module = simple_parser::Parser::new(&source).parse().expect("parse");
        module
            .items
            .into_iter()
            .find_map(|node| match node {
                Node::Enum(e) => Some(e),
                _ => None,
            })
            .expect("enum")
    }

    /// Entries of the frame a call into `Opt.s0` starts from, after the
    /// declaring scope also bound `locals` unrelated locals.
    fn callee_frame_len(count: usize, locals: usize) -> usize {
        let mut env = Env::new();
        for i in 0..locals {
            env.insert(format!("v{i}"), Value::Int(i as i64));
        }
        bind_block_enum_statics(&enum_with_statics(count), &mut env);
        let (def, table) = block_enum_static(&env, "Opt", "s0").expect("Opt.s0 visible");
        assert_eq!(def.name, "s0");
        let frame = block_enum_frame(&table);
        let Some(Value::Dict(shared)) = frame.get(BLOCK_ENUMS) else {
            panic!("frame carries no block-enum table");
        };
        assert!(
            Arc::ptr_eq(shared, &table),
            "the frame must share the table, not copy it"
        );
        frame.len()
    }

    #[test]
    fn callee_frame_is_independent_of_group_and_scope_size() {
        assert_eq!(callee_frame_len(2, 0), 1);
        assert_eq!(callee_frame_len(18, 0), 1);
        assert_eq!(callee_frame_len(18, 50), 1);
    }

    /// A block that fails part-way still ends its block enums: the outer
    /// scope's table is back when the error reaches it.
    #[test]
    fn failing_block_restores_the_outer_table() {
        let mut env = Env::new();
        bind_block_enum_statics(&enum_with_statics(2), &mut env);
        let Some(Value::Dict(outer)) = env.get(BLOCK_ENUMS).cloned() else {
            panic!("no outer table");
        };
        let source = "fn f():
    enum Opt:
        A
        static fn s0() -> i64:
            42
    no_such_name
";
        let module = simple_parser::Parser::new(source).parse().expect("parse");
        let Some(Node::Function(f)) = module.items.into_iter().next() else {
            panic!("fn");
        };
        let (mut functions, mut classes) = (HashMap::new(), HashMap::new());
        let (enums, impl_methods) = (HashMap::new(), HashMap::new());
        let result =
            crate::interpreter::exec_block(&f.body, &mut env, &mut functions, &mut classes, &enums, &impl_methods);
        assert!(result.is_err(), "the block must fail");
        let Some(Value::Dict(after)) = env.get(BLOCK_ENUMS) else {
            panic!("outer table lost");
        };
        assert!(Arc::ptr_eq(&outer, after), "the inner enum outlived its failing block");
    }

    /// Running the declaration again (the block pre-scan, then the `enum`
    /// statement itself) keeps the bound table instead of rebuilding it.
    #[test]
    fn rebinding_the_same_declaration_keeps_the_table() {
        let e = enum_with_statics(3);
        let mut env = Env::new();
        bind_block_enum_statics(&e, &mut env);
        let Some(Value::Dict(first)) = env.get(BLOCK_ENUMS).cloned() else {
            panic!("no table");
        };
        bind_block_enum_statics(&e, &mut env);
        let Some(Value::Dict(second)) = env.get(BLOCK_ENUMS) else {
            panic!("no table");
        };
        assert!(Arc::ptr_eq(&first, second), "the table was rebuilt");
    }

    /// Mutually recursing functions that each declare `Opt` rebind it in
    /// every activation, rebuilding the table each time; each frame still
    /// holds one entry for the enum.
    #[test]
    fn recursing_declaration_does_not_grow_the_table() {
        let decls = [enum_with_statics(4), enum_with_statics_at(4, 1)];
        let mut frame = Env::new();
        for i in 0..100 {
            let before = frame.get(BLOCK_ENUMS).cloned();
            let mut child = Env::clone(&frame);
            bind_block_enum_statics(&decls[i % 2], &mut child);
            if let (Some(Value::Dict(old)), Some(Value::Dict(new))) = (before.as_ref(), child.get(BLOCK_ENUMS)) {
                assert!(!Arc::ptr_eq(old, new), "activation {i} did not rebuild the table");
            }
            frame = child;
        }
        let Some(Value::Dict(table)) = frame.get(BLOCK_ENUMS) else {
            panic!("no block-enum table");
        };
        assert_eq!(table.len(), 1);
        let Some(Value::Dict(group)) = table.get("Opt") else {
            panic!("no Opt group");
        };
        assert_eq!(group.len(), 4);
    }

    #[test]
    fn array_store_rejects_bool_float_text_and_struct_indices() {
        let cases = [
            (
                "bool literal",
                "fn probe() -> i64:\n    var xs = [1, 2]\n    xs[true] = 9\n    xs[1]\nmain = probe()\n",
            ),
            (
                "bool param",
                "struct One:\n    n: i64\nfn put(i: bool):\n    var xs = [One(n: 0)]\n    xs[i] = One(n: 1)\nfn main():\n    put(false)\n",
            ),
            (
                "f64 param",
                "struct One:\n    n: i64\nfn put(i: f64):\n    var xs = [One(n: 0)]\n    xs[i] = One(n: 1)\nfn main():\n    put(0.0)\n",
            ),
            (
                "struct param",
                "struct One:\n    n: i64\nfn put(i: One):\n    var xs = [One(n: 0)]\n    xs[i] = One(n: 1)\nfn main():\n    put(One(n: 0))\n",
            ),
            (
                "text param",
                "struct One:\n    n: i64\nfn put(i: text):\n    var xs = [One(n: 0)]\n    xs[i] = One(n: 1)\nfn main():\n    put(\"0\")\n",
            ),
            (
                "compound bool",
                "fn probe() -> i64:\n    var xs = [1, 2]\n    xs[true] += 5\n    xs[1]\nmain = probe()\n",
            ),
            (
                "field array bool",
                "class Box:\n    xs: [i64]\n    me put():\n        self.xs[true] = 9\nfn main():\n    var b = Box(xs: [1, 2])\n    b.put()\n",
            ),
            (
                "nested grid bool",
                "fn probe() -> i64:\n    var g = [[1, 2], [3, 4]]\n    g[true][0] = 9\n    g[1][0]\nmain = probe()\n",
            ),
        ];
        for (label, src) in cases {
            let module = simple_parser::Parser::new(src).parse().expect("parse");
            let err = crate::interpreter::evaluate_module(&module.items)
                .err()
                .unwrap_or_else(|| panic!("{label}: expected non-integer array store index to be refused"));
            let msg = err.to_string();
            let accepted_msg = msg.contains("must be an integer")
                || (label == "compound bool" && msg.contains("cannot index array with type `bool`"));
            assert!(accepted_msg, "{label}: unexpected error: {err}");
        }
    }

    #[test]
    fn array_store_accepts_integer_indices_and_stops_on_u64_max() {
        let ok_src = "\
fn probe() -> i64:
    var xs = [10, 20, 30]
    val i: u64 = 1u64
    val j: u8 = 2u8
    xs[0] = 1
    xs[i] = 2
    xs[j] = 3
    xs[-1] = 4
    xs[0] + xs[1] + xs[2]
main = probe()
";
        let module = simple_parser::Parser::new(ok_src).parse().expect("parse");
        assert_eq!(crate::interpreter::evaluate_module(&module.items).expect("eval"), 7);

        let oob_src = "\
fn probe() -> i64:
    var xs = [1, 2]
    val i: u64 = 0u64
    xs[i - 1u64] = 9
    xs[1]
main = probe()
";
        let module = simple_parser::Parser::new(oob_src).parse().expect("parse");
        let err = crate::interpreter::evaluate_module(&module.items)
            .err()
            .expect("u64::MAX must be out of bounds, not element -1");
        assert!(
            err.to_string().contains("out of bounds"),
            "unexpected u64::MAX error: {err}"
        );
    }

    #[test]
    fn array_coercion_clean_mask_matches_predicate_exhaustively() {
        use crate::value::ArrayData;
        let sample_values: Vec<Value> = vec![
            Value::Int(0),
            Value::Int(127),
            Value::Int(-128),
            Value::Int(128),
            Value::Int(32767),
            Value::Int(40000),
            Value::Int(i32::MAX as i64),
            Value::Int(i32::MAX as i64 + 1),
            Value::Int(i64::MIN),
            Value::UInt { value: 7, width: 8 },
            Value::UInt { value: 7, width: 16 },
            Value::UInt { value: 7, width: 32 },
            Value::UInt { value: 7, width: 64 },
            Value::Float(1.5),
            Value::Float32(1.5),
            Value::Bool(true),
            Value::Nil,
            Value::Symbol("sym".into()),
            Value::text("hello"),
            Value::Enum {
                enum_name: "Option".into(),
                variant: "Some".into(),
                payload: Some(Box::new(Value::Int(3))),
            },
            Value::Enum {
                enum_name: "Option".into(),
                variant: "None".into(),
                payload: None,
            },
            Value::Enum {
                enum_name: "Option".into(),
                variant: "Some".into(),
                payload: None,
            },
            Value::Enum {
                enum_name: "Color".into(),
                variant: "Red".into(),
                payload: None,
            },
            Value::array(vec![Value::Int(1)]),
        ];
        let scalar_names = [
            "bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "text",
        ];
        for v in &sample_values {
            let mask = ArrayData::elem_clean_mask(v);
            for name in scalar_names {
                let ty = Type::Simple(name.to_string());
                let bit = clean_bit_for_declared_element(&ty);
                assert_ne!(bit, 0, "expected bit for {name}");
                let expected_clean = !value_needs_declared_coercion(v, &ty);
                assert_eq!(
                    (mask & bit) == bit,
                    expected_clean,
                    "scalar mismatch for value={v:?}, type={name}, mask={mask:#x}, bit={bit:#x}"
                );

                let opt_ty = Type::Optional(Box::new(ty.clone()));
                let opt_bit = clean_bit_for_declared_element(&opt_ty);
                assert_ne!(opt_bit, 0, "expected opt bit for {name}?");
                let inner = flat_optional_inner(&opt_ty).expect("flat optional");
                let expected_opt_clean = !(matches!(v, Value::Enum { enum_name, .. } if enum_name == "Option")
                    || (!matches!(v, Value::Nil) && value_needs_declared_coercion(v, inner)));
                assert_eq!(
                    (mask & opt_bit) == opt_bit,
                    expected_opt_clean,
                    "optional mismatch for value={v:?}, type={name}?, mask={mask:#x}, bit={opt_bit:#x}"
                );
            }
            // Non-scalar optional `[Point?]` uses ARRAY_CLEAN_OPT_NO_ENUM.
            let point_opt = Type::Optional(Box::new(Type::Simple("Point".to_string())));
            let point_bit = clean_bit_for_declared_element(&point_opt);
            assert_eq!(point_bit, crate::value::ARRAY_CLEAN_OPT_NO_ENUM);
            let expected_point_clean = !matches!(v, Value::Enum { enum_name, .. } if enum_name == "Option");
            assert_eq!(
                (mask & point_bit) == point_bit,
                expected_point_clean,
                "non-scalar optional mismatch for value={v:?}"
            );
        }
    }

    #[test]
    fn array_coercion_clean_mask_caches_and_invalidates_soundly() {
        use crate::value::{
            ArrayData, FloatArrayKind, ARRAY_CLEAN_BOOL, ARRAY_CLEAN_F64, ARRAY_CLEAN_I32, ARRAY_CLEAN_I64,
            ARRAY_CLEAN_OPT_SHIFT,
        };
        let opt_i64_bit = ARRAY_CLEAN_I64 << ARRAY_CLEAN_OPT_SHIFT;
        let i64_ty = Type::Simple("i64".to_string());
        let i32_ty = Type::Simple("i32".to_string());
        let f64_ty = Type::Simple("f64".to_string());
        let opt_i64_ty = Type::Optional(Box::new(i64_ty.clone()));

        // First coercion marks CLEAN_I64 in-place without cloning the Arc.
        let arc = Arc::new(ArrayData::from(vec![Value::Int(1), Value::Int(2)]));
        assert!(!arc.is_coercion_clean(ARRAY_CLEAN_I64));
        let coerced = coerce_to_declared_array(Value::Array(Arc::clone(&arc)), &i64_ty);
        let Value::Array(mut arc) = coerced else {
            panic!("expected Array");
        };
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I64));

        // Matching push_value preserves CLEAN_I64.
        Arc::make_mut(&mut arc).push_value(Value::Int(3));
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I64));

        // Pushing a wide i64 preserves CLEAN_I64 but clears CLEAN_I32.
        let coerced32 = coerce_to_declared_array(Value::Array(arc), &i32_ty);
        let Value::Array(mut arc) = coerced32 else {
            panic!("expected Array");
        };
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I32));
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I64));
        Arc::make_mut(&mut arc).push_value(Value::Int(5_000_000_000));
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I64));
        assert!(!arc.is_coercion_clean(ARRAY_CLEAN_I32));

        // Coercing as `[i32]` now rescans and truncates the wide element.
        let Value::Array(arc) = coerce_to_declared_array(Value::Array(arc), &i32_ty) else {
            panic!("expected Array");
        };
        assert_eq!(arc.get_value(3), Some(Value::Int((5_000_000_000i64 as i32) as i64)));
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I32));

        // Pushing a float clears CLEAN_I64; subsequent `[i64]` coercion converts it.
        let mut arc = arc;
        Arc::make_mut(&mut arc).push_value(Value::Float(9.75));
        assert!(!arc.is_coercion_clean(ARRAY_CLEAN_I64));
        let Value::Array(mut arc) = coerce_to_declared_array(Value::Array(arc), &i64_ty) else {
            panic!("expected Array");
        };
        assert_eq!(arc.get_value(4), Some(Value::Int(9)));
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I64));

        // assign_index with gap pads Nil: clears CLEAN_BOOL while keeping CLEAN_I64 & opt_i64_bit.
        arc.mark_coercion_clean(ARRAY_CLEAN_BOOL | opt_i64_bit);
        Arc::make_mut(&mut arc).assign_index(7, Value::Int(42));
        assert!(!arc.is_coercion_clean(ARRAY_CLEAN_BOOL));
        assert!(arc.is_coercion_clean(ARRAY_CLEAN_I64));
        assert!(arc.is_coercion_clean(opt_i64_bit));

        // Arbitrary DerefMut clears clean_mask conservatively.
        Arc::make_mut(&mut arc).push(Value::Int(99));
        assert_eq!(arc.clean_mask_bits(), 0);

        // Float array tag (`needs_float_tag`) is still attached even if CLEAN_F64 is set.
        let f_arc = Arc::new(ArrayData::from(vec![Value::Float(1.0)]));
        f_arc.mark_coercion_clean(ARRAY_CLEAN_F64);
        assert_eq!(f_arc.float_kind(), None);
        let Value::Array(tagged) = coerce_to_declared_array(Value::Array(f_arc), &f64_ty) else {
            panic!("expected Array");
        };
        assert_eq!(tagged.float_kind(), Some(FloatArrayKind::F64));
        assert!(tagged.is_coercion_clean(ARRAY_CLEAN_F64));

        // Erased integer preserved in `[f64]` must NOT be marked CLEAN_F64.
        let mixed_f = Arc::new(ArrayData::from(vec![Value::Int(1), Value::Float(2.0)]));
        let Value::Array(tagged_mixed) = coerce_to_declared_array(Value::Array(mixed_f), &f64_ty) else {
            panic!("expected Array");
        };
        assert_eq!(tagged_mixed.float_kind(), Some(FloatArrayKind::F64));
        assert!(!tagged_mixed.is_coercion_clean(ARRAY_CLEAN_F64));

        // Optional `[i64?]` normalizes `Some(7)` and caches CLEAN_OPT_I64.
        let opt_arc = Arc::new(ArrayData::from(vec![
            Value::Enum {
                enum_name: "Option".into(),
                variant: "Some".into(),
                payload: Some(Box::new(Value::Int(7))),
            },
            Value::Nil,
        ]));
        let Value::Array(norm_opt) = coerce_to_declared_array(Value::Array(opt_arc), &opt_i64_ty) else {
            panic!("expected Array");
        };
        assert_eq!(norm_opt.get_value(0), Some(Value::Int(7)));
        assert_eq!(norm_opt.get_value(1), Some(Value::Nil));
        assert!(norm_opt.is_coercion_clean(opt_i64_bit));
    }
}

#[cfg(test)]
mod call_root_field_assignment_tests {
    use simple_parser::Parser;

    use crate::interpreter::evaluate_module;

    fn run_src(src: &str) -> i32 {
        let module = Parser::new(src).parse().expect("parse");
        evaluate_module(&module.items).expect("evaluate")
    }

    fn run_src_err(src: &str) -> String {
        let module = Parser::new(src).parse().expect("parse");
        evaluate_module(&module.items).expect_err("expected error").to_string()
    }

    #[test]
    fn call_root_field_assign_and_compound_cover_class_nested_and_indexed_shapes() {
        let src = r#"
var G: i64 = 0
class Box:
    n: i64
    u: u8
    opt: i64?
struct Row:
    n: i64
class Outer:
    row: Row
class Keeper:
    b: Box
    fn held() -> Box:
        G = G + 1
        self.b

var GB = Box(n: 1, u: 0, opt: nil)
var GO = Outer(row: Row(n: 1))
var GS: [Box] = [Box(n: 1, u: 0, opt: nil)]

fn box() -> Box:
    G = G + 1
    GB
fn outer() -> Outer:
    G = G + 1
    GO
fn boxes() -> [Box]:
    G = G + 1
    GS
fn maybe() -> Box?:
    G = G + 1
    Some(GB)
fn pair() -> (Box, i64):
    G = G + 1
    (GB, 9)

fn main() -> i64:
    val k = Keeper(b: GB)
    box().n = 5
    box().n += 2
    outer().row.n = 10
    outer().row.n += 3
    boxes()[0].n = 20
    boxes()[0].n += 4
    k.held().n += 1
    maybe()!.n += 10
    pair().0.n += 100
    var wide: i64 = 300
    box().u = wide
    box().opt = 7
    val opt_val = GB.opt ?? -1
    # GB.n = 5 + 2 + 1 + 10 + 100 = 118; GO.row.n = 13; GS[0].n = 24; GB.u = 44; opt_val = 7; G = 11
    if GB.n != 118: return 1
    if GO.row.n != 13: return 2
    if GS[0].n != 24: return 3
    if GB.u != 44: return 4
    if opt_val != 7: return 5
    if G != 11: return 6
    0
"#;
        assert_eq!(run_src(src), 0);
    }

    #[test]
    fn call_root_field_assign_evaluates_rhs_before_call_before_index_once() {
        let src = r#"
var LOG: text = ""
class Box:
    n: i64
var GB = Box(n: 1)
var GS: [Box] = [Box(n: 10)]

fn rhs(v: i64) -> i64:
    LOG = LOG + "rhs;"
    v
fn box() -> Box:
    LOG = LOG + "call;"
    GB
fn boxes() -> [Box]:
    LOG = LOG + "call;"
    GS
fn idx() -> i64:
    LOG = LOG + "idx;"
    0

fn main() -> i64:
    box().n = rhs(5)
    if LOG != "rhs;call;": return 1
    LOG = ""
    box().n += rhs(2)
    if LOG != "rhs;call;": return 2
    LOG = ""
    boxes()[idx()].n = rhs(9)
    if LOG != "rhs;call;idx;": return 3
    LOG = ""
    boxes()[idx()].n += rhs(3)
    if LOG != "rhs;call;idx;": return 4
    if GB.n != 7 or GS[0].n != 12: return 5
    0
"#;
        assert_eq!(run_src(src), 0);
    }

    #[test]
    fn call_root_field_assign_allows_fresh_struct_and_refuses_shared_struct_loudly() {
        let fresh = r#"
var G: i64 = 0
struct Row:
    n: i64
fn fresh_row() -> Row:
    G = G + 1
    Row(n: 1)
fn main() -> i64:
    fresh_row().n = 5
    fresh_row().n += 1
    G
"#;
        assert_eq!(run_src(fresh), 2);

        let shared_plain = r#"
struct Row:
    n: i64
var GR = Row(n: 1)
fn shared_row() -> Row:
    GR
fn main() -> i64:
    shared_row().n = 5
    0
"#;
        assert!(run_src_err(shared_plain).contains("call-result place root reaches storage that is still shared"));

        let shared_aug = r#"
struct Row:
    n: i64
var GR = Row(n: 1)
fn shared_row() -> Row:
    GR
fn main() -> i64:
    shared_row().n += 1
    0
"#;
        assert!(run_src_err(shared_aug).contains("call-result place root reaches storage that is still shared"));

        let shared_arr_struct = r#"
struct Row:
    n: i64
var GRS: [Row] = [Row(n: 1)]
fn crates() -> [Row]:
    GRS
fn main() -> i64:
    crates()[0].n = 5
    0
"#;
        assert!(run_src_err(shared_arr_struct).contains("call-result place root reaches storage that is still shared"));
    }

    #[test]
    fn call_root_field_assign_supports_property_setters() {
        let src = r#"
var G: i64 = 0
class Meter:
    _val: i64
    fn get_level() -> i64:
        self._val
    me set_level(v: i64):
        self._val = v
var GM = Meter(_val: 2)
fn meter() -> Meter:
    G = G + 1
    GM
fn main() -> i64:
    meter().level = 10
    meter().level += 5
    if GM._val != 15: return 1
    if G != 2: return 2
    0
"#;
        assert_eq!(run_src(src), 0);
    }
}
