//! Enum discriminant/payload SFFI bridge for the interpreter.
//!
//! Codegen lowers enum values to heap-allocated `RuntimeEnum` records and
//! reads them back via the `rt_enum_discriminant`/`rt_enum_payload` externs
//! (see `simple_runtime::value::objects`). The interpreter never allocates a
//! `RuntimeEnum` — it represents enum values natively as `Value::Enum { .. }`
//! — but the self-hosted compiler source (disc-dispatch idiom) calls these
//! externs directly on ordinary enum values (`TypeKind`, `ExprKind`,
//! `StmtKind`, `HirExprKind`, `HirBinOp`, ...), so the interpreter must expose
//! the same two externs against `Value::Enum` and reproduce the runtime's
//! semantics EXACTLY — the discriminant is the owning enum's declaration
//! index, the same constant codegen bakes in for that owner (#6953).

use std::sync::Arc;

use crate::codegen::shared::enum_runtime_type_id;
use crate::error::CompileError;
use crate::value::Value;
use simple_parser::ast::EnumDef;
use simple_runtime::value::declared_variant_discriminant;

/// #6953: discriminant of an interpreter enum value -- the declaration index
/// of `variant` in its OWNING enum `enum_name`, which the value carries.
/// Builtin `Option`/`Result` keep their fixed ABI values. This is the value
/// codegen bakes into the owner's constructors and match arms, so a value
/// crossing the interpreter/native bridge is tested correctly. An owner the
/// interpreter has no definition for falls back by name, reported.
pub(crate) fn interpreter_enum_discriminant(enum_name: &str, variant: &str) -> u32 {
    if let Some(builtin) = crate::hir::builtin_owner_discriminant(enum_name, variant) {
        return builtin as u32;
    }
    let tail = enum_name.rsplit(['.', ':']).next().unwrap_or(enum_name);
    let index_in = |def: &EnumDef| declared_variant_discriminant(def.variants.iter().map(|v| v.name.as_str()), variant);
    let names: &[&str] = if tail == enum_name { &[enum_name] } else { &[enum_name, tail] };
    names
        .iter()
        .find_map(|&name| {
            crate::interpreter::BLOCK_SCOPED_ENUMS
                .with(|enums| enums.borrow().get(name).and_then(|def| index_in(def)))
                .or_else(|| crate::interpreter_sffi::interp_enum_variant_index(name, variant))
                .or_else(|| {
                    crate::interpreter::GLOBAL_ENUMS.with(|enums| enums.borrow().get(name).and_then(|def| index_in(def)))
                })
        })
        .unwrap_or_else(|| crate::hir::name_only_variant_discriminant("interpreter enum value", variant) as u32)
}

/// The declaration of the enum `enum_name`, from the same tables and in the
/// same order as `interpreter_enum_discriminant`.
pub(crate) fn enum_definition(enum_name: &str) -> Option<Arc<EnumDef>> {
    let tail = enum_name.rsplit(['.', ':']).next().unwrap_or(enum_name);
    [enum_name, tail].into_iter().find_map(|name| {
        crate::interpreter::BLOCK_SCOPED_ENUMS
            .with(|enums| enums.borrow().get(name).cloned())
            .or_else(|| crate::interpreter_sffi::interp_enum_definition(name))
            .or_else(|| crate::interpreter::GLOBAL_ENUMS.with(|enums| enums.borrow().get(name).cloned()))
    })
}

/// The user enum with this runtime identity, and the name it is known by.
pub(crate) fn enum_by_runtime_id(enum_id: u32) -> Option<(String, Arc<EnumDef>)> {
    let find = |enums: &std::collections::HashMap<String, Arc<EnumDef>>| {
        enums
            .iter()
            .filter(|(name, _)| enum_runtime_type_id(name) == enum_id)
            .min_by(|a, b| a.0.cmp(b.0))
            .map(|(name, def)| (name.clone(), def.clone()))
    };
    crate::interpreter::BLOCK_SCOPED_ENUMS
        .with(|enums| find(&enums.borrow()))
        .or_else(|| crate::interpreter_sffi::interp_enum_by_runtime_id(enum_id))
        .or_else(|| crate::interpreter::GLOBAL_ENUMS.with(|enums| find(&enums.borrow())))
}

/// Get the discriminant (declaration index) of an enum value.
///
/// Mirrors `simple_runtime::value::objects::rt_enum_discriminant`: returns
/// the owning enum's declaration index for an enum value, or -1 if the value
/// is not an enum.
pub fn rt_enum_discriminant_fn(args: &[Value]) -> Result<Value, CompileError> {
    let disc = match args.first() {
        Some(Value::Enum { enum_name, variant, .. }) => i64::from(interpreter_enum_discriminant(enum_name, variant)),
        _ => -1,
    };
    Ok(Value::Int(disc))
}

/// Get the payload of an enum value.
///
/// Mirrors `simple_runtime::value::objects::rt_enum_payload`: returns the
/// payload value if present, or `Value::Nil` if the enum variant carries no
/// payload / the value is not an enum at all.
pub fn rt_enum_payload_fn(args: &[Value]) -> Result<Value, CompileError> {
    let payload = match args.first() {
        Some(Value::Enum { payload: Some(p), .. }) => (**p).clone(),
        _ => Value::Nil,
    };
    Ok(payload)
}

/// The payload of the builtin `Option`, any other value unchanged.
///
/// Mirrors `rt_unwrap_or_self` of both native runtimes: the canonical Option
/// yields its payload, which for `None` is nil. A user enum (even one with a
/// `Some` variant) and a non-enum value are returned as they are.
pub fn rt_unwrap_or_self_fn(args: &[Value]) -> Result<Value, CompileError> {
    Ok(match args.first() {
        Some(Value::Enum { enum_name, payload, .. }) if enum_name == "Option" => {
            payload.as_deref().cloned().unwrap_or(Value::Nil)
        }
        Some(other) => other.clone(),
        None => Value::Nil,
    })
}

/// Get the runtime enum-family identity of an enum value.
///
/// Mirrors `simple_runtime::value::objects::rt_enum_id` after the same value
/// crosses the interpreter/native bridge. Result and Option retain reserved
/// IDs 0 and 1; user enum identities use the shared type-ID function. Variant
/// discriminants are a separate field and are not changed here.
pub fn rt_enum_id_fn(args: &[Value]) -> Result<Value, CompileError> {
    let id = match args.first() {
        Some(Value::Enum { enum_name, .. }) => i64::from(enum_runtime_type_id(enum_name)),
        _ => -1,
    };
    Ok(Value::Int(id))
}

/// Build an enum value from its runtime identity.
///
/// Mirrors `simple_runtime::value::objects::rt_enum_new(enum_id, disc, payload)`
/// for interpreter values: `enum_id` is the owner's `enum_runtime_type_id`
/// (as returned by `rt_enum_id`) and `disc` its declaration index (as returned
/// by `rt_enum_discriminant`), so `rt_enum_new(rt_enum_id(v),
/// rt_enum_discriminant(v), rt_enum_payload(v))` rebuilds `v`. Unknown owners
/// or out-of-range discriminants are a semantic error, never a silent nil.
pub fn rt_enum_new_fn(args: &[Value]) -> Result<Value, CompileError> {
    let int_arg = |i: usize| match args.get(i) {
        Some(Value::Int(n)) => i32::try_from(*n).ok().and_then(|word| u32::try_from(word).ok()),
        _ => None,
    };
    let (Some(enum_id), Some(disc)) = (int_arg(0), int_arg(1)) else {
        return Err(CompileError::semantic(
            "rt_enum_new expects nonnegative i32 enum_id and discriminant".to_string(),
        ));
    };
    let payload = args.get(2).cloned().unwrap_or(Value::Nil);
    let builtin = match enum_id {
        0 => Some(("Result", ["Ok", "Err"])),
        1 => Some(("Option", ["Some", "None"])),
        _ => None,
    };
    if let Some((name, variants)) = builtin {
        let Some(variant) = variants.get(disc as usize) else {
            return Err(CompileError::semantic(format!("rt_enum_new: {name} has no discriminant {disc}")));
        };
        let payload = if *variant == "None" { None } else { Some(Box::new(payload)) };
        return Ok(Value::Enum { enum_name: name.to_string(), variant: variant.to_string(), payload });
    }
    let Some((enum_name, def)) = enum_by_runtime_id(enum_id) else {
        return Err(CompileError::semantic(format!("rt_enum_new: no enum with runtime id {enum_id}")));
    };
    let Some(variant) = def.variants.get(disc as usize) else {
        return Err(CompileError::semantic(format!("rt_enum_new: {enum_name} has no discriminant {disc}")));
    };
    let payload = variant.fields.as_ref().map(|_| Box::new(payload));
    Ok(Value::Enum { enum_name, variant: variant.name.clone(), payload })
}

#[cfg(test)]
mod rt_enum_new_tests {
    use super::*;

    #[test]
    fn builtin_option_some_round_trips() {
        let v = rt_enum_new_fn(&[Value::Int(1), Value::Int(0), Value::Int(7)]).unwrap();
        assert_eq!(
            v,
            Value::Enum { enum_name: "Option".into(), variant: "Some".into(), payload: Some(Box::new(Value::Int(7))) }
        );
        assert_eq!(rt_enum_id_fn(&[v.clone()]).unwrap(), Value::Int(1));
        assert_eq!(rt_enum_discriminant_fn(&[v]).unwrap(), Value::Int(0));
    }

    #[test]
    fn invalid_wire_words_do_not_wrap_to_builtin_variants() {
        for (enum_id, disc) in [(1, 1_i64 << 32), ((1_i64 << 32) + 1, 0), (i64::MIN, 0)] {
            let args = [Value::Int(enum_id), Value::Int(disc), Value::Nil];
            assert!(rt_enum_new_fn(&args).is_err(), "accepted enum {enum_id}, variant {disc}");
        }
    }

    #[test]
    fn unwrap_or_self_yields_the_payload_of_the_builtin_option_only() {
        let some = rt_enum_new_fn(&[Value::Int(1), Value::Int(0), Value::Int(7)]).unwrap();
        assert_eq!(rt_unwrap_or_self_fn(&[some]).unwrap(), Value::Int(7));
        let none = Value::Enum { enum_name: "Option".into(), variant: "None".into(), payload: None };
        assert_eq!(rt_unwrap_or_self_fn(&[none]).unwrap(), Value::Nil);
        let user = Value::Enum { enum_name: "Maybe".into(), variant: "Some".into(), payload: Some(Box::new(Value::Int(7))) };
        assert_eq!(rt_unwrap_or_self_fn(&[user.clone()]).unwrap(), user);
        assert_eq!(rt_unwrap_or_self_fn(&[Value::Int(9)]).unwrap(), Value::Int(9));
    }

    #[test]
    fn unknown_identity_is_an_error_not_nil() {
        assert!(rt_enum_new_fn(&[Value::Int(1), Value::Int(9), Value::Nil]).is_err());
        assert!(rt_enum_new_fn(&[Value::Int(123456), Value::Int(0), Value::Nil]).is_err());
        assert!(rt_enum_new_fn(&[]).is_err());
    }
}

#[cfg(test)]
mod rt_enum_id_tests {
    use super::*;

    fn enum_value(enum_name: &str, variant: &str) -> Value {
        Value::Enum { enum_name: enum_name.to_string(), variant: variant.to_string(), payload: None }
    }

    #[test]
    fn same_enum_shares_positive_id_across_variants() {
        let a = rt_enum_id_fn(&[enum_value("SymbolKind", "Function")]).unwrap();
        let b = rt_enum_id_fn(&[enum_value("SymbolKind", "Variable")]).unwrap();
        assert_eq!(a, b);
        assert!(matches!(a, Value::Int(n) if n > 0));
    }

    #[test]
    fn different_enums_differ_and_non_enum_is_negative() {
        let a = rt_enum_id_fn(&[enum_value("SymbolKind", "Function")]).unwrap();
        let b = rt_enum_id_fn(&[enum_value("HirTypeKind", "Function")]).unwrap();
        assert_ne!(a, b);
        assert_eq!(rt_enum_id_fn(&[Value::Int(3)]).unwrap(), Value::Int(-1));
        assert_eq!(rt_enum_id_fn(&[]).unwrap(), Value::Int(-1));
    }

    #[test]
    fn builtin_family_ids_match_native_reserved_ids() {
        assert_eq!(rt_enum_id_fn(&[enum_value("Result", "Ok")]).unwrap(), Value::Int(0));
        assert_eq!(rt_enum_id_fn(&[enum_value("Result", "Err")]).unwrap(), Value::Int(0));
        assert_eq!(rt_enum_id_fn(&[enum_value("Option", "Some")]).unwrap(), Value::Int(1));
        assert_eq!(rt_enum_id_fn(&[enum_value("Option", "None")]).unwrap(), Value::Int(1));
    }

    #[test]
    fn interpreter_family_id_agrees_with_native_bridge() {
        for (name, variant) in [
            ("Result", "Ok"),
            ("Result", "Err"),
            ("Option", "Some"),
            ("Option", "None"),
            ("SymbolKind", "Function"),
            ("pkg.Mode", "Shared"),
        ] {
            let interpreted = enum_value(name, variant);
            let native = crate::runtime_bridge::value_to_runtime(&interpreted);
            let native_id = simple_runtime::value::rt_enum_id(native);
            assert_eq!(
                rt_enum_id_fn(&[interpreted]).unwrap(),
                Value::Int(native_id),
                "enum family {name}::{variant} changed identity across the bridge",
            );
        }
    }

    #[test]
    fn family_id_alignment_does_not_change_variant_discriminants() {
        for name in ["Option", "Result", "pkg.Mode"] {
            let interpreted = enum_value(name, "Shared");
            let native = crate::runtime_bridge::value_to_runtime(&interpreted);
            assert_eq!(
                rt_enum_discriminant_fn(&[interpreted]).unwrap(),
                Value::Int(simple_runtime::value::rt_enum_discriminant(native)),
            );
        }
    }
}
