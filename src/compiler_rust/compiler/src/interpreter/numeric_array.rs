//! The interpreter keeps array element types on lexical bindings. Inferring from
//! the first runtime element would specialize an erased parameter differently
//! on successive calls and lose the declared precision of empty arrays.
use crate::value::{Env, Value};
use simple_parser::ast::{BinOp, Expr, Type, UnaryOp};
use simple_parser::NumericSuffix;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct NumericKind(u8);

impl NumericKind {
    // Three scalar kinds per dimension. Keep the byte range below 64 free
    // for the existing optional and signed-width marks.
    pub(crate) const ERASED_ARRAY: Self = Self(63);
    pub(crate) const INTEGER: Self = Self(64);
    pub(crate) const F32: Self = Self(65);
    pub(crate) const F64: Self = Self(66);

    pub(crate) fn mark(self) -> u8 {
        self.0
    }

    pub(crate) fn from_mark(mark: u8) -> Option<Self> {
        match mark {
            8 | 16 | 32 => Some(Self::INTEGER),
            crate::value::DECLARED_F32 => Some(Self::F32),
            63..=254 => Some(Self(mark)),
            _ => None,
        }
    }

    pub(crate) fn from_type(ty: &Type) -> Option<Self> {
        fn from_resolved(ty: &Type) -> Option<NumericKind> {
            match ty {
                Type::Simple(name) => match name.as_str() {
                    "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" => Some(NumericKind::INTEGER),
                    "f32" => Some(NumericKind::F32),
                    "f64" => Some(NumericKind::F64),
                    _ => None,
                },
                Type::Array { element, .. } if matches!(element.as_ref(), Type::Simple(ty) if ty == "any") => {
                    Some(NumericKind::ERASED_ARRAY)
                }
                Type::Array { element, .. } => from_resolved(element)?.array(),
                _ => None,
            }
        }
        let resolved = super::resolve_declared_type_alias(ty);
        from_resolved(&resolved)
    }

    pub(crate) fn array(self) -> Option<Self> {
        if self == Self::ERASED_ARRAY {
            return None;
        }
        self.0.checked_add(3).filter(|mark| *mark < u8::MAX).map(Self)
    }

    pub(crate) fn element(self) -> Option<Self> {
        (self.0 >= 67).then(|| Self(self.0 - 3))
    }

    pub(crate) fn float_element(self) -> Option<Self> {
        self.element().filter(|elem| matches!(*elem, Self::F32 | Self::F64))
    }

    pub(crate) fn scalar_element(self) -> Option<Self> {
        self.element().filter(|elem| matches!(*elem, Self::INTEGER | Self::F32 | Self::F64))
    }

    /// Context supplied to an array literal assigned after a binding's
    /// declaration. Integer widths have their own coercion rules.
    pub(crate) fn float_or_erased_array_type(self) -> Option<Type> {
        let inner = if self == Self::ERASED_ARRAY {
            Type::Simple("any".into())
        } else {
            match self.element()? {
                Self::F32 => Type::Simple("f32".into()),
                Self::F64 => Type::Simple("f64".into()),
                nested => nested.float_or_erased_array_type()?,
            }
        };
        Some(Type::Array {
            element: Box::new(inner),
            size: None,
        })
    }

    fn join(self, other: Self) -> Option<Self> {
        if self == other {
            return Some(self);
        }
        if self == Self::ERASED_ARRAY || other == Self::ERASED_ARRAY {
            return None;
        }
        if self.element().is_some() || other.element().is_some() {
            return None;
        }
        Some(Self(self.0.max(other.0)))
    }

    pub(crate) fn float_array_kind(self) -> Option<crate::value::FloatArrayKind> {
        match self {
            Self::F32 => Some(crate::value::FloatArrayKind::F32),
            Self::F64 => Some(crate::value::FloatArrayKind::F64),
            _ => None,
        }
    }

    /// Validate the evaluated operand before publishing a new floating element.
    /// Decided 2026-12-25 (Fable): statically typed integers (`allow_int_widen`)
    /// widen to the target float width, while `any` never converts an integer
    /// implicitly — only a runtime float value is accepted there.
    pub(crate) fn checked_element(
        self,
        value: Value,
        allow_int_widen: bool,
    ) -> Result<Value, crate::error::CompileError> {
        use crate::error::{codes, CompileError, ErrorContext};
        if matches!(self, Self::F32 | Self::F64) {
            let value = match value {
                Value::Enum {
                    enum_name,
                    variant,
                    payload: Some(inner),
                } if enum_name == "Option" && variant == "Some" => *inner,
                other => other,
            };
            let allowed = match &value {
                Value::Float(_) | Value::Float32(_) => true,
                Value::Int(_) | Value::UInt { .. } => allow_int_widen,
                _ => false,
            };
            if !allowed {
                let ty = if self == Self::F32 { "f32" } else { "f64" };
                return Err(CompileError::semantic_with_context(
                    format!(
                        "f64 array store: only a float can be stored into a [{ty}] array (an integer behind `any` is not converted), got {}",
                        value.type_name()
                    ),
                    ErrorContext::new().with_code(codes::TYPE_MISMATCH),
                ));
            }
            return Ok(self.store(value));
        }
        Ok(self.store(value))
    }

    pub(crate) fn store(self, value: Value) -> Value {
        match (self, value) {
            (Self::F64, Value::Int(i)) => Value::Float(i as f64),
            (Self::F64, Value::UInt { value, .. }) => Value::Float(value as f64),
            (Self::F64, Value::Float32(f)) => Value::Float(f.into()),
            (Self::F32, Value::Int(i)) => Value::Float32(i as f32),
            (Self::F32, Value::UInt { value, .. }) => Value::Float32(value as f32),
            (Self::F32, Value::Float(f)) => Value::Float32(f as f32),
            (_, v) => v,
        }
    }
}

pub(crate) fn static_kind_with(expr: &Expr, lookup: &impl Fn(&str) -> Option<NumericKind>) -> Option<NumericKind> {
    static_kind_resolved(expr, lookup, &|_| None)
}

/// A name shared by overloads establishes a result type only if all
/// declarations agree. Actual argument values never specialize an array.
fn method_result<'a>(class: &'a super::ClassDef, method: &str) -> Option<&'a Type> {
    let mut candidates = class.methods.iter().filter(|f| f.name == method);
    let result = candidates.next()?.return_type.as_ref()?;
    candidates.all(|f| f.return_type.as_ref() == Some(result)).then_some(result)
}

/// True when `receiver` is a field that its class declares as `[u8]`. The kind
/// marks do not tell `u8` from the wider integers.
pub(crate) fn is_byte_list_field(
    receiver: &Expr,
    env: &Env,
    functions: &std::collections::HashMap<String, std::sync::Arc<super::FunctionDef>>,
    classes: &std::collections::HashMap<String, std::sync::Arc<super::ClassDef>>,
) -> bool {
    let Expr::FieldAccess { receiver, field } = receiver else { return false };
    static_class(receiver, env, functions, classes)
        .is_some_and(|class| class.fields.iter().any(|f| &f.name == field && is_byte_list(&f.ty)))
}

pub(crate) fn is_byte_list(ty: &Type) -> bool {
    let resolved = super::resolve_declared_type_alias(ty);
    matches!(resolved, Type::Array { element, .. } if matches!(element.as_ref(), Type::Simple(name) if name == "u8"))
}

/// Resolve a declared receiver class without consulting its current runtime
/// value. In particular, an untyped argument containing an object stays erased.
pub(crate) fn static_class(
    expr: &Expr,
    env: &Env,
    functions: &std::collections::HashMap<String, std::sync::Arc<super::FunctionDef>>,
    classes: &std::collections::HashMap<String, std::sync::Arc<super::ClassDef>>,
) -> Option<std::sync::Arc<super::ClassDef>> {
    let from_type = |ty: &Type| match ty {
        Type::Simple(name) => classes.get(name).cloned(),
        _ => None,
    };
    match expr {
        Expr::Identifier(name) => env.declared_binding_class(name).cloned(),
        Expr::StructInit { name, .. } => classes.get(name).cloned(),
        Expr::Cast { target_type, .. } => from_type(target_type),
        Expr::Call { callee, .. } => {
            let Expr::Identifier(name) = callee.as_ref() else {
                return None;
            };
            if env.is_local(name) {
                return None;
            }
            classes.get(name).cloned().or_else(|| {
                let function = super::interpreter_call::caller_bound_function(name, functions)?;
                from_type(function.return_type.as_ref()?)
            })
        }
        Expr::MethodCall { receiver, method, .. } => {
            let owner = static_class(receiver, env, functions, classes)?;
            from_type(method_result(&owner, method)?)
        }
        Expr::FieldAccess { receiver, field } => {
            let owner = static_class(receiver, env, functions, classes)?;
            from_type(&owner.fields.iter().find(|f| &f.name == field)?.ty)
        }
        _ => None,
    }
}

pub(crate) fn static_kind(
    expr: &Expr,
    env: &Env,
    functions: &std::collections::HashMap<String, std::sync::Arc<super::FunctionDef>>,
    classes: &std::collections::HashMap<String, std::sync::Arc<super::ClassDef>>,
) -> Option<NumericKind> {
    let named_call = |callee: &Expr| {
        let Expr::Identifier(name) = callee else { return None };
        if env.is_local(name) {
            return None;
        }
        super::interpreter_call::caller_bound_function(name, functions)
    };
    let declaration = |expr: &Expr| match expr {
        Expr::Call { callee, .. } => NumericKind::from_type(named_call(callee)?.return_type.as_ref()?),
        Expr::MethodCall { receiver, method, .. } => {
            let owner = static_class(receiver, env, functions, classes)?;
            NumericKind::from_type(method_result(&owner, method)?)
        }
        Expr::FieldAccess { receiver, field } => {
            let class = static_class(receiver, env, functions, classes)?;
            NumericKind::from_type(&class.fields.iter().find(|f| &f.name == field)?.ty)
        }
        _ => None,
    };
    static_kind_resolved(expr, &|name| env.numeric_kind(name), &declaration)
}

pub(crate) fn static_kind_resolved(
    expr: &Expr,
    lookup: &impl Fn(&str) -> Option<NumericKind>,
    declaration: &impl Fn(&Expr) -> Option<NumericKind>,
) -> Option<NumericKind> {
    match expr {
        Expr::Integer(_) => Some(NumericKind::INTEGER),
        Expr::Float(_) => Some(NumericKind::F64),
        Expr::TypedInteger(_, NumericSuffix::Unit(_)) | Expr::TypedFloat(_, NumericSuffix::Unit(_)) => None,
        Expr::TypedFloat(_, NumericSuffix::F32) => Some(NumericKind::F32),
        Expr::TypedFloat(_, _) => Some(NumericKind::F64),
        Expr::TypedInteger(_, _) => Some(NumericKind::INTEGER),
        Expr::Identifier(name) => lookup(name),
        Expr::Cast { target_type, .. } => NumericKind::from_type(target_type),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => static_kind_resolved(operand, lookup, declaration),
        Expr::Binary {
            left,
            right,
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
        } => static_kind_resolved(left, lookup, declaration)?.join(static_kind_resolved(right, lookup, declaration)?),
        Expr::Array(items) => {
            let mut joined: Option<NumericKind> = None;
            for item in items {
                // Literal elements need neither lexical lookup nor recursive
                // resolution. Other elements retain full source-type inference.
                let element = match item {
                    Expr::Integer(_) => NumericKind::INTEGER,
                    Expr::Float(_) => NumericKind::F64,
                    _ => static_kind_resolved(item, lookup, declaration)?,
                };
                joined = Some(match joined {
                    Some(prior) => prior.join(element)?,
                    None => element,
                });
            }
            joined?.array()
        }
        Expr::ArrayRepeat { value, .. } => static_kind_resolved(value, lookup, declaration)?.array(),
        Expr::Index { receiver, .. } => static_kind_resolved(receiver, lookup, declaration)?.element(),
        Expr::If {
            then_branch,
            else_branch: Some(other),
            ..
        } => {
            let left = static_kind_resolved(then_branch, lookup, declaration)?;
            let right = static_kind_resolved(other, lookup, declaration)?;
            if left == right { Some(left) } else { left.join(right) }
        }
        _ => declaration(expr),
    }
}

/// Compare an indexed float with a proven integer while retaining the original
/// syntax, including when an SSpec assertion has already evaluated its operands.
pub(crate) fn indexed_integer_equality(
    left: (&Expr, &Value),
    right: (&Expr, &Value),
    env: &Env,
    functions: &std::collections::HashMap<String, std::sync::Arc<super::FunctionDef>>,
    classes: &std::collections::HashMap<String, std::sync::Arc<super::ClassDef>>,
) -> Option<bool> {
    let (float, integer) = match (left.0, right.0) {
        (Expr::Index { .. }, _) if matches!(right.1, Value::Int(_) | Value::UInt { .. }) => (left, right),
        (_, Expr::Index { .. }) if matches!(left.1, Value::Int(_) | Value::UInt { .. }) => (right, left),
        _ => return None,
    };
    let equal = float_integer_eq(float.1, integer.1)?;
    if matches!(static_kind(float.0, env, functions, classes), Some(NumericKind::F32 | NumericKind::F64))
        && static_kind(integer.0, env, functions, classes) == Some(NumericKind::INTEGER)
    {
        Some(equal)
    } else {
        None
    }
}

/// Exclude infinities and fractions before comparing through i128, which can
/// represent every value in the signed and unsigned 64-bit integer domains.
pub(crate) fn float_integer_eq(float: &Value, integer: &Value) -> Option<bool> {
    let f = match float {
        Value::Float(f) => *f,
        Value::Float32(f) => f64::from(*f),
        _ => return None,
    };
    let n = match integer {
        Value::Int(i) => i128::from(*i),
        Value::UInt { value, .. } => i128::from(*value),
        _ => return None,
    };
    Some(f.is_finite() && f.fract() == 0.0 && f as i128 == n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn untyped_elements_mask_and_restore_enclosing_numeric_context() {
        use crate::interpreter::{current_expected_target_type, push_expected_target_type};
        let target = Type::Simple("f32".into());
        let _outer = push_expected_target_type(Some(target.clone()));
        {
            let _element = push_expected_target_type(None);
            let _nested = push_expected_target_type(None);
            assert!(current_expected_target_type().is_none());
        }
        assert_eq!(current_expected_target_type(), Some(target));
    }
    use std::collections::HashSet;

    #[test]
    fn floating_storage_checks_erased_values_before_they_are_written() {
        let unsigned = Value::UInt { value: 7, width: 16 };
        // Statically typed integers widen when allow_int_widen = true.
        assert_eq!(NumericKind::F32.checked_element(unsigned.clone(), true).unwrap(), Value::Float32(7.0));
        assert_eq!(NumericKind::F64.checked_element(Value::Int(-9), true).unwrap(), Value::Float(-9.0));
        // Erased `any` values (allow_int_widen = false) accept floats only; integers and other types fail.
        assert_eq!(NumericKind::F64.checked_element(Value::Float(2.5), false).unwrap(), Value::Float(2.5));
        assert_eq!(NumericKind::F32.checked_element(Value::Float(2.5), false).unwrap(), Value::Float32(2.5));
        for value in [Value::Int(-9), unsigned, Value::Nil, Value::Bool(true), Value::array(vec![])] {
            assert!(NumericKind::F64.checked_element(value, false).is_err());
        }
    }

    #[test]
    fn lookup_matches_exact_integer_without_rounding() {
        let exact = 1i64 << 53;
        let stored = Value::Float(exact as f64);
        assert_eq!(float_integer_eq(&stored, &Value::Int(exact)), Some(true));
        assert_eq!(float_integer_eq(&stored, &Value::Int(exact + 1)), Some(false));
        for f in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -1.25, 2.0_f64.powi(64)] {
            assert_eq!(
                float_integer_eq(
                    &Value::Float(f),
                    &Value::UInt {
                        value: u64::MAX,
                        width: 64
                    }
                ),
                Some(false)
            );
        }
        assert_eq!(float_integer_eq(&Value::Float(-0.0), &Value::Int(0)), Some(true));
    }

    #[test]
    fn lexical_marks_shadow_and_capture_without_specializing_erased_parameters() {
        let mut env = Env::new();
        let name = "xs";
        env.mark_local(name);
        env.set_declared_int_width(name, Some(NumericKind::F64.array().unwrap().mark()));
        assert_eq!(env.declared_int_width(name), None);
        env.enter_block_local(name);
        assert_eq!(env.numeric_kind(name), None);
        env.set_declared_int_width(name, Some(NumericKind::F32.array().unwrap().mark()));
        env.enter_block_local(name);
        env.mark_local(name);
        assert_eq!(env.numeric_kind(name), None);
        env.exit_block_local(name);
        let capture = env.project_preserving_bindings(&HashSet::from([name.to_owned()]));
        assert_eq!(capture.numeric_kind(name), NumericKind::F32.array());
        env.exit_block_local(name);
        assert_eq!(env.numeric_kind(name), NumericKind::F64.array());
    }

    #[test]
    fn block_marks_survive_a_third_declaration_and_restore_a_shadowed_name() {
        let mut env = Env::new();
        env.enter_block_local("x");
        env.set_declared_int_width("x", Some(NumericKind::F64.mark()));
        env.enter_block_local("x");
        env.set_declared_int_width("x", Some(NumericKind::INTEGER.mark()));
        assert_eq!(env.numeric_kind("x"), Some(NumericKind::INTEGER));
        env.enter_block_local("y");
        env.exit_block_local("x");
        assert!(env.is_local("y"));
        assert_eq!(env.numeric_kind("x"), Some(NumericKind::F64));
        env.exit_block_local("y");
        env.exit_block_local("x");
        assert!(!env.is_local("x"));
    }

    #[test]
    fn cyclic_wrapper_type_aliases_do_not_stack_overflow() {
        use simple_parser::ast::Type;
        crate::interpreter::clear_interpreter_state();
        crate::interpreter::record_declared_type_alias(
            "CyclicArr",
            &Type::Array {
                element: Box::new(Type::Simple("CyclicArr".into())),
                size: None,
            },
        );
        crate::interpreter::record_declared_type_alias(
            "CyclicOpt",
            &Type::Optional(Box::new(Type::Simple("CyclicOpt".into()))),
        );
        crate::interpreter::record_declared_type_alias(
            "CyclicGenOpt",
            &Type::Generic {
                name: "Option".into(),
                args: vec![Type::Simple("CyclicGenOpt".into())],
            },
        );
        crate::interpreter::record_declared_type_alias(
            "ByteSliceAlias",
            &Type::Array {
                element: Box::new(Type::Simple("u8".into())),
                size: None,
            },
        );

        assert!(!crate::interpreter::has_coercible_slot_type(&Type::Simple("CyclicArr".into())));
        assert!(!crate::interpreter::has_coercible_slot_type(&Type::Simple("CyclicOpt".into())));
        assert!(!crate::interpreter::has_coercible_slot_type(&Type::Simple("CyclicGenOpt".into())));
        assert_eq!(NumericKind::from_type(&Type::Simple("CyclicArr".into())), None);

        let opt_bytes = Type::Generic {
            name: "Option".into(),
            args: vec![Type::Simple("ByteSliceAlias".into())],
        };
        assert!(crate::interpreter::has_coercible_slot_type(&opt_bytes));
        crate::interpreter::clear_interpreter_state();
    }
}
