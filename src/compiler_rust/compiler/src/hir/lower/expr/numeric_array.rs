//! Exact integer needles for comparisons against statically typed float elements.
use simple_parser::ast::Mutability;

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult, LOWERING_TYPE_ERROR_TAG};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::*;

pub(super) fn integer_width(ty: TypeId) -> Option<(u32, bool)> {
    Some(match ty {
        TypeId::I8 => (8, true),
        TypeId::U8 => (8, false),
        TypeId::I16 => (16, true),
        TypeId::U16 => (16, false),
        TypeId::I32 => (32, true),
        TypeId::U32 => (32, false),
        TypeId::I64 => (64, true),
        TypeId::U64 => (64, false),
        _ => return None,
    })
}

/// Pick an element type using only static information. A mixed float/erased
/// array uses the tagged representation regardless of element order.
pub(super) fn inferred_element(first: TypeId, rest: impl Iterator<Item = TypeId>) -> TypeId {
    if integer_width(first).is_none() && !matches!(first, TypeId::ANY | TypeId::F32 | TypeId::F64) {
        return first;
    }
    let mut float = None;
    let mut erased = false;
    let mut numeric = true;
    for ty in std::iter::once(first).chain(rest) {
        match ty {
            TypeId::F64 => float = Some(TypeId::F64),
            TypeId::F32 => {
                float.get_or_insert(TypeId::F32);
            }
            TypeId::ANY | TypeId::VOID => {
                erased = true;
                numeric = false;
            }
            _ if integer_width(ty).is_some() => {}
            _ => numeric = false,
        }
    }
    match float {
        Some(_) if erased => TypeId::ANY,
        Some(ty) if numeric => ty,
        _ => first,
    }
}

fn literal_integer(value: &HirExpr) -> Option<i128> {
    let (_, signed) = integer_width(value.ty)?;
    match &value.kind {
        HirExprKind::Integer(word) => Some(if signed { *word as i128 } else { (*word as u64) as i128 }),
        HirExprKind::Unary {
            op: UnaryOp::Neg,
            operand,
        } => literal_integer(operand)?.checked_neg(),
        _ => None,
    }
}

fn float_literal(integer: i128, target: TypeId) -> f64 {
    if target == TypeId::F32 {
        (integer as f32) as f64
    } else {
        integer as f64
    }
}

pub(super) fn convert_element(value: HirExpr, target: TypeId) -> HirExpr {
    if !matches!(target, TypeId::F32 | TypeId::F64) {
        return value;
    }
    if value.ty == TypeId::ANY {
        let bits = if target == TypeId::F32 { 32 } else { 64 };
        let input = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_float_array_numeric_input".into(),
                args: vec![
                    value,
                    HirExpr {
                        kind: HirExprKind::Integer(bits),
                        ty: TypeId::I64,
                    },
                ],
            },
            ty: TypeId::F64,
        };
        return if target == TypeId::F32 {
            cast(input, target)
        } else {
            input
        };
    }
    if let Some(n) = literal_integer(&value) {
        let rounded = float_literal(n, target);
        return HirExpr {
            kind: HirExprKind::Float(rounded),
            ty: target,
        };
    }
    if value.ty != target {
        if let HirExprKind::Float(f) = value.kind {
            let rounded = if target == TypeId::F32 { (f as f32) as f64 } else { f };
            return HirExpr {
                kind: HirExprKind::Float(rounded),
                ty: target,
            };
        }
    }
    if integer_width(value.ty).is_some() || (matches!(value.ty, TypeId::F32 | TypeId::F64) && value.ty != target) {
        cast(value, target)
    } else {
        value
    }
}

/// The value `convert_element` wrapped in `rt_float_array_numeric_input`
/// (an `any` element converted into a floating slot), or `expr` itself. The
/// wrapper's F64 type is a representation, not proof of the element's type.
pub(in crate::hir::lower) fn unconverted_any_input(expr: &HirExpr) -> &HirExpr {
    let inner = match &expr.kind {
        HirExprKind::Cast { expr: inner, .. } => inner.as_ref(),
        _ => expr,
    };
    match &inner.kind {
        HirExprKind::BuiltinCall { name, args } if name == "rt_float_array_numeric_input" && !args.is_empty() => &args[0],
        _ => expr,
    }
}

fn cast(expr: HirExpr, target: TypeId) -> HirExpr {
    HirExpr {
        kind: HirExprKind::Cast {
            expr: Box::new(expr),
            target,
        },
        ty: target,
    }
}

fn predicate(op: BinOp, left: HirExpr, right: HirExpr) -> HirExpr {
    HirExpr {
        kind: HirExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        ty: TypeId::BOOL,
    }
}

fn bind(value: HirExpr, local_idx: usize, body: HirExpr) -> HirExpr {
    HirExpr {
        ty: body.ty,
        kind: HirExprKind::LetIn {
            local_idx,
            value: Box::new(value),
            body: Box::new(body),
        },
    }
}

/// Return the floating needle, or NaN when no element of this precision
/// could equal the integer. Preserve the single evaluation of the argument.
pub(super) fn float_lookup_needle(value: HirExpr, target: TypeId, ctx: &mut FunctionContext) -> HirExpr {
    let Some((width, signed)) = integer_width(value.ty) else {
        return value;
    };
    let precision = match target {
        TypeId::F32 => 24,
        TypeId::F64 => 53,
        _ => return value,
    };
    let literal = |x| HirExpr {
        kind: HirExprKind::Float(x),
        ty: target,
    };
    if let Some(n) = literal_integer(&value) {
        let widened = float_literal(n, target);
        return literal(if widened as i128 == n { widened } else { f64::NAN });
    }
    if width - u32::from(signed) <= precision {
        return cast(value, target);
    }

    let integer_idx = ctx.add_local("$lookup_int".into(), value.ty, Mutability::Immutable);
    let integer = HirExpr {
        kind: HirExprKind::Local(integer_idx),
        ty: value.ty,
    };
    let float_idx = ctx.add_local("$lookup_float".into(), target, Mutability::Immutable);
    let float = HirExpr {
        kind: HirExprKind::Local(float_idx),
        ty: target,
    };
    // A rounded maximum can become exactly 2^(width - signed). It is out
    // of range even though a saturating float-to-int cast gives MAX back.
    let upper = literal(2.0_f64.powi((width - u32::from(signed)) as i32));
    let in_range = predicate(BinOp::Lt, float.clone(), upper);
    let roundtrips = predicate(BinOp::Eq, cast(float.clone(), value.ty), integer.clone());
    let select = HirExpr {
        kind: HirExprKind::If {
            condition: Box::new(predicate(BinOp::And, in_range, roundtrips)),
            then_branch: Box::new(float),
            else_branch: Some(Box::new(literal(f64::NAN))),
        },
        ty: target,
    };
    bind(value, integer_idx, bind(cast(integer, target), float_idx, select))
}

impl Lowerer {
    pub(in crate::hir::lower) fn indexed_float_element(&self, expr: &HirExpr) -> Option<TypeId> {
        let HirExprKind::Index { receiver, .. } = &expr.kind else {
            return None;
        };
        let Some(HirType::Array { element, .. }) = self.module.types.get(receiver.ty) else {
            return None;
        };
        matches!(*element, TypeId::F32 | TypeId::F64).then_some(*element)
    }

    pub(super) fn float_array_input(
        &mut self,
        value: HirExpr,
        target: TypeId,
        ctx: &FunctionContext,
    ) -> LowerResult<HirExpr> {
        if value.ty == TypeId::ANY {
            self.reject_uninferred(&value, "a floating array element", ctx)?;
        } else if integer_width(value.ty).is_none() && !matches!(value.ty, TypeId::F32 | TypeId::F64) {
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} array element of type `{}` cannot initialize `{}`",
                self.signature_type_name(value.ty),
                self.signature_type_name(target)
            )));
        }
        Ok(convert_element(value, target))
    }

    pub(in crate::hir::lower) fn coerce_numeric_for_float_slot(
        &self,
        expr: HirExpr,
        slot_ty: TypeId,
    ) -> HirExpr {
        // An un-unwrapped array accessor (`bytes.pop()`, `xs.first()`, `xs.last()`)
        // must not be wrapped in a `Cast` before `reject_accessor_argument` /
        // `optional_slot_value` / `narrowed_value_for_slot` inspect it: casting
        // raw `bytes.pop()` turns an absent tagged-NIL word (`3`) into `3.0` and
        // hides the `MethodCall` from the Decision 21 amendment 1 check.
        if self.is_slot_yielding_array_accessor(&expr) {
            return expr;
        }
        if matches!(slot_ty, TypeId::F32 | TypeId::F64) {
            if integer_width(expr.ty).is_some()
                || (matches!(expr.ty, TypeId::F32 | TypeId::F64) && expr.ty != slot_ty)
            {
                return convert_element(expr, slot_ty);
            }
            return expr;
        }
        let opt_inner = self
            .option_payload(slot_ty)
            .or_else(|| self.optional_enum_payload_inner(slot_ty));
        if let Some(inner @ (TypeId::F32 | TypeId::F64)) = opt_inner {
            if let HirExprKind::Call { func, mut args } = expr.kind {
                if args.len() == 1
                    && matches!(
                        &func.kind,
                        HirExprKind::Global(name)
                            if matches!(name.as_str(), "Some" | "Option::Some" | "Option.Some" | "Option_dot_Some")
                    )
                {
                    let arg = args.remove(0);
                    let converted = self.coerce_numeric_for_float_slot(arg, inner);
                    return HirExpr {
                        kind: HirExprKind::Call {
                            func,
                            args: vec![converted],
                        },
                        ty: expr.ty,
                    };
                }
                return HirExpr {
                    kind: HirExprKind::Call { func, args },
                    ty: expr.ty,
                };
            }
            if integer_width(expr.ty).is_some()
                || (matches!(expr.ty, TypeId::F32 | TypeId::F64) && expr.ty != inner)
            {
                return convert_element(expr, inner);
            }
        }
        expr
    }

    pub(in crate::hir::lower) fn coerce_array_store(
        &mut self,
        target: &HirExpr,
        value: HirExpr,
        ctx: &FunctionContext,
    ) -> LowerResult<HirExpr> {
        if let Some(ty) = self.indexed_float_element(target) {
            return self.float_array_input(value, ty, ctx);
        }
        if let HirExprKind::Index { receiver, .. } = &target.kind {
            if let Some(HirType::Array { element, .. }) = self.module.types.get(receiver.ty).cloned() {
                if let Some(inner) = self.flat_optional_array_inner(element) {
                    return Ok(self.flatten_optional_array_element(value, inner));
                }
            }
        }
        Ok(value)
    }
}
