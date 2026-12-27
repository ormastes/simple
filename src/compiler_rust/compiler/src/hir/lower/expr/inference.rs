use simple_parser::{self as ast, Expr};

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::*;

impl Lowerer {
    pub(in crate::hir::lower) fn infer_type(&mut self, expr: &Expr, ctx: &FunctionContext) -> LowerResult<TypeId> {
        match expr {
            Expr::Integer(_) => Ok(TypeId::I64),
            Expr::Float(_) => Ok(TypeId::F64),
            Expr::String(_) => Ok(TypeId::STRING),
            Expr::FString { .. } => Ok(TypeId::STRING),
            Expr::Bool(_) => Ok(TypeId::BOOL),
            Expr::Nil => Ok(TypeId::NIL),
            // FR-COMPILER-012: TypedInteger / TypedFloat / TypedString inference
            // Without these arms, `0u32`-style literals fall through to the
            // catch-all and emit "Cannot infer type: TypedInteger(0, U32)".
            Expr::TypedInteger(_, suffix) => {
                use simple_parser::NumericSuffix;
                Ok(match suffix {
                    NumericSuffix::I8 => TypeId::I8,
                    NumericSuffix::I16 => TypeId::I16,
                    NumericSuffix::I32 => TypeId::I32,
                    NumericSuffix::I64 => TypeId::I64,
                    NumericSuffix::U8 => TypeId::U8,
                    NumericSuffix::U16 => TypeId::U16,
                    NumericSuffix::U32 => TypeId::U32,
                    NumericSuffix::U64 => TypeId::U64,
                    NumericSuffix::F32 | NumericSuffix::F64 | NumericSuffix::Unit(_) => TypeId::I64,
                })
            }
            Expr::TypedFloat(_, suffix) => {
                use simple_parser::NumericSuffix;
                Ok(match suffix {
                    NumericSuffix::F32 => TypeId::F32,
                    NumericSuffix::F64 => TypeId::F64,
                    _ => TypeId::F64,
                })
            }
            Expr::TypedString(_, suffix) if suffix == "path" => {
                self.module.types.lookup("Path").ok_or_else(|| LowerError::UnknownType {
                    type_name: "Path".to_string(),
                    available_types: self.module.types.all_type_names(),
                })
            }
            Expr::TypedString(_, _) => Ok(TypeId::STRING),
            // FR-COMPILER-012: ArrayRepeat inference — `[value; count]`
            Expr::ArrayRepeat { value, .. } => {
                let elem_ty = self.infer_type(value, ctx)?;
                Ok(self.module.types.register(HirType::Array {
                    element: elem_ty,
                    size: None,
                }))
            }
            Expr::GenericInst { expr, .. } => self.infer_type(expr, ctx),
            Expr::Identifier(name) => {
                if let Some(idx) = ctx.lookup(name) {
                    Ok(ctx.locals[idx].ty)
                } else if let Some(ty) = self.named_callable_value_type(name) {
                    Ok(ty)
                } else if let Some(ty) = self.flatten_aware_global_type(name) {
                    Ok(ty)
                } else if self.active_fn_generic_params.iter().any(|p| p == name) {
                    Ok(TypeId::ANY)
                } else if self.lenient_types {
                    Ok(TypeId::ANY)
                } else {
                    Err(LowerError::UnknownVariable(name.clone()))
                }
            }
            Expr::Binary { op, left, .. } => match op {
                ast::BinOp::Eq
                | ast::BinOp::NotEq
                | ast::BinOp::Lt
                | ast::BinOp::Gt
                | ast::BinOp::LtEq
                | ast::BinOp::GtEq => {
                    // For SIMD vectors, comparison returns a SIMD bool vector
                    let left_ty = self.infer_type(left, ctx)?;
                    if let Some(HirType::Simd { lanes, .. }) = self.module.types.get(left_ty) {
                        let lanes = *lanes;
                        Ok(self.module.types.register(HirType::Simd {
                            lanes,
                            element: TypeId::BOOL,
                        }))
                    } else {
                        Ok(TypeId::BOOL)
                    }
                }
                ast::BinOp::And | ast::BinOp::Or => Ok(TypeId::BOOL),
                _ => self.infer_type(left, ctx),
            },
            Expr::Unary { op, operand } => match op {
                ast::UnaryOp::Not => Ok(TypeId::BOOL),
                _ => self.infer_type(operand, ctx),
            },
            Expr::Call { callee, args } => {
                let base_callee = match callee.as_ref() {
                    Expr::GenericInst { expr, .. } => expr.as_ref(),
                    other => other,
                };
                let callee_ty = self.infer_type(base_callee, ctx)?;
                let ret = self.call_return_type(base_callee, callee_ty);
                Ok(self.refine_generic_identity_return(callee, None, args, ret, ctx))
            }
            Expr::If { then_branch, .. } => {
                // Type of if-expression is the type of the then branch
                self.infer_type(then_branch, ctx)
            }
            Expr::Tuple(exprs) => {
                // Infer tuple type from elements
                if exprs.is_empty() {
                    Ok(TypeId::VOID)
                } else {
                    // Recursively infer element types
                    let mut types = Vec::new();
                    for e in exprs {
                        types.push(self.infer_type(e, ctx)?);
                    }
                    Ok(self.module.types.register(HirType::Tuple(types)))
                }
            }
            Expr::LabeledTuple(fields) => {
                if fields.is_empty() {
                    Ok(TypeId::VOID)
                } else {
                    let mut hir_fields = Vec::new();
                    for field in fields {
                        hir_fields.push((field.label.clone(), self.infer_type(&field.value, ctx)?));
                    }
                    Ok(self.module.types.register(HirType::LabeledTuple(hir_fields)))
                }
            }
            Expr::Array(exprs) => {
                if let Some(first) = exprs.first() {
                    let first_ty = self.infer_type(first, ctx)?;
                    let elem_ty = super::numeric_array::inferred_element(
                        first_ty,
                        exprs[1..].iter().map(|element| self.infer_type(element, ctx).unwrap_or(TypeId::ANY)),
                    );
                    Ok(self.module.types.register(HirType::Array {
                        element: elem_ty,
                        size: Some(exprs.len()),
                    }))
                } else {
                    Ok(TypeId::VOID)
                }
            }
            Expr::VecLiteral(exprs) => {
                if let Some(first) = exprs.first() {
                    // Infer SIMD vector type from first element
                    let elem_ty = self.infer_type(first, ctx)?;
                    Ok(self.module.types.register(HirType::Simd {
                        lanes: exprs.len() as u32,
                        element: elem_ty,
                    }))
                } else {
                    Ok(TypeId::VOID)
                }
            }
            Expr::Index { receiver, .. } => {
                // Infer element type from array type
                let arr_ty = self.infer_type(receiver, ctx)?;
                self.get_index_element_type(arr_ty)
            }
            Expr::ForceUnwrap(inner) | Expr::Try(inner) => {
                let subject_ty = self.infer_type(inner, ctx)?;
                if let Some(payload_ty) = self.result_like_payload_type(subject_ty) {
                    Ok(payload_ty)
                } else if let Some(HirType::Pointer { inner: pointee, .. }) = self.module.types.get(subject_ty) {
                    let pointee = *pointee;
                    if pointee == TypeId::STRING {
                        Ok(TypeId::STRING)
                    } else if matches!(
                        self.module.types.get(pointee),
                        Some(HirType::Struct { .. })
                            | Some(HirType::Enum { .. })
                            | Some(HirType::Array { .. })
                            | Some(HirType::Dict { .. })
                            | Some(HirType::Tuple(_))
                            | Some(HirType::LabeledTuple(_))
                            | Some(HirType::String)
                    ) {
                        Ok(pointee)
                    } else {
                        Ok(TypeId::ANY)
                    }
                } else {
                    Ok(subject_ty)
                }
            }
            Expr::FieldAccess { receiver, field } => {
                // Handle thread_group.id and thread_group.size
                if let Expr::Identifier(recv_name) = receiver.as_ref() {
                    if recv_name == "thread_group" {
                        match field.as_str() {
                            "id" | "size" => return Ok(TypeId::I64),
                            _ => {}
                        }
                    }
                    // Enum short-circuit: if receiver is a bare identifier naming
                    // an enum type, return the enum type id for variant access.
                    // Mirrors access.rs:62-96 so cross-module EnumName.Variant
                    // expressions inside collection literals don't blow up here.
                    if let Some(type_id) = self.module.types.lookup(recv_name) {
                        if matches!(self.module.types.get(type_id), Some(HirType::Enum { .. })) {
                            return Ok(type_id);
                        }
                        if let Some(canonical_member) = self.resolve_static_member_name(recv_name, field) {
                            if let Some(ret_ty) = self.static_member_return_type(recv_name, &canonical_member) {
                                return Ok(ret_ty);
                            }
                        }
                    }
                }
                // Infer field type from struct type, with the same fallback
                // access.rs:140 uses for struct field accesses: a missing field
                // becomes TypeId::ANY (dynamic dispatch downstream) instead of
                // a hard error. Required after cf800979c6 emptied the global
                // struct field registry — without this fallback any cross-module
                // field/variant lookup that doesn't resolve in the local module
                // crashes the build.
                let struct_ty = self.infer_type(receiver, ctx)?;
                match self.get_field_info(struct_ty, field) {
                    Ok((_idx, field_ty)) => Ok(field_ty),
                    Err(LowerError::CannotInferFieldType { .. }) => Ok(TypeId::ANY),
                    Err(e) => Err(e),
                }
            }
            Expr::MethodCall { receiver, method, args, .. } => {
                // Handle SIMD intrinsics: this.index(), this.thread_index(), this.group_index()
                // and thread_group.barrier(), gpu.* functions
                let receiver_base = match receiver.as_ref() {
                    Expr::GenericInst { expr, .. } => expr.as_ref(),
                    other => other,
                };
                if method == "default" {
                    if let Expr::ArrayRepeat { value, .. } = receiver_base {
                        let elem_ty = self.infer_type(value, ctx)?;
                        return Ok(self.module.types.register(HirType::Array {
                            element: elem_ty,
                            size: None,
                        }));
                    }
                }
                if let Expr::Identifier(recv_name) = receiver_base {
                    if ctx.lookup(recv_name).is_none() {
                        if self.active_fn_generic_params.iter().any(|p| p == recv_name) {
                            return Ok(TypeId::ANY);
                        }
                        if method == "default" {
                            if let Some(prim) = Self::primitive_default_hir_expr(recv_name) {
                                return Ok(prim.ty);
                            }
                        }
                    }
                    if recv_name == "this" {
                        match method.as_str() {
                            "index" | "thread_index" | "group_index" => return Ok(TypeId::I64),
                            _ => {}
                        }
                    } else if recv_name == "thread_group" {
                        if method.as_str() == "barrier" {
                            return Ok(TypeId::VOID);
                        }
                    } else if recv_name == "gpu" {
                        // gpu.* intrinsic functions
                        match method.as_str() {
                            // Size/index queries return i64
                            "global_id" | "local_id" | "group_id" | "global_size" | "local_size" | "num_groups" => {
                                return Ok(TypeId::I64);
                            }
                            // Synchronization returns void
                            "barrier" | "mem_fence" => return Ok(TypeId::VOID),
                            // Atomic operations return old value (i64)
                            "atomic_add"
                            | "atomic_sub"
                            | "atomic_min"
                            | "atomic_max"
                            | "atomic_and"
                            | "atomic_or"
                            | "atomic_xor"
                            | "atomic_exchange"
                            | "atomic_compare_exchange" => return Ok(TypeId::I64),
                            _ => {}
                        }
                    } else if self.is_simd_static_type_name(recv_name) {
                        // SIMD type static methods: f32x4.load(), f32x8.gather()
                        match method.as_str() {
                            "load" | "gather" | "load_masked" => {
                                let simd_ty = self
                                    .resolve_simd_static_type(recv_name)
                                    .ok_or_else(|| LowerError::CannotInferTypeFor(recv_name.clone()))?;
                                return Ok(simd_ty);
                            }
                            _ => {}
                        }
                    }
                }
                // Check for SIMD vector reduction methods
                let recv_ty = self.infer_type(receiver, ctx)?;
                if let Some(HirType::Simd { element, .. }) = self.module.types.get(recv_ty) {
                    let element = *element;
                    match method.as_str() {
                        // Arithmetic reductions return element type
                        "sum" | "product" | "min" | "max" => return Ok(element),
                        // Boolean reductions return bool
                        "all" | "any" => return Ok(TypeId::BOOL),
                        _ => {}
                    }
                }
                if let Some(HirType::Array { element, size }) = self.module.types.get(recv_ty) {
                    let (element, size) = (*element, *size);
                    match method.as_str() {
                        "concat" if args.len() == 1 => {
                            return Ok(if size.is_none() {
                                recv_ty
                            } else {
                                self.module.types.register(HirType::Array { element, size: None })
                            });
                        }
                        "sum" if args.is_empty() => {
                            return Ok(if matches!(element, TypeId::F32 | TypeId::F64) {
                                TypeId::F64
                            } else {
                                TypeId::I64
                            });
                        }
                        _ => {}
                    }
                }
                let method_ty = self.method_return_type_marking_guess(recv_ty, method);
                if method_ty != TypeId::ANY {
                    return Ok(method_ty);
                }
                if let Some(ufcs_ret) = self.ufcs_free_fn_return_type(recv_ty, method, args.len()) {
                    return Ok(ufcs_ret);
                }
                // Cannot infer type for other method calls
                if self.lenient_types {
                    Ok(TypeId::ANY)
                } else {
                    let context = self
                        .current_function_name
                        .as_ref()
                        .map(|name| format!("{:?} while lowering {}", expr, name))
                        .unwrap_or_else(|| format!("{:?}", expr));
                    Err(LowerError::CannotInferTypeFor(context))
                }
            }
            // Cannot infer type for complex expressions - require annotation
            _ => {
                if self.lenient_types {
                    Ok(TypeId::ANY)
                } else {
                    let context = self
                        .current_function_name
                        .as_ref()
                        .map(|name| format!("{:?} while lowering {}", expr, name))
                        .unwrap_or_else(|| format!("{:?}", expr));
                    Err(LowerError::CannotInferTypeFor(context))
                }
            }
        }
    }
}
