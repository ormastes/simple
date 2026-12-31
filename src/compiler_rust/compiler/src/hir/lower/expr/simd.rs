//! SIMD and GPU intrinsic expression lowering
//!
//! This module contains expression lowering logic for:
//! - GPU intrinsics (global_id, local_id, barriers, atomics)
//! - SIMD vector operations (reductions, element-wise, memory ops)
//! - SIMD static and instance methods

use simple_parser::{self as ast, Expr};

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::*;

impl Lowerer {
    fn static_enum_payload_type(&self, ty: TypeId) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .find_map(|(_, payload)| payload.as_ref().and_then(|fields| fields.first()).copied()),
            Some(HirType::Pointer { inner, .. }) => self.static_enum_payload_type(*inner),
            _ => None,
        }
    }

    pub(super) fn parse_simd_type_name(&self, type_name: &str) -> Option<(TypeId, u32)> {
        let (element, lane_suffix) = if let Some(rest) = type_name.strip_prefix("f32x") {
            (TypeId::F32, rest)
        } else if let Some(rest) = type_name.strip_prefix("f64x") {
            (TypeId::F64, rest)
        } else if let Some(rest) = type_name.strip_prefix("i32x") {
            (TypeId::I32, rest)
        } else if let Some(rest) = type_name.strip_prefix("i64x") {
            (TypeId::I64, rest)
        } else {
            return None;
        };

        let lanes = lane_suffix.parse::<u32>().ok()?;
        if lanes == 0 {
            return None;
        }

        Some((element, lanes))
    }

    pub(super) fn is_simd_static_type_name(&self, type_name: &str) -> bool {
        self.parse_simd_type_name(type_name).is_some()
            || self
                .resolve_type_alias(type_name)
                .is_some_and(|target_name| self.parse_simd_type_name(target_name).is_some())
            || self
                .module
                .types
                .lookup(type_name)
                .is_some_and(|type_id| matches!(self.module.types.get(type_id), Some(HirType::Simd { .. })))
    }

    pub(super) fn resolve_simd_static_type(&mut self, type_name: &str) -> Option<TypeId> {
        if let Some((element, lanes)) = self.parse_simd_type_name(type_name) {
            return Some(self.module.types.register(HirType::Simd { lanes, element }));
        }

        if let Some(target_name) = self.resolve_type_alias(type_name).map(str::to_string) {
            if let Some((element, lanes)) = self.parse_simd_type_name(&target_name) {
                return Some(self.module.types.register(HirType::Simd { lanes, element }));
            }
        }

        self.module
            .types
            .lookup(type_name)
            .filter(|type_id| matches!(self.module.types.get(*type_id), Some(HirType::Simd { .. })))
    }

    /// Register a SIMD type from its string name (f32x4, i32x4, etc.)
    pub(super) fn register_simd_type(&mut self, type_name: &str) -> TypeId {
        self.resolve_simd_static_type(type_name)
            .unwrap_or_else(|| panic!("unsupported SIMD type name: {type_name}"))
    }

    pub(super) fn lower_gpu_method(
        &mut self,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        match method {
            // Dimension query intrinsics
            "global_id" | "local_id" | "group_id" | "global_size" | "local_size" | "num_groups" => {
                let intrinsic = match method {
                    "global_id" => GpuIntrinsicKind::GlobalId,
                    "local_id" => GpuIntrinsicKind::LocalId,
                    "group_id" => GpuIntrinsicKind::GroupId,
                    "global_size" => GpuIntrinsicKind::GlobalSize,
                    "local_size" => GpuIntrinsicKind::LocalSize,
                    "num_groups" => GpuIntrinsicKind::NumGroups,
                    _ => unreachable!(),
                };
                let dim_arg = self.lower_gpu_dim_arg(args, ctx)?;
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic,
                        args: dim_arg,
                    },
                    ty: TypeId::I64,
                }))
            }
            // Synchronization intrinsics
            "barrier" => {
                if !args.is_empty() {
                    return Err(LowerError::Unsupported("gpu.barrier() takes no arguments".to_string()));
                }
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::Barrier,
                        args: vec![],
                    },
                    ty: TypeId::VOID,
                }))
            }
            "mem_fence" => {
                if !args.is_empty() {
                    return Err(LowerError::Unsupported(
                        "gpu.mem_fence() takes no arguments".to_string(),
                    ));
                }
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::MemFence,
                        args: vec![],
                    },
                    ty: TypeId::VOID,
                }))
            }
            // Atomic operations
            "atomic_add" | "atomic_sub" | "atomic_min" | "atomic_max" | "atomic_and" | "atomic_or" | "atomic_xor"
            | "atomic_exchange" => self.lower_gpu_atomic_binary(method, args, ctx).map(Some),
            "atomic_compare_exchange" => self.lower_gpu_atomic_cas(args, ctx).map(Some),
            _ => Ok(None),
        }
    }

    pub(super) fn lower_gpu_atomic_binary(
        &mut self,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        if args.len() != 2 {
            return Err(LowerError::Unsupported(format!(
                "gpu.{}(ptr, val) requires exactly 2 arguments",
                method
            )));
        }
        let ptr_hir = self.lower_expr(&args[0].value, ctx)?;
        let val_hir = self.lower_expr(&args[1].value, ctx)?;
        let intrinsic = match method {
            "atomic_add" => GpuIntrinsicKind::GpuAtomicAdd,
            "atomic_sub" => GpuIntrinsicKind::GpuAtomicSub,
            "atomic_min" => GpuIntrinsicKind::GpuAtomicMin,
            "atomic_max" => GpuIntrinsicKind::GpuAtomicMax,
            "atomic_and" => GpuIntrinsicKind::GpuAtomicAnd,
            "atomic_or" => GpuIntrinsicKind::GpuAtomicOr,
            "atomic_xor" => GpuIntrinsicKind::GpuAtomicXor,
            "atomic_exchange" => GpuIntrinsicKind::GpuAtomicExchange,
            _ => unreachable!(),
        };
        Ok(HirExpr {
            kind: HirExprKind::GpuIntrinsic {
                intrinsic,
                args: vec![ptr_hir, val_hir],
            },
            ty: TypeId::I64,
        })
    }

    pub(super) fn lower_gpu_atomic_cas(
        &mut self,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        if args.len() != 3 {
            return Err(LowerError::Unsupported(
                "gpu.atomic_compare_exchange(ptr, expected, desired) requires exactly 3 arguments".to_string(),
            ));
        }
        let ptr_hir = self.lower_expr(&args[0].value, ctx)?;
        let expected_hir = self.lower_expr(&args[1].value, ctx)?;
        let desired_hir = self.lower_expr(&args[2].value, ctx)?;
        Ok(HirExpr {
            kind: HirExprKind::GpuIntrinsic {
                intrinsic: GpuIntrinsicKind::GpuAtomicCompareExchange,
                args: vec![ptr_hir, expected_hir, desired_hir],
            },
            ty: TypeId::I64,
        })
    }

    /// Handle f32x4.load(), f32x4.gather(), etc.
    pub(super) fn lower_simd_static_method(
        &mut self,
        type_name: &str,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        let Some(simd_ty) = self.resolve_simd_static_type(type_name) else {
            return Ok(None);
        };
        let Some(HirType::Simd { lanes, .. }) = self.module.types.get(simd_ty) else {
            return Ok(None);
        };
        let lanes = *lanes;

        match method {
            "load" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(format!(
                        "{}.load(array, offset) requires exactly 2 arguments",
                        type_name
                    )));
                }
                let array_hir = self.lower_expr(&args[0].value, ctx)?;
                let offset_hir = self.lower_expr(&args[1].value, ctx)?;
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdLoad,
                        args: vec![array_hir, offset_hir],
                    },
                    ty: simd_ty,
                }))
            }
            "gather" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(format!(
                        "{}.gather(array, indices) requires exactly 2 arguments",
                        type_name
                    )));
                }
                let array_hir = self.lower_expr(&args[0].value, ctx)?;
                let indices_hir = self.lower_expr(&args[1].value, ctx)?;
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdGather,
                        args: vec![array_hir, indices_hir],
                    },
                    ty: simd_ty,
                }))
            }
            "load_masked" => {
                if args.len() != 4 {
                    return Err(LowerError::Unsupported(format!(
                        "{}.load_masked(array, offset, mask, default) requires exactly 4 arguments",
                        type_name
                    )));
                }
                let array_hir = self.lower_expr(&args[0].value, ctx)?;
                let offset_hir = self.lower_expr(&args[1].value, ctx)?;
                let mask_hir = self.lower_expr(&args[2].value, ctx)?;
                let default_hir = self.lower_expr(&args[3].value, ctx)?;
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdMaskedLoad,
                        args: vec![array_hir, offset_hir, mask_hir, default_hir],
                    },
                    ty: simd_ty,
                }))
            }
            _ => Ok(None),
        }
    }

    /// Handle static method calls like ClassName.method()
    pub(super) fn lower_static_method_call(
        &mut self,
        class_name: &str,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        if let Some(result) = self.lower_simd_static_method(class_name, method, args, ctx)? {
            return Ok(result);
        }

        // C8-DEEP fix: resolve import aliases (`use Real as Alias`) for the
        // static-call callee, exactly as type-annotation resolution already
        // does (`type_resolver.rs` `resolve_type_alias`). Without this,
        // `Alias.staticfn(...)` built its qualified name from the raw `Alias`
        // token and bound to a same-printed-name GLOBAL type instead of the
        // alias target — so `Fat32Core.new()` under
        // `use {SharedFat32Driver as Fat32Core}` constructed a real Fat32Core
        // while the `: Fat32Core` annotation + `.mount()` used SharedFat32Driver,
        // yielding a type-confused box and the SimpleOS boot fault storm.
        let aliased_class_name = self.resolve_type_alias(class_name).map(str::to_string);
        let class_name: &str = aliased_class_name.as_deref().unwrap_or(class_name);
        // Same-named flattened struct/class: the current owner's declaration.
        let scoped_class_name = self.module.types.scoped_name(class_name).to_string();
        let class_name: &str = scoped_class_name.as_str();

        let class_ty = self
            .module
            .types
            .lookup(class_name)
            .or_else(|| self.globals.get(class_name).copied());

        if let Some(type_id) = class_ty {
            if matches!(self.module.types.get(type_id), Some(HirType::Bitfield { .. })) && method == "new" {
                return self.lower_bitfield_constructor(type_id, args, ctx);
            }
        }

        if method == "unwrap" && args.len() == 1 {
            if let Some(type_id) = class_ty {
                if let Some(payload_ty) = self.static_enum_payload_type(type_id) {
                    let receiver_hir = self.lower_expr(&args[0].value, ctx)?;
                    return Ok(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_enum_payload".to_string(),
                            args: vec![receiver_hir],
                        },
                        ty: payload_ty,
                    });
                }
            }
        }

        let qualified_name = format!("{}.{}", class_name, method);

        let bare_owner = class_name.split('<').next().unwrap_or(class_name);
        let bare_owner = bare_owner.rsplit('.').next().unwrap_or(bare_owner);
        let bare_key = format!("{bare_owner}.{method}");

        let is_static =
            self.static_method_names.contains(&qualified_name) || self.static_method_names.contains(&bare_key);
        let is_known_instance = !is_static
            && (self.method_param_type_names.contains_key(&qualified_name)
                || self.method_param_type_names.contains_key(&bare_key)
                || self.method_param_names.contains_key(&qualified_name)
                || self.method_param_names.contains_key(&bare_key)
                || self.method_callback_param_types.contains_key(&qualified_name)
                || self.method_callback_param_types.contains_key(&bare_key)
                || self.method_param_optional_array_types.contains_key(&qualified_name)
                || self.method_param_optional_array_types.contains_key(&bare_key));
        let has_positional_recv = is_known_instance && args.first().is_some_and(|a| a.name.is_none());

        // Propagate `TypeId::BOOL` target type to static-method arguments whose
        // declared parameter is non-optional `bool` so `C.sm(f.?)` lowers `.?`
        // as the presence predicate (`rt_is_present`) rather than the `T?` payload.
        // For unbound instance calls `Type.method(recv, ...)`, offset past `args[0]`
        // (`self`) so user parameter metadata never stamps `bool` onto the receiver.
        // Bug: seed_presence_test_of_false_or_zero_in_bool_slot_2026-12-24.
        let static_bool_targets: Option<Vec<bool>> = if !args.iter().any(|a| matches!(a.value, ast::Expr::Spread(_)))
            && (is_static || has_positional_recv)
        {
            let matched_key = if self.method_param_type_names.contains_key(&qualified_name) {
                Some(qualified_name.as_str())
            } else if self.method_param_type_names.contains_key(&bare_key) {
                Some(bare_key.as_str())
            } else {
                None
            };
            matched_key.and_then(|key| {
                let type_names = self.method_param_type_names.get(key)?;
                let opt_slots = self.method_param_optional_slots.get(key).map(|v| v.as_slice());
                let param_names = self.method_param_names.get(key).map(|v| v.as_slice());
                if is_static {
                    Self::bool_arg_targets_from_rows(args, type_names, opt_slots, param_names)
                } else {
                    Self::bool_arg_targets_from_rows(&args[1..], type_names, opt_slots, param_names).map(|mut v| {
                        v.insert(0, false);
                        v
                    })
                }
            })
        } else {
            None
        };
        let (static_callbacks, static_opt_array_targets) = if is_static {
            (
                self.method_callback_types_for_owner_key(class_name, method, args),
                self.method_optional_array_targets_for_owner_key(class_name, method, args),
            )
        } else if has_positional_recv {
            // Unbound instance method call `Type.method(recv, ...)`: `args[0]`
            // is `self`, while method metadata tables index user parameters only.
            let user_args = &args[1..];
            let cbs = self
                .method_callback_types_for_owner_key(class_name, method, user_args)
                .map(|mut v| {
                    v.insert(0, None);
                    v
                });
            let opt_arrs = self
                .method_optional_array_targets_for_owner_key(class_name, method, user_args)
                .map(|mut v| {
                    v.insert(0, None);
                    v
                });
            (cbs, opt_arrs)
        } else {
            (None, None)
        };
        let mut args_hir = if static_callbacks.is_some()
            || static_bool_targets.is_some()
            || static_opt_array_targets.is_some()
        {
            let mut out = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                match (&arg.value, static_callbacks.as_ref().and_then(|c| c.get(i))) {
                    (
                        ast::Expr::Lambda {
                            params,
                            body,
                            capture_all,
                            return_type,
                            ..
                        },
                        Some(Some((fn_ty, param_tys))),
                    ) => {
                        let saved = std::mem::replace(&mut self.expected_target_type, Some(*fn_ty));
                        let res = self.lower_lambda_with_param_types(
                            params,
                            body,
                            *capture_all,
                            return_type.as_deref(),
                            ctx,
                            param_tys,
                        );
                        self.expected_target_type = saved;
                        out.push(res?);
                    }
                    _ if static_bool_targets.as_ref().and_then(|t| t.get(i)).copied().unwrap_or(false) => {
                        let saved = std::mem::replace(&mut self.expected_target_type, Some(TypeId::BOOL));
                        let res = self.lower_expr(&arg.value, ctx);
                        self.expected_target_type = saved;
                        out.push(res?);
                    }
                    _ if static_opt_array_targets.as_ref().and_then(|t| t.get(i).copied().flatten()).is_some() => {
                        let target_ty = static_opt_array_targets.as_ref().and_then(|t| t.get(i).copied().flatten());
                        let saved = std::mem::replace(&mut self.expected_target_type, target_ty);
                        let res = self.lower_expr(&arg.value, ctx);
                        self.expected_target_type = saved;
                        out.push(res?);
                    }
                    _ => out.push(self.lower_expr(&arg.value, ctx)?),
                }
            }
            out
        } else {
            self.lower_call_args(args, ctx)?
        };
        // `[u8]` into a word-array parameter of a declared-`static` method.
        if args_hir.iter().any(|a| self.array_argument_needs_slot_check(a))
            && args
                .iter()
                .all(|a| !matches!(a.value, ast::Expr::Spread(_)))
        {
            let key = format!("{}.{}", class_name.rsplit('.').next().unwrap_or(class_name), method);
            if self.static_method_names.contains(&key) {
                if let Some(row) = self.method_param_array_elems.get(&key) {
                    self.reject_u8_arrays_in_row(row, Some(args), &args_hir, &key)?;
                }
            }
        }
        // Float-into-int admission for a declared-`static` method (owner
        // decision 2026-11-24); positional, unspread calls only.
        let float_check_key = args_hir
            .iter()
            .any(|a| matches!(a.ty, TypeId::F32 | TypeId::F64))
            .then(|| format!("{}.{}", class_name.rsplit('.').next().unwrap_or(class_name), method))
            .filter(|key| self.static_method_names.contains(key))
            .filter(|_| args.iter().all(|a| a.name.is_none() && !matches!(a.value, ast::Expr::Spread(_))));
        if let Some(float_check_key) = float_check_key {
            let slot_types: Vec<Option<TypeId>> = self
                .method_param_type_names
                .get(&float_check_key)
                .map(|names| names.iter().map(|n| n.as_deref().and_then(|n| self.module.types.lookup(n))).collect())
                .unwrap_or_default();
            for (i, (arg, pty)) in args_hir.iter().zip(slot_types.iter()).enumerate() {
                if let Some(pty) = pty {
                    let optional = self
                        .method_param_optional_slots
                        .get(&float_check_key)
                        .and_then(|row| row.get(i))
                        .copied()
                        .unwrap_or(false);
                    self.reject_float_for_method_slot(
                        *pty,
                        optional,
                        arg,
                        &format!("argument {} of `{float_check_key}`", i + 1),
                    )?;
                }
            }
        }
        if args.iter().all(|arg| arg.name.is_none()) {
            let params = self.fn_param_defaults.get(&qualified_name)
                .or_else(|| self.global_method_param_defaults.as_ref().and_then(|defs| defs.get(&qualified_name)))
                .or_else(|| self.fn_param_defaults.get(&bare_key))
                .or_else(|| self.global_method_param_defaults.as_ref().and_then(|defs| defs.get(&bare_key)))
                .cloned();
            if is_static {
                if let Some(ref params) = params {
                    self.fill_omitted_default_args(&qualified_name, params, &mut args_hir, ctx)?;
                }
            } else if has_positional_recv && !args_hir.is_empty() {
                if let Some(ref params) = params {
                    let mut user_args_hir = args_hir.split_off(1);
                    self.fill_omitted_default_args(&qualified_name, params, &mut user_args_hir, ctx)?;
                    args_hir.extend(user_args_hir);
                }
            }
            let names = self.method_param_names.get(&qualified_name)
                .or_else(|| self.method_param_names.get(&bare_key));
            if let Some(names) = names.filter(|n| !n.is_empty()) {
                let has_spread = args.iter().any(|a| matches!(a.value, ast::Expr::Spread(_)));
                let provided_len = if is_static {
                    Some(args_hir.len())
                } else if !args_hir.is_empty() {
                    // Unbound instance method call (`T.m(recv, ...)`): first arg is `self`.
                    Some(args_hir.len() - 1)
                } else {
                    None
                };
                if let Some(provided_len) = provided_len {
                    Self::check_positional_call_arity(
                        &qualified_name,
                        names,
                        params.as_deref(),
                        provided_len,
                        has_spread,
                    )?;
                }
            }
        } else if !args.iter().any(|arg| matches!(arg.value, ast::Expr::Spread(_))) {
            let owner = class_name.rsplit('.').next().unwrap_or(class_name).to_string();
            if is_static || !is_known_instance {
                args_hir = self.bind_named_method_args(Some(&owner), method, args, args_hir, ctx)?.0;
            } else if has_positional_recv && !args_hir.is_empty() {
                let user_args_hir = args_hir.split_off(1);
                let bound = self
                    .bind_named_method_args(Some(&owner), method, &args[1..], user_args_hir, ctx)?
                    .0;
                args_hir.extend(bound);
            } else {
                return Err(LowerError::Unsupported(format!(
                    "unbound instance method call `{qualified_name}` requires a positional receiver argument before named arguments"
                )));
            }
        }

        if !args.iter().any(|a| matches!(a.value, ast::Expr::Spread(_)))
            && args_hir.iter().any(|a| self.arg_needs_presence_narrowing(a, ctx))
        {
            let owner = class_name.rsplit('.').next().unwrap_or(class_name);
            let key = format!("{owner}.{method}");
            if self.static_method_names.contains(&key)
                && (args.iter().all(|a| a.name.is_none())
                    || self.method_param_names.get(&key).is_some_and(|row| !row.is_empty()))
            {
                self.narrow_method_args_for_key(&key, &mut args_hir, ctx)?;
            }
        }

        // Named calls have just been rebound to declared slots when the
        // owner has a name row. Avoid interpreting source order as slot order.
        let has_rebound_range_arg = args_hir.iter().any(|a| Self::value_int_literals(a).is_some());
        let has_rebound_scalar_arg = args_hir.iter().any(|a| self.is_primitive_scalar_type(a.ty));
        if !args.iter().any(|a| matches!(a.value, ast::Expr::Spread(_)))
            && (has_rebound_range_arg || has_rebound_scalar_arg)
        {
            let owner = class_name.rsplit('.').next().unwrap_or(class_name);
            let key = format!("{owner}.{method}");
            if self.static_method_names.contains(&key)
                && (args.iter().all(|a| a.name.is_none()) || self.method_param_names.get(&key).is_some_and(|row| !row.is_empty()))
            {
                if let Some(types) = self.method_param_type_names.get(&key) {
                    for (i, (arg, name)) in args_hir.iter().zip(types).enumerate() {
                        if let Some(ty) = name.as_deref().and_then(|n| self.module.types.lookup(n)) {
                            let slot = format!("argument {} of `{key}`", i + 1);
                            if has_rebound_range_arg {
                                self.reject_out_of_range_literal(ty, arg, &slot)?;
                            }
                            if has_rebound_scalar_arg {
                                self.reject_scalar_for_struct_slot(ty, arg, &slot, Some(ctx))?;
                            }
                        }
                    }
                }
            }
        }

        // Look up the return type from the module's functions
        let return_ty = self
            .module
            .functions
            .iter()
            .find(|f| f.name == qualified_name)
            .map(|f| f.return_type)
            // An IMPORTED `impl` block has no entry in `module.functions` -- only
            // a `method_return_types["Type.method"]` row, recorded from the
            // declared return type by `import_loader.rs`'s `Node::Impl` branch.
            // Without this the lookup fell straight through to the
            // "ClassName.factory() returns ClassName" GUESS below, which yields
            // ANY whenever the class itself is not in `module.types`/`globals`.
            // That ANY is what erased `var compiler_config =
            // CompilerConfig.from_env()` in `CompileContext.create`, sending
            // `compiler_config.mcdc_owner_bytes` through the receiver-blind
            // "most fields wins" fallback to MirLowering's index 26 (0xd0)
            // instead of CompilerConfig's 10 (0x50) -- an out-of-bounds read on
            // a 112-byte object. The declared return type is also strictly more
            // precise than the factory guess (`Foo.parse() -> text` is not Foo).
            .or_else(|| {
                self.method_return_types
                    .get(&qualified_name)
                    .copied()
                    .filter(|ty| *ty != TypeId::ANY)
            })
            .unwrap_or_else(|| {
                // If not found as a function, check if class_name is a known type
                // (constructor pattern: ClassName.factory() returns ClassName)
                // Check type registry first, then globals (where imported types are registered)
                self.module
                    .types
                    .lookup(class_name)
                    .or_else(|| self.globals.get(class_name).copied())
                    .unwrap_or(TypeId::ANY)
            });

        let func_expr = HirExpr {
            kind: HirExprKind::Global(qualified_name),
            ty: TypeId::VOID,
        };

        Ok(HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(func_expr),
                args: args_hir,
            },
            ty: return_ty,
        })
    }

    /// Handle SIMD vector instance methods (sum, product, min, max, etc.)
    pub(super) fn lower_simd_instance_method(
        &mut self,
        receiver_hir: &HirExpr,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        let simd_ty = receiver_hir.ty;
        if let Some(HirType::Simd { element, .. }) = self.module.types.get(simd_ty) {
            let element = *element;

            // Reduction methods
            if let Some(result) = self.lower_simd_reduction(receiver_hir, method, element, args)? {
                return Ok(Some(result));
            }

            // Element-wise operations
            if let Some(result) = self.lower_simd_elementwise(receiver_hir, method, simd_ty, element, args, ctx)? {
                return Ok(Some(result));
            }

            // Memory operations
            if let Some(result) = self.lower_simd_memory(receiver_hir, method, simd_ty, args, ctx)? {
                return Ok(Some(result));
            }
        }
        Ok(None)
    }

    pub(super) fn lower_simd_reduction(
        &self,
        receiver_hir: &HirExpr,
        method: &str,
        element: TypeId,
        args: &[ast::Argument],
    ) -> LowerResult<Option<HirExpr>> {
        let (intrinsic, requires_bool) = match method {
            "sum" => (GpuIntrinsicKind::SimdSum, false),
            "product" => (GpuIntrinsicKind::SimdProduct, false),
            "min" if args.is_empty() => (GpuIntrinsicKind::SimdMin, false),
            "max" if args.is_empty() => (GpuIntrinsicKind::SimdMax, false),
            "all" => (GpuIntrinsicKind::SimdAll, true),
            "any" => (GpuIntrinsicKind::SimdAny, true),
            _ => return Ok(None),
        };

        if !args.is_empty() && method != "min" && method != "max" {
            return Err(LowerError::Unsupported(format!("vec.{}() takes no arguments", method)));
        }

        if requires_bool && element != TypeId::BOOL {
            return Err(LowerError::Unsupported(format!(
                "vec.{}() only valid for bool vectors",
                method
            )));
        }

        let result_ty = if requires_bool { TypeId::BOOL } else { element };

        Ok(Some(HirExpr {
            kind: HirExprKind::GpuIntrinsic {
                intrinsic,
                args: vec![receiver_hir.clone()],
            },
            ty: result_ty,
        }))
    }

    pub(super) fn lower_simd_elementwise(
        &mut self,
        receiver_hir: &HirExpr,
        method: &str,
        simd_ty: TypeId,
        _element: TypeId,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        let intrinsic = match method {
            "min" if args.len() == 1 => GpuIntrinsicKind::SimdMinVec,
            "max" if args.len() == 1 => GpuIntrinsicKind::SimdMaxVec,
            "sqrt" => GpuIntrinsicKind::SimdSqrt,
            "abs" => GpuIntrinsicKind::SimdAbs,
            "floor" => GpuIntrinsicKind::SimdFloor,
            "ceil" => GpuIntrinsicKind::SimdCeil,
            "round" => GpuIntrinsicKind::SimdRound,
            "recip" => GpuIntrinsicKind::SimdRecip,
            "with" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(
                        "vec.with(idx, val) takes exactly 2 arguments".to_string(),
                    ));
                }
                let idx_hir = self.lower_expr(&args[0].value, ctx)?;
                let val_hir = self.lower_expr(&args[1].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdWith,
                        args: vec![receiver_hir.clone(), idx_hir, val_hir],
                    },
                    ty: simd_ty,
                }));
            }
            "shuffle" => {
                if args.len() != 1 {
                    return Err(LowerError::Unsupported(
                        "vec.shuffle() requires exactly one argument (indices array)".to_string(),
                    ));
                }
                let indices_hir = self.lower_expr(&args[0].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdShuffle,
                        args: vec![receiver_hir.clone(), indices_hir],
                    },
                    ty: simd_ty,
                }));
            }
            "blend" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(
                        "vec.blend() requires two arguments (other vector and indices array)".to_string(),
                    ));
                }
                let other_hir = self.lower_expr(&args[0].value, ctx)?;
                let indices_hir = self.lower_expr(&args[1].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdBlend,
                        args: vec![receiver_hir.clone(), other_hir, indices_hir],
                    },
                    ty: simd_ty,
                }));
            }
            "select" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(
                        "mask.select(if_true, if_false) requires exactly two arguments".to_string(),
                    ));
                }
                let if_true_hir = self.lower_expr(&args[0].value, ctx)?;
                let if_false_hir = self.lower_expr(&args[1].value, ctx)?;
                let result_ty = if_true_hir.ty;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdSelect,
                        args: vec![receiver_hir.clone(), if_true_hir, if_false_hir],
                    },
                    ty: result_ty,
                }));
            }
            "fma" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(
                        "vec.fma(b, c) requires exactly two arguments".to_string(),
                    ));
                }
                let b_hir = self.lower_expr(&args[0].value, ctx)?;
                let c_hir = self.lower_expr(&args[1].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdFma,
                        args: vec![receiver_hir.clone(), b_hir, c_hir],
                    },
                    ty: simd_ty,
                }));
            }
            "clamp" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(
                        "vec.clamp(lo, hi) requires exactly two arguments".to_string(),
                    ));
                }
                let lo_hir = self.lower_expr(&args[0].value, ctx)?;
                let hi_hir = self.lower_expr(&args[1].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdClamp,
                        args: vec![receiver_hir.clone(), lo_hir, hi_hir],
                    },
                    ty: simd_ty,
                }));
            }
            _ => return Ok(None),
        };

        // For single-argument operations (min/max with arg, or no-arg operations)
        let mut intrinsic_args = vec![receiver_hir.clone()];
        if !args.is_empty() {
            intrinsic_args.push(self.lower_expr(&args[0].value, ctx)?);
        }

        Ok(Some(HirExpr {
            kind: HirExprKind::GpuIntrinsic {
                intrinsic,
                args: intrinsic_args,
            },
            ty: simd_ty,
        }))
    }

    pub(super) fn lower_simd_memory(
        &mut self,
        receiver_hir: &HirExpr,
        method: &str,
        simd_ty: TypeId,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        match method {
            "store" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(
                        "vec.store(array, offset) requires exactly two arguments".to_string(),
                    ));
                }
                let array_hir = self.lower_expr(&args[0].value, ctx)?;
                let offset_hir = self.lower_expr(&args[1].value, ctx)?;
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdStore,
                        args: vec![receiver_hir.clone(), array_hir, offset_hir],
                    },
                    ty: TypeId::VOID,
                }))
            }
            "scatter" => {
                if args.len() != 2 {
                    return Err(LowerError::Unsupported(
                        "vec.scatter(array, indices) requires exactly two arguments".to_string(),
                    ));
                }
                let array_hir = self.lower_expr(&args[0].value, ctx)?;
                let indices_hir = self.lower_expr(&args[1].value, ctx)?;
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdScatter,
                        args: vec![receiver_hir.clone(), array_hir, indices_hir],
                    },
                    ty: TypeId::VOID,
                }))
            }
            "store_masked" => {
                if args.len() != 3 {
                    return Err(LowerError::Unsupported(
                        "vec.store_masked(array, offset, mask) requires exactly three arguments".to_string(),
                    ));
                }
                let array_hir = self.lower_expr(&args[0].value, ctx)?;
                let offset_hir = self.lower_expr(&args[1].value, ctx)?;
                let mask_hir = self.lower_expr(&args[2].value, ctx)?;
                Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdMaskedStore,
                        args: vec![receiver_hir.clone(), array_hir, offset_hir, mask_hir],
                    },
                    ty: TypeId::VOID,
                }))
            }
            _ => Ok(None),
        }
    }
}
