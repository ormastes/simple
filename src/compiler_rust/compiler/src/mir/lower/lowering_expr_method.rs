//! Method call expression lowering (static and dynamic dispatch).

use super::lowering_core::{MirLowerError, MirLowerResult, MirLowerer};
use super::lowering_di::builtin_type_name;
use crate::hir::{BinOp, DispatchMode, HirExpr, HirExprKind, HirType, TypeId};
use crate::mir::blocks::Terminator;
use crate::mir::effects::LocalKind;
use crate::mir::function::MirLocal;
use crate::mir::instructions::{BlockId, MirInst, VReg};

const TEXT_HASH_OWNERS: [&str; 4] = ["text", "str", "String", "string"];

impl<'a> MirLowerer<'a> {
    fn has_declared_text_hash_impl(&self) -> bool {
        for owner in TEXT_HASH_OWNERS {
            let qualified = format!("{owner}.hash");
            if self
                .function_param_types
                .get(&qualified)
                .is_some_and(|params| params.is_empty())
            {
                return true;
            }
            if self.imported_function_names.contains(&qualified) {
                return true;
            }
        }
        for owner in TEXT_HASH_OWNERS {
            if self.find_trait_for_method_on_receiver("hash", Some(owner), 0).is_some() {
                return true;
            }
        }
        if let (Some(infos), Some(global_impls)) = (self.trait_infos, self.global_trait_impls) {
            for (trait_name, info) in infos {
                if info.get_method("hash").is_some_and(|sig| sig.param_types.is_empty())
                    && global_impls
                        .get(trait_name)
                        .is_some_and(|impls| TEXT_HASH_OWNERS.iter().any(|o| impls.iter().any(|i| i == o)))
                {
                    return true;
                }
            }
        }
        false
    }

    /// Copy a value-struct place pushed or inserted into an array slot (`xs.push(p)`),
    /// recovering `TypeId::ANY` from the underlying place type without forcing a
    /// concrete struct copy onto `Option<V>` values.
    fn copy_pushed_value_struct_place(&mut self, reg: VReg, expr: &HirExpr) -> MirLowerResult<VReg> {
        if !Self::hir_expr_is_place(&expr.kind) && !self.pending_struct_array_copies.contains_key(&reg) {
            return Ok(reg);
        }
        if !self.pending_struct_array_copies.contains_key(&reg)
            && self.struct_push_elided_args.contains(&(expr as *const HirExpr as usize))
        {
            return Ok(reg);
        }
        let copy_ty = if expr.ty == TypeId::ANY {
            self.recover_receiver_type(expr).unwrap_or(expr.ty)
        } else {
            expr.ty
        };
        self.copy_if_value_type(reg, copy_ty)
    }

    fn box_method_args_for_any_params(
        &mut self,
        func_name: &str,
        args: &[HirExpr],
        arg_regs: &mut [VReg],
    ) -> MirLowerResult<()> {
        // Both directions, exactly like a direct call: box raw scalars into
        // tagged (`any`/`T`/`T?`) params and UNBOX tagged words (erased field
        // reads, generic results) into raw scalar params. See
        // `coerce_args_for_param_slots` in lowering_expr_call.rs.
        // A BARE `push`/`append` (erased receiver, e.g. `var b = bs[0]` from an
        // `[Any]` slot) is always routed by codegen to the tag-dispatched
        // builtin `rt_push` (`is_bare_builtin_collection_method`, checked
        // before any name resolution), which stores its argument verbatim as a
        // RuntimeValue. The typed-array path boxes native scalars before
        // `rt_array_push`; this path did not, so a raw `99u8` was stored and
        // later decoded as a tagged word (99 >> 3 == 12) under the JIT.
        // Bug: doc/08_tracking/bug/seed_jit_untyped_to_u8_push_double_untag_2026-10-18.md
        if matches!(func_name, "push" | "append") && args.len() == 1 && arg_regs.len() == 1 {
            arg_regs[0] = self.box_arg_for_any_param(arg_regs[0], &args[0])?;
            arg_regs[0] = self.copy_pushed_value_struct_place(arg_regs[0], &args[0])?;
            return Ok(());
        }
        self.copy_struct_args_for_erased_params(func_name, args, arg_regs)?;
        self.copy_pending_struct_array_args(Some(func_name), args, arg_regs)?;
        let params = self.function_param_types.get(func_name).cloned().unwrap_or_default();
        self.coerce_args_for_param_slots(&params, args, arg_regs, false)
    }

    /// Classes and structs of this unit that declare an INSTANCE method
    /// `method` taking `arity` explicit arguments, as (`Owner.method`,
    /// runtime type id), minus the owners `skip` names. Their objects are
    /// allocated typed (`rt_struct_alloc_typed`) in a module that tests them,
    /// so `rt_struct_check_type` can tell them apart at run time.
    fn erased_receiver_method_owners(
        &self,
        method: &str,
        arity: usize,
        skip: impl Fn(&str) -> bool,
    ) -> Vec<(String, i64)> {
        let Some(registry) = self.type_registry else {
            return Vec::new();
        };
        self.method_owners(method, None)
            .into_iter()
            .filter(|owner| !skip(owner))
            .filter_map(|owner| {
                let func_name = format!("{owner}.{method}");
                let func = self.hir_functions_by_name.get(&func_name)?;
                let instance = func.params.first().is_some_and(|p| p.name == "self");
                if !instance || func.params.len() - 1 != arity {
                    return None;
                }
                let ty = registry.lookup(owner)?;
                if !matches!(registry.get(ty), Some(HirType::Struct { .. })) {
                    return None;
                }
                let type_name = registry.get_type_name(ty)?;
                Some((func_name, crate::codegen::shared::struct_runtime_type_id(type_name)))
            })
            .collect()
    }

    /// Convert a value of static type `value_ty` to the slot representation
    /// `result_ty` shared across the branches of an erased-receiver dispatch
    /// chain.
    fn convert_erased_chain_value(
        &mut self,
        value: VReg,
        value_ty: TypeId,
        result_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        if result_ty == TypeId::VOID || value_ty == result_ty {
            return Ok(value);
        }
        if self.slot_holds_tagged_value(result_ty) {
            self.box_scalar_for_tagged_slot(result_ty, value_ty, value)
        } else {
            self.unbox_scalar_for_raw_slot(result_ty, value_ty, value)
        }
    }

    /// Representation returned by the bare builtin-collection fallback for
    /// `method(args)` on an erased receiver (`rt_contains` -> raw bool,
    /// `rt_find` non-callable -> raw i64, `rt_len` -> raw i64, `rt_get` ->
    /// tagged ANY, etc.). Used so a fallback result can be boxed/unboxed to
    /// match `result_ty` when a user class or trait disagrees on return type.
    fn erased_builtin_fallback_ret_ty(&self, method: &str, args: &[HirExpr], default_ty: TypeId) -> TypeId {
        let arg_is_callable = args.first().is_some_and(|a| {
            matches!(a.kind, crate::hir::HirExprKind::Lambda { .. })
                || self
                    .type_registry
                    .and_then(|tr| tr.get(a.ty))
                    .is_some_and(|t| matches!(t, HirType::Function { .. }))
        });
        match method {
            "contains" | "has" | "contains_key" | "has_key" | "starts_with" | "ends_with" | "is_empty"
            | "is_some" | "is_none" | "is_ok" | "is_err" | "to_bool" => TypeId::BOOL,
            "any" | "all" if args.len() == 1 && arg_is_callable => TypeId::BOOL,
            "len" | "length" | "size" | "index_of" | "rfind" | "last_index_of" | "byte_len" | "char_count"
            | "to_i64" => TypeId::I64,
            "find" if args.len() == 1 && !arg_is_callable => TypeId::I64,
            "get" | "remove" | "slice" | "pop" | "keys" | "values" | "items" | "entries" | "unwrap"
            | "unwrap_or" | "unwrap_or_else" | "expect" | "map" | "and_then" | "or_else" | "to_int" | "parse_f64"
            | "parse_float" | "parse_f64_safe" => TypeId::ANY,
            "to_string" | "to_text" => TypeId::STRING,
            "to_i8" => TypeId::I8,
            "to_i16" => TypeId::I16,
            "to_i32" => TypeId::I32,
            "to_u8" => TypeId::U8,
            "to_u16" => TypeId::U16,
            "to_u32" => TypeId::U32,
            "to_u64" => TypeId::U64,
            "to_f32" => TypeId::F32,
            "to_float" | "to_f64" => TypeId::F64,
            "push" | "append" | "insert" | "set" | "put" | "clear" => TypeId::VOID,
            _ => default_ty,
        }
    }

    /// Lower the builtin-collection fallback for an erased receiver when
    /// `rt_struct_type_id(recv) == 0` (array, dict, tuple, text, primitive)
    /// or after all class owners miss on the non-trait path. Returns a value
    /// converted to `result_ty`.
    fn lower_erased_collection_fallback(
        &mut self,
        receiver_reg: VReg,
        method: &str,
        args: &[HirExpr],
        arg_regs: &[VReg],
        result_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        if method == "get" && args.len() == 1 {
            let index = self.box_runtime_key_by_hir_type(arg_regs[0], args[0].ty)?;
            let unwrapped = self.with_func(|func, current_block| {
                let raw = func.new_vreg();
                let unwrapped = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(raw),
                    target: crate::mir::effects::CallTarget::from_name("rt_get"),
                    args: vec![receiver_reg, index],
                });
                // `rt_get` returns a boxed Option (`Some(elem)` / `None`) for an
                // array receiver while dict/tuple/text return the flat element
                // (or nil). On an erased (`ANY`) receiver the call is not typed
                // `T?`, so unwrap one Option layer to the flat tagged value
                // (`elem` / `nil`), matching the interpreter and keeping
                // arithmetic (`s + b.get(i)`), `==`, `match Some`, `??`, and
                // `.unwrap()` consistent
                // (doc/08_tracking/bug/erased_receiver_collection_method_gaps_2026-12-09.md).
                block.instructions.push(MirInst::Call {
                    dest: Some(unwrapped),
                    target: crate::mir::effects::CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![raw],
                });
                unwrapped
            })?;
            return self.convert_erased_chain_value(unwrapped, TypeId::ANY, result_ty);
        }
        if matches!(method, "contains" | "has" | "contains_key" | "has_key")
            && args.len() == 1
            && matches!(
                args[0].ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::BOOL
            )
        {
            let needle = self.box_runtime_key_by_hir_type(arg_regs[0], args[0].ty)?;
            let raw = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_contains"),
                    args: vec![receiver_reg, needle],
                });
                dest
            })?;
            return self.convert_erased_chain_value(raw, TypeId::BOOL, result_ty);
        }
        let mut fallback_args = arg_regs.to_vec();
        self.box_method_args_for_any_params(method, args, &mut fallback_args)?;
        let raw = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::MethodCallStatic {
                dest: Some(dest),
                receiver: receiver_reg,
                func_name: method.to_string(),
                args: fallback_args,
            });
            dest
        })?;
        let fb_ret_ty = self.erased_builtin_fallback_ret_ty(method, args, result_ty);
        self.convert_erased_chain_value(raw, fb_ret_ty, result_ty)
    }

    /// For a method call on a receiver of unknown type: read the receiver's
    /// runtime struct type id ONCE (`rt_struct_type_id`, 0 for anything that
    /// is not a typed struct), and when it is non-zero compare it inline with
    /// each `owners` entry; on a hit call that owner's method directly. A
    /// collection receiver therefore pays one runtime call whatever the
    /// number of owners. When `untyped_collection_method` is `Some(method)`
    /// (the erased trait-virtual path for a builtin collection name), the
    /// `actual_id == 0` branch takes the builtin collection fallback directly
    /// and merges into `merge_block`, while `actual_id != 0` after all owner
    /// misses reaches `fallback_block` (the vtable call). The result is
    /// converted to `result_ty` and kept in a temp local (omitted when
    /// `result_ty == TypeId::VOID`). Leaves the builder in `fallback_block`,
    /// where the caller lowers its fallback and hands the result to
    /// [`Self::finish_erased_receiver_owner_chain`].
    /// `arg_regs` are the arguments as lowered, before any coercion.
    fn lower_erased_receiver_owner_chain(
        &mut self,
        receiver_reg: VReg,
        args: &[HirExpr],
        arg_regs: &[VReg],
        owners: &[(String, i64)],
        result_ty: TypeId,
        untyped_collection_method: Option<&str>,
    ) -> MirLowerResult<Option<(Option<usize>, BlockId)>> {
        if owners.is_empty() && untyped_collection_method.is_none() {
            return Ok(None);
        }
        let temp_local = if result_ty == TypeId::VOID {
            None
        } else {
            Some(self.with_func(|func, _| {
                let index = func.params.len() + func.locals.len();
                func.locals.push(MirLocal {
                    name: format!("__erased_method_{}", index),
                    ty: result_ty,
                    kind: LocalKind::Local,
                    is_ghost: false,
                });
                index
            })?)
        };
        let merge_block = self.with_func(|func, _| func.new_block())?;
        let (actual_id, untyped_block, fallback_block, compare_block) = self.with_func(|func, current_block| {
            let actual_id = func.new_vreg();
            let zero = func.new_vreg();
            let untyped = func.new_vreg();
            let fallback_block = func.new_block();
            let untyped_block = if untyped_collection_method.is_some() {
                func.new_block()
            } else {
                fallback_block
            };
            let compare_block = if owners.is_empty() {
                fallback_block
            } else {
                func.new_block()
            };
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(actual_id),
                target: crate::mir::effects::CallTarget::from_name("rt_struct_type_id"),
                args: vec![receiver_reg],
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::BinOp {
                dest: untyped,
                op: BinOp::Eq,
                left: actual_id,
                right: zero,
            });
            block.terminator = Terminator::Branch {
                cond: untyped,
                then_block: untyped_block,
                else_block: compare_block,
            };
            (actual_id, untyped_block, fallback_block, compare_block)
        })?;
        if let Some(collection_method) = untyped_collection_method {
            self.set_current_block(untyped_block)?;
            let value =
                self.lower_erased_collection_fallback(receiver_reg, collection_method, args, arg_regs, result_ty)?;
            if let Some(local_idx) = temp_local {
                self.store_erased_chain_result(local_idx, value, result_ty)?;
            }
            self.finalize_block_jump(merge_block)?;
        }
        self.set_current_block(compare_block)?;
        if !owners.is_empty() {
            let last = owners.len() - 1;
            for (position, (func_name, type_id)) in owners.iter().enumerate() {
                let (hit_block, miss_block) = self.with_func(|func, current_block| {
                    let id_reg = func.new_vreg();
                    let is_owner = func.new_vreg();
                    let hit_block = func.new_block();
                    let miss_block = if position == last {
                        fallback_block
                    } else {
                        func.new_block()
                    };
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt {
                        dest: id_reg,
                        value: *type_id,
                    });
                    block.instructions.push(MirInst::BinOp {
                        dest: is_owner,
                        op: BinOp::Eq,
                        left: actual_id,
                        right: id_reg,
                    });
                    block.terminator = Terminator::Branch {
                        cond: is_owner,
                        then_block: hit_block,
                        else_block: miss_block,
                    };
                    (hit_block, miss_block)
                })?;
                self.set_current_block(hit_block)?;
                let mut owner_args = arg_regs.to_vec();
                self.box_method_args_for_any_params(func_name, args, &mut owner_args)?;
                let owner_name = func_name.clone();
                let raw = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::MethodCallStatic {
                        dest: Some(dest),
                        receiver: receiver_reg,
                        func_name: owner_name,
                        args: owner_args,
                    });
                    dest
                })?;
                let owner_ret = self
                    .hir_functions_by_name
                    .get(func_name)
                    .map(|f| f.return_type)
                    .unwrap_or(TypeId::ANY);
                let value = self.convert_erased_chain_value(raw, owner_ret, result_ty)?;
                if let Some(local_idx) = temp_local {
                    self.store_erased_chain_result(local_idx, value, result_ty)?;
                }
                self.finalize_block_jump(merge_block)?;
                self.set_current_block(miss_block)?;
            }
        }
        Ok(Some((temp_local, merge_block)))
    }

    /// Store the fallback result `value` (already of `result_ty`) and join the
    /// owner chain opened by [`Self::lower_erased_receiver_owner_chain`].
    fn finish_erased_receiver_owner_chain(
        &mut self,
        chain: Option<(Option<usize>, BlockId)>,
        value: VReg,
        result_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let Some((temp_local, merge_block)) = chain else {
            return Ok(value);
        };
        if let Some(local_idx) = temp_local {
            self.store_erased_chain_result(local_idx, value, result_ty)?;
        }
        self.finalize_block_jump(merge_block)?;
        self.set_current_block(merge_block)?;
        if let Some(local_idx) = temp_local {
            self.with_func(|func, current_block| {
                let addr = func.new_vreg();
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: local_idx,
                });
                block.instructions.push(MirInst::Load {
                    dest,
                    addr,
                    ty: result_ty,
                });
                dest
            })
        } else {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::ConstInt { dest, value: 0 });
                dest
            })
        }
    }

    fn store_erased_chain_result(&mut self, temp_local: usize, value: VReg, ty: TypeId) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local,
            });
            block.instructions.push(MirInst::Store { addr, value, ty });
        })
    }

    fn lower_text_count(&mut self, text: VReg, needle: VReg, direct: bool, release: bool) -> MirLowerResult<VReg> {
        use crate::mir::effects::CallTarget;
        let free_parts = self.fresh_text_runtime_result_ok("rt_array_free_deep");
        let (entry_id, merge, addr) = self.with_func(|func, current| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$text_count_{index}"),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let empty = func.new_block();
            let nonempty = func.new_block();
            let merge = func.new_block();
            let addr = func.new_vreg();
            let size = func.new_vreg();
            let one = func.new_vreg();
            let entry = func.block_mut(current).unwrap();
            entry.instructions.push(MirInst::LocalAddr { dest: addr, local_index: index });
            entry.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            entry.instructions.push(MirInst::Call {
                dest: Some(size), target: CallTarget::from_name("rt_string_len"), args: vec![needle],
            });
            entry.terminator = Terminator::Branch { cond: size, then_block: nonempty, else_block: empty };

            for id in [empty, nonempty] {
                let result = func.new_vreg();
                let raw = func.new_vreg();
                let parts = func.new_vreg();
                let block = func.block_mut(id).unwrap();
                let inst = &mut block.instructions;
                if id == empty {
                    inst.push(MirInst::Call {
                        dest: Some(raw), target: CallTarget::from_name("rt_string_char_count"), args: vec![text],
                    });
                    inst.push(MirInst::BinOp { dest: result, op: BinOp::Add, left: raw, right: one });
                } else if direct {
                    inst.push(MirInst::Call {
                        dest: Some(result), target: CallTarget::from_name("rt_string_count"), args: vec![text, needle],
                    });
                } else {
                    inst.push(MirInst::Call {
                        dest: Some(parts), target: CallTarget::from_name("rt_string_split"), args: vec![text, needle],
                    });
                    inst.push(MirInst::Call {
                        dest: Some(raw), target: CallTarget::from_name("rt_array_len"), args: vec![parts],
                    });
                    if free_parts {
                        inst.push(MirInst::Call {
                            dest: None, target: CallTarget::from_name("rt_array_free_deep"), args: vec![parts],
                        });
                    }
                    inst.push(MirInst::BinOp { dest: result, op: BinOp::Sub, left: raw, right: one });
                }
                inst.push(MirInst::Store { addr, value: result, ty: TypeId::I64 });
                block.terminator = Terminator::Jump(merge);
            }
            (current, merge, addr)
        })?;
        self.set_current_block(merge)?;
        // Both arms jump here without retaining the receiver. Advance only
        // the capture that was live in the entry block so lower_expr can
        // release it once at the join. Never move an unrelated capture.
        if direct && self.fresh_text_runtime_result_ok("rt_string_char_count") {
            if let Some((_, Some((reg, block)))) = &mut self.fresh_text_receiver {
                if *reg == text && *block == entry_id {
                    *block = merge;
                }
            }
        }
        self.with_func(|func, current| {
            let dest = func.new_vreg();
            let block = func.block_mut(current).unwrap();
            if release {
                block.instructions.push(MirInst::Drop { value: needle, ty: TypeId::STRING });
            }
            block.instructions.push(MirInst::Load { dest, addr, ty: TypeId::I64 });
            dest
        })
    }

    fn builtin_method_receiver_name(&self, ty: TypeId) -> Option<&'static str> {
        if let Some(name) = builtin_type_name(ty) {
            return Some(name);
        }
        let registry = self.type_registry?;
        match registry.get(ty) {
            Some(HirType::Array { .. }) => Some("Array"),
            Some(HirType::Dict { .. }) => Some("Dict"),
            Some(HirType::Tuple(_) | HirType::LabeledTuple(_)) => Some("Tuple"),
            _ => None,
        }
    }

    pub(super) fn receiver_is_array(&self, receiver: &HirExpr, recovered_ty: Option<TypeId>) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        matches!(registry.get(receiver.ty), Some(HirType::Array { .. }))
            || recovered_ty.is_some_and(|ty| matches!(registry.get(ty), Some(HirType::Array { .. })))
    }

    fn receiver_is_tuple(&self, receiver: &HirExpr, recovered_ty: Option<TypeId>) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        let is_tuple = |ty| matches!(registry.get(ty), Some(HirType::Tuple(_) | HirType::LabeledTuple(_)));
        is_tuple(receiver.ty) || recovered_ty.is_some_and(is_tuple)
    }

    /// Same shape as `receiver_is_array`, for `Dict<K, V>` receivers. Used to
    /// route `d.get(k)` through `lower_index_expr` — see the call site below
    /// (task: dict_value_read_returns_tag_boxed_word).
    fn receiver_is_dict(&self, receiver: &HirExpr, recovered_ty: Option<TypeId>) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        matches!(registry.get(receiver.ty), Some(HirType::Dict { .. }))
            || recovered_ty.is_some_and(|ty| matches!(registry.get(ty), Some(HirType::Dict { .. })))
    }

    /// `d.name(args)` on a dict, where `name` is no built-in method, calls the
    /// function stored under key "name" -- what the interpreter does, and what
    /// `d["name"](args)` already lowers to. It used to lower to the static
    /// symbol `Dict.name` and abort with "Function 'Dict.name' not found".
    /// `expr_ty` is the type the consumer of the method-call expression
    /// expects: when it differs from the call's own result type (an untyped
    /// method call is `ANY`) the raw result is boxed.
    pub(super) fn try_lower_dict_stored_fn_call(
        &mut self,
        receiver: &HirExpr,
        method: &str,
        args: &[HirExpr],
        expr_ty: TypeId,
    ) -> MirLowerResult<Option<VReg>> {
        let receiver_local_ty = self.recover_receiver_type(receiver);
        let Some((value_ty, ret_ty)) = self.dict_value_call_types(receiver, receiver_local_ty) else {
            return Ok(None);
        };
        // Any name a backend may resolve as a built-in keeps its existing
        // route: every registered built-in method of any type (compiled code
        // resolves built-ins by NAME), plus dict spellings outside the registry.
        const DICT_EXTRA: &[&str] = &[
            "contains_key",
            "has",
            "insert",
            "length",
            "delete",
            "extend",
            "entries",
            "map_values",
            "each",
            "for_each",
            "to_array",
            "update",
            "pop",
            "copy",
            "filter",
            "map",
        ];
        let is_builtin_name = DICT_EXTRA.contains(&method)
            || crate::method_registry::BUILTIN_METHODS
                .iter()
                .any(|(_, methods)| methods.iter().any(|m| m.name == method));
        if is_builtin_name {
            return Ok(None);
        }
        let key = HirExpr {
            kind: HirExprKind::String(method.to_string()),
            ty: TypeId::STRING,
        };
        let callee = HirExpr {
            kind: HirExprKind::Index {
                receiver: Box::new(receiver.clone()),
                index: Box::new(key),
            },
            ty: value_ty,
        };
        let call = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(callee),
                args: args.to_vec(),
            },
            ty: ret_ty,
        };
        let raw = self.lower_expr(&call)?;
        if expr_ty == ret_ty {
            return Ok(Some(raw));
        }
        Ok(Some(self.box_arg_for_any_param(raw, &call)?))
    }

    /// `(value type, call result type)` when the receiver is a `Dict`. A dict
    /// whose values share one function type gives that type's return type; a
    /// dict of several or mixed functions has an `ANY` value type and an
    /// `ANY` call result, exactly as `d["name"](args)` lowers.
    fn dict_value_call_types(&self, receiver: &HirExpr, recovered_ty: Option<TypeId>) -> Option<(TypeId, TypeId)> {
        let registry = self.type_registry?;
        let dict_value = |ty: TypeId| match registry.get(ty) {
            Some(HirType::Dict { value, .. }) => Some(*value),
            _ => None,
        };
        let value = dict_value(receiver.ty).or_else(|| recovered_ty.and_then(dict_value))?;
        match registry.get(value) {
            Some(HirType::Function { ret, .. }) => Some((value, *ret)),
            _ if value == TypeId::ANY => Some((value, TypeId::ANY)),
            _ => None,
        }
    }

    /// Return the element type for a statically valid tuple index.
    ///
    /// Keep this deliberately narrower than general index inference: the MIR
    /// index path can select `rt_tuple_get` only when the receiver's own HIR
    /// type is a tuple. Erased/dynamic receivers therefore stay on the
    /// existing method-dispatch path instead of being speculatively rerouted.
    fn tuple_element_type_at(&self, receiver_ty: TypeId, index: usize) -> Option<TypeId> {
        let registry = self.type_registry?;
        match registry.get(receiver_ty) {
            Some(HirType::Tuple(elements)) => elements.get(index).copied(),
            Some(HirType::LabeledTuple(fields)) => fields.get(index).map(|(_, ty)| *ty),
            _ => None,
        }
    }

    fn enum_payload_type_for_method_receiver(&self, ty: TypeId) -> Option<TypeId> {
        let registry = self.type_registry?;
        match registry.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .find_map(|(_, payload)| payload.as_ref().and_then(|fields| fields.first()).copied()),
            Some(HirType::Pointer { inner, .. }) if *inner != ty => self.enum_payload_type_for_method_receiver(*inner),
            _ => None,
        }
    }

    /// True when the receiver's NAMED type is the builtin `Result`/`Option`
    /// enum, even if the generic instantiation's variants are not materialized
    /// in the type registry (e.g. `Result<Value, BackendError>` with imported
    /// payload types). For such receivers the zero-arg enum helpers
    /// (`unwrap`/`unwrap_err`/`is_ok`/`is_err`/`is_some`/`is_none`) are ALWAYS
    /// the builtin enum operations; emitting a name-dispatched
    /// `MethodCallStatic("Result.is_err")` instead lets the codegen name-suffix
    /// fallback rebind them to unrelated user methods whose type name merely
    /// contains "Result" as a substring (`FailSafeResult.is_err`) or to a
    /// last-resort bare import-map entry (`Poll.unwrap`) — the stage4 macOS
    /// interpreter corruption where every interpreted `Value` became 0 and
    /// printed `<unknown>` (2026-07-25).
    pub(super) fn receiver_is_builtin_result_or_option(&self, ty: TypeId, local_ty: Option<TypeId>) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        [Some(ty), local_ty]
            .into_iter()
            .flatten()
            .any(|t| matches!(registry.get_type_name(t), Some("Result" | "Option")))
    }

    /// A `T?` receiver (registry optional id, e.g. `[S]?`): HIR keeps
    /// `r.is_some()` a `MethodCall` there. Its presence test is the builtin,
    /// as in the interpreter; a bare `MethodCallStatic` would bind a user
    /// top-level `fn is_some` first.
    pub(super) fn receiver_is_source_optional(&self, ty: TypeId, local_ty: TypeId) -> bool {
        self.type_registry.is_some_and(|registry| {
            registry.optional_inner(ty).is_some() || registry.optional_inner(local_ty).is_some()
        })
    }

    fn enum_variant_payload_type_for_method_receiver(&self, ty: TypeId, variant_name: &str) -> Option<TypeId> {
        let registry = self.type_registry?;
        match registry.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants.iter().find_map(|(name, payload)| {
                if name == variant_name {
                    payload.as_ref().and_then(|fields| fields.first()).copied()
                } else {
                    None
                }
            }),
            Some(HirType::Pointer { inner, .. }) if *inner != ty => {
                self.enum_variant_payload_type_for_method_receiver(*inner, variant_name)
            }
            _ => None,
        }
    }

    pub(super) fn enum_has_variant_for_method_receiver(&self, ty: TypeId, variant_name: &str) -> bool {
        let registry = match self.type_registry {
            Some(registry) => registry,
            None => return false,
        };
        match registry.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants.iter().any(|(name, _)| name == variant_name),
            Some(HirType::Pointer { inner, .. }) if *inner != ty => {
                self.enum_has_variant_for_method_receiver(*inner, variant_name)
            }
            _ => false,
        }
    }

    pub(super) fn enum_variant_discriminant(variant_name: &str) -> i64 {
        // Step (d), 2026-08-02: delegate to the SINGLE authoritative definition
        // in the runtime crate. This value is a RUNTIME ABI, not a
        // compiler-internal convention: `rt_option_some`/`rt_option_none`
        // (runtime/src/value/objects.rs) build Option values with it, the
        // bytecode compiler emits it into the instruction stream, and the
        // interpreter SFFI reads it back. A second copy here that drifted by
        // one character would desynchronize compiled code from the runtime
        // silently. See
        // doc/08_tracking/bug/enum_bare_name_collision_registry_2026-08-01.md.
        simple_runtime::value::hash_variant_discriminant(variant_name) as i64
    }

    /// Erased-at-HIR Result receivers still need the interpreter's Option
    /// contract. Build the same receiver-once projection used by typed HIR,
    /// using existing MIR Option constructors instead of a new runtime ABI.
    fn lower_result_option_projection(&mut self, receiver: &HirExpr, variant: &str) -> MirLowerResult<VReg> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        let local_idx = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: "$result_option_subject".to_string(),
                ty: receiver.ty,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;
        let subject = HirExpr {
            kind: HirExprKind::Local(local_idx),
            ty: receiver.ty,
        };
        let condition = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_check_variant".to_string(),
                args: vec![
                    subject.clone(),
                    HirExpr {
                        kind: HirExprKind::Integer(2),
                        ty: TypeId::I64,
                    },
                    HirExpr {
                        kind: HirExprKind::Integer(Self::enum_variant_discriminant(variant)),
                        ty: TypeId::I64,
                    },
                ],
            },
            ty: TypeId::BOOL,
        };
        let some = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(HirExpr {
                    kind: HirExprKind::Global("Option::Some".to_string()),
                    ty: TypeId::ANY,
                }),
                args: vec![HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_payload".to_string(),
                        args: vec![subject],
                    },
                    ty: TypeId::ANY,
                }],
            },
            ty: TypeId::ANY,
        };
        let none = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(HirExpr {
                    kind: HirExprKind::Global("Option::None".to_string()),
                    ty: TypeId::ANY,
                }),
                args: vec![],
            },
            ty: TypeId::ANY,
        };
        self.lower_expr(&HirExpr {
            kind: HirExprKind::LetIn {
                local_idx,
                value: Box::new(receiver.clone()),
                body: Box::new(HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(condition),
                        then_branch: Box::new(some),
                        else_branch: Some(Box::new(none)),
                    },
                    ty: TypeId::ANY,
                }),
            },
            ty: TypeId::ANY,
        })
    }

    /// Emit the in-place `receiver.insert(idx, item)`; returns the receiver.
    pub(super) fn lower_array_insert(
        &mut self,
        receiver: &HirExpr,
        args: &[HirExpr],
        receiver_local_ty: Option<TypeId>,
    ) -> MirLowerResult<VReg> {
        let receiver_reg = self.lower_expr(receiver)?;
        let idx_reg = self.lower_expr(&args[0])?;
        let item_lowered = self.lower_expr(&args[1])?;
        // Narrow integer element types (`[u8]`, `[i8]`, `[u16]`, `[i16]`,
        // `[u32]`, `[i32]`) truncate inserted integers to the element width.
        let receiver_elem_ty = [Some(receiver.ty), receiver_local_ty]
            .into_iter()
            .flatten()
            .find_map(|ty| self.type_registry.and_then(|tr| tr.get_array_element(ty)));
        let receiver_elem_f64 = receiver_elem_ty == Some(TypeId::F64);
        let item_reg_raw = if receiver_elem_f64 {
            self.float_slot_from_int_literal(TypeId::F64, &args[1], item_lowered)?
        } else {
            item_lowered
        };

        // Box the inserted item exactly like `.push()` does — array
        // elements are stored TAG-BOXED, and `rt_array_insert` stores
        // by that convention.
        let item_ty = if item_reg_raw != item_lowered { TypeId::F64 } else { args[1].ty };
        let needs_item_int_boxing = matches!(
            item_ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::BOOL
        );
        let needs_item_float_boxing = matches!(item_ty, TypeId::F32 | TypeId::F64);
        let item_reg = if item_ty == TypeId::U64
            && !receiver_elem_ty.is_some_and(Self::is_narrow_int_array_element)
        {
            self.box_u64_runtime_value(item_reg_raw)?
        } else if needs_item_int_boxing && item_ty == TypeId::BOOL {
            // Canonical tagged bool RuntimeValue (matches push/literals/index_of),
            // so inserting a bool into `[u8]` traps as non-integer instead of 1.
            self.box_scalar_for_tagged_slot(TypeId::ANY, item_ty, item_reg_raw)?
        } else if needs_item_int_boxing || needs_item_float_boxing {
            let use_float = needs_item_float_boxing;
            let raw_val = if !use_float && item_ty != TypeId::BOOL {
                match receiver_elem_ty {
                    Some(elem_ty) if Self::is_narrow_int_array_element(elem_ty) => {
                        self.narrow_int_for_array_element(elem_ty, item_reg_raw, item_ty)?
                    }
                    _ => item_reg_raw,
                }
            } else {
                item_reg_raw
            };
            self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                if use_float {
                    block.instructions.push(MirInst::BoxFloat {
                        dest: boxed,
                        value: raw_val,
                    });
                } else {
                    block.instructions.push(MirInst::BoxInt {
                        dest: boxed,
                        value: raw_val,
                    });
                }
                boxed
            })?
        } else if item_ty == TypeId::ANY
            && receiver_elem_ty.is_some_and(|et| Self::is_narrow_int_array_element(et) && et != TypeId::U8)
        {
            let elem_ty = receiver_elem_ty.unwrap();
            let unboxed = self.unbox_scalar_for_raw_slot(elem_ty, TypeId::ANY, item_reg_raw)?;
            let narrowed = self.narrow_int_for_array_element(elem_ty, unboxed, TypeId::I64)?;
            self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::BoxInt {
                    dest: boxed,
                    value: narrowed,
                });
                boxed
            })?
        } else {
            self.copy_pushed_value_struct_place(item_reg_raw, &args[1])?
        };
        self.with_func(|func, current_block| {
            let inserted = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(inserted),
                target: crate::mir::effects::CallTarget::from_name("rt_array_insert"),
                args: vec![receiver_reg, idx_reg, item_reg],
            });
        })?;
        Ok(receiver_reg)
    }

    /// Todo 1125: `receiver.method()` reads a string only this call holds
    /// and the result cannot hold it: a builtin text query (never a user
    /// `text.m` / UFCS function of that name, which could keep the receiver)
    /// with a scalar result. JIT release lane only.
    /// Todo 1125: the JIT release lane is on and no co-compiled function
    /// (the pure-Simple runtime's `core_string.spl`, a user definition) is
    /// named `runtime_name`, so a call emitted to it reaches the Rust runtime,
    /// whose text results are never a string it was given. An `extern fn`
    /// declaration of that name (`compiler.core` declares `rt_string_trim`
    /// and `rt_string_replace`) binds to the runtime symbol itself, so it
    /// does not refuse. Same test as the release analysis
    /// (`BorrowSummary::shadows`), which the lowering of a text method
    /// checks (`lower_expr`, fail closed).
    pub(super) fn fresh_text_runtime_result_ok(&self, runtime_name: &str) -> bool {
        self.block_array_release
            && !self.hir_functions_by_name.contains_key(runtime_name)
            && !self.borrow_summary.shadows(runtime_name)
    }

    pub(super) fn closure_text_borrow_runtime_available(&self) -> bool {
        self.fresh_text_runtime_result_ok("rt_closure_new_text_borrow")
            && self.fresh_text_runtime_result_ok("rt_closure_borrows_text")
    }

    pub(super) fn is_fresh_text_temp_receiver(
        &self,
        receiver: &HirExpr,
        method: &str,
        arg_count: usize,
        result_ty: TypeId,
    ) -> bool {
        const TEXT_QUERIES: [&str; 14] = [
            "len",
            "length",
            "byte_len",
            "char_count",
            "is_empty",
            "contains",
            "starts_with",
            "ends_with",
            "index_of",
            "last_index_of",
            "count",
            "char_code_at",
            "byte_at",
            "hash",
        ];
        if !self.block_array_release {
            return false;
        }
        // Todo 1125: a text-producing builtin (`trim`, `lower`, `upper`,
        // `replace`) whose result never is its receiver. Only
        // a hint: the receiver is dropped only when the call's own result
        // register was confirmed (`fresh_text_call_regs`, set where the MIR
        // emits the runtime function), so any other dispatch keeps it.
        if result_ty == TypeId::STRING && super::array_move::is_fresh_text_method_name(method, arg_count) {
            return receiver.ty == TypeId::STRING
                && super::array_move::is_fresh_text_expr(receiver, Some(&self.borrow_summary), self.type_registry);
        }
        if !TEXT_QUERIES.contains(&method) || self.function_param_types.contains_key(method) {
            return false;
        }
        let scalar_result = matches!(
            result_ty,
            TypeId::BOOL | TypeId::I32 | TypeId::I64 | TypeId::U32 | TypeId::U64 | TypeId::CHAR
        );
        let lambda_call = matches!(&receiver.kind, HirExprKind::Call { func, .. }
            if matches!(&func.kind, HirExprKind::Local(idx) if self.fresh_text_lambdas.contains(idx)));
        // A bare method on an erased (`any`) receiver may be bound by codegen's
        // name-suffix scan to any linked `T.method`, which could keep it --
        // EXCEPT the queries `is_bare_builtin_collection_method` routes to a
        // tag-dispatching runtime builtin before any suffix scan. An untyped
        // fresh-text lambda's `any` result is admitted for exactly those.
        let erased_lambda_query = receiver.ty == TypeId::ANY
            && lambda_call
            && matches!(
                (method, arg_count),
                ("len" | "length" | "is_empty", 0) | ("starts_with" | "ends_with" | "index_of", 1)
            )
            && !self.borrow_summary.shadows(method);
        (receiver.ty == TypeId::STRING || erased_lambda_query)
            && scalar_result
            && !TEXT_HASH_OWNERS
                .iter()
                .any(|owner| self.function_param_types.contains_key(&format!("{owner}.{method}")))
            && (lambda_call || super::array_move::is_fresh_text_expr(receiver, Some(&self.borrow_summary), self.type_registry))
    }

    pub(super) fn lower_method_call_expr(
        &mut self,
        receiver: &HirExpr,
        method: &str,
        args: &[HirExpr],
        dispatch: &DispatchMode,
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        self.lower_method_call_expr_with_generics(receiver, method, args, dispatch, &[], expr_ty)
    }

    pub(super) fn lower_method_call_expr_with_generics(
        &mut self,
        receiver: &HirExpr,
        method: &str,
        args: &[HirExpr],
        dispatch: &DispatchMode,
        generic_args: &[TypeId],
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let receiver_local_ty: Option<TypeId> = self.recover_receiver_type(receiver);

        if args.is_empty() {
            let effective_ty = receiver_local_ty.unwrap_or(receiver.ty);
            match method {
                "bytes" | "to_bytes" if effective_ty == TypeId::STRING => {
                    // The receiver type is authoritative.  Leaving this as a
                    // name-dispatched method lets a same-leaf user method
                    // (for example `PointerSize.bytes`) capture the call when
                    // the module-wide import map is built.
                    return self.lower_builtin_call_expr(
                        "rt_string_bytes",
                        std::slice::from_ref(receiver),
                        TypeId::ANY,
                    );
                }
                "ord" | "codepoint" | "code_point" if effective_ty == TypeId::STRING => {
                    let zero = HirExpr {
                        kind: crate::hir::HirExprKind::Integer(0),
                        ty: TypeId::I64,
                    };
                    let args = [receiver.clone(), zero];
                    return self.lower_builtin_call_expr("rt_string_char_code_at", &args, TypeId::I64);
                }
                "hash" if effective_ty == TypeId::STRING && !self.has_declared_text_hash_impl() => {
                    // Text receivers are tagged RuntimeValues. rt_str_hash also
                    // names the raw C-string ABI in core-c-bootstrap, so using
                    // it hashes object metadata instead of the text bytes.
                    return self.lower_builtin_call_expr("rt_hash_text", std::slice::from_ref(receiver), TypeId::I64);
                }
                "unwrap" => {
                    if let Some(payload_ty) = self
                        .enum_payload_type_for_method_receiver(receiver.ty)
                        .or_else(|| self.enum_payload_type_for_method_receiver(effective_ty))
                    {
                        return self.lower_builtin_call_expr(
                            "rt_unwrap_or_trap",
                            std::slice::from_ref(receiver),
                            payload_ty,
                        );
                    }
                    if self.receiver_is_builtin_result_or_option(receiver.ty, Some(effective_ty)) {
                        return self.lower_builtin_call_expr(
                            "rt_unwrap_or_trap",
                            std::slice::from_ref(receiver),
                            TypeId::ANY,
                        );
                    }
                }
                "unwrap_err" => {
                    if let Some(payload_ty) = self
                        .enum_variant_payload_type_for_method_receiver(receiver.ty, "Err")
                        .or_else(|| self.enum_variant_payload_type_for_method_receiver(effective_ty, "Err"))
                    {
                        return self.lower_builtin_call_expr(
                            "rt_enum_payload",
                            std::slice::from_ref(receiver),
                            payload_ty,
                        );
                    }
                    if self.receiver_is_builtin_result_or_option(receiver.ty, Some(effective_ty)) {
                        return self.lower_builtin_call_expr(
                            "rt_enum_payload",
                            std::slice::from_ref(receiver),
                            TypeId::ANY,
                        );
                    }
                }
                "ok" | "err"
                    if self.type_registry.is_some_and(|registry| {
                        registry.get_type_name(receiver.ty) == Some("Result")
                            || registry.get_type_name(effective_ty) == Some("Result")
                    }) =>
                {
                    let variant = if method == "ok" { "Ok" } else { "Err" };
                    return self.lower_result_option_projection(receiver, variant);
                }
                "is_some" => {
                    if self.enum_has_variant_for_method_receiver(receiver.ty, "Some")
                        || self.enum_has_variant_for_method_receiver(effective_ty, "Some")
                        || self.receiver_is_builtin_result_or_option(receiver.ty, Some(effective_ty))
                        || self.receiver_is_source_optional(receiver.ty, effective_ty)
                    {
                        return self.lower_builtin_call_expr(
                            "rt_is_some",
                            std::slice::from_ref(receiver),
                            TypeId::BOOL,
                        );
                    }
                }
                "is_none" => {
                    if self.enum_has_variant_for_method_receiver(receiver.ty, "None")
                        || self.enum_has_variant_for_method_receiver(effective_ty, "None")
                        || self.receiver_is_builtin_result_or_option(receiver.ty, Some(effective_ty))
                        || self.receiver_is_source_optional(receiver.ty, effective_ty)
                    {
                        return self.lower_builtin_call_expr(
                            "rt_is_none",
                            std::slice::from_ref(receiver),
                            TypeId::BOOL,
                        );
                    }
                }
                "is_ok" | "is_err" => {
                    let variant_name = if method == "is_ok" { "Ok" } else { "Err" };
                    if self.enum_has_variant_for_method_receiver(receiver.ty, variant_name)
                        || self.enum_has_variant_for_method_receiver(effective_ty, variant_name)
                        || self.receiver_is_builtin_result_or_option(receiver.ty, Some(effective_ty))
                    {
                        // #6953: a user enum declaring `Ok`/`Err` answers its
                        // own index; the builtin Result its fixed ABI value.
                        let owned = self.type_registry.and_then(|registry| {
                            registry
                                .owned_variant_discriminant(receiver.ty, None, variant_name)
                                .or_else(|| registry.owned_variant_discriminant(effective_ty, None, variant_name))
                        });
                        let disc = owned.unwrap_or_else(|| {
                            if self.receiver_is_builtin_result_or_option(receiver.ty, Some(effective_ty)) {
                                Self::enum_variant_discriminant(variant_name)
                            } else {
                                crate::hir::name_only_variant_discriminant("mir is_ok/is_err", variant_name)
                            }
                        });
                        let expected = HirExpr {
                            kind: crate::hir::HirExprKind::Integer(disc),
                            ty: TypeId::I64,
                        };
                        let expected_enum_id = HirExpr {
                            kind: crate::hir::HirExprKind::Integer(0),
                            ty: TypeId::I64,
                        };
                        let args = [receiver.clone(), expected_enum_id, expected];
                        return self.lower_builtin_call_expr("rt_enum_check_variant", &args, TypeId::BOOL);
                    }
                }
                _ => {}
            }
        }

        // `Option<T>.expect(msg)` / `(T?).expect(msg)` / `Result<T, E>.expect(msg)`
        // lowered directly in MIR using only core runtime primitives
        // (`rt_is_some` / `rt_enum_check_variant` + `rt_unwrap_or_self` /
        // `rt_enum_payload` + `rt_panic`). `rt_expect_or_trap` does not exist in
        // the C runtime (`runtime_native.c`), so Cranelift AOT failed to link
        // `rt_expect_or_trap` and LLVM AOT failed with undefined symbol `expect`
        // (seed_aot_optional_unwrap_or_and_expect_wrong_2026-12-24).
        if method == "expect" && args.len() == 1 {
            let effective_ty = receiver_local_ty.unwrap_or(receiver.ty);
            let is_source_opt = self.receiver_is_source_optional(receiver.ty, effective_ty);
            let is_result = !is_source_opt
                && self.type_registry.is_some_and(|registry| {
                    matches!(registry.get(receiver.ty), Some(HirType::Enum { name, .. }) if name == "Result")
                        || matches!(registry.get(effective_ty), Some(HirType::Enum { name, .. }) if name == "Result")
                        || registry.get_type_name(receiver.ty) == Some("Result")
                        || registry.get_type_name(effective_ty) == Some("Result")
                });
            let is_explicit_option = is_source_opt
                || self.type_registry.is_some_and(|registry| {
                    matches!(registry.get(receiver.ty), Some(HirType::Enum { name, .. }) if name == "Option")
                        || matches!(registry.get(effective_ty), Some(HirType::Enum { name, .. }) if name == "Option")
                        || registry.get_type_name(receiver.ty) == Some("Option")
                        || registry.get_type_name(effective_ty) == Some("Option")
                });
            let is_option = is_explicit_option
                || (!is_result && self.receiver_is_builtin_result_or_option(receiver.ty, Some(effective_ty)));
            if is_result || is_option {
                let recv_reg = self.lower_expr(receiver)?;
                let msg_reg = self.lower_expr(&args[0])?;
                let slot_ty = TypeId::ANY;
                let (present, is_res_flag) = if is_result && !is_explicit_option {
                    let owned = self.type_registry.and_then(|registry| {
                        registry
                            .owned_variant_discriminant(receiver.ty, None, "Ok")
                            .or_else(|| registry.owned_variant_discriminant(effective_ty, None, "Ok"))
                    });
                    let disc = owned.unwrap_or_else(|| Self::enum_variant_discriminant("Ok"));
                    let ok = self.with_func(|func, current_block| {
                        let eid = func.new_vreg();
                        let exp = func.new_vreg();
                        let cond = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::ConstInt { dest: eid, value: 0 });
                        block.instructions.push(MirInst::ConstInt { dest: exp, value: disc });
                        block.instructions.push(MirInst::Call {
                            dest: Some(cond),
                            target: crate::mir::effects::CallTarget::from_name("rt_enum_check_variant"),
                            args: vec![recv_reg, eid, exp],
                        });
                        cond
                    })?;
                    (ok, true)
                } else {
                    let ok = self.with_func(|func, current_block| {
                        let cond = func.new_vreg();
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                            dest: Some(cond),
                            target: crate::mir::effects::CallTarget::from_name("rt_is_some"),
                            args: vec![recv_reg],
                        });
                        cond
                    })?;
                    (ok, false)
                };
                let (slot_addr, hit_id, miss_id, merge_id) = self.with_func(|func, current_block| {
                    let idx = func.params.len() + func.locals.len();
                    func.locals.push(MirLocal {
                        name: format!("$expect_val_{idx}"),
                        ty: slot_ty,
                        kind: LocalKind::Local,
                        is_ghost: false,
                    });
                    let addr = func.new_vreg();
                    let hit_id = func.new_block();
                    let miss_id = func.new_block();
                    let merge_id = func.new_block();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index: idx,
                    });
                    block.terminator = Terminator::Branch {
                        cond: present,
                        then_block: hit_id,
                        else_block: miss_id,
                    };
                    (addr, hit_id, miss_id, merge_id)
                })?;
                self.set_current_block(hit_id)?;
                let helper = if is_res_flag {
                    if self.signed_word_lane {
                        "rt_enum_payload_tagged"
                    } else {
                        "rt_enum_payload"
                    }
                } else {
                    "rt_unwrap_or_self"
                };
                self.with_func(|func, current_block| {
                    let payload = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(payload),
                        target: crate::mir::effects::CallTarget::from_name(helper),
                        args: vec![recv_reg],
                    });
                    block.instructions.push(MirInst::Store {
                        addr: slot_addr,
                        value: payload,
                        ty: slot_ty,
                    });
                })?;
                self.finalize_block_jump(merge_id)?;

                self.set_current_block(miss_id)?;
                self.with_func(|func, current_block| {
                    let panic_res = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(panic_res),
                        target: crate::mir::effects::CallTarget::from_name("rt_panic"),
                        args: vec![msg_reg],
                    });
                    block.instructions.push(MirInst::Store {
                        addr: slot_addr,
                        value: panic_res,
                        ty: slot_ty,
                    });
                })?;
                self.finalize_block_jump(merge_id)?;

                self.set_current_block(merge_id)?;
                return self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Load {
                        dest,
                        addr: slot_addr,
                        ty: slot_ty,
                    });
                    dest
                });
            }
        }

        // `Option<T>.map(f)` / `(T?).map(f)` lowered directly in MIR so the
        // payload is decoded according to the callback's parameter type (raw
        // float/bool/int vs tagged text/struct) and the mapped result is
        // re-boxed into a canonical `Option::Some` / `Option::None` — matching
        // `Some(...)` and avoiding the untyped `rt_option_map` ABI mismatch
        // (seed_jit_optional_map_of_present_value_2026-12-24).
        if method == "map" && args.len() == 1 {
            let effective_ty = receiver_local_ty.unwrap_or(receiver.ty);
            let option_payload_ty = [receiver.ty, effective_ty].into_iter().find_map(|ty| {
                let tr = self.type_registry?;
                if let Some(inner) = tr.optional_inner(ty) {
                    return Some(inner);
                }
                if let Some(HirType::Enum { name, variants, .. }) = tr.get(ty) {
                    if name == "Option" {
                        return variants.iter().find_map(|(v, p)| {
                            if v == "Some" {
                                p.as_deref().and_then(|ps| ps.first().copied())
                            } else {
                                None
                            }
                        }).or(Some(TypeId::ANY));
                    }
                }
                None
            });
            if let Some(payload_ty) = option_payload_ty {
                return self.lower_option_map_call(receiver, &args[0], payload_ty);
            }
        }

        // A tuple `.get(constant_index)` is the same positional read as tuple
        // indexing, but the generic dotted-name path emits bare
        // `rt_tuple_get`. That runtime call intentionally returns the stored
        // tagged RuntimeValue, so an i64 sink observed `5 << 3 == 40` rather
        // than 5. Only a non-negative, in-range literal gives us an
        // authoritative per-position type for a heterogeneous tuple; keep
        // dynamic, negative, out-of-range, erased, and non-tuple calls on the
        // existing dispatch/error path. `lower_index_expr` evaluates receiver
        // and index once and applies the shared type-directed unbox tail.
        // See doc/08_tracking/bug/jit_tuple_get_returns_raw_tagged_word_to_i64_sink_2026-08-17.md
        if method == "get" && args.len() == 1 {
            if let crate::hir::HirExprKind::Integer(index) = &args[0].kind {
                if let Ok(index) = usize::try_from(*index) {
                    if let Some(element_ty) = self.tuple_element_type_at(receiver.ty, index) {
                        return self.lower_index_expr(receiver, &args[0], element_ty);
                    }
                }
            }
        }

        // `xs.get(i)` on an array used to be routed through `lower_index_expr`
        // as the SAME read as `xs[i]` (list_get_returns_tag_boxed_value_shifted_left_3_2026-07-28).
        // Owner decision 2026-11-09 (array_get_contract_drift_crypto_2026-10-18):
        // `a.get(i)` returns `T?` on every lane and `a[i]` is the direct form,
        // so array `get` now takes exactly the `at` path -- HIR types it as
        // `T?` (hir/lower/expr/mod.rs, the `"at" | "get"` arm) and the generic
        // dispatch below reaches the receiver-dispatched `rt_get`, which
        // returns a real `Option` whose payload the `Some(v)` binding unboxes
        // through the typed `rt_enum_payload` gate. Dict receivers keep their
        // own Option path further down.

        // `d.get(k)` on a Dict<K, V> is the SAME read as `d[k]`, but the
        // generic dotted-name/dynamic-dispatch path emitted a bare
        // `MethodCallStatic` -> `rt_index_get` with NO UnboxInt on the result
        // at all — `Dict.get` never unboxed. `d[k]` was always correct
        // BECAUSE `lower_index_expr` pairs the read with an explicit
        // `UnboxInt` (tag-aware: only shifts a truly-tagged scalar, Task
        // #123). Route `.get(k)` through that exact path, mirroring the
        // `[T].get(i)` fix above. This must land together with the dict
        // LITERAL now boxing its values on write (lowering_expr_collection.rs
        // `lower_dict_expr`): boxing the value without unboxing `.get()` (or
        // vice versa) breaks the OTHER read path — see the comment there.
        // See task: dict_value_read_returns_tag_boxed_word.
        // Policy: `Dict.get` returns `Option<V>` in every engine. HIR types
        // `get` on a typed `Dict<K, V>` receiver (`receiver.ty` itself, the
        // same test as `dict_kv` in hir/lower/expr/mod.rs) as `V?`, so build a
        // canonical Option at runtime: a hit and a miss stay distinguishable
        // (jit_dict_get_option_presence_in_string_interp_2026-11-03). The
        // payload is the stored tagged word, the same shape `Some(v)` boxes.
        if method == "get"
            && args.len() == 1
            && self.type_registry.is_some_and(
                |tr| matches!(tr.get(receiver.ty), Some(HirType::Dict { value, .. }) if *value != TypeId::U64),
            )
        {
            let value_ty = self
                .type_registry
                .and_then(|tr| match tr.get(receiver.ty) {
                    Some(HirType::Dict { value, .. }) => Some(*value),
                    _ => None,
                })
                .unwrap_or(TypeId::ANY);
            let receiver_reg = self.lower_expr(receiver)?;
            let key_reg = self.lower_expr(&args[0])?;
            let boxed_key = self.box_runtime_key_by_hir_type(key_reg, args[0].ty)?;
            return self.lower_dict_get_option(receiver_reg, boxed_key, value_ty);
        }
        if method == "get" && args.len() == 1 && self.receiver_is_dict(receiver, receiver_local_ty) {
            let value_ty = self
                .type_registry
                .and_then(|tr| {
                    tr.get(receiver.ty)
                        .or_else(|| receiver_local_ty.and_then(|ty| tr.get(ty)))
                })
                .and_then(|ty| match ty {
                    HirType::Dict { value, .. } => Some(*value),
                    _ => None,
                })
                .unwrap_or(TypeId::ANY);
            return self.lower_index_expr(receiver, &args[0], value_ty);
        }

        // `xs.get(i)` on an array is decided HERE from the index's HIR type;
        // the backends map the emitted call as-is. Their vreg type maps are
        // lossy (a user method's i64 return, an imported fn's return), and an
        // index that looks untyped there may be raw or tagged
        // (doc/08_tracking/bug/llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md).
        // - int index: `rt_at`, whose index is the RAW i64;
        // - any other index (an untyped or lambda parameter holds a TAGGED
        //   value): `rt_get`, index as-is.
        // An erased receiver is decided in the dynamic-dispatch fallback
        // below, after trait and owner dispatch found no user `get`.
        //
        // `xs.contains(n)` with an int needle: the elements are stored
        // TAGGED, so the needle is boxed here by its HIR type
        // (doc/08_tracking/bug/llvm_array_contains_needle_boxed_by_vreg_type_2026-12-09.md).
        // Other needle types keep the generic path (the float-needle
        // contract differs between the backends).
        let int_needle = |ty: TypeId| {
            matches!(
                ty,
                TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
            )
        };
        if args.len() == 1
            && (method == "get" || (method == "contains" && int_needle(args[0].ty)))
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let arg_ty = args[0].ty;
            let receiver_reg = self.lower_expr(receiver)?;
            let arg_reg = self.lower_expr(&args[0])?;
            let (rt_name, arg_reg) = if method == "contains" {
                ("rt_contains", self.box_runtime_key_by_hir_type(arg_reg, arg_ty)?)
            } else if self.is_int_hir_type(arg_ty) {
                ("rt_at", arg_reg)
            } else {
                ("rt_get", arg_reg)
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name(rt_name),
                    args: vec![receiver_reg, arg_reg],
                });
                dest
            });
        }

        // A typed array's set(index, value) uses the same raw-double write as
        // indexed assignment. Boxing here would allocate a float that a packed
        // destination immediately unboxes. For non-f64-lane typed arrays, box
        // scalar values consistently with `lower_array_insert` and call
        // `rt_array_set(array, raw_index, tagged_value)`.
        if let ("set", [index, item]) = (method, args) {
            if self.is_f64_lane_array(receiver.ty) && index.ty == TypeId::I64 && item.ty == TypeId::F64 {
                let array = self.lower_expr(receiver)?;
                let index = self.lower_expr(index)?;
                let value = self.lower_expr(item)?;
                return self.with_func(|func, current| {
                    let dest = func.new_vreg();
                    func.block_mut(current).unwrap().instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name("rt_typed_f64_set"),
                        args: vec![array, index, value],
                    });
                    dest
                });
            }
            if self.receiver_is_array(receiver, receiver_local_ty) {
                let array = self.lower_expr(receiver)?;
                let idx_reg = self.lower_expr(index)?;
                let idx_reg = self.stamp_unsigned_index(index.ty, idx_reg)?;
                let item_lowered = self.lower_expr(item)?;
                let receiver_elem_ty = [Some(receiver.ty), receiver_local_ty]
                    .into_iter()
                    .flatten()
                    .find_map(|ty| self.type_registry.and_then(|tr| tr.get_array_element(ty)));
                let receiver_elem_f64 = receiver_elem_ty == Some(TypeId::F64);
                let item_reg_raw = if receiver_elem_f64 {
                    self.float_slot_from_int_literal(TypeId::F64, item, item_lowered)?
                } else {
                    item_lowered
                };
                let item_ty = if item_reg_raw != item_lowered { TypeId::F64 } else { item.ty };
                let needs_int_boxing = matches!(
                    item_ty,
                    TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                        | TypeId::BOOL
                );
                let needs_float_boxing = matches!(item_ty, TypeId::F32 | TypeId::F64);
                let item_reg = if item_ty == TypeId::U64
                    && !receiver_elem_ty.is_some_and(Self::is_narrow_int_array_element)
                {
                    self.box_u64_runtime_value(item_reg_raw)?
                } else if item_ty == TypeId::BOOL {
                    self.box_scalar_for_tagged_slot(TypeId::ANY, item_ty, item_reg_raw)?
                } else if needs_int_boxing || needs_float_boxing {
                    let raw_val = if !needs_float_boxing {
                        match receiver_elem_ty {
                            Some(elem_ty) if Self::is_narrow_int_array_element(elem_ty) => {
                                self.narrow_int_for_array_element(elem_ty, item_reg_raw, item_ty)?
                            }
                            _ => item_reg_raw,
                        }
                    } else {
                        item_reg_raw
                    };
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        if needs_float_boxing {
                            block.instructions.push(MirInst::BoxFloat {
                                dest: boxed,
                                value: raw_val,
                            });
                        } else {
                            block.instructions.push(MirInst::BoxInt {
                                dest: boxed,
                                value: raw_val,
                            });
                        }
                        boxed
                    })?
                } else {
                    item_reg_raw
                };
                return self.with_func(|func, current| {
                    let dest = func.new_vreg();
                    func.block_mut(current).unwrap().instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name("rt_array_set"),
                        args: vec![array, idx_reg, item_reg],
                    });
                    dest
                });
            }
        }

        // `d.insert(k, v)` / `d.set(k, v)` on a Dict<K, V> are routed by
        // codegen (codegen/instr/closures_structs.rs `"set" | "insert"`,
        // codegen/llvm/functions.rs `("Dict"|"dict", "set") | (.., "insert")`)
        // onto the SAME `rt_dict_set` runtime symbol the dict LITERAL uses.
        // `rt_dict_set(dict, key, value)` requires TAGGED RuntimeValues for
        // both key and value (see lowering_expr_collection.rs
        // `lower_dict_expr`'s comment) — but the generic dotted-name
        // method-call path below lowers `args` RAW with no boxing, and the
        // codegen routing just forwards those two vregs verbatim as
        // `key_val`/`val_val`. Text keys/values are unaffected (strings are
        // already heap RuntimeValue pointers), which is why
        // `{"a":1}.insert("b",2)` looked correct — but an int KEY stored raw
        // hashes into a different bucket than the boxed key every read path
        // uses, so `{1:10}.insert(2,20)` then `d[2]` silently returned the
        // nil sentinel (3) instead of 20. Emit our own boxed `rt_dict_set`
        // call here, bypassing the generic path entirely, mirroring exactly
        // how `d[k] = v` index-assignment boxes key and value
        // (lowering_stmt.rs `HirExprKind::Index` write arm): box int keys
        // unconditionally, box int values UNLESS the dict's value type is a
        // heap type (struct/enum/etc — boxing a heap pointer would corrupt
        // its tag, task #117); float values are heap-boxed (BoxFloat) under
        // the same `!value_is_heap` guard.
        // See task: dict_insert_integer_key_boxing.
        if (method == "set" || method == "insert")
            && args.len() == 2
            && self.receiver_is_dict(receiver, receiver_local_ty)
        {
            fn needs_int_boxing(t: TypeId) -> bool {
                matches!(
                    t,
                    TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
                )
            }
            let value_is_heap = self
                .type_registry
                .and_then(|tr| {
                    tr.get(receiver.ty)
                        .or_else(|| receiver_local_ty.and_then(|ty| tr.get(ty)))
                })
                .and_then(|ty| match ty {
                    HirType::Dict { value, .. } => Some(*value),
                    _ => None,
                })
                .is_some_and(|t| {
                    t != TypeId::ANY
                        && !matches!(
                            t,
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::U64
                                | TypeId::F32
                                | TypeId::F64
                                | TypeId::BOOL
                        )
                });

            let receiver_reg = self.lower_expr(receiver)?;

            let raw_key_reg = self.lower_expr(&args[0])?;
            let key_reg = self.box_runtime_key_by_hir_type(raw_key_reg, args[0].ty)?;

            let raw_value_reg = self.lower_expr(&args[1])?;
            let raw_value_reg = self.copy_pushed_value_struct_place(raw_value_reg, &args[1])?;
            let dict_float_bits = self
                .type_registry
                .and_then(|tr| tr.get(receiver.ty))
                .and_then(|ty| match ty {
                    crate::hir::HirType::Dict { value: TypeId::F32, .. } => Some(-32i64),
                    crate::hir::HirType::Dict { value: TypeId::F64, .. } => Some(-64i64),
                    _ => None,
                });
            let value_reg = if let (Some(bits), true) = (
                dict_float_bits,
                args[1].ty == TypeId::ANY && self.signed_word_lane,
            ) {
                self.with_func(|func, current_block| {
                    let bits_reg = func.new_vreg();
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt {
                        dest: bits_reg,
                        value: bits,
                    });
                    block.instructions.push(MirInst::Call {
                        dest: Some(boxed),
                        target: crate::mir::effects::CallTarget::from_name("rt_any_cast_float_checked"),
                        args: vec![raw_value_reg, bits_reg],
                    });
                    boxed
                })?
            } else if !value_is_heap && args[1].ty == TypeId::U64 {
                self.box_u64_runtime_value(raw_value_reg)?
            } else if !value_is_heap && needs_int_boxing(args[1].ty) {
                self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BoxInt {
                        dest: boxed,
                        value: raw_value_reg,
                    });
                    boxed
                })?
            } else if !value_is_heap && matches!(args[1].ty, TypeId::F32 | TypeId::F64) {
                // Same lossless heap box as the dict literal
                // (lowering_expr_collection.rs `lower_dict_expr`) and the
                // `d[k] = v` rt_index_set store: a raw f64 word stored into
                // the dict decodes on readback (UnboxFloat ->
                // rt_value_as_float) as a legacy inline TAG_FLOAT, shifting
                // the payload and zeroing the low 3 mantissa bits
                // (`d.insert("k", 0.1)`; `d["k"]` then read
                // 0.09999999999999998).
                self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BoxFloat {
                        dest: boxed,
                        value: raw_value_reg,
                    });
                    boxed
                })?
            } else {
                raw_value_reg
            };

            let target = crate::mir::effects::CallTarget::from_name("rt_dict_set");
            return self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    // rt_dict_set returns an i8 success flag. `.set()` is a
                    // mutating fluent method, so its expression value is the
                    // receiver handle, as it is in the interpreter. Returning
                    // the flag made successful calls look like nil after the
                    // RuntimeValue conversion in the JIT.
                    dest: None,
                    target,
                    args: vec![receiver_reg, key_reg, value_reg],
                });
                receiver_reg
            });
        }

        // A structurally typed Dict has no nominal method owner. Emitting
        // `Dict.contains_key` lets name-based codegen recovery discard that
        // qualifier and bind an unrelated user method. Keep membership on the
        // same key ABI as indexing: tagged integers/booleans, raw float bits.
        if matches!(method, "has" | "has_key" | "contains" | "contains_key")
            && args.len() == 1
            && self.receiver_is_dict(receiver, receiver_local_ty)
        {
            let receiver_reg = self.lower_expr(receiver)?;
            let raw_key_reg = self.lower_expr(&args[0])?;
            // Literal writes, indexing and typed mutation currently preserve
            // raw float keys. Boxing only this read would make those keys miss.
            let float_key = matches!(args[0].ty, TypeId::F32 | TypeId::F64)
                || (args[0].ty == TypeId::ANY && matches!(args[0].kind, HirExprKind::Float(_)));
            let key_reg = if float_key {
                raw_key_reg
            } else {
                self.box_arg_for_any_param(raw_key_reg, &args[0])?
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_contains"),
                    args: vec![receiver_reg, key_reg],
                });
                dest
            });
        }

        // `d.get_or(k, default)` on a Dict<K, V>: return the value if `k` is
        // present, else `default` — mirroring the interpreter's
        // `interpreter_method/collections.rs` "get_or" arm EXACTLY: presence
        // is decided by `map.get(&key)` (a contains-key test), NOT by
        // comparing the stored value against a nil sentinel. A present entry
        // whose value happens to equal the nil-sentinel encoding (3, per the
        // `char_code_at`/`index_of` tag-collision bug class) must still win
        // over `default` — so this lowers to a REAL branch on
        // `rt_dict_contains`, not a "is result == sentinel" check.
        //
        // There is NO `rt_dict_get_or` runtime symbol (verified: absent from
        // both `codegen/runtime_sffi.rs` and `common/src/runtime_symbols.rs`,
        // and the JIT's import-resolution guard in `codegen/jit.rs` demotes
        // the WHOLE module to the interpreter — silently — if any declared
        // import is unresolved). So this expands to two calls that DO already
        // have real runtime symbols: `rt_contains` (same symbol `.has()` /
        // `.contains_key()` already route to, see
        // `codegen/instr/closures_structs.rs` `"contains_key" | "has_key" |
        // "has" => "rt_contains"`) for the presence test, and `rt_index_get`
        // (same symbol `d[k]`/`d.get(k)` use, see `lower_index_expr` above)
        // for the value read — followed by the SAME UnboxInt/UnboxFloat/Cast
        // tail as `d[k]`/`d.get(k)` via `unbox_dict_read_result`, so int/float
        // values are correctly unboxed and heap values pass through verbatim.
        // Both `rt_contains` and `rt_index_get` hash-lookup by the SAME
        // tagged key (`codegen/instr/closures_structs.rs`
        // `box_dict_key = matches!(runtime_func, "rt_index_get" |
        // "rt_dict_remove" | "rt_contains")`), so the int key is boxed ONCE
        // here and the identical boxed vreg is reused for both calls —
        // matching `d[k]`/`.get(k)`'s boxing and avoiding a mismatched-hash
        // miss (task: dict_insert_integer_key_boxing).
        //
        // Receiver and key are each evaluated exactly ONCE (into `receiver_reg`
        // / `key_reg`) and reused across both runtime calls, so a
        // side-effecting receiver/key expression is not evaluated twice.
        if method == "get_or" && args.len() == 2 && self.receiver_is_dict(receiver, receiver_local_ty) {
            use crate::mir::effects::LocalKind;
            use crate::mir::function::MirLocal;

            let value_ty = self
                .type_registry
                .and_then(|tr| {
                    tr.get(receiver.ty)
                        .or_else(|| receiver_local_ty.and_then(|ty| tr.get(ty)))
                })
                .and_then(|ty| match ty {
                    HirType::Dict { value, .. } => Some(*value),
                    _ => None,
                })
                .unwrap_or(TypeId::ANY);

            let receiver_reg = self.lower_expr(receiver)?;

            let raw_key_reg = self.lower_expr(&args[0])?;
            let key_reg = self.box_runtime_key_by_hir_type(raw_key_reg, args[0].ty)?;

            // The interpreter (`interpreter_method/collections.rs` "get_or")
            // evaluates `default` EAGERLY, unconditionally, before checking
            // presence — `eval_arg(args, 1, ...)` runs regardless of hit or
            // miss. Match that exactly: lower `default` here, before the
            // branch, not lazily inside the else-arm (a lazy default would
            // skip a side-effecting default expression on a hit, diverging
            // from the interpreter).
            let default_reg = self.lower_expr(&args[1])?;

            // cond = rt_contains(dict, key) — u8 0/1, coerced by the Branch
            // terminator codegen (codegen/instr/body.rs: brif expects i8).
            let cond_reg = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_contains"),
                    args: vec![receiver_reg, key_reg],
                });
                dest
            })?;

            // Merge-value temp local, same pattern as `lower_if_expr`.
            let temp_local_index = self.with_func(|func, _| {
                let index = func.params.len() + func.locals.len();
                func.locals.push(MirLocal {
                    name: format!("$get_or_merge_{}", index),
                    ty: value_ty,
                    kind: LocalKind::Local,
                    is_ghost: false,
                });
                index
            })?;
            let temp_addr = self.with_func(|func, current_block| {
                let addr = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: temp_local_index,
                });
                addr
            })?;

            let (then_id, else_id, merge_id) = self.with_func(|func, current_block| {
                let then_id = func.new_block();
                let else_id = func.new_block();
                let merge_id = func.new_block();
                let block = func.block_mut(current_block).unwrap();
                block.terminator = crate::mir::Terminator::Branch {
                    cond: cond_reg,
                    then_block: then_id,
                    else_block: else_id,
                };
                (then_id, else_id, merge_id)
            })?;

            // then: present — read + unbox exactly like `d[k]` / `d.get(k)`.
            self.set_current_block(then_id)?;
            let raw_result = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_index_get"),
                    args: vec![receiver_reg, key_reg],
                });
                dest
            })?;
            let then_value = self.unbox_dict_read_result(raw_result, value_ty)?;
            self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Store {
                    addr: temp_addr,
                    value: then_value,
                    ty: value_ty,
                });
            })?;
            self.finalize_block_jump(merge_id)?;

            // else: absent — store the already-evaluated `default_reg`
            // (computed eagerly above, matching the interpreter).
            self.set_current_block(else_id)?;
            self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Store {
                    addr: temp_addr,
                    value: default_reg,
                    ty: value_ty,
                });
            })?;
            self.finalize_block_jump(merge_id)?;

            // merge: load the result.
            self.set_current_block(merge_id)?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Load {
                    dest,
                    addr: temp_addr,
                    ty: value_ty,
                });
                dest
            });
        }

        // === JIT method-dispatch audit batch (jit_method_dispatch_audit_2026-07-29) ===
        // `arr.sum()` on an Array<T>: the interpreter
        // (interpreter_method/collections.rs "sum") and `rt_array_sum`
        // (runtime/src/value/collections.rs) both sum signed and unsigned
        // ints into an Int and promote to a Float when any element is a
        // float. A `[f64]`/`[f32]` receiver unboxes the result as F64 (HIR
        // types it F64); every other receiver as I64. An I64 unbox of the
        // boxed float read the handle as an int:
        // doc/08_tracking/bug/compiled_float_array_sum_reads_boxed_float_as_int_2026-11-24.md
        // `rt_array_sum` already returns a
        // TAG-BOXED int (`RuntimeValue::from_int`), matching what `d[k]`/
        // `.get(k)` return for an Int value, so reuse the same tag-boxing-
        // safe unbox helper `unbox_dict_read_result` (lowering_expr_struct.rs)
        // `get_or` introduced.
        if method == "sum" && args.is_empty() && self.receiver_is_array(receiver, receiver_local_ty) {
            let float_elements = self
                .type_registry
                .and_then(|tr| {
                    tr.get(receiver.ty)
                        .or_else(|| receiver_local_ty.and_then(|ty| tr.get(ty)))
                })
                .is_some_and(|ty| matches!(ty, HirType::Array { element, .. } if matches!(*element, TypeId::F32 | TypeId::F64)));
            let result_ty = if float_elements { TypeId::F64 } else { TypeId::I64 };
            let receiver_reg = self.lower_expr(receiver)?;
            let raw_result = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_sum"),
                    args: vec![receiver_reg],
                });
                dest
            })?;
            return self.unbox_dict_read_result(raw_result, result_ty);
        }

        // `arr.max()` / `arr.min()` on an Array<T>: mirrors the interpreter's
        // "max"/"min" (interpreter_method/collections.rs) exactly —
        // element-wise compare (Int/Float/Str), Nil for an empty array.
        // `rt_array_max`/`rt_array_min` already return the TAG-BOXED stored
        // element (or NIL), same shape as `rt_array_first`/`rt_array_last`/
        // `d[k]` — reuse the same unbox helper, typed by the array's element
        // type (ANY when unknown), matching the `"first" | "last" | "get" |
        // "max" | "min"` table entry in hir/lower/expr/mod.rs.
        if (method == "max" || method == "min")
            && args.is_empty()
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let element_ty = self
                .type_registry
                .and_then(|tr| {
                    tr.get(receiver.ty)
                        .or_else(|| receiver_local_ty.and_then(|ty| tr.get(ty)))
                })
                .and_then(|ty| match ty {
                    HirType::Array { element, .. } => Some(*element),
                    _ => None,
                })
                .unwrap_or(TypeId::ANY);
            let receiver_reg = self.lower_expr(receiver)?;
            let runtime_fn = if method == "max" {
                "rt_array_max"
            } else {
                "rt_array_min"
            };
            let raw_result = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name(runtime_fn),
                    args: vec![receiver_reg],
                });
                dest
            })?;
            return self.unbox_dict_read_result(raw_result, element_ty);
        }

        // `arr.take(n)` / `arr.skip(n)` / `arr.drop(n)` on an Array<T>:
        // mirrors the interpreter's "take" / "skip"|"drop"
        // (interpreter_method/collections.rs) — both clamp to [0, len] and
        // return a NEW array, never mutate the receiver. `rt_array_take`/
        // `rt_array_drop` take a RAW (non-tag-boxed) i64 count — same
        // convention as `rt_array_extend_i64`'s count argument just below —
        // and return a fresh array pointer, which needs no unboxing (arrays
        // are already valid RuntimeValue pointers, matching `"slice" |
        // "filter" | "map"` in hir/lower/expr/mod.rs). Known divergence,
        // documented not fixed: for a NEGATIVE `n`, the interpreter's
        // `eval_arg_usize` casts `i64 as usize`, wrapping to a huge value (so
        // `take(-1)` behaves like "take all" and `skip(-1)` like "skip
        // nothing"), while `rt_array_take`/`rt_array_drop` clamp negative `n`
        // to 0 (so `take(-1)` returns empty and `skip(-1)` returns
        // everything) — the exact opposite. Non-negative `n` (the
        // overwhelmingly common case) matches exactly.
        if matches!(method, "take" | "skip" | "drop")
            && args.len() == 1
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let receiver_reg = self.lower_expr(receiver)?;
            let n_reg = self.lower_expr(&args[0])?;
            let runtime_fn = if method == "take" {
                "rt_array_take"
            } else {
                "rt_array_drop"
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name(runtime_fn),
                    args: vec![receiver_reg, n_reg],
                });
                dest
            });
        }

        // `d.entries()` / `d.items()` on a Dict<K, V>: mirrors the
        // interpreter's "entries"|"items" (interpreter_method/collections.rs)
        // — an array of (key, value) tuples. `rt_dict_entries` (runtime/src/
        // value/dict.rs) already exists and already had a linker manifest
        // entry (common/src/runtime_symbols.rs, "for-in iteration over
        // dicts/arrays") but was never declared in the codegen SFFI table
        // (codegen/runtime_sffi.rs) or wired to a dispatch arm, so it fell
        // through to `rt_method_not_found`. Returns a fresh array pointer —
        // no unboxing needed, matching the existing `"items" | "entries" =>
        // Some(TypeId::ANY)` table entry in hir/lower/expr/mod.rs. Both
        // engines return entries in INSERTION order (`dict_entries_ordered` /
        // `RuntimeDict` insertion stamps).
        // `items` was originally left out of this `if` (only `entries` was
        // checked) even though the HIR type-inference table above already
        // treats them as aliases — that gap is
        // doc/08_tracking/bug/dict_items_for_loop_destructure_and_jit_missing_2026-09-12.md
        // defect 2: `d.items()` fell through to `rt_method_not_found` under
        // the default JIT while `d.entries()` (the exact same runtime call)
        // already worked.
        if matches!(method, "entries" | "items")
            && args.is_empty()
            && self.receiver_is_dict(receiver, receiver_local_ty)
        {
            let receiver_reg = self.lower_expr(receiver)?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_dict_entries"),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // Empty needles match every Unicode scalar boundary, including the end.
        // Both runtime count and split have different empty-delimiter contracts.
        if method == "count" && args.len() == 1 && receiver_local_ty.unwrap_or(receiver.ty) == TypeId::STRING {
            let receiver_reg = self.lower_expr(receiver)?;
            let needle_reg = self.lower_expr(&args[0])?;
            let unshadowed = !self.borrow_summary.shadows("count")
                && !TEXT_HASH_OWNERS
                    .iter()
                    .any(|owner| self.function_param_types.contains_key(&format!("{owner}.count")));
            // Todo 1125: neither `rt_string_count` nor `rt_string_split` retains
            // the needle, so a fresh text argument nothing else holds dies here.
            let drop_needle = unshadowed
                && needle_reg != receiver_reg
                && self.is_owned_fresh_text(&args[0], needle_reg);
            let direct = unshadowed && self.fresh_text_runtime_result_ok("rt_string_count");
            let release = drop_needle
                && self.fresh_text_runtime_result_ok("rt_string_len")
                && (direct || self.fresh_text_runtime_result_ok("rt_string_split"));
            return self.lower_text_count(receiver_reg, needle_reg, direct, release);
        }

        if method == "count" && self.receiver_is_array(receiver, receiver_local_ty) {
            if args.len() != 1 {
                return Err(MirLowerError::Unsupported(
                    "type error: count takes a predicate function; pass a function such as `\\x: x == value`"
                        .to_string(),
                ));
            }
            let arg_is_callable = matches!(args[0].kind, HirExprKind::Lambda { .. })
                || self.type_registry.is_some_and(|reg| {
                    matches!(
                        reg.get(args[0].ty),
                        Some(HirType::Function { .. } | HirType::Any)
                    )
                });
            if !arg_is_callable {
                return Err(MirLowerError::Unsupported(
                    "type error: count takes a predicate function, not a value; pass a function such as `\\x: x == value`"
                        .to_string(),
                ));
            }
        }

        // `s.appended(x)` / `s.prepended(x)` on a String: the interpreter
        // (interpreter_method/string.rs "appended"/"prepended") is exactly
        // `concat(s, x)` / `concat(x, s)` — `rt_string_concat` (runtime/
        // src/value/collections.rs) already exists and already backs the
        // `"concat"` method (see codegen/instr/methods.rs), so this is just a
        // second dispatch-arm name over the same existing call with the
        // operand order swapped for `prepended`. Confirmed live before this
        // fix: JIT `[jit-addr]` + `Function 'str.appended'/'str.prepended'
        // not found`; interpreter `"abc".appended("d")` == `"abcd"`,
        // `"abc".prepended("z")` == `"zabc"`. Result is a fresh string
        // pointer — no unboxing needed (strings are already valid
        // RuntimeValue pointers, same as arrays).
        if matches!(method, "appended" | "prepended")
            && args.len() == 1
            && receiver_local_ty.unwrap_or(receiver.ty) == TypeId::STRING
        {
            let receiver_reg = self.lower_expr(receiver)?;
            let arg_reg = self.lower_expr(&args[0])?;
            let (left, right) = if method == "appended" {
                (receiver_reg, arg_reg)
            } else {
                (arg_reg, receiver_reg)
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_string_concat"),
                    args: vec![left, right],
                });
                dest
            });
        }

        // `arr.insert(idx, item)` changes the array in place, as `push` does,
        // so a field or an element keeps it too; `idx > len` changes nothing
        // (`rt_array_insert`). Its value is a copy of the array after the
        // change, as in the interpreter; a statement skips the copy
        // (`lower_array_insert`).
        if method == "insert" && args.len() == 2 && self.receiver_is_array(receiver, receiver_local_ty) {
            let receiver_reg = self.lower_array_insert(receiver, args, receiver_local_ty)?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_copy"),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // === JIT method-dispatch audit batch 2 (jit_method_dispatch_audit_2026-07-29,
        // lane DISPATCH2) === `arr.copy()` / `arr.clone()` on an Array<T>: the
        // interpreter (interpreter_method/collections.rs `"copy" | "clone"`)
        // returns a shallow copy — never mutates the receiver.
        // `rt_array_copy` (runtime/src/value/collections.rs) already exists
        // and already had a linker manifest entry but no dispatch arm here,
        // so it fell through to `rt_method_not_found`. Returns a fresh array
        // pointer of the SAME element type as the receiver — no unboxing
        // needed, matching the `"slice" | "filter" | "map" =>
        // Some(receiver.ty)` table entry in hir/lower/expr/mod.rs.
        if matches!(method, "copy" | "clone") && args.is_empty() && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let receiver_reg = self.lower_expr(receiver)?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_copy"),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // `arr.unique()` / `arr.sorted()` / `arr.reversed()` on an Array<T>:
        // all three are the interpreter's non-mutating "return a NEW array"
        // siblings of `sort`/`reverse` (which already work OK per the audit —
        // those mutate in place). `rt_array_unique`/`rt_array_sorted`/
        // `rt_array_reversed` (runtime/src/value/collections.rs) already
        // exist, unused by any dispatch arm. Same shape as `arr.copy()` just
        // above — fresh array pointer, same element type, no unboxing.
        if matches!(method, "unique" | "sorted" | "reversed")
            && args.is_empty()
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let receiver_reg = self.lower_expr(receiver)?;
            let runtime_fn = match method {
                "unique" => "rt_array_unique",
                "sorted" => "rt_array_sorted",
                _ => "rt_array_reversed",
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name(runtime_fn),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // `arr.sort_desc()` on an Array<T>: the interpreter
        // (interpreter_method/collections.rs "sort_desc") builds a brand-new
        // `Vec` via `.to_vec()` then `sort_by` with reversed comparators —
        // same non-mutating "return a NEW array" shape as `unique`/`sorted`/
        // `reversed` just above, NOT the in-place mutation `array.fill` was
        // skipped for. `rt_array_sort_desc` (runtime/src/value/
        // collections.rs) is NOT 1:1 here: it sorts+reverses the receiver
        // ARRAY IN PLACE and returns a bool (mirrors `rt_array_reverse`'s
        // shape, not `rt_array_reversed`'s), which would silently mutate the
        // caller's array — the exact same mismatch class the guide's
        // `array.fill` skip note describes. Confirmed live: JIT
        // `[jit-addr]` + `Function 'Array.sort_desc' not found`; interpreter
        // on `[3,1,2].sort_desc()` returns a NEW `[3, 2, 1]` and leaves the
        // original binding usable. Fix: compose two EXISTING non-mutating
        // calls already used by the arm above — `rt_array_sorted` (ascending
        // copy) then `rt_array_reversed` (descending copy of that) — giving
        // the same descending-sorted NEW array with zero new runtime Rust.
        if method == "sort_desc" && args.is_empty() && self.receiver_is_array(receiver, receiver_local_ty) {
            let receiver_reg = self.lower_expr(receiver)?;
            return self.with_func(|func, current_block| {
                let sorted = func.new_vreg();
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(sorted),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_sorted"),
                    args: vec![receiver_reg],
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_reversed"),
                    args: vec![sorted],
                });
                dest
            });
        }

        // `arr.zip(other)` on an Array<T>: the interpreter
        // (interpreter_method/collections.rs "zip") pairs elements
        // pointwise into `(a, b)` tuples, truncated to the shorter array's
        // length. `rt_array_zip` (runtime/src/value/collections.rs) already
        // exists, takes both arrays directly and returns a fresh
        // array-of-tuples pointer — no unboxing needed, same shape as
        // `rt_array_copy`/`rt_array_flatten` above. Known open gap (NOT
        // fixed here, out of this lane's file-ownership scope): the
        // resulting tuples share the same JIT nested-tuple Display gap as
        // `array.enumerate` (jit_method_dispatch_audit_2026-07-29) — `len()`
        // and indexed element access are correct, only `print()`/
        // `to_string()` on an individual tuple element is affected.
        if method == "zip" && args.len() == 1 && self.receiver_is_array(receiver, receiver_local_ty) {
            let receiver_reg = self.lower_expr(receiver)?;
            let other_reg = self.lower_expr(&args[0])?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_zip"),
                    args: vec![receiver_reg, other_reg],
                });
                dest
            });
        }

        // `arr.flatten()` on an Array<Array<T>>: the interpreter's
        // (interpreter_method/collections.rs) one-level flatten.
        // `rt_array_flatten` already exists; result element type is not
        // statically resolvable from the outer array's declared type in
        // general (nested arrays are frequently ANY-typed), so this is typed
        // ANY in hir/lower/expr/mod.rs — matching the existing `"items" |
        // "entries" => Some(TypeId::ANY)` precedent for a dynamically-shaped
        // result.
        if method == "flatten" && args.is_empty() && self.receiver_is_array(receiver, receiver_local_ty) {
            let receiver_reg = self.lower_expr(receiver)?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_flatten"),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // `arr.all_truthy()` / `arr.any_truthy()` on an Array<T>: the
        // interpreter (interpreter_method/collections.rs) checks truthiness
        // with no predicate lambda (the lambda-taking `all`/`any` are a
        // separate, out-of-scope DEMOTED class per the audit).
        // `rt_array_all_truthy`/`rt_array_any_truthy` already return a raw
        // (non-tag-boxed) `i64` 0/1 — same raw-representation contract as
        // `index_of`'s raw i64, which needs no manual boxing in this arm
        // because the HIR result type (`TypeId::BOOL` here, added to
        // hir/lower/expr/mod.rs) drives the generic downstream int/bool
        // boxing at the print/use site.
        if matches!(method, "all_truthy" | "any_truthy")
            && args.is_empty()
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let receiver_reg = self.lower_expr(receiver)?;
            let runtime_fn = if method == "all_truthy" {
                "rt_array_all_truthy"
            } else {
                "rt_array_any_truthy"
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name(runtime_fn),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // `arr.count_of(needle)` on an Array<T>: the interpreter
        // (interpreter_method/collections.rs "count_of") counts elements
        // equal to `needle`. `rt_array_count` (runtime/src/value/
        // collections.rs) already exists and compares via `rt_value_eq`,
        // which expects the `needle` argument in the SAME tag-boxed
        // representation as stored array elements — so `needle` needs the
        // identical int/float box-before-call step `arr.insert(idx, item)`
        // above already applies to its inserted item.
        if method == "count_of" && args.len() == 1 && self.receiver_is_array(receiver, receiver_local_ty) {
            let receiver_reg = self.lower_expr(receiver)?;
            let needle_reg_raw = self.lower_expr(&args[0])?;
            let needle_ty = args[0].ty;
            let needs_needle_int_boxing = matches!(
                needle_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::BOOL
            );
            let needs_needle_float_boxing = matches!(needle_ty, TypeId::F32 | TypeId::F64);
            let needle_reg = if needle_ty == TypeId::U64 {
                self.box_u64_runtime_value(needle_reg_raw)?
            } else if needs_needle_int_boxing || needs_needle_float_boxing {
                let use_float = needs_needle_float_boxing;
                self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    if use_float {
                        block.instructions.push(MirInst::BoxFloat {
                            dest: boxed,
                            value: needle_reg_raw,
                        });
                    } else {
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed,
                            value: needle_reg_raw,
                        });
                    }
                    boxed
                })?
            } else {
                needle_reg_raw
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_count"),
                    args: vec![receiver_reg, needle_reg],
                });
                dest
            });
        }

        // rt_array_push returns bool, not a new pointer — no store-back needed.
        let _receiver_local_index: Option<usize> = None;

        let receiver_is_string = receiver.ty == TypeId::STRING || receiver_local_ty == Some(TypeId::STRING);
        if receiver_is_string {
            let unary_runtime = match (method, args.len()) {
                ("trim", 0) => Some("rt_string_trim"),
                ("lower" | "to_lower", 0) => Some("rt_string_to_lower"),
                ("upper" | "to_upper", 0) => Some("rt_string_to_upper"),
                _ => None,
            };
            if let Some(runtime_name) = unary_runtime {
                let dest =
                    self.lower_builtin_call_expr(runtime_name, std::slice::from_ref(receiver), TypeId::STRING)?;
                // Todo 1125: a fresh string or the shared "" (see
                // `array_move::is_fresh_text_method`) -- unless a co-compiled
                // definition of that name (the pure-Simple runtime's
                // `core_string.spl` returns an empty receiver itself) could
                // be what the call binds to.
                if self.fresh_text_runtime_result_ok(runtime_name) {
                    self.fresh_text_call_regs.insert(dest);
                }
                return Ok(dest);
            }

            // Todo 1125: `s.replace(a, b)` with text pattern and replacement,
            // JIT release lane only. `rt_string_replace` always returns a
            // string of its own for a text receiver, so the result is
            // confirmed here instead of leaving it to codegen's by-name
            // dispatch. Refused (old route, unconfirmed) when a co-compiled
            // function could be what `replace` or the runtime name binds to.
            if method == "replace"
                && args.len() == 2
                && args[0].ty == TypeId::STRING
                && args[1].ty == TypeId::STRING
                && self.fresh_text_runtime_result_ok("rt_string_replace")
                && !self.borrow_summary.shadows("replace")
                && !TEXT_HASH_OWNERS
                    .iter()
                    .any(|owner| self.function_param_types.contains_key(&format!("{owner}.replace")))
            {
                // Lowered in place (not through a cloned argument list): the
                // receiver's own expression is what a fresh-receiver drop
                // keys on (`fresh_text_receiver`).
                let receiver_reg = self.lower_expr(receiver)?;
                let pattern_reg = self.lower_expr(&args[0])?;
                let replacement_reg = self.lower_expr(&args[1])?;
                // Todo 1125: `rt_string_replace` copies pattern and
                // replacement into the new string and retains neither.
                let drop_pattern = pattern_reg != receiver_reg && self.is_owned_fresh_text(&args[0], pattern_reg);
                let drop_replacement = replacement_reg != receiver_reg
                    && replacement_reg != pattern_reg
                    && self.is_owned_fresh_text(&args[1], replacement_reg);
                let dest = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::effects::CallTarget::from_name("rt_string_replace"),
                        args: vec![receiver_reg, pattern_reg, replacement_reg],
                    });
                    if drop_pattern {
                        block.instructions.push(MirInst::Drop {
                            value: pattern_reg,
                            ty: TypeId::STRING,
                        });
                    }
                    if drop_replacement {
                        block.instructions.push(MirInst::Drop {
                            value: replacement_reg,
                            ty: TypeId::STRING,
                        });
                    }
                    dest
                })?;
                self.fresh_text_call_regs.insert(dest);
                return Ok(dest);
            }

            // Canonical substring ABI: rt_slice_text_bytes(text, start, end, 1),
            // BYTE offsets (owner decision 2026-11-07). The one-bound form
            // passes i64::MAX, which the runtime clamps to `byte_len()`
            // (`rt_len` counts code points and would cut non-ASCII text
            // short); the two-bound form forwards its explicit end. This is
            // STRING-gated so a user type declaring `substring` remains a
            // direct user-method call.
            if method == "substring" && matches!(args.len(), 1 | 2) {
                let receiver_reg = self.lower_expr(receiver)?;
                let start_reg = self.lower_expr(&args[0])?;
                let end_reg = if args.len() == 2 {
                    self.lower_expr(&args[1])?
                } else {
                    self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        func.block_mut(current_block)
                            .unwrap()
                            .instructions
                            .push(MirInst::ConstInt { dest, value: i64::MAX });
                        dest
                    })?
                };
                // The slice ABI takes raw byte offsets. Untyped lambda
                // parameters carry tagged integers, just as at a declared
                // i64 call boundary. Leave the implicit open end untouched.
                let mut bounds = [start_reg, end_reg];
                self.coerce_args_for_param_slots(&[TypeId::I64; 2], args, &mut bounds[..args.len()], false)?;
                let [start_reg, end_reg] = bounds;
                let step_reg = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block)
                        .unwrap()
                        .instructions
                        .push(MirInst::ConstInt { dest, value: 1 });
                    dest
                })?;
                // Todo 1125: in the JIT release lane use the always-copying
                // `rt_string_slice_fresh` (never returns its receiver for
                // `substring(0)`) so the result can be owned and released like
                // `trim` / `replace`. AOT keeps `rt_slice_text_bytes`.
                let owned_slice = self.block_array_release
                    && self.fresh_text_runtime_result_ok("rt_string_slice_fresh")
                    && self.fresh_text_runtime_result_ok("rt_slice_text_bytes")
                    && !self.borrow_summary.shadows("substring");
                let runtime_name = if owned_slice {
                    "rt_string_slice_fresh"
                } else {
                    "rt_slice_text_bytes"
                };
                let dest = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::effects::CallTarget::from_name(runtime_name),
                        args: vec![receiver_reg, start_reg, end_reg, step_reg],
                    });
                    dest
                })?;
                self.with_func(|func, _| func.builtin_text_slices.insert(dest))?;
                if owned_slice {
                    self.fresh_text_call_regs.insert(dest);
                }
                return Ok(dest);
            }
        }

        let mut receiver_reg = self.lower_expr(receiver)?;
        let mut arg_regs = Vec::new();
        for arg in args {
            arg_regs.push(self.lower_expr(arg)?);
        }
        // Integer `n.max(k)` / `n.min(k)` / `n.clamp(lo, hi)` compare RAW
        // words, and HIR types the result as the receiver's int type. An
        // untyped argument holds a TAGGED word, so `3.max(k)` with k = 8
        // returned 64. Decode it to the receiver's int type first, as a call
        // into a declared scalar parameter does.
        if matches!(method, "max" | "min" | "clamp") && self.is_int_hir_type(receiver.ty) {
            let params = vec![receiver.ty; args.len()];
            self.coerce_args_for_param_slots(&params, args, &mut arg_regs, false)?;
        }

        // Function-valued struct field invoked with method syntax:
        // `port.run_fn(args)` where `struct BackendPort { run_fn: any }` holds a
        // lambda. Name-based method resolution cannot find a function called
        // "BackendPort.run_fn" and codegen would emit rt_function_not_found at
        // runtime (stage4 phase5:mode_dispatch failure, 2026-06-10). Lower it
        // as FieldGet (sequential i*8 layout, same as lowering_expr_struct) +
        // IndirectCall through the closure value instead.
        if let Some(registry) = self.type_registry {
            let field_hit = [Some(receiver.ty), receiver_local_ty]
                .into_iter()
                .flatten()
                .find_map(|t| match registry.get(t) {
                    Some(HirType::Struct { fields, .. }) => fields
                        .iter()
                        .enumerate()
                        .find(|(_, (n, _))| n == method)
                        .map(|(i, (_, fty))| (t, i, *fty)),
                    _ => None,
                });
            if let Some((owner_ty, field_index, field_ty)) = field_hit {
                let field_signature = match registry.get(field_ty) {
                    Some(HirType::Function { params, ret }) => Some((params.clone(), *ret)),
                    _ => None,
                };
                let is_callable_field = field_ty == TypeId::ANY || field_signature.is_some();
                if is_callable_field {
                    // Declared only for a function-typed field; an `any` field
                    // carries no signature at all.
                    let signature_declared = field_signature.is_some();
                    let (param_types, return_type) =
                        field_signature.unwrap_or_else(|| (vec![TypeId::ANY; args.len()], TypeId::ANY));
                    self.coerce_args_for_param_slots(&param_types, args, &mut arg_regs, false)?;
                    let owner_name = self
                        .type_registry
                        .and_then(|registry| registry.get_type_name(owner_ty))
                        .map(str::to_owned);
                    // Native-project lowering replaces this with an
                    // authoritative module-qualified layout decision.
                    let owner_has_vtable = None;
                    return self.with_func(|func, current_block| {
                        let fval = func.new_vreg();
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::FieldGet {
                            dest: fval,
                            object: receiver_reg,
                            owner_name,
                            owner_has_vtable,
                            byte_offset: (field_index as u32) * 8,
                            field_type: field_ty,
                        });
                        block.instructions.push(MirInst::IndirectCall {
                            dest: Some(dest),
                            callee: fval,
                            param_types,
                            return_type,
                            args: arg_regs.clone(),
                            effect: crate::mir::effects::Effect::Io,
                            signature_declared,
                        });
                        dest
                    });
                }
            }
        }

        if method == "char_code_at"
            && args.len() == 1
            && (receiver.ty == TypeId::STRING || receiver_local_ty == Some(TypeId::STRING))
        {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_string_char_code_at"),
                    args: vec![receiver_reg, arg_regs[0]],
                });
                dest
            });
        }

        // `byte_at` is BYTE-indexed, unlike `char_code_at` which is
        // CHARACTER-indexed -- they deliberately diverge on non-ASCII text
        // (`"café,".byte_at(3)` is 195, the 0xC3 lead byte; `char_code_at(3)`
        // is 233 for 'é'). Must route to its own runtime primitive rather
        // than reusing `rt_string_char_code_at`, or byte-framing callers
        // (e.g. `browser_renderer_protocol.spl` scanning for byte 10/44)
        // desync on the first multi-byte codepoint.
        if method == "byte_at"
            && args.len() == 1
            && (receiver.ty == TypeId::STRING || receiver_local_ty == Some(TypeId::STRING))
        {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_string_byte_at"),
                    args: vec![receiver_reg, arg_regs[0]],
                });
                dest
            });
        }

        // Dict owns a distinct length layout in each runtime. The generic
        // LLVM length fast path only handles strings/arrays, so preserve the
        // structural receiver and call the existing Dict owner directly.
        if matches!(method, "len" | "length") && args.is_empty() && self.receiver_is_dict(receiver, receiver_local_ty) {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_dict_len"),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        if method == "len" && args.is_empty() && self.receiver_is_array(receiver, receiver_local_ty) {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_array_len"),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // A tuple `.len()` otherwise lowers to the undefined `Tuple.len`, which
        // the JIT answered with -1 (a u64 loop bounded by it never ended).
        // Bug: seed_jit_len_bound_proof_accepts_non_array_receiver_2026-11-27
        if method == "len" && args.is_empty() && self.receiver_is_tuple(receiver, receiver_local_ty) {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_tuple_len"),
                    args: vec![receiver_reg],
                });
                dest
            });
        }

        // `first` / `last` / `pop` hand back an array SLOT verbatim, and array
        // slots hold tag-boxed values (`rt_value_int(v) == v << 3`). The generic
        // dotted-name path fed that tagged word straight into an int-typed VReg,
        // so on the JIT every `[i64].first()/.last()/.pop()` read exactly 8x too
        // large — silently, exit 0. The `arr[i]` path is correct precisely
        // because IndexGet is always paired with an explicit `UnboxInt` (see
        // `compile_index_get`: codegen deliberately returns the RuntimeValue raw
        // and leaves type-specific unboxing to MIR). Restore that pairing here.
        // Only native scalar element types unbox; text/struct/array elements are
        // already valid RuntimeValue pointers and must pass through untouched.
        // `remove(index)` joins this family: it hands back an array SLOT verbatim
        // (the removed element), so it needs the identical UnboxInt/UnboxFloat
        // pairing. It differs only in taking ONE argument, hence the arity test
        // below is per-method rather than a blanket `args.is_empty()`.
        // Symptom when this is missing, measured on `[10,20,30].remove(1)` typed
        // `[i64]`: `160` instead of `20` — exactly 8x, the `v << 3` int tag still
        // attached. Typing `remove` in the HIR table alone is NOT sufficient; the
        // HIR type is what SELECTS this unbox, and without the unbox the tagged
        // word flows into an int-typed VReg.
        // doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
        let is_slot_yielding_accessor =
            (args.is_empty() && matches!(method, "first" | "last" | "pop")) || (args.len() == 1 && method == "remove");
        if is_slot_yielding_accessor {
            let element_ty = self
                .type_registry
                .and_then(|tr| {
                    tr.get(receiver.ty)
                        .or_else(|| receiver_local_ty.and_then(|ty| tr.get(ty)))
                })
                .and_then(|ty| match ty {
                    HirType::Array { element, .. } => Some(*element),
                    _ => None,
                });
            if let Some(element_ty) = element_ty {
                let rt_name = match method {
                    "first" => "rt_array_first",
                    "last" => "rt_array_last",
                    "remove" => "rt_array_remove",
                    _ => "rt_array_pop",
                };
                let needs_int_unbox = matches!(
                    element_ty,
                    TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                        | TypeId::BOOL
                );
                let needs_float_unbox = matches!(element_ty, TypeId::F32 | TypeId::F64);
                // HIR typed the call `T?`: the reader tests for presence, so
                // build the Option from the slot before the scalar unbox loses
                // the difference between nil and 3.
                if args.is_empty()
                    && (needs_int_unbox || needs_float_unbox)
                    && self.type_registry.is_some_and(|tr| {
                        tr.optional_inner(expr_ty).is_some()
                            || matches!(tr.get(expr_ty), Some(HirType::Enum { name, .. }) if name == "Option")
                    })
                {
                    let is_flat = self.type_registry.is_some_and(|tr| tr.optional_inner(expr_ty).is_some());
                    // A packed `[u64]` hands its word out as a signed integer.
                    if element_ty == TypeId::U64 && is_flat && self.signed_word_lane {
                        return self.lower_raw_array_accessor(receiver_reg, method, TypeId::U64, TypeId::ANY);
                    }
                    // The slot word of an integer or bool is already what a
                    // `T?` holds: the tagged value, or nil. An Option around it
                    // would be made in every loop pass and never freed. A float
                    // still gets one where it escapes: `expect` and `map`
                    // misread a bare float.
                    // An erased `A?` place reads the tagged word of any type.
                    if self.type_registry.is_some_and(|tr| {
                        tr.optional_inner(expr_ty).is_some_and(|inner| needs_int_unbox || inner == TypeId::ANY)
                    }) {
                        return self.with_func(|func, current_block| {
                            let stored = func.new_vreg();
                            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                                dest: Some(stored),
                                target: crate::mir::effects::CallTarget::from_name(rt_name),
                                args: vec![receiver_reg],
                            });
                            stored
                        });
                    }
                    // The merge slot has the type of the optional, so that
                    // `float_option_inline` keeps it as a (tag, bits) pair and
                    // makes the Option only where the value leaves the function.
                    let slot_ty = if self
                        .type_registry
                        .is_some_and(|tr| crate::mir::float_option_inline::is_f64_option_type(tr, expr_ty))
                    {
                        expr_ty
                    } else {
                        TypeId::ANY
                    };
                    if element_ty == TypeId::F64 && slot_ty != TypeId::ANY && self.signed_word_lane {
                        return self.lower_raw_array_accessor(receiver_reg, method, TypeId::F64, slot_ty);
                    }
                    let (stored, present) = self.with_func(|func, current_block| {
                        let stored = func.new_vreg();
                        let present = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(stored),
                            target: crate::mir::effects::CallTarget::from_name(rt_name),
                            args: vec![receiver_reg],
                        });
                        block.instructions.push(MirInst::Call {
                            dest: Some(present),
                            target: crate::mir::effects::CallTarget::from_name("rt_is_some"),
                            args: vec![stored],
                        });
                        (stored, present)
                    })?;
                    // Absent, the slot is the nil word, as `None` is: `x != nil` of
                    // an `Option<T>` compares the word.
                    let absent = if slot_ty == TypeId::ANY { stored } else { self.nil_word()? };
                    return self.lower_present_option(present, element_ty, slot_ty, Some(absent), true, |_| Ok(stored));
                }
                if needs_int_unbox || needs_float_unbox {
                    // `remove` passes its index through; the others are nullary.
                    // NOTE the ABI difference: this calls `rt_array_remove`
                    // DIRECTLY, whose index parameter is a RAW native i64 — not
                    // the tag-boxed `RuntimeValue` that the erased-receiver
                    // `rt_collection_remove` dispatcher takes. So no shift is
                    // applied here, and none must be: `arg_regs[0]` is already
                    // an unboxed int in this typed path.
                    let call_args = if method == "remove" {
                        vec![receiver_reg, arg_regs[0]]
                    } else {
                        vec![receiver_reg]
                    };
                    // A checked `.unwrap()` wrapping this accessor must see the
                    // RAW slot: unboxing first turns an absent nil (word 3) into
                    // the native 3 and a present native 3 into a nil, so the
                    // unbox is deferred to the `rt_unwrap_or_trap` builtin site.
                    let defer_unbox = std::mem::replace(&mut self.defer_accessor_unbox, false);
                    return self.with_func(|func, current_block| {
                        let raw_result = func.new_vreg();
                        let unboxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(raw_result),
                            target: crate::mir::effects::CallTarget::from_name(rt_name),
                            args: call_args,
                        });
                        if defer_unbox {
                            return raw_result;
                        }
                        if needs_int_unbox {
                            block.instructions.push(MirInst::UnboxInt {
                                dest: unboxed,
                                value: raw_result,
                            });
                        } else {
                            block.instructions.push(MirInst::UnboxFloat {
                                dest: unboxed,
                                value: raw_result,
                            });
                        }
                        unboxed
                    });
                }
            }
        }

        let is_array_append_method = method == "push" || method == "append";

        if is_array_append_method
            && args.len() == 1
            && matches!(
                args[0].ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
            && [Some(receiver.ty), receiver_local_ty].into_iter().flatten().any(|ty| {
                self.type_registry
                    .and_then(|tr| tr.get(ty))
                    .is_some_and(|t| matches!(t, crate::hir::HirType::Array { element, .. } if *element == TypeId::U8))
            })
        {
            // The typed push stores the argument's low byte. An `ANY` element
            // (`out.push(block_out[k])` with `block_out` from an `[Any]` slot)
            // is a TAGGED word, so the byte stored was the tag word's (104 ->
            // 0x40) and the JIT inflate decoder produced garbage. Decode first.
            let arg_regs = if args[0].ty == TypeId::ANY {
                vec![self.unbox_scalar_for_raw_slot(TypeId::U8, TypeId::ANY, arg_regs[0])?]
            } else {
                arg_regs
            };
            // FAM freestanding push ABI: capture the possibly relocated
            // header and rebind it (see the general rt_array_push site below).
            if self.array_push_returns_header {
                let pushed = self.with_func(|func, current_block| {
                    let pushed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(pushed),
                        target: crate::mir::effects::CallTarget::from_name("rt_typed_bytes_u8_push"),
                        args: vec![receiver_reg, arg_regs[0]],
                    });
                    pushed
                })?;
                self.store_array_push_receiver_back(receiver, pushed)?;
                return Ok(pushed);
            }
            // The push helper returns bool (success), NOT the array. The value of
            // the `arr.push(x)` expression must be the (in-place mutated) array
            // itself, so `arr = arr.push(x)` keeps a valid array pointer instead
            // of overwriting it with `true` (raw 1 == heap-tagged null).
            return self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: crate::mir::effects::CallTarget::from_name("rt_typed_bytes_u8_push"),
                    args: vec![receiver_reg, arg_regs[0]],
                });
                receiver_reg
            });
        }
        if is_array_append_method
            && args.len() == 1
            && args[0].ty == TypeId::U32
            && self
                .type_registry
                .and_then(|tr| tr.get(receiver.ty))
                .is_some_and(|ty| matches!(ty, crate::hir::HirType::Array { element, .. } if *element == TypeId::U32))
        {
            // FAM freestanding push ABI: capture the possibly relocated
            // header and rebind it (see the general rt_array_push site below).
            if self.array_push_returns_header {
                let pushed = self.with_func(|func, current_block| {
                    let pushed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(pushed),
                        target: crate::mir::effects::CallTarget::from_name("rt_typed_words_u32_push"),
                        args: vec![receiver_reg, arg_regs[0]],
                    });
                    pushed
                })?;
                self.store_array_push_receiver_back(receiver, pushed)?;
                return Ok(pushed);
            }
            // Push returns bool — yield the array as the expression value (see above).
            return self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: crate::mir::effects::CallTarget::from_name("rt_typed_words_u32_push"),
                    args: vec![receiver_reg, arg_regs[0]],
                });
                receiver_reg
            });
        }
        if is_array_append_method
            && args.len() == 1
            && args[0].ty == TypeId::U64
            && self
                .type_registry
                .and_then(|tr| tr.get(receiver.ty))
                .is_some_and(|ty| matches!(ty, crate::hir::HirType::Array { element, .. } if *element == TypeId::U64))
        {
            // FAM freestanding push ABI: capture the possibly relocated
            // header and rebind it (see the general rt_array_push site below).
            if self.array_push_returns_header {
                let pushed = self.with_func(|func, current_block| {
                    let pushed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(pushed),
                        target: crate::mir::effects::CallTarget::from_name("rt_typed_words_u64_push"),
                        args: vec![receiver_reg, arg_regs[0]],
                    });
                    pushed
                })?;
                self.store_array_push_receiver_back(receiver, pushed)?;
                return Ok(pushed);
            }
            // Push returns bool — yield the array as the expression value (see above).
            return self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: crate::mir::effects::CallTarget::from_name("rt_typed_words_u64_push"),
                    args: vec![receiver_reg, arg_regs[0]],
                });
                receiver_reg
            });
        }
        if is_array_append_method
            && args.len() == 1
            && (args[0].ty == TypeId::F64 || Self::int_literal_value(&args[0]).is_some())
            && self.is_f64_lane_array(receiver.ty)
        {
            // Packed `[f64]` push of a raw double (`xs.push(3)` pushes the float
            // constant). The lane is off for the FAM push ABI, so the push
            // returns bool and the array is the value.
            let value_reg = self.float_slot_from_int_literal(TypeId::F64, &args[0], arg_regs[0])?;
            return self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: crate::mir::effects::CallTarget::from_name("rt_typed_f64_push"),
                    args: vec![receiver_reg, value_reg],
                });
                receiver_reg
            });
        }

        // Box integer arguments for array .push() — matches IndexGet unbox at line 1236.
        // Without this, wrap_value (no-op) passes raw integers to rt_array_push,
        // but IndexGet + MIR UnboxInt expects tagged (val << 3) values.
        // GATED ON AN ARRAY RECEIVER — same gate `index_of` uses just below.
        // `is_array_append_method` is a NAME test only, so without this gate a
        // user-defined `me append(...)`/`me push(...)` on a plain struct had its
        // FIRST integer argument tag-boxed (`v << 3`) at the call site while the
        // callee read it raw — every such call saw `value * 8`, silently, on the
        // JIT lane only (the tree-walk interpreter was unaffected).
        // See doc/08_tracking/bug/interp_me_method_first_param_times8_conditional_2026-06-29.md.
        if is_array_append_method && !args.is_empty() && self.receiver_is_array(receiver, receiver_local_ty) {
            let push_arg_ty = args[0].ty;
            let receiver_elem_ty = [Some(receiver.ty), receiver_local_ty]
                .into_iter()
                .flatten()
                .find_map(|ty| self.type_registry.and_then(|tr| tr.get_array_element(ty)));
            let receiver_element_is_function =
                self.type_registry.and_then(|tr| tr.get(receiver.ty)).is_some_and(|ty| {
                    if let crate::hir::HirType::Array { element, .. } = ty {
                        self.type_registry
                            .and_then(|tr| tr.get(*element))
                            .is_some_and(|element_ty| matches!(element_ty, crate::hir::HirType::Function { .. }))
                    } else {
                        false
                    }
                });
            let needs_push_boxing = matches!(
                push_arg_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::BOOL
            ) && !receiver_element_is_function;
            // F32/F64 push args must go through BoxFloat (lossless rt_value_float
            // heap box), NOT raw: an untagged double's low mantissa bits read as a
            // runtime tag, so IndexGet's decode zeroed 3 mantissa bits —
            // `p.push(0.1); p[0] == 0.1` was false on the JIT path. Same fix the
            // array-literal lowering already has (lowering_expr_collection.rs).
            // See doc/08_tracking/bug/seed_f64_array_element_precision_mask_2026-07-19.md.
            let needs_push_float_boxing =
                matches!(push_arg_ty, TypeId::F32 | TypeId::F64) && !receiver_element_is_function;
            if push_arg_ty == TypeId::U64
                && !receiver_elem_ty.is_some_and(Self::is_narrow_int_array_element)
            {
                arg_regs[0] = self.box_u64_runtime_value(arg_regs[0])?;
            } else if needs_push_boxing && push_arg_ty == TypeId::BOOL {
                // Array literals and index stores encode typed bools as the
                // canonical tagged bool RuntimeValue. Keep push consistent;
                // BoxInt would encode true/false as integer values instead.
                arg_regs[0] = self.box_scalar_for_tagged_slot(TypeId::ANY, push_arg_ty, arg_regs[0])?;
            } else if needs_push_boxing || needs_push_float_boxing {
                let raw_arg = if !needs_push_float_boxing {
                    match receiver_elem_ty {
                        Some(elem_ty) if Self::is_narrow_int_array_element(elem_ty) => {
                            self.narrow_int_for_array_element(elem_ty, arg_regs[0], push_arg_ty)?
                        }
                        _ => arg_regs[0],
                    }
                } else {
                    arg_regs[0]
                };
                let use_float = needs_push_float_boxing;
                let boxed_arg = self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    if use_float {
                        block.instructions.push(MirInst::BoxFloat {
                            dest: boxed,
                            value: raw_arg,
                        });
                    } else {
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed,
                            value: raw_arg,
                        });
                    }
                    boxed
                })?;
                arg_regs[0] = boxed_arg;
            } else if push_arg_ty == TypeId::ANY
                && !receiver_element_is_function
                && receiver_elem_ty.is_some_and(|et| Self::is_narrow_int_array_element(et) && et != TypeId::U8)
            {
                let elem_ty = receiver_elem_ty.unwrap();
                let unboxed = self.unbox_scalar_for_raw_slot(elem_ty, TypeId::ANY, arg_regs[0])?;
                let narrowed = self.narrow_int_for_array_element(elem_ty, unboxed, TypeId::I64)?;
                arg_regs[0] = self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::BoxInt {
                        dest: boxed,
                        value: narrowed,
                    });
                    boxed
                })?;
            } else {
                arg_regs[0] = self.copy_pushed_value_struct_place(arg_regs[0], &args[0])?;
            }
        }

        // Box forward and reverse array lookup needles for the SAME reason `push` boxes its
        // argument just above: array elements are stored TAG-BOXED (see the
        // array-literal lowering's BoxInt/BoxFloat), and `rt_array_index_of`
        // compares them with `rt_value_eq`. A raw native int needle can never
        // equal a tagged element, so every `[i64].index_of(n)` returned -1 even
        // when the element was present at index 0 — while `[text].index_of(s)`
        // happened to work, because a string argument is already a tagged heap
        // pointer and needs no boxing. Gated on an array receiver so
        // `text.index_of(sub)` (which routes to rt_string_find) is untouched.
        if matches!(method, "index_of" | "last_index_of")
            && args.len() == 1
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let needle_ty = args[0].ty;
            let needs_needle_int_boxing = matches!(
                needle_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::BOOL
            );
            // Floats go through BoxFloat for the same lossless-tagging reason as
            // the push path (an untagged double's low mantissa bits read as a
            // runtime tag).
            let needs_needle_float_boxing = matches!(needle_ty, TypeId::F32 | TypeId::F64);
            if needle_ty == TypeId::U64 {
                arg_regs[0] = self.box_u64_runtime_value(arg_regs[0])?;
            } else if needs_needle_int_boxing && needle_ty == TypeId::BOOL {
                // `rt_index_of` compares the needle against tagged array
                // values, so a typed bool uses the same canonical RuntimeValue
                // tag as array literals and stores (never BoxInt).
                arg_regs[0] = self.box_scalar_for_tagged_slot(TypeId::ANY, needle_ty, arg_regs[0])?;
            } else if needs_needle_int_boxing || needs_needle_float_boxing {
                let raw_arg = arg_regs[0];
                let use_float = needs_needle_float_boxing;
                let boxed_arg = self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    if use_float {
                        block.instructions.push(MirInst::BoxFloat {
                            dest: boxed,
                            value: raw_arg,
                        });
                    } else {
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed,
                            value: raw_arg,
                        });
                    }
                    boxed
                })?;
                arg_regs[0] = boxed_arg;
            }
            // Typed arrays have a dedicated reverse search. Text and erased
            // receivers continue through the receiver-dispatched method ABI.
            if method == "last_index_of" {
                return self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::effects::CallTarget::from_name("rt_array_last_index_of"),
                        args: vec![receiver_reg, arg_regs[0]],
                    });
                    dest
                });
            }
        }

        // `[T].contains(x)` with a float needle: box it like `index_of` above.
        // Codegen (instr/closures_structs.rs, `box_dict_key`) tags only INT
        // needles for `rt_contains`, so a raw f64 reached the runtime as an
        // untagged word and never matched -- `[1.0, 11.0].contains(11.0)` was
        // false while `index_of(11.0)` was 1. Ints stay on the codegen path
        // (boxing here would tag them twice); dict float keys are deliberately
        // raw (see the dict `contains` arm), hence the array-receiver gate. See
        // doc/08_tracking/bug/native_array_contains_f64_needle_unboxed_2026-12-01.md
        if method == "contains"
            && args.len() == 1
            && matches!(args[0].ty, TypeId::F32 | TypeId::F64)
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let raw_arg = arg_regs[0];
            arg_regs[0] = self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::BoxFloat {
                        dest: boxed,
                        value: raw_arg,
                    });
                boxed
            })?;
        }

        // `[T].reduce(init, f)` / `.fold(init, f)`: `rt_array_reduce` seeds the
        // accumulator with `init` and hands it to the closure as a tagged
        // RuntimeValue, so a scalar init is boxed by its static type here, as
        // for an `any` parameter. Raw, `reduce(5.0, ..)` read 5.0's bit
        // pattern as an int and `[i64].reduce(10, ..)` started from a
        // different word; the codegen arg table boxes no reduce argument. See
        // doc/08_tracking/bug/array_reduce_f64_returns_box_bits_native_2026-12-01.md
        let receiver_is_range = matches!(
            &receiver.kind,
            HirExprKind::BuiltinCall { name, .. } if name == "rt_range" || name == "rt_range_inclusive"
        );
        if matches!(method, "reduce" | "fold")
            && args.len() == 2
            && (self.receiver_is_array(receiver, receiver_local_ty) || receiver_is_range)
        {
            arg_regs[0] = self.box_arg_for_any_param(arg_regs[0], &args[0])?;
        }

        // Two-arg string `index_of(needle, start)`: byte-offset search from
        // `start` via the existing `rt_text_find(value, needle, start)`
        // runtime primitive (present in all three runtimes, previously
        // uncalled). This arity had NO lowering anywhere: the call fell
        // through to a static `str.index_of` symbol -> rt_function_not_found
        // at runtime, which printed an error but returned the tagged
        // SPECIAL_ERROR sentinel (27) with exit code 0 — a silent fail-open.
        // Semantics match one-arg `index_of` exactly: byte-indexed, raw i64
        // result, -1 for not-found; start < 0 clamps to 0, start past the end
        // returns -1 (empty needle returns min(start, len)). Gated off arrays
        // so `[T].index_of(v)` above is untouched; the receiver and needle
        // are tagged string handles like the one-arg `rt_index_of` route, and
        // `start` stays a raw i64 as `rt_text_find` expects.
        // `find`/`find_str` are aliases of `index_of` and take the same
        // optional start offset. They previously fell through to the 2-arg
        // `rt_string_find` route, which DROPPED the offset and answered from
        // position 0 without ever failing.
        if matches!(method, "index_of" | "find" | "find_str")
            && args.len() == 2
            && !self.receiver_is_array(receiver, receiver_local_ty)
        {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name("rt_text_find"),
                    args: vec![receiver_reg, arg_regs[0], arg_regs[1]],
                });
                dest
            });
        }

        if is_array_append_method && args.len() == 1 && self.receiver_is_array(receiver, receiver_local_ty) {
            // FAM freestanding push ABI (aarch64/arm32/x86_32 baremetal): the
            // call returns the possibly realloc-moved array HEADER, and the
            // bump heap always moves at grow. That return IS the post-push
            // array value: yield it (so `arr = arr.push(x)` stores the new
            // header) and store it back into the receiver's place (so a bare
            // `arr.push(x)` statement in a loop stops re-pushing the stale
            // pre-grow block — the 16,400-byte-per-push heap leak of
            // doc/08_tracking/bug/array_push_stale_receiver_store_arm64_2026-09-25.md).
            if self.array_push_returns_header {
                let pushed = self.with_func(|func, current_block| {
                    let pushed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(pushed),
                        target: crate::mir::effects::CallTarget::from_name("rt_array_push"),
                        args: vec![receiver_reg, arg_regs[0]],
                    });
                    pushed
                })?;
                self.store_array_push_receiver_back(receiver, pushed)?;
                return Ok(pushed);
            }
            // rt_array_push returns bool (success), NOT the array. The value of
            // the `arr.push(x)` expression must be the (in-place mutated) array
            // itself, so `arr = arr.push(x)` keeps a valid array pointer instead
            // of overwriting it with `true` (raw 1 == heap-tagged null pointer).
            // That exact overwrite corrupted ExprKind.Call payloads built by
            // `args = args.push(CallArg(...))` in flat_ast_bridge_part1 and
            // crashed the stage4 binary in flat_ast_to_module (2026-06-10).
            return self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: crate::mir::effects::CallTarget::from_name("rt_array_push"),
                    args: vec![receiver_reg, arg_regs[0]],
                });
                receiver_reg
            });
        }

        // Array concat answers a new array and leaves its receiver alone, like `+`.
        if method == "concat" && args.len() == 1 && self.receiver_is_array(receiver, receiver_local_ty) {
            // Two lists of one known element type need no check. Freestanding and
            // WASM runtimes do not define the checked entry.
            let types = self.type_registry;
            let element = |ty| match types.and_then(|registry| registry.get(ty)) {
                Some(HirType::Array { element, .. }) if *element != TypeId::ANY => Some(*element),
                _ => None,
            };
            let left = element(receiver.ty).or_else(|| receiver_local_ty.and_then(element));
            let right = element(args[0].ty).or_else(|| self.recover_receiver_type(&args[0]).and_then(element));
            if let Some(elem_ty) = left.filter(|&et| {
                Self::is_narrow_int_array_element(et)
                    && right != Some(et)
                    && matches!(
                        right,
                        Some(
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::U64
                        )
                    )
            }) {
                if !self.array_push_returns_header {
                    let dest = if elem_ty == TypeId::U8 {
                        self.with_func(|func, current_block| {
                            let cap = func.new_vreg();
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::ConstInt { dest: cap, value: 4 });
                            block.instructions.push(MirInst::Call {
                                dest: Some(dest),
                                target: crate::mir::effects::CallTarget::from_name("rt_byte_array_new"),
                                args: vec![cap],
                            });
                            dest
                        })?
                    } else {
                        self.with_func(|func, current_block| {
                            let cap = func.new_vreg();
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::ConstInt { dest: cap, value: 4 });
                            block.instructions.push(MirInst::Call {
                                dest: Some(dest),
                                target: crate::mir::effects::CallTarget::from_name("rt_array_new"),
                                args: vec![cap],
                            });
                            dest
                        })?
                    };
                    self.emit_narrow_int_array_extend(dest, receiver_reg, elem_ty)?;
                    self.emit_narrow_int_array_extend(dest, arg_regs[0], elem_ty)?;
                    return Ok(dest);
                }
            }
            let floats = matches!(left, Some(TypeId::F32 | TypeId::F64));
            let checked = self.signed_word_lane && (left.is_none() || right.is_none() || (floats && left != right));
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let mut call_args = vec![receiver_reg, arg_regs[0]];
                let flag = checked.then(|| func.new_vreg());
                let block = func.block_mut(current_block).unwrap();
                if let Some(flag) = flag {
                    block.instructions.push(MirInst::ConstInt { dest: flag, value: i64::from(floats) });
                    call_args.push(flag);
                }
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name(if checked {
                        "rt_array_concat_checked"
                    } else {
                        "rt_array_concat"
                    }),
                    args: call_args,
                });
                dest
            });
        }

        // Array merge/extend: in-place append the other array's elements
        // (mirrors codegen's `("Array","merge")` arm — rt_array_len + extend).
        // Without this the call falls through to a static `Array.merge` symbol
        // call → rt_function_not_found at runtime. Latent in the compiled path;
        // exposed when adaa700d4e5 routed `run` through JIT/compiled by default.
        if matches!(method, "merge" | "extend")
            && args.len() == 1
            && self.receiver_is_array(receiver, receiver_local_ty)
        {
            let types = self.type_registry;
            let element = |ty| match types.and_then(|registry| registry.get(ty)) {
                Some(HirType::Array { element, .. }) => Some(*element),
                _ => None,
            };
            let dst_element = element(receiver.ty).or_else(|| receiver_local_ty.and_then(element));
            let source_element = element(args[0].ty)
                .or_else(|| self.recover_receiver_type(&args[0]).and_then(element));
            if method == "extend" {
                if matches!(dst_element, Some(TypeId::F32 | TypeId::F64)) {
                    let bits = if dst_element == Some(TypeId::F32) { 32 } else { 64 };
                    if !self.signed_word_lane && dst_element != source_element {
                        return Err(MirLowerError::Unsupported(
                            "floating array extend requires checked element conversion unavailable on this target".into(),
                        ));
                    }
                    if self.signed_word_lane {
                        let word_hint = match source_element {
                            Some(TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64) => -1,
                            Some(TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64) => 1,
                            _ => 0,
                        };
                        return self.with_func(|func, current_block| {
                            let width = func.new_vreg();
                            let hint = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::ConstInt { dest: width, value: bits });
                            block.instructions.push(MirInst::ConstInt { dest: hint, value: word_hint });
                            block.instructions.push(MirInst::Call {
                                dest: None,
                                target: crate::mir::effects::CallTarget::from_name("rt_float_array_extend"),
                                args: vec![receiver_reg, arg_regs[0], width, hint],
                            });
                            receiver_reg
                        });
                    }
                }
            }
            if let Some(elem_ty) = dst_element.filter(|&et| {
                Self::is_narrow_int_array_element(et)
                    && et != TypeId::U8
                    && source_element != Some(et)
                    && matches!(
                        source_element,
                        Some(
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::U64
                        )
                    )
            }) {
                if !self.array_push_returns_header {
                    self.emit_narrow_int_array_extend(receiver_reg, arg_regs[0], elem_ty)?;
                    return Ok(receiver_reg);
                }
            }
            return self.with_func(|func, current_block| {
                let count = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                // Pass -1 ("all elements of src") instead of calling
                // `rt_array_len(arg)` first: the inlined `rt_array_len`
                // dereferences non-pointer tagged ints/bools before
                // `rt_array_extend_i64` can validate and trap.
                block.instructions.push(MirInst::ConstInt { dest: count, value: -1 });
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: crate::mir::effects::CallTarget::from_name("rt_array_extend_i64"),
                    args: vec![receiver_reg, arg_regs[0], count],
                });
                receiver_reg
            });
        }

        // Native scalar conversions must not enter nominal suffix-based method
        // resolution: an unrelated enum method such as SdnValue.to_text can
        // capture a primitive conversion in the native linker. HIR has already
        // canonicalized aliases to their underlying primitive TypeId. Reuse
        // the shared helper to retain each scalar's established representation.
        if args.is_empty()
            && matches!(method, "to_text" | "to_string" | "str")
            && matches!(
                receiver.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::BOOL
                    | TypeId::F32
                    | TypeId::F64
                    | TypeId::CHAR
            )
        {
            return self.emit_to_string(receiver_reg, receiver.ty);
        }

        // Builtin primitive .to_string()/.to_text()/.str() routes to
        // rt_to_string, which expects a tagged RuntimeValue receiver rather than
        // a raw native scalar.
        //
        // Native `u64` values above the 61-bit tagged-int limit cannot be boxed
        // losslessly, so route them through an unsigned-specific bridge instead.
        // Signed `i64` has exactly the same problem in the same place: BoxInt
        // packs `(value << 3) | TAG_INT`, so i64::MAX boxed to -1 and 2^62 to 0
        // for `i64_val.to_string()` under the JIT while the tree-walking
        // interpreter rendered them correctly. Route it through the signed
        // bridge, mirroring u64. See
        // doc/08_tracking/bug/stage3_numeric_interpolation_slot_corruption_2026-08-13.md.
        if method == "to_string" || method == "to_text" || method == "str" {
            if receiver.ty == TypeId::CHAR {
                return self.emit_to_string(receiver_reg, TypeId::CHAR);
            }
            if matches!(receiver.ty, TypeId::U64 | TypeId::I64 | TypeId::F32) {
                let raw_fn = match receiver.ty {
                    TypeId::U64 => "rt_raw_u64_to_string",
                    TypeId::F32 => "rt_raw_f32_to_string",
                    _ => "rt_raw_i64_to_string",
                };
                return self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::effects::CallTarget::from_name(raw_fn),
                        args: vec![receiver_reg],
                    });
                    dest
                });
            }
            let needs_int_boxing = matches!(
                receiver.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            );
            let needs_float_boxing = receiver.ty == TypeId::F64;
            let needs_bool_boxing = receiver.ty == TypeId::BOOL;
            if needs_bool_boxing {
                receiver_reg = self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(boxed),
                        target: crate::mir::effects::CallTarget::from_name("rt_value_bool"),
                        args: vec![receiver_reg],
                    });
                    boxed
                })?;
            } else if needs_float_boxing {
                receiver_reg = self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BoxFloat {
                        dest: boxed,
                        value: receiver_reg,
                    });
                    boxed
                })?;
            } else if receiver.ty == TypeId::U64 {
                receiver_reg = self.box_u64_runtime_value(receiver_reg)?;
            } else if needs_int_boxing {
                receiver_reg = self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BoxInt {
                        dest: boxed,
                        value: receiver_reg,
                    });
                    boxed
                })?;
            }
        }

        // Try to qualify method name with receiver type (e.g., "TreeSitter.expect")
        // When `receiver.ty` is `Any` (which happens for cross-module
        // `var x = Imported.new()` where type inference cannot reach
        // into the imported constructor), `get_type_name` returns
        // None and the func_name falls through to the bare method
        // name. The native-build codegen then picks the shortest
        // `.<method>` symbol in the whole module — a silent miscall
        // that caused `shell.init()` to dispatch to `Ps2Keyboard.init`
        // on the x86_64 baremetal desktop lane (see Agent V's
        // 2026-04-13 workaround). Set SIMPLE_DEBUG_METHOD_DISPATCH=1
        // to dump these bare-name dispatches at compile time.
        //
        // Round-16 fix (sys-gui-006 Blocker 2): when the expression's
        // own `receiver.ty` cannot be named, fall back to the type
        // recorded on the corresponding `MirFunction.locals[idx]`
        // when the receiver is `HirExprKind::Local(idx)`. This is
        // exactly the user-supplied `var shell: DesktopShell = ...`
        // annotation — copied into the MIR local table by the
        // statement lowerer — and survives even when constructor
        // return-type inference falls through to `Any`. Without
        // this fallback the typed-receiver workaround at
        // `desktop_e2e_entry.spl:97` was being silently undone for
        // the very call site (`shell.init()`) it was meant to fix.
        //
        // Round-17 widening (T58 follow-up): non-Local receivers —
        // `self.widget.init()`, `container.pair.0.init()`,
        // `arr[i].init()` — would still mis-dispatch because their
        // `receiver.ty` is likewise Unknown/Any in the same
        // cross-module constructor scenarios. Recover the type by
        // walking one structural hop into the sub-expression: look
        // up the field's type on the struct type of the base, the
        // tuple element type at the given index, or the array/vec
        // element type. Each hop uses only registered type info
        // from `TypeRegistry` — no synthesis — and the recursion
        // terminates at a Local (or an expression whose own `ty`
        // is already named).
        //
        // DEFENSE-IN-DEPTH (bug simpleos_native_build_bare_len_dynamic_dispatch_symbol_collision,
        // 2026-07-16): `Result`/`Option` are builtin wrapper enums with no
        // real methods of their own. If a `?`-unwrap (or any other upstream
        // bug) ever leaves a receiver still typed as the wrapper instead of
        // its unwrapped payload, qualifying a builtin-collision method
        // (`len`/`is_empty`/`contains`/...) as "Result.<method>" would still
        // not exist as a real symbol: `get_type_name` succeeds (the type
        // genuinely IS named "Result"), so none of the erased-receiver
        // fallbacks below ever fire, and codegen's suffix-based resolution
        // binds the qualified-but-nonexistent name to an unrelated
        // same-named method elsewhere in the link (e.g. `BinaryWriter.len`,
        // observed crashing on a tagged text value). Treat a Result/Option
        // receiver as erased for exactly these collision-prone names so it
        // is forced through the safe runtime tag-dispatching path instead
        // (mirrors the existing `receiver_is_array` -> `rt_array_len`
        // special case, generalized via `is_bare_builtin_collection_method`
        // + `try_compile_builtin_method_call` / `rt_len` in codegen).
        let wrapper_enum_builtin_collision = [Some(receiver.ty), receiver_local_ty]
            .into_iter()
            .flatten()
            .find_map(|ty| self.type_registry.and_then(|r| r.get_type_name(ty)))
            .is_some_and(|name| name == "Result" || name == "Option")
            && crate::codegen::instr::closures_structs::is_bare_builtin_collection_method(method, args.len());

        // The receiver is type-erased AND the method name collides with the
        // builtin-collection set that codegen claims BEFORE user-method
        // resolution. Left bare, this call is routed to a tag-dispatching
        // runtime helper (`rt_find`, `rt_index_get`, ...) that untags the
        // receiver and reads a 32-bit type header — one that CLASS INSTANCES DO
        // NOT CARRY. On riscv64/freestanding that misread traps and reboots the
        // guest; on x86_64/aarch64 it silently returns the helper's `-1` miss
        // sentinel instead of running the user's method, so the defect is
        // LATENT on every arch rather than riscv64-specific.
        //
        // Recover the class from the local's single reaching definition and
        // qualify the call, so it resolves like any other typed receiver. The
        // narrow gate matters: this fires ONLY for names already in the
        // collision set and ONLY for a receiver nothing else could type, so a
        // genuine erased Dict/Array/text receiver still reaches the builtin and
        // bug #62 is preserved untouched.
        // doc/08_tracking/bug/riscv64_erased_receiver_routes_class_method_to_rt_find_2026-08-31.md
        let erased_class_receiver_ty: Option<TypeId> = if !wrapper_enum_builtin_collision
            && crate::codegen::instr::closures_structs::is_bare_builtin_collection_method(method, args.len())
            && self.type_registry.and_then(|r| r.get_type_name(receiver.ty)).is_none()
            && receiver_local_ty
                .and_then(|t| self.type_registry.and_then(|r| r.get_type_name(t)))
                .is_none()
        {
            match &receiver.kind {
                crate::hir::HirExprKind::Local(idx) => self.erased_local_class_types.get(idx).copied(),
                _ => None,
            }
        } else {
            None
        };

        let declared_trait_owner = match &receiver.kind {
            crate::hir::HirExprKind::Local(index) => self.local_trait_dispatch.get(index)
                .map(|dispatch| dispatch.owner.clone())
                .or_else(|| self.local_type_name_hints.get(index)
                    .filter(|name| self.trait_infos.is_some_and(|infos| infos.contains_key(name.as_str())))
                    .cloned()),
            _ => None,
        };

        let func_name = if let Some(trait_name) = declared_trait_owner {
            format!("{}.{}", trait_name, method)
        } else if let Some(class_ty) = erased_class_receiver_ty
            .filter(|_| !wrapper_enum_builtin_collision)
            .and_then(|t| self.type_registry.and_then(|r| r.get_type_name(t)).map(|n| (t, n)))
            .map(|(_, n)| n)
        {
            if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                eprintln!(
                    "[MIR-METHOD-DISPATCH] '{}' qualified via single-assignment class '{}' (erased receiver would otherwise be claimed by the builtin-collection heuristic)",
                    method, class_ty
                );
            }
            format!("{}.{}", class_ty, method)
        } else if wrapper_enum_builtin_collision {
            if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                eprintln!(
                    "[MIR-METHOD-DISPATCH] '{}' receiver resolved to Result/Option wrapper; routing as erased builtin instead of a nonexistent qualified method",
                    method
                );
            }
            method.to_string()
        } else if let Some(registry) = self.type_registry {
            if let Some(type_name) = registry.get_type_name(receiver.ty) {
                format!("{}.{}", type_name, method)
            } else if let Some(type_name) = self.builtin_method_receiver_name(receiver.ty) {
                format!("{}.{}", type_name, method)
            } else if let Some(local_ty) = receiver_local_ty {
                if let Some(type_name) = registry.get_type_name(local_ty) {
                    if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                        eprintln!(
                            "[MIR-METHOD-DISPATCH] '{}' qualified via local-table type '{}' (receiver.ty was unnamed)",
                            method, type_name
                        );
                    }
                    format!("{}.{}", type_name, method)
                } else if let Some(type_name) = self.builtin_method_receiver_name(local_ty) {
                    if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                        eprintln!(
                            "[MIR-METHOD-DISPATCH] '{}' qualified via builtin type '{}' (receiver.ty was unnamed)",
                            method, type_name
                        );
                    }
                    format!("{}.{}", type_name, method)
                } else {
                    if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                        let ty_desc = registry
                            .get(receiver.ty)
                            .map(|t| format!("{:?}", t))
                            .unwrap_or_else(|| format!("<missing tid={:?}>", receiver.ty));
                        eprintln!(
                            "[MIR-METHOD-DISPATCH] bare '{}' call: receiver ty = {} (local-table fallback also unnamed)",
                            method, ty_desc
                        );
                    }
                    method.to_string()
                }
            } else {
                if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                    let ty_desc = registry
                        .get(receiver.ty)
                        .map(|t| format!("{:?}", t))
                        .unwrap_or_else(|| format!("<missing tid={:?}>", receiver.ty));
                    eprintln!(
                        "[MIR-METHOD-DISPATCH] bare '{}' call: receiver ty = {}",
                        method, ty_desc
                    );
                }
                method.to_string()
            }
        } else {
            method.to_string()
        };

        // A `void.`/`Any.` qualifier is erasure, not a nominal owner: an
        // unresolvable field type (e.g. a module-private dict alias seen from
        // an importer) reaches here typed VOID. Qualifying a builtin-collection
        // name with it lets backend suffix recovery bind an unrelated user
        // method (`AdaptiveMap.contains_key` on a dict handle -> SEGV). Emit
        // the bare name so every backend takes the tag-dispatched builtin.
        // doc/08_tracking/bug/stage2_lower_trait_alias_dict_dispatch_segv_2026-10-24.md
        let func_name = match func_name.split_once('.') {
            Some(("void" | "Any" | "any", bare))
                if bare == method
                    && crate::codegen::instr::closures_structs::is_bare_builtin_collection_method(method, args.len()) =>
            {
                bare.to_string()
            }
            _ => func_name,
        };
        // `impl Trait for text` registers its methods as `text.m` (or the
        // `String`/`string` spelling), but the builtin receiver name for
        // TypeId::STRING is `str`, so `s.m()` emitted `str.m` and the JIT
        // failed with "Function 'str.m' not found". Prefer the user impl
        // when `str.m` itself is not a declared function.
        let func_name = match func_name.split_once('.') {
            Some(("str", bare)) if bare == method && !self.function_param_types.contains_key(&func_name) => {
                TEXT_HASH_OWNERS
                    .iter()
                    .filter(|owner| **owner != "str")
                    .map(|owner| format!("{}.{}", owner, method))
                    .find(|candidate| {
                        self.function_param_types
                            .get(candidate)
                            .is_some_and(|params| method != "hash" || params.len() == args.len())
                    })
                    .unwrap_or(func_name)
            }
            Some(("Array", bare)) if bare == method && !self.function_param_types.contains_key(&func_name) => {
                let candidate = format!("array.{}", method);
                if self.function_param_types.contains_key(&candidate) {
                    candidate
                } else {
                    func_name
                }
            }
            _ => func_name,
        };
        let func_name = self.specialize_named_call(
            &func_name,
            args,
            receiver_local_ty.or(Some(receiver.ty)),
            generic_args,
        );
        let is_specialized_method = func_name.contains("$__spec_");

        // A numeric cast on an erased receiver that THIS lowering just boxed
        // (`(crc & 255).to_u8()` with an untyped `crc`: the `&` is computed raw,
        // then BoxInt'd because HIR types it `Any`) is a cast of a known raw
        // integer. Codegen types every BoxInt dest as I64, so its erased-cast
        // decode (`rt_any_to_int`, gated on an ANY/unknown vreg type) skipped
        // it and narrowed the TAGGED word: gzip footer bytes came out as
        // `(v << 3) & 0xff`. Cast the BoxInt's raw source as an `i64` instead.
        // Bug: doc/08_tracking/bug/seed_jit_untyped_to_u8_push_double_untag_2026-10-18.md
        let mut func_name = func_name;
        if args.is_empty()
            && !func_name.contains('.')
            && matches!(
                method,
                "to_u8"
                    | "to_u16"
                    | "to_u32"
                    | "to_u64"
                    | "to_i8"
                    | "to_i16"
                    | "to_i32"
                    | "to_i64"
                    | "to_int"
                    | "to_f32"
                    | "to_f64"
                    | "to_float"
            )
        {
            let boxed_source = self.with_func(|func, current_block| {
                func.block(current_block).and_then(|block| {
                    block.instructions.iter().rev().find_map(|inst| match inst {
                        MirInst::BoxInt { dest, value } if *dest == receiver_reg => Some(*value),
                        _ => None,
                    })
                })
            })?;
            if let Some(raw) = boxed_source {
                receiver_reg = raw;
                func_name = format!("i64.{}", method);
            }
        }

        match dispatch {
            DispatchMode::Dynamic => {
                // Try to find the method in a registered trait (vtable dispatch).
                // Receiver-aware: `func_name` was qualified as "Type.method" above
                // whenever the receiver's static type is known — pass that type so
                // concrete classes that merely share a method name with a trait
                // get static dispatch instead of a bogus vtable load.
                let recv_type_name: Option<&str> = func_name.rsplit_once('.').map(|(ty, _)| ty);
                let declared_dispatch = match &receiver.kind {
                    crate::hir::HirExprKind::Local(index) => self.local_trait_dispatch.get(index).cloned(),
                    _ => None,
                };
                let trait_lookup = if is_specialized_method {
                    None
                } else if let Some(dispatch) = declared_dispatch.as_ref() {
                    let info = &dispatch.info;
                    // This signature was captured from the exact declaration
                    // owner, not re-resolved through a colliding bare name.
                    // A trait nothing in the unit implements puts no vtable on
                    // any object. If exactly ONE class conforms to it
                    // structurally (no `with`), the by-name bind below names
                    // the only possible receiver class; take it instead of a
                    // vtable load that such an object cannot satisfy. With
                    // several such classes the vtable call stays (a bare name
                    // would be refused as ambiguous), and the JIT guards it
                    // (compile_method_call_virtual).
                    let duck_conformed = !self.trait_has_implementation(&info.name)
                        && self.structural_trait_conformers(info, recv_type_name).len() == 1;
                    info.get_method(method).filter(|sig| sig.param_types.len() == args.len()).map(|sig| {
                        let slot = if duck_conformed { crate::mir::DUCK_DISPATCH_UNSUPPORTED_SLOT } else { sig.vtable_slot };
                        (slot, sig.param_types.clone(), sig.return_type, info.name.clone())
                    })
                } else {
                    self.find_trait_for_method_on_receiver(method, recv_type_name, args.len())
                };
                // Duck-typed trait (no `impl Trait for ...` anywhere in the
                // unit, e.g. game2d's `App`/`GameBackend`): there is no vtable
                // to dispatch through, so the old lowering emitted the
                // DUCK_DISPATCH_UNSUPPORTED_SLOT sentinel and codegen turned
                // the call into a diagnostic + trap — the call simply did not
                // work (bugs jit_game2d_backend_method_dispatch_sigsegv_2026-07-02,
                // native_with_trait_impl_no_vtable_duck_trap_2026-07-28).
                //
                // The receiver is nevertheless a real object of some concrete
                // class that HAS the method, which is precisely the erased
                // (`Any`-typed receiver) shape the runtime already resolves by
                // name at the call site. So recover by lowering to a BARE-name
                // static method call instead of trapping. The name must be
                // bare: `func_name` was qualified with the receiver's static
                // type, which here is the TRAIT (`Backend.label`), and no such
                // function exists.
                //
                // Still-unsupported shapes deliberately left to the codegen
                // trap: any site that reaches `compile_method_call_virtual`
                // with the sentinel by another route. The trap stays
                // fail-closed and names the shape; it is not widened.
                // Native/AOT is NOT fixed by this: that backend has no erased
                // by-name method dispatch at all (an `Any`-typed receiver with
                // no trait involved fails there identically) — tracked in the
                // two bug rows above.
                if trait_lookup
                    .as_ref()
                    .is_some_and(|(slot, _, _, _)| *slot == crate::mir::DUCK_DISPATCH_UNSUPPORTED_SLOT)
                {
                    let mut bare = method.to_string();
                    // When SEVERAL classes in the unit declare a method of
                    // this name, the bare call is ambiguous and codegen
                    // refuses the whole function
                    // (`[CODEGEN-AMBIGUOUS-METHOD]`). But the receiver is
                    // statically the trait, and a class can only stand in for
                    // it if it provides EVERY method the trait declares; one
                    // that merely shares this method name is not a candidate.
                    //   - exactly one conforming class: bind it;
                    //   - none or several: left bare, i.e. the compile-time
                    //     refusal stays. With no conformer the call is dead in
                    //     a fully linked unit, but turning it into a run-time
                    //     "method not found" would be wrong the day an object
                    //     of a conforming class defined OUTSIDE the unit can
                    //     reach this code, and there is no by-name run-time
                    //     method dispatch to send it to.
                    // A single same-named class keeps the historical bind.
                    // The trait is the receiver's static type when that is
                    // known; a trait-typed FIELD erases to ANY, and then it is
                    // the one trait in the unit declaring this method.
                    let receiver_trait = declared_dispatch.as_ref().map(|dispatch| &dispatch.info).or_else(|| self.trait_infos.and_then(|infos| {
                        recv_type_name.and_then(|name| infos.get(name)).or_else(|| {
                            let mut declaring = infos.values().filter(|info| {
                                info.get_method(method)
                                    .is_some_and(|sig| sig.param_types.len() == args.len())
                            });
                            match (declaring.next(), declaring.next()) {
                                (Some(only), None) => Some(only),
                                _ => None,
                            }
                        })
                    }));
                    if let Some(trait_info) = receiver_trait {
                        if self.method_owners(method, recv_type_name).len() > 1 {
                            if let [only] = self.structural_trait_conformers(trait_info, recv_type_name).as_slice() {
                                bare = format!("{only}.{method}");
                            }
                        }
                    }
                    if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                        eprintln!(
                            "[MIR-METHOD-DISPATCH] '{}' on impl-less trait receiver: erased dispatch to '{}' (was duck-dispatch trap)",
                            method, bare
                        );
                    }
                    self.box_method_args_for_any_params(&bare, args, &mut arg_regs)?;
                    let dest = self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::MethodCallStatic {
                            dest: Some(dest),
                            receiver: receiver_reg,
                            func_name: bare,
                            args: arg_regs,
                        });
                        dest
                    })?;
                    return Ok(dest);
                }
                if let Some((vtable_slot, param_types, return_type, trait_name)) = trait_lookup {
                    self.copy_pending_struct_array_args(Some(method), args, &mut arg_regs)?;
                    if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
                        eprintln!(
                            "[MIR-METHOD-DISPATCH] '{}' lowered as virtual trait call at slot {}",
                            method, vtable_slot
                        );
                    }
                    // The trait was found by NAME for a receiver of unknown
                    // type. An object of a class that declares its own
                    // `method` without implementing that trait carries no
                    // vtable, and a builtin collection (array/dict/tuple/text)
                    // has `rt_struct_type_id == 0` and no vtable either:
                    // - `actual_id == 0` for a builtin-collection name goes to
                    //   the collection fallback (`rt_get`+`rt_unwrap_or_self`,
                    //   `rt_contains`, etc.);
                    // - `actual_id != 0` tests each non-implementing owner and
                    //   only misses take the vtable call (trait implementers).
                    // When HIR typed the unannotated call `TypeId::ANY`, every
                    // non-implementing owner joins the chain regardless of its
                    // return type and the vtable result is boxed into `ANY`
                    // (doc/08_tracking/bug/erased_receiver_collection_method_gaps_2026-12-09.md).
                    let is_erased_trait_fallback = recv_type_name.is_none() && declared_dispatch.is_none();
                    let chain_result_ty = if is_erased_trait_fallback && expr_ty == TypeId::ANY {
                        TypeId::ANY
                    } else {
                        return_type
                    };
                    let erased_chain = if is_erased_trait_fallback {
                        let implementers: Vec<String> = self
                            .dependency_graph
                            .get_implementations(&trait_name)
                            .map(|impls| impls.to_vec())
                            .unwrap_or_default();
                        let owners: Vec<(String, i64)> = self
                            .erased_receiver_method_owners(method, args.len(), |owner| {
                                implementers.iter().any(|i| i == owner)
                            })
                            .into_iter()
                            .filter(|(func_name, _)| {
                                chain_result_ty == TypeId::ANY
                                    || self
                                        .hir_functions_by_name
                                        .get(func_name)
                                        .is_some_and(|f| f.return_type == return_type)
                            })
                            .collect();
                        let untyped_collection =
                            crate::codegen::instr::closures_structs::is_bare_builtin_collection_method(
                                method,
                                args.len(),
                            )
                            .then_some(method);
                        self.lower_erased_receiver_owner_chain(
                            receiver_reg,
                            args,
                            &arg_regs,
                            &owners,
                            chain_result_ty,
                            untyped_collection,
                        )?
                    } else {
                        None
                    };
                    self.coerce_args_for_param_slots(&param_types, args, &mut arg_regs, false)?;
                    let dest = self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::MethodCallVirtual {
                            dest: Some(dest),
                            receiver: receiver_reg,
                            vtable_slot,
                            trait_name: Some(trait_name),
                            param_types,
                            return_type,
                            args: arg_regs,
                        });
                        dest
                    })?;
                    let vtable_val = self.convert_erased_chain_value(dest, return_type, chain_result_ty)?;
                    self.finish_erased_receiver_owner_chain(erased_chain, vtable_val, chain_result_ty)
                } else {
                    // No trait or owner claimed this call on an erased
                    // (`ANY`) receiver: test registered user-class owners
                    // first before falling back to the builtin collection
                    // runtime (`rt_get` + `rt_unwrap_or_self`, `rt_contains`,
                    // `rt_find`, ...) or bare static dispatch
                    // (doc/08_tracking/bug/erased_receiver_collection_method_gaps_2026-12-09.md).
                    let is_erased_unknown =
                        recv_type_name.is_none() && receiver_local_ty.unwrap_or(receiver.ty) == TypeId::ANY;
                    if is_erased_unknown {
                        self.copy_pending_struct_array_args(Some(func_name.as_str()), args, &mut arg_regs)?;
                    }
                    if func_name == "get" && args.len() == 1 && is_erased_unknown {
                        let owners = self.erased_receiver_method_owners(method, args.len(), |_| false);
                        let erased_chain = self.lower_erased_receiver_owner_chain(
                            receiver_reg,
                            args,
                            &arg_regs,
                            &owners,
                            TypeId::ANY,
                            None,
                        )?;
                        let dest = self.lower_erased_collection_fallback(
                            receiver_reg,
                            "get",
                            args,
                            &arg_regs,
                            TypeId::ANY,
                        )?;
                        return self.finish_erased_receiver_owner_chain(erased_chain, dest, TypeId::ANY);
                    }
                    if is_erased_unknown {
                        let chain_result_ty = expr_ty;
                        let owners: Vec<(String, i64)> = self
                            .erased_receiver_method_owners(method, args.len(), |_| false)
                            .into_iter()
                            .filter(|(owner_fn, _)| {
                                chain_result_ty == TypeId::ANY
                                    || chain_result_ty == TypeId::VOID
                                    || self
                                        .hir_functions_by_name
                                        .get(owner_fn)
                                        .is_some_and(|f| f.return_type == chain_result_ty)
                            })
                            .collect();
                        if !owners.is_empty() {
                            let erased_chain = self.lower_erased_receiver_owner_chain(
                                receiver_reg,
                                args,
                                &arg_regs,
                                &owners,
                                chain_result_ty,
                                None,
                            )?;
                            let fb_val = self.lower_erased_collection_fallback(
                                receiver_reg,
                                &func_name,
                                args,
                                &arg_regs,
                                chain_result_ty,
                            )?;
                            return self.finish_erased_receiver_owner_chain(erased_chain, fb_val, chain_result_ty);
                        }
                    }
                    self.box_method_args_for_any_params(&func_name, args, &mut arg_regs)?;
                    // Fallback: not a registered trait method — use static dispatch
                    let plain_name = func_name.clone();
                    let dest = self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::MethodCallStatic {
                            dest: Some(dest),
                            receiver: receiver_reg,
                            func_name,
                            args: arg_regs,
                        });
                        dest
                    })?;
                    self.last_plain_method = Some((plain_name, dest));

                    // NOTE: Do NOT store the push result back to the receiver
                    // variable. rt_array_push returns bool (success/failure),
                    // NOT a new array pointer. Storing the bool back would
                    // overwrite the array pointer with 1 (true), causing
                    // crashes on subsequent array access.
                    // The array is mutated in-place; the pointer stays valid.

                    Ok(dest)
                }
            }
            DispatchMode::Static => {
                self.box_method_args_for_any_params(&func_name, args, &mut arg_regs)?;
                let plain_name = func_name.clone();
                let dest = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::MethodCallStatic {
                        dest: Some(dest),
                        receiver: receiver_reg,
                        func_name,
                        args: arg_regs,
                    });
                    dest
                })?;
                self.last_plain_method = Some((plain_name, dest));

                // NOTE: Do NOT store the push result back to the receiver
                // variable. rt_array_push returns bool (success/failure),
                // NOT a new array pointer. Storing the bool back would
                // overwrite the array pointer with 1 (true), causing
                // crashes on subsequent array access.
                // The array is mutated in-place; the pointer stays valid.

                Ok(dest)
            }
        }
    }
}

#[cfg(test)]
mod enum_discriminant_abi_tests {
    use super::MirLowerer;
    use simple_runtime::value::hash_variant_discriminant;

    // Step (d), 2026-08-02. True-positive controls on the RUST SEED surface for
    // the bare-name enum collision campaign. Every earlier lane could only pin
    // the seed's behaviour by reading its source; these execute it.
    //
    // See doc/08_tracking/bug/enum_bare_name_collision_registry_2026-08-01.md.

    /// The seed wrapper must be the SAME function as the runtime's, not a copy
    /// of it. This is the whole point of step (d): the discriminant is a
    /// runtime ABI shared by `rt_option_some`/`rt_option_none`, the bytecode
    /// stream and the interpreter SFFI, so a second definition that drifted by
    /// one character would desynchronize compiled code from the runtime with no
    /// diagnostic at all.
    #[test]
    fn seed_wrapper_agrees_with_the_runtime_abi() {
        for name in ["Ok", "Err", "Some", "None", "Circle", "Bold"] {
            assert_eq!(
                MirLowerer::enum_variant_discriminant(name),
                hash_variant_discriminant(name) as i64,
                "seed wrapper diverged from the runtime ABI for variant {name}",
            );
        }
    }

    /// TRUE-POSITIVE CONTROL for the collision itself: the seed derives the
    /// discriminant from the variant NAME ALONE, with no enum identity, so two
    /// unrelated enums that both declare `Circle` collapse onto the identical
    /// discriminant BY CONSTRUCTION. This is measured here, not inferred from
    /// reading the source.
    ///
    /// This test is written to FAIL the moment the seed gains enum identity --
    /// which is the not-yet-done half of the reconciliation. Whoever makes that
    /// change must come here and replace this expectation deliberately, rather
    /// than discovering the ABI break in the field.
    #[test]
    fn seed_collapses_same_named_variants_of_different_enums() {
        // `Shape.Circle` and `Widget.Circle` are different enums. The seed
        // cannot tell them apart: it never sees an enum name.
        assert_eq!(
            MirLowerer::enum_variant_discriminant("Circle"),
            MirLowerer::enum_variant_discriminant("Circle"),
        );
        // ... while a genuinely different variant name does differ, so the
        // assertion above is not vacuously true of every input.
        assert_ne!(
            MirLowerer::enum_variant_discriminant("Circle"),
            MirLowerer::enum_variant_discriminant("Square"),
        );
    }

    /// The builtin Result/Option discriminants now AGREE with the MIR `.spl`
    /// lowering's DECLARED ORDINAL (`Ok`/`Some` = 0, `Err`/`None` = 1), closing
    /// enum_discriminant_convention_split_hashed_seed_vs_positional_pure_simple_2026-08-08.
    /// Only an unregistered variant uses the hash fallback. Ordinary names
    /// like Circle may already have a declared ordinal in the shared registry.
    #[test]
    fn seed_builtin_discriminants_are_the_declared_ordinal() {
        assert_eq!(MirLowerer::enum_variant_discriminant("Ok"), 0);
        assert_eq!(MirLowerer::enum_variant_discriminant("Err"), 1);
        assert_eq!(MirLowerer::enum_variant_discriminant("Some"), 0);
        assert_eq!(MirLowerer::enum_variant_discriminant("None"), 1);
        assert!(MirLowerer::enum_variant_discriminant("UnregisteredSeedOrdinalProbe") > 1);
    }
}

impl<'a> MirLowerer<'a> {
    fn expr_contains_return(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => false,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                Self::stmts_contain_return(stmts)
            }
            _ => {
                let mut children = Vec::new();
                super::array_move::expr_children(expr, &mut children);
                children.into_iter().any(Self::expr_contains_return)
            }
        }
    }

    fn stmts_contain_return(stmts: &[crate::hir::HirStmt]) -> bool {
        stmts.iter().any(|stmt| {
            matches!(stmt, crate::hir::HirStmt::Return(_))
                || super::array_move::stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(Self::expr_contains_return)
                || super::array_move::child_stmt_lists(stmt)
                    .into_iter()
                    .any(Self::stmts_contain_return)
        })
    }

    fn lower_option_map_call(
        &mut self,
        receiver: &HirExpr,
        callback: &HirExpr,
        payload_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        use crate::mir::effects::{CallTarget, Effect};
        use crate::mir::function::MirLocal;

        let receiver_reg = self.lower_expr(receiver)?;

        let inline_lambda = match &callback.kind {
            HirExprKind::Lambda {
                params,
                param_local_indices,
                body,
                ..
            } if params.len() == 1
                && param_local_indices.len() == 1
                && !Self::expr_contains_return(body) =>
            {
                Some((params[0].1, param_local_indices[0], body.as_ref()))
            }
            _ => None,
        };
        let direct_fn_name = match &callback.kind {
            HirExprKind::Global(name)
                if self.hir_functions_by_name.contains_key(name)
                    && self
                        .hir_functions_by_name
                        .get(name)
                        .is_some_and(|f| f.params.len() == 1) =>
            {
                Some(name.as_str())
            }
            _ => None,
        };

        let (param_ty, ret_ty) = if let Some((lp_ty, _, body)) = inline_lambda {
            (lp_ty, body.ty)
        } else if let Some(name) = direct_fn_name {
            let f = &self.hir_functions_by_name[name];
            (f.params[0].ty, f.return_type)
        } else {
            match self.type_registry.and_then(|tr| tr.get(callback.ty)) {
                Some(HirType::Function { params, ret }) => (
                    params.first().copied().unwrap_or(payload_ty),
                    *ret,
                ),
                _ => (payload_ty, TypeId::ANY),
            }
        };

        let closure_reg = if inline_lambda.is_none() && direct_fn_name.is_none() {
            Some(self.lower_expr(callback)?)
        } else {
            None
        };

        let is_some = self.with_func(|func, current_block| {
            let cond = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(cond),
                target: CallTarget::from_name("rt_is_some"),
                args: vec![receiver_reg],
            });
            cond
        })?;

        let (slot_addr, hit_id, miss_id, merge_id) = self.with_func(|func, current_block| {
            let slot_index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$opt_map_{slot_index}"),
                ty: TypeId::ANY,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let slot_addr = func.new_vreg();
            let hit_id = func.new_block();
            let miss_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: slot_addr,
                local_index: slot_index,
            });
            block.terminator = crate::mir::Terminator::Branch {
                cond: is_some,
                then_block: hit_id,
                else_block: miss_id,
            };
            (slot_addr, hit_id, miss_id, merge_id)
        })?;

        self.set_current_block(hit_id)?;
        let arg_val = if matches!(param_ty, TypeId::F32 | TypeId::F64) {
            self.read_present_float_option_payload(receiver_reg, param_ty)?
        } else if param_ty == TypeId::ANY && matches!(payload_ty, TypeId::F32 | TypeId::F64) {
            let raw_f = self.read_present_float_option_payload(receiver_reg, payload_ty)?;
            self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::BoxFloat {
                    dest: boxed,
                    value: raw_f,
                });
                boxed
            })?
        } else {
            let unwrapped = self.with_func(|func, current_block| {
                let val = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(val),
                    target: CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![receiver_reg],
                });
                val
            })?;
            if matches!(
                param_ty,
                TypeId::BOOL
                    | TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::CHAR
            ) {
                self.unbox_scalar_for_raw_slot(param_ty, TypeId::ANY, unwrapped)?
            } else {
                unwrapped
            }
        };

        let mapped = if let Some((_, param_local_index, body)) = inline_lambda {
            self.with_func(|func, current_block| {
                let addr = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: addr,
                    local_index: param_local_index,
                });
                block.instructions.push(MirInst::Store {
                    addr,
                    value: arg_val,
                    ty: param_ty,
                });
            })?;
            self.lower_expr(body)?
        } else if let Some(fn_name) = direct_fn_name {
            let fn_name = fn_name.to_string();
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name(&fn_name),
                    args: vec![arg_val],
                });
                dest
            })?
        } else {
            let closure_reg = closure_reg.unwrap();
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::IndirectCall {
                    dest: Some(dest),
                    callee: closure_reg,
                    param_types: vec![param_ty],
                    return_type: ret_ty,
                    args: vec![arg_val],
                    effect: Effect::Compute,
                    signature_declared: false,
                });
                dest
            })?
        };
        let boxed = self.box_enum_payload_if_needed(mapped, ret_ty)?;
        let boxed = self.mark_typed_f64_option_payload(boxed, ret_ty)?;
        self.with_func(|func, current_block| {
            let some = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::OptionSome {
                dest: some,
                value: boxed,
            });
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: some,
                ty: TypeId::ANY,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(miss_id)?;
        self.with_func(|func, current_block| {
            let none = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::OptionNone { dest: none });
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: none,
                ty: TypeId::ANY,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(merge_id)?;
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Load {
                dest,
                addr: slot_addr,
                ty: TypeId::ANY,
            });
            dest
        })
    }

    /// `Dict.get(k)` on a typed `Dict<K, V>`: a canonical `Option`
    /// (`Some(v)` on a hit, `None` on a miss), built from the
    /// existing `rt_dict_contains` / `rt_dict_get` runtime pair so a stored
    /// value equal to the nil sentinel is still present
    /// (jit_dict_get_option_presence_in_string_interp_2026-11-03).
    /// When `V` is already an optional type (`Dict<K, T?>`), keep the stored
    /// `T?` without double-wrapping it into `Some(Some(x))`
    /// (seed_jit_dict_get_optional_float_keeps_option_2026-12-24).
    fn lower_dict_get_option(&mut self, dict: VReg, key: VReg, value_ty: TypeId) -> MirLowerResult<VReg> {
        use crate::mir::effects::CallTarget;

        let already_optional = self.type_registry.is_some_and(|tr| {
            tr.optional_inner(value_ty).is_some()
                || matches!(tr.get(value_ty), Some(HirType::Enum { name, .. }) if name == "Option")
        });
        let present = self.with_func(|func, current_block| {
            let present = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(present),
                target: CallTarget::from_name("rt_dict_contains"),
                args: vec![dict, key],
            });
            present
        })?;
        self.lower_present_option(present, value_ty, TypeId::ANY, None, !already_optional, |this| {
            this.with_func(|func, current_block| {
                let stored = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(stored),
                    target: CallTarget::from_name("rt_dict_get"),
                    args: vec![dict, key],
                });
                stored
            })
        })
    }

    fn nil_word(&mut self) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let nil = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: nil, value: 3 });
            nil
        })
    }

    /// `first` / `last` / `pop` of an `[f64]` or `[u64]` as an optional, read
    /// raw as `a[i]` does. The packed array holds raw words: `rt_array_last`
    /// makes a box for each double that nothing frees (a boxed array owns the
    /// box it answers, so the caller cannot free it either), and it answers a
    /// `u64` of 2^63 or more as a negative integer.
    fn lower_raw_array_accessor(
        &mut self,
        array: VReg,
        method: &str,
        element_ty: TypeId,
        slot_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        use crate::mir::effects::CallTarget;

        let nil = self.nil_word()?;
        let (len, present) = self.with_func(|func, current_block| {
            let (len, zero, present) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(len),
                target: CallTarget::from_name("rt_array_len"),
                args: vec![array],
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::BinOp {
                dest: present,
                op: BinOp::Gt,
                left: len,
                right: zero,
            });
            (len, present)
        })?;
        // `ANY` as the value type: the word needs no decoding.
        let wrap = element_ty == TypeId::F64;
        self.lower_present_option(present, TypeId::ANY, slot_ty, Some(nil), wrap, |this| {
            let value = this.with_func(|func, current_block| {
                let (index, value) = (func.new_vreg(), func.new_vreg());
                let (one, header, rest) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: index,
                    value: if method == "first" { 0 } else { -1 },
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(value),
                    target: CallTarget::from_name(if element_ty == TypeId::F64 {
                        "rt_typed_f64_at"
                    } else {
                        "rt_typed_words_u64_at"
                    }),
                    args: vec![array, index],
                });
                if method == "pop" {
                    // All that `rt_array_pop` does besides making the box.
                    block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
                    block.instructions.push(MirInst::BinOp {
                        dest: rest,
                        op: BinOp::Sub,
                        left: len,
                        right: one,
                    });
                    block.instructions.push(MirInst::Call {
                        dest: Some(header),
                        target: CallTarget::from_name("rt_array_header_ptr"),
                        args: vec![array],
                    });
                    block.instructions.push(MirInst::Call {
                        dest: None,
                        target: CallTarget::from_name("rt_array_set_len_known"),
                        args: vec![header, rest],
                    });
                }
                value
            })?;
            if wrap {
                Ok(value)
            } else {
                this.box_u64_runtime_value(value)
            }
        })
    }

    /// `Some(<collection slot>)` when `present`, else `None`. `read` gives the
    /// tagged slot word and runs only on the present side. `absent` is the word
    /// to give in place of a `None` object. `slot_ty` is the type of the merge
    /// slot: a float optional, or `ANY` for the one-word form. Without `wrap`
    /// a present value stays the bare tagged word.
    fn lower_present_option(
        &mut self,
        present: VReg,
        value_ty: TypeId,
        slot_ty: TypeId,
        absent: Option<VReg>,
        wrap: bool,
        read: impl FnOnce(&mut Self) -> MirLowerResult<VReg>,
    ) -> MirLowerResult<VReg> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        let slot = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$dict_get_option_{}", index),
                ty: slot_ty,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;
        let slot_addr = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: slot,
            });
            addr
        })?;
        let (hit_id, miss_id, merge_id) = self.with_func(|func, current_block| {
            let hit_id = func.new_block();
            let miss_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.terminator = crate::mir::Terminator::Branch {
                cond: present,
                then_block: hit_id,
                else_block: miss_id,
            };
            (hit_id, miss_id, merge_id)
        })?;

        self.set_current_block(hit_id)?;
        let stored = read(self)?;
        // Decode the stored word to V's native form exactly as `d[k]` does
        // (lower_index_expr), then box it the way `Some(v)` boxes a V payload,
        // so the Option matches what every Option consumer expects.
        let decoded = if matches!(
            value_ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::BOOL
        ) {
            self.with_func(|func, current_block| {
                let unboxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::UnboxInt {
                    dest: unboxed,
                    value: stored,
                });
                unboxed
            })?
        } else if matches!(value_ty, TypeId::F32 | TypeId::F64) {
            self.with_func(|func, current_block| {
                let unboxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::UnboxFloat {
                    dest: unboxed,
                    value: stored,
                });
                unboxed
            })?
        } else if value_ty == TypeId::U64 {
            self.unbox_u64_runtime_value(stored)?
        } else {
            stored
        };
        let mut payload = self.box_enum_payload_if_needed(decoded, value_ty)?;
        if slot_ty != TypeId::ANY {
            payload = self.mark_typed_f64_option_payload(payload, TypeId::F64)?;
        }
        self.with_func(|func, current_block| {
            let some = if wrap { func.new_vreg() } else { payload };
            let block = func.block_mut(current_block).unwrap();
            if wrap {
                block.instructions.push(MirInst::OptionSome {
                    dest: some,
                    value: payload,
                });
            }
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: some,
                ty: TypeId::ANY,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(miss_id)?;
        self.with_func(|func, current_block| {
            let none = absent.unwrap_or_else(|| func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            if absent.is_none() {
                block.instructions.push(MirInst::OptionNone { dest: none });
            }
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: none,
                ty: TypeId::ANY,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(merge_id)?;
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Load {
                dest,
                addr: slot_addr,
                ty: TypeId::ANY,
            });
            dest
        })
    }
}
