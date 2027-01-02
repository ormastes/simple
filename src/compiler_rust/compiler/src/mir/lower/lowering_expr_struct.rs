//! Struct/field/index expression lowering: StructInit, FieldAccess, Index.

use super::lowering_core::{MirLowerError, MirLowerResult, MirLowerer};
use crate::hir::{HirExpr, HirExprKind, HirType, TypeId};
use crate::mir::effects::CallTarget;
use crate::mir::instructions::{MirInst, UnitOverflowBehavior, VReg};

impl<'a> MirLowerer<'a> {
    pub(super) fn lower_struct_init_expr(&mut self, ty: TypeId, fields: &[HirExpr]) -> MirLowerResult<VReg> {
        let track_coerced = std::mem::take(&mut self.track_struct_init_coerced_tokens);
        let decl_field_types: Option<Vec<TypeId>> = self
            .type_registry
            .and_then(|tr| match tr.get(ty) {
                Some(HirType::Struct { fields, .. }) => Some(fields.iter().map(|(_, ft)| *ft).collect()),
                _ => None,
            });
        // Lower field expressions first, propagating declared array field types
        // into array literals so fields declared `[u8]`/`[u16]`/`[i32]`/`[u32]`
        // keep their declared element storage layout and width.
        let mut field_regs = Vec::new();
        for (i, field) in fields.iter().enumerate() {
            let decl_ty = decl_field_types.as_ref().and_then(|fts| fts.get(i).copied());
            let decl_is_array = decl_ty
                .and_then(|ft| self.type_registry.and_then(|tr| tr.get_array_element(ft)))
                .is_some();
            let reg = match (&field.kind, decl_ty) {
                (HirExprKind::Array(elems), Some(ft)) if self.is_f64_lane_literal(elems, ft) => {
                    self.lower_f64_lane_literal(elems)?
                }
                (HirExprKind::Array(elems), Some(ft)) if decl_is_array => self.lower_array_expr(elems, ft)?,
                (HirExprKind::ArrayRepeat { value, count }, Some(ft)) if self.is_f64_lane_repeat(value, ft) => {
                    self.lower_f64_array_repeat_expr(value, count, ft)?
                }
                (HirExprKind::ArrayRepeat { value, count }, Some(ft)) if decl_is_array => {
                    self.lower_array_repeat_expr(value, count, ft)?
                }
                _ => self.lower_expr(field)?,
            };
            field_regs.push(reg);
        }

        // Todo 611 (heap fields): remember what each initializer lowered to,
        // so the `StructInit` below can record which fields it stored raw.
        let track_raw_fields =
            self.block_array_release
                && (!self.array_move_sites.block_release_owned_fields.is_empty() || !self.fresh_obj_owned.is_empty());
        let lowered_field_regs = if track_raw_fields { field_regs.clone() } else { Vec::new() };

        // For builtin type "constructors" (str, int), box integer-typed
        // fields as RuntimeValues so the codegen receives tagged values.
        if (ty == TypeId::STRING || ty == TypeId::ANY) && field_regs.len() == 1 {
            let field_ty = fields[0].ty;
            let needs_boxing = field_ty == TypeId::I64
                || field_ty == TypeId::I32
                || field_ty == TypeId::I8
                || field_ty == TypeId::U64
                || field_ty == TypeId::BOOL;
            if needs_boxing {
                let reg = field_regs[0];
                let boxed = if field_ty == TypeId::U64 {
                    self.box_u64_runtime_value(reg)?
                } else {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed,
                            value: reg,
                        });
                        boxed
                    })?
                };
                field_regs[0] = boxed;
            }
        }

        // A field DECLARED as a tagged slot (`ANY` -- which is what a generic
        // type parameter `T` resolves to, see hir/lower/type_resolver.rs -- or
        // `T?`) must receive a TAGGED value, exactly like a tagged local or a
        // generic return slot. Storing the raw scalar left `Pair(a: 5).a`
        // reading back a word whose low 3 bits are decoded as a value tag, so
        // it printed `<value:0x5>`; a non-generic `struct IPair: a: i64` was
        // unaffected because its field slot is raw on both sides.
        // See doc/08_tracking/bug/generic_struct_field_untagged_payload_seed_2026-08-21.md.
        let mut coerced_tokens: Vec<(&'static str, Vec<VReg>)> = Vec::new();
        if let Some(HirType::Struct {
            fields: decl_fields, ..
        }) = self.type_registry.and_then(|tr| tr.get(ty)).cloned()
        {
            for (i, field) in fields.iter().enumerate() {
                let Some((_, decl_ty)) = decl_fields.get(i) else {
                    continue;
                };
                // `P(v: 3)` with `v: f64` stores a float constant.
                let raw = self.float_slot_from_int_literal(*decl_ty, field, field_regs[i])?;
                // `S<f64>(v: Some(3.5))`: the literal has no type of its own.
                let boxed = if self.is_optional_any(*decl_ty) && self.is_f64_optional(field) {
                    let release_source = self.struct_releases
                        && !self.variant_tests_shadowed
                        && !self.option_payload_helpers_shadowed
                        && self.is_fresh_f64_option_temp(field);
                    let (coerced, tokens) = self.f64_option_some_as_tagged_float(
                        raw,
                        track_coerced,
                        true,
                        false,
                        release_source,
                    )?;
                    coerced_tokens.extend(tokens);
                    coerced
                } else {
                    let is_boxed_float_field = track_coerced
                        && self.slot_holds_tagged_value(*decl_ty)
                        && (matches!(field.ty, TypeId::F32 | TypeId::F64)
                            || (field.ty == TypeId::ANY && matches!(field.kind, HirExprKind::Float(_))));
                    let boxed = self.box_scalar_for_tagged_slot(*decl_ty, field.ty, raw)?;
                    if is_boxed_float_field && boxed != raw {
                        let tok = self.with_func(|func, current_block| {
                            let tok = func.new_vreg();
                            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                                dest: Some(tok),
                                target: CallTarget::from_name("rt_float_unscoped_token"),
                                args: vec![boxed],
                            });
                            tok
                        })?;
                        coerced_tokens.push(("rt_float_release_fresh", vec![tok]));
                    }
                    boxed
                };
                // ...and the other direction: a TAGGED value (`any`, erased
                // `T`, `T?`) stored into a RAW scalar field must be decoded,
                // as a `val` binding, a return and a call argument already
                // are. `P(x: v)` with `v: any = 4` stored the tagged word and
                // `.x` read 32.
                field_regs[i] = if Self::is_raw_literal_typed_any(field) {
                    boxed
                } else {
                    self.unbox_scalar_for_raw_slot(*decl_ty, field.ty, boxed)?
                };
            }
        }

        // Check if this type has an @inject constructor (ClassName.new)
        // If so, we need to call the constructor with DI injection
        let type_name = self
            .type_registry
            .and_then(|registry| registry.get_type_name(ty))
            .map(|s| s.to_string());

        if let Some(ref class_name) = type_name {
            let constructor_name = format!("{}.new", class_name);
            if let Some(param_info) = self.inject_functions.get(&constructor_name).cloned() {
                // This type has an @inject constructor
                // But we should only apply DI injection for EXTERNAL calls, not internal
                // constructions like `return Self {}` inside the constructor body itself.
                //
                // Check if we're inside the constructor for this class. If so, skip DI.
                let current_func = self
                    .try_contract_ctx()
                    .map(|ctx| ctx.func_name.clone())
                    .unwrap_or_default();
                let is_inside_constructor = current_func == constructor_name;

                // Also check if the field count matches the non-injectable param count.
                // This distinguishes:
                // - Service(42) in main: 1 field, 1 non-injectable param → apply DI
                // - Service() in main: 0 fields, 1 non-injectable param → apply DI (will error)
                // - return Self {} in Service.new: inside constructor → skip DI
                if !is_inside_constructor {
                    // External constructor call - apply DI injection
                    let mut final_args = Vec::new();
                    let mut provided_idx = 0;

                    for (param_idx, (param_ty, type_name_hint, is_injectable)) in param_info.iter().enumerate() {
                        if *is_injectable {
                            let injected = self.resolve_di_arg_with_hint(
                                *param_ty,
                                type_name_hint.as_deref(),
                                &constructor_name,
                                param_idx,
                            )?;
                            final_args.push(injected);
                        } else {
                            // This parameter should be provided by caller
                            if provided_idx >= field_regs.len() {
                                return Err(MirLowerError::Unsupported(format!(
                                    "missing argument at position {} for @inject constructor '{}'",
                                    provided_idx, constructor_name
                                )));
                            }
                            final_args.push(field_regs[provided_idx]);
                            provided_idx += 1;
                        }
                    }

                    // Generate call to the @inject constructor
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(dest),
                            target: CallTarget::from_name(&constructor_name),
                            args: final_args,
                        });
                        dest
                    });
                }
                // else: is_internal_construction - fall through to regular StructInit
            }
        }

        // No @inject constructor - regular struct initialization
        // Get struct type information from type registry
        let (field_types, field_offsets, struct_size) = if let Some(registry) = self.type_registry {
            if let Some(HirType::Struct {
                fields: struct_fields, ..
            }) = registry.get(ty)
            {
                let field_types: Vec<TypeId> = struct_fields.iter().map(|(_, ty)| *ty).collect();
                // For now, use simple sequential layout (simplified, may not match actual layout)
                let mut offsets = Vec::new();
                let mut offset = 0u32;
                for (_, _field_ty) in struct_fields {
                    offsets.push(offset);
                    // Assume 8-byte fields for simplicity (pointer-sized)
                    offset += 8;
                }
                (field_types, offsets, offset)
            } else {
                // Fallback: derive layout from field count (8 bytes per field)
                let n = field_regs.len();
                let field_types: Vec<TypeId> = (0..n).map(|_| TypeId::ANY).collect();
                let field_offsets: Vec<u32> = (0..n).map(|i| (i * 8) as u32).collect();
                (field_types, field_offsets, (n * 8) as u32)
            }
        } else {
            // No type registry - derive layout from field count (8 bytes per field)
            let n = field_regs.len();
            let field_types: Vec<TypeId> = (0..n).map(|_| TypeId::ANY).collect();
            let field_offsets: Vec<u32> = (0..n).map(|i| (i * 8) as u32).collect();
            (field_types, field_offsets, (n * 8) as u32)
        };

        // F1/S5 site F — a DECLARED VALUE TYPE passed as a struct-literal
        // field initialiser must be snapshotted. `field_types` here is the
        // DECLARED field type list, so the kind decision is made on the
        // declaration, not on whatever happened to flow in.
        //
        // An initialiser written INLINE as a struct literal of exactly the
        // declared field type is built in place instead: its block was
        // allocated by the `StructInit` just emitted for it, the literal has
        // no name and its register no other use, so the snapshot would copy a
        // block nobody else can reach and then leak the source (one block
        // per construction, bug native_struct_arg_per_call_leak_2026-12-01,
        // "Inline literal built in place").
        let mut field_regs = field_regs;
        for (i, field_ty) in field_types.iter().enumerate() {
            if i < field_regs.len() {
                if self.is_inline_struct_literal_block(fields.get(i), field_regs[i], *field_ty)? {
                    continue;
                }
                field_regs[i] = self.copy_if_value_type(field_regs[i], *field_ty)?;
            }
        }

        let raw_fields: Vec<Option<VReg>> = lowered_field_regs
            .iter()
            .zip(field_regs.iter())
            .map(|(lowered, stored)| (lowered == stored).then_some(*stored))
            .collect();
        let dest = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::StructInit {
                dest,
                type_id: ty,
                struct_name: type_name.clone(),
                vtable_symbol: None,
                struct_size,
                field_offsets,
                field_types,
                field_values: field_regs,
            });
            dest
        })?;
        if self.copies_as_value_struct(ty) {
            self.fresh_value_struct_regs.insert(dest);
        }
        if track_raw_fields {
            self.struct_init_raw_fields.insert(dest, raw_fields);
        }
        if !coerced_tokens.is_empty() {
            self.struct_init_coerced_tokens.insert(dest, coerced_tokens);
        }
        Ok(dest)
    }

    /// `reg` holds the block of the inline struct literal `init`: the HIR
    /// node is a `StructInit` of exactly `field_ty`, and `reg` is defined by
    /// a `MirInst::StructInit` of that type (not an `@inject` constructor
    /// call, a boxed scalar, or anything else the literal may lower to). Such
    /// a block is freshly allocated and reachable only through `reg`.
    fn is_inline_struct_literal_block(&mut self, init: Option<&HirExpr>, reg: VReg, field_ty: TypeId) -> MirLowerResult<bool> {
        let Some(init) = init else {
            return Ok(false);
        };
        if !matches!(&init.kind, HirExprKind::StructInit { ty, .. } if *ty == field_ty) || init.ty != field_ty {
            return Ok(false);
        }
        self.with_func(|func, _| {
            func.blocks
                .iter()
                .rev()
                .flat_map(|b| b.instructions.iter().rev())
                .any(|inst| matches!(inst, MirInst::StructInit { dest, type_id, .. } if *dest == reg && *type_id == field_ty))
        })
    }

    pub(super) fn lower_field_access_expr(
        &mut self,
        receiver: &HirExpr,
        field_index: usize,
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let receiver_ty = self.recover_receiver_type(receiver).unwrap_or(receiver.ty);
        let receiver_reg = self.lower_expr(receiver)?;

        // Check if the receiver is a tuple type — tuples are opaque runtime
        // objects accessed via rt_tuple_get, not flat structs. Labeled tuples
        // use the same positional runtime representation; labels are type
        // metadata used before MIR lowering.
        let is_tuple = self
            .type_registry
            .and_then(|tr| tr.get(receiver_ty))
            .is_some_and(|t| matches!(t, HirType::Tuple(_) | HirType::LabeledTuple(_)));

        if std::env::var("SIMPLE_TRACE_TUPLE_FIELD").is_ok() {
            eprintln!(
                "[tuple-field-trace] field_index={} expr_ty={:?} receiver_ty={:?} resolved={:?} is_tuple={}",
                field_index,
                expr_ty,
                receiver_ty,
                self.type_registry
                    .and_then(|tr| tr.get(receiver_ty))
                    .map(|t| format!("{:?}", t).chars().take(40).collect::<String>()),
                is_tuple
            );
        }

        if let Some(HirType::Bitfield { fields, .. }) = self.type_registry.and_then(|tr| tr.get(receiver_ty)) {
            if let Some(field) = fields.get(field_index) {
                let mask = if field.bit_width >= 64 {
                    -1i64
                } else {
                    ((1u64 << field.bit_width) - 1) as i64
                };
                let shifted = if field.bit_offset == 0 {
                    receiver_reg
                } else {
                    let shift_reg = self.with_func(|func, current_block| {
                        let r = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::ConstInt {
                            dest: r,
                            value: field.bit_offset as i64,
                        });
                        r
                    })?;
                    self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BinOp {
                            dest,
                            op: crate::hir::BinOp::ShiftRight,
                            left: receiver_reg,
                            right: shift_reg,
                        });
                        dest
                    })?
                };
                let mask_reg = self.with_func(|func, current_block| {
                    let r = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt { dest: r, value: mask });
                    r
                })?;
                // Operand order matters here, and it is NOT cosmetic.
                // `codegen::instr::body::build_vreg_types` derives a BinOp
                // dest's TypeId from its LEFT operand only. `shifted` traces
                // back to a `Load { ty: <Bitfield TypeId> }`, i.e. a TypeId
                // >= 16, so `left: shifted` stamped the extracted scalar as a
                // heap/user type. `MirInst::BoxInt` then took its
                // "already a tagged RuntimeValue handle, pass through"
                // early-return (codegen/instr/mod.rs), and the RAW bitfield
                // value reached the formatter untagged: 1 -> "nil",
                // 5 -> "<value:0x5>", 9 -> "<invalid-heap:0x9>", while 0
                // happened to render correctly.
                // BitAnd is commutative, so putting the ConstInt mask on the
                // left (stamped I64 by build_vreg_types) yields the same
                // arithmetic and the correct scalar type stamp, restoring the
                // BoxInt tagging that every other scalar field access gets.
                // doc/08_tracking/bug/jit_packed_bitfield_field_read_returns_nil_2026-08-10.md
                return self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BinOp {
                        dest,
                        op: crate::hir::BinOp::BitAnd,
                        left: mask_reg,
                        right: shifted,
                    });
                    dest
                });
            }
        }

        if is_tuple {
            // Emit: index_reg = ConstInt(field_index)
            //        dest     = Call rt_tuple_get(receiver_reg, index_reg)
            let index_reg = self.with_func(|func, current_block| {
                let idx = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: idx,
                    value: field_index as i64,
                });
                idx
            })?;

            let target = CallTarget::from_name("rt_tuple_get");
            let raw_result = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target,
                    args: vec![receiver_reg, index_reg],
                });
                dest
            })?;
            // rt_tuple_get returns the stored tagged RuntimeValue verbatim
            // (lower_tuple_expr BoxInt/BoxFloat/rt_value_bool-boxes every
            // native element at construction). Returning it raw made every
            // int-typed tuple field read a tag-boxed value (t.1 on
            // ("x", 7) read 56 = 7<<3, and statements consuming it were
            // silently dropped downstream) — while the equivalent t[1]
            // index path already unboxed. Route through the SAME shared
            // type-directed unbox helper the index/dict read paths use. See
            // doc/08_tracking/bug/native_mixed_tuple_field1_statement_drop_2026-07-29.md
            self.unbox_dict_read_result(raw_result, expr_ty)
        } else {
            // Struct field access — direct memory load at byte offset
            let byte_offset = (field_index as u32) * 8;
            let owner_name = self.field_owner_name(receiver, receiver_ty);
            // Native-project lowering replaces this with an authoritative
            // collision-free module-qualified layout decision.
            let owner_has_vtable = None;

            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::FieldGet {
                    dest,
                    object: receiver_reg,
                    owner_name,
                    owner_has_vtable,
                    byte_offset,
                    field_type: expr_ty,
                });
                dest
            })
        }
    }

    /// A bound-proved loop replaces the receiver with its hoisted data pointer,
    /// which only the typed `[u8]`/`[u32]`/`[u64]` readers consume. The generic
    /// `rt_array_get` / `rt_array_get_text` / `rt_index_get` take the array
    /// handle, so re-lower the receiver for them: with the raw pointer `[f64]`
    /// 7.5 read as 0.0 and `[text]` "ab" as "".
    /// Bug: seed_jit_hoisted_loop_data_ptr_reaches_generic_array_get_2026-11-27
    fn array_handle_for_generic_get(
        &mut self,
        receiver: &HirExpr,
        receiver_reg: VReg,
        hoisted_data_ptr: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        if hoisted_data_ptr.is_some() {
            self.lower_expr(receiver)
        } else {
            Ok(receiver_reg)
        }
    }

    pub(super) fn lower_index_expr(
        &mut self,
        receiver: &HirExpr,
        index: &HirExpr,
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let has_loop_len_bound = self.index_has_active_len_bound(receiver, index);
        let hoisted_data_ptr = self.active_array_data_ptr(receiver, index);
        let receiver_reg = if hoisted_data_ptr.is_some() {
            hoisted_data_ptr.unwrap()
        } else {
            self.lower_expr(receiver)?
        };
        let mut index_reg = self.lower_expr(index)?;
        let mut index_ty = if index.ty == TypeId::ANY || index.ty.0 == u32::MAX {
            self.recover_receiver_type(index).unwrap_or(index.ty)
        } else {
            index.ty
        };
        let receiver_ty = receiver.ty;
        let recovered_receiver_ty = if receiver_ty == TypeId::ANY || receiver_ty.0 == u32::MAX {
            self.recover_receiver_type(receiver)
        } else {
            Some(receiver_ty)
        };
        let receiver_is_array = self
            .type_registry
            .and_then(|tr| recovered_receiver_ty.and_then(|ty| tr.get(ty)))
            .is_some_and(|ty| matches!(ty, HirType::Array { .. }));
        // An index that is statically `ANY` (an `any` value, an erased generic,
        // an unannotated lambda parameter, the result of any-arithmetic) is a
        // TAGGED word. An array or text is indexed by an integer, so decode it
        // once here: every typed read below then sees a raw index, and the
        // generic path boxes a raw index exactly once. Left tagged, it reached
        // `rt_typed_words_i64_at` undecoded or was boxed a second time
        // (`xs[i - 1] + xs[0]` on `[10, 20, 30]`, `i = 3`, answered 13).
        // A dict / unknown receiver keeps the tagged key it expects.
        if index.ty == TypeId::ANY
            && index_ty == TypeId::ANY
            && !Self::is_raw_literal_typed_any(index)
            && (receiver_is_array || recovered_receiver_ty == Some(TypeId::STRING))
        {
            index_reg = self.unbox_scalar_for_raw_slot(TypeId::I64, TypeId::ANY, index_reg)?;
            index_ty = TypeId::I64;
        }
        let by_position = self.is_indexed_by_position(recovered_receiver_ty.unwrap_or(receiver_ty));
        // Only out-of-line runtime calls that take a signed position need
        // `position_of_index` (and even then only when a loop bound has not
        // already proved `0 <= index < len`). Inlined array readers compare
        // unsigned (`UnsignedLessThan`) directly when stamped `TypeId::U64`.
        // Bug: seed_u64_index_costs_four_instructions_per_loop_turn_2026-12-24
        // Mirror `receiver_is_array` (and Dict #117): test the ANY-recovered
        // type, not the raw `receiver_ty`. When `[u8]`/`[u32]`/`[u64]` erases
        // to ANY across extern facades, the raw ty is ANY and these typed
        // fast-path flags would be false, dropping to generic `rt_index_get`
        // with no narrow — mistagging the handle for strict C byte consumers
        // (sshd banner garbage). `recovered_receiver_ty` degenerates to
        // `Some(receiver_ty)` when the raw ty is not ANY, so this only widens
        // the erased case.
        let receiver_is_u8_array = self
            .type_registry
            .and_then(|tr| recovered_receiver_ty.and_then(|ty| tr.get(ty)))
            .is_some_and(|ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U8));
        let receiver_is_u32_array = self
            .type_registry
            .and_then(|tr| recovered_receiver_ty.and_then(|ty| tr.get(ty)))
            .is_some_and(|ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U32));
        let receiver_is_u64_array = self
            .type_registry
            .and_then(|tr| recovered_receiver_ty.and_then(|ty| tr.get(ty)))
            .is_some_and(|ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::U64));
        let receiver_is_i64_array = self.signed_word_lane
            && self
                .type_registry
                .and_then(|tr| recovered_receiver_ty.and_then(|ty| tr.get(ty)))
                .is_some_and(|ty| matches!(ty, HirType::Array { element, .. } if *element == TypeId::I64));
        let element_expr_ty = if expr_ty == TypeId::ANY {
            self.type_registry
                .and_then(|tr| tr.get(receiver_ty))
                .and_then(|ty| match ty {
                    HirType::Array { element, .. } => Some(*element),
                    // Dict<K, V>: `d[k]` yields the value type V so a scalar
                    // value gets unboxed symmetrically with the store side, and
                    // a heap value type (struct/enum) is passed through verbatim
                    // (no spurious unbox). Task #117.
                    HirType::Dict { value, .. } => Some(*value),
                    _ => None,
                })
                .unwrap_or(expr_ty)
        } else {
            expr_ty
        };

        // Check if the receiver is a tuple type. Labeled tuple indexing also
        // lowers through rt_tuple_get because MIR stores fields positionally.
        // On the JIT lane only a literal index inside the static arity reads
        // the field directly: `rt_tuple_get` answers nil past the end. Any
        // other index (a runtime value, a negative or out-of-arity literal)
        // takes the generic `rt_index_get` path below, which counts a
        // negative index from the end and reports an index outside the tuple
        // as the interpreter does. AOT lanes keep `rt_tuple_get` for every
        // index (`block_array_release` marks the JIT lane).
        // Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 3)
        let jit_lane = self.block_array_release;
        let literal_index_within = |arity: usize| {
            !jit_lane || matches!(index.kind, HirExprKind::Integer(i) if i >= 0 && (i as usize) < arity)
        };
        let is_tuple = self
            .type_registry
            .and_then(|tr| tr.get(receiver_ty))
            .is_some_and(|t| match t {
                crate::hir::HirType::Tuple(elems) => literal_index_within(elems.len()),
                crate::hir::HirType::LabeledTuple(fields) => literal_index_within(fields.len()),
                _ => false,
            });

        let raw_result = if is_tuple {
            let index_reg = if by_position && !has_loop_len_bound {
                self.position_of_index(index, index_ty, index_reg)?
            } else {
                index_reg
            };
            // Use rt_tuple_get(tuple_rv, index_u64) for tuples
            let target = CallTarget::from_name("rt_tuple_get");
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target,
                    args: vec![receiver_reg, index_reg],
                });
                dest
            })?
        } else if receiver_is_u8_array
            && matches!(
                index_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
        {
            // Hoisted `[u8]` reads go through the layout-tagged pointer the
            // loop preheader computed (bit 0 = slot layout), never the raw data
            // pointer: a slot-layout `[u8]` (8-byte tagged elements, e.g. a `[]`
            // literal in a struct field) read as packed bytes returned slot-word
            // bytes. Bug: jit_hoisted_u8_data_ptr_ignores_slot_layout_2026-10-19.
            let u8_data_ptr = self.active_array_u8_data_ptr(receiver, index);
            let index_reg = if u8_data_ptr.is_none() && !has_loop_len_bound {
                self.stamp_unsigned_index(index_ty, index_reg)?
            } else {
                index_reg
            };
            return self.with_func(|func, current_block| {
                let raw_byte = func.new_vreg();
                let narrowed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(raw_byte),
                    target: CallTarget::from_name(if u8_data_ptr.is_some() {
                        "rt_typed_bytes_u8_data_at"
                    } else if has_loop_len_bound {
                        "rt_typed_bytes_u8_unchecked"
                    } else {
                        "rt_typed_bytes_u8_at"
                    }),
                    args: vec![u8_data_ptr.unwrap_or(receiver_reg), index_reg],
                });
                block.instructions.push(MirInst::UnitNarrow {
                    dest: narrowed,
                    value: raw_byte,
                    from_bits: 64,
                    to_bits: 8,
                    signed: false,
                    overflow: UnitOverflowBehavior::Wrap,
                });
                narrowed
            });
        } else if receiver_is_u32_array
            && matches!(
                index_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
        {
            let index_reg = if hoisted_data_ptr.is_none() && !has_loop_len_bound {
                self.stamp_unsigned_index(index_ty, index_reg)?
            } else {
                index_reg
            };
            return self.with_func(|func, current_block| {
                let raw_word = func.new_vreg();
                let narrowed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(raw_word),
                    target: CallTarget::from_name(if hoisted_data_ptr.is_some() {
                        "rt_typed_words_u32_data_at"
                    } else if has_loop_len_bound {
                        "rt_typed_words_u32_unchecked"
                    } else {
                        "rt_typed_words_u32_at"
                    }),
                    args: vec![hoisted_data_ptr.unwrap_or(receiver_reg), index_reg],
                });
                block.instructions.push(MirInst::UnitNarrow {
                    dest: narrowed,
                    value: raw_word,
                    from_bits: 64,
                    to_bits: 32,
                    signed: false,
                    overflow: UnitOverflowBehavior::Wrap,
                });
                narrowed
            });
        } else if receiver_is_i64_array
            && matches!(
                index_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
        {
            // Layout-aware signed read: returns the raw i64 word for both the
            // tagged layout (inline or heap-boxed wide) and the in-place packed
            // layout, with no BoxInt/UnboxInt round trip.
            // A hoisted loop pointer replaced `receiver_reg` with the raw data
            // buffer; the accessor needs the array itself.
            let array_reg = if hoisted_data_ptr.is_some() {
                self.lower_expr(receiver)?
            } else {
                receiver_reg
            };
            let index_reg = self.stamp_unsigned_index(index_ty, index_reg)?;
            return self.with_func(|func, current_block| {
                let raw_word = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(raw_word),
                    target: CallTarget::from_name("rt_typed_words_i64_at"),
                    args: vec![array_reg, index_reg],
                });
                raw_word
            });
        } else if element_expr_ty == TypeId::F64
            && self.is_f64_lane_array(receiver_ty)
            && matches!(
                index_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
        {
            // Packed `[f64]` read: one call returning the raw double, exactly
            // where the generic path ended in `rt_array_get` + `UnboxFloat`.
            // The accessor checks the layout, so a boxed array behind a
            // `[f64]` type still reads correctly. It needs the array itself,
            // not a hoisted data pointer.
            let array_reg = if hoisted_data_ptr.is_some() {
                self.lower_expr(receiver)?
            } else {
                receiver_reg
            };
            let index_reg = if by_position && !has_loop_len_bound {
                self.position_of_index(index, index_ty, index_reg)?
            } else {
                index_reg
            };
            return self.with_func(|func, current_block| {
                let raw_f64 = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(raw_f64),
                    target: CallTarget::from_name("rt_typed_f64_at"),
                    args: vec![array_reg, index_reg],
                });
                raw_f64
            });
        } else if receiver_is_u64_array
            && matches!(
                index_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
        {
            let index_reg = if hoisted_data_ptr.is_none() && !has_loop_len_bound {
                self.stamp_unsigned_index(index_ty, index_reg)?
            } else {
                index_reg
            };
            return self.with_func(|func, current_block| {
                let raw_word = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                if let Some(data_ptr) = hoisted_data_ptr {
                    block.instructions.push(MirInst::Call {
                        dest: Some(raw_word),
                        target: CallTarget::from_name("rt_typed_words_u64_raw_data_at"),
                        args: vec![data_ptr, index_reg],
                    });
                } else {
                    block.instructions.push(MirInst::Call {
                        dest: Some(raw_word),
                        target: CallTarget::from_name(if has_loop_len_bound {
                            "rt_typed_words_u64_unchecked"
                        } else {
                            "rt_typed_words_u64_at"
                        }),
                        args: vec![receiver_reg, index_reg],
                    });
                }
                raw_word
            });
        } else if receiver_is_array
            && matches!(
                index_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
        {
            // HIR already proved this receiver is an array, so avoid the
            // generic collection dispatcher and boxed-index path.
            let receiver_reg = self.array_handle_for_generic_get(receiver, receiver_reg, hoisted_data_ptr)?;
            let index_reg = self.stamp_unsigned_index(index_ty, index_reg)?;
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name(if element_expr_ty == TypeId::STRING {
                        "rt_array_get_text"
                    } else {
                        "rt_array_get"
                    }),
                    args: vec![receiver_reg, index_reg],
                });
                dest
            })?
        } else {
            let index_reg = if by_position && !has_loop_len_bound {
                self.position_of_index(index, index_ty, index_reg)?
            } else {
                index_reg
            };
            // Box the index as RuntimeValue if it's a native type
            let boxed_index = {
                let needs_int_boxing = receiver_is_array
                    || matches!(
                        index_ty,
                        TypeId::I8
                            | TypeId::I16
                            | TypeId::I32
                            | TypeId::I64
                            | TypeId::U8
                            | TypeId::U16
                            | TypeId::U32
                            | TypeId::U64
                    );
                let needs_bool_boxing = index_ty == TypeId::BOOL;
                // A position is a plain tagged integer, only a dict key needs
                // the exact u64 box (see the store in `lowering_stmt.rs`).
                if index_ty == TypeId::U64 && !by_position {
                    self.box_u64_runtime_value(index_reg)?
                } else if needs_int_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed,
                            value: index_reg,
                        });
                        boxed
                    })?
                } else if needs_bool_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(boxed),
                            target: CallTarget::from_name("rt_value_bool"),
                            args: vec![index_reg],
                        });
                        boxed
                    })?
                } else {
                    // String keys etc. are already RuntimeValues
                    index_reg
                }
            };
            // Use rt_index_get(collection_rv, index_rv) for arrays/strings/dicts
            let target = CallTarget::from_name("rt_index_get");
            let receiver_reg = self.array_handle_for_generic_get(receiver, receiver_reg, hoisted_data_ptr)?;
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target,
                    args: vec![receiver_reg, boxed_index],
                });
                dest
            })?
        };

        // rt_array_get returns RuntimeValue; unbox if the expected type is a native type
        let needs_int_unbox = matches!(
            element_expr_ty,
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
        let needs_float_unbox = matches!(element_expr_ty, TypeId::F32 | TypeId::F64);

        if element_expr_ty == TypeId::U64 {
            self.unbox_u64_runtime_value(raw_result)
        } else if needs_int_unbox {
            if std::env::var("FR_DRIVER_0002B_TRACE").is_ok() {
                eprintln!("[narrow-hit-1] expr_ty={:?}", element_expr_ty);
            }
            // FR-DRIVER-0002b array variant (A2): after UnboxInt produces an
            // i64-typed payload, narrow it to the actual element width so
            // `body::build_vreg_types` stamps the correct narrow TypeId on the
            // dest, letting `compile_binop` dispatch unsigned `>>` to `ushr`
            // for U8/U16/U32 (and signed `>>` to `sshr` for I8/I16/I32).
            let (to_bits, signed_opt): (u8, Option<bool>) = match element_expr_ty {
                TypeId::U8 => (8, Some(false)),
                TypeId::U16 => (16, Some(false)),
                TypeId::U32 => (32, Some(false)),
                TypeId::I8 => (8, Some(true)),
                TypeId::I16 => (16, Some(true)),
                TypeId::I32 => (32, Some(true)),
                // U64/I64/BOOL: keep i64-typed unboxed VReg unchanged.
                _ => (0, None),
            };
            self.with_func(|func, current_block| {
                let unboxed = func.new_vreg();
                let narrowed_opt = signed_opt.map(|_| func.new_vreg());
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::UnboxInt {
                    dest: unboxed,
                    value: raw_result,
                });
                if let (Some(narrowed), Some(signed)) = (narrowed_opt, signed_opt) {
                    block.instructions.push(MirInst::UnitNarrow {
                        dest: narrowed,
                        value: unboxed,
                        from_bits: 64,
                        to_bits,
                        signed,
                        overflow: UnitOverflowBehavior::Wrap,
                    });
                    narrowed
                } else {
                    unboxed
                }
            })
        } else if needs_float_unbox {
            self.with_func(|func, current_block| {
                let unboxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::UnboxFloat {
                    dest: unboxed,
                    value: raw_result,
                });
                unboxed
            })
        } else if element_expr_ty == TypeId::STRING {
            self.with_func(|func, current_block| {
                let typed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Cast {
                    dest: typed,
                    source: raw_result,
                    from_ty: TypeId::STRING,
                    to_ty: TypeId::STRING,
                });
                typed
            })
        } else {
            // Strings, arrays, objects are already usable as pointers
            Ok(raw_result)
        }
    }

    /// Unbox a raw `rt_index_get`-style RuntimeValue result to `element_expr_ty`,
    /// exactly mirroring the tail of `lower_index_expr` above (int unbox +
    /// narrow, float unbox, string cast, or heap-value passthrough). Extracted
    /// so `Dict.get_or` (lowering_expr_method.rs, task:
    /// dict_get_or_jit_not_found) can reuse the SAME tag-boxing-safe unbox
    /// logic as `d[k]`/`d.get(k)` instead of hand-duplicating it and risking a
    /// future tag-box fix landing in only one of the two call sites.
    pub(super) fn unbox_dict_read_result(&mut self, raw_result: VReg, element_expr_ty: TypeId) -> MirLowerResult<VReg> {
        let needs_int_unbox = matches!(
            element_expr_ty,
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
        let needs_float_unbox = matches!(element_expr_ty, TypeId::F32 | TypeId::F64);

        if element_expr_ty == TypeId::U64 {
            self.unbox_u64_runtime_value(raw_result)
        } else if needs_int_unbox {
            let (to_bits, signed_opt): (u8, Option<bool>) = match element_expr_ty {
                TypeId::U8 => (8, Some(false)),
                TypeId::U16 => (16, Some(false)),
                TypeId::U32 => (32, Some(false)),
                TypeId::I8 => (8, Some(true)),
                TypeId::I16 => (16, Some(true)),
                TypeId::I32 => (32, Some(true)),
                // U64/I64/BOOL: keep i64-typed unboxed VReg unchanged.
                _ => (0, None),
            };
            self.with_func(|func, current_block| {
                let unboxed = func.new_vreg();
                let narrowed_opt = signed_opt.map(|_| func.new_vreg());
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::UnboxInt {
                    dest: unboxed,
                    value: raw_result,
                });
                if let (Some(narrowed), Some(signed)) = (narrowed_opt, signed_opt) {
                    block.instructions.push(MirInst::UnitNarrow {
                        dest: narrowed,
                        value: unboxed,
                        from_bits: 64,
                        to_bits,
                        signed,
                        overflow: UnitOverflowBehavior::Wrap,
                    });
                    narrowed
                } else {
                    unboxed
                }
            })
        } else if needs_float_unbox {
            self.with_func(|func, current_block| {
                let unboxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::UnboxFloat {
                    dest: unboxed,
                    value: raw_result,
                });
                unboxed
            })
        } else if element_expr_ty == TypeId::STRING {
            self.with_func(|func, current_block| {
                let typed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Cast {
                    dest: typed,
                    source: raw_result,
                    from_ty: TypeId::STRING,
                    to_ty: TypeId::STRING,
                });
                typed
            })
        } else {
            // Strings, arrays, objects are already usable as pointers
            Ok(raw_result)
        }
    }
}
