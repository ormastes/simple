//! Collection expression lowering: Tuple, Array, VecLiteral, Dict, ArrayRepeat.

use super::lowering_core::{MirLowerResult, MirLowerer};
use crate::hir::{BinOp, HirExpr, HirExprKind, HirType, TypeId, UnaryOp};
use crate::mir::blocks::Terminator;
use crate::mir::effects::{CallTarget, LocalKind};
use crate::mir::function::MirLocal;
use crate::mir::instructions::{MirInst, VReg};

/// Above this many identical scalar elements an array literal is built by one
/// repeat call instead of one operand per element.
pub(super) const ARRAY_LITERAL_REPEAT_MIN: usize = 256;

impl<'a> MirLowerer<'a> {
    pub(super) fn lower_tuple_expr(&mut self, elements: &[HirExpr]) -> MirLowerResult<VReg> {
        let mut elem_regs = Vec::new();
        for elem in elements {
            let reg = self.lower_expr(elem)?;
            // A lambda element is a closure handle: boxing it as a scalar
            // would shift and corrupt the pointer (todo 1109). HIR types it
            // `fn(..) -> ..` since todo 1110, which the checks below never box.
            if matches!(elem.kind, HirExprKind::Lambda { .. }) {
                elem_regs.push(reg);
                continue;
            }
            // Box native-typed elements so they become RuntimeValues for the tuple
            let needs_int_boxing = matches!(
                elem.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            );
            let needs_float_boxing = matches!(elem.ty, TypeId::F32 | TypeId::F64);
            let needs_bool_boxing = elem.ty == TypeId::BOOL;
            if needs_int_boxing || needs_float_boxing || needs_bool_boxing {
                let boxed = if elem.ty == TypeId::U64 {
                    self.box_u64_runtime_value(reg)?
                } else if needs_bool_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(boxed),
                            target: CallTarget::from_name("rt_value_bool"),
                            args: vec![reg],
                        });
                        boxed
                    })?
                } else if needs_float_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxFloat {
                            dest: boxed,
                            value: reg,
                        });
                        boxed
                    })?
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
                elem_regs.push(boxed);
            } else {
                let reg = if self.hir_expr_yields_shared_struct(elem)
                    || self.pending_struct_array_copies.contains_key(&reg)
                {
                    self.copy_if_value_type(reg, elem.ty)?
                } else {
                    reg
                };
                elem_regs.push(reg);
            }
        }
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::TupleLit {
                dest,
                elements: elem_regs,
            });
            dest
        })
    }

    /// An array literal that becomes a packed `[f64]`: the slot it is bound to
    /// is exactly `[f64]` and every element is statically `f64`. A large literal
    /// of one repeated scalar keeps its single `rt_array_repeat` (boxed).
    pub(super) fn is_f64_lane_literal(&self, elements: &[HirExpr], array_ty: TypeId) -> bool {
        self.is_f64_lane_array(array_ty)
            && elements.iter().all(|elem| elem.ty == TypeId::F64)
            && !(elements.len() > ARRAY_LITERAL_REPEAT_MIN
                && Self::repeat_scalar_element(&elements[0])
                && elements.iter().all(|elem| elem == &elements[0]))
    }

    /// A repeat `[value; count]` that becomes a packed `[f64]`: the target slot
    /// is statically `[f64]`, the runtime provides the packed f64 lane, and the
    /// fill expression is statically `f64`.
    pub(super) fn is_f64_lane_repeat(&self, value: &HirExpr, array_ty: TypeId) -> bool {
        !self.array_push_returns_header && self.is_f64_lane_array(array_ty) && value.ty == TypeId::F64
    }

    /// Lower `expr` as the value of a slot declared `slot_ty` (a binding or an
    /// assignment target). An array literal or repeat becomes a packed `[f64]`
    /// only here (or in an equally declared struct field / return slot), where
    /// the DECLARED type says so: an expression typed `[f64]` by its elements
    /// may still be bound to an `[any]` slot, which must stay boxed.
    pub(super) fn lower_expr_for_slot(&mut self, slot_ty: TypeId, expr: &HirExpr) -> MirLowerResult<VReg> {
        let slot_is_array = self
            .type_registry
            .and_then(|tr| tr.get_array_element(slot_ty))
            .is_some();
        match &expr.kind {
            HirExprKind::Array(elements) if self.is_f64_lane_literal(elements, slot_ty) => {
                self.lower_f64_lane_literal(elements)
            }
            HirExprKind::Array(elements) if slot_is_array => self.lower_array_expr(elements, slot_ty),
            HirExprKind::ArrayRepeat { value, count } if self.is_f64_lane_repeat(value, slot_ty) => {
                self.lower_f64_array_repeat_expr(value, count, slot_ty)
            }
            HirExprKind::ArrayRepeat { value, count } if slot_is_array => {
                self.lower_array_repeat_expr(value, count, slot_ty)
            }
            _ => self.lower_expr(expr),
        }
    }

    /// Packed `[f64]` literal: raw doubles pushed straight into the buffer, no
    /// heap box per element. The typed push returns a bool, never the header
    /// (the lane is off for the FAM push ABI).
    pub(super) fn lower_f64_lane_literal(&mut self, elements: &[HirExpr]) -> MirLowerResult<VReg> {
        let capacity = if elements.is_empty() { 16 } else { elements.len() as i64 };
        let array_reg = self.with_func(|func, current_block| {
            let capacity_reg = func.new_vreg();
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest: capacity_reg,
                value: capacity,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_array_new_with_cap_f64"),
                args: vec![capacity_reg],
            });
            dest
        })?;
        for elem in elements {
            let value_reg = self.lower_expr(elem)?;
            self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_typed_f64_push"),
                    args: vec![array_reg, value_reg],
                });
            })?;
        }
        Ok(array_reg)
    }

    pub(super) fn lower_array_expr(&mut self, elements: &[HirExpr], outer_ty: TypeId) -> MirLowerResult<VReg> {
        // Detect u8 byte-array: elements typed U8, OR outer declared type is [u8] (elements may
        // be untyped I64 integer literals even when the declaration says [u8]).
        let outer_is_u8_array = self
            .type_registry
            .and_then(|tr| tr.get(outer_ty))
            .is_some_and(|t| matches!(t, HirType::Array { element, .. } if *element == TypeId::U8));
        let outer_is_u64_array = self
            .type_registry
            .and_then(|tr| tr.get(outer_ty))
            .is_some_and(|t| matches!(t, HirType::Array { element, .. } if *element == TypeId::U64));
        if elements.is_empty() && (outer_is_u8_array || outer_is_u64_array) {
            let capacity_reg = self.with_func(|func, current_block| {
                let reg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest: reg, value: 16 });
                reg
            })?;
            let target = if outer_is_u8_array {
                CallTarget::from_name("rt_byte_array_new")
            } else {
                CallTarget::from_name("rt_array_new_with_cap_u64")
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target,
                    args: vec![capacity_reg],
                });
                dest
            });
        }
        let outer_elem_for_pack = self.type_registry.and_then(|tr| tr.get_array_element(outer_ty));
        let outer_is_non_u8_narrow_int = outer_elem_for_pack
            .is_some_and(|et| Self::is_narrow_int_array_element(et) && et != TypeId::U8);
        let outer_is_tagged_optional = outer_elem_for_pack
            .is_some_and(|et| self.slot_holds_tagged_optional(et));
        if !elements.is_empty()
            && ((elements.iter().all(|elem| elem.ty == TypeId::U8)
                && !outer_is_non_u8_narrow_int
                && !outer_is_tagged_optional)
                || outer_is_u8_array)
        {
            if !self.array_push_returns_header && elements.len() > ARRAY_LITERAL_REPEAT_MIN {
                let first = &elements[0];
                if Self::repeat_scalar_element(first) && elements.iter().all(|elem| elem == first) {
                    let count_expr = HirExpr {
                        kind: HirExprKind::Integer(elements.len() as i64),
                        ty: TypeId::I64,
                    };
                    return self.lower_u8_array_repeat_expr(first, &count_expr);
                }
            }
            // Large constant `[u8]` literals (e.g. embedded SPIR-V / font tables)
            // emit a single static hex string + `rt_byte_array_from_hex` call
            // instead of 2 MIR instructions per byte in one giant basic block,
            // avoiding quadratic Cranelift compile time & memory blowup.
            if !self.array_push_returns_header
                && self.signed_word_lane
                && elements.len() >= 64
                && elements
                    .iter()
                    .all(|elem| matches!(elem.kind, HirExprKind::Integer(v) if (0..=255).contains(&v)))
            {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let mut hex = String::with_capacity(elements.len() * 2);
                for elem in elements {
                    if let HirExprKind::Integer(v) = elem.kind {
                        let b = v as u8;
                        hex.push(HEX[(b >> 4) as usize] as char);
                        hex.push(HEX[(b & 0x0f) as usize] as char);
                    }
                }
                return self.with_func(|func, current_block| {
                    let hex_reg = func.new_vreg();
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstString {
                        dest: hex_reg,
                        value: hex,
                    });
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_byte_array_from_hex"),
                        args: vec![hex_reg],
                    });
                    dest
                });
            }
            let capacity = elements.len() as i64;
            let capacity_reg = self.with_func(|func, current_block| {
                let reg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: reg,
                    value: capacity,
                });
                reg
            })?;
            let mut array_reg = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_byte_array_new"),
                    args: vec![capacity_reg],
                });
                dest
            })?;
            for elem in elements {
                let value_reg = self.lower_expr(elem)?;
                let pushed = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_typed_bytes_u8_push"),
                        args: vec![array_reg, value_reg],
                    });
                    dest
                })?;
                if self.array_push_returns_header {
                    array_reg = pushed;
                }
            }
            return Ok(array_reg);
        }

        if !elements.is_empty()
            && ((elements.iter().all(|elem| elem.ty == TypeId::U64)
                && !outer_is_non_u8_narrow_int
                && !outer_is_u8_array
                && !outer_is_tagged_optional)
                || outer_is_u64_array)
        {
            let capacity = elements.len() as i64;
            let capacity_reg = self.with_func(|func, current_block| {
                let reg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: reg,
                    value: capacity,
                });
                reg
            })?;
            let mut array_reg = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_array_new_with_cap_u64"),
                    args: vec![capacity_reg],
                });
                dest
            })?;
            for elem in elements {
                let value_reg = self.lower_expr(elem)?;
                let pushed = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_typed_words_u64_push"),
                        args: vec![array_reg, value_reg],
                    });
                    dest
                })?;
                if self.array_push_returns_header {
                    array_reg = pushed;
                }
            }
            return Ok(array_reg);
        }

        let has_function_elements = elements.iter().any(|elem| {
            matches!(elem.kind, HirExprKind::Lambda { .. })
                || self
                    .type_registry
                    .and_then(|tr| tr.get(elem.ty))
                    .is_some_and(|ty| matches!(ty, HirType::Function { .. }))
        }) || self.type_registry.and_then(|tr| tr.get(outer_ty)).is_some_and(|ty| {
            matches!(
                ty,
                HirType::Array { element, .. }
                    if self
                        .type_registry
                        .and_then(|tr| tr.get(*element))
                        .is_some_and(|element_ty| matches!(element_ty, HirType::Function { .. }))
            )
        });

        if has_function_elements {
            let outer_function_element = self
                .type_registry
                .and_then(|tr| tr.get(outer_ty))
                .and_then(|ty| match ty {
                    HirType::Array { element, .. } => Some(*element),
                    _ => None,
                })
                .and_then(|element| self.type_registry.and_then(|tr| tr.get(element)))
                .is_some_and(|element_ty| matches!(element_ty, HirType::Function { .. }));
            let capacity = elements.len() as i64;
            let capacity_reg = self.with_func(|func, current_block| {
                let reg = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: reg,
                    value: capacity,
                });
                reg
            })?;
            let mut array_reg = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_array_new"),
                    args: vec![capacity_reg],
                });
                dest
            })?;
            let outer_elem_ty = self.type_registry.and_then(|tr| tr.get_array_element(outer_ty));
            let outer_elem_is_array = outer_elem_ty
                .and_then(|et| self.type_registry.and_then(|tr| tr.get_array_element(et)))
                .is_some();
            for elem in elements {
                let reg = match (&elem.kind, outer_elem_ty) {
                    (HirExprKind::Array(inner_elems), Some(et)) if outer_elem_is_array => {
                        self.lower_array_expr(inner_elems, et)?
                    }
                    (HirExprKind::ArrayRepeat { value, count }, Some(et)) if outer_elem_is_array => {
                        self.lower_array_repeat_expr(value, count, et)?
                    }
                    _ => self.lower_expr(elem)?,
                };
                let elem_is_function = outer_function_element
                    || matches!(elem.kind, HirExprKind::Lambda { .. })
                    || self
                        .type_registry
                        .and_then(|tr| tr.get(elem.ty))
                        .is_some_and(|ty| matches!(ty, HirType::Function { .. }));
                let reg = if !elem_is_function
                    && (self.struct_array_copies.contains_key(&(elem as *const HirExpr as usize))
                        || self.single_place_array_struct_copies.contains(&(elem as *const HirExpr as usize)))
                {
                    self.copy_if_value_type(reg, elem.ty)?
                } else {
                    reg
                };
                let needs_int_boxing = matches!(
                    elem.ty,
                    TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                );
                let needs_float_boxing = matches!(elem.ty, TypeId::F32 | TypeId::F64);
                let needs_bool_boxing = elem.ty == TypeId::BOOL;
                let pushed = if elem_is_function {
                    reg
                } else if needs_bool_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(boxed),
                            target: CallTarget::from_name("rt_value_bool"),
                            args: vec![reg],
                        });
                        boxed
                    })?
                } else if needs_float_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxFloat {
                            dest: boxed,
                            value: reg,
                        });
                        boxed
                    })?
                } else if elem.ty == TypeId::U64
                    && !outer_elem_ty.is_some_and(Self::is_narrow_int_array_element)
                {
                    self.box_u64_runtime_value(reg)?
                } else if needs_int_boxing {
                    let narrowed = match outer_elem_ty {
                        Some(et) if Self::is_narrow_int_array_element(et) => {
                            self.narrow_int_for_array_element(et, reg, elem.ty)?
                        }
                        _ => reg,
                    };
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed,
                            value: narrowed,
                        });
                        boxed
                    })?
                } else {
                    reg
                };
                let pushed_dest = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_array_push"),
                        args: vec![array_reg, pushed],
                    });
                    dest
                })?;
                if self.array_push_returns_header {
                    array_reg = pushed_dest;
                }
            }
            return Ok(array_reg);
        }

        // A large literal of one repeated side-effect-free scalar -- what HIR
        // produces for `[NAME; 72200]` -- becomes a single rt_array_repeat.
        // Lowering it element by element put ~144K instructions into one
        // function (font_renderer.spl `_kern_ascii_vals`), and Cranelift
        // regalloc spent ~344 s on that one `__module_init_dynamic` per run.
        // The array is identical: every slot holds the same boxed scalar the
        // per-element path would have produced, and loading a literal, local
        // or global once instead of N times is unobservable. Only this
        // generic branch is affected; byte, u64-word and function arrays
        // returned above.
        if elements.len() > ARRAY_LITERAL_REPEAT_MIN {
            let first = &elements[0];
            if Self::repeat_scalar_element(first) && elements.iter().all(|elem| elem == first) {
                // Same boxing per type as the per-element loop below.
                let outer_elem_ty = self.type_registry.and_then(|tr| tr.get_array_element(outer_ty));
                let reg = self.lower_expr(first)?;
                let boxed = if matches!(first.ty, TypeId::F32 | TypeId::F64) {
                    self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxFloat { dest, value: reg });
                        dest
                    })?
                } else if first.ty == TypeId::BOOL {
                    self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(dest),
                            target: CallTarget::from_name("rt_value_bool"),
                            args: vec![reg],
                        });
                        dest
                    })?
                } else if let Some(et) = outer_elem_ty.filter(|&et| Self::is_narrow_int_array_element(et)) {
                    let narrowed = self.narrow_int_for_array_element(et, reg, first.ty)?;
                    self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::BoxInt {
                            dest,
                            value: narrowed,
                        });
                        dest
                    })?
                } else {
                    self.box_int_operand(reg, first.ty)?
                };
                let count = elements.len() as i64;
                return self.with_func(|func, current_block| {
                    let count_reg = func.new_vreg();
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt {
                        dest: count_reg,
                        value: count,
                    });
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_array_repeat"),
                        args: vec![boxed, count_reg],
                    });
                    dest
                });
            }
        }

        let outer_elem_ty = self.type_registry.and_then(|tr| tr.get_array_element(outer_ty));
        // Large constant integer-byte array literals (e.g. embedded SPIR-V shaders
        // returned from `fn () -> [u8]` where the literal's HIR type is `[i64]`):
        // emit 2 MIR instructions (`ConstString` + `rt_array_from_hex_bytes`)
        // instead of 2*N per-element `ConstInt` + `BoxInt` + `ArrayLit` operands.
        if !self.array_push_returns_header
            && self.signed_word_lane
            && elements.len() >= 64
            && outer_elem_ty.is_none_or(|et| {
                matches!(
                    et,
                    TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::ANY
                )
            })
            && elements.iter().all(|elem| {
                matches!(elem.kind, HirExprKind::Integer(v) if (0..=255).contains(&v))
                    && matches!(
                        elem.ty,
                        TypeId::I8
                            | TypeId::I16
                            | TypeId::I32
                            | TypeId::I64
                            | TypeId::U8
                            | TypeId::U16
                            | TypeId::U32
                    )
            })
        {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let mut hex = String::with_capacity(elements.len() * 2);
            for elem in elements {
                if let HirExprKind::Integer(v) = elem.kind {
                    let b = v as u8;
                    hex.push(HEX[(b >> 4) as usize] as char);
                    hex.push(HEX[(b & 0x0f) as usize] as char);
                }
            }
            return self.with_func(|func, current_block| {
                let hex_reg = func.new_vreg();
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstString {
                    dest: hex_reg,
                    value: hex,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_array_from_hex_bytes"),
                    args: vec![hex_reg],
                });
                dest
            });
        }
        let outer_elem_is_array = outer_elem_ty
            .and_then(|et| self.type_registry.and_then(|tr| tr.get_array_element(et)))
            .is_some();
        let mut elem_regs = Vec::new();
        for (elem_index, elem) in elements.iter().enumerate() {
            let reg = match (&elem.kind, outer_elem_ty) {
                (HirExprKind::Array(inner_elems), Some(et)) if outer_elem_is_array => {
                    self.lower_array_expr(inner_elems, et)?
                }
                (HirExprKind::ArrayRepeat { value, count }, Some(et)) if outer_elem_is_array => {
                    self.lower_array_repeat_expr(value, count, et)?
                }
                _ => self.lower_expr(elem)?,
            };
            // Box native-typed elements so they become RuntimeValues for the array
            let needs_int_boxing = matches!(
                elem.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            );
            let needs_float_boxing = matches!(elem.ty, TypeId::F32 | TypeId::F64);
            let needs_bool_boxing = elem.ty == TypeId::BOOL;
            if needs_int_boxing || needs_float_boxing || needs_bool_boxing {
                let boxed = if let Some(boxed_float) = outer_elem_ty
                    .map(|et| self.box_int_for_optional_float(et, elem.ty, reg))
                    .transpose()?
                    .flatten()
                {
                    boxed_float
                } else if elem.ty == TypeId::U64
                    && !outer_elem_ty.is_some_and(Self::is_narrow_int_array_element)
                {
                    self.box_u64_runtime_value(reg)?
                } else if needs_bool_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(boxed),
                            target: CallTarget::from_name("rt_value_bool"),
                            args: vec![reg],
                        });
                        boxed
                    })?
                } else if needs_float_boxing {
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxFloat {
                            dest: boxed,
                            value: reg,
                        });
                        boxed
                    })?
                } else {
                    let narrowed = match outer_elem_ty {
                        Some(et) if Self::is_narrow_int_array_element(et) => {
                            self.narrow_int_for_array_element(et, reg, elem.ty)?
                        }
                        _ => reg,
                    };
                    self.with_func(|func, current_block| {
                        let boxed = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::BoxInt {
                            dest: boxed,
                            value: narrowed,
                        });
                        boxed
                    })?
                };
                elem_regs.push(boxed);
            } else {
                // A value struct place that the SAME literal repeats (`[x, x]`,
                // `[s.f, s.f]`) or that `stored_array_copy` planned for private
                // array-field buffers (`[v]`, `[v, u]`) is snapshotted, as the
                // interpreter does. A single-mention place with no planned array
                // copy (`Inner(a: 1)` or `[self.builder]` passed to a pointer-identity
                // transient promotion callee) is stored as-is; the fresh-array release
                // treats single-mention places as NOT owned (`array_literal_dup_place`).
                // Fresh values are not places. Class/scalar/text decline in `copy_if_value_type`.
                let is_place = super::returned_struct_free::array_literal_dup_place(elements, elem_index)
                    || self.struct_array_copies.contains_key(&(elem as *const HirExpr as usize))
                    || self.single_place_array_struct_copies.contains(&(elem as *const HirExpr as usize));
                // A planned value-struct store (`decide_struct`) never moves.
                let moved = self.array_param_moves.contains(&(elem as *const HirExpr))
                    && !self.struct_array_copies.contains_key(&(elem as *const HirExpr as usize));
                let reg = if is_place && !moved { self.copy_if_value_type(reg, elem.ty)? } else { reg };
                // Strings, objects, etc. are already RuntimeValues
                elem_regs.push(reg);
            }
        }
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ArrayLit {
                dest,
                elements: elem_regs,
            });
            dest
        })
    }

    /// Scalar element whose single evaluation is indistinguishable from N
    /// evaluations: a numeric/bool literal, a negated numeric literal, or a
    /// plain local/global read of a numeric/bool type.
    pub(super) fn repeat_scalar_element(elem: &HirExpr) -> bool {
        let scalar_ty = matches!(
            elem.ty,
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
        );
        if !scalar_ty {
            return false;
        }
        match &elem.kind {
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Local(_)
            | HirExprKind::Global(_) => true,
            HirExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => matches!(operand.kind, HirExprKind::Integer(_) | HirExprKind::Float(_)),
            _ => false,
        }
    }

    pub(super) fn lower_vec_literal_expr(&mut self, elements: &[HirExpr]) -> MirLowerResult<VReg> {
        let mut elem_regs = Vec::new();
        for elem in elements {
            elem_regs.push(self.lower_expr(elem)?);
        }
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::VecLit {
                dest,
                elements: elem_regs,
            });
            dest
        })
    }

    /// Tag a native integer VReg into a RuntimeValue when `ty` is an integer
    /// type, mirroring the array-literal element boxing above. Non-integer
    /// operands (strings, heap handles, floats, bools) pass through unchanged.
    fn box_int_operand(&mut self, reg: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        if ty == TypeId::U64 {
            return self.box_u64_runtime_value(reg);
        }
        let needs_int_boxing = matches!(
            ty,
            TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        );
        if !needs_int_boxing {
            return Ok(reg);
        }
        self.with_func(|func, current_block| {
            let boxed = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::BoxInt {
                dest: boxed,
                value: reg,
            });
            boxed
        })
    }

    pub(super) fn lower_dict_expr(&mut self, pairs: &[(HirExpr, HirExpr)]) -> MirLowerResult<VReg> {
        // Create an empty dict and insert pairs
        // Dict is represented as a runtime value (i64 pointer)
        let pairs_count = pairs.len();

        // Emit call to create empty dict with capacity
        let capacity = std::cmp::max(8, pairs_count * 2) as i64;
        let capacity_reg = self.with_func(|func, current_block| {
            let reg = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest: reg,
                value: capacity,
            });
            reg
        })?;

        let dict_target = CallTarget::from_name("rt_dict_new");
        let dict_reg = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: dict_target,
                args: vec![capacity_reg],
            });
            dest
        })?;

        // Insert each pair.
        //
        // `rt_dict_set(dict, key, value)` takes TAGGED RuntimeValues: it hashes
        // the key with `value_hash` and compares with `rt_value_eq`. Every dict
        // READ path already tags an integer key (`d[k]` lowers to BoxInt +
        // rt_index_get; `d.contains_key(k)` / `d.get(k)` wrap_value the key into
        // rt_box_int), so a dict LITERAL that stored the RAW native integer
        // hashed into a different bucket and every later read missed:
        // `{1: 10, 2: 20}` gave `d[2] == nil` and `d.contains_key(1) == false`
        // under the Cranelift JIT, while the interpreter — which boxes on both
        // sides — was correct. Only key 0 survived, because `0 << 3 == 0`.
        // Box on the WRITE side to match the reads and the runtime contract.
        //
        // VALUES, mirroring keys (task: dict_value_read_returns_tag_boxed_word).
        // The stored VALUE had an analogous but NOT identical asymmetry: a raw
        // (unboxed) integer value whose low 3 bits are 0 reads back as `v >> 3`
        // on the Cranelift JIT, so `{"a": 8}` yielded `d["a"] == 1` while
        // `{"a": 1}.get("a")` was "accidentally correct" (`1` has non-zero low
        // bits, so `UnboxInt`'s tag check — see `MirInst::UnboxInt` codegen,
        // Task #123 — left it passed through raw instead of shifting). Boxing
        // the value here is NOT a self-contained fix on its own: `d[k]`
        // unboxes its result (see `lower_index_expr`), but until now the
        // `Dict.get` lowering emitted NO UnboxInt at all, so boxing the value
        // without also unboxing `.get()` would turn `{"a": 1}.get("a")` from
        // accidentally-correct `1` into wrongly-boxed `8`. Both sides now land
        // together: this box here, plus the `.get()` route through
        // `lower_index_expr` in `lowering_expr_method.rs` (search
        // `receiver_is_dict`).
        //
        // FLOAT values take the same lossless box as array/tuple elements.
        // A raw f64 bit-pattern whose low 3 bits alias TAG_FLOAT (0b010) was
        // read back by `UnboxFloat` -> `rt_value_as_float` as a legacy inline
        // float, shifting the payload and zeroing the low 3 mantissa bits
        // (`{"k": 0.1}` read as 0.09999999999999998,
        // seed_jit_dict_f64_literal_value_read_loses_low_mantissa_bits_2026-11-27).
        // Bool VALUE tagging remains a follow-up (the raw 0/1 word currently
        // round-trips through the integer readers).
        for (key_expr, value_expr) in pairs {
            let key_reg = self.lower_expr(key_expr)?;
            // Boolean keys must match tagged membership/index reads. Preserve
            // the existing write ABI for every other key type, including floats.
            let key_reg = if key_expr.ty == TypeId::BOOL {
                self.box_arg_for_any_param(key_reg, key_expr)?
            } else {
                self.box_int_operand(key_reg, key_expr.ty)?
            };
            let value_reg = self.lower_expr(value_expr)?;
            let value_reg = if matches!(value_expr.ty, TypeId::F32 | TypeId::F64) {
                self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BoxFloat {
                        dest: boxed,
                        value: value_reg,
                    });
                    boxed
                })?
            } else {
                self.box_int_operand(value_reg, value_expr.ty)?
            };
            let insert_target = CallTarget::from_name("rt_dict_set");
            self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: insert_target,
                    args: vec![dict_reg, key_reg, value_reg],
                });
            })?;
        }

        Ok(dict_reg)
    }

    fn is_zero_byte_hir_expr(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Integer(n) => (*n & 0xFF) == 0,
            HirExprKind::Cast { expr, .. } => Self::is_zero_byte_hir_expr(expr),
            _ => false,
        }
    }

    fn clamp_non_negative_repeat_count(&mut self, count: &HirExpr, count_reg: VReg) -> MirLowerResult<VReg> {
        if let HirExprKind::Integer(n) = &count.kind {
            if *n <= 0 {
                return self.with_func(|func, current_block| {
                    let zero = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                    zero
                });
            }
            return Ok(count_reg);
        }
        if Self::is_unsigned_int_type(count.ty) {
            return Ok(count_reg);
        }

        // Normalize narrow signed widths (i8/i16/i32) to i64 before storing
        // into the signed i64 clamp slot.
        let count_i64 = if matches!(count.ty, TypeId::I8 | TypeId::I16 | TypeId::I32) {
            self.with_func(|func, current_block| {
                let cast = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Cast {
                    dest: cast,
                    source: count_reg,
                    from_ty: count.ty,
                    to_ty: TypeId::I64,
                });
                cast
            })?
        } else {
            self.unbox_scalar_for_raw_slot(TypeId::I64, count.ty, count_reg)?
        };

        let temp_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$u8_repeat_count_{}", index),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;
        let (temp_addr, cond_reg, signed_count_reg) = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let signed_count = func.new_vreg();
            let zero = func.new_vreg();
            let cond = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: count_i64,
                ty: TypeId::I64,
            });
            // Load from a TypeId::I64 slot so BinOp::Gt uses signed comparison.
            block.instructions.push(MirInst::Load {
                dest: signed_count,
                addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::BinOp {
                dest: cond,
                op: BinOp::Gt,
                left: signed_count,
                right: zero,
            });
            (addr, cond, signed_count)
        })?;
        let (then_id, else_id, merge_id) = self.with_func(|func, current_block| {
            let then_id = func.new_block();
            let else_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.terminator = Terminator::Branch {
                cond: cond_reg,
                then_block: then_id,
                else_block: else_id,
            };
            (then_id, else_id, merge_id)
        })?;

        self.set_current_block(then_id)?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr: temp_addr,
                value: signed_count_reg,
                ty: TypeId::I64,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(else_id)?;
        self.with_func(|func, current_block| {
            let zero = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::Store {
                addr: temp_addr,
                value: zero,
                ty: TypeId::I64,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(merge_id)?;
        self.with_func(|func, current_block| {
            let clamped = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Load {
                dest: clamped,
                addr: temp_addr,
                ty: TypeId::I64,
            });
            clamped
        })
    }

    /// Lower a `[u8]` repeat `[value; count]` into a `BYTE_PACKED` runtime
    /// array so copies (`rt_array_copy`) and appends (`rt_typed_bytes_u8_push`)
    /// keep 1-byte backing storage instead of 8-byte tagged slots.
    pub(super) fn lower_u8_array_repeat_expr(&mut self, value: &HirExpr, count: &HirExpr) -> MirLowerResult<VReg> {
        let raw_value_reg = self.lower_expr(value)?;
        let raw_value_reg = self.unbox_scalar_for_raw_slot(TypeId::U8, value.ty, raw_value_reg)?;
        let count_reg = self.lower_expr(count)?;
        let clamped_count = self.clamp_non_negative_repeat_count(count, count_reg)?;
        let arr_reg = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_byte_array_new_len"),
                args: vec![clamped_count],
            });
            dest
        })?;
        if !Self::is_zero_byte_hir_expr(value) {
            self.with_func(|func, current_block| {
                let zero = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_fill_span"),
                    args: vec![arr_reg, zero, clamped_count, raw_value_reg],
                });
            })?;
        }
        Ok(arr_reg)
    }

    /// Lower a `[f64]` repeat `[value; count]` into an `F64_PACKED` runtime
    /// array via `rt_array_new_with_cap_f64` and a raw `rt_typed_f64_push`
    /// fill loop so subsequent stores write raw doubles in place without
    /// per-write float heap boxing.
    pub(super) fn lower_f64_array_repeat_expr(
        &mut self,
        value: &HirExpr,
        count: &HirExpr,
        outer_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let raw_value_reg = self.lower_expr(value)?;
        let count_reg = self.lower_expr(count)?;
        let clamped_count = self.clamp_non_negative_repeat_count(count, count_reg)?;

        let (arr_local, val_local, count_local, index_local) = self.with_func(|func, _| {
            let base = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$f64_repeat_arr_{}", base),
                ty: outer_ty,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            func.locals.push(MirLocal {
                name: format!("$f64_repeat_val_{}", base + 1),
                ty: TypeId::F64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            func.locals.push(MirLocal {
                name: format!("$f64_repeat_count_{}", base + 2),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            func.locals.push(MirLocal {
                name: format!("$f64_repeat_idx_{}", base + 3),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            (base, base + 1, base + 2, base + 3)
        })?;

        let (cond_block, body_block, done_block) = self.with_func(|func, current_block| {
            let cond_block = func.new_block();
            let body_block = func.new_block();
            let done_block = func.new_block();

            let arr = func.new_vreg();
            let arr_addr = func.new_vreg();
            let val_addr = func.new_vreg();
            let count_addr = func.new_vreg();
            let idx_addr = func.new_vreg();
            let zero = func.new_vreg();

            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(arr),
                target: CallTarget::from_name("rt_array_new_with_cap_f64"),
                args: vec![clamped_count],
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: arr_addr,
                local_index: arr_local,
            });
            block.instructions.push(MirInst::Store {
                addr: arr_addr,
                value: arr,
                ty: outer_ty,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: val_addr,
                local_index: val_local,
            });
            block.instructions.push(MirInst::Store {
                addr: val_addr,
                value: raw_value_reg,
                ty: TypeId::F64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: count_addr,
                local_index: count_local,
            });
            block.instructions.push(MirInst::Store {
                addr: count_addr,
                value: clamped_count,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: index_local,
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::Store {
                addr: idx_addr,
                value: zero,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(cond_block);
            (cond_block, body_block, done_block)
        })?;

        self.set_current_block(cond_block)?;
        self.with_func(|func, current_block| {
            let idx_addr = func.new_vreg();
            let idx = func.new_vreg();
            let count_addr = func.new_vreg();
            let count_val = func.new_vreg();
            let more = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: index_local,
            });
            block.instructions.push(MirInst::Load {
                dest: idx,
                addr: idx_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: count_addr,
                local_index: count_local,
            });
            block.instructions.push(MirInst::Load {
                dest: count_val,
                addr: count_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: more,
                op: BinOp::Lt,
                left: idx,
                right: count_val,
            });
            block.terminator = Terminator::Branch {
                cond: more,
                then_block: body_block,
                else_block: done_block,
            };
        })?;

        self.set_current_block(body_block)?;
        self.with_func(|func, current_block| {
            let arr_addr = func.new_vreg();
            let arr = func.new_vreg();
            let val_addr = func.new_vreg();
            let val = func.new_vreg();
            let idx_addr = func.new_vreg();
            let idx = func.new_vreg();
            let one = func.new_vreg();
            let next_idx = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: arr_addr,
                local_index: arr_local,
            });
            block.instructions.push(MirInst::Load {
                dest: arr,
                addr: arr_addr,
                ty: outer_ty,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: val_addr,
                local_index: val_local,
            });
            block.instructions.push(MirInst::Load {
                dest: val,
                addr: val_addr,
                ty: TypeId::F64,
            });
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_typed_f64_push"),
                args: vec![arr, val],
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: index_local,
            });
            block.instructions.push(MirInst::Load {
                dest: idx,
                addr: idx_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: next_idx,
                op: BinOp::Add,
                left: idx,
                right: one,
            });
            block.instructions.push(MirInst::Store {
                addr: idx_addr,
                value: next_idx,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(cond_block);
        })?;

        self.set_current_block(done_block)?;
        self.with_func(|func, current_block| {
            let arr_addr = func.new_vreg();
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: arr_addr,
                local_index: arr_local,
            });
            block.instructions.push(MirInst::Load {
                dest,
                addr: arr_addr,
                ty: outer_ty,
            });
            dest
        })
    }

    pub(super) fn lower_array_repeat_expr(
        &mut self,
        value: &HirExpr,
        count: &HirExpr,
        outer_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let outer_elem_for_pack = self.type_registry.and_then(|tr| tr.get_array_element(outer_ty));
        let outer_is_u8_array = outer_elem_for_pack == Some(TypeId::U8);
        let outer_is_tagged_optional = outer_elem_for_pack
            .is_some_and(|et| self.slot_holds_tagged_optional(et));
        if !self.array_push_returns_header && ((value.ty == TypeId::U8 && !outer_is_tagged_optional) || outer_is_u8_array) {
            return self.lower_u8_array_repeat_expr(value, count);
        }
        // Array repeat: [value; count] - creates array with count copies of value
        let raw_value_reg = self.lower_expr(value)?;
        let count_reg = self.lower_expr(count)?;
        let outer_elem_ty = self.type_registry.and_then(|tr| tr.get_array_element(outer_ty));
        let value_is_int = matches!(
            value.ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
        );
        let value_reg = if let Some(et) = outer_elem_ty
            .filter(|&et| Self::is_narrow_int_array_element(et) && (value_is_int || value.ty == TypeId::ANY))
        {
            let unboxed = if value.ty == TypeId::ANY {
                self.unbox_scalar_for_raw_slot(et, TypeId::ANY, raw_value_reg)?
            } else {
                raw_value_reg
            };
            let from_ty = if value.ty == TypeId::ANY { TypeId::I64 } else { value.ty };
            let narrowed = self.narrow_int_for_array_element(et, unboxed, from_ty)?;
            self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::BoxInt {
                    dest: boxed,
                    value: narrowed,
                });
                boxed
            })?
        } else {
            self.box_value_as_runtime(raw_value_reg, value.ty)?
        };

        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_array_repeat"),
                args: vec![value_reg, count_reg],
            });
            dest
        })
    }
}
