//! Basic operation instruction compilation.
//!
//! Handles simple operations: copy, cast, unary operations, and spread.

use cranelift_codegen::ir::{types, InstBuilder, MemFlags};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;

use crate::hir::{TypeId, UnaryOp};
use crate::mir::VReg;

use super::helpers::adapted_call;
use super::{InstrContext, InstrResult};

/// Is `vreg` the result of a direct `Call`? Only consulted on the rare
/// float->int cast whose source is an i64 register, so the linear scan is not
/// on any hot path.
fn vreg_defined_by_call(func: &crate::mir::MirFunction, vreg: VReg) -> bool {
    func.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|inst| matches!(inst, crate::mir::MirInst::Call { dest: Some(d), .. } if *d == vreg))
    })
}

fn runtime_integer_cast_requires_decode(from_ty: TypeId, to_ty: TypeId) -> bool {
    matches!(from_ty, TypeId::ANY | TypeId::STRING)
        && matches!(
            to_ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        )
}

/// Compile Copy instruction: copies a value from one register to another
pub fn compile_copy<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    _builder: &mut FunctionBuilder,
    dest: VReg,
    src: VReg,
) -> InstrResult<()> {
    let val = match ctx.vreg_values.get(&src) {
        Some(&v) => v,
        None => return Err(format!("Copy: source vreg {:?} not found", src)),
    };
    ctx.vreg_values.insert(dest, val);
    Ok(())
}

/// Compile Cast instruction: type conversion between numeric types
pub fn compile_cast<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    source: VReg,
    from_ty: TypeId,
    to_ty: TypeId,
) -> InstrResult<()> {
    let src_val = match ctx.vreg_values.get(&source) {
        Some(&v) => v,
        None => return Err(format!("Cast: source vreg {:?} not found", source)),
    };

    if std::env::var("SIMPLE_DEBUG_CAST_TY").is_ok() {
        eprintln!("[cast-ty] from={:?} to={:?}", from_ty, to_ty);
    }

    // `any as bool`: the source is a tagged RuntimeValue whose FALSE is a
    // non-zero word, so the default copy below read every boxed bool as true.
    // Decode with the interpreter's `as bool` semantics (truthiness).
    if from_ty == TypeId::ANY && to_ty == TypeId::BOOL {
        let decoded = super::helpers::call_runtime_1(ctx, builder, "rt_value_truthy", src_val);
        ctx.vreg_values.insert(dest, decoded);
        return Ok(());
    }

    // `text as bool`: non-empty is true, empty is false (bool_cast::from_str).
    // Bug: doc/08_tracking/bug/db/seed_jit_cast_to_bool_of_text_and_float_wrong_2026-12-24.sdn
    if from_ty == TypeId::STRING && to_ty == TypeId::BOOL {
        let len_val = super::helpers::call_runtime_1(ctx, builder, "rt_string_len", src_val);
        let zero = builder.ins().iconst(types::I64, 0);
        let non_empty = builder.ins().icmp(
            cranelift_codegen::ir::condcodes::IntCC::SignedGreaterThan,
            len_val,
            zero,
        );
        ctx.vreg_values.insert(dest, non_empty);
        return Ok(());
    }

    // `f32`/`f64 as bool`: non-zero is true, zero is false (bool_cast::from_float).
    // Cross-block/call floats can arrive as i64 bit patterns of the promoted f64.
    // Bug: doc/08_tracking/bug/db/seed_jit_cast_to_bool_of_text_and_float_wrong_2026-12-24.sdn
    if to_ty == TypeId::BOOL
        && (from_ty == TypeId::F32
            || from_ty == TypeId::F64
            || matches!(builder.func.dfg.value_type(src_val), types::F32 | types::F64))
    {
        let src_clif_ty = builder.func.dfg.value_type(src_val);
        let fval = if src_clif_ty == types::I64 {
            builder.ins().bitcast(types::F64, MemFlags::new(), src_val)
        } else if src_clif_ty == types::I32 && from_ty == TypeId::F32 {
            builder.ins().bitcast(types::F32, MemFlags::new(), src_val)
        } else {
            src_val
        };
        let fval_ty = builder.func.dfg.value_type(fval);
        if fval_ty.is_float() {
            let zero_f = if fval_ty == types::F32 {
                builder.ins().f32const(0.0)
            } else {
                builder.ins().f64const(0.0)
            };
            let non_zero = builder
                .ins()
                .fcmp(cranelift_codegen::ir::condcodes::FloatCC::NotEqual, fval, zero_f);
            ctx.vreg_values.insert(dest, non_zero);
            return Ok(());
        }
    }

    if runtime_integer_cast_requires_decode(from_ty, to_ty) {
        match to_ty {
            TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64 => {
                let unwrap_name = if to_ty == TypeId::U64 {
                    "rt_value_as_u64"
                } else {
                    "rt_value_as_int"
                };
                let unwrap_id = ctx
                    .runtime_funcs
                    .get(unwrap_name)
                    .copied()
                    .ok_or_else(|| format!("Cast: runtime function {unwrap_name} not declared"))?;
                let unwrap_ref = ctx.module.declare_func_in_func(unwrap_id, builder.func);
                let unwrapped = adapted_call(builder, unwrap_ref, &[src_val]);
                let raw_i64 = builder.inst_results(unwrapped)[0];
                let target_ty = match to_ty {
                    TypeId::I8 | TypeId::U8 => types::I8,
                    TypeId::I16 | TypeId::U16 => types::I16,
                    TypeId::I32 | TypeId::U32 => types::I32,
                    _ => types::I64,
                };
                let narrowed = if target_ty == types::I64 {
                    raw_i64
                } else {
                    builder.ins().ireduce(target_ty, raw_i64)
                };
                ctx.vreg_values.insert(dest, narrowed);
                return Ok(());
            }
            _ => {}
        }
    }

    // Determine source and target types.
    //
    // Defensive: MIR lowering occasionally annotates a float-producing
    // expression with an integer source type (e.g. `(a.to_f32() * opacity).to_u32()`
    // in browser_engine `_apply_opacity`, where the multiplication's result vreg
    // is left typed as i32/u32 even though codegen emitted `fmul` and the runtime
    // value is f32). Honor the actual cranelift value type so we don't dispatch a
    // bare `ireduce` on a float — the verifier rejects that with
    // "ireduce.i32 vN: arg type f32 failed to satisfy type set".
    let actual_src_ty = builder.func.dfg.value_type(src_val);
    let actual_is_float = actual_src_ty == types::F32 || actual_src_ty == types::F64;
    let is_from_float = from_ty == TypeId::F64 || from_ty == TypeId::F32 || actual_is_float;
    let is_to_float = to_ty == TypeId::F64 || to_ty == TypeId::F32;
    let to_int_width = match to_ty {
        TypeId::I8 | TypeId::U8 => Some(types::I8),
        TypeId::I16 | TypeId::U16 => Some(types::I16),
        TypeId::I32 | TypeId::U32 => Some(types::I32),
        TypeId::I64 | TypeId::U64 => Some(types::I64),
        _ => None,
    };
    let to_signed = matches!(to_ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64);
    let from_signed = matches!(from_ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64);

    let val = if from_ty == TypeId::STRING && is_to_float {
        // Text cannot be cast to a float; report the interpreter's type error
        // instead of reading the first byte.
        // Bug: doc/08_tracking/bug/db/text_cast_to_int_differs_by_lane_2026-12-25.sdn
        let bits = builder.ins().iconst(types::I64, if to_ty == TypeId::F32 { 32 } else { 64 });
        let boxed = super::helpers::call_runtime_2(ctx, builder, "rt_any_cast_float_checked", src_val, bits);
        let fval = super::helpers::call_runtime_1(ctx, builder, "rt_value_as_float", boxed);
        if to_ty == TypeId::F32 {
            builder.ins().fdemote(types::F32, fval)
        } else {
            fval
        }
    } else if is_from_float && !is_to_float {
        // Float to int conversion. The HIR `from` type can disagree with the
        // actual cranelift value: call results arrive as plain ints in the
        // tagged i64 ABI even when HIR typed the expression as float (e.g.
        // `floor(x + 0.5)` mis-typed f32 — verifier rejected fcvt_to_sint on
        // an i64 arg, 2026-06-12). Dispatch on the actual value type.
        let src_ty = builder.func.dfg.value_type(src_val);
        // A float-typed Call result arrives in the uniform i64 return slot as
        // the BITS of the promoted f64 (see the Return lowering in body.rs).
        // Decode it instead of converting the bit pattern as an integer:
        // `clamp_pos(-2.75) as i64` returned -4590856870150799360.
        // Other int-typed sources keep the integer path below.
        // doc/08_tracking/bug/jit_cross_block_float_cast_reads_f64_bits_as_int_2026-10-05.md
        let src_val = if src_ty == types::I64
            && matches!(ctx.vreg_types.get(&source).copied(), Some(TypeId::F32 | TypeId::F64))
            && vreg_defined_by_call(ctx.func, source)
        {
            builder.ins().bitcast(types::F64, MemFlags::new(), src_val)
        } else {
            src_val
        };
        let src_ty = builder.func.dfg.value_type(src_val);
        if src_ty.is_float() {
            // Saturating, like the interpreter: `-5.5 as u8` = 0, not SIGILL.
            super::helpers::float_to_int_saturating(builder, src_val, to_int_width.unwrap_or(types::I64), to_signed)
        } else {
            let widened = if src_ty.bits() < 64 {
                if to_signed {
                    builder.ins().sextend(types::I64, src_val)
                } else {
                    builder.ins().uextend(types::I64, src_val)
                }
            } else {
                src_val
            };
            match to_int_width {
                Some(types::I8) => builder.ins().ireduce(types::I8, widened),
                Some(types::I16) => builder.ins().ireduce(types::I16, widened),
                Some(types::I32) => builder.ins().ireduce(types::I32, widened),
                _ => widened,
            }
        }
    } else if !is_from_float && is_to_float {
        // Int to float conversion
        let src_ty = builder.func.dfg.value_type(src_val);
        let wide = if src_ty.is_int() && src_ty.bits() < 64 {
            if from_signed {
                builder.ins().sextend(types::I64, src_val)
            } else {
                builder.ins().uextend(types::I64, src_val)
            }
        } else {
            src_val
        };
        let target = if to_ty == TypeId::F32 { types::F32 } else { types::F64 };
        if from_signed {
            builder.ins().fcvt_from_sint(target, wide)
        } else {
            builder.ins().fcvt_from_uint(target, wide)
        }
    } else if is_from_float && is_to_float {
        // Float to float (F32 <-> F64). Dispatch on the ACTUAL cranelift value
        // type, not the MIR annotation: values that crossed a block boundary or
        // arrived through the tagged-i64 ABI are i64 bit patterns of the
        // promoted f64 (see ensure_i64), so a bare fpromote/fdemote on them
        // fails the verifier (engine3d mat4_* after the _sin/_cos wrappers
        // became inlinable, 2026-07-03).
        let target = if to_ty == TypeId::F32 { types::F32 } else { types::F64 };
        let as_float = if builder.func.dfg.value_type(src_val) == types::I64 {
            builder.ins().bitcast(types::F64, MemFlags::new(), src_val)
        } else {
            src_val
        };
        let src_float_ty = builder.func.dfg.value_type(as_float);
        if src_float_ty == target {
            as_float
        } else if target == types::F64 {
            builder.ins().fpromote(types::F64, as_float)
        } else {
            builder.ins().fdemote(types::F32, as_float)
        }
    } else if let Some(target_ty) = to_int_width {
        let src_ty = builder.func.dfg.value_type(src_val);
        if src_ty == target_ty {
            src_val
        } else {
            match target_ty {
                types::I8 | types::I16 | types::I32 => builder.ins().ireduce(target_ty, src_val),
                types::I64 => match src_ty {
                    types::I8 | types::I16 | types::I32 => {
                        if from_signed {
                            builder.ins().sextend(types::I64, src_val)
                        } else {
                            builder.ins().uextend(types::I64, src_val)
                        }
                    }
                    _ => src_val,
                },
                _ => src_val,
            }
        }
    } else {
        // Default: just copy the value
        src_val
    };

    ctx.vreg_values.insert(dest, val);
    Ok(())
}

/// Can a value of this static type carry the tagged nil sentinel?
///
/// Plain scalars (bool, the integer widths, the floats, char) never do — their
/// vreg holds a raw untagged value, so a bit pattern of 3 is the number 3.
/// Everything else (`Any`, optionals, strings, user types, or an operand whose
/// type was not recorded) may be tagged, and there nil is the sentinel 3.
fn operand_may_be_nil(ty: Option<TypeId>) -> bool {
    match ty {
        Some(
            TypeId::BOOL
            | TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64
            | TypeId::F32
            | TypeId::F64
            | TypeId::CHAR
            | TypeId::VOID,
        ) => false,
        _ => true,
    }
}

/// Compile UnaryOp instruction: negation, logical not, bitwise not
pub fn compile_unary_op<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    op: UnaryOp,
    operand: VReg,
) -> InstrResult<()> {
    let mut val = match ctx.vreg_values.get(&operand) {
        Some(&v) => v,
        None => return Err(format!("UnaryOp: operand vreg {:?} not found", operand)),
    };
    // Cross-block float operands arrive as i64 bit patterns of the promoted
    // f64 (see ensure_i64); reinterpret before classifying, mirroring
    // compile_binop's reinterpret_f64.
    if matches!(
        ctx.vreg_types.get(&operand).copied(),
        Some(TypeId::F64) | Some(TypeId::F32)
    ) && builder.func.dfg.value_type(val) == types::I64
    {
        val = builder.ins().bitcast(types::F64, MemFlags::new(), val);
    }
    let val_type = builder.func.dfg.value_type(val);
    let val_is_float = val_type == types::F32 || val_type == types::F64;
    let result = match op {
        UnaryOp::Neg => {
            if val_is_float {
                builder.ins().fneg(val)
            } else {
                let negated = builder.ins().ineg(val);
                // Narrow signed locals can arrive widened to i64, especially
                // across blocks. Unary minus must wrap at the operand's
                // declared width even when no narrowing Store follows it.
                let declared = match ctx.vreg_types.get(&operand).copied() {
                    Some(TypeId::I8) => Some(types::I8),
                    Some(TypeId::I16) => Some(types::I16),
                    Some(TypeId::I32) => Some(types::I32),
                    _ => None,
                };
                if let Some(narrow) = declared {
                    let wrapped = if narrow.bits() < val_type.bits() {
                        builder.ins().ireduce(narrow, negated)
                    } else {
                        negated
                    };
                    // Normalize the signed result before the generic return
                    // ABI can zero-extend a narrow parameter's negation.
                    builder.ins().sextend(types::I64, wrapped)
                } else {
                    negated
                }
            }
        }
        UnaryOp::Not => {
            if val_is_float {
                let zero_f = if val_type == types::F32 {
                    builder.ins().f32const(0.0)
                } else {
                    builder.ins().f64const(0.0)
                };
                builder
                    .ins()
                    .fcmp(cranelift_codegen::ir::condcodes::FloatCC::Equal, val, zero_f)
            } else {
                let is_zero = builder
                    .ins()
                    .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::Equal, val, 0);
                // A tagged operand can also be nil, which is falsy. Nil is the
                // tagged sentinel 3 (TAG_SPECIAL=0b011 | SPECIAL_NIL=0), the same
                // constant `MirLiteral::Nil` lowers to in instr/pattern.rs.
                // Comparing only against 0 made `not <optional>.?` return false,
                // diverging from the tree-walk interpreter (which routes `Not`
                // through is_condition_present) and from the bytecode VM (whose
                // `as_bool()` is false for nil) — silently inverting the
                // `not X.?` idiom that the spec corpus relies on.
                //
                // Only tagged operands get the extra compare: a raw numeric 3 is
                // indistinguishable from the nil sentinel at this level, so
                // widening it unconditionally would break `not 3` the other way.
                if operand_may_be_nil(ctx.vreg_types.get(&operand).copied()) {
                    let is_nil = builder
                        .ins()
                        .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::Equal, val, 3);
                    builder.ins().bor(is_zero, is_nil)
                } else {
                    is_zero
                }
            }
        }
        UnaryOp::BitNot => {
            let inverted = builder.ins().bnot(val);
            match ctx.vreg_types.get(&operand).copied() {
                Some(TypeId::U8) => {
                    let narrowed = if val_type.bits() > 8 {
                        builder.ins().ireduce(types::I8, inverted)
                    } else {
                        inverted
                    };
                    builder.ins().uextend(types::I64, narrowed)
                }
                Some(TypeId::U16) => {
                    let narrowed = if val_type.bits() > 16 {
                        builder.ins().ireduce(types::I16, inverted)
                    } else {
                        inverted
                    };
                    builder.ins().uextend(types::I64, narrowed)
                }
                Some(TypeId::U32) => {
                    let narrowed = if val_type.bits() > 32 {
                        builder.ins().ireduce(types::I32, inverted)
                    } else {
                        inverted
                    };
                    builder.ins().uextend(types::I64, narrowed)
                }
                Some(TypeId::I8) => {
                    let narrowed = if val_type.bits() > 8 {
                        builder.ins().ireduce(types::I8, inverted)
                    } else {
                        inverted
                    };
                    builder.ins().sextend(types::I64, narrowed)
                }
                Some(TypeId::I16) => {
                    let narrowed = if val_type.bits() > 16 {
                        builder.ins().ireduce(types::I16, inverted)
                    } else {
                        inverted
                    };
                    builder.ins().sextend(types::I64, narrowed)
                }
                Some(TypeId::I32) => {
                    let narrowed = if val_type.bits() > 32 {
                        builder.ins().ireduce(types::I32, inverted)
                    } else {
                        inverted
                    };
                    builder.ins().sextend(types::I64, narrowed)
                }
                _ => inverted,
            }
        }
    };
    ctx.vreg_values.insert(dest, result);
    Ok(())
}

/// Compile Spread instruction: spreads a collection (currently just copies the value)
pub fn compile_spread<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    _builder: &mut FunctionBuilder,
    dest: VReg,
    source: VReg,
) -> InstrResult<()> {
    let source_val = match ctx.vreg_values.get(&source) {
        Some(&v) => v,
        None => return Err(format!("Spread: source vreg {:?} not found", source)),
    };
    ctx.vreg_values.insert(dest, source_val);
    Ok(())
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::runtime_integer_cast_requires_decode;
    use crate::codegen::Codegen;
    use crate::hir::TypeId;
    use crate::mir::{BlockId, MirFunction, MirInst, MirModule, Terminator};
    use simple_parser::ast::Visibility;

    #[test]
    fn tagged_any_and_text_integer_casts_require_runtime_decode() {
        assert!(runtime_integer_cast_requires_decode(TypeId::ANY, TypeId::I64));
        assert!(runtime_integer_cast_requires_decode(TypeId::STRING, TypeId::I64));
        assert!(runtime_integer_cast_requires_decode(TypeId::STRING, TypeId::U8));
        assert!(!runtime_integer_cast_requires_decode(TypeId::I64, TypeId::I64));
        assert!(!runtime_integer_cast_requires_decode(TypeId::STRING, TypeId::F64));
    }

    /// Helper: build a single-function MIR module and AOT-compile it.
    /// The `build` closure pushes instructions into block 0 and returns the
    /// VReg to use as the return value.  Compilation exercises the Cranelift
    /// verifier — if any instruction emits invalid IR (e.g. `ireduce` on an
    /// f32 operand) `aot_ok` returns false.
    fn aot_ok(name: &str, build: impl FnOnce(&mut MirFunction) -> crate::mir::VReg) -> bool {
        let mut func = MirFunction::new(name.to_string(), TypeId::I64, Visibility::Public);
        let ret = build(&mut func);
        func.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(ret));
        let mut module = MirModule::new();
        module.functions.push(func);
        Codegen::new()
            .expect("Codegen::new failed")
            .compile_module(&module)
            .is_ok()
    }

    /// Regression test for the ireduce-on-f32 verifier failure.
    ///
    /// Pattern:  `ConstFloat` produces an f64 Cranelift value; a `Cast F64→F32`
    /// narrows it to f32.  Then a second `Cast` whose *HIR annotation* says
    /// `U32 → U32` (as MIR lowering incorrectly stamps when a float-producing
    /// expression chain is annotated with the surrounding integer type) arrives
    /// with an f32 operand.
    ///
    /// Bug (HEAD): `is_from_float` is false (annotation says U32), so the code
    /// falls into the int→int branch and emits `ireduce.i32 <f32-value>` —
    /// the Cranelift verifier rejects this.
    ///
    /// Fix (working tree): the `actual_src_ty` check detects the real f32 and
    /// routes through `fcvt_to_uint.i64` + `ireduce.i32`, which is valid IR.
    #[test]
    fn cast_f32_value_annotated_as_u32_compiles() {
        assert!(
            aot_ok("cast_f32_as_u32", |f| {
                let vreg_f64 = f.new_vreg();
                let vreg_f32 = f.new_vreg();
                // This vreg holds an f32 Cranelift value, but the subsequent
                // Cast annotation will claim it is U32 (the MIR bug scenario).
                let vreg_u32_wrong_ann = f.new_vreg();
                // Coerce to i64 for the function return (which is I64)
                let vreg_ret = f.new_vreg();

                let block = f.block_mut(BlockId(0)).unwrap();
                // Step 1: produce an f64 constant
                block.instructions.push(MirInst::ConstFloat {
                    dest: vreg_f64,
                    value: 0.7,
                });
                // Step 2: demote to f32  (annotation correct: F64→F32)
                block.instructions.push(MirInst::Cast {
                    dest: vreg_f32,
                    source: vreg_f64,
                    from_ty: TypeId::F64,
                    to_ty: TypeId::F32,
                });
                // Step 3: Cast annotated as U32→U32 but ACTUAL VALUE is f32.
                // This is the exact MIR lowering mistake that triggered the
                // ireduce-on-f32 verifier failure in _apply_opacity.
                block.instructions.push(MirInst::Cast {
                    dest: vreg_u32_wrong_ann,
                    source: vreg_f32,
                    from_ty: TypeId::U32, // wrong annotation — real value is f32
                    to_ty: TypeId::U32,
                });
                // Step 4: Cast the result to I64 for the I64 return slot.
                block.instructions.push(MirInst::Cast {
                    dest: vreg_ret,
                    source: vreg_u32_wrong_ann,
                    from_ty: TypeId::U32,
                    to_ty: TypeId::I64,
                });
                vreg_ret
            }),
            "ireduce on f32 operand must not reach the verifier"
        );
    }

    /// Complementary: Cast annotated as I32→I32 but actual value is f32
    /// (signed variant of the same bug — `fcvt_to_sint` path).
    #[test]
    fn cast_f32_value_annotated_as_i32_compiles() {
        assert!(
            aot_ok("cast_f32_as_i32", |f| {
                let vreg_f64 = f.new_vreg();
                let vreg_f32 = f.new_vreg();
                let vreg_i32_wrong_ann = f.new_vreg();
                let vreg_ret = f.new_vreg();

                let block = f.block_mut(BlockId(0)).unwrap();
                block.instructions.push(MirInst::ConstFloat {
                    dest: vreg_f64,
                    value: 1.5,
                });
                block.instructions.push(MirInst::Cast {
                    dest: vreg_f32,
                    source: vreg_f64,
                    from_ty: TypeId::F64,
                    to_ty: TypeId::F32,
                });
                // Bug scenario: annotated I32→I32 but holds f32
                block.instructions.push(MirInst::Cast {
                    dest: vreg_i32_wrong_ann,
                    source: vreg_f32,
                    from_ty: TypeId::I32, // wrong annotation
                    to_ty: TypeId::I32,
                });
                block.instructions.push(MirInst::Cast {
                    dest: vreg_ret,
                    source: vreg_i32_wrong_ann,
                    from_ty: TypeId::I32,
                    to_ty: TypeId::I64,
                });
                vreg_ret
            }),
            "ireduce on f32 operand (signed path) must not reach the verifier"
        );
    }

    /// Sanity: correct Cast F32→U32 (annotation matches actual type) also compiles.
    #[test]
    fn cast_f32_to_u32_correct_annotation_compiles() {
        assert!(aot_ok("cast_f32_u32_correct", |f| {
            let vreg_f64 = f.new_vreg();
            let vreg_f32 = f.new_vreg();
            let vreg_u32 = f.new_vreg();
            let vreg_ret = f.new_vreg();

            let block = f.block_mut(BlockId(0)).unwrap();
            block.instructions.push(MirInst::ConstFloat {
                dest: vreg_f64,
                value: 255.9,
            });
            block.instructions.push(MirInst::Cast {
                dest: vreg_f32,
                source: vreg_f64,
                from_ty: TypeId::F64,
                to_ty: TypeId::F32,
            });
            block.instructions.push(MirInst::Cast {
                dest: vreg_u32,
                source: vreg_f32,
                from_ty: TypeId::F32, // correct annotation
                to_ty: TypeId::U32,
            });
            block.instructions.push(MirInst::Cast {
                dest: vreg_ret,
                source: vreg_u32,
                from_ty: TypeId::U32,
                to_ty: TypeId::I64,
            });
            vreg_ret
        }));
    }

    /// Sanity: correct Cast F32→I32 (annotation matches actual type) also compiles.
    #[test]
    fn cast_f32_to_i32_correct_annotation_compiles() {
        assert!(aot_ok("cast_f32_i32_correct", |f| {
            let vreg_f64 = f.new_vreg();
            let vreg_f32 = f.new_vreg();
            let vreg_i32 = f.new_vreg();
            let vreg_ret = f.new_vreg();

            let block = f.block_mut(BlockId(0)).unwrap();
            block.instructions.push(MirInst::ConstFloat {
                dest: vreg_f64,
                value: -3.7,
            });
            block.instructions.push(MirInst::Cast {
                dest: vreg_f32,
                source: vreg_f64,
                from_ty: TypeId::F64,
                to_ty: TypeId::F32,
            });
            block.instructions.push(MirInst::Cast {
                dest: vreg_i32,
                source: vreg_f32,
                from_ty: TypeId::F32, // correct annotation
                to_ty: TypeId::I32,
            });
            block.instructions.push(MirInst::Cast {
                dest: vreg_ret,
                source: vreg_i32,
                from_ty: TypeId::I32,
                to_ty: TypeId::I64,
            });
            vreg_ret
        }));
    }
}
