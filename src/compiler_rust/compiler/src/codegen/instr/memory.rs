//! Memory instruction compilation
//!
//! This module handles compilation of memory-related instructions:
//! - LocalAddr - Get address of a local variable
//! - Load - Load a value from memory/local
//! - Store - Store a value to memory/local
//! - GetElementPtr - Calculate element address in an array
//! - GcAlloc - Allocate GC-managed memory
//! - Wait - Wait for an async operation

use cranelift_codegen::ir::types;
use cranelift_codegen::ir::InstBuilder;
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;

use crate::hir::TypeId;
use crate::mir::VReg;

use super::super::types_util::type_id_size;
use super::helpers::call_runtime_1;
use super::{InstrContext, InstrResult};

/// Compile LocalAddr instruction
pub fn compile_local_addr<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    local_index: usize,
) -> InstrResult<()> {
    let addr_val = builder.ins().iconst(types::I64, local_index as i64);
    ctx.vreg_values.insert(dest, addr_val);
    ctx.local_addr_map.insert(dest, local_index);
    Ok(())
}

/// Compile Load instruction
pub fn compile_load<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    addr: VReg,
) -> InstrResult<()> {
    if let Some(&local_index) = ctx.local_addr_map.get(&addr) {
        let var = if let Some(&var) = ctx.variables.get(&local_index) {
            var
        } else if let Some(&var) = ctx.extra_variables.get(&local_index) {
            var
        } else {
            // Variable not pre-allocated (temp local created during MIR lowering).
            // Declare it on-the-fly so subsequent Store/Load work correctly.
            // ID must be injective per local_index and independent of first-touch
            // order: extra_var_base clears all pre-declared Variables.
            let var = cranelift_frontend::Variable::from_u32(ctx.extra_var_base + local_index as u32);
            builder.declare_var(var, types::I64);
            let zero = builder.ins().iconst(types::I64, 0);
            builder.def_var(var, zero);
            ctx.extra_variables.insert(local_index, var);
            var
        };
        let val = builder.use_var(var);
        let val = ctx
            .block_visit_order
            .maybe_anchor_var(builder, var, val, ctx.entry_block);
        // Cranelift Variables transport floats across blocks and closure
        // captures as promoted f64 bit patterns in I64 (see
        // body::coerce_to_i64_typed and rt_closure_get_capture). Recover the
        // raw float for a float-typed MIR Load so downstream casts and method
        // calls do not treat the IEEE-754 bits as an integer.
        let val = match ctx.vreg_types.get(&dest).copied() {
            Some(TypeId::F64) if builder.func.dfg.value_type(val) == types::I64 => {
                builder
                    .ins()
                    .bitcast(types::F64, cranelift_codegen::ir::MemFlags::new(), val)
            }
            Some(TypeId::F32) if builder.func.dfg.value_type(val) == types::I64 => {
                let wide = builder
                    .ins()
                    .bitcast(types::F64, cranelift_codegen::ir::MemFlags::new(), val);
                builder.ins().fdemote(types::F32, wide)
            }
            _ => val,
        };
        ctx.vreg_values.insert(dest, val);
        // Track which local this VReg was loaded from (used by push to store back)
        ctx.vreg_from_local.insert(dest, local_index);
    } else if let Some(&val) = ctx.vreg_values.get(&addr) {
        ctx.vreg_values.insert(dest, val);
    }
    Ok(())
}

/// Compile Store instruction
pub fn compile_store<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    addr: VReg,
    value: VReg,
) -> InstrResult<()> {
    if let Some(&local_index) = ctx.local_addr_map.get(&addr) {
        let var = if let Some(&var) = ctx.variables.get(&local_index) {
            var
        } else if let Some(&var) = ctx.extra_variables.get(&local_index) {
            var
        } else {
            // Variable not pre-allocated — declare on-the-fly (same as Load fix).
            // ID must be injective per local_index and independent of first-touch
            // order: extra_var_base clears all pre-declared Variables.
            let var = cranelift_frontend::Variable::from_u32(ctx.extra_var_base + local_index as u32);
            builder.declare_var(var, types::I64);
            let zero = builder.ins().iconst(types::I64, 0);
            builder.def_var(var, zero);
            ctx.extra_variables.insert(local_index, var);
            var
        };

        // Get the expected Cranelift type for this local
        let implicit_param_slots = ctx.implicit_param_slots;
        let expected_cl_ty = if local_index < implicit_param_slots {
            types::I64
        } else if local_index - implicit_param_slots < ctx.func.params.len() {
            super::super::types_util::type_id_to_cranelift(ctx.func.params[local_index - implicit_param_slots].ty)
        } else if local_index - implicit_param_slots - ctx.func.params.len() < ctx.func.locals.len() {
            super::super::types_util::type_id_to_cranelift(
                ctx.func.locals[local_index - implicit_param_slots - ctx.func.params.len()].ty,
            )
        } else {
            types::I64 // default for dynamically-created locals
        };

        // Helper to create default value of correct type
        let create_default = |builder: &mut FunctionBuilder| match expected_cl_ty {
            types::F32 => builder.ins().f32const(0.0),
            types::F64 => builder.ins().f64const(0.0),
            types::I8 => builder.ins().iconst(types::I8, 0),
            types::I16 => builder.ins().iconst(types::I16, 0),
            types::I32 => builder.ins().iconst(types::I32, 0),
            _ => builder.ins().iconst(types::I64, 0),
        };

        // Get the value, handling missing VRegs and type mismatches.
        // FR-DRIVER-0002b: widen narrow ints via `sextend` when the source
        // VReg is signed (Simple ints default signed); otherwise `uextend`.
        let val_signed = super::core::vreg_is_signed(ctx, value) == Some(true);
        let val = if let Some(&v) = ctx.vreg_values.get(&value) {
            let actual_ty = builder.func.dfg.value_type(v);
            if actual_ty != expected_cl_ty {
                if actual_ty.is_int() && expected_cl_ty.is_int() {
                    if actual_ty.bits() > expected_cl_ty.bits() {
                        builder.ins().ireduce(expected_cl_ty, v)
                    } else if actual_ty.bits() < expected_cl_ty.bits() {
                        if val_signed {
                            builder.ins().sextend(expected_cl_ty, v)
                        } else {
                            builder.ins().uextend(expected_cl_ty, v)
                        }
                    } else {
                        v
                    }
                } else if expected_cl_ty == types::F32 && actual_ty == types::F64 {
                    // Float literals and cross-function float values are f64;
                    // narrow to the f32 local instead of zeroing it (the old
                    // create_default fallback silently turned every
                    // `val x: f32 = <f64-typed value>` into 0.0).
                    builder.ins().fdemote(types::F32, v)
                } else if expected_cl_ty == types::F64 && actual_ty == types::F32 {
                    builder.ins().fpromote(types::F64, v)
                } else if expected_cl_ty == types::F32 && actual_ty == types::I64 {
                    // Tagged-i64 ABI: floats cross calls/blocks as the bit
                    // pattern of their promoted f64. Reinterpret, then narrow.
                    let as_f64 = builder
                        .ins()
                        .bitcast(types::F64, cranelift_codegen::ir::MemFlags::new(), v);
                    builder.ins().fdemote(types::F32, as_f64)
                } else if expected_cl_ty == types::F64 && actual_ty == types::I64 {
                    // A cross-block f64 value is carried through an i64-typed
                    // Cranelift Variable (cross-block VRegs are declared i64 and
                    // `def_var_coerced_typed` bitcasts f64->i64 to fit). Storing
                    // it into an f64 local arrives here as I64 vs expected F64.
                    // Reinterpret the bits back to f64 — the inverse of the
                    // F64->I64 bitcast in `coerce_to_i64_typed`. Without this the
                    // value was silently replaced by 0.0 (f64 fn-call result
                    // bound to a local). Gated on Cranelift types (not
                    // `vreg_types`) so it also covers non-inlined `MirInst::Call`
                    // results, whose dest VReg carries no `vreg_types` entry.
                    builder
                        .ins()
                        .bitcast(types::F64, cranelift_codegen::ir::MemFlags::new(), v)
                } else {
                    create_default(builder)
                }
            } else {
                v
            }
        } else {
            create_default(builder)
        };
        builder.def_var(var, val);
    }
    Ok(())
}

/// Compile GetElementPtr instruction
pub fn compile_get_element_ptr<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    base: VReg,
    index: VReg,
) -> InstrResult<()> {
    let base_val = ctx.get_vreg(&base)?;
    let index_val = ctx.get_vreg(&index)?;
    let element_size = builder.ins().iconst(types::I64, 8);
    let offset = builder.ins().imul(index_val, element_size);
    let addr = builder.ins().iadd(base_val, offset);
    ctx.vreg_values.insert(dest, addr);
    Ok(())
}

/// Compile GcAlloc instruction
pub fn compile_gc_alloc<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    ty: TypeId,
) -> InstrResult<()> {
    let size = type_id_size(ty) as i64;
    let size_val = builder.ins().iconst(types::I64, size.max(8));
    let ptr = call_runtime_1(ctx, builder, "rt_alloc", size_val);
    ctx.vreg_values.insert(dest, ptr);
    Ok(())
}

/// Compile Wait instruction
pub fn compile_wait<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: Option<VReg>,
    target: VReg,
) -> InstrResult<()> {
    let target_val = ctx.get_vreg(&target)?;
    let result = call_runtime_1(ctx, builder, "rt_wait", target_val);
    if let Some(d) = dest {
        ctx.vreg_values.insert(d, result);
    }
    Ok(())
}
