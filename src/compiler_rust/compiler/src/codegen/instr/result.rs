// Result/Option and error handling compilation for codegen.

use cranelift_codegen::ir::{types, InstBuilder, MemFlags};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;

use crate::mir::{BlockId, VReg};

use super::helpers::{call_runtime_1, call_runtime_3, get_vreg_or_default};
use super::{InstrContext, InstrResult};

/// Calculate discriminant for enum variant using DefaultHasher (matches pattern.rs).
fn variant_disc(name: &str) -> i64 {
    simple_runtime::value::hash_variant_discriminant(name) as i64
}

/// Create a Result/Option enum using rt_enum_new (or rt_enum_new_raw_f64 when
/// the payload carries raw IEEE-754 float bits) for consistent representation.
/// This ensures rt_enum_discriminant, rt_enum_payload, and the interpreter
/// bridge decode the value accurately.
///
/// Discriminants use hashed variant names (matching pattern.rs).
fn create_enum_value<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    enum_id: i64,
    discriminant: i64,
    payload: Option<VReg>,
) {
    let enum_id_val = builder.ins().iconst(types::I32, enum_id);
    let disc_val = builder.ins().iconst(types::I32, discriminant);
    // Empty payload uses tagged nil (3), not raw 0
    let (payload_val, raw_f64) = match payload {
        Some(v) => {
            let val = get_vreg_or_default(ctx, builder, &v);
            let val_ty = builder.func.dfg.value_type(val);
            let is_raw_float = matches!(val_ty, types::F64 | types::F32)
                || matches!(
                    ctx.vreg_types.get(&v).copied(),
                    Some(crate::hir::TypeId::F64 | crate::hir::TypeId::F32)
                );
            (val, is_raw_float)
        }
        None => (builder.ins().iconst(types::I64, 3), false),
    };
    let ctor = if !ctx.baremetal && raw_f64 {
        "rt_enum_new_raw_f64"
    } else {
        "rt_enum_new"
    };
    let result = call_runtime_3(ctx, builder, ctor, enum_id_val, disc_val, payload_val);
    ctx.vreg_values.insert(dest, result);
}

pub(crate) fn compile_try_unwrap<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    value: VReg,
    error_block: BlockId,
    error_dest: VReg,
) {
    let val = get_vreg_or_default(ctx, builder, &value);

    // Use rt_enum_discriminant to check if Ok (1) or Err (0)
    let disc = call_runtime_1(ctx, builder, "rt_enum_discriminant", val);

    let err_disc = builder.ins().iconst(types::I64, variant_disc("Err"));
    let is_error = builder
        .ins()
        .icmp(cranelift_codegen::ir::condcodes::IntCC::Equal, disc, err_disc);

    let success_block = builder.create_block();
    let err_block = *ctx.blocks.get(&error_block).unwrap();

    builder.ins().brif(is_error, err_block, &[], success_block, &[]);
    builder.seal_block(success_block);

    builder.switch_to_block(success_block);
    // Use rt_enum_payload to extract the payload
    let payload = call_runtime_1(ctx, builder, "rt_enum_payload", val);
    ctx.vreg_values.insert(dest, payload);
    ctx.vreg_values.insert(error_dest, val);
}

pub(crate) fn compile_option_some<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    value: VReg,
) {
    let payload_val = get_vreg_or_default(ctx, builder, &value);
    let val_ty = builder.func.dfg.value_type(payload_val);
    if !ctx.baremetal && matches!(val_ty, types::F64 | types::F32) {
        let zero = builder.ins().iconst(types::I64, 0);
        let one = builder.ins().iconst(types::I64, 1);
        let f64_val = if val_ty == types::F32 {
            builder.ins().fpromote(types::F64, payload_val)
        } else {
            payload_val
        };
        let result = call_runtime_3(ctx, builder, "rt_option_float_pack", zero, one, f64_val);
        ctx.vreg_values.insert(dest, result);
        return;
    }
    create_enum_value(ctx, builder, dest, 1, variant_disc("Some"), Some(value));
}

pub(crate) fn compile_option_none<M: Module>(ctx: &mut InstrContext<'_, M>, builder: &mut FunctionBuilder, dest: VReg) {
    create_enum_value(ctx, builder, dest, 1, variant_disc("None"), None);
}

pub(crate) fn compile_result_ok<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    value: VReg,
) {
    create_enum_value(ctx, builder, dest, 0, variant_disc("Ok"), Some(value));
}

pub(crate) fn compile_result_err<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    value: VReg,
) {
    create_enum_value(ctx, builder, dest, 0, variant_disc("Err"), Some(value));
}
