// Builtin method compilation for codegen.

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{types, AbiParam, InstBuilder, Signature};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{Linkage, Module};

use super::helpers::{
    string_cp_len_ref, tuple_len_ref,
    adapted_call, call_runtime_1, call_runtime_2, call_runtime_2_void, call_runtime_3, declare_named_bytes,
    float_to_int_saturating, get_vreg_or_default, inline_runtime_array_len_value, inline_runtime_len_value,
};
use super::{InstrContext, InstrResult};
use crate::hir::TypeId;
use crate::mir::VReg;

/// Integer `max`/`min`/`clamp`/`abs` on a raw (unboxed) integer receiver,
/// lowered to native Cranelift `smax`/`smin` (`umax`/`umin` when `unsigned`).
/// Arguments are coerced to the receiver's width. Returns `None` when the
/// receiver is not a raw integer or the method/arity does not match, so the
/// caller falls through to its normal dispatch.
/// See doc/08_tracking/bug/int_max_min_method_unresolved_in_jit_2026-11-13.md.
pub(super) fn emit_int_min_max(
    builder: &mut FunctionBuilder,
    method: &str,
    receiver_val: cranelift_codegen::ir::Value,
    arg_vals: &[cranelift_codegen::ir::Value],
    unsigned: bool,
) -> Option<cranelift_codegen::ir::Value> {
    let recv_ty = builder.func.dfg.value_type(receiver_val);
    if !recv_ty.is_int() {
        return None;
    }
    let mut fit = |builder: &mut FunctionBuilder, v: cranelift_codegen::ir::Value| {
        let ty = builder.func.dfg.value_type(v);
        if ty == recv_ty {
            Some(v)
        } else if !ty.is_int() {
            None
        } else if ty.bits() > recv_ty.bits() {
            Some(builder.ins().ireduce(recv_ty, v))
        } else if unsigned {
            Some(builder.ins().uextend(recv_ty, v))
        } else {
            Some(builder.ins().sextend(recv_ty, v))
        }
    };
    let max = |b: &mut FunctionBuilder, x, y| if unsigned { b.ins().umax(x, y) } else { b.ins().smax(x, y) };
    let min = |b: &mut FunctionBuilder, x, y| if unsigned { b.ins().umin(x, y) } else { b.ins().smin(x, y) };
    match (method, arg_vals.len()) {
        ("abs", 0) => Some(if unsigned { receiver_val } else { builder.ins().iabs(receiver_val) }),
        ("max", 1) => {
            let a = fit(builder, arg_vals[0])?;
            Some(max(builder, receiver_val, a))
        }
        ("min", 1) => {
            let a = fit(builder, arg_vals[0])?;
            Some(min(builder, receiver_val, a))
        }
        ("clamp", 2) => {
            let lo = fit(builder, arg_vals[0])?;
            let hi = fit(builder, arg_vals[1])?;
            let lower_bounded = max(builder, receiver_val, lo);
            Some(min(builder, lower_bounded, hi))
        }
        _ => None,
    }
}

/// Pass value through for array/dict operations.
/// Values that are already RuntimeValue (strings, arrays, objects) should be passed directly.
/// For .push() on integer-typed arrays, MIR lowering now inserts BoxInt before the
/// MethodCallStatic (see lowering_expr.rs), so integer args arrive already tagged.
/// This function remains a no-op pass-through.
pub(super) fn wrap_value<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    vreg: VReg,
    val: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    match ctx.vreg_types.get(&vreg).copied() {
        Some(TypeId::BOOL) => {
            let func_id = ctx.runtime_funcs["rt_value_bool"];
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            let call = adapted_call(builder, func_ref, &[val]);
            builder.inst_results(call)[0]
        }
        Some(
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64,
        ) => {
            // `rt_box_int` NEVER EXISTED in the runtime (2026-08-01): no
            // `pub extern "C" fn rt_box_int` is defined anywhere under
            // src/compiler_rust/runtime. Emitting it made the JIT report
            // "unresolved external symbol 'rt_box_int'" and silently drop the
            // WHOLE MODULE to the interpreter (exit 0), so every `.contains()`
            // on an int-typed collection has been running interpreted. The
            // real tagging helper is `rt_value_int`.
            let mut sig = Signature::new(ctx.module.isa().default_call_conv());
            sig.params.push(AbiParam::new(types::I64));
            sig.returns.push(AbiParam::new(types::I64));
            let func_id = ctx
                .module
                .declare_function("rt_value_int", Linkage::Import, &sig)
                .expect("declare rt_value_int");
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            let call = adapted_call(builder, func_ref, &[val]);
            builder.inst_results(call)[0]
        }
        Some(TypeId::F32 | TypeId::F64) => {
            let mut sig = Signature::new(ctx.module.isa().default_call_conv());
            sig.params.push(AbiParam::new(types::F64));
            sig.returns.push(AbiParam::new(types::I64));
            // `rt_box_float` never existed either — see the rt_value_int note
            // above. `rt_value_float` is the real f64 tagging helper.
            let func_id = ctx
                .module
                .declare_function("rt_value_float", Linkage::Import, &sig)
                .expect("declare rt_value_float");
            let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
            let arg = if builder.func.dfg.value_type(val) == types::F32 {
                builder.ins().fpromote(types::F64, val)
            } else {
                val
            };
            let call = adapted_call(builder, func_ref, &[arg]);
            builder.inst_results(call)[0]
        }
        Some(ty) if ty.0 >= 16 && ty.is_known() => {
            // Value structs and classes allocated via `rt_struct_alloc_typed`
            // already carry `TAG_HEAP` (`ptr | 1`) and their runtime `type_id`
            // (used by `VALUE_STRUCT_LAYOUTS` in `rt_native_eq` / display);
            // ensure any raw non-null 8-byte-aligned struct pointer carries
            // `TAG_HEAP` while preserving `nil` (`0x3`) and already-tagged words.
            if builder.func.dfg.value_type(val) == types::I64 {
                let tag_mask = builder.ins().iconst(types::I64, 7);
                let zero = builder.ins().iconst(types::I64, 0);
                let one = builder.ins().iconst(types::I64, 1);
                let low_bits = builder.ins().band(val, tag_mask);
                let untagged = builder.ins().icmp(IntCC::Equal, low_bits, zero);
                let non_zero = builder.ins().icmp(IntCC::NotEqual, val, zero);
                let needs_tag = builder.ins().band(untagged, non_zero);
                let tagged = builder.ins().bor(val, one);
                builder.ins().select(needs_tag, tagged, val)
            } else {
                val
            }
        }
        _ => val,
    }
}

/// Call a len method with fallback to 0 if not present
fn call_len_method<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    func_name: &str,
    receiver: cranelift_codegen::ir::Value,
) -> cranelift_codegen::ir::Value {
    if func_name == "rt_array_len" {
        return inline_runtime_array_len_value(builder, receiver, ctx.fam_arrays);
    }
    if func_name == "rt_len" {
        let cp_len = string_cp_len_ref(ctx, builder);
        let tuple_len = tuple_len_ref(ctx, builder);
        return inline_runtime_len_value(builder, receiver, ctx.baremetal, ctx.fam_arrays, cp_len, tuple_len);
    }
    if let Some(&len_id) = ctx.runtime_funcs.get(func_name) {
        let len_ref = ctx.module.declare_func_in_func(len_id, builder.func);
        let call = adapted_call(builder, len_ref, &[receiver]);
        builder.inst_results(call)[0]
    } else {
        builder.ins().iconst(types::I64, 0)
    }
}

pub(super) fn numeric_cast_target(method: &str) -> Option<TypeId> {
    match method {
        "to_u8" => Some(TypeId::U8),
        "to_u16" => Some(TypeId::U16),
        "to_u32" => Some(TypeId::U32),
        "to_u64" => Some(TypeId::U64),
        "to_i8" => Some(TypeId::I8),
        "to_i16" => Some(TypeId::I16),
        "to_i32" => Some(TypeId::I32),
        "to_i64" | "to_int" => Some(TypeId::I64),
        "to_f32" => Some(TypeId::F32),
        "to_f64" | "to_float" => Some(TypeId::F64),
        _ => None,
    }
}

fn int_target_type(ty: TypeId) -> types::Type {
    match ty {
        TypeId::U8 | TypeId::I8 => types::I8,
        TypeId::U16 | TypeId::I16 => types::I16,
        TypeId::U32 | TypeId::I32 => types::I32,
        _ => types::I64,
    }
}

fn resize_int(
    builder: &mut FunctionBuilder,
    val: cranelift_codegen::ir::Value,
    target_ty: types::Type,
    from_signed: bool,
) -> cranelift_codegen::ir::Value {
    let src_ty = builder.func.dfg.value_type(val);
    if src_ty == target_ty {
        val
    } else if src_ty.bits() > target_ty.bits() {
        builder.ins().ireduce(target_ty, val)
    } else if from_signed {
        builder.ins().sextend(target_ty, val)
    } else {
        builder.ins().uextend(target_ty, val)
    }
}

/// Lower a numeric cast method (`to_i8`..`to_u64`, `to_int`, `to_f32`,
/// `to_f64`, `to_float`) uniformly for both `MirInst::BuiltinMethod` and
/// `MirInst::MethodCallStatic`.
pub(super) fn compile_numeric_cast_method<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    receiver: VReg,
    receiver_val: cranelift_codegen::ir::Value,
    method: &str,
    erased_receiver: bool,
) -> InstrResult<Option<(cranelift_codegen::ir::Value, TypeId)>> {
    let Some(to_ty) = numeric_cast_target(method) else {
        return Ok(None);
    };
    let src_ty = builder.func.dfg.value_type(receiver_val);
    let recv_ty_known = ctx.vreg_types.get(&receiver).copied();
    // Cranelift float type wins over a missing/int vreg type
    // (float_method_chain_to_i64_returns_bits_2026-11-24.md).
    let from_ty = match src_ty {
        types::F64 => TypeId::F64,
        types::F32 => TypeId::F32,
        _ => recv_ty_known.unwrap_or(TypeId::I64),
    };
    let from_signed = matches!(from_ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64);
    let actual_is_float = src_ty == types::F32 || src_ty == types::F64;
    let to_is_int = matches!(
        to_ty,
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
    );

    if from_ty == TypeId::STRING && (to_is_int || matches!(to_ty, TypeId::F32 | TypeId::F64)) {
        let helper = if to_is_int {
            "rt_string_to_int"
        } else {
            "rt_string_to_float"
        };
        let parsed = call_runtime_1(ctx, builder, helper, receiver_val);
        let converted = if to_is_int {
            resize_int(builder, parsed, int_target_type(to_ty), true)
        } else {
            // rt_string_to_float returns a heap-boxed RuntimeValue, so unbox to raw f64.
            let raw = call_runtime_1(ctx, builder, "rt_value_as_float", parsed);
            if to_ty == TypeId::F32 {
                builder.ins().fdemote(types::F32, raw)
            } else {
                raw
            }
        };
        return Ok(Some((converted, to_ty)));
    }

    // Erased receiver (`list` element, `any` slot): `receiver_val` is a tagged
    // `RuntimeValue` (I64). Dispatch by runtime tag rather than bit-casting,
    // treating tagged ints (`n << 3`) as raw bits, or leaking `NIL` (3).
    if erased_receiver
        && src_ty == types::I64
        && matches!(recv_ty_known, None | Some(TypeId::ANY))
        && !matches!(from_ty, TypeId::F32 | TypeId::F64 | TypeId::STRING)
    {
        if to_is_int {
            let width = int_target_type(to_ty);
            let to_signed = matches!(to_ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64);

            let is_float_block = builder.create_block();
            let check_int_block = builder.create_block();
            let is_int_block = builder.create_block();
            let is_str_block = builder.create_block();
            let merge_block = builder.create_block();
            builder.append_block_param(merge_block, width);

            let is_float = call_runtime_1(ctx, builder, "rt_value_is_float", receiver_val);
            builder.ins().brif(is_float, is_float_block, &[], check_int_block, &[]);

            builder.switch_to_block(is_float_block);
            builder.seal_block(is_float_block);
            let f_val = call_runtime_1(ctx, builder, "rt_value_as_float", receiver_val);
            let sat_int = float_to_int_saturating(builder, f_val, width, to_signed);
            builder.ins().jump(merge_block, &[sat_int]);

            builder.switch_to_block(check_int_block);
            builder.seal_block(check_int_block);
            let is_int = call_runtime_1(ctx, builder, "rt_value_is_int", receiver_val);
            let is_bool = call_runtime_1(ctx, builder, "rt_value_is_bool", receiver_val);
            let is_int_or_bool = builder.ins().bor(is_int, is_bool);
            builder.ins().brif(is_int_or_bool, is_int_block, &[], is_str_block, &[]);

            builder.switch_to_block(is_int_block);
            builder.seal_block(is_int_block);
            let decoded = call_runtime_1(ctx, builder, "rt_any_to_int", receiver_val);
            let narrowed = resize_int(builder, decoded, width, true);
            builder.ins().jump(merge_block, &[narrowed]);

            builder.switch_to_block(is_str_block);
            builder.seal_block(is_str_block);
            // `rt_string_to_int` parses strings and safely returns 0 for NIL and
            // any non-string heap value (never leaking NIL's 3 or a heap address).
            let parsed = call_runtime_1(ctx, builder, "rt_string_to_int", receiver_val);
            let parsed_width = resize_int(builder, parsed, width, true);
            builder.ins().jump(merge_block, &[parsed_width]);

            builder.switch_to_block(merge_block);
            builder.seal_block(merge_block);
            let converted = builder.block_params(merge_block)[0];
            return Ok(Some((converted, to_ty)));
        }
        if matches!(to_ty, TypeId::F32 | TypeId::F64) {
            let is_float_block = builder.create_block();
            let check_int_block = builder.create_block();
            let is_int_block = builder.create_block();
            let sint_block = builder.create_block();
            let heap_sign_check_block = builder.create_block();
            let uint_block = builder.create_block();
            let is_str_block = builder.create_block();
            let merge_block = builder.create_block();
            builder.append_block_param(merge_block, types::F64);

            let is_float = call_runtime_1(ctx, builder, "rt_value_is_float", receiver_val);
            builder.ins().brif(is_float, is_float_block, &[], check_int_block, &[]);

            builder.switch_to_block(is_float_block);
            builder.seal_block(is_float_block);
            let f_from_float = call_runtime_1(ctx, builder, "rt_value_as_float", receiver_val);
            builder.ins().jump(merge_block, &[f_from_float]);

            builder.switch_to_block(check_int_block);
            builder.seal_block(check_int_block);
            let is_int = call_runtime_1(ctx, builder, "rt_value_is_int", receiver_val);
            let is_bool = call_runtime_1(ctx, builder, "rt_value_is_bool", receiver_val);
            let is_int_or_bool = builder.ins().bor(is_int, is_bool);
            builder.ins().brif(is_int_or_bool, is_int_block, &[], is_str_block, &[]);

            builder.switch_to_block(is_int_block);
            builder.seal_block(is_int_block);
            let iv = call_runtime_1(ctx, builder, "rt_any_to_int", receiver_val);
            // Non-negative or non-heap (TAG_INT / TAG_SPECIAL bool) uses sint;
            // only a heap-boxed word (`tag == 1`) with `iv < 0` can be either a
            // negative wide HeapInt or an unsigned HeapUInt >= 2^63.
            let is_neg = builder.ins().icmp_imm(IntCC::SignedLessThan, iv, 0);
            let tag = builder.ins().band_imm(receiver_val, 7);
            let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, 1);
            let need_heap_sign_check = builder.ins().band(is_neg, is_heap);
            builder
                .ins()
                .brif(need_heap_sign_check, heap_sign_check_block, &[], sint_block, &[]);

            builder.switch_to_block(heap_sign_check_block);
            builder.seal_block(heap_sign_check_block);
            let signed_box = call_runtime_1(ctx, builder, "rt_value_int", iv);
            let eq_signed = call_runtime_2(ctx, builder, "rt_value_eq", receiver_val, signed_box);
            let is_signed_int = builder.ins().icmp_imm(IntCC::NotEqual, eq_signed, 0);
            builder.ins().brif(is_signed_int, sint_block, &[], uint_block, &[]);

            builder.switch_to_block(sint_block);
            builder.seal_block(sint_block);
            let f_from_sint = builder.ins().fcvt_from_sint(types::F64, iv);
            builder.ins().jump(merge_block, &[f_from_sint]);

            builder.switch_to_block(uint_block);
            builder.seal_block(uint_block);
            let f_from_uint = builder.ins().fcvt_from_uint(types::F64, iv);
            builder.ins().jump(merge_block, &[f_from_uint]);

            builder.switch_to_block(is_str_block);
            builder.seal_block(is_str_block);
            let parsed = call_runtime_1(ctx, builder, "rt_string_to_float", receiver_val);
            let f_from_str = call_runtime_1(ctx, builder, "rt_value_as_float", parsed);
            builder.ins().jump(merge_block, &[f_from_str]);

            builder.switch_to_block(merge_block);
            builder.seal_block(merge_block);
            let raw_f64 = builder.block_params(merge_block)[0];
            let converted = if to_ty == TypeId::F32 {
                builder.ins().fdemote(types::F32, raw_f64)
            } else {
                raw_f64
            };
            return Ok(Some((converted, to_ty)));
        }
    }

    if matches!(method, "to_i64" | "to_int") && super::int_cast_needs_runtime_dispatch(from_ty) {
        let converted = call_runtime_1(ctx, builder, "rt_to_int_dynamic", receiver_val);
        return Ok(Some((converted, TypeId::I64)));
    }

    let converted = if from_ty == to_ty {
        receiver_val
    } else if actual_is_float && to_is_int {
        // Saturating, like the interpreter: `(-5.5).to_u8()` = 0, not SIGILL.
        let to_signed = matches!(to_ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64);
        float_to_int_saturating(builder, receiver_val, int_target_type(to_ty), to_signed)
    } else if actual_is_float && matches!(to_ty, TypeId::F32 | TypeId::F64) {
        if src_ty == types::F32 && to_ty == TypeId::F64 {
            builder.ins().fpromote(types::F64, receiver_val)
        } else if src_ty == types::F64 && to_ty == TypeId::F32 {
            builder.ins().fdemote(types::F32, receiver_val)
        } else {
            receiver_val
        }
    } else if to_is_int {
        resize_int(builder, receiver_val, int_target_type(to_ty), from_signed)
    } else if matches!(to_ty, TypeId::F32 | TypeId::F64) {
        let float_val = if from_signed {
            builder.ins().fcvt_from_sint(types::F64, receiver_val)
        } else {
            builder.ins().fcvt_from_uint(types::F64, receiver_val)
        };
        if to_ty == TypeId::F32 {
            builder.ins().fdemote(types::F32, float_val)
        } else {
            float_val
        }
    } else {
        receiver_val
    };
    Ok(Some((converted, to_ty)))
}

pub(crate) fn compile_builtin_method<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: &Option<VReg>,
    receiver: VReg,
    receiver_type: &str,
    method: &str,
    args: &[VReg],
) -> InstrResult<()> {
    let receiver_val = ctx.get_vreg(&receiver)?;
    // Cast names are matched EXACTLY. A `starts_with("to_u"/"to_i"/"to_f")`
    // prefix test also captures non-cast methods such as `to_upper`,
    // `to_uppercase`, `to_include`, `to_index`, `to_int_or`, `to_utf8`,
    // `to_iterable`, `to_id` and `to_import`; those landed on the wildcard arm
    // (`_ => from_ty`), which made `to_ty == from_ty` and emitted the receiver
    // UNCHANGED -- a silent no-op that still exited 0. Non-cast names must fall
    // through to the regular builtin dispatch further down.
    let erased_receiver = receiver_type.is_empty() || matches!(receiver_type, "Any" | "any" | "?");
    if let Some((converted, to_ty)) =
        compile_numeric_cast_method(ctx, builder, receiver, receiver_val, method, erased_receiver)?
    {
        if let Some(d) = dest {
            ctx.vreg_values.insert(*d, converted);
            ctx.vreg_types.insert(*d, to_ty);
        }
        return Ok(());
    }
    // Integer max/min/clamp/abs (see emit_int_min_max).
    // Only a receiver PROVEN to be an integer: an untyped vreg may be a tagged
    // handle whose own `max` must not be replaced by an integer compare.
    if matches!(method, "max" | "min" | "clamp" | "abs") && ctx.vreg_types.contains_key(&receiver) {
        let recv_ty_id = ctx.vreg_types.get(&receiver).copied().unwrap_or(TypeId::I64);
        if matches!(
            recv_ty_id,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        ) {
            let unsigned = matches!(recv_ty_id, TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64);
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                arg_vals.push(ctx.get_vreg(a)?);
            }
            if let Some(result_val) = emit_int_min_max(builder, method, receiver_val, &arg_vals, unsigned) {
                if let Some(d) = dest {
                    ctx.vreg_values.insert(*d, result_val);
                    ctx.vreg_types.insert(*d, recv_ty_id);
                }
                return Ok(());
            }
        }
    }
    // FR-COMPILER-012: scalar float intrinsics — sqrt, abs, floor, ceil, round
    // These are first-class Cranelift instructions for IEEE 754 floats.
    if crate::codegen::scalar_float_methods::is_native_unary(method) && !matches!(method, "trunc" | "round") {
        let src_ty = builder.func.dfg.value_type(receiver_val);
        let is_float = src_ty == types::F32 || src_ty == types::F64;
        if is_float {
            let result_val = match method {
                "sqrt" => builder.ins().sqrt(receiver_val),
                "abs" => builder.ins().fabs(receiver_val),
                "floor" => builder.ins().floor(receiver_val),
                "ceil" => builder.ins().ceil(receiver_val),
                _ => unreachable!(),
            };
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result_val);
            }
            return Ok(());
        } else if method == "sqrt" {
            // Integer sqrt: convert to f64, compute sqrt, return as f64
            let f64_val = super::core::int_to_float(
                builder,
                receiver_val,
                types::F64,
                super::core::vreg_is_signed(ctx, receiver),
            );
            let result_val = builder.ins().sqrt(f64_val);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result_val);
                ctx.vreg_types.insert(*d, TypeId::F64);
            }
            return Ok(());
        } else if method == "abs" {
            // Integer abs: native Cranelift `iabs` — no runtime call needed.
            let result_val = builder.ins().iabs(receiver_val);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result_val);
            }
            return Ok(());
        }
        // Non-sqrt/abs integer methods (floor/ceil/round have no integer
        // meaning) fall through to normal dispatch.
    }
    // `trunc` is also a first-class Cranelift float instruction (round toward
    // zero), same treatment as sqrt/floor/ceil/round above.
    if method == "trunc" {
        let src_ty = builder.func.dfg.value_type(receiver_val);
        if src_ty == types::F32 || src_ty == types::F64 {
            let result_val = builder.ins().trunc(receiver_val);
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, result_val);
            }
            return Ok(());
        }
    }
    // The remaining float math methods (`sin`/`cos`/`tan`/.../`pow`/`max`/
    // `min`) have no native Cranelift instruction; route them to the same
    // `rt_math_*` runtime symbols the free-function forms already use
    // (`mir/lower/lowering_expr_builtin.rs::lower_libm_math`), which are
    // declared with the real `f64 -> f64` ABI in `codegen/runtime_sffi.rs`.
    // See doc/08_tracking/bug/float_and_int_math_methods_missing_on_numeric_receivers_2026-08-10.md.
    {
        let unary_rt_name = crate::codegen::scalar_float_methods::rt_math_unary(method);
        let binary_rt_name = crate::codegen::scalar_float_methods::rt_math_binary(method);
        let src_ty = builder.func.dfg.value_type(receiver_val);
        let is_float = src_ty == types::F32 || src_ty == types::F64;
        if is_float {
            if let Some(rt_name) = unary_rt_name {
                let recv_f64 = if src_ty == types::F32 {
                    builder.ins().fpromote(types::F64, receiver_val)
                } else {
                    receiver_val
                };
                let mut result_val = call_runtime_1(ctx, builder, rt_name, recv_f64);
                if src_ty == types::F32 {
                    result_val = builder.ins().fdemote(types::F32, result_val);
                }
                if let Some(d) = dest {
                    ctx.vreg_values.insert(*d, result_val);
                }
                return Ok(());
            }
            if let Some(rt_name) = binary_rt_name {
                let arg_val = ctx.get_vreg(&args[0])?;
                let arg_ty = builder.func.dfg.value_type(arg_val);
                let recv_f64 = if src_ty == types::F32 {
                    builder.ins().fpromote(types::F64, receiver_val)
                } else {
                    receiver_val
                };
                let arg_f64 = if arg_ty == types::F32 {
                    builder.ins().fpromote(types::F64, arg_val)
                } else if arg_ty != types::F64 {
                    // Integer arg (e.g. `f.max(5)`): convert to float.
                    super::core::int_to_float(builder, arg_val, types::F64, super::core::vreg_is_signed(ctx, args[0]))
                } else {
                    arg_val
                };
                let mut result_val = call_runtime_2(ctx, builder, rt_name, recv_f64, arg_f64);
                if src_ty == types::F32 {
                    result_val = builder.ins().fdemote(types::F32, result_val);
                }
                if let Some(d) = dest {
                    ctx.vreg_values.insert(*d, result_val);
                }
                return Ok(());
            }
        }
    }
    // Integer predicates / sign / pow and float classification — inline
    // Cranelift, matching the interpreter's `handle_int_methods` and float
    // handlers. doc/08_tracking/bug/jit_primitive_method_parity_gaps_2026-11-13.md
    {
        if let Some((val, ty)) = compile_scalar_parity_method(ctx, builder, receiver_type, method, receiver_val, args)? {
            if let Some(d) = dest {
                ctx.vreg_values.insert(*d, val);
                if ty == TypeId::BOOL {
                    ctx.vreg_types.insert(*d, TypeId::BOOL);
                }
            }
            return Ok(());
        }
    }
    let result = match (receiver_type, method) {
        ("Array", "push") | ("array", "push") => {
            let arg_val = ctx.get_vreg(&args[0])?;
            // rt_array_push returns bool (success), NOT a new array pointer.
            // The array is mutated in-place. Do NOT update the receiver vreg —
            // overwriting it with the bool return value (1 = true) would corrupt
            // subsequent uses of the array variable.
            //
            // MIR lowering already inserts BoxInt for integer push args.
            // Re-wrapping here double-boxes those values and corrupts pushed
            // bytes on the freestanding x86_64 lane.
            let push_result = if let Some(inlined) =
                super::helpers::emit_inline_array_push(ctx, builder, receiver_val, arg_val, true)
            {
                inlined
            } else {
                call_runtime_2(ctx, builder, "rt_array_push", receiver_val, arg_val)
            };
            Some(push_result)
        }
        ("Array", "len") | ("array", "len") | ("Array", "length") | ("array", "length") => {
            Some(call_len_method(ctx, builder, "rt_array_len", receiver_val))
        }
        ("Array", "get") | ("array", "get") => {
            let idx_val = ctx.get_vreg(&args[0])?;
            let wrapped_idx = wrap_value(ctx, builder, args[0], idx_val);
            Some(call_runtime_2(ctx, builder, "rt_get", receiver_val, wrapped_idx))
        }
        ("Array", "set") | ("array", "set") => {
            let idx_val = ctx.get_vreg(&args[0])?;
            let arg_val = ctx.get_vreg(&args[1])?;
            let wrapped_idx = wrap_value(ctx, builder, args[0], idx_val);
            let wrapped_val = wrap_value(ctx, builder, args[1], arg_val);
            let result_i8 = call_runtime_3(ctx, builder, "rt_index_set", receiver_val, wrapped_idx, wrapped_val);
            Some(super::helpers::safe_extend_to_i64(builder, result_i8))
        }
        ("Array", "pop") | ("array", "pop") => Some(call_runtime_1(ctx, builder, "rt_array_pop", receiver_val)),
        ("Array", "clear") | ("array", "clear") => {
            let result_i8 = call_runtime_1(ctx, builder, "rt_array_clear", receiver_val);
            Some(super::helpers::safe_extend_to_i64(builder, result_i8))
        }
        // `[T].reserve(additional)` — capacity hint; contents and `len` are
        // untouched and the array header never moves, so the receiver vreg
        // stays valid. Compiled as a no-op (no runtime call): reserve has no
        // observable effect. See the matching arm in closures_structs.rs and
        // doc/08_tracking/bug/compiler_seed_missing_array_reserve_2026-11-12.md.
        ("Array", "reserve") | ("array", "reserve") => {
            let _arg_val = ctx.get_vreg(&args[0])?;
            Some(receiver_val)
        }
        ("Array", "merge") | ("array", "merge") => {
            let other_val = ctx.get_vreg(&args[0])?;
            let count = builder.ins().iconst(types::I64, -1);
            let _ = call_runtime_3(ctx, builder, "rt_array_extend_i64", receiver_val, other_val, count);
            Some(receiver_val)
        }
        ("String", "len") | ("string", "len") | ("String", "length") | ("string", "length") => {
            // Code points (ADR-005 item 5); `byte_len` is the rt_string_len route.
            Some(call_len_method(ctx, builder, "rt_string_char_count", receiver_val))
        }
        ("String", "concat") | ("string", "concat") => {
            let arg_val = ctx.get_vreg(&args[0])?;
            Some(call_runtime_2(ctx, builder, "rt_string_concat", receiver_val, arg_val))
        }
        ("String", "starts_with") | ("string", "starts_with") => {
            let arg_val = ctx.get_vreg(&args[0])?;
            Some(call_runtime_2(
                ctx,
                builder,
                "rt_string_starts_with",
                receiver_val,
                arg_val,
            ))
        }
        ("String", "ends_with") | ("string", "ends_with") => {
            let arg_val = ctx.get_vreg(&args[0])?;
            Some(call_runtime_2(
                ctx,
                builder,
                "rt_string_ends_with",
                receiver_val,
                arg_val,
            ))
        }
        ("String", "bytes")
        | ("string", "bytes")
        | ("str", "bytes")
        | ("String", "to_bytes")
        | ("string", "to_bytes")
        | ("str", "to_bytes") => Some(call_runtime_1(ctx, builder, "rt_string_bytes", receiver_val)),
        ("Dict", "get") | ("dict", "get") => {
            let key_val = ctx.get_vreg(&args[0])?;
            let wrapped_key = wrap_value(ctx, builder, args[0], key_val);
            Some(call_runtime_2(ctx, builder, "rt_index_get", receiver_val, wrapped_key))
        }
        // `insert` is a synonym for `set` (interpreter_method/collections.rs
        // handles both under one arm); it was missing from this table, so a
        // compiled `d.insert(k, v)` fell through to the generic cross-module
        // fallback below, declared an unresolvable "Dict.insert" import, and
        // the runtime printed "Function 'Dict.insert' not found" while still
        // exiting 0. Route it to the same `rt_dict_set` the runtime already
        // implements (see codegen/instr/calls.rs `sffi_alias_target`, which
        // aliases the literal SFFI name `rt_dict_insert` to `rt_dict_set`).
        ("Dict", "set") | ("dict", "set") | ("Dict", "insert") | ("dict", "insert") => {
            let key_val = ctx.get_vreg(&args[0])?;
            let val_val = ctx.get_vreg(&args[1])?;
            let wrapped_key = wrap_value(ctx, builder, args[0], key_val);
            let wrapped_val = wrap_value(ctx, builder, args[1], val_val);
            let _ = call_runtime_3(ctx, builder, "rt_dict_set", receiver_val, wrapped_key, wrapped_val);
            // rt_dict_set returns a success byte. Dict.set is fluent and
            // returns the mutated receiver, matching the interpreter.
            Some(receiver_val)
        }
        ("Dict", "len") | ("dict", "len") | ("Dict", "length") | ("dict", "length") => {
            Some(call_len_method(ctx, builder, "rt_dict_len", receiver_val))
        }
        ("Dict", "clear") | ("dict", "clear") => {
            let result_i8 = call_runtime_1(ctx, builder, "rt_dict_clear", receiver_val);
            Some(super::helpers::safe_extend_to_i64(builder, result_i8))
        }
        ("Dict", "keys") | ("dict", "keys") => Some(call_runtime_1(ctx, builder, "rt_dict_keys", receiver_val)),
        ("Dict", "values") | ("dict", "values") => Some(call_runtime_1(ctx, builder, "rt_dict_values", receiver_val)),
        ("Tuple", "get") | ("tuple", "get") => {
            let idx_val = ctx.get_vreg(&args[0])?;
            Some(call_runtime_2(ctx, builder, "rt_tuple_get", receiver_val, idx_val))
        }
        ("Tuple", "len") | ("tuple", "len") | ("Tuple", "length") | ("tuple", "length") => {
            Some(call_len_method(ctx, builder, "rt_tuple_len", receiver_val))
        }
        ("Tuple", "set") | ("tuple", "set") => {
            let idx_val = ctx.get_vreg(&args[0])?;
            let arg_val = ctx.get_vreg(&args[1])?;
            let wrapped = wrap_value(ctx, builder, args[1], arg_val);
            let result_i8 = call_runtime_3(ctx, builder, "rt_tuple_set", receiver_val, idx_val, wrapped);
            Some(super::helpers::safe_extend_to_i64(builder, result_i8))
        }
        ("Array", "contains")
        | ("array", "contains")
        | ("Dict", "contains")
        | ("dict", "contains")
        | ("Dict", "has")
        | ("dict", "has")
        | ("Dict", "contains_key")
        | ("dict", "contains_key")
        | ("String", "contains")
        | ("string", "contains") => {
            let arg_val = ctx.get_vreg(&args[0])?;
            // Box the search value so an int key/element matches what `get`/`set`
            // (which wrap_value the key) stored — a raw i64 would hash/compare as
            // a bogus tagged value and `Dict<i64,_>.has(k)` would always miss.
            // wrap_value is a no-op for already-boxed heap args (e.g. substrings).
            let wrapped_arg = wrap_value(ctx, builder, args[0], arg_val);
            let result_i8 = call_runtime_2(ctx, builder, "rt_contains", receiver_val, wrapped_arg);
            Some(super::helpers::safe_extend_to_i64(builder, result_i8))
        }
        ("String", "parse_f64")
        | ("string", "parse_f64")
        | ("String", "parse_f64_safe")
        | ("string", "parse_f64_safe")
        | ("String", "parse_float")
        | ("string", "parse_float")
        | ("String", "to_float")
        | ("string", "to_float")
        | ("String", "to_f64")
        | ("string", "to_f64") => Some(call_runtime_1(ctx, builder, "rt_string_to_float", receiver_val)),
        ("String", "to_int") | ("string", "to_int") | ("String", "to_i64") | ("string", "to_i64") => {
            Some(call_runtime_1(ctx, builder, "rt_string_to_int", receiver_val))
        }
        ("String", "parse_int")
        | ("string", "parse_int")
        | ("String", "parse_i32")
        | ("string", "parse_i32")
        | ("String", "parse_i64")
        | ("string", "parse_i64") => Some(call_runtime_1(ctx, builder, "rt_string_parse_int", receiver_val)),
        ("String", "ptr") | ("string", "ptr") => Some(call_runtime_1(ctx, builder, "rt_string_data", receiver_val)),
        ("Array", "ptr") | ("array", "ptr") | ("Array", "data_ptr") | ("array", "data_ptr") => {
            Some(call_runtime_1(ctx, builder, "rt_array_data_ptr", receiver_val))
        }
        ("Array", "rev")
        | ("array", "rev")
        | ("Array", "reversed")
        | ("array", "reversed")
        | ("String", "rev")
        | ("string", "rev")
        | ("String", "reversed")
        | ("string", "reversed") => Some(call_runtime_1(ctx, builder, "rt_reverse", receiver_val)),
        ("Array", "reverse") | ("array", "reverse") | ("String", "reverse") | ("string", "reverse") => {
            Some(call_runtime_1(ctx, builder, "rt_reverse_mut", receiver_val))
        }
        ("Array", "slice") | ("array", "slice") | ("String", "slice") | ("string", "slice") => {
            let slice_id = ctx.runtime_funcs["rt_slice_text_bytes"];
            let slice_ref = ctx.module.declare_func_in_func(slice_id, builder.func);
            let start = ctx.get_vreg(&args[0])?;
            let end = if args.len() > 1 {
                ctx.get_vreg(&args[1])?
            } else {
                builder.ins().iconst(types::I64, i64::MAX)
            };
            let step = if args.len() > 2 {
                ctx.get_vreg(&args[2])?
            } else {
                builder.ins().iconst(types::I64, 1)
            };
            let call = adapted_call(builder, slice_ref, &[receiver_val, start, end, step]);
            Some(builder.inst_results(call)[0])
        }
        _ => {
            // Try cross-module resolution before falling back to rt_method_not_found.
            // Build name variants to look up in use_map / import_map.
            let dot_name = format!("{}.{}", receiver_type, method);
            let lower_name = format!("{}_{}", receiver_type.to_lowercase(), method);
            let dunder_name = format!("{}__{}", receiver_type, method);

            let resolved_name = ctx
                .use_map
                .get(&dot_name)
                .or_else(|| ctx.import_map.get(&dot_name))
                .or_else(|| ctx.use_map.get(&dunder_name))
                .or_else(|| ctx.import_map.get(&dunder_name))
                .or_else(|| ctx.use_map.get(&lower_name))
                .or_else(|| ctx.import_map.get(&lower_name))
                .or_else(|| ctx.use_map.get(method))
                .or_else(|| ctx.import_map.get(method))
                .cloned();

            if let Some(resolved) = resolved_name {
                let resolved = if resolved.contains('.') {
                    std::borrow::Cow::Owned(resolved.replace('.', "_dot_"))
                } else {
                    std::borrow::Cow::Borrowed(resolved.as_str())
                };
                let func_id = if let Some(&existing) = ctx.func_ids.get(resolved.as_ref()) {
                    Ok(existing)
                } else {
                    let call_conv = ctx.module.isa().default_call_conv();
                    let mut sig = Signature::new(call_conv);
                    // receiver + args: all i64
                    for _ in 0..args.len() + 1 {
                        sig.params.push(AbiParam::new(types::I64));
                    }
                    sig.returns.push(AbiParam::new(types::I64));
                    let result = ctx.module.declare_function(&resolved, Linkage::Import, &sig);
                    // Cache for future lookups
                    if let Ok(id) = &result {
                        ctx.func_ids.insert(resolved.to_string(), *id);
                    }
                    result
                };
                match func_id {
                    Ok(fid) => {
                        let fref = ctx.module.declare_func_in_func(fid, builder.func);
                        let mut call_args = vec![receiver_val];
                        for a in args {
                            call_args.push(get_vreg_or_default(ctx, builder, a));
                        }
                        let call_args = super::calls::adapt_args_to_signature(builder, fref, call_args);
                        let call = adapted_call(builder, fref, &call_args);
                        Some(builder.inst_results(call)[0])
                    }
                    Err(_) => {
                        // declare_function failed, fall through to rt_method_not_found
                        None
                    }
                }
            } else {
                None
            }
            .or_else(|| {
                // Fallback: call rt_method_not_found
                let type_bytes = receiver_type.as_bytes();
                let type_data_id = declare_named_bytes(ctx, type_bytes).ok()?;
                let type_global = ctx.module.declare_data_in_func(type_data_id, builder.func);
                let type_ptr = builder.ins().global_value(types::I64, type_global);
                let type_len = builder.ins().iconst(types::I64, type_bytes.len() as i64);

                let method_bytes = method.as_bytes();
                let method_data_id = declare_named_bytes(ctx, method_bytes).ok()?;
                let method_global = ctx.module.declare_data_in_func(method_data_id, builder.func);
                let method_ptr = builder.ins().global_value(types::I64, method_global);
                let method_len = builder.ins().iconst(types::I64, method_bytes.len() as i64);

                let not_found_id = ctx.runtime_funcs["rt_method_not_found"];
                let not_found_ref = ctx.module.declare_func_in_func(not_found_id, builder.func);
                let call = adapted_call(builder, not_found_ref, &[type_ptr, type_len, method_ptr, method_len]);
                Some(builder.inst_results(call)[0])
            })
        }
    };

    if let Some(d) = dest {
        let val = result.unwrap_or_else(|| builder.ins().iconst(types::I64, 0));
        ctx.vreg_values.insert(*d, val);
    }
    Ok(())
}

/// Integer predicates (`is_even`/`is_odd`/`is_zero`/`is_positive`/
/// `is_negative`), integer `sign`/`signum`/`pow`, and float
/// `is_nan`/`is_finite`/`is_infinite`, lowered inline. Mirrors the
/// interpreter's `handle_int_methods` / float handlers
/// (`interpreter_method/primitives.rs`). Returns the value and its type
/// (`BOOL` for predicates), or `None` when `method` is not one of these.
/// Shared by `compile_builtin_method` and the static method-call path in
/// `closures_structs.rs` so the two JIT routes cannot drift.
/// doc/08_tracking/bug/jit_primitive_method_parity_gaps_2026-11-13.md
pub(crate) fn compile_scalar_parity_method<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    receiver_type: &str,
    method: &str,
    receiver_val: cranelift_codegen::ir::Value,
    args: &[VReg],
) -> InstrResult<Option<(cranelift_codegen::ir::Value, TypeId)>> {
    let src_ty = builder.func.dfg.value_type(receiver_val);
    let is_float = src_ty == types::F32 || src_ty == types::F64;
    let unsigned = receiver_type.starts_with('u') || receiver_type.starts_with('U');
    Ok(if src_ty.is_int() && crate::codegen::scalar_float_methods::is_int_predicate(method) {
        let zero = builder.ins().iconst(src_ty, 0);
        let flag = match method {
            "is_even" | "is_odd" => {
                let bit = builder.ins().band_imm(receiver_val, 1);
                let cc = if method == "is_even" { IntCC::Equal } else { IntCC::NotEqual };
                builder.ins().icmp(cc, bit, zero)
            }
            "is_zero" => builder.ins().icmp(IntCC::Equal, receiver_val, zero),
            "is_positive" => {
                let cc = if unsigned { IntCC::UnsignedGreaterThan } else { IntCC::SignedGreaterThan };
                builder.ins().icmp(cc, receiver_val, zero)
            }
            _ => {
                if unsigned {
                    builder.ins().iconst(types::I8, 0)
                } else {
                    builder.ins().icmp(IntCC::SignedLessThan, receiver_val, zero)
                }
            }
        };
        Some((flag, TypeId::BOOL))
    } else if src_ty.is_int() && method == "to_hex" && args.is_empty() {
        // `rt_i64_to_hex` (C twin in runtime_native.c) formats the 64-bit
        // two's-complement pattern, matching the interpreter's `{:x}`.
        let wide = if src_ty == types::I64 {
            receiver_val
        } else if unsigned {
            builder.ins().uextend(types::I64, receiver_val)
        } else {
            builder.ins().sextend(types::I64, receiver_val)
        };
        let func_id = ctx.runtime_funcs["rt_i64_to_hex"];
        let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
        let call = adapted_call(builder, func_ref, &[wide]);
        Some((builder.inst_results(call)[0], TypeId::STRING))
    } else if src_ty.is_int() && matches!(method, "sign" | "signum") {
        let zero = builder.ins().iconst(src_ty, 0);
        let gt_cc = if unsigned { IntCC::UnsignedGreaterThan } else { IntCC::SignedGreaterThan };
        let gt = builder.ins().icmp(gt_cc, receiver_val, zero);
        let gt_w = builder.ins().uextend(src_ty, gt);
        let lt_w = if unsigned {
            builder.ins().iconst(src_ty, 0)
        } else {
            let lt = builder.ins().icmp(IntCC::SignedLessThan, receiver_val, zero);
            builder.ins().uextend(src_ty, lt)
        };
        Some((builder.ins().isub(gt_w, lt_w), TypeId::ANY))
    } else if src_ty.is_int() && method == "pow" && args.len() == 1 {
        // Square-and-multiply; a negative exponent yields 1 (empty loop).
        let exp_raw = ctx.get_vreg(&args[0])?;
        let exp_ty = builder.func.dfg.value_type(exp_raw);
        let exp = if exp_ty == src_ty {
            exp_raw
        } else if exp_ty.bits() < src_ty.bits() {
            builder.ins().sextend(src_ty, exp_raw)
        } else {
            builder.ins().ireduce(src_ty, exp_raw)
        };
        let header = builder.create_block();
        let body = builder.create_block();
        let exit = builder.create_block();
        for _ in 0..3 {
            builder.append_block_param(header, src_ty);
        }
        builder.append_block_param(exit, src_ty);
        let one = builder.ins().iconst(src_ty, 1);
        builder.ins().jump(header, &[one, receiver_val, exp]);
        builder.switch_to_block(header);
        let acc = builder.block_params(header)[0];
        let base = builder.block_params(header)[1];
        let e = builder.block_params(header)[2];
        let zero = builder.ins().iconst(src_ty, 0);
        let more = builder.ins().icmp(IntCC::SignedGreaterThan, e, zero);
        builder.ins().brif(more, body, &[], exit, &[acc]);
        builder.switch_to_block(body);
        let bit = builder.ins().band_imm(e, 1);
        let prod = builder.ins().imul(acc, base);
        let next_acc = builder.ins().select(bit, prod, acc);
        let next_base = builder.ins().imul(base, base);
        let next_e = builder.ins().sshr_imm(e, 1);
        builder.ins().jump(header, &[next_acc, next_base, next_e]);
        builder.seal_block(body);
        builder.seal_block(header);
        builder.switch_to_block(exit);
        builder.seal_block(exit);
        Some((builder.block_params(exit)[0], TypeId::ANY))
    } else if is_float && matches!(method, "is_nan" | "is_finite" | "is_infinite") {
        let flag = match method {
            "is_nan" => builder.ins().fcmp(FloatCC::Unordered, receiver_val, receiver_val),
            _ => {
                let abs = builder.ins().fabs(receiver_val);
                let inf = if src_ty == types::F32 {
                    builder.ins().f32const(f32::INFINITY)
                } else {
                    builder.ins().f64const(f64::INFINITY)
                };
                if method == "is_finite" {
                    builder.ins().fcmp(FloatCC::LessThan, abs, inf)
                } else {
                    builder.ins().fcmp(FloatCC::Equal, abs, inf)
                }
            }
        };
        Some((flag, TypeId::BOOL))
    } else {
        None
    })
}
