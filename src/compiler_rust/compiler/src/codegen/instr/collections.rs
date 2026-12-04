// Collection and string compilation for codegen.

use cranelift_codegen::ir::{types, InstBuilder, MemFlags, StackSlotData, StackSlotKind};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;

use crate::mir::{FStringPart, VReg};

use super::helpers::{adapted_call, create_string_constant, get_vreg_or_default};
use super::{InstrContext, InstrResult};

/// Helper to create a string literal in stack slot and get ptr/len
pub(crate) fn create_stack_string(
    builder: &mut FunctionBuilder,
    value: &str,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
    let bytes = value.as_bytes();
    let len = bytes.len();

    let slot = builder.create_sized_stack_slot(cranelift_codegen::ir::StackSlotData::new(
        cranelift_codegen::ir::StackSlotKind::ExplicitSlot,
        len as u32,
        0,
    ));

    for (i, &byte) in bytes.iter().enumerate() {
        let byte_val = builder.ins().iconst(types::I8, byte as i64);
        builder.ins().stack_store(byte_val, slot, i as i32);
    }

    let ptr = builder.ins().stack_addr(types::I64, slot, 0);
    let len_val = builder.ins().iconst(types::I64, len as i64);
    (ptr, len_val)
}

/// Specification for building a collection literal
struct CollectionSpec {
    /// Runtime function to create the collection (e.g., "rt_array_new")
    create_fn: &'static str,
    /// Runtime function to add elements (e.g., "rt_array_push" or "rt_tuple_set")
    add_fn: &'static str,
    /// Whether add_fn needs an index argument (tuple_set needs index, array_push doesn't)
    needs_index: bool,
}

const ARRAY_SPEC: CollectionSpec = CollectionSpec {
    create_fn: "rt_array_new",
    add_fn: "rt_array_push",
    needs_index: false,
};

const TUPLE_SPEC: CollectionSpec = CollectionSpec {
    create_fn: "rt_tuple_new",
    add_fn: "rt_tuple_set",
    needs_index: true,
};

/// Compile a collection literal (array or tuple) using the given spec
pub(crate) fn compile_collection_lit<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    elements: &[VReg],
    spec: &CollectionSpec,
) {
    // Create the collection
    // Use minimum capacity of 16 for arrays to allow push operations on empty arrays
    let create_id = ctx.runtime_funcs[spec.create_fn];
    let create_ref = ctx.module.declare_func_in_func(create_id, builder.func);
    let capacity = if elements.is_empty() && spec.create_fn == "rt_array_new" {
        16 // Default capacity for empty arrays to allow push
    } else {
        elements.len()
    };
    let size = builder.ins().iconst(types::I64, capacity as i64);
    let call = adapted_call(builder, create_ref, &[size]);
    let collection = builder.inst_results(call)[0];

    // Get add function
    let add_id = ctx.runtime_funcs[spec.add_fn];
    let add_ref = ctx.module.declare_func_in_func(add_id, builder.func);

    // Add each element (elements are pre-boxed as RuntimeValues at MIR level).
    // For array push: rt_array_push may reallocate and return a new pointer,
    // so we track the latest collection pointer across iterations.
    let mut current_collection = collection;
    for (i, elem) in elements.iter().enumerate() {
        let elem_val = get_vreg_or_default(ctx, builder, elem);

        if spec.needs_index {
            let idx = builder.ins().iconst(types::I64, i as i64);
            adapted_call(builder, add_ref, &[current_collection, idx, elem_val]);
        } else {
            // Hosted ABI: rt_array_push returns bool (success), NOT a new
            // array pointer — the array is mutated in-place, so
            // current_collection stays. FAM freestanding ABI: the push
            // returns the possibly realloc-moved header — thread it (the
            // stale-receiver store of
            // doc/08_tracking/bug/array_push_stale_receiver_store_arm64_2026-09-25.md).
            let call = adapted_call(builder, add_ref, &[current_collection, elem_val]);
            if ctx.fam_arrays {
                current_collection = builder.inst_results(call)[0];
            }
        }
    }

    ctx.vreg_values.insert(dest, current_collection);
}

pub(crate) fn compile_array_lit<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    elements: &[VReg],
) {
    compile_collection_lit(ctx, builder, dest, elements, &ARRAY_SPEC);
}

pub(crate) fn compile_tuple_lit<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    elements: &[VReg],
) {
    compile_collection_lit(ctx, builder, dest, elements, &TUPLE_SPEC);
}

/// Compile a SIMD vector literal
/// For now, we represent vectors as arrays. A full implementation would use
/// Cranelift's SIMD vector types for better performance.
pub(crate) fn compile_vec_lit<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    elements: &[VReg],
) {
    // For now, use the same implementation as arrays
    // In a full SIMD implementation, we would use Cranelift's vector types
    compile_collection_lit(ctx, builder, dest, elements, &ARRAY_SPEC);
}

/// Compile a SIMD vector reduction operation (sum, product, min, max, all, any)
/// Takes a vector and reduces it to a scalar value using the specified runtime function.
pub(crate) fn compile_vec_reduction<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    source: VReg,
    runtime_fn: &str,
) {
    let func_id = ctx.runtime_funcs[runtime_fn];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let source_val = get_vreg_or_default(ctx, builder, &source);
    let call = adapted_call(builder, func_ref, &[source_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile SIMD lane extract: v[idx] -> element
pub(crate) fn compile_vec_extract<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    vector: VReg,
    index: VReg,
) {
    let func_id = ctx.runtime_funcs["rt_vec_extract"];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let vector_val = get_vreg_or_default(ctx, builder, &vector);
    let index_val = get_vreg_or_default(ctx, builder, &index);
    let call = adapted_call(builder, func_ref, &[vector_val, index_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile SIMD lane insert: v.with(idx, val) -> new vector
pub(crate) fn compile_vec_with<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    vector: VReg,
    index: VReg,
    value: VReg,
) {
    let func_id = ctx.runtime_funcs["rt_vec_with"];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let vector_val = ctx.vreg_values[&vector];
    let index_val = ctx.vreg_values[&index];
    let value_val = ctx.vreg_values[&value];
    let call = adapted_call(builder, func_ref, &[vector_val, index_val, value_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile SIMD element-wise math operation (sqrt, abs, floor, ceil, round)
/// Takes a vector and returns a vector with the operation applied to each element.
pub(crate) fn compile_vec_math<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    source: VReg,
    runtime_fn: &str,
) {
    let func_id = ctx.runtime_funcs[runtime_fn];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let source_val = get_vreg_or_default(ctx, builder, &source);
    let call = adapted_call(builder, func_ref, &[source_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile SIMD shuffle: reorder lanes within a single vector
/// v.shuffle([3, 2, 1, 0]) -> reordered vector
pub(crate) fn compile_vec_shuffle<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    source: VReg,
    indices: VReg,
) {
    let func_id = ctx.runtime_funcs["rt_vec_shuffle"];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let source_val = ctx.vreg_values[&source];
    let indices_val = ctx.vreg_values[&indices];
    let call = adapted_call(builder, func_ref, &[source_val, indices_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile SIMD blend: merge two vectors using an indices array
/// a.blend(b, [0, 1, 4, 5]) -> merged vector (0-N from a, N-2N from b)
pub(crate) fn compile_vec_blend<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    first: VReg,
    second: VReg,
    indices: VReg,
) {
    let func_id = ctx.runtime_funcs["rt_vec_blend"];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let first_val = ctx.vreg_values[&first];
    let second_val = ctx.vreg_values[&second];
    let indices_val = ctx.vreg_values[&indices];
    let call = adapted_call(builder, func_ref, &[first_val, second_val, indices_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile SIMD masked select: mask.select(a, b)
/// Returns a where mask is true, b where mask is false
pub(crate) fn compile_vec_select<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    mask: VReg,
    if_true: VReg,
    if_false: VReg,
) {
    let func_id = ctx.runtime_funcs["rt_vec_select"];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let mask_val = ctx.vreg_values[&mask];
    let if_true_val = ctx.vreg_values[&if_true];
    let if_false_val = ctx.vreg_values[&if_false];
    let call = adapted_call(builder, func_ref, &[mask_val, if_true_val, if_false_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile GPU atomic operation: add, sub, min, max, and, or, xor, exchange
/// Returns the old value at the memory location
pub(crate) fn compile_gpu_atomic<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    op: crate::mir::GpuAtomicOp,
    ptr: VReg,
    value: VReg,
) {
    use crate::mir::GpuAtomicOp;
    let func_name = match op {
        GpuAtomicOp::Add => "rt_gpu_atomic_add",
        GpuAtomicOp::Sub => "rt_gpu_atomic_sub",
        GpuAtomicOp::Min => "rt_gpu_atomic_min",
        GpuAtomicOp::Max => "rt_gpu_atomic_max",
        GpuAtomicOp::And => "rt_gpu_atomic_and",
        GpuAtomicOp::Or => "rt_gpu_atomic_or",
        GpuAtomicOp::Xor => "rt_gpu_atomic_xor",
        GpuAtomicOp::Xchg => "rt_gpu_atomic_exchange",
    };
    let func_id = ctx.runtime_funcs[func_name];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let ptr_val = ctx.vreg_values[&ptr];
    let value_val = ctx.vreg_values[&value];
    let call = adapted_call(builder, func_ref, &[ptr_val, value_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

/// Compile GPU atomic compare-exchange
/// Returns the old value at the memory location
pub(crate) fn compile_gpu_atomic_cmpxchg<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    ptr: VReg,
    expected: VReg,
    desired: VReg,
) {
    let func_id = ctx.runtime_funcs["rt_gpu_atomic_cmpxchg"];
    let func_ref = ctx.module.declare_func_in_func(func_id, builder.func);
    let ptr_val = ctx.vreg_values[&ptr];
    let expected_val = ctx.vreg_values[&expected];
    let desired_val = ctx.vreg_values[&desired];
    let call = adapted_call(builder, func_ref, &[ptr_val, expected_val, desired_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

pub(crate) fn compile_dict_lit<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    keys: &[VReg],
    values: &[VReg],
) {
    let dict_new_id = ctx.runtime_funcs["rt_dict_new"];
    let dict_new_ref = ctx.module.declare_func_in_func(dict_new_id, builder.func);
    let capacity = builder.ins().iconst(types::I64, (keys.len() * 2) as i64);
    let call = adapted_call(builder, dict_new_ref, &[capacity]);
    let dict = builder.inst_results(call)[0];

    let dict_set_id = ctx.runtime_funcs["rt_dict_set"];
    let dict_set_ref = ctx.module.declare_func_in_func(dict_set_id, builder.func);

    for (key, val) in keys.iter().zip(values.iter()) {
        let key_val = ctx.vreg_values[key];
        let val_val = ctx.vreg_values[val];
        // Pass keys and values directly - they are already RuntimeValues.
        adapted_call(builder, dict_set_ref, &[dict, key_val, val_val]);
    }
    ctx.vreg_values.insert(dest, dict);
}

pub(crate) fn compile_index_get<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    collection: VReg,
    index: VReg,
) {
    let index_get_id = ctx.runtime_funcs["rt_index_get"];
    let index_get_ref = ctx.module.declare_func_in_func(index_get_id, builder.func);
    let coll_val = get_vreg_or_default(ctx, builder, &collection);
    let idx_val = get_vreg_or_default(ctx, builder, &index);

    // Pass the index directly - all values in AOT codegen are already RuntimeValues
    // (tagged integers, heap pointers, etc.). Wrapping with rt_value_int would corrupt
    // non-integer keys (e.g., string keys for dict access).
    let call = adapted_call(builder, index_get_ref, &[coll_val, idx_val]);
    let runtime_value = builder.inst_results(call)[0];

    // Return the RuntimeValue directly without unwrapping.
    // The result could be any type (string, array, object, etc.) - not just integers.
    // Type-specific unboxing is handled by MirInst::Unbox when needed.
    ctx.vreg_values.insert(dest, runtime_value);
}

pub(crate) fn compile_index_set<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    collection: VReg,
    index: VReg,
    value: VReg,
) {
    let index_set_id = ctx.runtime_funcs["rt_index_set"];
    let index_set_ref = ctx.module.declare_func_in_func(index_set_id, builder.func);
    let coll_val = get_vreg_or_default(ctx, builder, &collection);
    let idx_val = get_vreg_or_default(ctx, builder, &index);
    let val = get_vreg_or_default(ctx, builder, &value);

    // Pass index and value directly - all values in AOT codegen are already RuntimeValues.
    // Wrapping with rt_value_int would corrupt non-integer keys/values.
    adapted_call(builder, index_set_ref, &[coll_val, idx_val, val]);
}

pub(crate) fn compile_slice_op<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    collection: VReg,
    start: Option<VReg>,
    end: Option<VReg>,
    step: Option<VReg>,
) {
    let slice_id = ctx.runtime_funcs["rt_slice"];
    let slice_ref = ctx.module.declare_func_in_func(slice_id, builder.func);
    let coll_val = ctx.vreg_values[&collection];

    let start_val = start
        .map(|s| ctx.vreg_values[&s])
        .unwrap_or_else(|| builder.ins().iconst(types::I64, 0));
    let end_val = end
        .map(|e| ctx.vreg_values[&e])
        .unwrap_or_else(|| builder.ins().iconst(types::I64, i64::MAX));
    let step_val = step
        .map(|s| ctx.vreg_values[&s])
        .unwrap_or_else(|| builder.ins().iconst(types::I64, 1));

    let call = adapted_call(builder, slice_ref, &[coll_val, start_val, end_val, step_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
}

pub(crate) fn compile_const_string<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    value: &str,
) -> InstrResult<()> {
    // Literal boxing is interned: this instruction re-executes on every
    // evaluation of the literal expression, and the no-GC tier never frees,
    // so a per-eval rt_string_new leaked one registered heap string per
    // execution (~9 live objects per source char during self-hosted parse —
    // bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20). The rodata
    // (ptr, len) is stable, so rt_string_new_literal returns one shared box.
    let string_new_id = ctx.runtime_funcs["rt_string_new_literal"];
    let string_new_ref = ctx.module.declare_func_in_func(string_new_id, builder.func);

    let (ptr, len_val) = if value.is_empty() {
        (builder.ins().iconst(types::I64, 0), builder.ins().iconst(types::I64, 0))
    } else {
        create_string_constant(ctx, builder, value)?
    };

    let call = adapted_call(builder, string_new_ref, &[ptr, len_val]);
    let result = builder.inst_results(call)[0];
    ctx.vreg_values.insert(dest, result);
    Ok(())
}

pub(crate) fn compile_fstring_format<M: Module>(
    ctx: &mut InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    dest: VReg,
    parts: &[FStringPart],
) -> InstrResult<()> {
    let string_concat_id = ctx.runtime_funcs["rt_string_concat"];
    let string_concat_ref = ctx.module.declare_func_in_func(string_concat_id, builder.func);

    let mut result: Option<cranelift_codegen::ir::Value> = None;

    for part in parts {
        let part_str = match part {
            FStringPart::Literal(s) => {
                if s.is_empty() {
                    continue;
                }
                // Interned: static literal part, same rationale as
                // compile_const_string above.
                let lit_new_id = ctx.runtime_funcs["rt_string_new_literal"];
                let lit_new_ref = ctx.module.declare_func_in_func(lit_new_id, builder.func);
                let (ptr, len_val) = create_string_constant(ctx, builder, s)?;
                let call = adapted_call(builder, lit_new_ref, &[ptr, len_val]);
                builder.inst_results(call)[0]
            }
            FStringPart::Expr(vreg) => {
                // Convert expression value to string for interpolation
                let val = ctx.vreg_values[vreg];
                let to_str_id = ctx.runtime_funcs["rt_value_to_string"];
                let to_str_ref = ctx.module.declare_func_in_func(to_str_id, builder.func);
                let call = adapted_call(builder, to_str_ref, &[val]);
                builder.inst_results(call)[0]
            }
            FStringPart::ExprWithFormat(vreg, format_spec) => {
                // Convert expression value to formatted string using format specifier
                let val = ctx.vreg_values[vreg];
                let (fmt_ptr, fmt_len) = create_string_constant(ctx, builder, format_spec)?;
                let fmt_id = ctx.runtime_funcs["rt_value_format_string"];
                let fmt_ref = ctx.module.declare_func_in_func(fmt_id, builder.func);
                let call = adapted_call(builder, fmt_ref, &[val, fmt_ptr, fmt_len]);
                builder.inst_results(call)[0]
            }
        };

        result = Some(match result {
            None => part_str,
            Some(prev) => {
                let concat_call = adapted_call(builder, string_concat_ref, &[prev, part_str]);
                builder.inst_results(concat_call)[0]
            }
        });
    }

    let final_str = match result {
        Some(val) => val,
        None => {
            let string_new_id = ctx.runtime_funcs["rt_string_new"];
            let string_new_ref = ctx.module.declare_func_in_func(string_new_id, builder.func);
            let null_ptr = builder.ins().iconst(types::I64, 0);
            let zero_len = builder.ins().iconst(types::I64, 0);
            let empty_call = adapted_call(builder, string_new_ref, &[null_ptr, zero_len]);
            builder.inst_results(empty_call)[0]
        }
    };

    ctx.vreg_values.insert(dest, final_str);
    Ok(())
}
