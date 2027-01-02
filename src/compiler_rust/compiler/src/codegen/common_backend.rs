//! Common backend infrastructure for both AOT and JIT compilation.
//!
//! This module provides a generic `CodegenBackend<M: Module>` that handles
//! shared functionality between AOT (ObjectModule) and JIT (JITModule) backends.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, LazyLock, Mutex};

use cranelift_codegen::ir::{types, AbiParam, InstBuilder, UserFuncName};
use cranelift_codegen::isa::{CallConv, OwnedTargetIsa};
use cranelift_codegen::settings::{self, Configurable, Flags};
use cranelift_codegen::Context;
use cranelift_module::{Linkage, Module};
use target_lexicon::Triple;
use thiserror::Error;

use simple_common::target::{Target, TargetArch, TargetCpu, TargetOS};

use crate::hir::TypeId;
use crate::mir::{MirFunction, MirInst, MirModule};

use super::func_id_table::FuncIdTable;
use super::instr::compile_function_body;
use super::mir_inline::inline_small_pure_functions;
use super::runtime_sffi::runtime_funcs_for_target;
use super::shared::{build_mir_signature, create_body_stub, expand_with_outlined, expand_with_outlined_consuming};

/// Common error type for codegen backends
#[derive(Error, Debug)]
pub enum BackendError {
    #[error("Compilation error: {0}")]
    Compilation(String),

    #[error("Unsupported type: {0:?}")]
    UnsupportedType(TypeId),

    #[error("Unknown function: {0}")]
    UnknownFunction(String),

    #[error("Module error: {0}")]
    ModuleError(String),

    #[error("Unsupported target architecture: {0}")]
    UnsupportedTarget(String),
}

pub type BackendResult<T> = Result<T, BackendError>;

/// Generated module initialization is normally silent.  This gate is opt-in
/// because a compiler-scale module can have thousands of runtime-backed
/// initializers.
fn is_windows_arm64(target: Target) -> bool {
    target.os == TargetOS::Windows && target.arch == TargetArch::Aarch64
}

fn module_init_trace_enabled_for(value: Option<&str>) -> bool {
    value.is_some_and(|value| value != "0")
}

fn module_init_trace_enabled() -> bool {
    module_init_trace_enabled_for(std::env::var("SIMPLE_JIT_MODULE_INIT_TRACE").ok().as_deref())
}

fn emit_module_init_trace<M: Module>(
    module: &mut M,
    builder: &mut cranelift_frontend::FunctionBuilder,
    trace_id: cranelift_module::FuncId,
    index: usize,
    label: &str,
) -> BackendResult<()> {
    let message = format!("[jit-module-init] before index={index} {label}\n");
    let data_name = format!(".Ljit_module_init_trace_{index:06}");
    let data_id = module
        .declare_data(&data_name, Linkage::Local, false, false)
        .map_err(|error| BackendError::ModuleError(format!("declare module-init trace data: {error}")))?;
    let message_len = message.len() as i64;
    let mut data = cranelift_module::DataDescription::new();
    data.define(message.into_bytes().into_boxed_slice());
    module
        .define_data(data_id, &data)
        .map_err(|error| BackendError::ModuleError(format!("define module-init trace data: {error}")))?;
    let data_ref = module.declare_data_in_func(data_id, builder.func);
    let pointer = builder.ins().global_value(types::I64, data_ref);
    let length = builder.ins().iconst(types::I64, message_len);
    let trace_ref = module.declare_func_in_func(trace_id, builder.func);
    builder.ins().call(trace_ref, &[pointer, length]);
    Ok(())
}

/// Names of globals the given functions load or store.
pub(crate) fn referenced_global_names(functions: &[MirFunction]) -> HashSet<String> {
    let mut names = HashSet::new();
    for func in functions {
        for block in &func.blocks {
            for inst in &block.instructions {
                match inst {
                    MirInst::GlobalLoad { global_name, .. } | MirInst::GlobalStore { global_name, .. } => {
                        names.insert(global_name.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    names
}

pub(crate) fn referenced_call_names(functions: &[MirFunction]) -> HashSet<String> {
    let mut names = HashSet::new();
    for func in functions {
        // Generator / async state machines are lowered from *function-level*
        // metadata (`MirFunction::generator_states` / `async_states`), not from
        // any `MirInst`, so the per-instruction walk below can never see them.
        // `codegen/instr/body.rs` indexes these names unconditionally once the
        // metadata is present (body.rs:552/559/613/773/931/936/1051/1059), so
        // they must be declared or body compilation panics with
        // "no entry found for key".
        if func.generator_states.is_some() {
            for n in [
                "rt_generator_get_state",
                "rt_generator_get_ctx",
                "rt_generator_set_state",
                "rt_generator_mark_done",
                "rt_generator_load_slot",
                "rt_generator_store_slot",
                "rt_array_get",
                "rt_array_new",
                "rt_array_push",
                "rt_value_int",
                "rt_value_nil",
            ] {
                names.insert(n.to_string());
            }
        }
        if func.async_states.is_some() {
            for n in [
                "rt_future_get_state",
                "rt_future_get_ctx",
                "rt_future_set_state",
                "rt_array_get",
                "rt_array_new",
                "rt_array_push",
                "rt_value_int",
                "rt_value_nil",
            ] {
                names.insert(n.to_string());
            }
        }
        for block in &func.blocks {
            for inst in &block.instructions {
                match inst {
                    MirInst::Call { target, .. } => {
                        let raw = target.name();
                        names.insert(raw.to_string());
                        // Also declare the canonical alias target so that the
                        // runtime_funcs.get(sffi_name) branch in compile_call
                        // fires (with proper text-arg expansion) instead of
                        // falling through to the cross-module path.
                        // e.g., "rt_file_delete" → also insert "rt_file_remove"
                        let base = super::instr::calls::strip_call_module_prefix(raw);
                        if let Some(alias) = super::instr::calls::sffi_alias_target(base) {
                            names.insert(alias.to_string());
                        }
                        // The inlined `[u32]` set traps on a byte-packed `[u8]`
                        // through this cold-branch symbol, never named in MIR.
                        if matches!(base, "rt_typed_words_i64_set" | "rt_array_copy")
                            && func.fresh_closure_call_ids.is_some()
                        {
                            names.insert("rt_array_free".to_string());
                        }
                        if matches!(base, "rt_typed_words_u32_set" | "rt_typed_words_u64_set") {
                            names.insert("rt_typed_words_byte_write_trap".to_string());
                        }
                        // The JIT's inlined `a[i]` read and the assignment
                        // `a[i] = v` report an out-of-range index through this cold-branch symbol.
                        if matches!(
                            base,
                            "rt_array_get"
                                | "rt_array_get_text"
                                | "rt_typed_bytes_u8_at"
                                | "rt_typed_words_u32_at"
                                | "rt_typed_words_i64_at"
                                | "rt_typed_words_u64_at"
                                | "rt_array_set"
                                | "rt_array_set_text"
                                | "rt_array_remove"
                                | "rt_array_insert"
                                | "rt_collection_remove"
                                | "rt_index_set"
                                | "rt_typed_bytes_u8_set"
                                | "rt_typed_f64_set"
                                | "rt_typed_words_u32_set"
                                | "rt_typed_words_i64_set"
                                | "rt_typed_words_u64_set"
                        ) {
                            names.insert("rt_trap_index_oob".to_string());
                        }
                        if base == "rt_index_set" {
                            // Untags the index for that report.
                            names.insert("rt_value_unbox_int".to_string());
                        }
                        // Every inlined `[u32]`/`[u64]` typed-word writer traps
                        // on a packed `[f64]` array through this cold-branch
                        // symbol (`trap_typed_word_store_into_packed_f64`), which
                        // is never named in MIR.
                        if base == "rt_struct_check_type" || base == "rt_struct_type_id" {
                            names.insert("rt_struct_alloc_typed".to_string());
                        }
                        if matches!(
                            base,
                            "rt_typed_words_u32_set"
                                | "rt_typed_words_u64_set"
                                | "rt_typed_words_u32_push"
                                | "rt_typed_words_u64_push"
                                | "rt_typed_words_u32_push_known_at"
                                | "rt_typed_words_u64_push_known_at"
                                | "rt_typed_words_u32_push_known_data_at"
                                | "rt_typed_words_u64_push_known_data_at"
                                | "rt_typed_words_u32_store_known_data_at"
                                | "rt_typed_words_u64_store_known_data_at"
                        ) {
                            names.insert("rt_typed_f64_store_type_trap".to_string());
                        }
                    }
                    MirInst::InterpCall { func_name, .. } => {
                        names.insert(func_name.clone());
                        // The interp bridge returns boxed RuntimeValues; raw
                        // bool/int destinations are unboxed via this helper.
                        names.insert("rt_value_raw_i64".to_string());
                        // InterpCall arguments are RuntimeValues. Raw scalar
                        // VRegs must be tagged before entering the bridge.
                        names.insert("rt_value_int".to_string());
                        names.insert("rt_value_float".to_string());
                        names.insert("rt_value_bool".to_string());
                        names.insert("rt_value_as_float".to_string());
                    }
                    MirInst::InterpEval { .. } => {
                        names.insert("rt_interp_eval".to_string());
                    }
                    MirInst::BoxFloat { .. } => {
                        // Container floats are heap-boxed losslessly via a
                        // runtime call (see cranelift/llvm emit_box_float).
                        names.insert("rt_value_float".to_string());
                    }
                    MirInst::UnboxFloat { .. } => {
                        // Reading a boxed float back calls rt_value_as_float.
                        names.insert("rt_value_as_float".to_string());
                    }
                    MirInst::DictLit { .. } => {
                        names.insert("rt_dict_new".to_string());
                        names.insert("rt_dict_set".to_string());
                    }
                    MirInst::IndexGet { .. } => {
                        names.insert("rt_index_get".to_string());
                    }
                    MirInst::BinOp {
                        op: crate::hir::BinOp::Div | crate::hir::BinOp::Mod,
                        ..
                    } => {
                        // The hosted zero-divisor check, a cold-branch symbol.
                        names.insert("rt_trap_div_zero".to_string());
                    }
                    MirInst::BinOp {
                        op: crate::hir::BinOp::Pow,
                        ..
                    } => {
                        // The integer `**` negative-exponent check.
                        names.insert("rt_trap_negative_exponent".to_string());
                    }
                    MirInst::IndexSet { .. } => {
                        names.insert("rt_index_set".to_string());
                    }
                    MirInst::SliceOp { .. } => {
                        names.insert("rt_slice".to_string());
                    }
                    MirInst::ActorSpawn { .. } => {
                        names.insert("rt_actor_spawn".to_string());
                    }
                    MirInst::ActorSend { .. } => {
                        names.insert("rt_actor_send".to_string());
                    }
                    MirInst::ActorRecv { .. } => {
                        names.insert("rt_actor_recv".to_string());
                    }
                    MirInst::ActorJoin { .. } => {
                        names.insert("rt_actor_join".to_string());
                    }
                    MirInst::ActorReply { .. } => {
                        names.insert("rt_actor_reply".to_string());
                    }
                    MirInst::FutureCreate { .. } => {
                        names.insert("rt_future_new".to_string());
                    }
                    MirInst::Await { .. } => {
                        names.insert("rt_future_await".to_string());
                    }
                    MirInst::GeneratorCreate { .. } => {
                        names.insert("rt_generator_new".to_string());
                    }
                    MirInst::GeneratorNext { .. } => {
                        names.insert("rt_generator_next".to_string());
                        names.insert("rt_value_as_int".to_string());
                    }
                    MirInst::Cast { from_ty, to_ty, .. } => {
                        if *from_ty == TypeId::ANY && *to_ty == TypeId::BOOL {
                            names.insert("rt_value_truthy".to_string());
                        }
                        if matches!(*from_ty, TypeId::ANY | TypeId::STRING)
                            && matches!(
                                *to_ty,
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
                            names.insert(
                                if *to_ty == TypeId::U64 {
                                    "rt_value_as_u64"
                                } else {
                                    "rt_value_as_int"
                                }
                                .to_string(),
                            );
                        }
                    }
                    MirInst::Drop { ty, .. } => {
                        if *ty == TypeId::STRING {
                            names.insert("rt_string_free".to_string());
                        } else if !super::instr::is_drop_scalar_type(*ty) {
                            names.insert("rt_rc_release".to_string());
                        }
                    }
                    MirInst::Yield { .. } => {
                        names.insert("rt_generator_set_state".to_string());
                        names.insert("rt_value_int".to_string());
                    }
                    MirInst::Wait { .. } => {
                        names.insert("rt_wait".to_string());
                    }
                    // SIMD vector ops lower straight to `rt_vec_*` runtime calls
                    // in codegen/instr/{collections,simd_stubs}.rs. Several of
                    // those sites index `ctx.runtime_funcs[..]` directly, so a
                    // missing declaration is a panic, not a graceful error.
                    MirInst::VecLit { .. } => {
                        names.insert("rt_array_new".to_string());
                        names.insert("rt_array_push".to_string());
                    }
                    MirInst::VecSum { .. } => {
                        names.insert("rt_vec_sum".to_string());
                    }
                    MirInst::VecProduct { .. } => {
                        names.insert("rt_vec_product".to_string());
                    }
                    MirInst::VecMin { .. } => {
                        names.insert("rt_vec_min".to_string());
                    }
                    MirInst::VecMax { .. } => {
                        names.insert("rt_vec_max".to_string());
                    }
                    MirInst::VecAll { .. } => {
                        names.insert("rt_vec_all".to_string());
                    }
                    MirInst::VecAny { .. } => {
                        names.insert("rt_vec_any".to_string());
                    }
                    MirInst::VecExtract { .. } => {
                        names.insert("rt_vec_extract".to_string());
                    }
                    MirInst::VecWith { .. } => {
                        names.insert("rt_vec_with".to_string());
                    }
                    MirInst::VecSqrt { .. } => {
                        names.insert("rt_vec_sqrt".to_string());
                    }
                    MirInst::VecAbs { .. } => {
                        names.insert("rt_vec_abs".to_string());
                    }
                    MirInst::VecFloor { .. } => {
                        names.insert("rt_vec_floor".to_string());
                    }
                    MirInst::VecCeil { .. } => {
                        names.insert("rt_vec_ceil".to_string());
                    }
                    MirInst::VecRound { .. } => {
                        names.insert("rt_vec_round".to_string());
                    }
                    MirInst::VecShuffle { .. } => {
                        names.insert("rt_vec_shuffle".to_string());
                    }
                    MirInst::VecBlend { .. } => {
                        names.insert("rt_vec_blend".to_string());
                    }
                    MirInst::VecSelect { .. } => {
                        names.insert("rt_vec_select".to_string());
                    }
                    MirInst::VecLoad { .. } => {
                        names.insert("rt_vec_load".to_string());
                    }
                    MirInst::VecStore { .. } => {
                        names.insert("rt_vec_store".to_string());
                    }
                    MirInst::VecGather { .. } => {
                        names.insert("rt_vec_gather".to_string());
                    }
                    MirInst::VecScatter { .. } => {
                        names.insert("rt_vec_scatter".to_string());
                    }
                    MirInst::VecFma { .. } => {
                        names.insert("rt_vec_fma".to_string());
                    }
                    MirInst::VecRecip { .. } => {
                        names.insert("rt_vec_recip".to_string());
                    }
                    MirInst::VecMaskedLoad { .. } => {
                        names.insert("rt_vec_masked_load".to_string());
                    }
                    MirInst::VecMaskedStore { .. } => {
                        names.insert("rt_vec_masked_store".to_string());
                    }
                    MirInst::VecMinVec { .. } => {
                        names.insert("rt_vec_min_vec".to_string());
                    }
                    MirInst::VecMaxVec { .. } => {
                        names.insert("rt_vec_max_vec".to_string());
                    }
                    MirInst::VecClamp { .. } => {
                        names.insert("rt_vec_clamp".to_string());
                    }
                    MirInst::NeighborLoad { .. } => {
                        names.insert("rt_neighbor_load".to_string());
                    }
                    // GPU intrinsics lower to `rt_gpu_*`; `compile_gpu_atomic`
                    // picks the concrete symbol from the op at codegen time, so
                    // declare the whole atomic family for a GpuAtomic inst.
                    MirInst::GpuAtomic { .. } => {
                        for n in [
                            "rt_gpu_atomic_add",
                            "rt_gpu_atomic_add_i64",
                            "rt_gpu_atomic_sub",
                            "rt_gpu_atomic_sub_i64",
                            "rt_gpu_atomic_min",
                            "rt_gpu_atomic_min_i64",
                            "rt_gpu_atomic_max",
                            "rt_gpu_atomic_max_i64",
                            "rt_gpu_atomic_and",
                            "rt_gpu_atomic_and_i64",
                            "rt_gpu_atomic_or",
                            "rt_gpu_atomic_or_i64",
                            "rt_gpu_atomic_xor",
                            "rt_gpu_atomic_xor_i64",
                            "rt_gpu_atomic_exchange",
                            "rt_gpu_atomic_xchg_i64",
                        ] {
                            names.insert(n.to_string());
                        }
                    }
                    MirInst::GpuAtomicCmpXchg { .. } => {
                        names.insert("rt_gpu_atomic_cmpxchg".to_string());
                    }
                    MirInst::GpuGlobalId { .. } => {
                        names.insert("rt_gpu_global_id".to_string());
                    }
                    MirInst::GpuLocalId { .. } => {
                        names.insert("rt_gpu_local_id".to_string());
                    }
                    MirInst::GpuGroupId { .. } => {
                        names.insert("rt_gpu_group_id".to_string());
                    }
                    MirInst::GpuGlobalSize { .. } => {
                        names.insert("rt_gpu_global_size".to_string());
                    }
                    MirInst::GpuLocalSize { .. } => {
                        names.insert("rt_gpu_local_size".to_string());
                    }
                    MirInst::GpuNumGroups { .. } => {
                        names.insert("rt_gpu_num_groups".to_string());
                    }
                    MirInst::GpuBarrier => {
                        names.insert("rt_gpu_barrier".to_string());
                    }
                    MirInst::GpuMemFence { .. } => {
                        names.insert("rt_gpu_mem_fence".to_string());
                    }
                    MirInst::GpuSharedAlloc { .. } => {
                        names.insert("rt_gpu_shared_alloc".to_string());
                    }
                    MirInst::GpuLoadF64 { .. } => {
                        names.insert("rt_gpu_load_f64".to_string());
                    }
                    MirInst::GpuStoreF64 { .. } => {
                        names.insert("rt_gpu_store_f64".to_string());
                    }
                    MirInst::GpuLoadI64 { .. } => {
                        names.insert("rt_gpu_load_i64".to_string());
                    }
                    MirInst::GpuStoreI64 { .. } => {
                        names.insert("rt_gpu_store_i64".to_string());
                    }
                    // `compile_builtin_method` (codegen/instr/methods.rs) picks
                    // the concrete symbol from the receiver type + method name
                    // at codegen time, so the whole bounded family it can emit
                    // must be declared. Keep in sync with the `"rt_*"` literals
                    // in methods.rs.
                    MirInst::BuiltinMethod { .. } => {
                        for n in [
                            "rt_array_clear",
                            "rt_array_data_ptr",
                            "rt_array_extend_i64",
                            "rt_array_len",
                            "rt_array_pop",
                            "rt_array_push",
                            "rt_array_reserve",
                            // Real tagging helpers used by methods.rs
                            // `wrap_value`. The former "rt_box_float"/
                            // "rt_box_int" entries here named symbols that
                            // do not exist in the runtime at all.
                            "rt_value_float",
                            "rt_value_int",
                            "rt_contains",
                            "rt_dict_clear",
                            "rt_dict_copy",
                            "rt_dict_keys",
                            "rt_dict_len",
                            "rt_dict_set",
                            "rt_dict_values",
                            "rt_index_get",
                            "rt_get",
                            "rt_index_set",
                            "rt_len",
                            "rt_method_not_found",
                            "rt_reverse",
                            "rt_reverse_mut",
                            "rt_slice",
                            "rt_slice_text_bytes",
                            "rt_string_concat",
                            "rt_string_data",
                            "rt_string_ends_with",
                            "rt_string_len",
                            "rt_string_char_count",
                            "rt_string_starts_with",
                            "rt_string_parse_int",
                            "rt_string_to_float",
                            // methods.rs parses a STRING receiver rather than
                            // bit-converting its pointer and runtime-dispatches
                            // erased numeric conversions; all helpers must be
                            // pre-declared or the emit fails to resolve them.
                            "rt_string_to_int",
                            "rt_any_to_int",
                            "rt_any_to_int_opt",
                            "rt_value_as_float",
                            "rt_value_eq",
                            "rt_value_is_bool",
                            "rt_value_is_float",
                            "rt_value_is_int",
                            "rt_tuple_get",
                            "rt_tuple_len",
                            "rt_tuple_set",
                            "rt_value_bool",
                        ] {
                            names.insert(n.to_string());
                        }
                    }
                    // `try_compile_builtin_method_call`
                    // (codegen/instr/closures_structs.rs) is the dispatch site
                    // for method calls lowered as `MethodCallStatic` (e.g.
                    // `f.sin()`, `f.pow(x)`, `f.max(x)`) — it picks the
                    // concrete `rt_math_*` symbol from the method name at
                    // codegen time, same pre-declaration problem as
                    // `BuiltinMethod` above. Gate on the func_name's method
                    // suffix so this family is only pulled in for programs
                    // that actually use one of these methods.
                    // compile_method_call_virtual's JIT receiver guard
                    // (closures_structs.rs) aborts through rt_method_not_found
                    // when the receiver carries no known vtable.
                    MirInst::MethodCallVirtual { .. } => {
                        names.insert("rt_method_not_found".to_string());
                    }
                    MirInst::MethodCallStatic { func_name, .. } => {
                        // try_emit_vtable_type_switch (closures_structs.rs)
                        // falls back to rt_method_not_found on a vtable miss.
                        names.insert("rt_method_not_found".to_string());
                        if matches!(func_name.as_str(), "Array.reduce" | "Array.fold") {
                            names.insert("rt_typed_f64_at".to_string());
                        }
                        let method_suffix = func_name.rsplit('.').next().unwrap_or(func_name.as_str());
                        if method_suffix == "remove" {
                            names.insert("rt_trap_index_oob".to_string());
                        }
                        // Same table the method lowering consults, so a method it
                        // routes to `rt_math_*` is always predeclared here.
                        if let Some(n) = super::scalar_float_methods::rt_math_unary(method_suffix)
                            .or_else(|| super::scalar_float_methods::rt_math_binary(method_suffix))
                        {
                            names.insert(n.to_string());
                        }
                    }
                    MirInst::FStringFormat { .. } => {
                        for n in [
                            "rt_string_new",
                            "rt_string_new_literal",
                            "rt_string_concat",
                            "rt_value_to_string",
                            "rt_value_format_string",
                        ] {
                            names.insert(n.to_string());
                        }
                    }
                    MirInst::TupleLit { .. } => {
                        names.insert("rt_tuple_new".to_string());
                        names.insert("rt_tuple_set".to_string());
                    }
                    // codegen/instr/pointers.rs selects by PointerKind.
                    MirInst::PointerNew { .. } | MirInst::PointerRef { .. } | MirInst::PointerDeref { .. } => {
                        for n in [
                            "rt_shared_new",
                            "rt_shared_get",
                            "rt_shared_downgrade",
                            "rt_unique_new",
                            "rt_unique_get",
                            "rt_handle_new",
                            "rt_handle_get",
                            "rt_weak_upgrade",
                        ] {
                            names.insert(n.to_string());
                        }
                    }
                    MirInst::DecisionProbe { .. } => {
                        names.insert("rt_coverage_decision_probe".to_string());
                    }
                    MirInst::ConditionProbe { .. } => {
                        names.insert("rt_coverage_condition_probe".to_string());
                    }
                    MirInst::PathProbe { .. } => {
                        names.insert("rt_path_probe".to_string());
                    }
                    MirInst::ParMap { .. } => {
                        names.insert("rt_par_map".to_string());
                        names.insert("rt_array_len".to_string());
                    }
                    MirInst::ParReduce { .. } => {
                        names.insert("rt_par_reduce".to_string());
                        names.insert("rt_array_len".to_string());
                    }
                    MirInst::ParFilter { .. } => {
                        names.insert("rt_par_filter".to_string());
                        names.insert("rt_array_len".to_string());
                    }
                    MirInst::ParForEach { .. } => {
                        names.insert("rt_par_for_each".to_string());
                        names.insert("rt_array_len".to_string());
                    }
                    MirInst::UnitBoundCheck { .. } => {
                        names.insert("simple_unit_bound_check".to_string());
                    }
                    MirInst::ContractCheck { .. } => {
                        names.insert("simple_contract_check".to_string());
                    }
                    MirInst::ContractOldCapture { .. } => {
                        names.insert("rt_interp_eval".to_string());
                    }
                    _ => {}
                }
            }
        }
    }
    names
}

/// Compute the `__module_init[_<prefix>]` symbol name for a module, shared by
/// the Cranelift and LLVM backends so both linkers agree on the same name.
pub(crate) fn module_init_symbol(module_prefix: Option<&str>) -> String {
    match module_prefix {
        Some(prefix) if !prefix.is_empty() => {
            let sanitized = prefix.replace('.', "_dot_");
            format!("__module_init_{}", sanitized)
        }
        _ => "__module_init".to_string(),
    }
}

pub(in crate::codegen) fn make_module_init_dynamic_name(module_name: &str) -> String {
    let normalized = module_name.replace('.', "_").replace('/', "_").replace('-', "_");
    if normalized.is_empty() {
        "__module_init_dynamic".to_string()
    } else {
        format!("__module_init_{normalized}_dynamic")
    }
}

/// Todo 1124: for each module-level `val G = F` whose closure is built over
/// `F$boxed` by `generate_module_init`, the facts word of that thunk
/// (`closure_boxed_entry::fn_value_thunk_facts`): from `F`'s own signature
/// when this unit defines it, else from `G`'s function type (the import
/// thunk is built from that type). None when releases are off (the JIT
/// sandbox) or nothing would be freed.
fn global_init_function_facts(
    mir: &crate::mir::MirModule,
    functions: &[crate::mir::MirFunction],
) -> std::collections::HashMap<String, i64> {
    let mut out = std::collections::HashMap::new();
    if !functions.iter().any(|f| f.closure_box_releases) {
        return out;
    }
    for (global_name, func_name) in &mir.global_init_functions {
        let local = functions.iter().find(|f| &f.name == func_name && !f.blocks.is_empty());
        let facts = if let Some(func) = local {
            let params: Vec<crate::hir::TypeId> = func.params.iter().map(|p| p.ty).collect();
            super::closure_boxed_entry::fn_value_thunk_facts(&params, func.return_type)
        } else {
            let fn_ty = mir
                .globals
                .iter()
                .find(|(name, _, _)| name == global_name)
                .and_then(|(_, ty, _)| mir.type_registry.get(*ty));
            let Some(crate::hir::HirType::Function { params, ret }) = fn_ty else {
                continue;
            };
            super::closure_boxed_entry::fn_value_thunk_facts(params, *ret)
        };
        let word = facts.encode();
        if word != 0 {
            out.insert(global_name.clone(), word);
        }
    }
    out
}

fn find_dynamic_init_func_ids(
    func_ids: &BTreeMap<String, cranelift_module::FuncId>,
    module_name: &Option<String>,
) -> Vec<cranelift_module::FuncId> {
    // ALL modules' dynamic inits must run, not one. This used to return the
    // single id matching `module_name` (or the FIRST match as a fallback), so
    // in a flattened multi-module unit every OTHER module's function-call
    // initialized globals were never stored — the typed GlobalLoad then read
    // an uninitialized slot and produced silently wrong values (measured:
    // gzip/crc.spl's fn-initialized _CRC32_TABLE failing the CRC-32 KAT under
    // SIMPLE_JIT_STRICT=1; see doc/08_tracking/bug/
    // jit_module_val_array_indexing_15x_slow_2026-08-18.md "SEVERITY UPGRADE").
    // Order: the entry module's init first (preserves the old single-module
    // behavior for intra-module ordering), then the rest in name order
    // (BTreeMap iteration — deterministic).
    let mut ids: Vec<cranelift_module::FuncId> = Vec::new();
    if let Some(name) = module_name.as_ref().map(|name| make_module_init_dynamic_name(name)) {
        if let Some(id) = func_ids.get(&name).copied() {
            ids.push(id);
        }
    }
    if let Some(id) = func_ids.get("__module_init_dynamic").copied() {
        if !ids.contains(&id) {
            ids.push(id);
        }
    }
    for (name, id) in func_ids.iter() {
        if name.starts_with("__module_init_") && name.ends_with("_dynamic") && !ids.contains(id) {
            ids.push(*id);
        }
    }
    ids
}

pub(crate) fn runtime_symbol_is_codegen_root(name: &str) -> bool {
    matches!(
        name,
        "__simple_runtime_init"
            | "__simple_runtime_shutdown"
            | "rt_set_args"
            | "rt_function_not_found"
            | "rt_string_new"
            // Emitted by codegen itself, never named in Simple source: the
            // decode wrapper `calls.rs` inserts around runtime entry points
            // that return `*const c_char` (see C_STRING_RETURNING_RUNTIME_FNS)
            // or tagged `RuntimeValue` booleans (see TAGGED_BOOL_RETURNING_RUNTIME_FNS).
            | "rt_cstring_to_text"
            | "rt_value_as_bool"
            | "rt_string_new_literal"
            | "rt_string_data"
            | "rt_string_len"
            // Emitted by `inline_runtime_len_value` for the text arm of a
            // user-facing `.len()` (code points, ADR-005 item 5).
            | "rt_string_char_count"
            // `inline_runtime_len_value` calls it for heap tag 4 (a Rust
            // RuntimeTuple) on an erased `.len()` receiver.
            | "rt_tuple_len"
            | "rt_string_bytes"
            // Erased numeric conversions synthesize these calls during
            // Cranelift lowering, so they can be absent from MIR call names.
            // `rt_any_cast_int` is the MIR call for `any as <int>`.
            | "rt_to_int_dynamic"
            | "rt_any_to_int"
            | "rt_any_to_int_opt"
            | "rt_any_cast_int"
            | "rt_any_cast_int_checked"
            | "rt_any_cast_float_checked"
            | "rt_char_to_string"
            | "rt_mut_param_set"
            | "rt_mut_param_take"
            | "rt_string_to_float"
            | "rt_string_to_int"
            | "rt_value_eq"
            | "rt_value_is_bool"
            | "rt_value_is_float"
            | "rt_value_is_int"
            | "rt_string_builder_new"
            | "rt_string_builder_push"
            | "rt_string_builder_finish"
            | "rt_string_builder_len"
            | "rt_string_builder_free"
            // Frees the boxed text copy after `rt_string_builder_push`
            // (`boxed_text_copy_freed_after_call`, calls.rs).
            | "rt_string_free"
            // Todo 1125: the guarded release of a string the compiler proved
            // dead, and its creation-time ownership answer.
            | "rt_string_unscoped"
            | "rt_string_release_fresh"
            // Todo 1149: creation-time ownership answer of a released object local.
            | "rt_object_unscoped"
            | "rt_object_release_ok"
            | "rt_allocation_owner_identity_v1"
            | "rt_print_str"
            | "rt_println_str"
            | "rt_eprint_str"
            | "rt_eprintln_str"
            | "rt_print_value"
            | "rt_println_value"
            | "rt_eprint_value"
            | "rt_eprintln_value"
            | "rt_contains"
            | "rt_len"
            | "rt_slice"
            | "rt_slice_text_bytes"
            | "rt_alloc"
            | "rt_struct_alloc"
            | "rt_struct_receiver_valid"
            | "rt_array_new"
            | "rt_byte_array_new"
            | "rt_array_len"
            | "rt_array_get"
            | "rt_array_get_text"
            | "rt_array_data_ptr_text"
            | "rt_array_set_text"
            | "rt_array_set_len_known_text"
            | "rt_array_push"
            | "rt_typed_bytes_u8_push"
            | "rt_tuple_new"
            // PatternBind lowers enum binding paths directly in codegen, so
            // these calls do not appear in referenced_call_names.
            | "rt_tuple_get"
            | "rt_tuple_set"
            | "rt_enum_new"
            | "rt_enum_new_none"
            | "rt_enum_new_raw_f64"
            | "rt_enum_register_name"
            | "rt_enum_register_raw_f64_payload"
            | "rt_enum_discriminant"
            | "rt_enum_id"
            | "rt_enum_payload"
            | "rt_enum_payload_tagged"
            | "rt_unwrap_or_trap_tagged"
            // P1 fix (2026-09-06): the `.is_some()` / `.is_none()` /
            // `.is_ok()` / `.is_err()` arms in
            // codegen/instr/closures_structs.rs::try_compile_builtin_method_call
            // synthesize these calls from a MIR `MethodCallStatic` whose
            // `func_name` is the SIMPLE method name (`"is_some"`). The runtime
            // symbol therefore never appears in `referenced_call_names`, so
            // without an entry here `runtime_funcs.get("rt_is_some")` returns
            // None, the arm bails to `Ok(None)`, and the caller emits
            // `rt_function_not_found("is_some")` — the hard-stop shape of
            // doc/08_tracking/bug/jit_is_some_is_none_method_dispatch_gap_2026-08-17.md
            // ("Runtime error: Function 'is_some' not found", exit 70).
            //
            // It presented as INTERMITTENT, which is why it read as a dispatch
            // bug rather than a declaration bug: a program that also pulls in
            // stdlib naming `rt_is_some` in its own MIR (e.g. anything using
            // `parse_i64`) gets the symbol declared as a side effect and the
            // arm fires normally. Same class, same cure, as `rt_contains`
            // above — which is precisely why `.contains()` never showed this.
            //
            // Scoped to these two, and measured that way. The sibling
            // `is_ok`/`is_err` arm calls `rt_enum_check_discriminant` and has
            // the same structural hazard, but it is NOT listed here: a genuine
            // `Result` receiver is lowered earlier and emits
            // `rt_enum_check_discriminant` as a real MIR `Call`
            // (`SIMPLE_DUMP_MIR` confirms), so the symbol is already in
            // `referenced_call_names` and an entry here would be dead. Whether
            // an ERASED `is_ok` receiver can reach the Cranelift arm with the
            // symbol undeclared was not established; if such a case is ever
            // observed failing the same way, this is where it belongs.
            | "rt_is_some"
            | "rt_is_present"
            | "rt_is_none"
            | "rt_try_is_absent"
            | "rt_enum_check_variant"
            | "rt_value_u64"
            | "rt_value_u64_compact"
            | "rt_value_is_u64"
            | "rt_value_unit"
            | "rt_value_is_unit"
            | "rt_unit_type_id"
            | "rt_unit_inner"
            | "rt_value_as_u64"
            | "rt_string_eq"
            // P0 fix (2026-07-22): rt_text_cmp_any backs the codegen/instr/core.rs
            // vreg_is_text fast path for BinOp::Lt/Gt/LtEq/GtEq (mirrors rt_string_eq
            // just above, which backs the same fast path for BinOp::Eq). Like
            // rt_string_eq it is emitted directly by codegen from a raw BinOp node,
            // never via a MIR call node, so it must be a codegen root here or it is
            // absent from `runtime_funcs` and call_runtime_2 panics with "missing
            // runtime fn". See doc/08_tracking/bug/sspec_test_path_false_green_undercount_2026-07-20.md.
            | "rt_text_cmp_any"
            // P1 fix (2026-07-22): flat-optional print helpers (see
            // codegen/runtime_sffi.rs for the full rationale). Inserted as a
            // genuine MIR Call node (mirrors rt_raw_i64_to_string), so this
            // entry is likely redundant with referenced_call_names, but kept
            // for parity/safety with the explicit call-site pattern.
            | "rt_opt_i64_to_string"
            | "rt_i64_to_hex"
            | "rt_opt_value_to_string"
            | "rt_opt_f64_value_to_string"
            | "rt_opt_bool_to_string"
            | "rt_opt_f64_to_string"
            | "rt_option_float_pack"
            | "rt_option_release_local"
            | "rt_float_option_release_word"
            | "rt_box_flat_i64_option_for_any"
            | "rt_box_flat_bool_option_for_any"
            | "rt_box_flat_f64_option_for_any"
            | "rt_box_tagged_option_for_any"
            | "rt_hash_text"
            | "rt_value_bool"
            | "rt_interp_call"
            | "rt_native_eq"
            | "rt_native_neq"
            // P0 follow-up (2026-08-01): rt_native_cmp is the ordering
            // counterpart of rt_native_eq, emitted directly from the
            // BinOp::Lt/Gt/LtEq/GtEq arm in codegen/instr/core.rs when neither
            // operand is statically typed. Like rt_native_eq and
            // rt_text_cmp_any it never appears as a MIR call node, so it must
            // be a codegen root here or it is absent from `runtime_funcs` and
            // call_runtime_2 panics with "missing runtime fn". See
            // doc/08_tracking/bug/jit_text_ordering_pointer_compare_2026-08-01.md.
            | "rt_native_cmp"
            // Synthesized directly by codegen (not by a MIR call node) and so
            // never present in `referenced_call_names`: the `BinOp::Pow` float
            // path (codegen/instr/core.rs) emits a `rt_math_pow` call. Must be
            // a codegen root or it is missing from `runtime_funcs` whenever a
            // typed `f64 ** x` reaches codegen (task #104: threading dict value
            // types made such float operands reachable for the first time).
            | "rt_math_pow"
            // P0 fix (2026-08-01): the `BinOp::In`/`BinOp::NotIn` arm in
            // codegen/instr/core.rs boxes the membership needle through
            // methods.rs `wrap_value` before calling rt_contains, exactly as
            // `.contains()` does. Those boxing helpers are emitted straight
            // from a BinOp node, never from a MIR BuiltinMethod node, so
            // without them here the JIT reports "unresolved external symbol
            // 'rt_box_int'" and silently drops the WHOLE MODULE to the
            // interpreter (exit 0, ~100-1000x slower) instead of failing.
            // See doc/08_tracking/bug/jit_in_operator_unboxed_needle_2026-08-01.md.
            | "rt_value_int"
            | "rt_value_float"
            // int61 truncation fix (2026-08-09): BoxInt/UnboxInt are emitted by
            // codegen itself, never as MIR call nodes, so both the boxer
            // (rt_value_int, above) and the decoder must be codegen roots or the
            // JIT reports "unresolved external symbol" and drops the whole
            // module to the interpreter.
            | "rt_value_unbox_int"
            | "rt_value_as_float"
            // Todo 1124: the indirect-call door and `UnboxFloat` free a
            // closure-boundary f64 box the callee consumed; neither is a MIR
            // call node, so the symbol must be declared without one.
            | "rt_float_release_fresh"
            // Todo 1124: a closure's boundary facts are stamped at creation
            // and read by the indirect-call door, both straight from codegen.
            | "rt_closure_set_boundary_facts"
            | "rt_closure_boundary_facts"
            | "rt_closure_new_text_borrow"
            | "rt_closure_borrows_text"
            // Todo 1124: a closure created and only called in one block is
            // freed at the block's end (when its creation was unscoped),
            // straight from codegen.
            | "rt_closure_release_fresh"
            | "rt_closure_unscoped"
            // Todo 1124: raw fast-path direct blocks of `compile_indirect_call`
            // take their unscoped token at the call door and release it after
            // the raw body returns, straight from codegen.
            | "rt_float_unscoped_token"
            // Runtime-facing closure convention (2026-08-21): ClosureCreate now
            // allocates a real `HeapObjectType::Closure` via rt_closure_new and
            // seats its captures with rt_closure_set_capture; the outlined body
            // reads them back with rt_closure_get_capture, and every indirect
            // call resolves its target with rt_closure_func_ptr. All four are
            // emitted straight from codegen, never as MIR call nodes, so they
            // must be codegen roots or the JIT reports "unresolved external
            // symbol" and drops the whole module to the interpreter.
            | "rt_closure_new"
            | "rt_closure_set_capture"
            | "rt_closure_get_capture"
            | "rt_closure_func_ptr"
            // P2 fix (2026-11-28): `compile_indirect_call` emits this refusal
            // when `rt_closure_func_ptr` answers NULL for a would-be callee,
            // so compiled code declines to jump through a non-callable value
            // (SIGSEGV, exit 139) and prints the shared "value is not
            // callable" diagnostic instead. Emitted straight from codegen,
            // never a MIR call node.
            // doc/08_tracking/bug/seed_jit_call_to_function_named_pass_segfaults_2026-11-28.md
            | "rt_value_not_callable"
            // Closure-taking collection helpers. These are emitted by the
            // `MethodCallStatic`/builtin-method dispatch table in
            // codegen/instr/closures_structs.rs straight from a method NAME
            // ("Array.map" -> rt_map), never as a MIR call node, so they are
            // absent from `referenced_call_names`. Without them here the table
            // arm silently answers `Ok(None)` and dispatch falls through to
            // "Function 'Array.map' not found" at RUNTIME — the exact failure
            // that appeared the moment the runtime-facing closure convention
            // stopped bailing such modules to the interpreter.
            | "rt_map"
            | "rt_array_map"
            | "rt_array_filter"
            | "rt_find"
            | "rt_array_find"
            | "rt_array_reduce"
            | "rt_option_map"
            | "rt_unwrap_or_else"
    )
}

/// Common codegen backend that works with any Cranelift Module type.
///
/// This struct contains all shared state and logic between AOT and JIT backends.
pub struct CodegenBackend<M: Module> {
    pub module: M,
    pub ctx: Context,
    pub func_ids: FuncIdTable,
    pub runtime_funcs: HashMap<&'static str, cranelift_module::FuncId>,
    pub global_ids: BTreeMap<String, cranelift_module::DataId>,
    pub body_stub: Option<cranelift_module::FuncId>,
    pub target: Target,
    /// Optional module prefix for name mangling (e.g., "compiler__frontend__core__lexer").
    /// When set, local function declarations are mangled as `prefix__name` to prevent
    /// symbol collisions in multi-file native builds. Raw names are also registered in
    /// func_ids so that intra-module calls by raw name still resolve locally.
    pub module_prefix: Option<String>,
    /// Whether this module contains the program entry point.
    /// When true, `main` is emitted as `spl_main` with Preemptible linkage so the
    /// C runtime entry stub can find it. When false, `main` is mangled like any
    /// other local function to avoid symbol collisions.
    pub is_entry_module: bool,
    /// Import map: raw function name → mangled name for cross-module resolution.
    /// Built during the discovery phase of multi-file native builds.
    pub import_map: std::sync::Arc<std::collections::HashMap<String, String>>,
    /// Set of function names that have multiple definitions across modules.
    /// These names keep their raw (unmangled) symbol name to avoid breaking
    /// cross-module resolution when the import map can't disambiguate.
    pub ambiguous_names: std::sync::Arc<std::collections::HashSet<String>>,
    /// Global names this module's code actually loads or stores (set by
    /// compile_all). An imported global that resolves through neither
    /// use_map nor import_map and is not in this set is NOT declared: the
    /// own-prefix fallback would name a symbol nothing defines, and COFF
    /// links fail on every undefined external even when unreferenced
    /// (doc/08_tracking/bug/windows_stage2_imported_a64_consts_undefined_2026-11-19.md).
    /// `None` keeps the old declare-everything behaviour.
    pub referenced_globals: Option<std::collections::HashSet<String>>,
    /// Per-module use map: local imported name → mangled name.
    /// Built from the current file's `use` statements. Used to resolve
    /// ambiguous cross-module imports that the global import map can't handle.
    pub use_map: std::collections::HashMap<String, String>,
    /// Set of mangled names that correspond to module-level data (val/var/
    /// const/static) rather than functions. When a cross-module imported
    /// global name resolves (via use_map/import_map) to a member of this set,
    /// `declare_globals` skips the function-import fast path and declares it
    /// as a data import instead. Without this, imported `val K: u32 = 1`
    /// style constants get registered as function imports and `GlobalLoad`
    /// returns the symbol's address instead of its value.
    pub data_exports: std::sync::Arc<std::collections::HashSet<String>>,
    /// Mangled function name → declared parameter count for cross-module free
    /// functions. Used to strip spurious nil receivers from module-qualified calls.
    pub fn_arities: std::sync::Arc<std::collections::HashMap<String, usize>>,
    /// Raw/resolved function name → declared return type. Direct calls do not
    /// carry a return type in seed MIR, so vreg typing consults this declaration table.
    function_return_types: std::collections::HashMap<String, TypeId>,
    /// Global enum definitions harvested during native-project discovery.
    pub enum_defs: std::sync::Arc<std::collections::HashMap<String, Vec<(String, Option<Vec<simple_parser::Type>>)>>>,
    /// Native-project compatibility: tag rt_pool_join results after raw
    /// closure-return lowering. Kept false for interpreter and `compile --native`.
    pub tag_runtime_pool_join_result: bool,
    /// Vtable data object IDs: struct_name -> DataId for each trait-impl struct.
    /// Used by compile_struct_init to write vtable_ptr at offset 0.
    pub vtable_data_ids: BTreeMap<String, cranelift_module::DataId>,
    /// Vtable data object IDs by TypeId (HIR TypeId -> DataId).
    /// Used by MirInst::StructInit dispatch which has type_id, not struct_name.
    pub vtable_type_ids: BTreeMap<crate::hir::TypeId, cranelift_module::DataId>,
    /// Trait-qualified vtable redirects: trait name -> [(header table, this
    /// trait's table)] for every struct whose header (FIRST impl) table is not
    /// its table for that trait. Read by compile_method_call_virtual.
    pub vtable_trait_redirects: std::collections::BTreeMap<String, Vec<(cranelift_module::DataId, cranelift_module::DataId)>>,
    /// Project-wide trait-qualified vtable redirects supplied by `native_project`
    /// for split-unit builds (`impl Trait2 for S` in another compilation unit).
    pub global_vtable_trait_redirects:
        std::sync::Arc<std::collections::BTreeMap<String, Vec<(String, String)>>>,
    /// Declaration kind per named aggregate (`true` = value `struct`, `false` = `class`).
    pub type_value_kinds: HashMap<String, bool>,
    /// Snapshot of the MIR module's HIR type registry for value-struct field layout packing.
    pub type_registry: crate::hir::TypeRegistry,
    /// Whether this module explicitly tests runtime struct/class type IDs.
    pub module_tests_struct_types: bool,
    /// Worker threads for Cranelift codegen in `compile_all_functions` (0/1 =
    /// serial). MIR->CLIF translation stays on the calling thread (it needs
    /// `&mut module`); each translated `Context` is compiled on a worker and
    /// defined back on the calling thread in submission order, so code layout is
    /// identical to the serial path. Requires `codegen_isa`.
    pub codegen_workers: usize,
    /// True for the in-process JIT backend (`JitCompiler` sets it). Carried
    /// into every `InstrContext`, on the calling thread and on translation
    /// workers, as the lane marker for the JIT's runtime error reports.
    pub jit_runtime_errors: bool,
    pub(super) trusted_closure_runtime: bool,
    pub(super) pinned_float_add: bool,
    pub(super) pinned_float_fold: bool,
    pub(super) trusted_reader_runtime: bool,
    pub(super) trusted_reader_disposal: bool,
    pub(super) trusted_reader_copy: bool,
    pub(super) trusted_reader_free: bool,
    /// The module's ISA, for codegen workers (`module.isa()` borrows the module).
    pub codegen_isa: Option<OwnedTargetIsa>,
    /// Counters for the most recent `compile_all_functions` body loop.
    pub body_loop_stats: BodyLoopStats,
    /// When `Some`, every defined body is appended here (name, final CLIF,
    /// machine code) in define order. Tests use it to compare the serial and
    /// parallel paths byte for byte.
    pub capture_code: Option<Vec<CapturedFunction>>,
    /// Address of the `jit_sandbox::SandboxState` when this backend compiles a
    /// sandboxed module; every function is then marked for sandbox lowering.
    pub sandbox_state_addr: Option<i64>,
}

/// Body-loop counters for the most recent `compile_all_functions`.
#[derive(Debug, Default, Clone)]
pub struct BodyLoopStats {
    /// Nanoseconds the calling thread spent translating MIR to CLIF.
    pub main_translate_ns: u64,
    /// Bodies translated on the calling thread.
    pub main_translated: usize,
    /// Bodies translated on worker threads and accepted.
    pub worker_translated: usize,
    /// Worker translations discarded because a name they read changed after
    /// their snapshot (translated again on the calling thread).
    pub stale: usize,
    /// Declaration snapshots built for the workers.
    pub snapshots: usize,
    /// Nanoseconds the calling thread spent building them.
    pub snapshot_ns: u64,
    /// Nanoseconds the calling thread spent compiling stale bodies itself.
    pub main_codegen_ns: u64,
    /// Worker nanoseconds in translation / codegen (summed over workers).
    pub worker_translate_ns: u64,
    pub worker_codegen_ns: u64,
    /// Nanoseconds the calling thread waited for worker results.
    pub wait_ns: u64,
    /// Wall nanoseconds of the whole body loop.
    pub loop_ns: u64,
}

/// One defined body, recorded when `CodegenBackend::capture_code` is on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedFunction {
    pub name: String,
    pub clif: String,
    pub code: Vec<u8>,
}

fn capture_defined(capture: &mut Option<Vec<CapturedFunction>>, name: &str, ctx: &Context) {
    if let Some(out) = capture.as_mut() {
        out.push(CapturedFunction {
            name: name.to_string(),
            clif: ctx.func.display().to_string(),
            code: ctx.compiled_code().map(|c| c.code_buffer().to_vec()).unwrap_or_default(),
        });
    }
}

/// Verify a translated function once (fail closed) and run Cranelift codegen
/// on it. Needs only the ISA, so `compile_all_functions` runs it on worker
/// threads. `define_function` would reject bad IR too while Cranelift's own
/// verifier is on, but the JIT turns that repeat off (`BackendSettings::verifier`).
fn codegen_translated(
    isa: &dyn cranelift_codegen::isa::TargetIsa,
    ctx: &mut Context,
    name: &str,
) -> BackendResult<u64> {
    if let Err(errors) = cranelift_codegen::verify_function(&ctx.func, isa) {
        eprintln!("[CODEGEN VERIFY] Function '{}' has verifier errors: {}", name, errors);
        return Err(BackendError::ModuleError(format!(
            "Compilation error in '{}': Compilation error: Verifier errors",
            name
        )));
    }
    crate::codegen::shared::compile_aligned(isa, ctx)
        .map_err(|e| BackendError::ModuleError(format!("Compilation error in '{}': {}", name, e)))
}

/// What `compile_function_body` reads besides the module and `func_ids`;
/// none of it changes during the body loop, so workers share it.
struct XlateInputs<'a> {
    runtime_funcs: &'a HashMap<&'static str, cranelift_module::FuncId>,
    global_ids: &'a BTreeMap<String, cranelift_module::DataId>,
    import_map: &'a Arc<HashMap<String, String>>,
    use_map: &'a HashMap<String, String>,
    ambiguous_names: &'a Arc<HashSet<String>>,
    data_exports: &'a Arc<HashSet<String>>,
    vtable_data_ids: &'a BTreeMap<String, cranelift_module::DataId>,
    vtable_type_ids: &'a BTreeMap<crate::hir::TypeId, cranelift_module::DataId>,
    vtable_trait_redirects: &'a std::collections::BTreeMap<String, Vec<(cranelift_module::DataId, cranelift_module::DataId)>>,
    fn_arities: &'a Arc<HashMap<String, usize>>,
    function_return_types: &'a HashMap<String, TypeId>,
    enum_defs: &'a Arc<HashMap<String, Vec<(String, Option<Vec<simple_parser::Type>>)>>>,
    type_value_kinds: &'a HashMap<String, bool>,
    type_registry: &'a crate::hir::TypeRegistry,
    module_tests_struct_types: bool,
    tag_runtime_pool_join_result: bool,
    baremetal: bool,
    fam_arrays: bool,
    jit_runtime_errors: bool,
}

/// Why a translation failed. The caller prints it ([`XlateFailure::report`]):
/// a worker's failed translation is redone on the calling thread, which is
/// the one that reports, in function order.
enum XlateFailure {
    UnknownFunction,
    Body(String),
    Panic(String),
}

impl XlateFailure {
    fn report(&self, name: &str) {
        match self {
            XlateFailure::UnknownFunction => {}
            XlateFailure::Body(e) => eprintln!("[CODEGEN BODY] Function '{}' body compilation failed: {}", name, e),
            XlateFailure::Panic(msg) => eprintln!(
                "[CODEGEN PANIC] Function '{}' panicked during body compilation/finalize: {}",
                name, msg
            ),
        }
    }

    fn into_error(self, name: &str) -> BackendError {
        match self {
            XlateFailure::UnknownFunction => BackendError::UnknownFunction(name.to_string()),
            XlateFailure::Body(e) => BackendError::ModuleError(e),
            XlateFailure::Panic(msg) => {
                BackendError::ModuleError(format!("panic while compiling function '{}': {}", name, msg))
            }
        }
    }
}

/// Translate one MIR function into `cl_func` (no verify, no codegen).
/// `Ok(None)` for an imported function, which has no body. Generic over the
/// module so a translation worker can run it on an `XlateModule` view.
fn translate_body<M: Module>(
    module: &mut M,
    func_ids: &mut FuncIdTable,
    cl_func: &mut cranelift_codegen::ir::Function,
    func: &MirFunction,
    inputs: &XlateInputs<'_>,
    live_ins: Option<HashMap<crate::mir::BlockId, HashSet<crate::mir::VReg>>>,
) -> Result<Option<cranelift_module::FuncId>, XlateFailure> {
    let func_id = *func_ids.get(&func.name).ok_or(XlateFailure::UnknownFunction)?;

    // Skip extern/imported functions (no body expected; provided by runtime/SFFI).
    if super::xlate_view::func_decl_linkage_params(&*module, func_id).0 == cranelift_module::Linkage::Import {
        return Ok(None);
    }

    cl_func.signature = build_mir_signature(func, module.isa().default_call_conv());
    cl_func.name = UserFuncName::user(0, func_id.as_u32());

    // Use the shared function body compilation
    let body_result = catch_unwind(AssertUnwindSafe(|| {
        compile_function_body(
            module,
            cl_func,
            func,
            func_ids,
            inputs.runtime_funcs,
            inputs.global_ids,
            inputs.import_map,
            inputs.use_map,
            inputs.ambiguous_names,
            inputs.data_exports,
            inputs.vtable_data_ids,
            inputs.vtable_type_ids,
            inputs.vtable_trait_redirects,
            inputs.fn_arities,
            inputs.function_return_types,
            inputs.enum_defs,
            inputs.type_value_kinds,
            inputs.type_registry,
            inputs.module_tests_struct_types,
            inputs.tag_runtime_pool_join_result,
            inputs.baremetal,
            inputs.fam_arrays,
            inputs.jit_runtime_errors,
            live_ins,
        )
    }));
    match body_result {
        Ok(Ok(())) => Ok(Some(func_id)),
        Ok(Err(e)) => Err(XlateFailure::Body(e)),
        Err(payload) => {
            let panic_msg = if let Some(msg) = payload.downcast_ref::<&str>() {
                (*msg).to_string()
            } else if let Some(msg) = payload.downcast_ref::<String>() {
                msg.clone()
            } else {
                "unknown panic payload".to_string()
            };
            Err(XlateFailure::Panic(panic_msg))
        }
    }
}

/// A body handed to a translation worker: its position among the bodies, its
/// index in the function list, the snapshot to translate against, and a
/// cleared context to translate into.
struct XlateJob {
    pos: usize,
    idx: usize,
    snapshot: Arc<super::xlate_view::Snapshot>,
    ctx: Context,
}

/// A worker's translation (plus codegen when it translated cleanly).
struct XlateDone {
    worker: usize,
    pos: usize,
    idx: usize,
    epoch: usize,
    ctx: Context,
    translated: Result<Option<cranelift_module::FuncId>, XlateFailure>,
    log: super::xlate_view::XlateLog,
    module_cmds: Vec<super::xlate_view::ModuleCmd>,
    func_id_cmds: Vec<(String, cranelift_module::FuncId, bool)>,
    codegen: Option<std::thread::Result<BackendResult<u64>>>,
    /// Worker time in translation and in codegen.
    translate_ns: u64,
    codegen_ns: u64,
}

/// Translate (and, when clean, compile) one body on a worker thread against
/// `job.snapshot`. Nothing here touches the live module.
fn xlate_worker_run(
    worker: usize,
    isa: &dyn cranelift_codegen::isa::TargetIsa,
    functions: &[MirFunction],
    inputs: &XlateInputs<'_>,
    job: XlateJob,
) -> XlateDone {
    let XlateJob {
        pos,
        idx,
        snapshot,
        mut ctx,
    } = job;
    let func = &functions[idx];
    let start = std::time::Instant::now();
    super::xlate_view::begin();
    let mut module = super::xlate_view::XlateModule::new(isa, &snapshot.decls);
    let mut ids = FuncIdTable::view_of(snapshot.func_ids.clone());
    let translated = translate_body(&mut module, &mut ids, &mut ctx.func, func, inputs, None);
    let module_cmds = std::mem::take(&mut module.cmds);
    drop(module);
    let func_id_cmds = ids.take_view_log();
    drop(ids);
    let log = super::xlate_view::end();
    let translate_ns = start.elapsed().as_nanos() as u64;
    let start = std::time::Instant::now();
    let codegen = match &translated {
        Ok(Some(_)) if log.unsupported.is_none() => Some(catch_unwind(AssertUnwindSafe(|| {
            codegen_translated(isa, &mut ctx, &func.name)
        }))),
        _ => None,
    };
    XlateDone {
        worker,
        pos,
        idx,
        epoch: snapshot.epoch,
        ctx,
        translated,
        log,
        module_cmds,
        func_id_cmds,
        codegen,
        translate_ns,
        codegen_ns: start.elapsed().as_nanos() as u64,
    }
}

/// Define the code `ctx` was compiled to by [`codegen_translated`].
fn define_translated<M: Module>(
    module: &mut M,
    func_id: cranelift_module::FuncId,
    ctx: &Context,
    name: &str,
    alignment: u64,
) -> BackendResult<()> {
    crate::codegen::shared::define_compiled(module, func_id, ctx, alignment)
        .map_err(|e| BackendError::ModuleError(format!("Compilation error in '{}': {}", name, e)))
}

/// Progress and `SIMPLE_DUMP_MIR` output before a function body is compiled.
fn trace_before_compile(idx: usize, total: usize, func: &MirFunction, native_trace: bool, dump_mir_filter: Option<&str>) {
    if native_trace && (idx == 0 || idx % 250 == 0) {
        eprintln!("[rust-jit] compile function {}/{} {}", idx + 1, total, func.name);
    }
    if let Some(filter) = dump_mir_filter {
        if filter == "1" || func.name.contains(filter) {
            eprintln!("[MIR-DUMP] function: {}", func.name);
            dump_function_blocks(func);
        }
    }
}

fn dump_function_blocks(func: &MirFunction) {
    for block in &func.blocks {
        eprintln!("  block {:?} (entry={})", block.id, block.id == func.entry_block);
        for inst in &block.instructions {
            eprintln!("    {:?}", inst);
        }
        eprintln!("    terminator: {:?}", block.terminator);
    }
}

/// Loud, distinctive marker for a function body that failed to compile, so
/// missing-body bugs cannot hide in normal log noise. Includes the func name so
/// methods like "DesktopShell.init" surface immediately (an earlier workaround
/// inlined launcher_init() into DesktopShell.new() because `me init()` silently
/// became a stub via this exact path). A "Copy: source vreg not found" error
/// auto-dumps the failing function's MIR so the cross-block VReg root cause is
/// visible without an extra env var or a seed rebuild.
fn report_codegen_failure(func: &MirFunction, e: &BackendError) {
    let err_str = format!("{:?}", e);
    if err_str.contains("source vreg") {
        eprintln!(
            "[CODEGEN-STUB-FALLBACK] undefined-vreg in '{}': {} \
             — auto-dumping post-inline MIR:",
            func.name, err_str
        );
        dump_function_blocks(func);
    } else if std::env::var_os("SIMPLE_ALLOW_STUB_FALLBACK").is_some() {
        // Escape hatch: allow stub emission but always warn so callers
        // can see which functions were silently replaced.
        eprintln!(
            "[CODEGEN-STUB-FALLBACK] body compilation failed for '{}': {:?} \
             — replacing with empty stub (SIMPLE_ALLOW_STUB_FALLBACK is set).",
            func.name, e
        );
    } else {
        eprintln!("[CODEGEN-STUB-FALLBACK] body compilation failed for '{}': {:?}", func.name, e);
    }
}

/// Fewest functions for which `compile_all_functions` uses codegen workers.
const PARALLEL_CODEGEN_MIN_FUNCTIONS: usize = 64;
/// Fewest workers for which translation moves onto them (`compile_bodies_xlate_parallel`).
const XLATE_PARALLEL_MIN_WORKERS: usize = 6;

/// A translated function handed to a codegen worker: (submission seq, index
/// into the function list, its id, the translated context).
type CodegenJob = (usize, usize, cranelift_module::FuncId, Context);
/// A worker's answer: (worker, seq, index, id, context, codegen result). A
/// worker panic travels back as `Err` and is resumed on the calling thread,
/// exactly where the serial path would have panicked.
type CodegenDone = (
    usize,
    usize,
    usize,
    cranelift_module::FuncId,
    Context,
    std::thread::Result<BackendResult<u64>>,
);

const _: fn() = || {
    fn send<T: Send>() {}
    send::<Context>();
    send::<OwnedTargetIsa>();
};

/// Toggle individual ISA extensions on or off.
/// `None` = use Cranelift default (detect from host CPU or target CPU profile).
///
/// # Notes on flag availability
/// - Tokens `neon`, `sve`, `sve2`, `sse2` are accepted by the parser but are
///   **no-ops** at the Cranelift level: Cranelift's aarch64 backend exposes only
///   `has_lse`, `has_pauth`, and `has_fp16`; it has no NEON/SVE toggles. SSE2
///   is also an unconditional x86_64 baseline with no Cranelift flag. Toggles
///   that actually take effect are the x86 ones from `has_sse3` onward, plus
///   `has_lse`/`has_pauth`/`has_fp16` on aarch64.
/// - Unknown tokens generate a warning to stderr and are silently ignored.
#[derive(Debug, Clone, Default)]
pub struct CpuFeatureConfig {
    pub neon: Option<bool>, // aarch64 — accepted but no-op (no Cranelift flag)
    pub sve: Option<bool>,  // aarch64 — accepted but no-op
    pub sve2: Option<bool>, // aarch64 — accepted but no-op
    pub sse2: Option<bool>, // x86_64  — accepted but no-op (unconditional baseline)
    pub sse3: Option<bool>,
    pub ssse3: Option<bool>,
    pub sse41: Option<bool>,
    pub sse42: Option<bool>,
    pub avx: Option<bool>,
    pub avx2: Option<bool>,
    pub avx512f: Option<bool>,
    pub avx512vl: Option<bool>,
    pub bmi1: Option<bool>,
    pub bmi2: Option<bool>,
    pub fma: Option<bool>,
    pub lzcnt: Option<bool>,
    pub popcnt: Option<bool>,
}

impl CpuFeatureConfig {
    /// Parse from an environment string like `+neon,-sve2,+avx2,-avx512f`
    /// (`+` = enable, `-` = disable, bare name = enable, comma-separated).
    /// Unknown tokens are logged to stderr and silently ignored.
    pub fn from_env_string(s: &str) -> Self {
        let mut out = Self::default();
        for token in s.split(',') {
            let token = token.trim();
            if token.is_empty() {
                continue;
            }
            let (op, name) = match token.chars().next() {
                Some('+') => (Some(true), &token[1..]),
                Some('-') => (Some(false), &token[1..]),
                _ => (Some(true), token), // bare name = enable
            };
            match name {
                "neon" => out.neon = op,
                "sve" => out.sve = op,
                "sve2" => out.sve2 = op,
                "sse2" => out.sse2 = op,
                "sse3" => out.sse3 = op,
                "ssse3" => out.ssse3 = op,
                "sse41" => out.sse41 = op,
                "sse42" => out.sse42 = op,
                "avx" => out.avx = op,
                "avx2" => out.avx2 = op,
                "avx512f" => out.avx512f = op,
                "avx512vl" => out.avx512vl = op,
                "bmi1" => out.bmi1 = op,
                "bmi2" => out.bmi2 = op,
                "fma" => out.fma = op,
                "lzcnt" => out.lzcnt = op,
                "popcnt" => out.popcnt = op,
                _ => eprintln!("simple: unknown cpu feature token '{}' ignored", name),
            }
        }
        out
    }

    /// Read from the `SIMPLE_CPU_FEATURES` environment variable.
    /// Unset or empty string = all defaults.
    pub fn from_env() -> Self {
        match std::env::var("SIMPLE_CPU_FEATURES") {
            Ok(s) if !s.is_empty() => Self::from_env_string(&s),
            _ => Self::default(),
        }
    }
}

/// Apply `CpuFeatureConfig` overrides to a Cranelift ISA builder.
///
/// Called AFTER `apply_cranelift_cpu_policy` so per-level presets (x86-64-v2/v3/v4)
/// are applied first, then env overrides can selectively enable or disable individual
/// features (e.g. `--cpu x86-64-v3` + `SIMPLE_CPU_FEATURES=-avx512f`).
///
/// Flags that the target ISA does not recognise are silently ignored — Cranelift
/// returns an error for unknown flag names, which we swallow here.
fn apply_feature_overrides(isa_builder: &mut dyn cranelift_codegen::settings::Configurable, cfg: &CpuFeatureConfig) {
    let mut set = |key: &str, val: bool| {
        // Ignore errors: unknown flags are silently no-op across ISAs.
        let _ = isa_builder.set(key, if val { "true" } else { "false" });
    };
    // x86_64 flags (no-op on other ISAs):
    if let Some(v) = cfg.sse3 {
        set("has_sse3", v);
    }
    if let Some(v) = cfg.ssse3 {
        set("has_ssse3", v);
    }
    if let Some(v) = cfg.sse41 {
        set("has_sse41", v);
    }
    if let Some(v) = cfg.sse42 {
        set("has_sse42", v);
    }
    if let Some(v) = cfg.avx {
        set("has_avx", v);
    }
    if let Some(v) = cfg.avx2 {
        set("has_avx2", v);
    }
    if let Some(v) = cfg.avx512f {
        set("has_avx512f", v);
    }
    if let Some(v) = cfg.avx512vl {
        set("has_avx512vl", v);
    }
    if let Some(v) = cfg.bmi1 {
        set("has_bmi1", v);
    }
    if let Some(v) = cfg.bmi2 {
        set("has_bmi2", v);
    }
    if let Some(v) = cfg.fma {
        set("has_fma", v);
    }
    if let Some(v) = cfg.lzcnt {
        set("has_lzcnt", v);
    }
    if let Some(v) = cfg.popcnt {
        set("has_popcnt", v);
    }
    // aarch64 flags (no-op on other ISAs — neon/sve have no Cranelift flag):
    // has_lse and has_pauth are the real aarch64 toggles but are not yet in the
    // CpuFeatureConfig token set; neon/sve are parsed but produce no set() call.
}

/// Settings for creating a codegen backend
#[derive(Debug, Clone)]
pub struct BackendSettings {
    pub opt_level: &'static str,
    pub is_pic: bool,
    pub target: Target,
    pub cpu: TargetCpu,
    /// Per-feature override config. Defaults to all-None (use Cranelift defaults).
    /// Populated from `SIMPLE_CPU_FEATURES` env var when calling `aot()`, `jit()`,
    /// or `aot_for_target()`.
    pub cpu_features: CpuFeatureConfig,
    /// Cranelift's own verifier, run inside `define_function` (after each
    /// pass). `compile_function` always verifies the translated IR once and
    /// fails closed, so the JIT turns this repeat off (~0.7 s of the web
    /// catalog's per-run compile).
    pub verifier: bool,
}

impl Default for BackendSettings {
    fn default() -> Self {
        Self {
            opt_level: "speed",
            is_pic: false,
            target: Target::host(),
            cpu: TargetCpu::portable_artifact_default_for_arch(Target::host().arch),
            cpu_features: CpuFeatureConfig::default(),
            verifier: true,
        }
    }
}

impl BackendSettings {
    /// Settings for AOT compilation (host target)
    pub fn aot() -> Self {
        Self {
            opt_level: "speed",
            // Enable PIC for compatibility with PIE executables and shared libraries
            is_pic: true,
            target: Target::host(),
            cpu: TargetCpu::portable_artifact_default_for_arch(Target::host().arch),
            cpu_features: CpuFeatureConfig::from_env(),
            verifier: true,
        }
    }

    /// Settings for AOT compilation with a specific target
    pub fn aot_for_target(target: Target) -> Self {
        Self {
            opt_level: "speed",
            // Enable PIC for hosted targets (PIE executables, shared libraries).
            // Disable PIC for baremetal/freestanding targets — no GOT, no dynamic linker.
            is_pic: !target.is_baremetal() && !is_windows_arm64(target),
            target,
            cpu: TargetCpu::portable_artifact_default_for_arch(target.arch),
            cpu_features: CpuFeatureConfig::from_env(),
            verifier: true,
        }
    }

    /// Settings for JIT compilation (always host target).
    ///
    /// PLT entries (required when `is_pic=true`) are only implemented for x86_64
    /// in cranelift-jit (`vendor/cranelift-jit/src/backend.rs:297`).
    /// On aarch64, riscv64, and other non-x86_64 hosts the PLT write path
    /// asserts and panics, so we disable PIC there.  The AOT path
    /// (`BackendSettings::aot_for_target`) is unaffected — it uses
    /// `ObjectModule`, not `JITModule`, and never touches the PLT writer.
    pub fn jit() -> Self {
        // PLT entries needed by is_pic=true are only implemented for x86_64
        // in cranelift-jit (vendor/cranelift-jit/src/backend.rs:296,
        // "PLT is currently only supported on x86_64").
        //
        // This does NOT make non-x86_64 safe — it picks which assert you get.
        // With is_pic=false the aarch64 call path is a direct BL
        // (Reloc::Aarch64Call), whose 26-bit signed word immediate reaches only
        // +/-128 MB; when the JIT's allocations land further apart than that,
        // vendor/cranelift-jit/src/compiled_blob.rs:90 asserts
        // `(diff >> 26 == -1) || (diff >> 26 == 0)` and the process aborts.
        // Reproduced deterministically 2026-09-06; see
        // doc/08_tracking/bug/jit_aarch64_branch_relocation_out_of_range_abort_2026-09-05.md
        // for the reproducer and the aarch64 PLT stub that would let is_pic be
        // true here.
        let is_pic = cfg!(target_arch = "x86_64");
        Self {
            opt_level: "speed",
            is_pic,
            target: Target::host(),
            cpu: TargetCpu::builtin_default_for_arch(Target::host().arch),
            cpu_features: CpuFeatureConfig::from_env(),
            verifier: false,
        }
    }

    /// Set the target architecture
    pub fn with_target(mut self, target: Target) -> Self {
        self.target = target;
        self
    }

    /// Set the optimization level
    pub fn with_opt_level(mut self, level: &'static str) -> Self {
        self.opt_level = level;
        self
    }

    pub fn with_cpu(mut self, cpu: TargetCpu) -> Self {
        self.cpu = cpu;
        self
    }

    /// Override the CPU feature config (replaces what `from_env()` set).
    pub fn with_cpu_features(mut self, features: CpuFeatureConfig) -> Self {
        self.cpu_features = features;
        self
    }
}

/// Convert TargetArch to target_lexicon::Triple
fn target_arch_to_triple(arch: TargetArch) -> BackendResult<Triple> {
    let triple_str = arch.triple_str();
    triple_str
        .parse()
        .map_err(|e: target_lexicon::ParseError| BackendError::UnsupportedTarget(e.to_string()))
}

/// Cache key for ISA instances: stringified from all discriminating `BackendSettings` fields.
type IsaCacheKey = (
    Target,       // target (Hash+Eq)
    TargetCpu,    // cpu    (Hash+Eq)
    &'static str, // opt_level
    bool,         // is_pic
    String,       // cpu_features — Debug-stringified (no Hash impl)
    bool,         // verifier
);

/// Process-wide ISA cache. ISA construction (especially `cranelift_native::builder_with_options`
/// + CPUID inference) is expensive and the result is immutable within a process.
/// `Arc<dyn TargetIsa>` is `Send + Sync`, so sharing across threads is safe.
static ISA_CACHE: LazyLock<Mutex<HashMap<IsaCacheKey, (Flags, Arc<dyn cranelift_codegen::isa::TargetIsa>)>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// Create ISA and flags from settings, caching by (target, cpu, opt_level, is_pic, cpu_features).
pub fn create_isa_and_flags(
    settings: &BackendSettings,
) -> BackendResult<(Flags, std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>)> {
    let cache_key: IsaCacheKey = (
        settings.target,
        settings.cpu.clone(),
        settings.opt_level,
        settings.is_pic,
        format!("{:?}", settings.cpu_features),
        settings.verifier,
    );

    // Fast path: return cached ISA.
    {
        let guard = ISA_CACHE.lock().unwrap();
        if let Some((flags, isa)) = guard.get(&cache_key) {
            return Ok((flags.clone(), Arc::clone(isa)));
        }
    }

    // Slow path: build ISA, then cache it.
    let mut settings_builder = settings::builder();
    settings_builder
        .set("opt_level", settings.opt_level)
        .map_err(|e| BackendError::Compilation(e.to_string()))?;
    settings_builder
        .set("enable_verifier", if settings.verifier { "true" } else { "false" })
        .map_err(|e| BackendError::Compilation(e.to_string()))?;

    if settings.is_pic {
        settings_builder
            .set("is_pic", "true")
            .map_err(|e| BackendError::Compilation(e.to_string()))?;
    }

    let flags = Flags::new(settings_builder);

    let triple: Triple = if settings.target.is_host() {
        Triple::host()
    } else {
        settings
            .target
            .triple_str()
            .parse()
            .map_err(|e: target_lexicon::ParseError| BackendError::UnsupportedTarget(e.to_string()))?
    };

    let (flags, isa) =
        create_isa_from_settings(triple, flags, &settings.target, &settings.cpu, &settings.cpu_features)?;

    {
        let mut guard = ISA_CACHE.lock().unwrap();
        guard
            .entry(cache_key)
            .or_insert_with(|| (flags.clone(), Arc::clone(&isa)));
    }

    Ok((flags, isa))
}

/// Helper to create ISA from a triple
fn create_isa_from_triple(
    triple: Triple,
    flags: settings::Flags,
) -> Result<(settings::Flags, OwnedTargetIsa), BackendError> {
    let isa = cranelift_codegen::isa::lookup(triple)
        .map_err(|e| BackendError::Compilation(e.to_string()))?
        .finish(flags.clone())
        .map_err(|e| BackendError::Compilation(e.to_string()))?;

    Ok((flags, isa))
}

fn create_isa_from_settings(
    triple: Triple,
    flags: settings::Flags,
    target: &Target,
    cpu: &TargetCpu,
    cpu_features: &CpuFeatureConfig,
) -> Result<(settings::Flags, OwnedTargetIsa), BackendError> {
    if matches!(target.arch, TargetArch::Arm | TargetArch::Riscv32) {
        return Err(BackendError::UnsupportedTarget(format!(
            "Cranelift native builds do not support hosted {} yet; use --backend llvm for this lane",
            target.arch
        )));
    }

    let mut isa_builder = if target.is_host() && matches!(cpu, TargetCpu::Native) {
        cranelift_native::builder_with_options(true).map_err(|e| BackendError::Compilation(e.to_string()))?
    } else {
        cranelift_codegen::isa::lookup(triple).map_err(|e| BackendError::Compilation(e.to_string()))?
    };

    // Apply CPU-level presets first (e.g. x86-64-v3 enables avx2, bmi1, etc.)
    apply_cranelift_cpu_policy(&mut isa_builder, target, cpu)?;
    // Then apply per-feature env overrides so users can selectively enable/disable
    // individual features on top of the preset (e.g. --cpu x86-64-v3 + -avx512f).
    apply_feature_overrides(&mut isa_builder, cpu_features);

    let isa = isa_builder
        .finish(flags.clone())
        .map_err(|e| BackendError::Compilation(e.to_string()))?;

    Ok((flags, isa))
}

fn apply_cranelift_cpu_policy(
    isa_builder: &mut dyn cranelift_codegen::settings::Configurable,
    target: &Target,
    cpu: &TargetCpu,
) -> BackendResult<()> {
    match cpu {
        TargetCpu::Default => Ok(()),
        TargetCpu::Native => {
            if target.is_host() {
                cranelift_native::infer_native_flags(isa_builder).map_err(|e| BackendError::Compilation(e.to_string()))
            } else {
                Err(BackendError::Compilation(format!(
                    "Cranelift backend cannot use --cpu native when targeting {}; native only works for host builds",
                    target
                )))
            }
        }
        TargetCpu::X86_64V1 | TargetCpu::X86_64V2 | TargetCpu::X86_64V3 | TargetCpu::X86_64V4 => {
            if target.arch != TargetArch::X86_64 {
                return Err(BackendError::Compilation(format!(
                    "CPU level {} only applies to x86_64 targets, not {}",
                    cpu, target.arch
                )));
            }
            enable_x86_64_level(isa_builder, cpu)
        }
        TargetCpu::Custom(value) => Err(BackendError::Compilation(format!(
            "Cranelift backend does not accept free-form CPU '{}'; use default, native, or x86-64-v1..v4",
            value
        ))),
    }
}

fn enable_x86_64_level(
    isa_builder: &mut dyn cranelift_codegen::settings::Configurable,
    cpu: &TargetCpu,
) -> BackendResult<()> {
    let enable = |name: &str, builder: &mut dyn cranelift_codegen::settings::Configurable| {
        builder
            .enable(name)
            .map_err(|e| BackendError::Compilation(format!("failed to enable Cranelift feature {name}: {e}")))
    };

    match cpu {
        TargetCpu::X86_64V1 => {}
        TargetCpu::X86_64V2 => {
            for feature in [
                "has_cmpxchg16b",
                "has_sse3",
                "has_ssse3",
                "has_sse41",
                "has_sse42",
                "has_popcnt",
            ] {
                enable(feature, isa_builder)?;
            }
        }
        TargetCpu::X86_64V3 => {
            for feature in [
                "has_cmpxchg16b",
                "has_sse3",
                "has_ssse3",
                "has_sse41",
                "has_sse42",
                "has_popcnt",
                "has_avx",
                "has_avx2",
                "has_fma",
                "has_bmi1",
                "has_bmi2",
                "has_lzcnt",
            ] {
                enable(feature, isa_builder)?;
            }
        }
        TargetCpu::X86_64V4 => {
            enable_x86_64_level(isa_builder, &TargetCpu::X86_64V3)?;
            for feature in [
                "has_avx512f",
                "has_avx512dq",
                "has_avx512vl",
                "has_avx512vbmi",
                "has_avx512bitalg",
            ] {
                enable(feature, isa_builder)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// Create ISA and flags for the host target (backwards compatibility)
pub fn create_host_isa_and_flags(
    opt_level: &str,
    is_pic: bool,
) -> BackendResult<(Flags, std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>)> {
    let mut settings_builder = settings::builder();
    settings_builder
        .set("opt_level", opt_level)
        .map_err(|e| BackendError::Compilation(e.to_string()))?;

    if is_pic {
        settings_builder
            .set("is_pic", "true")
            .map_err(|e| BackendError::Compilation(e.to_string()))?;
    }

    let flags = Flags::new(settings_builder);
    let triple = Triple::host();

    create_isa_from_triple(triple, flags)
}

impl<M: Module> CodegenBackend<M> {
    /// Create a new backend with a pre-configured module (uses host target)
    pub fn with_module(module: M) -> BackendResult<Self> {
        Self::with_module_and_target(module, Target::host())
    }

    /// Create a new backend with a pre-configured module and target
    pub fn with_module_and_target(module: M, target: Target) -> BackendResult<Self> {
        let ctx = module.make_context();

        Ok(Self {
            module,
            ctx,
            func_ids: FuncIdTable::new(),
            runtime_funcs: HashMap::new(),
            global_ids: BTreeMap::new(),
            body_stub: None,
            target,
            module_prefix: None,
            is_entry_module: false,
            import_map: std::sync::Arc::new(std::collections::HashMap::new()),
            ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
            referenced_globals: None,
            use_map: std::collections::HashMap::new(),
            data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
            fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
            function_return_types: std::collections::HashMap::new(),
            enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
            tag_runtime_pool_join_result: false,
            vtable_data_ids: BTreeMap::new(),
            vtable_type_ids: BTreeMap::new(),
            vtable_trait_redirects: BTreeMap::new(),
            global_vtable_trait_redirects: std::sync::Arc::new(BTreeMap::new()),
            type_value_kinds: HashMap::new(),
            type_registry: crate::hir::TypeRegistry::new(),
            module_tests_struct_types: false,
            codegen_workers: 0,
            jit_runtime_errors: false,
            trusted_closure_runtime: false,
            pinned_float_add: false,
            pinned_float_fold: false,
            trusted_reader_runtime: false,
            trusted_reader_disposal: false,
            trusted_reader_copy: false,
            trusted_reader_free: false,
            codegen_isa: None,
            body_loop_stats: BodyLoopStats::default(),
            capture_code: None,
            sandbox_state_addr: None,
        })
    }

    /// Get the target this backend is compiling for
    pub fn target(&self) -> &Target {
        &self.target
    }

    /// Set the module prefix for name mangling.
    pub fn set_module_prefix(&mut self, prefix: String) {
        self.module_prefix = Some(prefix);
    }

    /// Mark this module as the program entry point.
    ///
    /// When `true`, the `main` function is emitted as `spl_main` with
    /// Preemptible linkage so the C runtime entry stub can call it.
    /// When `false`, `main` is prefix-mangled like any other local symbol.
    pub fn set_entry_module(&mut self, v: bool) {
        self.is_entry_module = v;
    }

    /// Set the import map for cross-module function resolution.
    pub fn set_import_map(&mut self, map: std::sync::Arc<std::collections::HashMap<String, String>>) {
        self.import_map = map;
    }

    /// Set the ambiguous names set for symbol resolution.
    pub fn set_ambiguous_names(&mut self, names: std::sync::Arc<std::collections::HashSet<String>>) {
        self.ambiguous_names = names;
    }

    /// Set the per-module use map for resolving imports from `use` statements.
    pub fn set_use_map(&mut self, map: std::collections::HashMap<String, String>) {
        self.use_map = map;
    }

    /// Set the set of mangled names that correspond to cross-module DATA
    /// globals (val/var/const/static), so `declare_globals` does not misroute
    /// them through the function-import fast path.
    pub fn set_data_exports(&mut self, exports: std::sync::Arc<std::collections::HashSet<String>>) {
        self.data_exports = exports;
    }

    pub fn set_fn_arities(&mut self, arities: std::sync::Arc<std::collections::HashMap<String, usize>>) {
        self.fn_arities = arities;
    }

    /// Seed cross-module call results before declaring this module's bodies.
    /// Local declarations remain authoritative in `declare_functions`.
    pub(crate) fn set_function_return_types(&mut self, return_types: std::collections::HashMap<String, TypeId>) {
        self.function_return_types = return_types;
    }

    pub fn set_enum_defs(
        &mut self,
        defs: std::sync::Arc<std::collections::HashMap<String, Vec<(String, Option<Vec<simple_parser::Type>>)>>>,
    ) {
        self.enum_defs = defs;
    }

    pub fn set_tag_runtime_pool_join_result(&mut self, value: bool) {
        self.tag_runtime_pool_join_result = value;
    }

    pub fn set_vtable_trait_redirects(
        &mut self,
        redirects: std::sync::Arc<std::collections::BTreeMap<String, Vec<(String, String)>>>,
    ) {
        self.global_vtable_trait_redirects = redirects;
    }

    /// Mangle a function name with the module prefix (if set).
    ///
    /// - If `name == "main"` **and** this is the entry module, return `"spl_main"`.
    /// - If `name == "main"` **and** this is NOT the entry module, apply the normal
    ///   prefix mangling (e.g. `module_prefix__main`).
    /// - All other names follow the existing prefix logic.
    pub fn mangle_name(&self, name: &str) -> String {
        // Compiler-synthesized freestanding startup functions must retain this
        // prefix so the linker's module-init symbol scan can discover them.
        if name.starts_with("__module_init_") {
            return self.sanitize_symbol(name);
        }
        if name == "main" && self.is_entry_module {
            return "spl_main".to_string();
        }
        let mangled = match &self.module_prefix {
            Some(prefix) => format!("{}__{}", prefix, name),
            None => name.to_string(),
        };
        self.sanitize_symbol(&mangled)
    }

    /// Sanitize a symbol name for consistent cross-module resolution.
    ///
    /// Dots in symbol names cause issues on macOS (Mach-O / Apple ld crashes)
    /// and create definition/reference mismatches when cross-compiling from
    /// macOS to bare-metal targets. Always sanitize to ensure consistency
    /// between function definitions and cross-module references.
    pub fn sanitize_symbol(&self, name: &str) -> String {
        if name.contains('.') {
            name.replace('.', "_dot_")
        } else {
            name.to_string()
        }
    }

    /// Declare external runtime functions for SFFI using shared specifications.
    ///
    /// Only declares functions appropriate for the given target (e.g., ARM-specific
    /// functions are excluded from x86_64 baremetal builds) to avoid spurious
    /// undefined-symbol link errors.
    pub fn declare_runtime_functions(
        module: &mut M,
        target: &Target,
        referenced_names: &HashSet<String>,
        locally_defined_names: &HashSet<String>,
    ) -> BackendResult<HashMap<&'static str, cranelift_module::FuncId>> {
        let mut funcs = HashMap::new();
        let call_conv = module.isa().default_call_conv();

        for spec in runtime_funcs_for_target(target) {
            if locally_defined_names.contains(spec.name) {
                continue;
            }
            if !referenced_names.contains(spec.name) && !runtime_symbol_is_codegen_root(spec.name) {
                continue;
            }
            let sig = spec.build_signature(call_conv);
            let id = module
                .declare_function(spec.name, Linkage::Import, &sig)
                .map_err(|e| BackendError::ModuleError(e.to_string()))?;
            funcs.insert(spec.name, id);
        }

        Ok(funcs)
    }

    fn ensure_runtime_functions_declared(
        &mut self,
        referenced_names: &HashSet<String>,
        locally_defined_names: &HashSet<String>,
    ) -> BackendResult<()> {
        let call_conv = self.module.isa().default_call_conv();

        for spec in runtime_funcs_for_target(&self.target) {
            if self.runtime_funcs.contains_key(spec.name) {
                continue;
            }
            if locally_defined_names.contains(spec.name) {
                continue;
            }
            if self.func_ids.get(spec.name).is_some_and(|&id| {
                self.module.declarations().get_function_decl(id).linkage != Linkage::Import
            }) {
                continue;
            }
            if !referenced_names.contains(spec.name) && !runtime_symbol_is_codegen_root(spec.name) {
                continue;
            }

            let sig = spec.build_signature(call_conv);
            let id = self
                .module
                .declare_function(spec.name, Linkage::Import, &sig)
                .map_err(|e| BackendError::ModuleError(e.to_string()))?;
            self.runtime_funcs.insert(spec.name, id);
        }
        Ok(())
    }

    fn can_omit_runtime_imports(mir: &MirModule, functions: &[MirFunction]) -> bool {
        mir.extern_fn_names.is_empty()
            && mir.globals.is_empty()
            && mir.global_init_values.is_empty()
            && mir.global_init_strings.is_empty()
            && mir.global_init_arrays.is_empty()
            && mir.global_init_functions.is_empty()
            && mir.vtable_impls.is_empty()
            && functions
                .iter()
                .all(|func| func.blocks.iter().all(|block| block.instructions.is_empty()))
    }

    /// Create or return a no-op body stub (fn() -> void) and return its FuncId.
    #[allow(dead_code)] // reason: reachable via SFFI or future entry point; not yet wired
    pub fn ensure_body_stub(&mut self) -> BackendResult<cranelift_module::FuncId> {
        if let Some(id) = self.body_stub {
            return Ok(id);
        }

        let mut ctx = self.module.make_context();
        let func_id =
            create_body_stub(&mut self.module, &mut ctx, "__simple_body_stub").map_err(BackendError::ModuleError)?;

        self.body_stub = Some(func_id);
        Ok(func_id)
    }

    /// Declare all functions from a MIR module.
    ///
    /// When `module_prefix` is set, locally-defined functions are declared under
    /// their mangled name (`prefix__name`) to prevent symbol collisions across
    /// compilation units. The raw name is also inserted into `func_ids` so that
    /// intra-module call resolution by raw name still works.
    pub fn declare_functions(
        &mut self,
        functions: &[MirFunction],
        referenced_names: &HashSet<String>,
    ) -> BackendResult<()> {
        // Runtime IDs are fallback name-resolution entries. Never let a later
        // compilation unit replace an existing local raw-name mapping.
        for (name, id) in &self.runtime_funcs {
            self.func_ids.or_insert((*name).to_string(), *id);
        }

        let _total_mir_functions = functions.len();

        // Then declare non-runtime functions
        for func in functions {
            // Skip functions that are already declared as runtime functions
            // This handles extern functions from Simple code that match runtime functions
            if self.runtime_funcs.contains_key(func.name.as_str()) && func.blocks.is_empty() {
                continue;
            }

            let sig = super::shared::build_mir_signature(func, self.module.isa().default_call_conv());

            // Determine linkage and symbol name.
            //
            // `main` handling depends on is_entry_module:
            //   - Entry module main:     symbol = "spl_main",      linkage = Export
            //   - Non-entry module main: symbol = mangled name,    linkage = Local
            //
            // All other functions with bodies get Export linkage (STB_GLOBAL in ELF)
            // so they override weak crt0 boot-stubs in freestanding builds.
            let has_body = !func.blocks.is_empty();

            let (symbol_name, linkage) = if func.name == "main" && has_body {
                if self.is_entry_module {
                    ("spl_main".to_string(), cranelift_module::Linkage::Export)
                } else {
                    // Export with mangled name so cross-module trampolines can call it
                    (self.mangle_name(&func.name), cranelift_module::Linkage::Export)
                }
            } else if !has_body {
                if !referenced_names.contains(func.name.as_str()) {
                    continue;
                }
                (self.sanitize_symbol(&func.name), cranelift_module::Linkage::Import)
            } else if let Some(export_c) = func.attributes.iter().find_map(|a| a.strip_prefix("export_c_name=")) {
                (self.sanitize_symbol(export_c), cranelift_module::Linkage::Export)
            } else if func.attributes.iter().any(|a| a == "export" || a == "global") {
                (self.sanitize_symbol(&func.name), cranelift_module::Linkage::Export)
            } else {
                // Export (STB_GLOBAL) so symbols override weak crt0 boot-stubs and
                // are visible to the freestanding --defsym linker mechanism.
                // Mangled names prevent cross-module collisions.
                (self.mangle_name(&func.name), cranelift_module::Linkage::Export)
            };

            let func_id = self
                .module
                .declare_function(&symbol_name, linkage, &sig)
                .map_err(|e| BackendError::ModuleError(format!("Failed to declare '{}': {}", symbol_name, e)))?;

            if has_body {
                // A current-module body owns its raw name; this intentionally
                // replaces a preloaded same-named runtime import.
                self.func_ids.insert(func.name.clone(), func_id);
                if symbol_name != func.name {
                    self.func_ids.insert(symbol_name.clone(), func_id);
                }
                self.function_return_types.insert(func.name.clone(), func.return_type);
                self.function_return_types.insert(symbol_name, func.return_type);
            } else {
                // Imports never displace an already-known local body.
                self.func_ids.or_insert(func.name.clone(), func_id);
                if symbol_name != func.name {
                    self.func_ids.or_insert(symbol_name.clone(), func_id);
                }
                self.function_return_types
                    .entry(func.name.clone())
                    .or_insert(func.return_type);
                self.function_return_types
                    .entry(symbol_name)
                    .or_insert(func.return_type);
            }
        }
        Ok(())
    }

    /// Declare all global variables from a MIR module.
    ///
    /// When `module_prefix` is set, globals are mangled to prevent collisions.
    ///
    /// Globals that correspond to extern function declarations (e.g. `rt_getpid`)
    /// are initialized with the function's import address so that `GlobalLoad`
    /// followed by `IndirectCall` resolves correctly at link time.
    pub fn declare_globals(
        &mut self,
        globals: &[(String, TypeId, bool)],
        extern_fn_names: &std::collections::HashSet<String>,
        global_init_values: &std::collections::HashMap<String, i64>,
        local_globals: &std::collections::HashSet<String>,
        runtime_init_globals: &std::collections::HashSet<String>,
    ) -> BackendResult<()> {
        use super::types_util::type_to_cranelift;
        let is_jit_module = std::any::type_name::<M>().contains("JITModule");

        for (name, ty, is_mutable) in globals {
            let trace_global = std::env::var("SIMPLE_TRACE_DECLARE_GLOBALS").is_ok()
                && matches!(
                    name.as_str(),
                    "decl_tag"
                        | "frontend__core__ast__decl_tag"
                        | "module_decl_slots"
                        | "frontend__core__ast__module_decl_slots"
                        | "DECL_FN"
                        | "frontend__core__ast__DECL_FN"
                );
            if trace_global {
                eprintln!(
                    "[declare-globals] start name={} ty={:?} mut={} local={} module_prefix={:?}",
                    name,
                    ty,
                    is_mutable,
                    local_globals.contains(name),
                    self.module_prefix
                );
            }
            // Skip globals that are actually runtime functions (extern functions)
            if self.runtime_funcs.contains_key(name.as_str()) {
                if trace_global {
                    eprintln!("[declare-globals] skip runtime name={}", name);
                }
                continue;
            }

            // If this global is an extern function declaration, create a data slot
            // initialized with the function's import address. This ensures that
            // GlobalLoad + IndirectCall patterns resolve correctly at link time.
            if extern_fn_names.contains(name) {
                if trace_global {
                    eprintln!("[declare-globals] skip extern fn name={}", name);
                }
                // Skip data slot creation for extern functions — the function
                // is already declared via declare_functions and can be called directly.
                // Creating a data slot with define_zeroinit + write_function_addr
                // corrupts Mach-O output (object crate BSS + relocation bug).
                continue;
            }

            // If this global name matches a declared function (local or imported),
            // it is a function reference used as a value (e.g., stored in a struct
            // field or variable). Initialize the BSS slot with the function address
            // so that GlobalLoad + IndirectCall resolves correctly.
            if let Some(&_func_id) = self.func_ids.get(name) {
                if trace_global {
                    eprintln!("[declare-globals] skip func_id name={}", name);
                }
                // Skip data slot creation for function references — calling through
                // a data slot (GlobalLoad + IndirectCall) is not needed when the function
                // can be called directly. Creating data slots with define_zeroinit +
                // write_function_addr corrupts Mach-O output (object crate bug).
                // The function is already in func_ids and can be resolved via compile_call.
                continue;
            }

            // Also skip data slot creation for cross-module function references
            // resolvable via use_map/import_map. Declare them as function imports
            // instead, so GlobalLoad + IndirectCall in MIR compiles to a direct
            // function call at codegen time. Without this, the codegen creates a
            // DATA import that the linker can't match to the FUNCTION symbol in
            // the defining module — leaving the data slot as NULL (0x1) on macOS.
            //
            // IMPORTANT: this fast path must NOT apply to cross-module data
            // globals (`val K: u32 = 1`, `var counter: i32 = 0`, etc.). If a
            // `val`-backed data symbol is declared as a function import here,
            // the GlobalLoad emitter (see codegen/instr/mod.rs) sees the name
            // in `func_ids`, picks the "function reference used as a value"
            // branch, and emits `func_addr` — returning the symbol's ADDRESS
            // instead of loading its VALUE. That's the cross-module `val u32`
            // constant corruption Agent Z1 observed (mod=5940624 instead of 1).
            // Skip this branch when the resolved mangled name is known to be
            // data (tracked in `data_exports`, built at import-map time).
            if !is_jit_module && !local_globals.contains(name) {
                if let Some(resolved) = self
                    .use_map
                    .get(name.as_str())
                    .or_else(|| self.import_map.get(name.as_str()))
                {
                    let sanitized = self.sanitize_symbol(resolved);
                    // If `resolved` (or its sanitized form) refers to a module-level
                    // data export, fall through to the data-import path below so
                    // `GlobalLoad` reads the value from memory instead of treating
                    // the symbol as a function pointer.
                    let looks_like_const_data = !name.is_empty()
                        && name
                            .chars()
                            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
                    let is_data_export = self.data_exports.contains(resolved) || self.data_exports.contains(&sanitized);
                    if !is_data_export && !looks_like_const_data {
                        let call_conv = self.module.isa().default_call_conv();
                        let mut sig = cranelift_codegen::ir::Signature::new(call_conv);
                        sig.params.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                        sig.returns.push(cranelift_codegen::ir::AbiParam::new(types::I64));
                        if let Ok(fid) =
                            self.module
                                .declare_function(&sanitized, cranelift_module::Linkage::Import, &sig)
                        {
                            if trace_global {
                                eprintln!(
                                    "[declare-globals] imported as function name={} resolved={}",
                                    name, sanitized
                                );
                            }
                            self.func_ids.or_insert(name.clone(), fid);
                            continue;
                        }
                    }
                }
            }

            // If a symbol appears in MIR globals and local_globals for this module,
            // it must be emitted here. A use-map entry with the same short name can
            // coexist with local arena state/constants (for example core AST
            // DECL_* and decl_* globals); treating those as imports leaves only weak
            // stubs at link time and corrupts bootstrap state.
            let is_local = is_jit_module || local_globals.contains(name);

            // Linkage strategy for globals in per-module compilation:
            // - Local globals: target-appropriate owner linkage + initialized data
            // - Imported globals: Import linkage, resolve symbol via use_map/import_map
            if !is_local {
                if trace_global {
                    eprintln!("[declare-globals] import data name={}", name);
                }
                // Imported global: resolve the correct mangled name from the defining module
                // via use_map (per-module imports) or import_map (global unique names).
                let use_hit = self.use_map.get(name.as_str());
                let import_hit = self.import_map.get(name.as_str());
                if use_hit.is_none()
                    && import_hit.is_none()
                    && name.starts_with('_')
                    && self.ambiguous_names.contains(name)
                {
                    return Err(BackendError::ModuleError(format!(
                        "ambiguous private global `{name}` must be imported explicitly"
                    )));
                }
                if use_hit.is_none()
                    && import_hit.is_none()
                    && self
                        .referenced_globals
                        .as_ref()
                        .is_some_and(|referenced| !referenced.contains(name.as_str()))
                {
                    if trace_global {
                        eprintln!("[declare-globals] skip unresolved unreferenced import name={}", name);
                    }
                    continue;
                }
                // Level-gated developer probe, DEFAULT OFF. Opt in with
                // SIMPLE_TRACE_DECLARE_GLOBALS=1, the same knob that governs the
                // `[declare-globals]` traces earlier in this function. It used to be
                // gated only on the *absence* of SIMPLE_NO_DEPRECATED_WARNINGS, so it
                // fired on every ordinary user-facing build through an unrelated knob.
                // See doc/08_tracking/bug/declare_globals_fallback_debug_print_ungated_2026-08-21.md
                if use_hit.is_none()
                    && import_hit.is_none()
                    && std::env::var_os("SIMPLE_TRACE_DECLARE_GLOBALS").is_some()
                {
                    eprintln!(
                        "[declare-globals] fallback name={} module_prefix={:?}",
                        name, self.module_prefix
                    );
                }
                let resolved_name = use_hit
                    .or(import_hit)
                    .map(|s| self.sanitize_symbol(s))
                    .unwrap_or_else(|| self.mangle_name(name));
                let data_id = self
                    .module
                    .declare_data(&resolved_name, cranelift_module::Linkage::Import, *is_mutable, false)
                    .map_err(|e| BackendError::ModuleError(e.to_string()))?;

                self.global_ids.insert(name.clone(), data_id);
                if resolved_name != *name {
                    self.global_ids.insert(resolved_name, data_id);
                }
            } else {
                // COFF data definitions need an ordinary external symbol. The
                // object backend's weak definitions do not acquire PE base
                // relocations for their .refptr slots under GNU ld, leaving
                // preferred-image addresses behind when Windows applies ASLR.
                // Imported globals still use Import above, so the defining
                // module remains the single owner of each mangled data slot.
                let linkage = if self.target.os == TargetOS::Windows {
                    cranelift_module::Linkage::Export
                } else {
                    cranelift_module::Linkage::Preemptible
                };
                let local_symbol = self.mangle_name(name);
                let needs_runtime_init = runtime_init_globals.contains(name);
                let writable = *is_mutable || needs_runtime_init;
                if trace_global {
                    eprintln!(
                        "[declare-globals] define data name={} local_symbol={} writable={} runtime_init={}",
                        name, local_symbol, writable, needs_runtime_init
                    );
                }
                let data_id = self
                    .module
                    .declare_data(&local_symbol, linkage, writable, false)
                    .map_err(|e| BackendError::ModuleError(e.to_string()))?;

                let mut data_desc = cranelift_module::DataDescription::new();
                // All globals are stored/loaded as i64 RuntimeValues, so allocate
                // at least 8 bytes regardless of the declared type (BOOL=1, I32=4, etc.)
                // to prevent buffer overflows when GlobalStore writes a full i64.
                let size = std::cmp::max(super::types_util::type_id_size(*ty) as usize, 8);
                if let Some(&raw_init) = global_init_values.get(name) {
                    // Module-global slots hold *raw* values, not tag-boxed RuntimeValues:
                    // a typed BOOL is loaded as a raw i8 (see GlobalLoad in
                    // codegen/instr/mod.rs + types_util::type_id_to_cranelift). The slot of
                    // an `any` or an optional scalar holds a tagged word, which
                    // `module_pass::const_slot_word` has made. A BOOL slot gets raw 0/1
                    // from `module_pass::bool_global_init`, so this untag is a no-op
                    // backstop for any other producer that still hands us a tag-boxed
                    // (TAG_SPECIAL 0b011 | payload<<3) bool. It stays gated on
                    // TypeId::BOOL on purpose: for an untyped slot a tagged `true` (11)
                    // is indistinguishable from the integer initializer `11`, so
                    // value-sniffing here would corrupt integer globals.
                    // See doc/08_tracking/bug/cranelift_unannotated_module_bool_global_tagbox_truthy_2026-07-27.md
                    let init_val = if *ty == TypeId::BOOL && (raw_init & 0b111) == 0b011 {
                        (raw_init >> 3) & 1
                    } else {
                        raw_init
                    };
                    // Initialize with compile-time constant value
                    let bytes = init_val.to_le_bytes();
                    let mut buf = vec![0u8; size];
                    let copy_len = std::cmp::min(bytes.len(), size);
                    buf[..copy_len].copy_from_slice(&bytes[..copy_len]);
                    data_desc.define(buf.into_boxed_slice());
                } else {
                    data_desc.define_zeroinit(size);
                }

                // The slot can hold a pointer: a collector that scans data word by
                // word only sees it on a word boundary. Unset means 1.
                data_desc.set_align(8);
                self.module
                    .define_data(data_id, &data_desc)
                    .map_err(|e| BackendError::ModuleError(e.to_string()))?;

                self.global_ids.insert(name.clone(), data_id);
                if local_symbol != *name {
                    self.global_ids.insert(local_symbol, data_id);
                }
            }
        }
        Ok(())
    }

    /// Compile a single MIR function
    pub fn compile_function(&mut self, func: &MirFunction) -> BackendResult<()> {
        let start = std::time::Instant::now();
        let translated = self.translate_function(func, None);
        self.body_loop_stats.main_translate_ns += start.elapsed().as_nanos() as u64;
        self.body_loop_stats.main_translated += 1;
        let Some(func_id) = translated? else {
            return Ok(());
        };
        let result = codegen_translated(self.module.isa(), &mut self.ctx, &func.name)
            .and_then(|alignment| define_translated(&mut self.module, func_id, &self.ctx, &func.name, alignment));
        if result.is_ok() {
            capture_defined(&mut self.capture_code, &func.name, &self.ctx);
        }
        self.module.clear_context(&mut self.ctx);
        result
    }

    /// `compile_all_functions`' body loop with Cranelift codegen on `workers`
    /// threads. Translation stays here (it needs `&mut module`); each
    /// translated `Context` goes to the least-loaded worker over its own
    /// channel (message passing, no shared queue) and comes back to be defined
    /// in submission order, so the module sees the same define sequence as the
    /// serial loop. Up to 1,024 contexts may be in flight: a window of 16 stalled
    /// translation behind bursts of large functions (190 ms on tab-bar), and the
    /// wide window costs ~50 MB RSS there.
    fn compile_bodies_parallel(
        &mut self,
        functions: &[MirFunction],
        workers: usize,
        dump_mir_filter: Option<&str>,
        native_trace: bool,
        failed: &mut Vec<(usize, BackendError)>,
    ) {
        let isa = self.codegen_isa.clone().expect("parallel codegen needs codegen_isa");
        let names: Vec<&str> = functions.iter().map(|f| f.name.as_str()).collect();
        let names = &names;
        std::thread::scope(|scope| {
            let (done_tx, done_rx) = std::sync::mpsc::channel::<CodegenDone>();
            let mut job_txs = Vec::with_capacity(workers);
            for worker in 0..workers {
                let (job_tx, job_rx) = std::sync::mpsc::channel::<CodegenJob>();
                let done_tx = done_tx.clone();
                let isa = isa.clone();
                scope.spawn(move || {
                    for (seq, idx, func_id, mut ctx) in job_rx {
                        let result = catch_unwind(AssertUnwindSafe(|| codegen_translated(&*isa, &mut ctx, names[idx])));
                        if done_tx.send((worker, seq, idx, func_id, ctx, result)).is_err() {
                            break;
                        }
                    }
                });
                job_txs.push(job_tx);
            }
            drop(done_tx);

            // Liveness is a pure function of the MIR body and was ~150 ms of the
            // serial translation path on tab-bar: compute it one function ahead
            // on its own thread, in loop order. A dropped receiver (the loop
            // unwinding) ends the producer.
            let (live_tx, live_rx) = std::sync::mpsc::sync_channel(256);
            scope.spawn(move || {
                for (idx, func) in functions.iter().enumerate() {
                    if !func.blocks.is_empty() && live_tx.send((idx, func.compute_live_ins())).is_err() {
                        break;
                    }
                }
            });

            let cap = 1024;
            let mut in_flight = vec![0usize; workers];
            let mut pending: BTreeMap<usize, CodegenDone> = BTreeMap::new();
            let mut spare: Vec<Context> = Vec::new();
            let (mut next_seq, mut next_define) = (0usize, 0usize);
            for (idx, func) in functions.iter().enumerate() {
                if func.blocks.is_empty() {
                    continue;
                }
                trace_before_compile(idx, functions.len(), func, native_trace, dump_mir_filter);
                let (live_idx, live_ins) = live_rx.recv().expect("liveness thread exited early");
                debug_assert_eq!(live_idx, idx);
                let start = std::time::Instant::now();
                let translated = self.translate_function(func, Some(live_ins));
                self.body_loop_stats.main_translate_ns += start.elapsed().as_nanos() as u64;
                self.body_loop_stats.main_translated += 1;
                match translated {
                    Ok(None) => {}
                    Ok(Some(func_id)) => {
                        let fresh = spare.pop().unwrap_or_else(|| self.module.make_context());
                        let ctx = std::mem::replace(&mut self.ctx, fresh);
                        let worker = (0..workers).min_by_key(|&w| in_flight[w]).unwrap_or(0);
                        in_flight[worker] += 1;
                        job_txs[worker]
                            .send((next_seq, idx, func_id, ctx))
                            .expect("codegen worker exited early");
                        next_seq += 1;
                    }
                    Err(e) => {
                        failed.push((idx, e));
                        self.module.clear_context(&mut self.ctx);
                    }
                }
                loop {
                    let done = if in_flight.iter().sum::<usize>() >= cap {
                        done_rx.recv().ok()
                    } else {
                        done_rx.try_recv().ok()
                    };
                    let Some(done) = done else { break };
                    in_flight[done.0] -= 1;
                    pending.insert(done.1, done);
                    self.define_in_order(&mut pending, &mut next_define, &mut spare, names, failed);
                }
            }
            drop(job_txs);
            for done in done_rx {
                pending.insert(done.1, done);
                self.define_in_order(&mut pending, &mut next_define, &mut spare, names, failed);
            }
        });
    }

    /// `compile_all_functions`' body loop with MIR->CLIF translation AND
    /// codegen on `workers` threads (`codegen/xlate_view.rs` has the design).
    ///
    /// Each worker translates against an immutable snapshot of the
    /// declarations and `func_ids`, logging what it read and the declarations
    /// it would make. The calling thread takes results in function order. A
    /// result none of whose reads changed after its snapshot is accepted: its
    /// declarations are replayed on the live module in the logged order (so
    /// every id equals the serial loop's), provisional ids in its CLIF are
    /// renamed, and the compiled code is defined. Otherwise the function is
    /// translated again here, against the live state. No locks: snapshots are
    /// shared read-only and results come back over channels.
    fn compile_bodies_xlate_parallel(
        &mut self,
        functions: &[MirFunction],
        workers: usize,
        failed: &mut Vec<(usize, BackendError)>,
    ) {
        use super::xlate_view::{self as xv, Snapshot};
        let env_usize = |name: &str| std::env::var(name).ok().and_then(|v| v.trim().parse::<usize>().ok());
        // Test knob: discard every Nth worker translation as if stale.
        let stale_every = env_usize("SIMPLE_JIT_XLATE_STALE_EVERY").unwrap_or(0);
        let window = env_usize("SIMPLE_JIT_XLATE_WINDOW")
            .filter(|&w| w > 0)
            .unwrap_or((workers * 4).clamp(16, 48));
        let snapshot_every = env_usize("SIMPLE_JIT_XLATE_SNAPSHOT_EVERY").filter(|&n| n > 0).unwrap_or(512);
        let isa = self.codegen_isa.clone().expect("parallel translation needs codegen_isa");
        let isa_ref: &dyn cranelift_codegen::isa::TargetIsa = &*isa;
        let bodies: Vec<usize> = functions
            .iter()
            .enumerate()
            .filter(|(_, f)| !f.blocks.is_empty())
            .map(|(i, _)| i)
            .collect();
        let CodegenBackend {
            module,
            func_ids,
            runtime_funcs,
            global_ids,
            import_map,
            use_map,
            ambiguous_names,
            data_exports,
            vtable_data_ids,
            vtable_type_ids,
            vtable_trait_redirects,
            fn_arities,
            function_return_types,
            enum_defs,
            type_value_kinds,
            type_registry,
            module_tests_struct_types,
            tag_runtime_pool_join_result,
            target,
            jit_runtime_errors,
            body_loop_stats: stats,
            capture_code,
            ..
        } = self;
        let inputs = XlateInputs {
            runtime_funcs,
            global_ids,
            import_map,
            use_map,
            ambiguous_names,
            data_exports,
            vtable_data_ids,
            vtable_type_ids,
            vtable_trait_redirects,
            fn_arities,
            function_return_types,
            enum_defs,
            type_value_kinds,
            type_registry,
            module_tests_struct_types: *module_tests_struct_types,
            tag_runtime_pool_join_result: *tag_runtime_pool_join_result,
            baremetal: target.is_baremetal(),
            fam_arrays: target.uses_fam_array_abi(),
            jit_runtime_errors: *jit_runtime_errors,
        };
        let inputs = &inputs;
        std::thread::scope(|scope| {
            let (done_tx, done_rx) = std::sync::mpsc::channel::<XlateDone>();
            let mut job_txs = Vec::with_capacity(workers);
            for worker in 0..workers {
                let (job_tx, job_rx) = std::sync::mpsc::channel::<XlateJob>();
                let done_tx = done_tx.clone();
                scope.spawn(move || {
                    for job in job_rx {
                        if done_tx.send(xlate_worker_run(worker, isa_ref, functions, inputs, job)).is_err() {
                            break;
                        }
                    }
                    crate::mem_trace::release_thread_heap();
                });
                job_txs.push(job_tx);
            }
            drop(done_tx);

            let take_snapshot = |module: &M, func_ids: &FuncIdTable, epoch: usize, stats: &mut BodyLoopStats| {
                let start = std::time::Instant::now();
                let snapshot = Arc::new(Snapshot::capture(module.declarations(), func_ids, epoch));
                stats.snapshots += 1;
                stats.snapshot_ns += start.elapsed().as_nanos() as u64;
                snapshot
            };
            let mut snapshot = take_snapshot(module, func_ids, 0, stats);
            // Read hash -> last body position whose replay changed it.
            let mut touched: HashMap<u64, usize> = HashMap::new();
            // SIMPLE_JIT_XLATE_DEBUG=1: say why each worker result was discarded.
            let debug = std::env::var_os("SIMPLE_JIT_XLATE_DEBUG").is_some();
            let mut debug_names: HashMap<u64, String> = HashMap::new();
            let mut touched_since_snapshot = false;
            // Results translated against a snapshot older than this are void.
            let mut barrier = 0usize;
            let mut in_flight = vec![0usize; workers];
            let mut pending: BTreeMap<usize, XlateDone> = BTreeMap::new();
            let mut spare: Vec<Context> = Vec::new();
            let (mut next_dispatch, mut next_define) = (0usize, 0usize);
            while next_define < bodies.len() {
                while next_dispatch < bodies.len() && in_flight.iter().sum::<usize>() < window {
                    let ctx = spare.pop().unwrap_or_else(|| module.make_context());
                    let worker = (0..workers).min_by_key(|&w| in_flight[w]).unwrap_or(0);
                    in_flight[worker] += 1;
                    job_txs[worker]
                        .send(XlateJob {
                            pos: next_dispatch,
                            idx: bodies[next_dispatch],
                            snapshot: snapshot.clone(),
                            ctx,
                        })
                        .expect("translation worker exited early");
                    next_dispatch += 1;
                }
                let wait_start = std::time::Instant::now();
                let done = done_rx.recv().expect("translation worker exited early");
                stats.wait_ns += wait_start.elapsed().as_nanos() as u64;
                stats.worker_translate_ns += done.translate_ns;
                stats.worker_codegen_ns += done.codegen_ns;
                in_flight[done.worker] -= 1;
                pending.insert(done.pos, done);
                while let Some(done) = pending.remove(&next_define) {
                    let pos = next_define;
                    next_define += 1;
                    let XlateDone {
                        idx,
                        epoch,
                        mut ctx,
                        translated,
                        log,
                        module_cmds,
                        func_id_cmds,
                        codegen,
                        ..
                    } = done;
                    let func = &functions[idx];
                    let forced_stale = stale_every > 0 && pos % stale_every == stale_every - 1;
                    let fresh = log.unsupported.is_none()
                        && translated.is_ok()
                        && epoch >= barrier
                        && !forced_stale
                        && log.reads.iter().all(|h| touched.get(h).map_or(true, |&p| p < epoch))
                        && xv::replay_applies_cleanly(&*module, &module_cmds);
                    if debug && !fresh && translated.is_ok() {
                        let why: Vec<&str> = log
                            .reads
                            .iter()
                            .filter(|h| touched.get(*h).is_some_and(|&p| p >= epoch))
                            .filter_map(|h| debug_names.get(h).map(String::as_str))
                            .take(4)
                            .collect();
                        eprintln!(
                            "[xlate-stale] {} epoch={} pos={} unsupported={:?} reads={:?} applies_cleanly={}",
                            func.name,
                            epoch,
                            pos,
                            log.unsupported,
                            why,
                            xv::replay_applies_cleanly(&*module, &module_cmds)
                        );
                    }
                    let mut hits: Vec<u64> = Vec::new();
                    if fresh {
                        stats.worker_translated += 1;
                        let ids = xv::replay(&mut *module, module_cmds, |h, name| {
                            if debug {
                                debug_names.insert(h, name.to_string());
                            }
                            hits.push(h)
                        });
                        xv::replay_func_ids(func_ids, func_id_cmds, &ids, |h, name| {
                            if debug {
                                debug_names.insert(h, name.to_string());
                            }
                            hits.push(h)
                        });
                        if let Ok(Some(func_id)) = translated {
                            xv::remap_provisional(&mut ctx.func, &ids);
                            let result = match codegen.expect("a clean translation is compiled on the worker") {
                                Ok(result) => result,
                                Err(panic) => std::panic::resume_unwind(panic),
                            };
                            let result = result
                                .and_then(|alignment| define_translated(&mut *module, func_id, &ctx, &func.name, alignment));
                            match result {
                                Ok(()) => capture_defined(capture_code, &func.name, &ctx),
                                Err(e) => failed.push((idx, e)),
                            }
                        }
                    } else {
                        if translated.is_ok() {
                            stats.stale += 1;
                        }
                        module.clear_context(&mut ctx);
                        let start = std::time::Instant::now();
                        // Translate here through a view over the live state, so
                        // the declarations it makes are tracked like a worker's.
                        let live = Arc::new(std::mem::take(&mut *func_ids));
                        xv::begin();
                        let (translated, module_cmds, func_id_cmds) = {
                            let mut view = xv::XlateModule::new(isa_ref, module.declarations());
                            let mut ids = FuncIdTable::view_of(live.clone());
                            let t = translate_body(&mut view, &mut ids, &mut ctx.func, func, inputs, None);
                            (t, std::mem::take(&mut view.cmds), ids.take_view_log())
                        };
                        let log = xv::end();
                        *func_ids = Arc::try_unwrap(live).expect("translation view released its base");
                        let translated = if log.unsupported.is_some() || translated.is_err() {
                            // The view cannot express this translation, or it
                            // failed (a view-only artifact must not become a
                            // reported failure): run it on the live state, which
                            // is exactly the serial loop. Its changes are
                            // untracked, so every outstanding worker result is void.
                            module.clear_context(&mut ctx);
                            barrier = pos + 1;
                            touched_since_snapshot = true;
                            translate_body(&mut *module, &mut *func_ids, &mut ctx.func, func, inputs, None)
                        } else {
                            let ids = xv::replay(&mut *module, module_cmds, |h, name| {
                            if debug {
                                debug_names.insert(h, name.to_string());
                            }
                            hits.push(h)
                        });
                            xv::replay_func_ids(func_ids, func_id_cmds, &ids, |h, name| {
                            if debug {
                                debug_names.insert(h, name.to_string());
                            }
                            hits.push(h)
                        });
                            if let Ok(Some(_)) = &translated {
                                xv::remap_provisional(&mut ctx.func, &ids);
                            }
                            translated
                        };
                        stats.main_translate_ns += start.elapsed().as_nanos() as u64;
                        stats.main_translated += 1;
                        match translated {
                            Ok(None) => {}
                            Ok(Some(func_id)) => {
                                let codegen_start = std::time::Instant::now();
                                let result = codegen_translated(isa_ref, &mut ctx, &func.name);
                                stats.main_codegen_ns += codegen_start.elapsed().as_nanos() as u64;
                                let result = result.and_then(|alignment| {
                                    define_translated(&mut *module, func_id, &ctx, &func.name, alignment)
                                });
                                match result {
                                    Ok(()) => capture_defined(capture_code, &func.name, &ctx),
                                    Err(e) => failed.push((idx, e)),
                                }
                            }
                            Err(failure) => {
                                failure.report(&func.name);
                                failed.push((idx, failure.into_error(&func.name)));
                            }
                        }
                    }
                    if !hits.is_empty() {
                        touched_since_snapshot = true;
                        for h in hits {
                            touched.insert(h, pos);
                        }
                    }
                    module.clear_context(&mut ctx);
                    // Cranelift Context::clear retains high-water Vec capacities
                    // (egraphs, regalloc2, DFG). Keeping 128 contexts or reusing
                    // contexts inflated by giant functions pinned multi-GB RSS
                    // across compile_all; drop oversized contexts and cap spare.
                    let func_insts: usize = func.blocks.iter().map(|b| b.instructions.len()).sum();
                    if func_insts <= 1024 && spare.len() < workers * 2 {
                        spare.push(ctx);
                    }
                    if touched_since_snapshot && (barrier > snapshot.epoch || next_define - snapshot.epoch >= snapshot_every)
                    {
                        snapshot = take_snapshot(module, func_ids, next_define, stats);
                        touched_since_snapshot = false;
                    }
                }
            }
            drop(job_txs);
        });
    }

    /// Define every finished context whose turn has come (submission order).
    fn define_in_order(
        &mut self,
        pending: &mut BTreeMap<usize, CodegenDone>,
        next_define: &mut usize,
        spare: &mut Vec<Context>,
        names: &[&str],
        failed: &mut Vec<(usize, BackendError)>,
    ) {
        while let Some((_, _, idx, func_id, mut ctx, result)) = pending.remove(next_define) {
            *next_define += 1;
            let result = match result {
                Ok(result) => result,
                Err(panic) => std::panic::resume_unwind(panic),
            };
            let result =
                result.and_then(|alignment| define_translated(&mut self.module, func_id, &ctx, names[idx], alignment));
            match result {
                Ok(()) => capture_defined(&mut self.capture_code, names[idx], &ctx),
                Err(e) => failed.push((idx, e)),
            }
            self.module.clear_context(&mut ctx);
            spare.push(ctx);
        }
    }

    /// Translate one MIR function to Cranelift IR in `self.ctx` (no verify, no
    /// codegen). `Ok(None)` for an imported function, which has no body.
    fn translate_function(
        &mut self,
        func: &MirFunction,
        live_ins: Option<HashMap<crate::mir::BlockId, HashSet<crate::mir::VReg>>>,
    ) -> BackendResult<Option<cranelift_module::FuncId>> {
        let inputs = XlateInputs {
            runtime_funcs: &self.runtime_funcs,
            global_ids: &self.global_ids,
            import_map: &self.import_map,
            use_map: &self.use_map,
            ambiguous_names: &self.ambiguous_names,
            data_exports: &self.data_exports,
            vtable_data_ids: &self.vtable_data_ids,
            vtable_type_ids: &self.vtable_type_ids,
            vtable_trait_redirects: &self.vtable_trait_redirects,
            fn_arities: &self.fn_arities,
            function_return_types: &self.function_return_types,
            enum_defs: &self.enum_defs,
            type_value_kinds: &self.type_value_kinds,
            type_registry: &self.type_registry,
            module_tests_struct_types: self.module_tests_struct_types,
            tag_runtime_pool_join_result: self.tag_runtime_pool_join_result,
            baremetal: self.target.is_baremetal(),
            fam_arrays: self.target.uses_fam_array_abi(),
            jit_runtime_errors: self.jit_runtime_errors,
        };
        let func_id = match translate_body(
            &mut self.module,
            &mut self.func_ids,
            &mut self.ctx.func,
            func,
            &inputs,
            live_ins,
        ) {
            Ok(Some(func_id)) => func_id,
            Ok(None) => return Ok(None),
            Err(failure) => {
                failure.report(&func.name);
                return Err(failure.into_error(&func.name));
            }
        };

        // SIMPLE_DUMP_CLIF=<function name> prints that function's Cranelift IR
        // (the codegen-level twin of SIMPLE_DUMP_MIR).
        if std::env::var("SIMPLE_DUMP_CLIF").is_ok_and(|want| want == func.name) {
            eprintln!("[CLIF-DUMP] function: {}\n{}", func.name, self.ctx.func.display());
        }

        if std::env::var("SIMPLE_DUMP_STACK_SLOTS").is_ok() {
            let slot_count = self.ctx.func.sized_stack_slots.len();
            let dynamic_slot_count = self.ctx.func.dynamic_stack_slots.len();
            let slot_bytes: u32 = self.ctx.func.sized_stack_slots.values().map(|ss| ss.size).sum();
            if slot_count > 0 || dynamic_slot_count > 0 {
                eprintln!(
                    "[STACK-SLOTS] {}: sized={} bytes={} dynamic={}",
                    func.name, slot_count, slot_bytes, dynamic_slot_count
                );
                for (slot, data) in self.ctx.func.sized_stack_slots.iter() {
                    eprintln!(
                        "[STACK-SLOTS]   {:?}: kind={:?} size={} align_shift={}",
                        slot, data.kind, data.size, data.align_shift
                    );
                }
            } else {
                eprintln!("[STACK-SLOTS] {}: sized=0 bytes=0 dynamic=0", func.name);
            }
        }

        Ok(Some(func_id))
    }

    /// Emit one static vtable data object per `impl Trait for Struct` entry.
    ///
    /// Each data object is named `__vtable__StructName__for__TraitName` and contains
    /// one 8-byte pointer per vtable slot (in slot index order). The pointer at slot i
    /// is a relocation to the implementing function for that method.
    ///
    /// After this call, `self.vtable_data_ids` maps struct_name → DataId so that
    /// `compile_struct_init` can write the vtable_ptr at offset 0.
    fn emit_vtable_data_objects(
        &mut self,
        vtable_impls: &[(crate::hir::TypeId, String, String, Vec<Option<String>>, bool)],
        selfless_slots: &std::collections::HashSet<String>,
    ) -> BackendResult<()> {
        self.vtable_trait_redirects.clear();
        let mut sym_to_data_id: HashMap<String, cranelift_module::DataId> = HashMap::new();
        let mut per_trait_tables: Vec<(String, String, cranelift_module::DataId)> = Vec::new();
        for (struct_type_id, struct_name, vtable_sym, method_fns, export_symbol) in vtable_impls {
            // `method_fns` is INDEXED BY CANONICAL TRAIT VTABLE SLOT (index i ==
            // slot i, see MirModule::vtable_impls doc comment) — NOT compacted to
            // only the methods this impl overrides. `n` is therefore
            // `highest_implemented_slot + 1`, matching exactly what dispatch call
            // sites compute their `slot_offset` against. Do not shrink this back
            // to a filtered/compacted count — that reintroduces an out-of-bounds
            // read for any later-slot method (bug
            // simpleos_native_build_entry_closure_codegen_defects C8, 2026-07-17).
            // Every trait implementation changes the concrete object ABI by
            // adding the vtable header, even an empty marker trait or an impl
            // with no callable slots. Emit one zero slot in that case so
            // StructInit and FieldGet/FieldSet cannot disagree about whether
            // the header exists.
            let n = method_fns.len().max(1);

            // Only native-project qualification makes this symbol globally
            // unique and requests external relocation visibility. JIT and
            // other single-module paths retain local linkage.
            let linkage = if *export_symbol {
                Linkage::Export
            } else {
                Linkage::Local
            };
            let data_id = self
                .module
                .declare_data(vtable_sym, linkage, false, false)
                .map_err(|e| BackendError::ModuleError(e.to_string()))?;

            let mut data_desc = cranelift_module::DataDescription::new();
            data_desc.define(vec![0u8; n * 8].into_boxed_slice());
            data_desc.set_align(8);

            // For each method slot, write a relocation pointing to the implementing
            // function — skipping slots this impl doesn't override (left zero).
            for (slot, fn_name_opt) in method_fns.iter().enumerate() {
                let Some(fn_name) = fn_name_opt else {
                    // Not overridden by this impl (e.g. an unoverridden default
                    // trait method) — leave this slot zero. A call site that
                    // actually dispatches through this slot for THIS struct
                    // would be a separate, pre-existing "no impl for this
                    // method" bug; it is not this out-of-bounds defect.
                    continue;
                };
                // Look up the func_id — try both mangled and unmangled names.
                // A selfless body is reached through its `$vt` thunk, which
                // accepts-and-drops the receiver the virtual call passes.
                let thunk_name = super::closure_boxed_entry::vtable_selfless_entry_name(fn_name);
                let func_id_opt = selfless_slots
                    .contains(fn_name)
                    .then(|| self.func_ids.get(&thunk_name).copied())
                    .flatten()
                    .or_else(|| self.func_ids.get(fn_name).copied())
                    .or_else(|| {
                        // Try with _dot_ mangling (StructName_dot_methodName)
                        let mangled = fn_name.replace('.', "_dot_");
                        self.func_ids.get(&mangled).copied()
                    })
                    .or_else(|| {
                        // Native-build prefixes local symbols with their module path. Vtable
                        // metadata is type-qualified but not module-qualified, so resolve a
                        // unique module-qualified suffix before falling back to a zero slot.
                        let mangled = fn_name.replace('.', "_dot_");
                        let suffix = format!("__{}", mangled);
                        let mut matches = self
                            .func_ids
                            .iter()
                            .filter(|(name, _)| name.ends_with(&suffix))
                            .map(|(_, id)| *id);
                        let first = matches.next();
                        if matches.next().is_none() {
                            first
                        } else {
                            None
                        }
                    });

                if let Some(func_id) = func_id_opt {
                    let func_ref = self.module.declare_func_in_data(func_id, &mut data_desc);
                    data_desc.write_function_addr((slot * 8) as u32, func_ref);
                }
                // If func_id not found (cross-module impl), slot stays zero — runtime will fault.
            }

            self.module
                .define_data(data_id, &data_desc)
                .map_err(|e| BackendError::ModuleError(e.to_string()))?;

            // Record struct_name → DataId and struct_type_id → DataId for compile_struct_init.
            //
            // A concrete struct that implements MULTIPLE traits (e.g. both
            // `RenderBackend` and `Engine2DExtended`) produces one entry here
            // PER (struct, trait) pair, but `compile_struct_init` can only
            // stamp ONE vtable pointer into a given instance. Whichever entry
            // is inserted LAST used to win unconditionally — for the SimpleOS
            // GPU backend structs that meant the `Engine2DExtended` vtable
            // (never used for dynamic dispatch anywhere in the program —
            // always invoked via direct static calls) silently clobbered the
            // `RenderBackend` vtable (the one actually read through
            // `Engine2D.backend: RenderBackend` generic/virtual dispatch),
            // and --gc-sections then stripped the now-unreferenced
            // `RenderBackend` vtable data object entirely. Keep the FIRST
            // registration instead: traits are visited in source/impl
            // declaration order, and every affected backend module declares
            // `impl RenderBackend` before `impl Engine2DExtended`, so
            // first-wins deterministically preserves the vtable that is
            // actually dispatched through. See bug
            // simpleos_native_build_field_defaults_and_boxed_trait_dispatch_2026-07-16
            // Symptom B.
            self.vtable_data_ids.entry(struct_name.clone()).or_insert(data_id);
            self.vtable_type_ids.entry(*struct_type_id).or_insert(data_id);
            sym_to_data_id.insert(vtable_sym.clone(), data_id);
            if let Some((_, trait_name)) = vtable_sym.rsplit_once("__for__") {
                per_trait_tables.push((struct_name.clone(), trait_name.to_string(), data_id));
            }
        }
        // The header keeps the FIRST impl's table (above). A call through any
        // other trait the struct implements must index THAT trait's table, so
        // record header -> table per trait; compile_method_call_virtual swaps
        // the loaded header for the right table. Bug
        // seed_jit_second_trait_dispatches_through_first_vtable_2026-12-01.
        for (struct_name, trait_name, table) in per_trait_tables {
            let Some(&header) = self.vtable_data_ids.get(&struct_name) else { continue };
            if header != table {
                let entry = self.vtable_trait_redirects.entry(trait_name).or_default();
                if !entry.contains(&(header, table)) {
                    entry.push((header, table));
                }
            }
        }
        // Merge cross-unit redirects for per-unit native builds where a struct's
        // trait impls are split across compilation units (todo #591).
        for (trait_name, pairs) in self.global_vtable_trait_redirects.as_ref() {
            for (header_sym, trait_sym) in pairs {
                let header_id = if let Some(&id) = sym_to_data_id.get(header_sym) {
                    id
                } else {
                    let id = self
                        .module
                        .declare_data(header_sym, Linkage::Import, false, false)
                        .map_err(|e| BackendError::ModuleError(e.to_string()))?;
                    sym_to_data_id.insert(header_sym.clone(), id);
                    id
                };
                let trait_id = if let Some(&id) = sym_to_data_id.get(trait_sym) {
                    id
                } else {
                    let id = self
                        .module
                        .declare_data(trait_sym, Linkage::Import, false, false)
                        .map_err(|e| BackendError::ModuleError(e.to_string()))?;
                    sym_to_data_id.insert(trait_sym.clone(), id);
                    id
                };
                if header_id != trait_id {
                    let entry = self.vtable_trait_redirects.entry(trait_name.clone()).or_default();
                    if !entry.contains(&(header_id, trait_id)) {
                        entry.push((header_id, trait_id));
                    }
                }
            }
        }
        Ok(())
    }

    /// Drop symbol/declaration/IR scratch tables once codegen and finalization
    /// have published executable addresses, keeping `self.module` intact.
    pub fn release_compile_tables(&mut self) {
        self.module.clear_context(&mut self.ctx);
        self.ctx = Context::new();
        self.func_ids = FuncIdTable::default();
        self.runtime_funcs.clear();
        self.global_ids.clear();
        self.import_map = Arc::new(HashMap::new());
        self.ambiguous_names = Arc::new(HashSet::new());
        self.referenced_globals = None;
        self.use_map.clear();
        self.data_exports = Arc::new(HashSet::new());
        self.fn_arities = Arc::new(HashMap::new());
        self.function_return_types.clear();
        self.enum_defs = Arc::new(HashMap::new());
        self.vtable_data_ids.clear();
        self.vtable_type_ids.clear();
        self.vtable_trait_redirects.clear();
        self.global_vtable_trait_redirects = Arc::new(BTreeMap::new());
        self.codegen_isa = None;
        self.capture_code = None;
    }

    /// Consume the backend and return the inner Cranelift module (e.g. so
    /// `JITModule::free_memory` can reclaim finalized segments).
    pub fn into_module(mut self) -> M {
        self.release_compile_tables();
        self.module
    }

    /// Compile all functions from a MIR module (with outlining expansion)
    pub fn compile_all_functions(&mut self, mir: &MirModule) -> BackendResult<Vec<MirFunction>> {
        self.compile_all_functions_inner(mir, None, None, None)
    }

    /// Consume `mir.functions` during outlining expansion so the duplicate
    /// pre-expansion MIR function pool is freed before inlining and codegen.
    pub fn compile_all_functions_consuming(&mut self, mir: &mut MirModule) -> BackendResult<Vec<MirFunction>> {
        let source_names: HashSet<String> = mir.functions.iter().map(|source| source.name.clone()).collect();
        let fn_value_targets = super::closure_boxed_entry::collect_fn_value_targets(mir);
        let input_len = mir.functions.len();
        let raw_functions = std::mem::take(&mut mir.functions);
        self.compile_all_functions_inner(
            mir,
            Some((input_len, raw_functions)),
            Some(source_names),
            Some(fn_value_targets),
        )
    }

    fn compile_all_functions_inner(
        &mut self,
        mir: &MirModule,
        consumed_functions: Option<(usize, Vec<MirFunction>)>,
        precomputed_source_names: Option<HashSet<String>>,
        precomputed_fn_value_targets: Option<super::closure_boxed_entry::FnValueTargets>,
    ) -> BackendResult<Vec<MirFunction>> {
        let native_trace = std::env::var("SIMPLE_NATIVE_BUILD_RUST_TRACE").ok().as_deref() == Some("1");
        let input_len = consumed_functions
            .as_ref()
            .map_or(mir.functions.len(), |(len, _)| *len);
        if native_trace {
            eprintln!("[rust-jit] compile_all expand start input_functions={input_len}");
        }
        // Expand with outlined functions for body_block users
        let functions = match consumed_functions {
            Some((_, raw)) => expand_with_outlined_consuming(raw),
            None => expand_with_outlined(mir),
        };
        if native_trace {
            eprintln!(
                "[rust-jit] compile_all dedupe start expanded_functions={}",
                functions.len()
            );
        }

        // Check for duplicate function names and deduplicate
        let mut unique_functions: Vec<MirFunction> = Vec::new();
        let mut unique_function_indexes: HashMap<String, usize> = HashMap::new();
        for func in functions {
            if let Some(&index) = unique_function_indexes.get(&func.name) {
                let existing = &mut unique_functions[index];
                if existing.blocks.is_empty() && !func.blocks.is_empty() {
                    *existing = func;
                }
            } else {
                unique_function_indexes.insert(func.name.clone(), unique_functions.len());
                unique_functions.push(func);
            }
        }
        if native_trace {
            eprintln!(
                "[rust-jit] compile_all inline start unique_functions={}",
                unique_functions.len()
            );
        }
        let functions = inline_small_pure_functions(mir, unique_functions);
        if native_trace {
            eprintln!("[rust-jit] compile_all cold_outline start functions={}", functions.len());
        }
        // Outline call-heavy conditional arms that return early, so the
        // Cranelift frame their calls would force is set up only when the
        // arm is actually taken (Cranelift has no shrink-wrapping; see
        // doc/08_tracking/bug/seed_jit_never_taken_branch_calls_cost_frame_on_every_entry_2026-11-27.md).
        // Runs after inlining so helper bodies are never re-inlined, and
        // before referenced_call_names so helper callees are declared.
        let mut functions =
            super::cold_outline::outline_cold_branch_calls(functions, &self.function_return_types);
        if let Some(ref targets) = precomputed_fn_value_targets {
            super::closure_boxed_entry::record_named_fn_value_facts_with(targets, &mut functions);
        } else {
            super::closure_boxed_entry::record_named_fn_value_facts(mir, &mut functions);
        }
        // Mark after inlining and outlining, so generated helper bodies are
        // sandboxed too.
        if let Some(state_addr) = self.sandbox_state_addr {
            super::jit_sandbox::mark_functions_sandboxed(&mut functions, state_addr);
            for func in &functions {
                self.function_return_types
                    .entry(func.name.clone())
                    .or_insert(func.return_type);
            }
        }
        if native_trace {
            eprintln!("[rust-jit] compile_all references start functions={}", functions.len());
        }
        let mut referenced_names = referenced_call_names(&functions);
        self.type_value_kinds = mir.type_value_kinds.clone();
        self.type_registry = mir.type_registry.clone();
        let has_interp_call = functions.iter().any(|f| {
            f.blocks
                .iter()
                .any(|b| b.instructions.iter().any(|i| matches!(i, MirInst::InterpCall { .. })))
        });
        self.module_tests_struct_types = has_interp_call
            || referenced_names.contains("rt_struct_check_type")
            || referenced_names.contains("rt_struct_type_id");
        fn deep_fields_have_unnamed(fields: &[crate::mir::AggregateFieldCopy]) -> bool {
            fields
                .iter()
                .any(|f| f.type_name.is_none() || deep_fields_have_unnamed(&f.nested))
        }
        let mut has_value_struct_op = mir.type_value_kinds.values().any(|&v| v)
            || mir.global_init_structs.values().any(|s| {
                s.struct_name
                    .as_deref()
                    .is_some_and(|n| crate::codegen::shared::is_value_struct_name(&mir.type_value_kinds, n))
            });
        let mut has_unnamed_aggregate_copy = false;
        for f in &functions {
            for b in &f.blocks {
                for inst in &b.instructions {
                    match inst {
                        MirInst::StructInit {
                            struct_name: Some(name),
                            ..
                        } if crate::codegen::shared::is_value_struct_name(&mir.type_value_kinds, name) => {
                            has_value_struct_op = true;
                        }
                        MirInst::AggregateCopy {
                            type_name,
                            deep_fields,
                            ..
                        } => {
                            has_value_struct_op = true;
                            if type_name.is_none() || deep_fields_have_unnamed(deep_fields) {
                                has_unnamed_aggregate_copy = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if !self.target.is_baremetal() {
            if has_value_struct_op
                || ((std::any::type_name::<M>().contains("JITModule") || has_interp_call)
                    && (!mir.type_value_kinds.is_empty()
                        || mir
                            .type_registry
                            .iter()
                            .any(|(_, t)| matches!(t, crate::hir::HirType::Struct { .. }))))
            {
                referenced_names.insert("rt_struct_alloc_typed".to_string());
            }
            if has_unnamed_aggregate_copy {
                referenced_names.insert("rt_struct_type_id".to_string());
            }
        }
        if module_init_trace_enabled() {
            // The generated trace runs from __module_init rather than a MIR
            // body, so its stderr provider must be declared explicitly.
            referenced_names.insert("rt_eprintln_str".to_string());
        }
        let locally_defined_names: HashSet<String> = functions
            .iter()
            .filter(|func| !func.blocks.is_empty())
            .map(|func| func.name.clone())
            .collect();
        super::closure_abi::check_definitions(&self.runtime_funcs, &locally_defined_names)?;
        self.pinned_float_add = self.pinned_float_add && crate::linker::NativeCapsule::FLOAT_ADD_FAMILY.iter().all(|&name|
            !locally_defined_names.contains(name) && !self.use_map.contains_key(name)
                && !self.import_map.contains_key(name));
        use crate::linker::NativeCapsule;
        self.pinned_float_fold = self.pinned_float_fold && self.pinned_float_add
            && !mir.extern_fn_names.contains(NativeCapsule::FOLD_QUERY)
            && NativeCapsule::FLOAT_FOLD_FAMILY.iter().all(|&name| !locally_defined_names.contains(name)
                && !self.use_map.contains_key(name) && !self.import_map.contains_key(name));
        if self.pinned_float_fold {
            referenced_names.extend(NativeCapsule::FLOAT_FOLD_FAMILY.iter().map(|&name| name.to_string()));
            let mut signature = self.module.make_signature();
            signature.params.extend([AbiParam::new(types::I64); 2]);
            signature.returns.push(AbiParam::new(types::I8));
            let query = self.module.declare_function(NativeCapsule::FOLD_QUERY, Linkage::Import, &signature)
                .map_err(|error| BackendError::ModuleError(error.to_string()))?;
            self.runtime_funcs.insert(NativeCapsule::FOLD_QUERY, query);
        }
        if self.pinned_float_add {
            referenced_names.extend(crate::linker::NativeCapsule::FLOAT_ADD_FAMILY.iter().map(|&s| s.to_string()));
        }
        if self.pinned_float_add || !Self::can_omit_runtime_imports(mir, &functions) || module_init_trace_enabled() {
            if native_trace {
                eprintln!(
                    "[rust-jit] compile_all runtime declarations start referenced={}",
                    referenced_names.len()
                );
            }
            self.ensure_runtime_functions_declared(&referenced_names, &locally_defined_names)?;
        }

        // First pass: declare functions, then globals.
        // Functions must be declared first so that declare_globals can detect
        // globals that correspond to function references and initialize their
        // BSS slots with the function address (instead of zero).
        if native_trace {
            eprintln!("[rust-jit] compile_all declare functions start");
        }
        self.declare_functions(&functions, &referenced_names)?;
        if native_trace {
            eprintln!(
                "[rust-jit] compile_all declare globals start globals={}",
                mir.globals.len()
            );
        }
        let mut runtime_init_globals = HashSet::new();
        runtime_init_globals.extend(mir.global_init_strings.keys().cloned());
        runtime_init_globals.extend(mir.global_init_arrays.keys().cloned());
        runtime_init_globals.extend(mir.global_init_functions.keys().cloned());
        runtime_init_globals.extend(mir.global_init_structs.keys().cloned());
        runtime_init_globals.extend(mir.dynamic_init_globals.iter().cloned());
        self.referenced_globals = Some(referenced_global_names(&functions));
        self.declare_globals(
            &mir.globals,
            &mir.extern_fn_names,
            &mir.global_init_values,
            &mir.local_globals,
            &runtime_init_globals,
        )?;
        if native_trace {
            eprintln!("[rust-jit] compile_all vtables start impls={}", mir.vtable_impls.len());
        }

        // Vtable pass: emit one static data object per impl Trait for Struct.
        // Each data object is N * 8 bytes (one pointer per vtable slot).
        // The pointer at slot i is the address of the i-th method function.
        // The struct_name entry in vtable_data_ids is used by compile_struct_init
        // to write vtable_ptr at offset 0.
        let slot_fn_names: std::collections::HashSet<String> = mir
            .vtable_impls
            .iter()
            .flat_map(|(_, _, _, fns, _)| fns.iter().flatten().cloned())
            .collect();
        let selfless_slots = self.emit_vtable_selfless_entries(&functions, &slot_fn_names)?;
        self.emit_vtable_data_objects(&mir.vtable_impls, &selfless_slots)?;
        if std::any::type_name::<M>().contains("JITModule") {
            self.register_jit_value_struct_layouts(mir);
        }

        // Boxed entry thunks for the runtime-facing closure convention. Must
        // run after `declare_functions` (every outlined lambda must already be
        // in `func_ids`) and before any body that references one.
        // See codegen/closure_boxed_entry.rs.
        let factories = if self.trusted_closure_runtime && !crate::runtime_profile::is_profiling_active()
            && std::env::var_os("SIMPLE_ALLOW_STUB_FALLBACK").is_none()
        {
            super::fresh_closure_factory::candidates_with_source_names(
                &functions,
                &self.func_ids,
                mir,
                precomputed_source_names.as_ref(),
            )
        } else {
            Vec::new()
        };
        self.emit_boxed_closure_entries(&functions)?;
        if let Some(ref targets) = precomputed_fn_value_targets {
            self.emit_boxed_fn_value_entries_with(targets, mir, &functions)?;
        } else {
            self.emit_boxed_fn_value_entries(mir, &functions)?;
        }
        if !factories.is_empty()
            && super::fresh_closure_factory::imports_are_canonical(&self.module, &self.func_ids, &self.runtime_funcs)
        {
            let readers = self.trusted_reader_runtime && super::fresh_closure_factory::reader_imports_are_canonical(
                &self.module, &self.func_ids, &self.runtime_funcs,
            );
            let disposal = readers && self.trusted_reader_disposal && super::fresh_closure_factory::disposal_imports_are_canonical(
                &self.module, &self.func_ids, &self.runtime_funcs,
            );
            let copy_canonical = readers && self.trusted_reader_copy && super::fresh_closure_factory::copy_imports_are_canonical(
                &self.module, &self.func_ids, &self.runtime_funcs,
            );
            let free_canonical = readers && self.trusted_reader_free && super::fresh_closure_factory::free_imports_are_canonical(
                &self.module, &self.func_ids, &self.runtime_funcs,
            );
            super::fresh_closure_factory::record_calls(
                &mut functions,
                &self.func_ids,
                factories,
                readers,
                disposal,
                copy_canonical,
                free_canonical,
            );
        }
        if native_trace {
            eprintln!("[rust-jit] compile_all function bodies start");
        }

        // Second pass: compile function bodies
        // Track functions that fail compilation so we can create stubs
        //
        // SIMPLE_DUMP_MIR=<filter>: dump post-inline MIR for functions whose
        // name contains <filter> (or all functions when filter is "1").
        let dump_mir_filter: Option<String> = std::env::var("SIMPLE_DUMP_MIR").ok();
        let mut failed: Vec<(usize, BackendError)> = Vec::new();
        self.body_loop_stats = BodyLoopStats::default();
        let loop_start = std::time::Instant::now();
        // Small modules stay serial: spawning workers costs more than it saves.
        let workers = if self.codegen_isa.is_some() { self.codegen_workers } else { 0 };
        if workers > 1 && functions.len() >= PARALLEL_CODEGEN_MIN_FUNCTIONS {
            // Per-function traces and dumps print from the translation; keep
            // them on the calling thread, in order.
            let debug_output = native_trace
                || dump_mir_filter.is_some()
                || std::env::var_os("SIMPLE_DUMP_CLIF").is_some()
                || std::env::var_os("SIMPLE_DUMP_STACK_SLOTS").is_some();
            // Below 6 workers, translating on workers loses to translating on
            // the calling thread (tab-bar 1x: 4 workers 3.29 s vs 3.09 s; 6 at
            // par), so it keeps the serial-translate loop.
            if debug_output || workers < XLATE_PARALLEL_MIN_WORKERS {
                self.compile_bodies_parallel(&functions, workers, dump_mir_filter.as_deref(), native_trace, &mut failed);
            } else {
                self.compile_bodies_xlate_parallel(&functions, workers, &mut failed);
            }
        } else {
            for (idx, func) in functions.iter().enumerate() {
                if func.blocks.is_empty() {
                    continue;
                }
                trace_before_compile(idx, functions.len(), func, native_trace, dump_mir_filter.as_deref());
                let fn_compile_start = if native_trace { Some(std::time::Instant::now()) } else { None };
                let compiled = self.compile_function(func);
                if let Some(start) = fn_compile_start {
                    let elapsed = start.elapsed();
                    if elapsed.as_millis() >= 500 {
                        let insts: usize = func.blocks.iter().map(|b| b.instructions.len()).sum();
                        eprintln!(
                            "[rust-jit] slow function {} took {} ms (blocks={} insts={})",
                            func.name,
                            elapsed.as_millis(),
                            func.blocks.len(),
                            insts
                        );
                    }
                }
                if let Err(e) = compiled {
                    failed.push((idx, e));
                    // IMPORTANT: Clear context to prevent state from leaking to next function
                    self.module.clear_context(&mut self.ctx);
                }
            }
        }
        self.body_loop_stats.loop_ns = loop_start.elapsed().as_nanos() as u64;
        // Parallel codegen finishes out of order; report in function order.
        failed.sort_by_key(|(idx, _)| *idx);
        let mut failed_functions: Vec<&MirFunction> = Vec::new();
        let mut failure_causes: Vec<String> = Vec::new();
        for (idx, e) in failed {
            let func = &functions[idx];
            report_codegen_failure(func, &e);
            failure_causes.push(format!("{}: {}", func.name, e));
            failed_functions.push(func);
        }
        if native_trace {
            eprintln!("[rust-jit] compile functions done failed={}", failed_functions.len());
        }

        // Default: hard-fail when any function body failed to compile.
        // Unresolved rt_* symbols and other compile errors must not silently
        // produce an empty stub that exits 0 — that is the B4 silent-miscompile bug.
        //
        // Escape hatch: set SIMPLE_ALLOW_STUB_FALLBACK (presence, any value) to
        // restore the old stub-emission path. A warning is printed per stubbed
        // function regardless (see the match arm above).
        if !failed_functions.is_empty() && std::env::var_os("SIMPLE_ALLOW_STUB_FALLBACK").is_none() {
            let names = &failure_causes;
            return Err(BackendError::ModuleError(format!(
                "codegen: {} function body/bodies failed to compile: [{}]; \
                 set SIMPLE_ALLOW_STUB_FALLBACK to emit empty stubs instead (unsafe — binary will silently misbehave)",
                names.len(),
                names.join(", ")
            )));
        }

        // Create stubs for failed functions
        for func in failed_functions {
            // In bootstrap mode we let unresolved symbols be handled by C shims/auto-stubs.
            if std::env::var("SIMPLE_BOOTSTRAP").is_ok() {
                continue;
            }
            if let Some(&func_id) = self.func_ids.get(&func.name) {
                // If this function is declared as an import (extern), skip stub creation;
                // the symbol is expected to be provided by the runtime/SFFI.
                let decl = self.module.declarations().get_function_decl(func_id);
                if decl.linkage == cranelift_module::Linkage::Import {
                    continue;
                }
                // Create a stub with the correct signature
                let sig = build_mir_signature(func, self.module.isa().default_call_conv());
                self.ctx.func.signature = sig.clone();
                self.ctx.func.name = UserFuncName::user(0, func_id.as_u32());

                let mut func_ctx = cranelift_frontend::FunctionBuilderContext::new();
                let mut builder = cranelift_frontend::FunctionBuilder::new(&mut self.ctx.func, &mut func_ctx);
                let entry_block = builder.create_block();
                builder.append_block_params_for_function_params(entry_block);
                builder.switch_to_block(entry_block);
                builder.seal_block(entry_block);

                // Return appropriate zero/default value based on signature return type
                if sig.returns.is_empty() {
                    builder.ins().return_(&[]);
                } else {
                    // Create zero values for each return type
                    let return_vals: Vec<_> = sig
                        .returns
                        .iter()
                        .map(|abi_param| {
                            let ty = abi_param.value_type;
                            if ty.is_int() {
                                builder.ins().iconst(ty, 0)
                            } else if ty.is_float() {
                                if ty == types::F32 {
                                    builder.ins().f32const(0.0)
                                } else {
                                    builder.ins().f64const(0.0)
                                }
                            } else {
                                // Default to i64 for pointer types
                                builder.ins().iconst(types::I64, 0)
                            }
                        })
                        .collect();
                    builder.ins().return_(&return_vals);
                }
                builder.finalize();

                // Try to define the stub
                if let Err(e) = crate::codegen::shared::define_function_aligned(&mut self.module, func_id, &mut self.ctx) {
                    eprintln!("[ERROR] Failed to create stub for '{}': {}", func.name, e);
                }
                self.module.clear_context(&mut self.ctx);
            }
        }

        // Generate module initialization function for heap-backed global constants.
        // This allocates runtime strings/arrays and stores their handles in globals.
        //
        // A per-module `__module_init_<module>_dynamic` (or legacy
        // `__module_init_dynamic`) function is synthesized by
        // hir/lower/module_lowering/module_pass.rs for globals
        // whose initializer needs genuine runtime evaluation (a function call,
        // or an expression referencing another global) rather than one of the
        // const-foldable shapes below. It is compiled through the ordinary
        // per-function codegen path above (no special-casing needed for its
        // body); the only wiring generate_module_init does is call it, so it
        // runs automatically wherever __module_init already does (JIT's
        // run_module_init_once, and the native binary's startup code).
        let dynamic_init_func_ids = find_dynamic_init_func_ids(&self.func_ids, &mir.name);
        if !mir.global_init_strings.is_empty()
            || !mir.global_init_arrays.is_empty()
            || !mir.global_init_functions.is_empty()
            || !mir.global_init_structs.is_empty()
            || !dynamic_init_func_ids.is_empty()
        {
            let init_function_facts = global_init_function_facts(mir, &functions);
            self.generate_module_init(
                &mir.global_init_strings,
                &mir.global_init_arrays,
                &mir.global_init_functions,
                &init_function_facts,
                &mir.global_init_structs,
                &dynamic_init_func_ids,
                &mir.extern_fn_names,
            )?;
        }

        Ok(functions)
    }

    fn register_jit_value_struct_layouts(&self, mir: &MirModule) {
        use simple_runtime::value::{
            register_class_display_layout, register_value_struct_layout, ValueStructFieldKind,
            ValueStructFieldLayout, ValueStructLayout,
        };
        fn classify_field_kind(registry: &crate::hir::TypeRegistry, ty: TypeId) -> ValueStructFieldKind {
            match ty {
                TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 => ValueStructFieldKind::I64,
                TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 => ValueStructFieldKind::U64,
                TypeId::F64 => ValueStructFieldKind::F64,
                TypeId::F32 => ValueStructFieldKind::F32,
                TypeId::BOOL => ValueStructFieldKind::Bool,
                TypeId::CHAR => ValueStructFieldKind::Char,
                _ => match registry.get(ty) {
                    Some(crate::hir::HirType::Int { signedness, .. }) if signedness.is_signed() => {
                        ValueStructFieldKind::I64
                    }
                    Some(crate::hir::HirType::Int { .. }) => ValueStructFieldKind::U64,
                    Some(crate::hir::HirType::Float { bits: 32 }) => ValueStructFieldKind::F32,
                    Some(crate::hir::HirType::Float { .. }) => ValueStructFieldKind::F64,
                    Some(crate::hir::HirType::Bool) => ValueStructFieldKind::Bool,
                    Some(crate::hir::HirType::Char) => ValueStructFieldKind::Char,
                    Some(crate::hir::HirType::UnitType { repr, .. }) => classify_field_kind(registry, *repr),
                    Some(crate::hir::HirType::Enum { name, .. })
                        if name == "Option" || name.starts_with("Option<") =>
                    {
                        ValueStructFieldKind::OptionalTagged
                    }
                    _ if registry.optional_inner(ty).is_some() => ValueStructFieldKind::OptionalTagged,
                    _ => ValueStructFieldKind::Tagged,
                },
            }
        }
        for (_, hir_ty) in mir.type_registry.iter() {
            let crate::hir::HirType::Struct {
                name,
                fields,
                is_generic_template,
                ..
            } = hir_ty
            else {
                continue;
            };
            if *is_generic_template {
                continue;
            }
            let type_id = crate::codegen::shared::struct_runtime_type_id(name);
            let vtable_shift = if self.vtable_data_ids.contains_key(name) {
                8u32
            } else {
                0u32
            };
            let field_layouts = fields
                .iter()
                .enumerate()
                .map(|(index, (fname, fty))| ValueStructFieldLayout {
                    name: fname.clone(),
                    byte_offset: vtable_shift + (index as u32) * 8,
                    kind: classify_field_kind(&mir.type_registry, *fty),
                })
                .collect();
            let display_name = crate::interpreter::flatten_owner_source_name(name).to_string();
            let layout = ValueStructLayout {
                display_name,
                fields: field_layouts,
            };
            if crate::codegen::shared::is_value_struct_name(&mir.type_value_kinds, name) {
                register_value_struct_layout(type_id, layout);
            } else {
                register_class_display_layout(type_id, layout);
            }
        }
    }

    /// Generate a `__module_init` function that initializes heap-backed globals.
    ///
    /// For each string constant (e.g., `val NL = "\n"`), this function:
    /// 1. Creates static byte data in .rodata
    /// 2. Calls `rt_string_new(ptr, len)` to create a RuntimeValue
    /// 3. Stores the result to the global variable
    ///
    /// The function is registered via `.init_array` so it runs before `main()`.
    fn generate_module_init(
        &mut self,
        init_strings: &std::collections::HashMap<String, String>,
        init_arrays: &std::collections::HashMap<String, crate::hir::HirGlobalArrayInit>,
        init_functions: &std::collections::HashMap<String, String>,
        init_function_facts: &std::collections::HashMap<String, i64>,
        init_structs: &std::collections::HashMap<String, crate::hir::HirGlobalStructInit>,
        dynamic_init_func_ids: &[cranelift_module::FuncId],
        extern_fn_names: &std::collections::HashSet<String>,
    ) -> BackendResult<()> {
        use cranelift_codegen::ir::{types, MemFlags, UserFuncName};

        /// Emit a compact runtime fill loop `for i in 0..count { push(array, 0) }`
        /// instead of `count` unrolled push calls. Used for all-zero array
        /// initializers ([0; N]), where N unrolled stores previously produced
        /// megabytes of dead .text (e.g. fd_table's seven [T; 65536] arrays).
        /// Semantics are identical: the array handle is still created and filled
        /// to length N; only the code size drops from O(N) to O(1).
        ///
        /// When `thread_push_result` is set (FAM freestanding push ABI), the
        /// push's return — the possibly realloc-moved header — is carried
        /// around the loop as a second block parameter and returned as the
        /// final array handle; otherwise the created handle is returned
        /// unchanged (hosted bool-return, stable-header push ABI).
        fn emit_zero_fill_push_loop(
            builder: &mut cranelift_frontend::FunctionBuilder,
            push_ref: cranelift_codegen::ir::FuncRef,
            array: cranelift_codegen::ir::Value,
            count: i64,
            thread_push_result: bool,
        ) -> cranelift_codegen::ir::Value {
            use cranelift_codegen::ir::condcodes::IntCC;
            use cranelift_codegen::ir::{types, InstBuilder};
            let header = builder.create_block();
            builder.append_block_param(header, types::I64);
            if thread_push_result {
                builder.append_block_param(header, types::I64);
            }
            let body = builder.create_block();
            let exit = builder.create_block();
            if thread_push_result {
                builder.append_block_param(exit, types::I64);
            }
            let start = builder.ins().iconst(types::I64, 0);
            if thread_push_result {
                builder.ins().jump(header, &[start, array]);
            } else {
                builder.ins().jump(header, &[start]);
            }
            builder.switch_to_block(header);
            let idx = builder.block_params(header)[0];
            let cond = builder.ins().icmp_imm(IntCC::SignedLessThan, idx, count);
            if thread_push_result {
                let current = builder.block_params(header)[1];
                builder.ins().brif(cond, body, &[], exit, &[current]);
            } else {
                builder.ins().brif(cond, body, &[], exit, &[]);
            }
            builder.switch_to_block(body);
            builder.seal_block(body);
            let zero_elem = builder.ins().iconst(types::I64, 0);
            let push_target = if thread_push_result {
                builder.block_params(header)[1]
            } else {
                array
            };
            let call = builder.ins().call(push_ref, &[push_target, zero_elem]);
            let next = builder.ins().iadd_imm(idx, 1);
            if thread_push_result {
                let grown = builder.inst_results(call)[0];
                builder.ins().jump(header, &[next, grown]);
            } else {
                builder.ins().jump(header, &[next]);
            }
            builder.seal_block(header);
            builder.switch_to_block(exit);
            builder.seal_block(exit);
            if thread_push_result {
                builder.block_params(exit)[0]
            } else {
                array
            }
        }

        let init_name = module_init_symbol(self.module_prefix.as_deref());
        let module_init_trace_id = if module_init_trace_enabled() {
            Some(
                self.func_ids
                    .get("rt_eprintln_str")
                    .copied()
                    .or_else(|| self.runtime_funcs.get("rt_eprintln_str").copied())
                    .ok_or_else(|| {
                        BackendError::ModuleError("rt_eprintln_str not declared for module-init trace".into())
                    })?,
            )
        } else {
            None
        };

        // Declare the init function: fn() -> void
        let call_conv = self.module.isa().default_call_conv();
        let sig = cranelift_codegen::ir::Signature::new(call_conv);
        // COFF WeakExternal definitions can resolve to the generated
        // /ALTERNATENAME empty fallback instead of this initializer, leaving
        // heap-backed globals as null. A module has exactly one init owner,
        // so export its definition strongly on Windows (as for global data).
        let linkage = if self.target.os == TargetOS::Windows {
            cranelift_module::Linkage::Export
        } else {
            cranelift_module::Linkage::Preemptible
        };
        let func_id = self
            .module
            .declare_function(&init_name, linkage, &sig)
            .map_err(|e| BackendError::ModuleError(format!("declare __module_init: {e}")))?;
        self.func_ids.insert(init_name.clone(), func_id);

        let resolve_init_helper = |name: &str| -> BackendResult<cranelift_module::FuncId> {
            self.func_ids
                .get(name)
                .copied()
                .or_else(|| self.runtime_funcs.get(name).copied())
                .ok_or_else(|| BackendError::ModuleError(format!("{name} not declared")))
        };

        let needs_string_new = !init_strings.is_empty()
            || init_arrays.values().any(|init| init.string_values.is_some())
            || init_structs.values().any(|init| {
                init.fields
                    .iter()
                    .any(|f| matches!(f, crate::hir::HirGlobalFieldInit::Str(_)))
            });
        let string_new_id = if !needs_string_new {
            None
        } else {
            Some(resolve_init_helper("rt_string_new")?)
        };
        let structs_need_array = init_structs.values().any(|init| {
            init.fields
                .iter()
                .any(|f| matches!(f, crate::hir::HirGlobalFieldInit::EmptyArray))
        });
        let array_new_id = if init_arrays.is_empty() && !structs_need_array {
            None
        } else {
            Some(resolve_init_helper("rt_array_new")?)
        };
        let array_push_id = if init_arrays.is_empty() {
            None
        } else {
            Some(resolve_init_helper("rt_array_push")?)
        };
        let byte_array_new_id = if init_arrays.values().any(|init| init.element_type == TypeId::U8) {
            Some(resolve_init_helper("rt_byte_array_new")?)
        } else {
            None
        };
        let byte_push_id = if init_arrays.values().any(|init| init.element_type == TypeId::U8) {
            Some(resolve_init_helper("rt_typed_bytes_u8_push")?)
        } else {
            None
        };
        let bool_value_id = if init_arrays.values().any(|init| init.element_type == TypeId::BOOL) {
            Some(resolve_init_helper("rt_value_bool")?)
        } else {
            None
        };
        // Both function-valued globals and struct-literal globals allocate
        // ordinary heap storage.  Keep them on the same `rt_alloc` ABI as
        // MirInst::StructInit: `rt_struct_alloc` maintains the optional
        // receiver-validation registry and is not a constructor primitive.
        // Module init stores the same raw aggregate representation used by
        // ordinary struct initialization.
        // Note: runtime-provider modules such as `simple_core/core_memory.spl`
        // define `rt_alloc` locally, so `ensure_runtime_functions_declared`
        // keeps it in `func_ids` rather than `runtime_funcs`. Resolving via
        // `resolve_init_helper` handles both locally-defined and imported
        // runtime helpers (matching `instr/helpers.rs::resolve_runtime_func`).
        let alloc_id = if init_functions.is_empty() && init_structs.is_empty() {
            None
        } else {
            Some(resolve_init_helper("rt_alloc")?)
        };

        // Build the function body
        self.ctx.func.signature = sig;
        self.ctx.func.name = UserFuncName::user(0, func_id.as_u32());

        let mut func_ctx = cranelift_frontend::FunctionBuilderContext::new();
        let mut builder = cranelift_frontend::FunctionBuilder::new(&mut self.ctx.func, &mut func_ctx);
        let entry_block = builder.create_block();
        builder.switch_to_block(entry_block);
        builder.seal_block(entry_block);
        let mut module_init_trace_index = 0usize;
        macro_rules! trace_module_init {
            ($label:expr) => {
                if let Some(trace_id) = module_init_trace_id {
                    emit_module_init_trace(
                        &mut self.module,
                        &mut builder,
                        trace_id,
                        module_init_trace_index,
                        &$label,
                    )?;
                    module_init_trace_index += 1;
                }
            };
        }

        // Sort by name for deterministic output
        let mut sorted_strings: Vec<_> = init_strings.iter().collect();
        sorted_strings.sort_by_key(|(name, _)| (*name).clone());

        for (global_name, string_val) in &sorted_strings {
            trace_module_init!(format!("string:{global_name}"));
            // 1. Create static byte data for the string
            let bytes = string_val.as_bytes();
            let data_name = format!(".Linit_str_{:016x}", {
                let mut h: u64 = 0xcbf29ce484222325;
                for &b in global_name.as_bytes() {
                    h ^= b as u64;
                    h = h.wrapping_mul(0x100000001b3);
                }
                for &b in bytes {
                    h ^= b as u64;
                    h = h.wrapping_mul(0x100000001b3);
                }
                h
            });
            let data_id = self
                .module
                .declare_data(&data_name, cranelift_module::Linkage::Local, false, false)
                .map_err(|e| BackendError::ModuleError(format!("declare string data: {e}")))?;
            {
                let mut data_desc = cranelift_module::DataDescription::new();
                data_desc.define(bytes.to_vec().into_boxed_slice());
                let _ = self.module.define_data(data_id, &data_desc);
            }

            // 2. Load string bytes pointer and length
            let data_ref = self.module.declare_data_in_func(data_id, builder.func);
            let str_ptr = builder.ins().global_value(types::I64, data_ref);
            let str_len = builder.ins().iconst(types::I64, bytes.len() as i64);

            // 3. Call rt_string_new(ptr, len) -> RuntimeValue
            let string_new_ref = self.module.declare_func_in_func(string_new_id.unwrap(), builder.func);
            let call_inst = builder.ins().call(string_new_ref, &[str_ptr, str_len]);
            let string_rv = builder.inst_results(call_inst)[0];

            // 4. Store to global variable
            if let Some(&gid) = self.global_ids.get(global_name.as_str()) {
                let global_ref = self.module.declare_data_in_func(gid, builder.func);
                let global_addr = builder.ins().global_value(types::I64, global_ref);
                builder.ins().store(MemFlags::new(), string_rv, global_addr, 0);
            } else {
                // Global might not be in global_ids if it's cross-module.
                // Try the mangled name from the module prefix.
                let mangled = match &self.module_prefix {
                    Some(prefix) => format!("{}__{}", prefix, global_name),
                    None => global_name.to_string(),
                };
                if let Some(&gid) = self.global_ids.get(mangled.as_str()) {
                    let global_ref = self.module.declare_data_in_func(gid, builder.func);
                    let global_addr = builder.ins().global_value(types::I64, global_ref);
                    builder.ins().store(MemFlags::new(), string_rv, global_addr, 0);
                }
                // If still not found, skip silently (global might be in another module)
            }
        }

        let mut sorted_arrays: Vec<_> = init_arrays.iter().collect();
        sorted_arrays.sort_by_key(|(name, _)| (*name).clone());
        // FAM freestanding push ABI: the push returns the possibly
        // realloc-moved header — thread it through every fill so the global
        // store publishes the post-grow handle, not the created one.
        let thread_push_result = self.target.array_push_returns_header();
        for (global_name, init) in &sorted_arrays {
            trace_module_init!(format!("array:{global_name}"));
            // All-zero initializers ([0; N]) get a compact fill loop instead of
            // N unrolled push calls (code size O(1) instead of O(N)).
            let all_zero =
                init.string_values.is_none() && !init.values.is_empty() && init.values.iter().all(|&v| v == 0);
            let element_count = init
                .string_values
                .as_ref()
                .map(|s| s.len())
                .unwrap_or(init.values.len());
            let capacity = builder.ins().iconst(types::I64, element_count as i64);
            let array_rv = if let Some(strings) = &init.string_values {
                // String-literal elements: allocate each via rt_string_new and push.
                let new_ref = self.module.declare_func_in_func(array_new_id.unwrap(), builder.func);
                let call_inst = builder.ins().call(new_ref, &[capacity]);
                let mut array = builder.inst_results(call_inst)[0];
                let push_ref = self.module.declare_func_in_func(array_push_id.unwrap(), builder.func);
                let string_new_ref = self.module.declare_func_in_func(string_new_id.unwrap(), builder.func);
                for (idx, string_val) in strings.iter().enumerate() {
                    let bytes = string_val.as_bytes();
                    let data_name = format!(".Linit_arr_str_{:016x}", {
                        let mut h: u64 = 0xcbf29ce484222325;
                        for &b in global_name.as_bytes() {
                            h ^= b as u64;
                            h = h.wrapping_mul(0x100000001b3);
                        }
                        h ^= idx as u64;
                        h = h.wrapping_mul(0x100000001b3);
                        for &b in bytes {
                            h ^= b as u64;
                            h = h.wrapping_mul(0x100000001b3);
                        }
                        h
                    });
                    let data_id = self
                        .module
                        .declare_data(&data_name, cranelift_module::Linkage::Local, false, false)
                        .map_err(|e| BackendError::ModuleError(format!("declare array string data: {e}")))?;
                    {
                        let mut data_desc = cranelift_module::DataDescription::new();
                        data_desc.define(bytes.to_vec().into_boxed_slice());
                        let _ = self.module.define_data(data_id, &data_desc);
                    }
                    let data_ref = self.module.declare_data_in_func(data_id, builder.func);
                    let str_ptr = builder.ins().global_value(types::I64, data_ref);
                    let str_len = builder.ins().iconst(types::I64, bytes.len() as i64);
                    let call_inst = builder.ins().call(string_new_ref, &[str_ptr, str_len]);
                    let string_rv = builder.inst_results(call_inst)[0];
                    let push_call = builder.ins().call(push_ref, &[array, string_rv]);
                    if thread_push_result {
                        array = builder.inst_results(push_call)[0];
                    }
                }
                array
            } else if init.element_type == TypeId::U8 {
                let new_ref = self
                    .module
                    .declare_func_in_func(byte_array_new_id.unwrap(), builder.func);
                let call_inst = builder.ins().call(new_ref, &[capacity]);
                let mut array = builder.inst_results(call_inst)[0];
                let push_ref = self.module.declare_func_in_func(byte_push_id.unwrap(), builder.func);
                if all_zero {
                    array = emit_zero_fill_push_loop(
                        &mut builder,
                        push_ref,
                        array,
                        element_count as i64,
                        thread_push_result,
                    );
                } else {
                    for value in &init.values {
                        let byte = builder.ins().iconst(types::I64, (*value & 0xff) as i64);
                        let push_call = builder.ins().call(push_ref, &[array, byte]);
                        if thread_push_result {
                            array = builder.inst_results(push_call)[0];
                        }
                    }
                }
                array
            } else if init.element_type == TypeId::BOOL {
                let new_ref = self.module.declare_func_in_func(array_new_id.unwrap(), builder.func);
                let call_inst = builder.ins().call(new_ref, &[capacity]);
                let mut array = builder.inst_results(call_inst)[0];
                let push_ref = self.module.declare_func_in_func(array_push_id.unwrap(), builder.func);
                let bool_ref = self.module.declare_func_in_func(bool_value_id.unwrap(), builder.func);
                for value in &init.values {
                    let raw = builder.ins().iconst(types::I64, i64::from(*value != 0));
                    let call_inst = builder.ins().call(bool_ref, &[raw]);
                    let boxed = builder.inst_results(call_inst)[0];
                    let push_call = builder.ins().call(push_ref, &[array, boxed]);
                    if thread_push_result {
                        array = builder.inst_results(push_call)[0];
                    }
                }
                array
            } else {
                let new_ref = self.module.declare_func_in_func(array_new_id.unwrap(), builder.func);
                let call_inst = builder.ins().call(new_ref, &[capacity]);
                let mut array = builder.inst_results(call_inst)[0];
                let push_ref = self.module.declare_func_in_func(array_push_id.unwrap(), builder.func);
                if all_zero {
                    // Boxed zero is `0 << 3` == 0, so pushing raw 0 is identical.
                    array = emit_zero_fill_push_loop(
                        &mut builder,
                        push_ref,
                        array,
                        element_count as i64,
                        thread_push_result,
                    );
                } else {
                    for value in &init.values {
                        let raw = builder.ins().iconst(types::I64, *value);
                        let shift = builder.ins().iconst(types::I64, 3);
                        let boxed = builder.ins().ishl(raw, shift);
                        let push_call = builder.ins().call(push_ref, &[array, boxed]);
                        if thread_push_result {
                            array = builder.inst_results(push_call)[0];
                        }
                    }
                }
                array
            };

            if let Some(&gid) = self.global_ids.get(global_name.as_str()) {
                let global_ref = self.module.declare_data_in_func(gid, builder.func);
                let global_addr = builder.ins().global_value(types::I64, global_ref);
                builder.ins().store(MemFlags::new(), array_rv, global_addr, 0);
            } else {
                let mangled = match &self.module_prefix {
                    Some(prefix) => format!("{}__{}", prefix, global_name),
                    None => global_name.to_string(),
                };
                if let Some(&gid) = self.global_ids.get(mangled.as_str()) {
                    let global_ref = self.module.declare_data_in_func(gid, builder.func);
                    let global_addr = builder.ins().global_value(types::I64, global_ref);
                    builder.ins().store(MemFlags::new(), array_rv, global_addr, 0);
                }
            }
        }

        let mut sorted_functions: Vec<_> = init_functions.iter().collect();
        sorted_functions.sort_by_key(|(name, _)| (*name).clone());
        for (global_name, func_name) in &sorted_functions {
            trace_module_init!(format!("function:{global_name}"));
            let sanitized_func = func_name.replace('.', "_dot_");
            // A user function (local or imported) is stored the way a
            // `GlobalLoad` builds its value: a zero-capture closure over
            // `F$boxed` (closure_boxed_entry.rs). Only an extern entry point
            // keeps the raw direct record, which runtime consumers taking an
            // extern entry accept; `rt_closure_func_ptr` rejects it, so a user
            // function stored that way called address 0.
            let boxed_id = self
                .func_ids
                .get(&super::boxed_entry_name(func_name))
                .or_else(|| self.func_ids.get(&super::boxed_entry_name(&sanitized_func)))
                .copied();
            let is_extern =
                extern_fn_names.contains(func_name.as_str()) || extern_fn_names.contains(sanitized_func.as_str());
            let value = if let Some(boxed_id) = boxed_id {
                let new_id = *self
                    .runtime_funcs
                    .get("rt_closure_new")
                    .ok_or_else(|| BackendError::ModuleError("rt_closure_new not declared".into()))?;
                let create = super::closure_abi::ClosureOp::Create.bind(&mut self.module, &mut builder, &self.runtime_funcs, new_id);
                let boxed_ref = self.module.declare_func_in_func(boxed_id, builder.func);
                let addr = builder.ins().func_addr(types::I64, boxed_ref);
                let count = builder.ins().iconst(types::I32, 0);
                let closure = create.emit(&mut builder, &[addr, count]);
                // Todo 1124: the thunk's boundary facts, as a `GlobalLoad`
                // of the function stamps them (`global_init_function_facts`).
                if let Some(&word) = init_function_facts.get(global_name.as_str()) {
                    let set_id = *self
                        .runtime_funcs
                        .get("rt_closure_set_boundary_facts")
                        .ok_or_else(|| BackendError::ModuleError("rt_closure_set_boundary_facts not declared".into()))?;
                    let set_ref = self.module.declare_func_in_func(set_id, builder.func);
                    let word = builder.ins().iconst(types::I64, word);
                    builder.ins().call(set_ref, &[closure, word]);
                }
                closure
            } else if is_extern {
                let func_id = self
                    .func_ids
                    .get(func_name.as_str())
                    .or_else(|| self.func_ids.get(sanitized_func.as_str()))
                    .copied()
                    .ok_or_else(|| {
                        BackendError::ModuleError(format!(
                            "function global initializer '{}' references unknown function '{}'",
                            global_name, func_name
                        ))
                    })?;
                let alloc_ref = self.module.declare_func_in_func(alloc_id.unwrap(), builder.func);
                let closure_size = builder.ins().iconst(types::I64, 16);
                let call_inst = builder.ins().call(alloc_ref, &[closure_size]);
                let closure_ptr = builder.inst_results(call_inst)[0];
                let func_ref = self.module.declare_func_in_func(func_id, builder.func);
                let fn_addr = builder.ins().func_addr(types::I64, func_ref);
                let direct_marker = builder.ins().iconst(types::I64, 0x5344_4952_4543_5446);
                builder.ins().store(MemFlags::new(), fn_addr, closure_ptr, 0);
                builder.ins().store(MemFlags::new(), direct_marker, closure_ptr, 8);
                closure_ptr
            } else {
                return Err(BackendError::ModuleError(format!(
                    "function global initializer '{}' = '{}' has no boxed entry; refusing to store a \
                     function value that indirect calls reject (would call address 0)",
                    global_name, func_name
                )));
            };

            if let Some(&gid) = self.global_ids.get(global_name.as_str()) {
                let global_ref = self.module.declare_data_in_func(gid, builder.func);
                let global_addr = builder.ins().global_value(types::I64, global_ref);
                builder.ins().store(MemFlags::new(), value, global_addr, 0);
            } else {
                let mangled = match &self.module_prefix {
                    Some(prefix) => format!("{}__{}", prefix, global_name),
                    None => global_name.to_string(),
                };
                if let Some(&gid) = self.global_ids.get(mangled.as_str()) {
                    let global_ref = self.module.declare_data_in_func(gid, builder.func);
                    let global_addr = builder.ins().global_value(types::I64, global_ref);
                    builder.ins().store(MemFlags::new(), value, global_addr, 0);
                }
            }
        }

        // Struct-literal globals: allocate with the same vtable header,
        // optional typed allocation, and TAG_HEAP (| 1) ABI as
        // `compile_struct_init` so `AggregateCopy` duplicates the block and
        // trait-bearing structs keep fields shifted past the vtable word.
        let mut sorted_structs: Vec<_> = init_structs.iter().collect();
        sorted_structs.sort_by_key(|(name, _)| (*name).clone());
        for (global_name, init) in &sorted_structs {
            trace_module_init!(format!("struct:{global_name}"));
            let vtable_data_id = init
                .struct_name
                .as_deref()
                .and_then(|name| self.vtable_data_ids.get(name).copied());
            let header_bytes: i64 = if vtable_data_id.is_some() { 8 } else { 0 };
            let size = ((init.fields.len() * 8) as i64 + header_bytes).max(8);
            let size_val = builder.ins().iconst(types::I64, size);
            let is_val_struct = init
                .struct_name
                .as_deref()
                .is_some_and(|name| crate::codegen::shared::is_value_struct_name(&self.type_value_kinds, name));
            let emit_typed = !self.target.is_baremetal()
                && (is_val_struct || self.jit_runtime_errors || self.module_tests_struct_types);
            let struct_ptr = if let (true, Some(name), Some(&typed_alloc_id)) = (
                emit_typed,
                init.struct_name.as_deref(),
                self.runtime_funcs.get("rt_struct_alloc_typed"),
            ) {
                let typed_alloc_ref = self.module.declare_func_in_func(typed_alloc_id, builder.func);
                let type_id_val = builder
                    .ins()
                    .iconst(types::I64, crate::codegen::shared::struct_alloc_flags(Some(name), is_val_struct));
                let call_inst = builder.ins().call(typed_alloc_ref, &[size_val, type_id_val]);
                builder.inst_results(call_inst)[0]
            } else {
                let alloc_ref = self.module.declare_func_in_func(alloc_id.unwrap(), builder.func);
                let call_inst = builder.ins().call(alloc_ref, &[size_val]);
                builder.inst_results(call_inst)[0]
            };

            if let Some(vtable_id) = vtable_data_id {
                let vtable_global = self.module.declare_data_in_func(vtable_id, builder.func);
                let vtable_ptr = builder.ins().global_value(types::I64, vtable_global);
                builder.ins().store(MemFlags::new(), vtable_ptr, struct_ptr, 0);
            }

            for (idx, field) in init.fields.iter().enumerate() {
                let field_val = match field {
                    crate::hir::HirGlobalFieldInit::Value(v) => builder.ins().iconst(types::I64, *v),
                    crate::hir::HirGlobalFieldInit::Str(string_val) => {
                        let bytes = string_val.as_bytes();
                        let data_name = format!(".Linit_struct_str_{:016x}", {
                            let mut h: u64 = 0xcbf29ce484222325;
                            for &b in global_name.as_bytes() {
                                h ^= b as u64;
                                h = h.wrapping_mul(0x100000001b3);
                            }
                            h ^= idx as u64;
                            h = h.wrapping_mul(0x100000001b3);
                            for &b in bytes {
                                h ^= b as u64;
                                h = h.wrapping_mul(0x100000001b3);
                            }
                            h
                        });
                        let data_id = self
                            .module
                            .declare_data(&data_name, cranelift_module::Linkage::Local, false, false)
                            .map_err(|e| BackendError::ModuleError(format!("declare struct string data: {e}")))?;
                        {
                            let mut data_desc = cranelift_module::DataDescription::new();
                            data_desc.define(bytes.to_vec().into_boxed_slice());
                            let _ = self.module.define_data(data_id, &data_desc);
                        }
                        let data_ref = self.module.declare_data_in_func(data_id, builder.func);
                        let str_ptr = builder.ins().global_value(types::I64, data_ref);
                        let str_len = builder.ins().iconst(types::I64, bytes.len() as i64);
                        let string_new_ref = self.module.declare_func_in_func(string_new_id.unwrap(), builder.func);
                        let call_inst = builder.ins().call(string_new_ref, &[str_ptr, str_len]);
                        builder.inst_results(call_inst)[0]
                    }
                    crate::hir::HirGlobalFieldInit::EmptyArray => {
                        let new_ref = self.module.declare_func_in_func(array_new_id.unwrap(), builder.func);
                        let zero_cap = builder.ins().iconst(types::I64, 0);
                        let call_inst = builder.ins().call(new_ref, &[zero_cap]);
                        builder.inst_results(call_inst)[0]
                    }
                };
                builder
                    .ins()
                    .store(MemFlags::new(), field_val, struct_ptr, header_bytes as i32 + (idx * 8) as i32);
            }

            let heap_tag = builder.ins().iconst(types::I64, 1);
            let tagged_struct_ptr = builder.ins().bor(struct_ptr, heap_tag);

            if let Some(&gid) = self.global_ids.get(global_name.as_str()) {
                let global_ref = self.module.declare_data_in_func(gid, builder.func);
                let global_addr = builder.ins().global_value(types::I64, global_ref);
                builder.ins().store(MemFlags::new(), tagged_struct_ptr, global_addr, 0);
            } else {
                let mangled = match &self.module_prefix {
                    Some(prefix) => format!("{}__{}", prefix, global_name),
                    None => global_name.to_string(),
                };
                if let Some(&gid) = self.global_ids.get(mangled.as_str()) {
                    let global_ref = self.module.declare_data_in_func(gid, builder.func);
                    let global_addr = builder.ins().global_value(types::I64, global_ref);
                    builder.ins().store(MemFlags::new(), tagged_struct_ptr, global_addr, 0);
                }
            }
        }

        // Call the dynamic-init function (arbitrary runtime-evaluated global
        // initializers), if the HIR lowering pass synthesized one. It was
        // already declared/compiled as an ordinary function above, so this is
        // just an inter-function call, identical to any other call site here.
        for dyn_func_id in dynamic_init_func_ids {
            let dynamic_name = self
                .func_ids
                .iter()
                .find_map(|(name, id)| (*id == *dyn_func_id).then_some(name.as_str()))
                .unwrap_or("<unknown>");
            trace_module_init!(format!("dynamic:{dynamic_name}"));
            let dyn_func_ref = self.module.declare_func_in_func(*dyn_func_id, builder.func);
            builder.ins().call(dyn_func_ref, &[]);
        }

        builder.ins().return_(&[]);
        builder.finalize();

        // Define the function
        crate::codegen::shared::define_function_aligned(&mut self.module, func_id, &mut self.ctx)
            .map_err(|e| BackendError::ModuleError(format!("define __module_init: {e}")))?;
        self.module.clear_context(&mut self.ctx);

        // Skip .init_array registration — define_zeroinit + write_function_addr
        // corrupts Mach-O output (object crate bug). Module init functions are
        // called explicitly from the native binary's startup code instead.
        // The function is still defined and externally visible (linkage above),
        // so the linker/startup code can find and call it.

        Ok(())
    }
}

/// Compute a module prefix from a file path relative to a source root.
///
/// Example: `src/compiler/10.frontend/core/lexer.spl` → `compiler__frontend__core__lexer`
///
/// The numbered layer prefixes (e.g., `10.`, `70.`) are stripped.
pub fn module_prefix_from_path(file_path: &std::path::Path, source_root: &std::path::Path) -> String {
    let stripped = file_path.strip_prefix(source_root);
    let root_matched = stripped.is_ok();
    let relative = stripped.unwrap_or(file_path);

    let components = relative
        .components()
        .filter_map(|component| match component {
            std::path::Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<_>>();
    let start = if root_matched {
        0
    } else if let Some(index) = components.iter().position(|part| part == "src") {
        index + 1
    } else {
        components.iter().position(|part| part == "examples").unwrap_or(0)
    };

    let mut parts = Vec::new();
    for s in components.into_iter().skip(start) {
        // Strip .spl extension for the last component
        let s = s.strip_suffix(".spl").unwrap_or(&s).to_string();
        // Strip numbered layer prefix (e.g., "10.frontend" -> "frontend")
        let s = if let Some(dot_pos) = s.find('.') {
            if s[..dot_pos].chars().all(|c| c.is_ascii_digit()) {
                s[dot_pos + 1..].to_string()
            } else {
                s
            }
        } else {
            s
        };
        let s = s
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                    c
                } else {
                    '_'
                }
            })
            .collect::<String>();
        if !s.is_empty() {
            parts.push(s);
        }
    }
    let prefix = parts.join("__");
    if prefix.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("m_{}", prefix)
    } else {
        prefix
    }
}

/// Compute the dotted module name used by Pure Simple for runtime type identity.
/// Unlike symbol mangling, numbered layer prefixes are significant here.
pub fn enum_runtime_module_name_from_path(file_path: &std::path::Path, source_root: &std::path::Path) -> String {
    let stripped = file_path.strip_prefix(source_root);
    let root_matched = stripped.is_ok();
    let relative = stripped.unwrap_or(file_path);
    let components = relative
        .components()
        .filter_map(|component| match component {
            std::path::Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<_>>();
    let start = if root_matched {
        0
    } else if let Some(index) = components.iter().position(|part| part == "src") {
        index + 1
    } else {
        components.iter().position(|part| part == "examples").unwrap_or(0)
    };

    components
        .into_iter()
        .skip(start)
        .map(|part| {
            let part = part
                .strip_suffix(".spl")
                .or_else(|| part.strip_suffix(".sdn"))
                .unwrap_or(&part);
            part.chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect::<String>()
        })
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join(".")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{BlockId, CallTarget, LocalKind, MirLocal, MirModule, Terminator, VReg};
    use cranelift_object::{ObjectBuilder, ObjectModule};
    use simple_parser::ast::Visibility;

    #[test]
    fn aot_windows_arm64_is_not_pic() {
        // cranelift-object cannot emit Aarch64AdrGotPage21 for COFF (panics
        // "not supported for this file format"); PE has no GOT either.
        let win_a64 = BackendSettings::aot_for_target(Target::parse("aarch64-pc-windows-gnullvm").unwrap());
        assert!(!win_a64.is_pic);
        let lin_a64 = BackendSettings::aot_for_target(Target::parse("aarch64-unknown-linux-gnu").unwrap());
        assert!(lin_a64.is_pic);
    }

    fn test_backend() -> CodegenBackend<ObjectModule> {
        let settings = BackendSettings::aot();
        let (_flags, isa) = create_isa_and_flags(&settings).expect("isa");
        let builder =
            ObjectBuilder::new(isa, "test_module", cranelift_module::default_libcall_names()).expect("object builder");
        CodegenBackend::with_module(ObjectModule::new(builder)).expect("backend")
    }

    fn main_returning_zero() -> MirFunction {
        let mut main = MirFunction::new("main".to_string(), TypeId::I64, Visibility::Public);
        let ret = main.new_vreg();
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: ret, value: 0 });
        main.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(ret));
        main
    }

    #[test]
    fn synthesized_runtime_symbols_are_retained() {
        assert!(runtime_symbol_is_codegen_root("rt_string_bytes"));
        assert!(runtime_symbol_is_codegen_root("rt_to_int_dynamic"));
        assert!(runtime_symbol_is_codegen_root("rt_enum_discriminant"));
        assert!(runtime_symbol_is_codegen_root("rt_enum_id"));
        assert!(runtime_symbol_is_codegen_root("rt_value_u64"));
        assert!(runtime_symbol_is_codegen_root("rt_value_as_u64"));
    }

    /// jit_is_some_is_none_method_dispatch_gap_2026-08-17, hard-stop shape.
    ///
    /// The `.is_some()`/`.is_none()`/`.is_ok()`/`.is_err()` Cranelift arms
    /// synthesize these calls from a `MethodCallStatic` whose `func_name` is
    /// the SIMPLE method name, so the runtime symbol never reaches
    /// `referenced_call_names`. Without a codegen-root entry the arm bails and
    /// the JIT aborts with `Function 'is_some' not found` (exit 70). The
    /// `rt_contains` assertion is the CONTROL: it is the same shape and has
    /// always been rooted, which is exactly why `.contains()` never failed.
    #[test]
    fn option_presence_predicate_runtime_symbols_are_retained() {
        assert!(runtime_symbol_is_codegen_root("rt_is_some"));
        // `.?` lowers to `rt_is_present`; if it is not a codegen root the LLVM
        // and Cranelift lanes both fail to declare it and the whole module
        // bails out to the interpreter.
        // doc/08_tracking/bug/native_codegen_dotq_true_on_empty_array_2026-09-13.md
        assert!(runtime_symbol_is_codegen_root("rt_is_present"));
        assert!(runtime_symbol_is_codegen_root("rt_is_none"));
        assert!(runtime_symbol_is_codegen_root("rt_contains"));
        assert!(runtime_symbol_is_codegen_root("rt_enum_check_variant"));
        // NOT rooted, on purpose: a genuine `Result` receiver emits
        // `rt_enum_check_discriminant` as a real MIR Call, so it is already in
        // `referenced_call_names`. Asserted so that adding it later is a
        // deliberate act with a repro behind it.
        assert!(!runtime_symbol_is_codegen_root("rt_enum_check_discriminant"));
    }

    #[test]
    fn private_glob_import_cannot_fabricate_consumer_owner() {
        let mut backend = test_backend();
        backend.set_module_prefix("frontend__core__interpreter__module_loader_core".to_string());
        backend.set_ambiguous_names(std::sync::Arc::new(std::collections::HashSet::from([
            "_yield_cache".to_string()
        ])));

        let err = backend
            .declare_globals(
                &[("_yield_cache".to_string(), TypeId::ANY, true)],
                &std::collections::HashSet::new(),
                &std::collections::HashMap::new(),
                &std::collections::HashSet::new(),
                &std::collections::HashSet::new(),
            )
            .unwrap_err();

        assert!(err.to_string().contains("ambiguous private global `_yield_cache`"));
        assert!(!backend
            .global_ids
            .contains_key("frontend__core__interpreter__module_loader_core___yield_cache"));
    }

    #[test]
    fn unresolved_unreferenced_import_is_not_declared() {
        // COFF fails on every undefined external, referenced or not; an
        // unresolved import must only be declared when code uses it.
        let mut backend = test_backend();
        backend.set_module_prefix("app__cli__bootstrap_main".to_string());
        backend.referenced_globals = Some(std::collections::HashSet::from(["USED_K".to_string()]));
        backend
            .declare_globals(
                &[
                    ("A64_OP_ADD".to_string(), TypeId::I64, false),
                    ("USED_K".to_string(), TypeId::I64, false),
                ],
                &std::collections::HashSet::new(),
                &std::collections::HashMap::new(),
                &std::collections::HashSet::new(),
                &std::collections::HashSet::new(),
            )
            .unwrap();
        assert!(!backend.global_ids.contains_key("A64_OP_ADD"));
        assert!(backend.global_ids.contains_key("USED_K"));
    }

    #[test]
    fn unused_empty_extern_is_not_declared() {
        let mut unused = MirFunction::new("rt_simd_add_f32x4".to_string(), TypeId::I64, Visibility::Public);
        unused.blocks.clear();

        let mut module = MirModule::new();
        module.functions.push(unused);
        module.functions.push(main_returning_zero());

        let mut backend = test_backend();
        backend.compile_all_functions(&module).expect("compile");

        assert!(!backend.func_ids.contains_key("rt_simd_add_f32x4"));
    }

    #[test]
    fn referenced_empty_extern_is_declared() {
        let mut extern_fn = MirFunction::new("external_used".to_string(), TypeId::I64, Visibility::Public);
        extern_fn.blocks.clear();

        let mut main = MirFunction::new("main".to_string(), TypeId::I64, Visibility::Public);
        let dest = main.new_vreg();
        main.block_mut(BlockId(0)).unwrap().instructions.push(MirInst::Call {
            dest: Some(dest),
            target: CallTarget::from_name("external_used"),
            args: Vec::<VReg>::new(),
        });
        main.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(dest));

        let mut module = MirModule::new();
        module.functions.push(extern_fn);
        module.functions.push(main);

        let mut backend = test_backend();
        backend.compile_all_functions(&module).expect("compile");

        assert!(backend.func_ids.contains_key("external_used"));
    }

    #[test]
    fn duplicate_function_dedup_prefers_body_over_stub() {
        let mut stub = MirFunction::new("parser_init_with_path".to_string(), TypeId::VOID, Visibility::Public);
        stub.blocks.clear();

        let body = MirFunction::new("parser_init_with_path".to_string(), TypeId::VOID, Visibility::Public);

        let mut module = MirModule::new();
        module.functions.push(stub);
        module.functions.push(body);

        let mut backend = test_backend();
        let functions = backend.compile_all_functions(&module).expect("compile");

        let selected = functions
            .iter()
            .find(|function| function.name == "parser_init_with_path")
            .expect("deduped function");
        assert!(!selected.blocks.is_empty());
    }

    #[test]
    fn local_body_named_like_runtime_replaces_runtime_import_mapping() {
        let mut caller = MirFunction::new("runtime_caller".to_string(), TypeId::I64, Visibility::Public);
        let arg = caller.new_vreg();
        let result = caller.new_vreg();
        let block = caller.block_mut(BlockId(0)).unwrap();
        block.instructions.push(MirInst::ConstInt { dest: arg, value: 0 });
        block.instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("rt_array_len_safe"),
            args: vec![arg],
        });
        block.terminator = Terminator::Return(Some(result));

        let mut first = MirModule::new();
        first.functions.push(caller);
        let mut backend = test_backend();
        backend.compile_all_functions(&first).expect("runtime compile");
        let runtime_id = backend.runtime_funcs["rt_array_len_safe"];
        assert_eq!(backend.func_ids["rt_array_len_safe"], runtime_id);
        assert_eq!(
            backend.module.declarations().get_function_decl(runtime_id).linkage,
            cranelift_module::Linkage::Import
        );

        backend.set_module_prefix("compiler__frontend__core__lexer".to_string());
        let mut local = MirFunction::new("rt_array_len_safe".to_string(), TypeId::I64, Visibility::Public);
        let ret = local.new_vreg();
        local
            .block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: ret, value: 4 });
        local.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(ret));
        let mut second = MirModule::new();
        second.functions.push(local);
        backend.compile_all_functions(&second).expect("local compile");
        let local_id = backend.func_ids["rt_array_len_safe"];
        let local_decl = backend.module.declarations().get_function_decl(local_id);
        assert_ne!(local_id, runtime_id);
        assert_ne!(local_decl.linkage, cranelift_module::Linkage::Import);
        assert_eq!(
            backend.module.declarations().get_function_decl(runtime_id).linkage,
            cranelift_module::Linkage::Import
        );
    }

    #[test]
    fn builtin_hash_method_does_not_replace_local_rt_hash_text_body_id() {
        use object::{Object, ObjectSymbol};

        // The hash module defines a local `rt_hash_text` body, while
        // `MethodCallStatic("str.hash")` is lowered by Cranelift to the
        // runtime symbol of the same name. Keep the local MIR name mapped to
        // its prefixed definition when the method dispatcher lazily declares
        // the raw runtime import. Put the caller first so its codegen runs
        // before the bridge body's codegen, matching the Stage 2 failure.
        let mut caller = MirFunction::new("hash_caller".to_string(), TypeId::I64, Visibility::Public);
        let receiver = caller.new_vreg();
        let result = caller.new_vreg();
        let block = caller.block_mut(BlockId(0)).unwrap();
        block.instructions.push(MirInst::ConstInt { dest: receiver, value: 0 });
        block.instructions.push(MirInst::MethodCallStatic {
            dest: Some(result),
            receiver,
            func_name: "str.hash".to_string(),
            args: Vec::new(),
        });
        block.terminator = Terminator::Return(Some(result));

        let mut bridge = MirFunction::new("rt_hash_text".to_string(), TypeId::I64, Visibility::Public);
        let bridge_result = bridge.new_vreg();
        bridge
            .block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: bridge_result, value: 42 });
        bridge.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(bridge_result));

        let mut module = MirModule::new();
        module.functions.push(caller);
        module.functions.push(bridge);

        let mut backend = test_backend();
        backend.set_module_prefix("lib__nogc_sync_mut__src__hash".to_string());
        backend.compile_all_functions(&module).expect("compile hash module");

        let local_id = backend.func_ids["rt_hash_text"];
        assert_ne!(
            backend.module.declarations().get_function_decl(local_id).linkage,
            cranelift_module::Linkage::Import,
            "on-demand hash runtime import replaced the local bridge FuncId"
        );

        let object_bytes = backend.module.finish().emit().expect("emit object");
        let object = object::File::parse(object_bytes.as_slice()).expect("parse object");
        assert!(object.symbols().any(|symbol| {
            symbol.name().ok().map(|name| name.strip_prefix('_').unwrap_or(name)) == Some("lib__nogc_sync_mut__src__hash__rt_hash_text") && symbol.is_definition()
        }), "the local qualified rt_hash_text bridge must be emitted");
    }

    #[test]
    fn builtin_direct_call_does_not_replace_local_rt_string_trim_body_id() {
        use object::{Object, ObjectSymbol};

        // Dotted direct calls use calls.rs rather than the MethodCallStatic
        // dispatcher. Compile the caller before the same-named local body so
        // a lazily declared runtime import cannot silently suppress that body.
        let mut caller = MirFunction::new("trim_caller".to_string(), TypeId::I64, Visibility::Public);
        let receiver = caller.new_vreg();
        let result = caller.new_vreg();
        let block = caller.block_mut(BlockId(0)).unwrap();
        block.instructions.push(MirInst::ConstInt { dest: receiver, value: 0 });
        block.instructions.push(MirInst::Call {
            dest: Some(result),
            target: CallTarget::from_name("str.trim"),
            args: vec![receiver],
        });
        block.terminator = Terminator::Return(Some(result));

        let mut bridge = MirFunction::new("rt_string_trim".to_string(), TypeId::I64, Visibility::Public);
        let bridge_result = bridge.new_vreg();
        bridge
            .block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: bridge_result, value: 42 });
        bridge.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(bridge_result));

        let mut module = MirModule::new();
        module.functions.push(caller);
        module.functions.push(bridge);

        let mut backend = test_backend();
        backend.set_module_prefix("local_text".to_string());
        backend.compile_all_functions(&module).expect("compile direct builtin call module");

        let local_id = backend.func_ids["rt_string_trim"];
        assert_ne!(
            backend.module.declarations().get_function_decl(local_id).linkage,
            cranelift_module::Linkage::Import,
            "on-demand trim runtime import replaced the local bridge FuncId"
        );

        let object_bytes = backend.module.finish().emit().expect("emit object");
        let object = object::File::parse(object_bytes.as_slice()).expect("parse object");
        assert!(object.symbols().any(|symbol| {
            symbol.name().ok().map(|name| name.strip_prefix('_').unwrap_or(name)) == Some("local_text__rt_string_trim") && symbol.is_definition()
        }), "the local qualified rt_string_trim bridge must be emitted");
        assert!(object.symbols().any(|symbol| {
            symbol.name().ok().map(|name| name.strip_prefix('_').unwrap_or(name)) == Some("rt_string_trim") && symbol.is_undefined()
        }), "the direct builtin call must retain its raw runtime import");
    }

    #[test]
    fn local_runtime_neq_resolves_generated_noteq_call() {
        let mut runtime_neq = MirFunction::new("rt_native_neq".to_string(), TypeId::I64, Visibility::Public);
        for name in ["left", "right"] {
            runtime_neq.params.push(MirLocal {
                name: name.to_string(),
                ty: TypeId::I64,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
        }
        let neq_result = runtime_neq.new_vreg();
        runtime_neq
            .block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt {
                dest: neq_result,
                value: 1,
            });
        runtime_neq.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(neq_result));

        let mut caller = MirFunction::new("generated_noteq".to_string(), TypeId::I64, Visibility::Public);
        let left = caller.new_vreg();
        let right = caller.new_vreg();
        let result = caller.new_vreg();
        let block = caller.block_mut(BlockId(0)).unwrap();
        block.instructions.push(MirInst::GcAlloc {
            dest: left,
            ty: TypeId::ANY,
        });
        block.instructions.push(MirInst::GcAlloc {
            dest: right,
            ty: TypeId::ANY,
        });
        block.instructions.push(MirInst::BinOp {
            dest: result,
            op: crate::hir::BinOp::NotEq,
            left,
            right,
        });
        block.terminator = Terminator::Return(Some(result));

        let mut module = MirModule::new();
        module.functions.push(runtime_neq);
        module.functions.push(caller);

        let mut backend = test_backend();
        backend
            .compile_all_functions(&module)
            .expect("local rt_native_neq compile");

        assert!(!backend.runtime_funcs.contains_key("rt_native_neq"));
        let local_id = backend.func_ids["rt_native_neq"];
        assert_ne!(
            backend.module.declarations().get_function_decl(local_id).linkage,
            cranelift_module::Linkage::Import
        );
    }

    #[test]
    fn backend_generated_array_push_is_declared_without_source_reference() {
        let mut module = MirModule::new();
        module.functions.push(main_returning_zero());

        let mut backend = test_backend();
        backend.compile_all_functions(&module).expect("compile");

        assert!(backend.runtime_funcs.contains_key("rt_array_push"));
    }

    #[test]
    fn backend_generated_interp_bridge_helpers_are_declared_without_source_reference() {
        let mut main = MirFunction::new("main".to_string(), TypeId::I64, Visibility::Public);
        let arg = main.new_vreg();
        let dest = main.new_vreg();
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: arg, value: 42 });
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::InterpCall {
                dest: Some(dest),
                func_name: "fallback_function".to_string(),
                args: vec![arg],
                boxed_result: false,
            });
        main.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(dest));

        let mut module = MirModule::new();
        module.functions.push(main);

        let mut backend = test_backend();
        backend.compile_all_functions(&module).expect("compile");

        assert!(backend.runtime_funcs.contains_key("rt_alloc"));
        assert!(backend.runtime_funcs.contains_key("rt_interp_call"));
    }

    #[test]
    fn reused_backend_declares_runtime_helpers_needed_by_later_modules() {
        let mut backend = test_backend();

        let mut first = MirModule::new();
        first.functions.push(main_returning_zero());
        backend.compile_all_functions(&first).expect("first compile");
        assert!(!backend.runtime_funcs.contains_key("rt_value_as_int"));

        let mut second_main = MirFunction::new("later_text_cast".to_string(), TypeId::I64, Visibility::Public);
        let source = second_main.new_vreg();
        let casted = second_main.new_vreg();
        let block = second_main.block_mut(BlockId(0)).unwrap();
        block.instructions.push(MirInst::ConstInt { dest: source, value: 7 });
        block.instructions.push(MirInst::Cast {
            dest: casted,
            source,
            from_ty: TypeId::STRING,
            to_ty: TypeId::I64,
        });
        block.terminator = Terminator::Return(Some(casted));

        let mut second = MirModule::new();
        second.functions.push(second_main);
        backend.compile_all_functions(&second).expect("second compile");

        assert!(backend.runtime_funcs.contains_key("rt_value_as_int"));
    }

    // Serialize env-var tests that manipulate SIMPLE_ALLOW_STUB_FALLBACK so
    // parallel test execution does not race on the env var.
    fn allow_stub_fallback_env_lock() -> &'static std::sync::Mutex<()> {
        static LOCK: std::sync::OnceLock<std::sync::Mutex<()>> = std::sync::OnceLock::new();
        LOCK.get_or_init(|| std::sync::Mutex::new(()))
    }

    /// Build a MirFunction whose body contains a Copy from an undefined vreg (vreg 99).
    /// This is guaranteed to fail during `compile_function` with a "source vreg not found" error.
    fn failing_function() -> MirFunction {
        let mut func = MirFunction::new("stub_test_fn".to_string(), TypeId::I64, Visibility::Public);
        let dest = func.new_vreg();
        // src is VReg(99) which is never written — compile_function_body will error
        func.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::Copy { dest, src: VReg(99) });
        func.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(dest));
        func
    }

    #[test]
    fn stub_fallback_default_is_hard_error() {
        let _guard = allow_stub_fallback_env_lock().lock().unwrap();
        // Ensure escape hatch is NOT set
        let previous = std::env::var_os("SIMPLE_ALLOW_STUB_FALLBACK");
        std::env::remove_var("SIMPLE_ALLOW_STUB_FALLBACK");

        let mut module = MirModule::new();
        module.functions.push(failing_function());

        let mut backend = test_backend();
        let result = backend.compile_all_functions(&module);

        // Restore
        match previous {
            Some(val) => std::env::set_var("SIMPLE_ALLOW_STUB_FALLBACK", val),
            None => {}
        }

        let err = result.expect_err("default must be a hard compile error when a function body fails");
        assert!(
            err.to_string().contains("stub_test_fn"),
            "error must name the failing function; got: {err}"
        );
    }

    #[test]
    fn stub_fallback_allowed_when_env_var_set() {
        let _guard = allow_stub_fallback_env_lock().lock().unwrap();
        let previous = std::env::var_os("SIMPLE_ALLOW_STUB_FALLBACK");
        std::env::set_var("SIMPLE_ALLOW_STUB_FALLBACK", "1");

        let mut module = MirModule::new();
        module.functions.push(failing_function());

        let mut backend = test_backend();
        let result = backend.compile_all_functions(&module);

        // Restore
        match previous {
            Some(val) => std::env::set_var("SIMPLE_ALLOW_STUB_FALLBACK", val),
            None => std::env::remove_var("SIMPLE_ALLOW_STUB_FALLBACK"),
        }

        // With SIMPLE_ALLOW_STUB_FALLBACK set, the old stub path is taken and
        // compile_all_functions must succeed (stub replaces the failing body).
        result.expect("SIMPLE_ALLOW_STUB_FALLBACK must allow stub emission and return Ok");
    }

    #[test]
    fn collection_mir_instructions_declare_generated_runtime_calls() {
        let mut main = MirFunction::new("main".to_string(), TypeId::I64, Visibility::Public);
        let collection = main.new_vreg();
        let index = main.new_vreg();
        let value = main.new_vreg();
        let get_dest = main.new_vreg();
        let slice_dest = main.new_vreg();
        let dict_dest = main.new_vreg();
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt {
                dest: collection,
                value: 0,
            });
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: index, value: 0 });
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::ConstInt { dest: value, value: 1 });
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::IndexGet {
                dest: get_dest,
                collection,
                index,
            });
        main.block_mut(BlockId(0))
            .unwrap()
            .instructions
            .push(MirInst::IndexSet {
                collection,
                index,
                value,
            });
        main.block_mut(BlockId(0)).unwrap().instructions.push(MirInst::SliceOp {
            dest: slice_dest,
            collection,
            start: Some(index),
            end: Some(value),
            step: None,
        });
        main.block_mut(BlockId(0)).unwrap().instructions.push(MirInst::DictLit {
            dest: dict_dest,
            keys: vec![index],
            values: vec![value],
        });
        main.block_mut(BlockId(0)).unwrap().terminator = Terminator::Return(Some(get_dest));

        let names = referenced_call_names(&[main]);

        assert!(names.contains("rt_index_get"));
        assert!(names.contains("rt_index_set"));
        assert!(names.contains("rt_slice"));
        assert!(names.contains("rt_dict_new"));
        assert!(names.contains("rt_dict_set"));
    }

    // =========================================================================
    // Regression tests for 8932fcb3a14: vtable selection must be keyed by
    // struct NAME (collision-free, whole-program `vtable_data_ids`), not the
    // raw per-module `TypeId` (`vtable_type_ids`) -- `HirModule::new()` gives
    // every module a fresh `TypeIdAllocator` starting at 16, so unrelated
    // structs in different modules routinely collide on the same numeric
    // TypeId. Both maps must use `entry().or_insert()` (first registration
    // wins) so a struct's LATER (struct, trait) impl registration -- e.g. an
    // `Engine2DExtended` impl that is never dynamically dispatched -- cannot
    // silently clobber an EARLIER one (e.g. `RenderBackend`, the vtable that
    // IS read through dynamic dispatch).
    // =========================================================================

    #[test]
    fn vtable_data_ids_first_registration_wins_by_struct_name() {
        let mut backend = test_backend();
        let render_backend_vtable = backend
            .module
            .declare_anonymous_data(false, false)
            .expect("declare first vtable data");
        let engine2d_extended_vtable = backend
            .module
            .declare_anonymous_data(false, false)
            .expect("declare second vtable data");
        assert_ne!(render_backend_vtable, engine2d_extended_vtable);

        // Same struct name ("SoftwareBackend"), two (struct, trait) impl
        // registrations -- RenderBackend registered first (source/impl
        // declaration order), Engine2DExtended second.
        backend
            .vtable_data_ids
            .entry("SoftwareBackend".to_string())
            .or_insert(render_backend_vtable);
        backend
            .vtable_data_ids
            .entry("SoftwareBackend".to_string())
            .or_insert(engine2d_extended_vtable);

        assert_eq!(
            backend.vtable_data_ids.get("SoftwareBackend"),
            Some(&render_backend_vtable),
            "later registration for the same struct name must NOT clobber the first (dispatched) vtable"
        );
    }

    #[test]
    fn vtable_type_ids_first_registration_wins_across_colliding_typeid() {
        let mut backend = test_backend();
        let software_backend_vtable = backend
            .module
            .declare_anonymous_data(false, false)
            .expect("declare first vtable data");
        let baremetal_backend_vtable = backend
            .module
            .declare_anonymous_data(false, false)
            .expect("declare second vtable data");
        assert_ne!(software_backend_vtable, baremetal_backend_vtable);

        // `TypeIdAllocator` restarts at 16 per module, so two UNRELATED
        // structs in different modules can and do land on the same numeric
        // TypeId (observed collision: TypeId(155) in the SimpleOS kernel
        // build, shared by 12+ backend structs).
        let colliding_type_id = TypeId(155);
        backend
            .vtable_type_ids
            .entry(colliding_type_id)
            .or_insert(software_backend_vtable);
        backend
            .vtable_type_ids
            .entry(colliding_type_id)
            .or_insert(baremetal_backend_vtable);

        assert_eq!(
            backend.vtable_type_ids.get(&colliding_type_id),
            Some(&software_backend_vtable),
            "first struct registered under a colliding TypeId must keep the slot; the whole-program \
             map must not let a later unrelated struct's impl silently alias it"
        );
    }

    #[test]
    fn module_init_trace_gate_is_opt_in() {
        assert!(!module_init_trace_enabled_for(None));
        assert!(!module_init_trace_enabled_for(Some("0")));
        assert!(module_init_trace_enabled_for(Some("1")));
    }

    #[test]
    fn cross_target_signatures_follow_object_isa() {
        use simple_common::target::TargetArch;
        use object::Object;

        // Exercise both directions on every host: the historical host-based
        // helper necessarily gives the wrong ABI for one of these targets.
        for (os, expected, format) in [
            (TargetOS::Windows, CallConv::WindowsFastcall, object::BinaryFormat::Coff),
            (TargetOS::Linux, CallConv::SystemV, object::BinaryFormat::Elf),
        ] {
            let target = Target::new(TargetArch::X86_64, os);
            let settings = BackendSettings::aot_for_target(target);
            let (_, isa) = create_isa_and_flags(&settings).expect("target ISA");
            let builder = ObjectBuilder::new(isa, "cross_abi", cranelift_module::default_libcall_names())
                .expect("object builder");
            let mut backend = CodegenBackend::with_module_and_target(ObjectModule::new(builder), target)
                .expect("target backend");
            backend.set_module_prefix("cross_abi".to_string());

            let mut mir = MirModule::new();
            mir.functions.push(main_returning_zero());
            backend.compile_all_functions(&mir).expect("compile MIR function");
            let strings = HashMap::from([("message".to_string(), "cross-target global string".to_string())]);
            backend.ensure_runtime_functions_declared(
                &HashSet::from(["rt_string_new".to_string()]), &HashSet::new(),
            ).expect("declare runtime string allocator");
            backend.generate_module_init(&strings, &Default::default(), &Default::default(), &Default::default(), &Default::default(), &[], &Default::default())
                .expect("compile initializer calling runtime");
            super::super::shared::create_body_stub(&mut backend.module, &mut backend.ctx, "outlined_body")
                .expect("compile outlined body");

            for (_, declaration) in backend.module.declarations().get_functions() {
                assert_eq!(declaration.signature.call_conv, expected, "target {os:?}: {:?}", declaration.name);
            }
            assert_eq!(backend.module.declarations().get_function_decl(backend.runtime_funcs["rt_string_new"])
                .signature.call_conv, expected);
            let bytes = backend.module.finish().emit().expect("emit target object");
            let object = object::File::parse(bytes.as_slice()).expect("parse target object");
            assert_eq!(object.format(), format);
        }
    }

    #[cfg(target_os = "windows")]
    #[test]
    fn coff_module_initializer_is_a_strong_definition() {
        use object::{Object, ObjectSymbol};
        let mut backend = test_backend();
        backend.set_module_prefix("init_owner".to_string());
        backend.generate_module_init(
            &Default::default(), &Default::default(), &Default::default(), &Default::default(),
            &Default::default(), &[], &Default::default(),
        ).expect("emit module initializer");
        let bytes = backend.module.finish().emit().expect("emit COFF");
        let object = object::File::parse(bytes.as_slice()).expect("read COFF");
        let initializer = object.symbols()
            .find(|symbol| symbol.name() == Ok("__module_init_init_owner"))
            .expect("initializer definition");
        assert!(initializer.is_definition());
        assert!(!initializer.is_weak(), "weak COFF init can resolve to the empty /ALTERNATENAME stub");
    }

    #[test]
    fn typed_word_writers_root_f64_store_trap() {
        for writer in [
            "rt_typed_words_u32_set",
            "rt_typed_words_u32_push",
            "rt_typed_words_u64_push",
            "rt_typed_words_u32_push_known_at",
            "rt_typed_words_u64_push_known_at",
            "rt_typed_words_u32_push_known_data_at",
            "rt_typed_words_u64_push_known_data_at",
            "rt_typed_words_u32_store_known_data_at",
            "rt_typed_words_u64_store_known_data_at",
        ] {
            let mut func = main_returning_zero();
            func.block_mut(BlockId(0)).unwrap().instructions.insert(
                0,
                MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name(writer),
                    args: vec![],
                },
            );
            let names = referenced_call_names(&[func]);
            assert!(
                names.contains("rt_typed_f64_store_type_trap"),
                "{writer} must declare rt_typed_f64_store_type_trap so trap_typed_word_store_into_packed_f64 stays armed"
            );
        }
    }
}
