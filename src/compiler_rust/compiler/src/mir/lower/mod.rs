//! MIR lowering from HIR
//!
//! This module handles the transformation of High-level IR (HIR) to Mid-level IR (MIR),
//! including contract checking, dependency injection, GPU intrinsics, and coverage instrumentation.

// Module declarations
pub(super) mod array_move;
mod call_writes;
mod capture_copy;
mod lowering_contracts;
mod lowering_core;
mod lowering_coverage;
mod lowering_di;
mod lowering_expr;
mod lowering_expr_async;
mod lowering_expr_builtin;
mod lowering_expr_call;
mod lowering_expr_collection;
mod lowering_expr_control;
mod lowering_expr_ident;
mod lowering_expr_literal;
mod lowering_expr_method;
mod lowering_expr_ops;
mod lowering_expr_ptr;
mod lowering_expr_struct;
mod lowering_gpu;
mod lowering_stmt;
mod lowering_types;
mod object_borrow;
mod generic_instantiate;
mod generic_type_subst;
mod receiver_field_rewrite;
mod returned_struct_free;
mod stored_array_copy;
pub(crate) use returned_struct_free::VARIANT_TESTS;

#[cfg(test)]
mod tests;

// Re-export the main types and functions
pub use lowering_core::{
    ContractContext, ContractMode, LoopContext, LowererState, MirLowerError, MirLowerResult, MirLowerer,
};

// Re-export public API functions
use crate::hir::HirModule;
use crate::mir::function::MirModule;

/// Lower HIR to MIR with default contract mode (All).
pub fn lower_to_mir(hir: &HirModule) -> MirLowerResult<MirModule> {
    MirLowerer::new()
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// [`lower_to_mir`] for the JIT sandbox: no returned-struct or literal-local
/// `rt_free` releases (the sandbox import allow-list has no `rt_free`).
pub fn lower_to_mir_sandbox(hir: &HirModule) -> MirLowerResult<MirModule> {
    MirLowerer::new()
        .with_struct_releases(false)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// [`lower_to_mir`] for the in-process JIT lane: additionally emits the S1
/// block-end `rt_array_free` of proven-unique scalar array locals
/// (`array_move.rs`, doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md).
pub fn lower_to_mir_jit(hir: &HirModule) -> MirLowerResult<MirModule> {
    lower_to_mir_jit_with_coverage(hir, false, None)
}

/// [`lower_to_mir_jit`] with optional runtime coverage probe emission and
/// source file attribution for `DecisionProbe` / `ConditionProbe` instructions.
pub fn lower_to_mir_jit_with_coverage(
    hir: &HirModule,
    coverage_enabled: bool,
    file: Option<String>,
) -> MirLowerResult<MirModule> {
    let mut lowerer = MirLowerer::new()
        .with_array_capture_snapshots(true)
        .with_block_array_release(true)
        .with_coverage(coverage_enabled)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos);
    if let Some(f) = file {
        lowerer = lowerer.with_file(f);
    }
    lowerer.lower_module(hir)
}

/// [`lower_to_mir`] with an explicit `[i64]` word-lane switch (false for
/// freestanding and WASM targets, whose runtimes lack `rt_typed_words_i64_*`).
pub fn lower_to_mir_with_word_lane(hir: &HirModule, signed_word_lane: bool) -> MirLowerResult<MirModule> {
    MirLowerer::new()
        .with_signed_word_lane(signed_word_lane)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// Lower HIR to MIR with a specific contract mode.
pub fn lower_to_mir_with_mode(hir: &HirModule, contract_mode: ContractMode) -> MirLowerResult<MirModule> {
    MirLowerer::with_contract_mode(contract_mode)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// Lower HIR to MIR with contract mode and DI configuration.
pub fn lower_to_mir_with_mode_and_di(
    hir: &HirModule,
    contract_mode: ContractMode,
    di_config: Option<crate::di::DiConfig>,
) -> MirLowerResult<MirModule> {
    MirLowerer::with_contract_mode(contract_mode)
        .with_di_config(di_config)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// `target`'s MIR lowering runtime ABI as `(signed_word_lane,
/// array_push_returns_header)`. Freestanding and WASM runtimes do not define
/// the `[i64]` word lane, and a FAM target's push returns the possibly
/// realloc-moved header that codegen already declares
/// (`runtime_sffi::runtime_funcs_for_target`), so MIR must capture it (todo 901).
pub fn target_lowering_abi(target: &simple_common::target::Target) -> (bool, bool) {
    (
        !target.is_baremetal() && !target.is_wasm(),
        target.array_push_returns_header(),
    )
}

/// Lower HIR to MIR with project-wide trait implementation metadata.
///
/// `array_push_returns_header` selects the target push-return ABI: pass
/// `target.array_push_returns_header()` so push emissions capture the
/// possibly realloc-moved header on FAM freestanding runtimes (false for
/// every hosted/canonical-ABI target).
pub fn lower_to_mir_with_global_trait_impls(
    hir: &HirModule,
    trait_impls: &std::collections::HashMap<String, Vec<String>>,
    array_push_returns_header: bool,
) -> MirLowerResult<MirModule> {
    // FAM freestanding runtimes do not define the `[i64]` word lane.
    lower_to_mir_with_global_trait_impls_and_word_lane(
        hir,
        trait_impls,
        array_push_returns_header,
        !array_push_returns_header,
    )
}

/// Same as [`lower_to_mir_with_global_trait_impls`], with an explicit switch for
/// the `[i64]` `rt_typed_words_i64_*` lane. Pass `false` for freestanding
/// targets whose C runtime does not define those symbols.
pub fn lower_to_mir_with_global_trait_impls_and_word_lane(
    hir: &HirModule,
    trait_impls: &std::collections::HashMap<String, Vec<String>>,
    array_push_returns_header: bool,
    signed_word_lane: bool,
) -> MirLowerResult<MirModule> {
    lower_to_mir_with_global_trait_impls_and_coverage(
        hir,
        trait_impls,
        array_push_returns_header,
        signed_word_lane,
        false,
        None,
    )
}

/// [`lower_to_mir_with_global_trait_impls_and_word_lane`] with coverage
/// instrumentation and originating source file attached to emitted coverage
/// probes (`#674`).
pub fn lower_to_mir_with_global_trait_impls_and_coverage(
    hir: &HirModule,
    trait_impls: &std::collections::HashMap<String, Vec<String>>,
    array_push_returns_header: bool,
    signed_word_lane: bool,
    coverage_enabled: bool,
    file: Option<String>,
) -> MirLowerResult<MirModule> {
    let mut lowerer = MirLowerer::new()
        .with_coverage(coverage_enabled)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .with_global_trait_impls(trait_impls)
        .with_native_array_abi(signed_word_lane, array_push_returns_header);
    if let Some(file) = file {
        lowerer = lowerer.with_file(file);
    }
    lowerer.lower_module(hir)
}

/// Lower HIR to MIR with contract mode, DI configuration, and active DI profile.
pub fn lower_to_mir_with_mode_di_profile(
    hir: &HirModule,
    contract_mode: ContractMode,
    di_config: Option<crate::di::DiConfig>,
    di_profile: impl Into<String>,
) -> MirLowerResult<MirModule> {
    MirLowerer::with_contract_mode(contract_mode)
        .with_di_config(di_config)
        .with_di_profile(di_profile)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// Lower HIR to MIR with coverage instrumentation enabled.
pub fn lower_to_mir_with_coverage(hir: &HirModule, coverage_enabled: bool) -> MirLowerResult<MirModule> {
    MirLowerer::new()
        .with_coverage(coverage_enabled)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// Lower HIR to MIR with all options.
pub fn lower_to_mir_full(
    hir: &HirModule,
    contract_mode: ContractMode,
    di_config: Option<crate::di::DiConfig>,
    coverage_enabled: bool,
) -> MirLowerResult<MirModule> {
    lower_to_mir_full_with_file(hir, contract_mode, di_config, coverage_enabled, None)
}

/// Lower HIR to MIR with all options, additionally attaching the originating
/// source file so coverage `DecisionProbe`/`ConditionProbe` instructions carry
/// real file identity instead of an empty string. `file` is `None` when the
/// caller has no source file to attribute (e.g. context-free/bootstrap paths).
pub fn lower_to_mir_full_with_file(
    hir: &HirModule,
    contract_mode: ContractMode,
    di_config: Option<crate::di::DiConfig>,
    coverage_enabled: bool,
    file: Option<String>,
) -> MirLowerResult<MirModule> {
    lower_to_mir_full_with_file_and_word_lane(hir, contract_mode, di_config, coverage_enabled, file, true, false)
}

/// [`lower_to_mir_full_with_file`] with an explicit `[i64]` word-lane switch:
/// pass `false` for targets whose runtime does not define `rt_typed_words_i64_*`
/// (freestanding, WASM). `array_push_returns_header` is the target's push-return
/// ABI (`Target::array_push_returns_header`, see
/// [`lower_to_mir_with_global_trait_impls`]).
pub fn lower_to_mir_full_with_file_and_word_lane(
    hir: &HirModule,
    contract_mode: ContractMode,
    di_config: Option<crate::di::DiConfig>,
    coverage_enabled: bool,
    file: Option<String>,
    signed_word_lane: bool,
    array_push_returns_header: bool,
) -> MirLowerResult<MirModule> {
    let mut lowerer = MirLowerer::with_contract_mode(contract_mode)
        .with_native_array_abi(signed_word_lane, array_push_returns_header)
        .with_di_config(di_config)
        .with_coverage(coverage_enabled)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos);
    if let Some(file) = file {
        lowerer = lowerer.with_file(file);
    }
    lowerer.lower_module(hir)
}

/// Lower HIR to MIR with all options, including the active DI profile.
pub fn lower_to_mir_full_with_di_profile(
    hir: &HirModule,
    contract_mode: ContractMode,
    di_config: Option<crate::di::DiConfig>,
    coverage_enabled: bool,
    di_profile: impl Into<String>,
) -> MirLowerResult<MirModule> {
    MirLowerer::with_contract_mode(contract_mode)
        .with_di_config(di_config)
        .with_di_profile(di_profile)
        .with_coverage(coverage_enabled)
        .with_refined_types(&hir.refined_types)
        .with_type_registry(&hir.types)
        .with_trait_infos(&hir.trait_infos)
        .lower_module(hir)
}

/// Apply AOP weaving to a MIR module.
/// Returns statistics about the weaving process.
pub fn apply_weaving(
    mir_module: &mut MirModule,
    aop_config: &crate::aop_config::AopConfig,
) -> Vec<crate::weaving::WeavingResult> {
    let weaving_config = crate::weaving::WeavingConfig::from_aop_config(aop_config);
    let weaver = crate::weaving::Weaver::new(weaving_config);

    mir_module
        .functions
        .iter_mut()
        .map(|func| weaver.weave_function(func))
        .collect()
}
