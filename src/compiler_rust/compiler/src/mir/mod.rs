pub mod arena;
pub mod asm_operands;
mod async_sm;
pub mod closure_call_types;
mod blocks;
mod effects;
pub mod extern_alias;
mod function;
mod generator;
mod ghost_erasure;
pub mod hybrid;
mod instructions;
mod lower;
pub mod parallel;
pub mod ast_reachability;
pub mod reachability;
mod state_machine_utils;
pub mod float_option_inline;
pub mod string_accum;
pub(crate) mod string_release_owner;

// Note: instructions module now contains submodules:
// - inst_types: Supporting types (ParallelBackend, ContractKind, etc.)
// - inst_enum: MirInst enum definition
// - inst_effects: HasEffects trait implementation
// - inst_helpers: Helper methods (dest, uses, is_async, is_nogc)

pub use arena::{
    clear_mir_thread_arena, init_mir_thread_arena, init_mir_thread_arena_with_capacity, mir_thread_arena_stats,
    MirArena, MirArenaStats,
};
pub use async_sm::*;
pub use blocks::*;
pub use effects::*;
pub use function::*;
pub use generator::*;
pub use ghost_erasure::{
    erase_ghost_from_module, ghost_variable_count, has_ghost_variables, GhostErasureError, GhostErasureStats,
};
pub use extern_alias::{apply_extern_alias_call_renames, take_extern_alias_call_renames};
pub(crate) use extern_alias::apply_native_abi_symbol_overrides;
pub use hybrid::{
    apply_hybrid_transform, first_unconvertible_crossing, referenced_function_names, BridgeCrossing, HybridStats,
};
pub use ast_reachability::{
    retain_reachable_ast_functions, retain_reachable_ast_functions_matching, retain_reachable_ast_functions_naming,
};
pub use reachability::{reachable_function_names, retain_reachable_functions};
pub use instructions::*;
pub use lower::*;
pub use parallel::{
    lower_modules_parallel, lower_modules_parallel_with_config, BatchMirLowerer, MirLowerStats, ParallelMirConfig,
    ParallelMirLowerer,
};
pub use string_accum::{apply_string_accumulation, apply_string_accumulation_to_module, StringAccumStats};
pub use simple_parser::Visibility;

/// Sentinel vtable slot for virtual calls through a trait with no
/// `impl Trait for Type` in the unit (duck-typed dispatch — no object ever
/// carries that vtable). Codegen emits a named diagnostic + trap instead of
/// dispatching; see bug jit_game2d_backend_method_dispatch_sigsegv_2026-07-02.
pub const DUCK_DISPATCH_UNSUPPORTED_SLOT: u32 = u32::MAX;

/// Erased float proofs rely on these operators consuming their inputs and
/// arithmetic results never aliasing them. User-defined providers need neither.
pub(crate) const ERASED_FLOAT_OPERATORS: &[&str] = &[
    "rt_any_add", "rt_any_sub", "rt_any_mul", "rt_any_div", "rt_any_mod",
    "rt_any_lt", "rt_any_le", "rt_any_gt", "rt_any_ge", "rt_native_eq", "rt_native_neq",
];
