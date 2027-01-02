//! Runtime SFFI function declarations for codegen.
//!
//! This module provides a shared specification of runtime functions that
//! both AOT (cranelift.rs) and JIT (jit.rs) compilers need to declare.
//!
//! Functions are organized into tiers matching the standard library hierarchy:
//! - **Core**: Value types, enums, errors, contracts — no alloc, no OS
//! - **Alloc**: Collections, strings, objects, closures, pointers, memory
//! - **Sys**: I/O, files, env, process, networking, regex, sandbox, CLI
//! - **Async**: Futures, actors, channels, executor, threads, generators
//! - **Ext**: SIMD, GPU, Vulkan, Cranelift self-hosting

use cranelift_codegen::ir::{types, AbiParam, Signature};
use cranelift_codegen::isa::CallConv;

/// Runtime function tier, matching the standard library hierarchy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RuntimeFuncTier {
    /// Tier 0: Value types, enums, errors, contracts — no alloc, no OS
    Core,
    /// Tier 1: Collections, strings, objects, closures, pointers, memory
    Alloc,
    /// Tier 2: I/O, files, env, process, networking, regex, sandbox, CLI
    Sys,
    /// Tier 3: Futures, actors, channels, executor, threads, generators
    Async,
    /// Tier 4: SIMD, GPU, Vulkan, Cranelift self-hosting
    Ext,
}

/// Classify a runtime function name into its tier.
pub fn tier_of(name: &str) -> RuntimeFuncTier {
    use RuntimeFuncTier::*;

    // Tier 4: Ext — SIMD, GPU, Vulkan, Cranelift
    if name.starts_with("rt_vec_")
        || name.starts_with("rt_neighbor_load")
        || name.starts_with("rt_gpu_")
        || name.starts_with("rt_host_gpu_")
        || name.starts_with("rt_vk_")
        || name.starts_with("rt_metal_")
        || name.starts_with("rt_torch_")
        || name.starts_with("rt_cranelift_")
        || name.starts_with("spl_cranelift_")
        || name.starts_with("rt_par_")
        || name.starts_with("rt_simd_")
        || name.starts_with("rt_mlkem_")
    {
        return Ext;
    }

    // Tier 3: Async — futures, actors, channels, executor, threads, generators
    if name.starts_with("rt_future_")
        || name.starts_with("rt_async_")
        || name.starts_with("rt_actor_")
        || name.starts_with("rt_channel_")
        || name.starts_with("rt_executor_")
        || name.starts_with("rt_fiber_")
        || name.starts_with("rt_pool_")
        || name.starts_with("rt_thread_")
        || name.starts_with("rt_generator_")
        || name == "rt_current_task_id"
        || name == "rt_wait"
    {
        return Async;
    }

    // Tier 2: Sys — I/O, files, env, process, networking, CLI, sandbox, etc.
    if name.starts_with("rt_print_")
        || name.starts_with("rt_println_")
        || name.starts_with("rt_eprint_")
        || name.starts_with("rt_eprintln_")
        || name.starts_with("rt_capture_")
        || name.starts_with("rt_env_")
        || name.starts_with("rt_get_env")
        || name.starts_with("rt_set_env")
        || name.starts_with("rt_get_args")
        || name == "sys_get_args"
        || name.starts_with("rt_platform_name")
        || name.starts_with("rt_package_host_evidence")
        || name == "rt_get_host_target_code"
        || name.starts_with("rt_term_enable_ansi")
        || name.starts_with("rt_term_get_size")
        || name.starts_with("rt_exit")
        || name == "sys_exit"
        || name.starts_with("rt_file_")
        || name.starts_with("rt_dir_")
        || name.starts_with("rt_path_")
        || name.starts_with("rt_current_dir")
        || name.starts_with("rt_set_current_dir")
        || name.starts_with("rt_process_")
        || name == "rt_proc_start_time"
        || name.starts_with("rt_linux_group_")
        || name.starts_with("rt_exec")
        || name.starts_with("rt_write_file")
        || name.starts_with("rt_getpid")
        || name.starts_with("rt_getppid")
        || name.starts_with("rt_parent_watchdog_")
        || name.starts_with("rt_hostname")
        || name.starts_with("rt_system_")
        || name.starts_with("rt_time_")
        || name.starts_with("sffi_regex_")
        || name.starts_with("rt_sdn_")
        || name.starts_with("rt_sandbox_")
        || name.starts_with("rt_coverage_")
        || name.starts_with("rt_perf_")
        || name == "rt_heap_registry_count"
        || name.starts_with("rt_decision_probe")
        || name.starts_with("rt_condition_probe")
        || name.starts_with("rt_path_probe")
        || name.starts_with("rt_bdd_")
        || name.starts_with("rt_cli_")
        || name.starts_with("rt_fault_")
        || name.starts_with("rt_interp_")
        || name.starts_with("rt_set_macro_trace")
        || name.starts_with("rt_is_macro_trace")
        || name.starts_with("rt_set_debug_mode")
        || name.starts_with("rt_is_debug_mode")
        || name.starts_with("rt_settlement_")
        || name.starts_with("rt_context_")
        || name.starts_with("rt_test_")
        || name.starts_with("rt_sffi_")
        || name.starts_with("doctest_")
        || name.starts_with("native_tcp_")
        || name.starts_with("native_udp_")
        || name.starts_with("native_http_")
        || name.starts_with("rt_io_tcp_")
        || name.starts_with("spl_dl")
        || name.starts_with("spl_backend_plugin_")
        || name.starts_with("spl_wffi_")
    {
        return Sys;
    }

    // Tier 1: Alloc — collections, strings, objects, closures, pointers, memory
    if name.starts_with("rt_array_")
        || name.starts_with("rt_tuple_")
        || name.starts_with("rt_db_")
        || name.starts_with("rt_dict_")
        || name.starts_with("rt_index_")
        || name.starts_with("rt_slice")
        || name.starts_with("rt_contains")
        || name.starts_with("rt_len")
        || name.starts_with("rt_string_")
        || name.starts_with("rt_to_string")
        || name.starts_with("rt_cstring_to_text")
        || name.starts_with("rt_object_")
        || name.starts_with("rt_closure_")
        || name.starts_with("rt_unique_")
        || name.starts_with("rt_shared_")
        || name.starts_with("rt_weak_")
        || name.starts_with("rt_handle_")
        || name.starts_with("rt_hashmap_")
        || name.starts_with("rt_btreemap_")
        || name.starts_with("rt_hashset_")
        || name.starts_with("rt_btreeset_")
        || name.starts_with("rt_alloc")
        || name.starts_with("rt_struct_alloc")
        || name == "rt_struct_receiver_valid"
        || name.starts_with("rt_free")
        || name.starts_with("rt_ptr_to_value")
        || name.starts_with("rt_value_to_ptr")
    {
        return Alloc;
    }

    // Tier 0: Core — everything else (value types, enums, errors, contracts, profiler)
    Core
}

/// Get all runtime function specs for a given target.
///
/// - Baremetal targets get Core + Alloc only (no OS, no I/O)
/// - Normal targets get Core + Alloc + Sys + Async
/// - Ext tier (SIMD, GPU, Cranelift) is always included for now
///   (individual features are opt-in at the Simple source level)
pub fn runtime_funcs_for_target(target: &simple_common::target::Target) -> Vec<&'static RuntimeFuncSpec> {
    // Declare all runtime functions as imports for every target.
    // Baremetal OS kernels (SimpleOS) provide shim implementations;
    // truly bare targets get linker errors for unresolved symbols.
    if target.array_push_returns_header() {
        // The FAM freestanding C runtime's push family returns the possibly
        // realloc-moved array header (RuntimeValue), not a bool success flag
        // (see Target::array_push_returns_header). Declare the import with the
        // I64 return the runtime actually has, or a captured return would read
        // a truncated bool as the array pointer.
        RUNTIME_FUNCS
            .iter()
            .map(|spec| fam_push_spec_override(spec.name).unwrap_or(spec))
            .collect()
    } else {
        RUNTIME_FUNCS.iter().collect()
    }
}

/// FAM-layout freestanding variants of the push-family specs: same params,
/// I64 return (the possibly relocated array header). See
/// `runtime_funcs_for_target`.
///
/// Built as struct literals, NOT via the `RuntimeFuncSpec::new` call form: the
/// runtime build script's signature scanner (`runtime_signature_scan.rs`)
/// parses every such call in this file and rejects duplicate names — the
/// hosted runtime must keep retaining the canonical I8-return spec.
static FAM_PUSH_RETURN_SPECS: &[RuntimeFuncSpec] = &[
    RuntimeFuncSpec {
        name: "rt_array_push",
        params: &[I64, I64],
        returns: &[I64],
    },
    RuntimeFuncSpec {
        name: "rt_typed_bytes_u8_push",
        params: &[I64, I64],
        returns: &[I64],
    },
    RuntimeFuncSpec {
        name: "rt_typed_words_u32_push",
        params: &[I64, I64],
        returns: &[I64],
    },
    RuntimeFuncSpec {
        name: "rt_typed_words_u64_push",
        params: &[I64, I64],
        returns: &[I64],
    },
];

fn fam_push_spec_override(name: &str) -> Option<&'static RuntimeFuncSpec> {
    FAM_PUSH_RETURN_SPECS.iter().find(|spec| spec.name == name)
}

/// Return-type lookup for codegen result-width handling, aware of the FAM
/// freestanding push-return ABI: when `fam_arrays` is set, the push family
/// returns I64 (the possibly relocated header), not I8.
pub fn fam_aware_return_type(fam_arrays: bool, func_name: &str) -> Option<types::Type> {
    if fam_arrays {
        if let Some(spec) = fam_push_spec_override(func_name) {
            return spec.returns.first().copied();
        }
    }
    RUNTIME_FUNCS
        .iter()
        .find(|spec| spec.name == func_name)
        .and_then(|spec| spec.returns.first().copied())
}

/// Look up the declared spec for a runtime symbol by exact name, adjusted for
/// the target's push-return ABI (see `runtime_funcs_for_target`).
pub fn spec_for_target(
    target: &simple_common::target::Target,
    name: &str,
) -> Option<&'static RuntimeFuncSpec> {
    if target.array_push_returns_header() {
        if let Some(spec) = fam_push_spec_override(name) {
            return Some(spec);
        }
    }
    spec_for(name)
}

/// Look up the declared spec for a runtime symbol by exact name.
///
/// This exists so a backend can declare a runtime import with the signature the
/// runtime actually has instead of assuming every slot is a `RuntimeValue`-wide
/// integer. `codegen/llvm/emitter.rs::call_runtime_void` assumed exactly that
/// and declared `void(i64, ...)` for symbols such as
/// `rt_decision_probe(u64, bool)` and `rt_condition_probe(u64, u32, bool)`.
///
/// Returns `None` for symbols with no spec, which is a real answer and not an
/// error: several emitted names (`rt_contract_check`, `rt_unit_bound_check`,
/// `rt_generator_yield`) have no entry here and no definition in either
/// runtime, and must keep failing loudly rather than acquire a fabricated one.
pub fn spec_for(name: &str) -> Option<&'static RuntimeFuncSpec> {
    RUNTIME_FUNCS.iter().find(|spec| spec.name == name)
}

/// Specification for a runtime SFFI function signature.
#[derive(Debug, Clone)]
pub struct RuntimeFuncSpec {
    /// Function name (e.g., "rt_array_new")
    pub name: &'static str,
    /// Parameter types
    pub params: &'static [types::Type],
    /// Return types (empty for void)
    pub returns: &'static [types::Type],
}

impl RuntimeFuncSpec {
    pub const fn new(name: &'static str, params: &'static [types::Type], returns: &'static [types::Type]) -> Self {
        Self { name, params, returns }
    }

    /// Get the tier this function belongs to.
    pub fn tier(&self) -> RuntimeFuncTier {
        tier_of(self.name)
    }

    /// Build a Cranelift signature from this spec.
    pub fn build_signature(&self, call_conv: CallConv) -> Signature {
        let mut sig = Signature::new(call_conv);
        for &ty in self.params {
            sig.params.push(AbiParam::new(ty));
        }
        for &ty in self.returns {
            sig.returns.push(AbiParam::new(ty));
        }
        sig
    }
}

// Type aliases for readability
const I8: types::Type = types::I8;
const I16: types::Type = types::I16;
const I32: types::Type = types::I32;
const I64: types::Type = types::I64;
const F64: types::Type = types::F64;

/// All runtime SFFI function specifications.
pub static RUNTIME_FUNCS: &[RuntimeFuncSpec] = &[
    // =========================================================================
    // Arena allocation
    // =========================================================================
    RuntimeFuncSpec::new("rt_arena_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arena_alloc", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_arena_capacity", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arena_used", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arena_reset", &[I64], &[]),
    RuntimeFuncSpec::new("rt_arena_free", &[I64], &[]),
    // =========================================================================
    // AES block bridges (RuntimeValue is one i64 ABI word)
    // =========================================================================
    RuntimeFuncSpec::new("rt_aes128_encrypt_block_pure", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_aes128_decrypt_block_pure", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_aes256_encrypt_block_into", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_aes256_encrypt_block_pure", &[I64, I64], &[I64]),
    // =========================================================================
    // Atomic RuntimeValue and opaque-handle families
    // =========================================================================
    RuntimeFuncSpec::new("rt_atomic_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_load", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_store", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_atomic_swap", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_compare_exchange", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_fetch_add", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_fetch_sub", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_fetch_and", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_fetch_or", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_atomic_bool_new", &[I8], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_bool_load", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_bool_store", &[I64, I8], &[]),
    RuntimeFuncSpec::new("rt_atomic_bool_swap", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_bool_compare_exchange", &[I64, I8, I8], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_bool_fetch_and", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_bool_fetch_or", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_bool_fetch_not", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_bool_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_atomic_int_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_load", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_store", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_atomic_int_swap", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_compare_exchange", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_int_fetch_add", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_fetch_sub", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_fetch_and", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_fetch_or", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_fetch_xor", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_int_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_atomic_flag_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_atomic_flag_test_and_set", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_flag_load", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_atomic_flag_clear", &[I64], &[]),
    RuntimeFuncSpec::new("rt_atomic_flag_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_spin_loop_hint", &[], &[]),
    RuntimeFuncSpec::new("rt_phase_cell_wait_u32_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_phase_cell_wake_v1", &[I64, I64], &[I64]),
    // Mutex and RwLock handle families (C runtime_native.c == Rust sync/sync_rwlock == Pure Simple)
    RuntimeFuncSpec::new("rt_mutex_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_mutex_lock", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_mutex_try_lock", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_mutex_unlock", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rwlock_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rwlock_read", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rwlock_try_read", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rwlock_write", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rwlock_try_write", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rwlock_set", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rwlock_free", &[I64], &[]),
    // =========================================================================
    // Signature verification and generation
    // =========================================================================
    RuntimeFuncSpec::new("rt_rsa_sha256_verify", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_sha256_verify_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_sha512_verify", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_sha512_verify_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_pss_sha256_verify", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_pss_sha256_verify_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_pss_sha384_verify", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_pss_sha384_verify_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_pss_sha512_verify", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_pss_sha512_verify_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ed25519_verify", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ed25519_verify_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ecdsa_p256_verify", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ecdsa_p256_verify_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_sha256_sign", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_sha256_sign_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_sha512_sign", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rsa_sha512_sign_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ed25519_sign", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ed25519_sign_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ed25519_sign_seed", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_ed25519_sign", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ecdsa_p256_sign", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ecdsa_p256_sign_checked", &[I64, I64], &[I64]),
    // =========================================================================
    // Implemented TLS 1.3 AES-GCM payload bridges
    // =========================================================================
    RuntimeFuncSpec::new("rt_tls13_aes128_gcm_decrypt", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_aes256_gcm_encrypt", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_aes256_gcm_decrypt", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ssh_aes256_gcm_decrypt_packet_v2", &[I64, I64, I64, I64], &[I64]),
    // =========================================================================
    // Raw file mapping lifecycle
    // =========================================================================
    RuntimeFuncSpec::new("rt_file_mmap", &[I64, I64, I32, I32, I32, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_munmap", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_file_madvise", &[I64, I64, I32], &[I32]),
    RuntimeFuncSpec::new("rt_file_msync", &[I64, I64, I32], &[I32]),
    RuntimeFuncSpec::new("rt_file_lock", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_unlock", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_lock_owned_acquire_v2", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_lock_owned_state_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_lock_owned_release_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_read_text_at_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_mmap", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_mmap_create", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cpu_topology_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cpu_topology_field", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_pin_current", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_thread_current_cpu", &[], &[I64]),
    RuntimeFuncSpec::new("rt_munmap", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_call_ptr_0", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_call_ptr_1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_call_ptr_2", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_call_ptr_3", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ptr_write_u8", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_ptr_write_i32", &[I64, I64, I32], &[]),
    RuntimeFuncSpec::new("rt_ptr_write_i16", &[I64, I64, I32], &[]),
    RuntimeFuncSpec::new("rt_ptr_write_i64", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_ptr_read_i32", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_ptr_read_i64", &[I64, I64], &[I64]),
    // =========================================================================
    // AOP runtime operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_aop_invoke_around", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_aop_proceed", &[I64], &[I64]),
    // =========================================================================
    // Code coverage & instrumentation probes
    // =========================================================================
    RuntimeFuncSpec::new("rt_decision_probe", &[I64, I8], &[]),
    RuntimeFuncSpec::new("rt_condition_probe", &[I64, I32, I8], &[]),
    RuntimeFuncSpec::new("rt_path_probe", &[I64, I32], &[]),
    // =========================================================================
    // Array operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_array_new", &[I64], &[I64]),
    // The JS VM's typed constructors take a raw capacity and return an ordinary array handle.
    RuntimeFuncSpec::new("rt_array_new_with_cap_i64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_new_with_cap_text", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_new_with_cap_js_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_new_with_cap_bool", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_free", &[I64], &[]),
    // Unlike rt_array_free, this RETURNS i64 (1 = reclaimed, 0 = refused).
    RuntimeFuncSpec::new("rt_string_free", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_unscoped", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_object_unscoped", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_object_release_ok", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_release_fresh", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_byte_array_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_byte_array_new_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_byte_array_from_hex", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_from_hex_bytes", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_bytes_to_text", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_wire_from_bytes", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_char_from_code", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_new_with_cap_u64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_push", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_push_i64_raw", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_get_text", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_set_text", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_pop", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_clear", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_reserve", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_transient_array_scope_begin", &[], &[I8]),
    RuntimeFuncSpec::new("rt_transient_array_scope_pause", &[], &[I8]),
    RuntimeFuncSpec::new("rt_transient_heap_promote", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_transient_heap_promote_share_begin", &[], &[I8]),
    RuntimeFuncSpec::new("rt_transient_heap_promote_share_end", &[], &[I8]),
    RuntimeFuncSpec::new("rt_session_heap_begin", &[], &[I32]),
    RuntimeFuncSpec::new("rt_session_heap_end", &[I32], &[I8]),
    RuntimeFuncSpec::new("rt_session_alloc_begin", &[], &[I8]),
    RuntimeFuncSpec::new("rt_session_alloc_end", &[], &[I8]),
    RuntimeFuncSpec::new("rt_transient_heap_adopt", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_session_heap_id", &[], &[I32]),
    RuntimeFuncSpec::new("rt_transient_array_scope_end", &[], &[I8]),
    RuntimeFuncSpec::new("rt_rc_share", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_rc_retain", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_rc_release", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_rc_count", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_num_box_rc_share_fresh", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_num_box_rc_retain", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_num_box_rc_release", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_heap_ref_wellformed", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_heap_graph_bytes", &[I64], &[I64]),
    // Diagnostic heap counters. Compiled code needs these to observe whether a
    // transient scope actually reclaimed: `alloc - free` climbing across a
    // scope boundary is the signature of a scope that tracked nothing.
    RuntimeFuncSpec::new("rt_heap_live_bytes", &[], &[I64]),
    RuntimeFuncSpec::new("rt_heap_peak_bytes", &[], &[I64]),
    RuntimeFuncSpec::new("rt_heap_alloc_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_heap_free_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_heap_registry_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_array_extend_i64", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_len_safe", &[I64], &[I64]),
    // FR-COMPILER-012: array-repeat for `[value; count]` syntax in JIT
    RuntimeFuncSpec::new("rt_array_repeat", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_first", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_last", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_filter", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_find", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_reverse", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_sort", &[I64], &[I8]),
    // Bug seed_array_local_alias_cow_bypass_2026-07-17: private shallow copy
    // used by `HirStmt::Let` lowering to break the local-alias COW bypass
    // (see mir/lower/lowering_stmt.rs, `is_array_place_alias`). Already
    // linked into the process image (runtime/src/value/collections.rs); this
    // just declares its signature for JIT/AOT call codegen.
    RuntimeFuncSpec::new("rt_array_copy", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_new_with_cap", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_concat", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_concat_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_take", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_sorted", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_sum", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_min", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_max", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_enumerate", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_all", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_any", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_all_truthy", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_any_truthy", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_len", &[I64], &[I64]), // Generic length for any collection
    RuntimeFuncSpec::new("rt_range", &[I64, I64], &[I64]),
    // =========================================================================
    // Tuple operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_tuple_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tuple_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_tuple_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tuple_len", &[I64], &[I64]),
    // =========================================================================
    // Dict operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_dict_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_copy", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_dict_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_get_i64_raw", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_set_i64_raw", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_dict_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_clear", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_dict_keys", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_entries", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_for_iterable", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_values", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_scope_read_bound_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_dict_scope_read_owner_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_scope_read_epoch_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_scope_read_meta_v1", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_scope_read_slot_v1", &[I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_insert", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_dict_contains", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_dict_remove", &[I64, I64], &[I8]),
    // =========================================================================
    // Fast DB operations (runtime_db.c)
    // =========================================================================
    RuntimeFuncSpec::new("rt_db_table_create", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_table_destroy", &[I64], &[]),
    RuntimeFuncSpec::new("rt_db_put", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_put_value_int", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_db_put_value_text", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_db_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_get_int", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_get_text", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_scan_range", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_scan_result", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_delete", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_row_count", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_col_count", &[I64], &[I64]),
    // Batched DB operations (reduce extern call overhead)
    RuntimeFuncSpec::new("rt_db_put_row3", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_get_int_by_pk", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_update_int", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_update_text", &[I64, I64, I64, I64], &[I64]),
    // Integer-PK DB operations (zero string alloc from caller)
    RuntimeFuncSpec::new("rt_db_iput3", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_iget_int", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_iupdate_int", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_idelete", &[I64, I64], &[I64]),
    // =========================================================================
    // Index/slice operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_index_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_index_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_slice", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_slice_text_bytes", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_slice_fresh", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_contains", &[I64, I64], &[I8]),
    // =========================================================================
    // Vector reduction operations (SIMD)
    // =========================================================================
    RuntimeFuncSpec::new("rt_vec_sum", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vec_product", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vec_min", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vec_max", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vec_all", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_vec_any", &[I64], &[I8]),
    // Lane access operations (SIMD)
    RuntimeFuncSpec::new("rt_vec_extract", &[I64, I64], &[I64]), // (vector, index) -> element
    RuntimeFuncSpec::new("rt_vec_with", &[I64, I64, I64], &[I64]), // (vector, index, value) -> new_vector
    // Element-wise math operations (SIMD)
    RuntimeFuncSpec::new("rt_vec_sqrt", &[I64], &[I64]), // (vector) -> vector with sqrt applied
    RuntimeFuncSpec::new("rt_vec_abs", &[I64], &[I64]),  // (vector) -> vector with abs applied
    RuntimeFuncSpec::new("rt_vec_floor", &[I64], &[I64]), // (vector) -> vector with floor applied
    RuntimeFuncSpec::new("rt_vec_ceil", &[I64], &[I64]), // (vector) -> vector with ceil applied
    RuntimeFuncSpec::new("rt_vec_round", &[I64], &[I64]), // (vector) -> vector with round applied
    RuntimeFuncSpec::new("rt_vec_shuffle", &[I64, I64], &[I64]), // (vector, indices) -> shuffled vector
    RuntimeFuncSpec::new("rt_vec_blend", &[I64, I64, I64], &[I64]), // (vec1, vec2, indices) -> blended vector
    RuntimeFuncSpec::new("rt_vec_select", &[I64, I64, I64], &[I64]), // (mask, if_true, if_false) -> selected vector
    // SIMD load/store operations
    RuntimeFuncSpec::new("rt_vec_load", &[I64, I64, I64], &[I64]), // (array, offset, lanes) -> vector
    RuntimeFuncSpec::new("rt_vec_store", &[I64, I64, I64], &[]),   // (vector, array, offset) -> ()
    RuntimeFuncSpec::new("rt_vec_gather", &[I64, I64], &[I64]),    // (array, indices) -> vector
    RuntimeFuncSpec::new("rt_vec_scatter", &[I64, I64, I64], &[]), // (vector, array, indices) -> ()
    // SIMD advanced operations
    RuntimeFuncSpec::new("rt_vec_fma", &[I64, I64, I64], &[I64]), // (a, b, c) -> a * b + c
    RuntimeFuncSpec::new("rt_vec_recip", &[I64], &[I64]),         // (vector) -> 1.0 / vector
    RuntimeFuncSpec::new("rt_vec_masked_load", &[I64, I64, I64, I64], &[I64]), // (array, offset, mask, default) -> vector
    RuntimeFuncSpec::new("rt_vec_masked_store", &[I64, I64, I64, I64], &[]),   // (vector, array, offset, mask) -> ()
    RuntimeFuncSpec::new("rt_vec_min_vec", &[I64, I64], &[I64]),               // (a, b) -> element-wise min
    RuntimeFuncSpec::new("rt_vec_max_vec", &[I64, I64], &[I64]),               // (a, b) -> element-wise max
    RuntimeFuncSpec::new("rt_vec_clamp", &[I64, I64, I64], &[I64]),            // (vec, lo, hi) -> clamped
    RuntimeFuncSpec::new("rt_neighbor_load", &[I64, I64], &[I64]),             // (array, direction) -> value
    // =========================================================================
    // GPU Atomic operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_gpu_atomic_add", &[I64, I64], &[I64]), // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_sub", &[I64, I64], &[I64]), // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_min", &[I64, I64], &[I64]), // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_max", &[I64, I64], &[I64]), // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_and", &[I64, I64], &[I64]), // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_or", &[I64, I64], &[I64]),  // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_xor", &[I64, I64], &[I64]), // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_exchange", &[I64, I64], &[I64]), // (ptr, val) -> old value
    RuntimeFuncSpec::new("rt_gpu_atomic_cmpxchg", &[I64, I64, I64], &[I64]), // (ptr, expected, desired) -> old value
    // =========================================================================
    // String operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_string_new", &[I64, I64], &[I64]),
    // Interned literal boxing: same ABI as rt_string_new, but caches by the
    // literal's stable rodata (ptr, len) so repeated evaluations of the same
    // literal site share one heap string instead of leaking one per execution
    // (self-hosted parse retained ~9 objects/char via per-eval literal boxing).
    RuntimeFuncSpec::new("rt_string_new_literal", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_concat", &[I64, I64], &[I64]),
    // ANY+ANY dynamic add: two RuntimeValue args, one RuntimeValue return (all
    // i64-sized). Emitted by MIR lowering for ANY-typed operands. Without this
    // spec, get_runtime_return_type() returns None so the call's result is never
    // captured — the native/.smf path silently yields 0 for erased addition.
    RuntimeFuncSpec::new("rt_any_add", &[I64, I64], &[I64]),
    // ANY+ANY float-possible binops (tag-dispatched int/float lanes).
    RuntimeFuncSpec::new("rt_any_sub", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_mul", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_div", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_mod", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_lt", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_gt", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_le", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_ge", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_builder_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_string_builder_push", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_builder_finish", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_builder_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_builder_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_string_contains", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_starts_with", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_ends_with", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hash_text", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_str_hash", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_eq", &[I64, I64], &[I64]),
    // P0 fix (2026-07-22): text ordering compares (`<` `>` `<=` `>=`) need this
    // registered so codegen/instr/core.rs's Lt/Gt/LtEq/GtEq text fast path can
    // call it. Runtime side (rt_text_cmp_any, runtime_native.c) already existed
    // for the self-hosted .spl MIR lowering path (rt_text_cmp_any doc comment,
    // "Task #178 text3 lane") but was never wired into the Rust seed's cranelift
    // codegen -- unlike rt_string_eq/Eq's vreg_is_text fast path just above,
    // there was no equivalent for ordering, so string `<`/`>` fell through to a
    // raw pointer/handle icmp. See doc/08_tracking/bug/sspec_test_path_false_green_undercount_2026-07-20.md.
    RuntimeFuncSpec::new("rt_text_cmp_any", &[I64, I64], &[I64]),
    // Representation-aware equality for statically typed text, including
    // raw extern strings and tagged runtime strings. Returns an i64 0/1.
    RuntimeFuncSpec::new("rt_text_eq_any", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_data", &[I64], &[I64]), // RuntimeValue string -> raw ptr
    RuntimeFuncSpec::new("rt_string_char_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_index_char", &[I64, I64], &[I64]),
    // Receiver-dispatching `at`. Arrays get a real `Option`; text keeps the
    // historical raw-character result. Mapping `at` straight to
    // `rt_string_char_at` made `arr.at(i)` silently `nil` at every index.
    RuntimeFuncSpec::new("rt_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_char_code_at", &[I64, I64], &[I64]),
    // Byte-indexed (not char-indexed) raw byte read; see rt_string_char_code_at.
    RuntimeFuncSpec::new("rt_string_byte_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_split", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_count", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_bytes", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_chars", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_lines", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_replace", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_trim", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_trim_start", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_trim_end", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_join", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_to_upper", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_to_lower", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_to_int", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_to_int_lenient", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_to_float", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_to_int_dynamic", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_to_int", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_to_int_opt", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_cast_int", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_cast_int_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_any_cast_float_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_char_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_mut_param_set", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_mut_param_take", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_index_of", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_find", &[I64, I64], &[I64]),
    // Receiver-polymorphic index_of (array or text). See rt_index_of.
    RuntimeFuncSpec::new("rt_index_of", &[I64, I64], &[I64]),
    // Two-arg text index_of(needle, start): byte-offset search from start.
    RuntimeFuncSpec::new("rt_text_find", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_last_index_of", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_index_of", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_rfind", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_utf8_count_codepoints", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_utf8_validate", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_utf8_find_invalid", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_text_count_codepoints", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_swi_build", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_swi_char_to_byte", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_swi_byte_to_char", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_swi_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_rank_select_build", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rank_query", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_select_query", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_rank_select_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_aes_encrypt_block_with_expanded", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_aes_decrypt_block_with_expanded", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_aes_sbox", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_aes_rcon", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_aes128_encrypt_block_into", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_aes128_gcm_encrypt", &[I64, I64, I64, I64], &[I64]),
    // Native feature probes return C bool. The profile name is a tagged RuntimeValue.
    RuntimeFuncSpec::new("rt_simd_has_sse", &[], &[I8]),
    RuntimeFuncSpec::new("rt_simd_has_avx", &[], &[I8]),
    RuntimeFuncSpec::new("rt_simd_has_avx2", &[], &[I8]),
    RuntimeFuncSpec::new("rt_simd_has_neon", &[], &[I8]),
    RuntimeFuncSpec::new("rt_simd_has_rvv", &[], &[I8]),
    RuntimeFuncSpec::new("rt_simd_detect_profile", &[], &[I64]),
    RuntimeFuncSpec::new("rt_simd_profile_name", &[], &[I64]),
    RuntimeFuncSpec::new("rt_simd_engine2d_neon_hits", &[], &[I64]),
    RuntimeFuncSpec::new("rt_simd_engine2d_neon_reset", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mlkem_ntt_simd_backend", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mlkem_ntt_simd_hits", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mlkem_ntt_simd_observed_rvv_vlen_bits", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mlkem_ntt_simd_reset", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mlkem_ntt_simd_batch", &[I64, I8], &[I64]),
    // =========================================================================
    // SIMD AES round intrinsics (Vec16u8 -> Vec16u8, RuntimeValue handles)
    // =========================================================================
    RuntimeFuncSpec::new("rt_simd_aes_round_u8x16", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simd_aes_round_last_u8x16", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simd_str_search", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simd_str_last_index_of", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simd_str_equal", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_text_to_lower_ascii", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_text_to_upper_ascii", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cstring_to_text", &[I64], &[I64]),
    // =========================================================================
    // Value creation/conversion
    // =========================================================================
    RuntimeFuncSpec::new("rt_value_int", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_u64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_u64_compact", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_is_u64", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_value_unit", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_is_unit", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_unit_type_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_unit_inner", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_float", &[F64], &[I64]),
    RuntimeFuncSpec::new("rt_value_bool", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_nil", &[], &[I64]),
    RuntimeFuncSpec::new("rt_value_as_int", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_as_int_wide", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_as_u64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_as_float", &[I64], &[F64]),
    RuntimeFuncSpec::new("rt_value_as_bool", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_value_is_nil", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_value_is_array", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_value_is_int", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_value_is_float", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_value_is_bool", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_value_raw_i64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_raw_u64_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_raw_i64_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_raw_f32_to_string", &[F64], &[I64]),
    // P1 fix (2026-07-22): flat-optional (i64?/bool?/f64?) print/println args
    // lower as HirType::Pointer{inner} raw payloads, not tagged RuntimeValues
    // -- generic print misreads them via tag-bit dispatch. These mirror
    // rt_raw_i64_to_string's raw-scalar bypass for the optional-primitive
    // print path. See doc/08_tracking/bug/interp_index_of_digit_leading_literal_2026-07-22.md.
    RuntimeFuncSpec::new("rt_opt_i64_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_i64_to_hex", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_opt_value_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_opt_f64_value_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_opt_bool_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_opt_f64_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_to_string", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_format_string", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_eq", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_compare", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_native_eq", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_native_neq", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_truthy", &[I64], &[I8]),
    // =========================================================================
    // Math shims (C ABI: f64 in/out — see runtime/src/value/sffi/math.rs).
    // Without these specs, extern declarations fall back to the uniform
    // i64 signature and float call results fail Cranelift verification
    // (fdemote of an i64), forcing interpreter fallback on hot math paths.
    // =========================================================================
    RuntimeFuncSpec::new("rt_math_pow", &[F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_log", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_log10", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_log2", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_exp", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_sqrt", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_cbrt", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_sin", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_cos", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_tan", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_asin", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_acos", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_atan", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_atan2", &[F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_sinh", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_cosh", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_tanh", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_floor", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_ceil", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_round", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_trunc", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_abs", &[F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_hypot", &[F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_gcd", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_math_min", &[F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_max", &[F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_clamp", &[F64, F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_fma", &[F64, F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_math_nan", &[], &[F64]),
    RuntimeFuncSpec::new("rt_math_inf", &[], &[F64]),
    RuntimeFuncSpec::new("rt_math_is_nan", &[F64], &[I8]),
    RuntimeFuncSpec::new("rt_math_is_inf", &[F64], &[I8]),
    RuntimeFuncSpec::new("rt_math_is_finite", &[F64], &[I8]),
    // =========================================================================
    // Object operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_object_new", &[I32, I32], &[I64]),
    RuntimeFuncSpec::new("rt_object_field_get", &[I64, I32], &[I64]),
    RuntimeFuncSpec::new("rt_object_field_set", &[I64, I32, I64], &[I8]),
    // =========================================================================
    // Closure operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_closure_new", &[I64, I32], &[I64]),
    RuntimeFuncSpec::new("rt_closure_new_text_borrow", &[I64, I32, I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_borrows_text", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_set_capture", &[I64, I32, I64], &[I8]),
    RuntimeFuncSpec::new("rt_closure_get_capture", &[I64, I32], &[I64]),
    RuntimeFuncSpec::new("rt_closure_func_ptr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_set_boundary_facts", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_release_fresh", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_unscoped", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_boundary_facts", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_retain", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_closure_release", &[I64], &[I64]),
    // =========================================================================
    // Enum operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_enum_new", &[I32, I32, I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_new_none", &[I32, I32, I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_new_raw_f64", &[I32, I32, I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_register_name", &[I32, I32, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_enum_register_raw_f64_payload", &[I32, I32], &[]),
    RuntimeFuncSpec::new("rt_enum_register_renderer", &[I32, I64], &[]),
    RuntimeFuncSpec::new("rt_enum_check_discriminant", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_enum_check_variant", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_try_is_absent", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_enum_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_discriminant", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_payload", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_payload_tagged", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_box_free", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_option_release_local", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_enum_release_fresh", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_float_release_fresh", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_float_release_fresh_unless_returned", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_float_unscoped_token", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_unwrap_or_self", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_option_float_bits", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_option_float_tagged", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_option_float_tag", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_option_float_pack", &[I64, I64, F64], &[I64]),
    RuntimeFuncSpec::new("rt_float_option_release_word", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_box_flat_i64_option_for_any", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_box_flat_bool_option_for_any", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_box_flat_f64_option_for_any", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_box_tagged_option_for_any", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_unwrap_or_trap", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_unwrap_or_trap_tagged", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_expect_or_trap", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_unwrap_or_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_unwrap_or_else", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_is_none", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_is_none_variant", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_is_some", &[I64], &[I8]),
    // `.?` presence (nil/None OR empty array/dict/string) — see rt_is_present.
    RuntimeFuncSpec::new("rt_is_present", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_option_map", &[I64, I64], &[I64]),
    // =========================================================================
    // Unique pointer operations (GC-collaborative manual memory)
    // =========================================================================
    RuntimeFuncSpec::new("rt_unique_new", &[I64], &[I64]), // value -> unique ptr
    RuntimeFuncSpec::new("rt_unique_get", &[I64], &[I64]), // unique -> value
    RuntimeFuncSpec::new("rt_unique_set", &[I64, I64], &[I64]), // unique, new_value -> success
    RuntimeFuncSpec::new("rt_unique_free", &[I64], &[]),   // unique -> ()
    RuntimeFuncSpec::new("rt_unique_needs_trace", &[I64], &[I64]), // unique -> bool
    // =========================================================================
    // Shared pointer operations (reference-counted, GC-collaborative)
    // =========================================================================
    RuntimeFuncSpec::new("rt_shared_new", &[I64], &[I64]), // value -> shared ptr
    RuntimeFuncSpec::new("rt_shared_get", &[I64], &[I64]), // shared -> value
    RuntimeFuncSpec::new("rt_shared_clone", &[I64], &[I64]), // shared -> shared (inc refcount)
    RuntimeFuncSpec::new("rt_shared_ref_count", &[I64], &[I64]), // shared -> count
    RuntimeFuncSpec::new("rt_shared_release", &[I64], &[I64]), // shared -> freed?
    RuntimeFuncSpec::new("rt_shared_needs_trace", &[I64], &[I64]), // shared -> bool
    RuntimeFuncSpec::new("rt_shared_downgrade", &[I64], &[I64]), // shared -> weak
    // =========================================================================
    // Weak pointer operations (non-owning reference to shared)
    // =========================================================================
    RuntimeFuncSpec::new("rt_weak_new", &[I64, I64], &[I64]), // shared_value, addr -> weak
    RuntimeFuncSpec::new("rt_weak_upgrade", &[I64], &[I64]),  // weak -> shared or NIL
    RuntimeFuncSpec::new("rt_weak_is_valid", &[I64], &[I64]), // weak -> bool
    RuntimeFuncSpec::new("rt_weak_free", &[I64], &[]),        // weak -> ()
    // =========================================================================
    // Handle pointer operations (pool-allocated, index-based)
    // =========================================================================
    RuntimeFuncSpec::new("rt_handle_new", &[I64], &[I64]), // value -> handle
    RuntimeFuncSpec::new("rt_handle_get", &[I64], &[I64]), // handle -> value
    RuntimeFuncSpec::new("rt_handle_set", &[I64, I64], &[I64]), // handle, new_value -> success
    RuntimeFuncSpec::new("rt_handle_free", &[I64], &[]),   // handle -> ()
    RuntimeFuncSpec::new("rt_handle_is_valid", &[I64], &[I64]), // handle -> bool
    // =========================================================================
    // Raw memory allocation (zero-cost struct support)
    // =========================================================================
    RuntimeFuncSpec::new("rt_alloc", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_struct_alloc", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_struct_alloc_typed", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_struct_check_type", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_struct_type_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_struct_register_any_renderer", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_struct_receiver_valid", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_ptr_to_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_to_ptr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dyn_torch_tensor_from_bits_1d", &[I64, I64], &[I64]),
    // =========================================================================
    // Port I/O (baremetal x86 — classified as Core by tier_of fallthrough)
    // =========================================================================
    RuntimeFuncSpec::new("rt_port_inb", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_port_outb", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_port_inw", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_port_outw", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_port_inl", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_port_outl", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_port_io_wait", &[], &[I64]),
    // =========================================================================
    // CPU control registers / interrupts (baremetal — Core tier)
    // =========================================================================
    RuntimeFuncSpec::new("rt_cli", &[], &[I64]),
    RuntimeFuncSpec::new("rt_sti", &[], &[I64]),
    RuntimeFuncSpec::new("rt_hlt", &[], &[I64]),
    RuntimeFuncSpec::new("rt_lgdt", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_lidt", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_ltr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_read_cr2", &[], &[I64]),
    RuntimeFuncSpec::new("rt_read_cr3", &[], &[I64]),
    RuntimeFuncSpec::new("rt_write_cr3", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_invlpg", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_read_msr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_write_msr", &[I64, I64], &[I64]),
    // =========================================================================
    // MMIO (memory-mapped I/O — Core tier for baremetal device drivers)
    // =========================================================================
    RuntimeFuncSpec::new("rt_mmio_read_u8", &[I64], &[I8]), // uint8_t: narrow return, uextend at the call site
    RuntimeFuncSpec::new("rt_ptr_read_u8", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_mmio_write_u8", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_mmio_read_u16", &[I64], &[I16]), // uint16_t
    RuntimeFuncSpec::new("rt_mmio_write_u16", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_mmio_read_u32", &[I64], &[I32]), // uint32_t
    RuntimeFuncSpec::new("rt_volatile_read_u8", &[I64], &[I8]), // uint8_t (C, Rust and freestanding lanes agree)
    RuntimeFuncSpec::new("rt_volatile_read_u16", &[I64], &[I16]), // uint16_t
    RuntimeFuncSpec::new("rt_volatile_read_u32", &[I64], &[I32]), // uint32_t
    RuntimeFuncSpec::new("rt_volatile_read_u64", &[I64], &[I64]), // uint64_t
    RuntimeFuncSpec::new("rt_volatile_write_u8", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_volatile_write_u16", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_volatile_write_u32", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_volatile_write_u64", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_mmio_write_u32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_mmio_read_u32", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_mmio_read_u64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_mmio_write_u32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_virtq_desc_write", &[I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dma_bytes_to_array", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_data_ptr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_ptr_write_bytes_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_memcpy", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_data_ptr_text", &[I64], &[I64]),
    // [u8] validation + checked-copy providers (runtime_native.c:9132 and the
    // Rust runtime collections.rs). Without these compiler-owned contracts the
    // generic dynamic-SFFI dispatcher fails closed with "no compiler-owned ABI
    // contract" before it can resolve the symbol from the runtime library.
    // The seed interpreter additionally registers Value-aware twins
    // (interpreter_extern/memory.rs) so packed/boxed arrays never cross the
    // raw-i64 marshalling boundary.
    RuntimeFuncSpec::new("rt_array_bytes_validate", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_bytes_copy_checked", &[I64, I64, I64], &[I64]),
    // Packed-backing probes consumed by std.nogc_sync_mut.sffi.file_bytes_typed
    // (typed_byte_basis / copy_typed_packed_bytes). Same seed-gap family as the
    // two contracts above: without a compiler-owned contract the JIT cannot
    // emit a direct runtime call, and the hybrid interp splice re-decodes the
    // packed `[u8]` into a boxed element array the twins reject (-22/-1), so
    // stdlib byte writes silently no-op under the seed.
    RuntimeFuncSpec::new("rt_array_bytes_basis_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_bytes_basis_ptr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_header_ptr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_set_len_known", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_set_len_known_text", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_bytes_u8_unchecked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_bytes_u8_data_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_is_byte_packed", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_bytes_u64_le_unchecked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_bytes_u8_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_bytes_u32_le_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_bytes_u64_le_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_bytes_u8_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_bytes_u8_push", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u32_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u32_unchecked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u32_data_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u32_push", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u32_push_known_at", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u32_push_known_data_at", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u32_store_known_data_at", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u32_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u64_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u64_unchecked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u64_data_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u64_data_at_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u64_raw_data_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_xor_sum_u64_data", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_xor_sum_u64_repeated_data", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_sum_f64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_dot_f64", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_u64_push", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u64_push_known_at", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u64_push_known_data_at", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u64_store_known_data_at", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_u64_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_i64_at", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_words_i64_set", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_words_byte_write_trap", &[], &[]),
    RuntimeFuncSpec::new("rt_trap_index_oob", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_trap_div_zero", &[I64], &[]),
    RuntimeFuncSpec::new("rt_trap_negative_exponent", &[], &[]),
    RuntimeFuncSpec::new("rt_typed_words_i64_push", &[I64, I64], &[I8]),
    // Packed `[f64]` lane: raw doubles in and out, raw i64 index.
    RuntimeFuncSpec::new("rt_array_new_with_cap_f64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_typed_f64_at", &[I64, I64], &[F64]),
    RuntimeFuncSpec::new("rt_typed_f64_set", &[I64, I64, F64], &[I8]),
    RuntimeFuncSpec::new("rt_typed_f64_push", &[I64, F64], &[I8]),
    RuntimeFuncSpec::new("rt_float_array_extend", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_float_array_numeric_input", &[I64, I64], &[F64]),
    RuntimeFuncSpec::new("rt_typed_f64_store_type_trap", &[], &[]),
    RuntimeFuncSpec::new("rt_memory_barrier", &[], &[]),
    RuntimeFuncSpec::new("rt_load_barrier", &[], &[]),
    RuntimeFuncSpec::new("rt_store_barrier", &[], &[]),
    RuntimeFuncSpec::new("rt_arm_virtq_base", &[], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_queue_base", &[], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_dma_base", &[], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_configure_queue", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtq_used_idx", &[], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtq_reset", &[], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtq_push_avail", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_wait_completion", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_status_u8", &[], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_prepare_read", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_read_sector_direct", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_read_prefix", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_read_hello_smf", &[], &[I64]),
    RuntimeFuncSpec::new("rt_arm_virtio_blk_sector_bytes", &[], &[I64]),
    RuntimeFuncSpec::new("rt_array_get_byte_raw", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_array_len_u32", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_array_get_byte_u32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_array_get_u16_le", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_array_get_u32_le", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_arm_array_append_bytes", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("arm_fs_exec_print_success_marker", &[], &[I64]),
    // =========================================================================
    // Async/concurrency operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_wait", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_new", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_await", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_is_ready", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_get_result", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_all", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_race", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_resolve", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_future_reject", &[I64], &[I64]),
    // Async state machine support (similar to generators)
    RuntimeFuncSpec::new("rt_async_get_state", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_async_set_state", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_async_get_ctx", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_async_mark_done", &[I64], &[]),
    RuntimeFuncSpec::new("rt_actor_spawn", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_actor_send", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_actor_stop", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_actor_try_send", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_actor_recv", &[], &[I64]),
    RuntimeFuncSpec::new("rt_actor_join", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_actor_reply", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_actor_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_actor_is_alive", &[I64], &[I64]),
    // =========================================================================
    // Channel operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_channel_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_channel_new_bounded", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_send", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_send_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_recv", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_recv_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_try_recv", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_try_recv_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_recv_timeout", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_close", &[I64], &[]),
    RuntimeFuncSpec::new("rt_channel_is_closed", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_channel_free", &[I64], &[]),
    // =========================================================================
    // Executor operations (thread pool / manual mode)
    // =========================================================================
    RuntimeFuncSpec::new("rt_executor_set_mode", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_executor_get_mode", &[], &[I64]),
    RuntimeFuncSpec::new("rt_executor_start", &[], &[]),
    RuntimeFuncSpec::new("rt_executor_set_workers", &[I64], &[]),
    RuntimeFuncSpec::new("rt_executor_poll", &[], &[I64]),
    RuntimeFuncSpec::new("rt_executor_poll_all", &[], &[I64]),
    RuntimeFuncSpec::new("rt_executor_pending_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_executor_shutdown", &[], &[]),
    RuntimeFuncSpec::new("rt_executor_is_manual", &[], &[I64]),
    RuntimeFuncSpec::new("rt_executor_current_task_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_fiber_enter_task_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_fiber_exit_task_id", &[I64], &[]),
    RuntimeFuncSpec::new("rt_fiber_current_task_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_current_task_id", &[], &[I64]),
    // =========================================================================
    // Async runtime scheduler (cooperative scheduling)
    // =========================================================================
    RuntimeFuncSpec::new("rt_async_spawn", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_async_schedule_await", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_async_run_until_complete", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_async_spawn_task", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_async_poll_tasks", &[], &[I64]),
    RuntimeFuncSpec::new("rt_async_current_task_id", &[], &[I64]),
    // =========================================================================
    // Isolated Thread operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_thread_spawn_isolated", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_spawn_isolated_with_args", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_join", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_is_done", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_error", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_thread_local_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_thread_local_get", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_local_set", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_thread_local_get_i64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_local_set_i64", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_thread_local_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_pool_submit", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_join", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_is_done", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_set_parallelism", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_get_parallelism", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_uses_global_fifo_queue", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_uses_work_stealing", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_safepoint", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_submitted_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_completed_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_pending_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_busy_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_blocked_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_create_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_try_submit_i64_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_task_status_i64_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_task_join_i64_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_task_release_i64_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_close_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_join_idle_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_outstanding_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_pending_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_running_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_completed_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_state_destroy_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_available_parallelism", &[], &[I64]),
    RuntimeFuncSpec::new("spl_thread_cpu_count", &[], &[I64]),
    RuntimeFuncSpec::new("spl_thread_create", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_thread_join", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_thread_detach", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_thread_current_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_acquire", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_generation", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_thread_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_cpu", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_validate", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_release", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_call_enter", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_cpu_affinity_avx2_call_exit", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_parser_mask_call_u8x32", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_parser_lexical_mask_call_u8x32", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_thread_sleep", &[I64], &[]),
    RuntimeFuncSpec::new("spl_thread_yield", &[], &[]),
    RuntimeFuncSpec::new("spl_mutex_create", &[], &[I64]),
    RuntimeFuncSpec::new("spl_mutex_lock", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_mutex_try_lock", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_mutex_unlock", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_mutex_destroy", &[I64], &[]),
    RuntimeFuncSpec::new("spl_condvar_create", &[], &[I64]),
    RuntimeFuncSpec::new("spl_condvar_wait", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_condvar_wait_timeout", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_condvar_signal", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_condvar_broadcast", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_condvar_destroy", &[I64], &[]),
    RuntimeFuncSpec::new("rt_thread_sleep", &[I64], &[]),
    RuntimeFuncSpec::new("rt_thread_sleep_ms", &[I64], &[]),
    RuntimeFuncSpec::new("rt_thread_yield", &[], &[]),
    // =========================================================================
    // Async I/O driver (epoll/kqueue/IOCP backend)
    // =========================================================================
    RuntimeFuncSpec::new("rt_driver_create", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_destroy", &[I64], &[]),
    RuntimeFuncSpec::new("rt_driver_submit_accept", &[I64, I64], &[I64]),
    // handle + address pointer/length + port
    RuntimeFuncSpec::new("rt_driver_submit_connect", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_recv", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_send", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_sendfile", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_read", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_write", &[I64, I64, I64, I64, I64], &[I64]),
    // handle + path pointer/length + flags + mode
    RuntimeFuncSpec::new("rt_driver_submit_open", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_close", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_fsync", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_timeout", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_submit_child_exit", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_flush", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_poll", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_poll_id", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_poll_result", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_poll_flags", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_poll_data", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_poll_data_len", &[I64, I64], &[I64]),
    // extern "C" fn -> bool (Rust async_driver_sffi.rs and C runtime.h alike):
    // I8, or the caller reads undefined RAX bits 8..63 (see
    // runtime_h_bool_returns_use_i8_abi).
    RuntimeFuncSpec::new("rt_driver_cancel", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_driver_backend_name", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_driver_supports_sendfile", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_driver_supports_zero_copy", &[I64], &[I8]),
    // =========================================================================
    // Generator operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_generator_new", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_generator_next", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_generator_get_state", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_generator_set_state", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_generator_store_slot", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_generator_load_slot", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_generator_get_ctx", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_generator_mark_done", &[I64], &[]),
    // =========================================================================
    // Interpreter bridge SFFI (for hybrid execution)
    // =========================================================================
    // rt_interp_call(func_name_ptr: i64, func_name_len: i64, argc: i64, argv: i64) -> i64
    RuntimeFuncSpec::new("rt_interp_call", &[I64, I64, I64, I64], &[I64]),
    // rt_interp_eval(expr_index: i64) -> i64
    RuntimeFuncSpec::new("rt_interp_eval", &[I64], &[I64]),
    // =========================================================================
    // Error handling
    // =========================================================================
    RuntimeFuncSpec::new("rt_function_not_found", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_method_not_found", &[I64, I64, I64, I64], &[I64]),
    // rt_value_not_callable(callee: RuntimeValue) -> RuntimeValue (never returns):
    // runtime refusal emitted by compile_indirect_call when rt_closure_func_ptr
    // answers NULL for the callee, instead of jumping through address zero.
    RuntimeFuncSpec::new("rt_value_not_callable", &[I64], &[I64]),
    // =========================================================================
    // Contract checking (Design by Contract)
    // =========================================================================
    // simple_contract_check(condition: i64, kind: i64, func_name_ptr: i64, func_name_len: i64)
    RuntimeFuncSpec::new("simple_contract_check", &[I64, I64, I64, I64], &[]),
    // simple_contract_check_msg(condition: i64, kind: i64, func_name_ptr: i64, func_name_len: i64, msg_ptr: i64, msg_len: i64)
    RuntimeFuncSpec::new("simple_contract_check_msg", &[I64, I64, I64, I64, I64, I64], &[]),
    // Contract violation object functions (CTR-050-054)
    // rt_contract_violation_new(kind: i64, func_name_ptr: i64, func_name_len: i64, msg_ptr: i64, msg_len: i64) -> RuntimeValue
    RuntimeFuncSpec::new("rt_contract_violation_new", &[I64, I64, I64, I64, I64], &[I64]),
    // rt_contract_violation_kind(violation: RuntimeValue) -> i64
    RuntimeFuncSpec::new("rt_contract_violation_kind", &[I64], &[I64]),
    // rt_contract_violation_func_name(violation: RuntimeValue) -> RuntimeValue (string)
    RuntimeFuncSpec::new("rt_contract_violation_func_name", &[I64], &[I64]),
    // rt_contract_violation_message(violation: RuntimeValue) -> RuntimeValue (string or NIL)
    RuntimeFuncSpec::new("rt_contract_violation_message", &[I64], &[I64]),
    // rt_is_contract_violation(value: RuntimeValue) -> i64 (1=yes, 0=no)
    RuntimeFuncSpec::new("rt_is_contract_violation", &[I64], &[I64]),
    // rt_contract_violation_free(violation: RuntimeValue)
    RuntimeFuncSpec::new("rt_contract_violation_free", &[I64], &[]),
    // =========================================================================
    // I/O operations (print, capture)
    // =========================================================================
    RuntimeFuncSpec::new("rt_print_str", &[I64, I64], &[]), // ptr, len
    RuntimeFuncSpec::new("rt_println_str", &[I64, I64], &[]), // ptr, len
    RuntimeFuncSpec::new("rt_eprint_str", &[I64, I64], &[]), // ptr, len
    RuntimeFuncSpec::new("rt_eprintln_str", &[I64, I64], &[]), // ptr, len
    RuntimeFuncSpec::new("rt_print_value", &[I64], &[]),    // RuntimeValue
    RuntimeFuncSpec::new("rt_value_print", &[I64], &[]),    // RuntimeValue alias
    RuntimeFuncSpec::new("print_raw", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_stdout_write", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_println_value", &[I64], &[]),  // RuntimeValue
    RuntimeFuncSpec::new("rt_value_println", &[I64], &[]),  // RuntimeValue alias
    RuntimeFuncSpec::new("rt_eprint_value", &[I64], &[]),   // RuntimeValue
    RuntimeFuncSpec::new("rt_eprintln_value", &[I64], &[]), // RuntimeValue
    RuntimeFuncSpec::new("rt_read_stdin_line", &[], &[I64]), // -> RuntimeValue (string)
    RuntimeFuncSpec::new("rt_stdin_read_line", &[], &[I64]), // -> RuntimeValue (string)
    RuntimeFuncSpec::new("rt_capture_stdout_start", &[], &[]),
    RuntimeFuncSpec::new("rt_capture_stderr_start", &[], &[]),
    // =========================================================================
    // Doctest I/O operations (file discovery)
    // =========================================================================
    RuntimeFuncSpec::new("doctest_read_file", &[I64], &[I64]), // path -> content (RuntimeValue)
    RuntimeFuncSpec::new("doctest_path_exists", &[I64], &[I64]), // path -> bool (RuntimeValue)
    RuntimeFuncSpec::new("doctest_is_file", &[I64], &[I64]),   // path -> bool (RuntimeValue)
    RuntimeFuncSpec::new("doctest_is_dir", &[I64], &[I64]),    // path -> bool (RuntimeValue)
    RuntimeFuncSpec::new("doctest_walk_directory", &[I64, I64, I64], &[I64]), // root, include, exclude -> array (RuntimeValue)
    RuntimeFuncSpec::new("doctest_path_has_extension", &[I64, I64], &[I64]),  // path, ext -> bool (RuntimeValue)
    RuntimeFuncSpec::new("doctest_path_contains", &[I64, I64], &[I64]),       // path, pattern -> bool (RuntimeValue)
    // =========================================================================
    // GPU work item identification
    // =========================================================================
    RuntimeFuncSpec::new("rt_gpu_global_id", &[I32], &[I64]), // dim -> id
    RuntimeFuncSpec::new("rt_gpu_local_id", &[I32], &[I64]),  // dim -> id
    RuntimeFuncSpec::new("rt_gpu_group_id", &[I32], &[I64]),  // dim -> id
    RuntimeFuncSpec::new("rt_gpu_global_size", &[I32], &[I64]), // dim -> size
    RuntimeFuncSpec::new("rt_gpu_local_size", &[I32], &[I64]), // dim -> size
    RuntimeFuncSpec::new("rt_gpu_num_groups", &[I32], &[I64]), // dim -> count
    // =========================================================================
    // GPU synchronization
    // =========================================================================
    RuntimeFuncSpec::new("rt_gpu_barrier", &[], &[]),      // () -> ()
    RuntimeFuncSpec::new("rt_gpu_mem_fence", &[I32], &[]), // scope -> ()
    // Torch scalar reductions use status/out so every f64 bit pattern remains
    // valid data. The output address is a native stack pointer encoded as I64.
    RuntimeFuncSpec::new("rt_torch_torchtensor_sum_checked", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_torch_torchtensor_mean_checked", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_torch_torchtensor_min_checked", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_torch_torchtensor_max_checked", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_torch_torchtensor_norm_checked", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_torch_torchtensor_det_checked", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_torch_torchtensor_std_checked", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_torch_torchtensor_var_checked", &[I64, I64], &[I32]),
    // =========================================================================
    // GPU atomic operations (i64)
    // =========================================================================
    RuntimeFuncSpec::new("rt_gpu_atomic_add_i64", &[I64, I64], &[I64]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_sub_i64", &[I64, I64], &[I64]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_xchg_i64", &[I64, I64], &[I64]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_cmpxchg_i64", &[I64, I64, I64], &[I64]), // ptr, expected, new -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_min_i64", &[I64, I64], &[I64]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_max_i64", &[I64, I64], &[I64]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_and_i64", &[I64, I64], &[I64]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_or_i64", &[I64, I64], &[I64]),  // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_xor_i64", &[I64, I64], &[I64]), // ptr, value -> old
    // =========================================================================
    // GPU atomic operations (u32)
    // =========================================================================
    RuntimeFuncSpec::new("rt_gpu_atomic_add_u32", &[I64, I32], &[I32]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_sub_u32", &[I64, I32], &[I32]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_xchg_u32", &[I64, I32], &[I32]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_cmpxchg_u32", &[I64, I32, I32], &[I32]), // ptr, expected, new -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_min_u32", &[I64, I32], &[I32]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_max_u32", &[I64, I32], &[I32]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_and_u32", &[I64, I32], &[I32]), // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_or_u32", &[I64, I32], &[I32]),  // ptr, value -> old
    RuntimeFuncSpec::new("rt_gpu_atomic_xor_u32", &[I64, I32], &[I32]), // ptr, value -> old
    // =========================================================================
    // GPU shared memory
    // =========================================================================
    RuntimeFuncSpec::new("rt_gpu_shared_alloc", &[I64], &[I64]), // size -> ptr
    RuntimeFuncSpec::new("rt_gpu_shared_reset", &[], &[]),       // () -> ()
    RuntimeFuncSpec::new("rt_host_gpu_lane_event", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_lane_reset", &[], &[]),
    RuntimeFuncSpec::new("rt_host_gpu_lane_event_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_lane_begin_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_lane_end_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_lane_last_lane", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_lane_last_phase", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_reset", &[], &[]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_emit", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_host_gpu_queue_emit_payload",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    // Native Draw IR queue packets carry their serialized payload across the
    // runtime boundary as a text pointer (the C facade owns the storage).
    RuntimeFuncSpec::new(
        "rt_host_gpu_queue_emit_payload_text",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_host_gpu_queue_drain", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_submit", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_complete", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_packet_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_submitted_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_completed_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_in_flight_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_last_status", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_last_backend_handle", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_last_device_time_us", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_last_payload_size", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_last_payload_hash", &[], &[I64]),
    RuntimeFuncSpec::new("rt_host_gpu_queue_last_payload_text", &[], &[I64]),
    // =========================================================================
    // GPU kernel launch
    // =========================================================================
    RuntimeFuncSpec::new("rt_gpu_launch", &[I64, I32, I32, I32, I32, I32, I32], &[I32]), // kernel, gx,gy,gz, lx,ly,lz -> status
    RuntimeFuncSpec::new("rt_gpu_launch_1d", &[I64, I32, I32], &[I32]), // kernel, global, local -> status
    // =========================================================================
    // Vulkan GPU backend operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_vk_available", &[], &[I32]), // () -> available (1=yes, 0=no)
    RuntimeFuncSpec::new("rt_vk_device_create", &[], &[I64]), // () -> device_handle
    RuntimeFuncSpec::new("rt_vk_device_create_for_window", &[I64], &[I64]), // window_handle -> device_handle
    RuntimeFuncSpec::new("rt_vk_device_free", &[I64], &[I32]), // device_handle -> status
    RuntimeFuncSpec::new("rt_vk_device_sync", &[I64], &[I32]), // device_handle -> status
    RuntimeFuncSpec::new("rt_vk_buffer_alloc", &[I64, I64], &[I64]), // device_handle, size -> buffer_handle
    RuntimeFuncSpec::new("rt_vk_buffer_free", &[I64], &[I32]), // buffer_handle -> status
    RuntimeFuncSpec::new("rt_vk_buffer_upload", &[I64, I64, I64], &[I32]), // buffer_handle, data_ptr, size -> status
    RuntimeFuncSpec::new("rt_vk_buffer_download", &[I64, I64, I64], &[I32]), // buffer_handle, data_ptr, size -> status
    RuntimeFuncSpec::new("rt_vk_kernel_compile", &[I64, I64, I64], &[I64]), // device_handle, spirv_ptr, spirv_len -> pipeline_handle
    RuntimeFuncSpec::new("rt_vk_kernel_free", &[I64], &[I32]),              // pipeline_handle -> status
    RuntimeFuncSpec::new(
        "rt_vk_kernel_launch",
        &[I64, I64, I64, I32, I32, I32, I32, I32, I32],
        &[I32],
    ), // pipeline, buffers_ptr, count, gx,gy,gz, lx,ly,lz -> status
    RuntimeFuncSpec::new("rt_vk_kernel_launch_1d", &[I64, I64, I64, I32], &[I32]), // pipeline, buffers_ptr, count, global_size -> status
    // =========================================================================
    // Vulkan Graphics Pipeline operations
    // =========================================================================
    // Render Pass
    RuntimeFuncSpec::new("rt_vk_render_pass_create_simple", &[I64, I32], &[I64]), // device, color_format -> handle
    RuntimeFuncSpec::new("rt_vk_render_pass_create_with_depth", &[I64, I32, I32], &[I64]), // device, color_format, depth_format -> handle
    RuntimeFuncSpec::new("rt_vk_render_pass_free", &[I64], &[I32]),                        // handle -> status
    RuntimeFuncSpec::new("rt_vk_render_pass_get_color_format", &[I64], &[I32]),            // handle -> format
    // Shader Module
    RuntimeFuncSpec::new("rt_vk_shader_module_create", &[I64, I64, I64], &[I64]), // device, spirv_ptr, spirv_len -> handle
    RuntimeFuncSpec::new("rt_vk_shader_module_free", &[I64], &[I32]),             // handle -> status
    // Graphics Pipeline
    RuntimeFuncSpec::new(
        "rt_vk_graphics_pipeline_create",
        &[I64, I64, I64, I64, I32, I32],
        &[I64],
    ), // device, rp, vert, frag, w, h -> handle
    RuntimeFuncSpec::new("rt_vk_graphics_pipeline_free", &[I64], &[I32]), // handle -> status
    // Framebuffer
    RuntimeFuncSpec::new("rt_vk_framebuffer_create", &[I64, I64, I64, I32, I32], &[I64]), // device, rp, view, w, h -> handle
    RuntimeFuncSpec::new(
        "rt_vk_framebuffer_create_for_swapchain",
        &[I64, I64, I64, I64, I32],
        &[I32],
    ), // device, rp, sc, out, max -> count
    RuntimeFuncSpec::new("rt_vk_framebuffer_free", &[I64], &[I32]),                       // handle -> status
    RuntimeFuncSpec::new("rt_vk_framebuffer_get_dimensions", &[I64, I64, I64], &[I32]), // handle, w_ptr, h_ptr -> status
    // =========================================================================
    // Vulkan Image operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_vk_image_create_2d", &[I64, I32, I32, I32, I32], &[I64]), // device, w, h, fmt, usage -> handle
    RuntimeFuncSpec::new("rt_vk_image_free", &[I64], &[I32]),                          // handle -> status
    RuntimeFuncSpec::new("rt_vk_image_upload", &[I64, I64, I64], &[I32]),              // handle, data, len -> status
    RuntimeFuncSpec::new("rt_vk_image_download", &[I64, I64, I64], &[I32]),            // handle, data, len -> status
    RuntimeFuncSpec::new("rt_vk_image_get_view", &[I64], &[I64]),                      // handle -> view
    RuntimeFuncSpec::new("rt_vk_sampler_create", &[I64, I32, I32], &[I64]), // device, filter, addr_mode -> handle
    RuntimeFuncSpec::new("rt_vk_sampler_free", &[I64], &[I32]),             // handle -> status
    // =========================================================================
    // Vulkan Command Buffer operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_vk_command_buffer_begin", &[I64], &[I64]), // device -> handle
    RuntimeFuncSpec::new("rt_vk_command_buffer_end", &[I64], &[I32]),   // cmd -> status
    RuntimeFuncSpec::new("rt_vk_command_buffer_submit", &[I64], &[I32]), // cmd -> status
    RuntimeFuncSpec::new("rt_vk_command_buffer_free", &[I64], &[I32]),  // cmd -> status
    RuntimeFuncSpec::new(
        "rt_vk_cmd_begin_render_pass",
        &[I64, I64, I64, F64, F64, F64, F64],
        &[I32],
    ), // cmd, rp, fb, r, g, b, a -> status
    RuntimeFuncSpec::new("rt_vk_cmd_end_render_pass", &[I64], &[I32]),  // cmd -> status
    RuntimeFuncSpec::new("rt_vk_cmd_bind_pipeline", &[I64, I64], &[I32]), // cmd, pipeline -> status
    RuntimeFuncSpec::new("rt_vk_cmd_bind_vertex_buffer", &[I64, I64, I32], &[I32]), // cmd, buffer, binding -> status
    RuntimeFuncSpec::new("rt_vk_cmd_bind_index_buffer", &[I64, I64, I32], &[I32]), // cmd, buffer, index_type -> status
    RuntimeFuncSpec::new("rt_vk_cmd_draw", &[I64, I32, I32, I32, I32], &[I32]), // cmd, vert, inst, first_vert, first_inst -> status
    RuntimeFuncSpec::new("rt_vk_cmd_draw_indexed", &[I64, I32, I32, I32, I32, I32], &[I32]), // cmd, idx, inst, first_idx, vert_off, first_inst -> status
    RuntimeFuncSpec::new("rt_vk_cmd_set_viewport", &[I64, F64, F64, F64, F64], &[I32]), // cmd, x, y, w, h -> status
    RuntimeFuncSpec::new("rt_vk_cmd_set_scissor", &[I64, I32, I32, I32, I32], &[I32]),  // cmd, x, y, w, h -> status
    // Metal GPU backend operations
    RuntimeFuncSpec::new("rt_metal_init", &[], &[I64]),
    RuntimeFuncSpec::new("rt_metal_is_available", &[], &[I64]),
    RuntimeFuncSpec::new("rt_metal_device_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_metal_device_name", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_device_memory", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_device", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_device", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_alloc_buffer", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_free_buffer", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_buffer_upload", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_buffer_download", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_compile_shader", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_shader", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_compute_pipeline", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_pipeline", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_metal_dispatch_compute",
        &[I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_metal_create_render_pipeline", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_render_pipeline", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_texture", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_free_texture", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_begin_render_pass", &[I64, I64, F64, F64, F64, F64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_end_render_pass", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_draw_indexed", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_draw_primitives", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_command_queue", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_command_queue", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_command_buffer", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_command_buffer", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_commit_command_buffer", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_wait_completed", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_compute_encoder", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_end_compute_encoder", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_compute_encoder", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_set_buffer", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_set_bytes", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_get_last_error", &[], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_sampler", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_sampler", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_set_viewport", &[I64, F64, F64, F64, F64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_set_scissor", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_swapchain", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_destroy_swapchain", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_present", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_metal_run_blit_frame",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_metal_run_compute_frame",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_metal_buffer_upload_raw", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_buffer_download_raw", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_compile_shader_raw", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_load_library_raw", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_create_compute_pipeline_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_set_bytes_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_directx_execute_readback_checked",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_directx_hardware_adapter_identity", &[], &[I64]),
    RuntimeFuncSpec::new("rt_directx_submission_submit", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_submission_poll", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_submission_complete", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_submission_retire", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_submission_abandon", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_submission_readback_pixel", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_create_fence", &[], &[I64]),
    RuntimeFuncSpec::new("rt_directx_wait_fence", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_destroy_fence", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_timestamp_queries_supported", &[], &[I64]),
    RuntimeFuncSpec::new("rt_directx_create_timestamp_query", &[], &[I64]),
    RuntimeFuncSpec::new("rt_directx_begin_timestamp_query", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_end_timestamp_query", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_resolve_timestamp_ns", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_destroy_timestamp_query", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_directx_scale_timestamp_ns", &[I64, I64, I64, I64], &[I64]),
    // =========================================================================
    // Parallel iterator operations (#415)
    // =========================================================================
    // rt_par_map(input_ptr, input_len, closure_ptr, backend) -> result_ptr
    RuntimeFuncSpec::new("rt_par_map", &[I64, I64, I64, I32], &[I64]),
    // rt_par_reduce(input_ptr, input_len, initial, closure_ptr, backend) -> result
    RuntimeFuncSpec::new("rt_par_reduce", &[I64, I64, I64, I64, I32], &[I64]),
    // rt_par_filter(input_ptr, input_len, predicate_ptr, backend) -> result_ptr
    RuntimeFuncSpec::new("rt_par_filter", &[I64, I64, I64, I32], &[I64]),
    // rt_par_for_each(input_ptr, input_len, closure_ptr, backend) -> ()
    RuntimeFuncSpec::new("rt_par_for_each", &[I64, I64, I64, I32], &[]),
    // =========================================================================
    // TCP networking operations
    // =========================================================================
    // native_tcp_bind(addr_ptr: i64, addr_len: i64) -> (handle: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_bind", &[I64, I64], &[I64, I64]),
    // native_tcp_accept(handle: i64) -> (stream_handle: i64, peer_addr_ptr: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_accept", &[I64], &[I64, I64, I64]),
    // native_tcp_connect(addr_ptr: i64, addr_len: i64) -> (handle: i64, local_addr_ptr: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_connect", &[I64, I64], &[I64, I64, I64]),
    // native_tcp_connect_timeout(addr_ptr: i64, addr_len: i64, timeout_ns: i64) -> (handle: i64, local_addr_ptr: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_connect_timeout", &[I64, I64, I64], &[I64, I64, I64]),
    // native_tcp_read(handle: i64, buf_ptr: i64, buf_len: i64) -> (bytes_read: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_read", &[I64, I64, I64], &[I64, I64]),
    // native_tcp_write(handle: i64, data_ptr: i64, data_len: i64) -> (bytes_written: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_write", &[I64, I64, I64], &[I64, I64]),
    // native_tcp_flush(handle: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_tcp_flush", &[I64], &[I64]),
    // native_tcp_shutdown(handle: i64, how: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_tcp_shutdown", &[I64, I64], &[I64]),
    // native_tcp_close(handle: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_tcp_close", &[I64], &[I64]),
    // native_tcp_set_backlog(handle: i64, backlog: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_tcp_set_backlog", &[I64, I64], &[I64]),
    // native_tcp_set_nodelay(handle: i64, nodelay: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_tcp_set_nodelay", &[I64, I64], &[I64]),
    // native_tcp_set_keepalive(handle: i64, keepalive_ns: i64) -> error_code: i64 (0 = disabled, >0 = enabled with timeout)
    RuntimeFuncSpec::new("native_tcp_set_keepalive", &[I64, I64], &[I64]),
    // native_tcp_set_read_timeout(handle: i64, timeout_ns: i64) -> error_code: i64 (0 = no timeout)
    RuntimeFuncSpec::new("native_tcp_set_read_timeout", &[I64, I64], &[I64]),
    // native_tcp_set_write_timeout(handle: i64, timeout_ns: i64) -> error_code: i64 (0 = no timeout)
    RuntimeFuncSpec::new("native_tcp_set_write_timeout", &[I64, I64], &[I64]),
    // native_tcp_get_nodelay(handle: i64) -> (nodelay: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_get_nodelay", &[I64], &[I64, I64]),
    // native_tcp_peek(handle: i64, buf_ptr: i64, buf_len: i64) -> (bytes_peeked: i64, error_code: i64)
    RuntimeFuncSpec::new("native_tcp_peek", &[I64, I64, I64], &[I64, I64]),
    // rt_io_tcp_read_exact(handle: i64, size: i64) -> [u8]
    RuntimeFuncSpec::new("rt_io_tcp_read_exact", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_read_exact_len", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_drain_line", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_write_text_read_exact_len", &[I64, I64], &[I64]),
    // rt_io_tcp_socket_create(family: i64) -> fd: i64
    RuntimeFuncSpec::new("rt_io_tcp_socket_create", &[I64], &[I64]),
    // TCP scalar status functions use the same bool ABI in C, Rust, and Simple.
    RuntimeFuncSpec::new("rt_io_tcp_set_reuseaddr", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_set_reuseport", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_set_nonblocking", &[I64, I8], &[I8]),
    // Canonical Pure-Simple public ABI plus primitive-only hosted shims.
    RuntimeFuncSpec::new("rt_socket_set_nonblocking", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_socket_nonblock_prepare", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_socket_nonblock_commit", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_socket_nonblock_mask", &[], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_set_nodelay", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_bind_fd", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_listen", &[I64, I64], &[I8]),
    // rt_io_tcp_accept(fd: i64) -> client_fd: i64
    RuntimeFuncSpec::new("rt_io_tcp_accept", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_accept_timeout", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_bind", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_connect", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_connect_poll", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_connect_start", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_connect_timeout", &[I64, I64], &[I64]),
    // rt_io_tcp_read(fd: i64, size: i64) -> array_ptr: i64
    RuntimeFuncSpec::new("rt_io_tcp_read", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_read_line", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_local_addr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_peer_addr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_write", &[I64, I64], &[I64]),
    // rt_io_tcp_write_text(fd: i64, data_ptr: i64) -> bytes_written: i64
    RuntimeFuncSpec::new("rt_io_tcp_write_text", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_tcp_flush", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_close", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_set_read_timeout", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_set_write_timeout", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_shutdown", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_tcp_probe_peer", &[I64], &[I64]),
    // TLS client/server/info (TODO 1446 wave 3; 3-way verified)
    RuntimeFuncSpec::new("rt_tls_client_connect", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_client_connect_with_sni", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_tls_client_connect_address_with_sni_timeout",
        &[I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_tls_client_upgrade_tcp", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_client_write", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_client_write_timeout", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_client_read_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_client_read_timeout_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_tls_client_read_bytes_timeout_checked",
        &[I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_tls_client_close", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_tls_engine_config_server", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_config_client", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_config_free", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_tls_engine_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_free", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_tls_engine_feed", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_take", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_read", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_write", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_finish", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_tls_engine_number", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_engine_name", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_create", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_create_on", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_accept", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_upgrade_tcp", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_write", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_write_bytes", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_read_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_server_close_connection", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_tls_server_shutdown", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_tls_get_protocol_version", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_get_cipher_suite", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_get_negotiated_alpn", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_is_handshake_complete", &[I64], &[I64]),
    // rt_event_loop_create() -> epfd: i64
    RuntimeFuncSpec::new("rt_event_loop_create", &[], &[I64]),
    // rt_event_loop_register(epfd: i64, fd: i64, interest: i64, token: i64, edge: i64) -> ok: i64
    RuntimeFuncSpec::new("rt_event_loop_register", &[I64, I64, I64, I64, I64], &[I64]),
    // rt_event_loop_poll(epfd: i64, max_events: i64, timeout_ms: i64) -> ready count: i64 (fd/ready/token via rt_event_loop_poll_get_*)
    RuntimeFuncSpec::new("rt_event_loop_poll", &[I64, I64, I64], &[I64]),
    // rt_event_loop_poll_get_fd(index: i64) -> fd: i64
    RuntimeFuncSpec::new("rt_event_loop_poll_get_fd", &[I64], &[I64]),
    // rt_event_loop_poll_get_ready(index: i64) -> ready: i64 (0=Read, 1=Write, 2=ReadWrite)
    RuntimeFuncSpec::new("rt_event_loop_poll_get_ready", &[I64], &[I64]),
    // rt_event_loop_poll_get_token(index: i64) -> token: i64
    RuntimeFuncSpec::new("rt_event_loop_poll_get_token", &[I64], &[I64]),
    // hosted_win32 bounded event ring + raw HWND accessors
    RuntimeFuncSpec::new("rt_win32_window_raw_hwnd", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_win32_event_poll", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_win32_event_wparam", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_win32_event_lparam", &[I64], &[I64]),
    // =========================================================================
    // UDP networking operations
    // =========================================================================
    // native_udp_bind(addr_ptr: i64, addr_len: i64) -> (handle: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_bind", &[I64, I64], &[I64, I64]),
    // native_udp_connect(handle: i64, addr_ptr: i64, addr_len: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_connect", &[I64, I64, I64], &[I64]),
    // native_udp_recv_from(handle: i64, buf_ptr: i64, buf_len: i64) -> (bytes_recv: i64, peer_addr_ptr: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_recv_from", &[I64, I64, I64], &[I64, I64, I64]),
    // native_udp_recv(handle: i64, buf_ptr: i64, buf_len: i64) -> (bytes_recv: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_recv", &[I64, I64, I64], &[I64, I64]),
    // native_udp_send_to(handle: i64, data_ptr: i64, data_len: i64, addr_ptr: i64, addr_len: i64) -> (bytes_sent: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_send_to", &[I64, I64, I64, I64, I64], &[I64, I64]),
    // native_udp_send(handle: i64, data_ptr: i64, data_len: i64) -> (bytes_sent: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_send", &[I64, I64, I64], &[I64, I64]),
    // native_udp_peek_from(handle: i64, buf_ptr: i64, buf_len: i64) -> (bytes_peeked: i64, peer_addr_ptr: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_peek_from", &[I64, I64, I64], &[I64, I64, I64]),
    // native_udp_peek(handle: i64, buf_ptr: i64, buf_len: i64) -> (bytes_peeked: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_peek", &[I64, I64, I64], &[I64, I64]),
    // native_udp_peer_addr(handle: i64) -> (addr_ptr: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_peer_addr", &[I64], &[I64, I64]),
    // native_udp_set_broadcast(handle: i64, broadcast: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_set_broadcast", &[I64, I64], &[I64]),
    // native_udp_set_multicast_loop(handle: i64, on: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_set_multicast_loop", &[I64, I64], &[I64]),
    // native_udp_set_multicast_ttl(handle: i64, ttl: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_set_multicast_ttl", &[I64, I64], &[I64]),
    // native_udp_set_ttl(handle: i64, ttl: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_set_ttl", &[I64, I64], &[I64]),
    // native_udp_set_read_timeout(handle: i64, timeout_ns: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_set_read_timeout", &[I64, I64], &[I64]),
    // native_udp_set_write_timeout(handle: i64, timeout_ns: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_set_write_timeout", &[I64, I64], &[I64]),
    // native_udp_get_broadcast(handle: i64) -> (broadcast: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_get_broadcast", &[I64], &[I64, I64]),
    // native_udp_get_ttl(handle: i64) -> (ttl: i64, error_code: i64)
    RuntimeFuncSpec::new("native_udp_get_ttl", &[I64], &[I64, I64]),
    // native_udp_join_multicast_v4(handle: i64, multiaddr: i64, interface: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_join_multicast_v4", &[I64, I64, I64], &[I64]),
    // native_udp_leave_multicast_v4(handle: i64, multiaddr: i64, interface: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_leave_multicast_v4", &[I64, I64, I64], &[I64]),
    // native_udp_join_multicast_v6(handle: i64, multiaddr_ptr: i64, interface: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_join_multicast_v6", &[I64, I64, I64], &[I64]),
    // native_udp_leave_multicast_v6(handle: i64, multiaddr_ptr: i64, interface: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_leave_multicast_v6", &[I64, I64, I64], &[I64]),
    // native_udp_close(handle: i64) -> error_code: i64
    RuntimeFuncSpec::new("native_udp_close", &[I64], &[I64]),
    // Simple-facing UDP RuntimeValue contracts. Complex results are one
    // RuntimeValue handle; boolean providers use the exact i8 ABI.
    RuntimeFuncSpec::new("rt_io_udp_bind", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_udp_close", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_udp_connect", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_udp_local_addr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_udp_join_multicast", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_udp_leave_multicast", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_io_udp_recv", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_udp_recv_from", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_udp_send", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_udp_send_to", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_udp_set_broadcast", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_io_udp_set_multicast_loop", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_io_udp_set_nonblocking", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_io_udp_set_read_timeout", &[I64, I64], &[I8]),
    // =========================================================================
    // HTTP networking operations
    // =========================================================================
    // native_http_send(request_ptr: i64, timeout_ns: i64) -> (response_ptr: i64, error_code: i64)
    RuntimeFuncSpec::new("native_http_send", &[I64, I64], &[I64, I64]),
    // Lossless runtime-value tuple: status, reason, raw headers, body bytes, transport error.
    RuntimeFuncSpec::new("rt_http_request_v2", &[I64, I64, I64, I64, I64], &[I64]),
    // Retained WinHTTP stream: raw tuple carriers, unboxed scalar lease/counts.
    RuntimeFuncSpec::new("rt_win_https_stream_open_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_win_https_stream_read_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_win_https_stream_close_v1", &[I64], &[I8]),
    // =========================================================================
    // Coverage instrumentation operations
    // =========================================================================
    // rt_coverage_decision_probe(decision_id: u32, result: bool, file: *const i8, line: u32, column: u32) -> ()
    RuntimeFuncSpec::new("rt_coverage_decision_probe", &[I32, I8, I64, I32, I32], &[]),
    // rt_coverage_condition_probe(decision_id: u32, condition_id: u32, result: bool, file: *const i8, line: u32, column: u32) -> ()
    RuntimeFuncSpec::new("rt_coverage_condition_probe", &[I32, I32, I8, I64, I32, I32], &[]),
    // rt_coverage_path_probe(path_id: u32, block_id: u32) -> ()
    RuntimeFuncSpec::new("rt_coverage_path_probe", &[I32, I32], &[]),
    // rt_coverage_path_finalize(path_id: u32) -> ()
    RuntimeFuncSpec::new("rt_coverage_path_finalize", &[I32], &[]),
    // rt_coverage_dump_sdn() -> *mut i8
    RuntimeFuncSpec::new("rt_coverage_dump_sdn", &[], &[I64]),
    RuntimeFuncSpec::new("rt_coverage_dump_sdn_cstr", &[], &[I64]),
    // rt_coverage_free_sdn(ptr: *mut i8) -> ()
    RuntimeFuncSpec::new("rt_coverage_free_sdn", &[I64], &[]),
    // rt_coverage_clear() -> ()
    RuntimeFuncSpec::new("rt_coverage_clear", &[], &[]),
    // rt_coverage_enable() -> ()
    RuntimeFuncSpec::new("rt_coverage_enable", &[], &[]),
    // rt_coverage_enabled() -> bool
    RuntimeFuncSpec::new("rt_coverage_enabled", &[], &[I8]),
    // rt_coverage_enable_timed() -> ()
    RuntimeFuncSpec::new("rt_coverage_enable_timed", &[], &[]),
    // =========================================================================
    // Performance measurement operations
    // =========================================================================
    // rt_perf_clock_ns() -> i64
    RuntimeFuncSpec::new("rt_perf_clock_ns", &[], &[I64]),
    // rt_perf_rdtsc() -> i64
    RuntimeFuncSpec::new("rt_perf_rdtsc", &[], &[I64]),
    // rt_perf_cycles_to_ns(cycles: i64, freq_mhz: i64) -> i64
    RuntimeFuncSpec::new("rt_perf_cycles_to_ns", &[I64, I64], &[I64]),
    // rt_perf_enable() -> ()
    RuntimeFuncSpec::new("rt_perf_enable", &[], &[]),
    // rt_perf_enabled() -> bool
    RuntimeFuncSpec::new("rt_perf_enabled", &[], &[I8]),
    // rt_perf_region_enter(region_id: u32, file: *const i8, line: u32) -> ()
    RuntimeFuncSpec::new("rt_perf_region_enter", &[I32, I64, I32], &[]),
    // rt_perf_region_exit(region_id: u32, file: *const i8, line: u32) -> ()
    RuntimeFuncSpec::new("rt_perf_region_exit", &[I32, I64, I32], &[]),
    // rt_perf_dump_sdn() -> *mut i8
    RuntimeFuncSpec::new("rt_perf_dump_sdn", &[], &[I64]),
    // rt_perf_free_sdn(ptr: *mut i8) -> ()
    RuntimeFuncSpec::new("rt_perf_free_sdn", &[I64], &[]),
    // rt_perf_clear() -> ()
    RuntimeFuncSpec::new("rt_perf_clear", &[], &[]),
    // =========================================================================
    // SFFI Object System (object-based SFFI for extern class)
    // =========================================================================
    // Type registration: rt_sffi_type_register(name_ptr, name_len, vtable_ptr) -> type_id
    RuntimeFuncSpec::new("rt_sffi_type_register", &[I64, I64, I64], &[I64]),
    // Object creation: rt_sffi_new(type_id) -> RuntimeValue (FfiObject)
    RuntimeFuncSpec::new("rt_sffi_new", &[I64], &[I64]),
    // Object destruction: rt_sffi_drop(obj) -> bool (success)
    RuntimeFuncSpec::new("rt_sffi_drop", &[I64], &[I8]),
    // Type introspection: rt_sffi_type_id(obj) -> type_id
    RuntimeFuncSpec::new("rt_sffi_type_id", &[I64], &[I64]),
    // Type name: rt_sffi_type_name(obj) -> RuntimeValue (string)
    RuntimeFuncSpec::new("rt_sffi_type_name", &[I64], &[I64]),
    // Method call: rt_sffi_call_method(obj, name_ptr, name_len, argc, argv_ptr) -> RuntimeValue
    RuntimeFuncSpec::new("rt_sffi_call_method", &[I64, I64, I64, I64, I64], &[I64]),
    // Method check: rt_sffi_has_method(obj, name_ptr, name_len) -> bool
    RuntimeFuncSpec::new("rt_sffi_has_method", &[I64, I64, I64], &[I8]),
    // Object clone: rt_sffi_clone(obj) -> RuntimeValue (cloned FfiObject)
    RuntimeFuncSpec::new("rt_sffi_clone", &[I64], &[I64]),
    // Object-based SFFI - new object creation
    // rt_sffi_object_new(type_id, handle, vtable_ptr) -> RuntimeValue
    RuntimeFuncSpec::new("rt_sffi_object_new", &[I64, I64, I64], &[I64]),
    // rt_sffi_object_free(obj) -> bool
    RuntimeFuncSpec::new("rt_sffi_object_free", &[I64], &[I8]),
    // rt_sffi_object_call_method(obj, method_name_ptr, method_name_len, argc, argv) -> RuntimeValue
    RuntimeFuncSpec::new("rt_sffi_object_call_method", &[I64, I64, I64, I64, I64], &[I64]),
    // rt_sffi_object_has_method(obj, method_name_ptr, method_name_len) -> bool
    RuntimeFuncSpec::new("rt_sffi_object_has_method", &[I64, I64, I64], &[I8]),
    // rt_sffi_object_type_id(obj) -> type_id
    RuntimeFuncSpec::new("rt_sffi_object_type_id", &[I64], &[I64]),
    // rt_sffi_object_type_name(obj) -> RuntimeValue (string)
    RuntimeFuncSpec::new("rt_sffi_object_type_name", &[I64], &[I64]),
    // =========================================================================
    // Process execution
    // =========================================================================
    // Native libsimple_runtime.a process functions take (cmd_ptr, cmd_len, args: SplArray ptr).
    // These three real signatures are (cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) —
    // the arity here MUST be 3, matching rt_process_spawn_async below, or the cranelift call
    // site drops cmd_len and shifts args into the wrong register (see bug: exit_group(-8)
    // crash on `simple -c` when the driver self-exec-guard shells out via rt_process_run).
    RuntimeFuncSpec::new("rt_process_run", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_inherit", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_execute", &[I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_process_run_timeout", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_bounded", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_bounded_bytes", &[I64, I64, I64, I64, I64], &[I64]),
    // Owned-process receipt ABI, backed by src/runtime/runtime_process_owned.c.
    // Lost together with that C file in the tree-wipe restore ae55a746719; without
    // this spec resolve_runtime_func drops whole modules to the interpreter.
    RuntimeFuncSpec::new("rt_process_run_owned_bounded_value", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_owned_observed_bounded_value", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_run_owned_contained_bounded_v2_value",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_process_owned_v2_set_pending_limits",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_process_owned_v2_last_receipt_value", &[], &[I64]),
    // Owned-process V3 opaque adapter.  `text` command expands to (ptr, len),
    // so the Simple six-argument start declaration has a seven-word native
    // call signature.  All projections return runtime-owned i64/byte arrays;
    // no token halves, PID, or start identity cross this boundary.
    RuntimeFuncSpec::new(
        "rt_process_owned_v3_start_value",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_process_owned_v3_poll_value", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_v3_input_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_v3_cancel_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_v3_result_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_v3_collect_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_v3_release_value", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_process_owned_v3_capabilities_value", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_v3_set_capture_limits_value", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_v3_observation_value", &[I64], &[I64]),
    // Length-safe owned executable pinning. The path text expands to
    // (ptr,len); the digest is a runtime-owned byte-array handle.
    RuntimeFuncSpec::new("rt_process_pin_executable_owned_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_close_pinned_executable_owned_value", &[I64], &[I32]),
    RuntimeFuncSpec::new("rt_process_pinned_executable_sha256_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_pinned_executable_producer_sha256_value", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_owned_v3_start_pinned_value",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_sosix_darwin_snapshot_v1_capabilities_value", &[], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_darwin_snapshot_v1_start_value", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_darwin_bound_image_v1_start_value", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_darwin_snapshot_v1_poll_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_darwin_snapshot_v1_cancel_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_darwin_snapshot_v1_output_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_darwin_snapshot_v1_ack_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_capabilities_value", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_pin_cwd_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_cwd_digest_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_close_cwd_value", &[I64], &[I32]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserved_matches_value", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserve_value", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserved_state_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserved_start_pinned_value", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v5_reserved_start_admitted_value", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_observation_v6_reserved_start_deferred_admitted_value",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_process_observation_v6_reserved_poll_launch_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserved_observe_value", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserved_ack_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserved_confirm_release_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_reserved_abandon_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_start_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_start_pinned_value", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_poll_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_cancel_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_collect_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_observation_v4_ack_collect_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_inspection_v1_start_pinned_value", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_inspection_v1_input_receipt_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_pin_executable", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_close_pinned_executable", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_process_spawn_pinned_piped", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_directory_pair_open_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_directory_pair_revalidate_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_directory_pair_snapshot_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sosix_directory_pair_close_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_fork_parent_user_cpu_micros", &[], &[I64]),
    RuntimeFuncSpec::new("rt_fork_parent_system_cpu_micros", &[], &[I64]),
    RuntimeFuncSpec::new("rt_fork_parent_peak_rss_bytes", &[], &[I64]),
    // rt_process_is_running(pid) -> bool
    RuntimeFuncSpec::new("rt_process_is_running", &[I64], &[I8]),
    // rt_process_wait(pid, timeout_ms) -> exit_code
    RuntimeFuncSpec::new("rt_process_wait", &[I64, I64], &[I64]),
    // rt_process_kill(pid) -> bool
    RuntimeFuncSpec::new("rt_process_kill", &[I64], &[I8]),
    // rt_process_spawn_async(cmd_ptr, cmd_len, args) -> pid (i64)
    RuntimeFuncSpec::new("rt_process_spawn_async", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_async_value", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_guarded", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_inherit", &[], &[I64]),
    // rt_process_run_with_limits(cmd_ptr, cmd_len, args, timeout_ms, memory_bytes,
    //                            cpu_seconds, max_fds, max_procs) -> RuntimeValue
    // Must match the Rust definition in
    // runtime/src/value/sffi/env_process.rs:1269 exactly — an under-declared arity
    // hands the callee garbage registers for the missing parameters.
    RuntimeFuncSpec::new(
        "rt_process_run_with_limits",
        &[I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    // rt_process_exists(pid) -> bool
    RuntimeFuncSpec::new("rt_process_exists", &[I64], &[I8]),
    // Session-owned process tree family (src/runtime/runtime_process_tree.c)
    RuntimeFuncSpec::new("rt_process_tree_support", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_session", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_session_wait", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_session_is_running", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_kill_session", &[I64, I32], &[I64]),
    RuntimeFuncSpec::new("rt_process_kill_tree", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_proc_start_time", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_child_set_pdeathsig", &[I32], &[I64]),
    // Hosted signal/atexit hooks (runtime_hosted_signal.c == simple-runtime == simple_core/lib)
    RuntimeFuncSpec::new("rt_signal_install", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_signal_check", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_atexit_install", &[], &[I64]),
    RuntimeFuncSpec::new("rt_atexit_check", &[], &[I64]),
    // rt_getpid() -> process id
    RuntimeFuncSpec::new("rt_getpid", &[], &[I64]),
    // rt_getppid() -> parent process id (0 = unknown)
    RuntimeFuncSpec::new("rt_getppid", &[], &[I64]),
    // rt_parent_watchdog_start(expected_ppid, interval_ms) -> 1 started, 0 not, -1 parent gone
    RuntimeFuncSpec::new("rt_parent_watchdog_start", &[I64, I64], &[I64]),
    // rt_system_cpu_count() -> host logical CPU count (>= 1)
    RuntimeFuncSpec::new("rt_system_cpu_count", &[], &[I64]),
    // =========================================================================
    // CLI SFFI functions (for Simple-based CLI)
    // =========================================================================
    // Version and help
    RuntimeFuncSpec::new("rt_cli_version", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cli_print_help", &[], &[]),
    RuntimeFuncSpec::new("rt_cli_print_version", &[], &[]),
    RuntimeFuncSpec::new("rt_cli_arg_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cli_arg_at", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_get_args", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cli_file_exists", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_cli_read_file", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_exit", &[I64], &[]),
    // Code execution
    RuntimeFuncSpec::new("rt_cli_run_code", &[I64, I8, I8], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_file", &[I64, I64, I8, I8], &[I64]),
    RuntimeFuncSpec::new("rt_cli_watch_file", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_repl", &[I8, I8], &[I64]),
    // Testing
    RuntimeFuncSpec::new("rt_cli_run_tests", &[I64, I8, I8], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_tests_process_args", &[I8, I8], &[I64]),
    RuntimeFuncSpec::new("rt_test_db_validate", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_test_db_enable_validation", &[I8], &[]),
    RuntimeFuncSpec::new("rt_test_run_is_stale", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_test_db_cleanup_stale_runs", &[I64], &[I64]),
    // Code quality
    RuntimeFuncSpec::new("rt_cli_run_lint", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_fmt", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_check", &[I64], &[I64]),
    // Verification
    RuntimeFuncSpec::new("rt_cli_run_verify", &[I64, I8, I8], &[I64]),
    // Migration and tooling
    RuntimeFuncSpec::new("rt_cli_run_migrate", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_mcp", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_diff", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_context", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_constr", &[I64], &[I64]),
    // Analysis
    RuntimeFuncSpec::new("rt_cli_run_query", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_info", &[I64], &[I64]),
    // Auditing
    RuntimeFuncSpec::new("rt_cli_run_spec_coverage", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_replay", &[I64], &[I64]),
    // Code generation
    RuntimeFuncSpec::new("rt_cli_run_gen_lean", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_feature_gen", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_task_gen", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_spec_gen", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_spipe_docgen", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_todo_scan", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_todo_gen", &[I64], &[I64]),
    // i18n
    RuntimeFuncSpec::new("rt_cli_run_i18n", &[I64], &[I64]),
    // Lexer and brief
    RuntimeFuncSpec::new("rt_cli_run_lex", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_brief", &[I64], &[I64]),
    // SFFI generation
    RuntimeFuncSpec::new("rt_cli_run_sffi_gen", &[I64], &[I64]),
    // Context pack generation
    RuntimeFuncSpec::new("rt_context_generate", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_context_stats", &[I64, I64], &[I64]),
    // Settlement stub
    RuntimeFuncSpec::new("rt_settlement_main", &[], &[I64]),
    // Compilation
    RuntimeFuncSpec::new("rt_native_build", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_compile", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_targets", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_linkers", &[], &[I64]),
    // Web framework
    RuntimeFuncSpec::new("rt_cli_handle_web", &[I64], &[I64]),
    // Diagram generation
    RuntimeFuncSpec::new("rt_cli_handle_diagram", &[I64], &[I64]),
    // Package management
    RuntimeFuncSpec::new("rt_cli_handle_init", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_add", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_remove", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_install", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_update", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_list", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_tree", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cli_handle_cache", &[I64], &[I64]),
    // Environment management
    RuntimeFuncSpec::new("rt_cli_handle_env", &[I64], &[I64]),
    // Lock file management
    RuntimeFuncSpec::new("rt_cli_handle_lock", &[I64], &[I64]),
    // Explicit run command
    RuntimeFuncSpec::new("rt_cli_handle_run", &[I64, I8, I8], &[I64]),
    RuntimeFuncSpec::new("rt_compile_to_native", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_compile_to_native_with_opt", &[I64, I64, I64], &[I64]),
    // Fault detection configuration
    RuntimeFuncSpec::new("rt_fault_set_stack_overflow_detection", &[I8], &[]),
    RuntimeFuncSpec::new("rt_fault_set_max_recursion_depth", &[I64], &[]),
    RuntimeFuncSpec::new("rt_fault_set_timeout", &[I64], &[]),
    RuntimeFuncSpec::new("rt_fault_set_execution_limit", &[I64], &[]),
    // Print utilities
    RuntimeFuncSpec::new("rt_cli_print", &[I64], &[]),
    RuntimeFuncSpec::new("rt_cli_println", &[I64], &[]),
    RuntimeFuncSpec::new("rt_cli_eprint", &[I64], &[]),
    RuntimeFuncSpec::new("rt_cli_eprintln", &[I64], &[]),
    // SDN operations
    RuntimeFuncSpec::new("rt_sdn_version", &[], &[I64]),
    RuntimeFuncSpec::new("rt_sdn_check", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sdn_to_json", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sdn_from_json", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sdn_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sdn_set", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sdn_fmt", &[I64], &[I64]),
    // =========================================================================
    // Cranelift SFFI (Self-Hosting Compiler Support)
    // =========================================================================
    // Module management
    RuntimeFuncSpec::new("rt_cranelift_module_new", &[I64, I64], &[I64]), // name (RuntimeValue), target -> module_handle
    RuntimeFuncSpec::new("rt_cranelift_new_module", &[I64, I64, I64], &[I64]), // name_ptr, name_len, target -> module_handle (JIT)
    RuntimeFuncSpec::new("rt_cranelift_new_aot_module", &[I64, I64, I64], &[I64]), // name_ptr, name_len, target -> module_handle (legacy AOT)
    RuntimeFuncSpec::new("rt_cranelift_new_aot_module_triple", &[I64, I64, I64, I64], &[I64]), // name_ptr, name_len, target_ptr, target_len -> module_handle (AOT)
    RuntimeFuncSpec::new("spl_cranelift_new_aot_module_config_v2", &[I64, I64, I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_cranelift_aot_isa_feature_v2", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_cranelift_aot_opt_level_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cranelift_finalize_module", &[I64], &[I64]),                      // module -> success
    RuntimeFuncSpec::new("rt_cranelift_free_module", &[I64], &[]),                             // module -> ()
    // Signature building
    RuntimeFuncSpec::new("rt_cranelift_new_signature", &[I64], &[I64]), // call_conv -> sig_handle
    RuntimeFuncSpec::new("rt_cranelift_sig_add_param", &[I64, I64], &[]), // sig, type -> ()
    RuntimeFuncSpec::new("rt_cranelift_sig_set_return", &[I64, I64], &[]), // sig, type -> ()
    // Function building
    RuntimeFuncSpec::new("rt_cranelift_begin_function", &[I64, I64, I64, I64], &[I64]), // module, name_ptr, name_len, sig -> ctx
    RuntimeFuncSpec::new("rt_cranelift_end_function", &[I64], &[I64]),                  // ctx -> func_id
    RuntimeFuncSpec::new("rt_cranelift_define_function", &[I64, I64, I64], &[I8]), // module, func_id, ctx -> success (JIT)
    RuntimeFuncSpec::new("rt_cranelift_aot_define_function", &[I64, I64, I64, I64], &[I8]), // module, name_ptr, name_len, ctx -> success (AOT)
    // Block management
    RuntimeFuncSpec::new("rt_cranelift_create_block", &[I64], &[I64]), // ctx -> block
    RuntimeFuncSpec::new("rt_cranelift_switch_to_block", &[I64, I64], &[]), // ctx, block -> ()
    RuntimeFuncSpec::new("rt_cranelift_seal_block", &[I64, I64], &[]), // ctx, block -> ()
    RuntimeFuncSpec::new("rt_cranelift_seal_all_blocks", &[I64], &[]), // ctx -> ()
    // Value creation
    RuntimeFuncSpec::new("rt_cranelift_iconst", &[I64, I64, I64], &[I64]), // ctx, type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_fconst", &[I64, I64, F64], &[I64]), // ctx, type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_bconst", &[I64, I8], &[I64]),       // ctx, value -> val
    RuntimeFuncSpec::new("rt_cranelift_null", &[I64, I64], &[I64]),        // ctx, type -> val
    // Arithmetic
    RuntimeFuncSpec::new("rt_cranelift_iadd", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_isub", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_imul", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_sdiv", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_udiv", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_srem", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_urem", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_fadd", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_fsub", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_fmul", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_fdiv", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    // Bitwise
    RuntimeFuncSpec::new("rt_cranelift_band", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_bor", &[I64, I64, I64], &[I64]),  // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_bxor", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_bnot", &[I64, I64], &[I64]),      // ctx, a -> val
    RuntimeFuncSpec::new("rt_cranelift_ishl", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_sshr", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_ushr", &[I64, I64, I64], &[I64]), // ctx, a, b -> val
    // Comparison
    RuntimeFuncSpec::new("rt_cranelift_icmp", &[I64, I64, I64, I64], &[I64]), // ctx, cond, a, b -> val
    RuntimeFuncSpec::new("rt_cranelift_fcmp", &[I64, I64, I64, I64], &[I64]), // ctx, cond, a, b -> val
    // Memory
    RuntimeFuncSpec::new("rt_cranelift_load", &[I64, I64, I64, I64], &[I64]), // ctx, type, addr, offset -> val
    RuntimeFuncSpec::new("rt_cranelift_store", &[I64, I64, I64, I64], &[]),   // ctx, value, addr, offset -> ()
    RuntimeFuncSpec::new("rt_cranelift_stack_slot", &[I64, I64, I64], &[I64]), // ctx, size, align -> slot
    RuntimeFuncSpec::new("rt_cranelift_stack_addr", &[I64, I64, I64], &[I64]), // ctx, slot, offset -> addr
    // Control flow
    RuntimeFuncSpec::new("rt_cranelift_jump", &[I64, I64], &[]), // ctx, block -> ()
    RuntimeFuncSpec::new("rt_cranelift_brif", &[I64, I64, I64, I64], &[]), // ctx, cond, then_block, else_block -> ()
    RuntimeFuncSpec::new("rt_cranelift_return", &[I64, I64], &[]), // ctx, value -> ()
    RuntimeFuncSpec::new("rt_cranelift_return_void", &[I64], &[]), // ctx -> ()
    RuntimeFuncSpec::new("rt_cranelift_trap", &[I64, I64], &[]), // ctx, code -> ()
    // Function calls
    RuntimeFuncSpec::new("rt_cranelift_call_args_clear", &[I64], &[]),
    RuntimeFuncSpec::new("rt_cranelift_call_arg", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_cranelift_call", &[I64, I64, I64, I64], &[I64]), // ctx, func, args_ptr, args_len -> val
    RuntimeFuncSpec::new("rt_cranelift_call_indirect", &[I64, I64, I64, I64, I64], &[I64]), // ctx, sig, addr, args_ptr, args_len -> val
    RuntimeFuncSpec::new("rt_cranelift_declare_string_data", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cranelift_declare_global_data", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cranelift_data_addr_in_func", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cranelift_function_addr_in_func", &[I64, I64, I64], &[I64]),
    // Type conversion
    RuntimeFuncSpec::new("rt_cranelift_sextend", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_uextend", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_ireduce", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_fcvt_to_sint", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_fcvt_to_uint", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_fcvt_from_sint", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_fcvt_from_uint", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    RuntimeFuncSpec::new("rt_cranelift_fpromote", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cranelift_fdemote", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cranelift_bitcast", &[I64, I64, I64], &[I64]), // ctx, to_type, value -> val
    // Block parameters
    RuntimeFuncSpec::new("rt_cranelift_append_block_param", &[I64, I64, I64], &[I64]), // ctx, block, type -> val
    RuntimeFuncSpec::new("rt_cranelift_block_param", &[I64, I64, I64], &[I64]),        // ctx, block, index -> val
    // JIT execution
    RuntimeFuncSpec::new("rt_cranelift_get_function_ptr", &[I64, I64, I64], &[I64]), // module, name_ptr, name_len -> ptr
    RuntimeFuncSpec::new("rt_cranelift_call_function_ptr", &[I64, I64, I64], &[I64]), // ptr, args_ptr, args_len -> result
    // Object file generation
    RuntimeFuncSpec::new("rt_cranelift_emit_object", &[I64, I64], &[I8]), // module, path (RuntimeValue) -> success
    RuntimeFuncSpec::new("rt_cranelift_emit_object_raw", &[I64, I64, I64], &[I8]),
    // =========================================================================
    // CUDA Runtime
    // =========================================================================
    RuntimeFuncSpec::new("rt_cuda_init", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_available", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_device_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_device_get", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_device_identity", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_processing_device_snapshot_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_processing_buffer_probe_begin_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_processing_buffer_probe_drain_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_device_name", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_device_compute_capability", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_vulkan_interop_supported", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_import_external_memory_fd", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_external_memory_devptr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_destroy_external_memory", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_import_external_semaphore_fd", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_wait_external_semaphore", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_signal_external_semaphore", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_destroy_external_semaphore", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_is_available", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_provider_is_available", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_device_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_provider_device_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_create", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_supported", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_create_with_wait", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_recover", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_abandon_device", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_snapshot", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_snapshot_word", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_acquire", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_command", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_submit", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_poll", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_retire", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_receipt", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_cancel", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_close", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_capacity", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_in_flight", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_published_sequence", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_dependency_quarantine_lock", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_dependency_quarantine_unlock", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_device_memory", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_device_driver_identity", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_device_name", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_name", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_device_type", &[I64], &[I64]),
    // Raw C-string result: registration selects the shared decoding path in
    // calls.rs instead of the generic external-call path.
    RuntimeFuncSpec::new("rt_vulkan_get_last_error", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_driver_identity", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_driver_identity_hash", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_identity_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_core_api_versions_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_compute_queue_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_compute_limits_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_resource_bounds_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_async_session_static_origin_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_fp32_controls_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_type", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_fence_submission_supported", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_submit_and_wait_fence", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_submit_no_wait", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_submit_with_semaphores", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_submit_graphics_and_wait_fence", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_wait_fence", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_fence", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_external_semaphore", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_export_semaphore_fd", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_semaphore", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_device_uuid_identity", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_supports_external_interop", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_dispatch_nobarrier", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_cmd_compute_barrier", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_init", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_shutdown", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_select_device", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_get_device", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_selected_device_index", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_alloc_buffer", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_alloc_external_buffer", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_export_buffer_fd", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_free_buffer", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_to_buffer", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_to_buffer_u32", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_to_buffer_raw", &[I64, I64, I64, I64], &[I64]),
    // Packed-array adapters keep the RuntimeValue owner live for the complete
    // consuming call.  The runtime validates packed storage and projects the
    // transient pointer inside the provider stack frame; codegen must not
    // split these back into pointer-producing and pointer-consuming calls.
    RuntimeFuncSpec::new("rt_vulkan_copy_to_buffer_array", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_to_buffer_u32_array", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_from_buffer", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_from_buffer_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_from_buffer_array", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_vulkan_present_buffer_regions_raw",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_vulkan_present_buffer_regions",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_vulkan_last_present_copy_bytes", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_last_present_copy_rects", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_vulkan_copy_from_buffer_regions_raw",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_vulkan_copy_from_buffer_regions", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_vulkan_copy_from_buffer_strided_raw",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_vulkan_copy_from_buffer_strided",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_vulkan_read_buffer_bytes", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_readback_u32_array", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_readback_u32_array_checksum", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_compile_spirv", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_compile_spirv_raw", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_compile_spirv_array", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_push_constants", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_push_constants_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_push_constants_array", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_compute_pipeline_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_descriptor_set", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_shader", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_begin_compute", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_begin_graphics", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_end_compute", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_end_graphics", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_discard_command", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_discard_graphics_command", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_render_pass", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_offscreen_render_pass", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_render_pass", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_vulkan_create_graphics_pipeline",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_vulkan_create_font_graphics_pipeline", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_vulkan_create_font_world_graphics_pipeline",
        &[I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_vulkan_destroy_graphics_pipeline", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_image", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_image", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_to_image", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_from_image", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_sampler", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_font_sampler", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_sampler", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_framebuffer", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_framebuffer", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_vulkan_begin_render_pass_gfx",
        &[I64, I64, I64, F64, F64, F64, F64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_vulkan_end_render_pass_gfx", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_bind_graphics_pipeline", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_bind_vertex_buffer", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_bind_index_buffer", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_bind_texture", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_bind_font_texture", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_set_viewport", &[I64, F64, F64, F64, F64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_set_scissor", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_draw", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_draw_indexed", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_accepted_compute_submit_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_init_headless_present", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_init_window_present", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_vulkan_init_external_window_present",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_vulkan_present_buffer", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_u32_slots", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_readback_u32_checksum", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_swapchain", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_webgpu_present", &[I64], &[I8]),
    RuntimeFuncSpec::new(
        "rt_webgpu_compute_draw",
        &[I64, I32, I32, I32, I32, I32, I32],
        &[I8],
    ),
    RuntimeFuncSpec::new("rt_simd_fill_row_u32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simd_copy_row_u32", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_engine2d_simd_fill_row_u32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_engine2d_simd_fill_rows_u32", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_engine2d_simd_copy_row_u32", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_engine2d_simd_blend_row_u32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_engine2d_simd_copy_span_u32",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_engine2d_simd_blend_span_u32",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_engine2d_simd_blend_const_span_u32",
        &[I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_cuda_ctx_create", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_ctx_set_current", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_ctx_destroy", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_mem_alloc", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_mem_free", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memset", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memcpy_htod", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memcpy_dtoh", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memcpy_dtod", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memcpy_htod_array", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memcpy_htod_async", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memcpy_dtoh_async", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_mem_host_alloc", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_mem_host_free", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_mem_host_get_device_pointer", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_device_get_attribute", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_stream_create", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_stream_destroy", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_stream_synchronize", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_module_load", &[I64, I64], &[I64]), // path_ptr, path_len -> module
    RuntimeFuncSpec::new("rt_cuda_module_load_data", &[I64, I64], &[I64]), // ptx_ptr, ptx_len -> module
    RuntimeFuncSpec::new("rt_cuda_module_load_data_bytes", &[I64, I64], &[I64]), // ptx_ptr, ptx_len -> module
    RuntimeFuncSpec::new("rt_cuda_module_load_data_array", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_module_unload", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_cuda_launch_kernel",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ), // module, name_ptr, name_len, grid_xyz, block_xyz, args_ptr
    RuntimeFuncSpec::new(
        "rt_cuda_launch_kernel_name",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ), // module, name_ptr, name_len, grid_xyz, block_xyz, args_ptr
    RuntimeFuncSpec::new(
        "rt_cuda_launch_kernel_name_array",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ), // module, packed name, grid_xyz, block_xyz, args_ptr
    RuntimeFuncSpec::new(
        "rt_cuda_launch_kernel_ex",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ), // module, name (C string), grid_xyz, block_xyz, shared, stream, args_ptr
    RuntimeFuncSpec::new("rt_cuda_sync", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_ctx_synchronize", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_event_create", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_event_destroy", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_event_record", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_event_synchronize", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_event_elapsed_ms", &[I64, I64], &[F64]),
    RuntimeFuncSpec::new("rt_cuda_f64_binary_op", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_f64_sum", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_f64_minmax", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_f64_sum_axis", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_f64_scalar_div", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_f64_slice_1d", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_cuda_f64_slice_2d",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_cuda_get_error_string", &[I64], &[I64]),
    // OpenCL ICD scalar runtime hooks (runtime_simd_dispatch.c == simple-runtime == sffi_opencl.spl;
    // skips create_program/create_kernel because C takes const char* vs Simple text)
    RuntimeFuncSpec::new("rt_opencl_is_available", &[], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_platform_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_opencl_create_context", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_opencl_create_queue", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_opencl_build_program", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_mem_alloc", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_opencl_mem_free", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_write_buffer", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new(
        "rt_opencl_write_buffer_at",
        &[I64, I64, I64, I64, I64],
        &[I8],
    ),
    RuntimeFuncSpec::new("rt_opencl_read_buffer", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_set_kernel_arg_i64", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_set_kernel_arg_buffer", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new(
        "rt_opencl_enqueue_ndrange",
        &[I64, I64, I64, I64, I64, I64, I64, I64],
        &[I8],
    ),
    RuntimeFuncSpec::new("rt_opencl_finish", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_release_kernel", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_release_program", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_release_queue", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_opencl_release_context", &[I64], &[I8]),
    // ROCm HIP & Engine2D ROCm runtime hooks (runtime_rocm.c == simple-runtime == rocm_sffi/sffi_rocm)
    RuntimeFuncSpec::new("rt_rocm_init", &[], &[I8]),
    RuntimeFuncSpec::new("rt_rocm_is_available", &[], &[I8]),
    RuntimeFuncSpec::new("rt_rocm_device_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_rocm_device_name", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rocm_device_memory", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rocm_device_identity", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rocm_get_device", &[], &[I64]),
    RuntimeFuncSpec::new("rt_rocm_malloc", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rocm_free", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_rocm_memset", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_rocm_compile_hsaco", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_rocm_get_function", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_rocm_launch_kernel",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I8],
    ),
    RuntimeFuncSpec::new("rt_rocm_unload_module", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_rocm_synchronize", &[], &[I8]),
    RuntimeFuncSpec::new("rt_engine2d_rocm_upload_pixels", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_engine2d_rocm_download_pixels", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_engine2d_rocm_upload_host_buf", &[I64, I64, I64], &[I64]),
    // =========================================================================
    // Bootstrap Self-Hosting SFFI
    // =========================================================================
    RuntimeFuncSpec::new("rt_exec", &[I64], &[I32]), // cmd -> exit_code
    RuntimeFuncSpec::new("rt_file_hash", &[I64], &[I64]), // path -> hash_text
    RuntimeFuncSpec::new("rt_write_file", &[I64, I64], &[I8]), // path, content -> success
    // =========================================================================
    // Environment Variable Operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_env_get", &[I64, I64], &[I64]), // name_ptr, name_len -> RuntimeValue
    RuntimeFuncSpec::new("rt_env_get_raw", &[I64, I64], &[I64]), // raw ABI twin (sffi_minimal): name_ptr, name_len -> RuntimeValue; never text-expanded
    RuntimeFuncSpec::new("rt_env_get_i64", &[I64, I64, I64], &[I64]), // name_ptr, name_len, default -> i64
    RuntimeFuncSpec::new("rt_lexer_source_set", &[I64, I64], &[I8]), // source_ptr, source_len -> bool
    RuntimeFuncSpec::new("rt_lexer_source_slice", &[I64, I64], &[I64]), // start, end -> RuntimeValue
    RuntimeFuncSpec::new("rt_get_env", &[I64, I64], &[I64]), // alias for rt_env_get
    RuntimeFuncSpec::new("rt_env_set", &[I64, I64, I64, I64], &[I8]), // name_ptr, name_len, val_ptr, val_len -> bool
    RuntimeFuncSpec::new("rt_set_env", &[I64, I64, I64, I64], &[]), // alias, no return
    RuntimeFuncSpec::new("rt_env_cwd", &[], &[I64]),         // () -> RuntimeValue
    RuntimeFuncSpec::new("rt_env_all", &[], &[I64]),         // () -> RuntimeValue (array of tuples)
    RuntimeFuncSpec::new("rt_env_vars", &[], &[I64]),        // alias for rt_env_all
    RuntimeFuncSpec::new("rt_env_exists", &[I64, I64], &[I8]), // name_ptr, name_len -> bool
    RuntimeFuncSpec::new("rt_env_remove", &[I64, I64], &[I8]), // name_ptr, name_len -> bool
    RuntimeFuncSpec::new("rt_env_home", &[], &[I64]),        // () -> RuntimeValue
    RuntimeFuncSpec::new("rt_env_temp", &[], &[I64]),        // () -> RuntimeValue
    RuntimeFuncSpec::new("rt_exit", &[I64], &[]),            // code -> ! (never returns)
    RuntimeFuncSpec::new("rt_time_now_unix", &[], &[I64]),
    RuntimeFuncSpec::new("rt_time_now_nanos", &[], &[I64]),
    RuntimeFuncSpec::new("rt_time_now_micros", &[], &[I64]),
    RuntimeFuncSpec::new("rt_time_now_monotonic_ms", &[], &[I64]),
    RuntimeFuncSpec::new("rt_time_now_unix_micros", &[], &[I64]),
    RuntimeFuncSpec::new("rt_progress_clock_now_nanos", &[], &[I64]),
    RuntimeFuncSpec::new("rt_progress_tls_clear", &[], &[]),
    RuntimeFuncSpec::new("rt_progress_tls_is_initialized", &[], &[I8]),
    RuntimeFuncSpec::new("rt_progress_tls_start_nanos", &[], &[I64]),
    RuntimeFuncSpec::new("rt_progress_tls_store_start_nanos", &[I64], &[]),
    RuntimeFuncSpec::new("rt_entropy_hardware_ready", &[], &[I64]),
    RuntimeFuncSpec::new("rt_entropy_fill", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sleep_ms", &[I64], &[]),
    // message_ptr, message_len (text arg — see extern_text_cchar_abi_family_sweep_2026-07-29.md)
    RuntimeFuncSpec::new("rt_panic", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_get_args", &[], &[I64]), // () -> RuntimeValue (array of args)
    RuntimeFuncSpec::new("sys_get_args", &[], &[I64]), // () -> RuntimeValue (array of args)
    RuntimeFuncSpec::new("rt_platform_name", &[], &[I64]), // () -> RuntimeValue
    RuntimeFuncSpec::new("rt_package_host_evidence", &[], &[I64]), // () -> RuntimeValue
    RuntimeFuncSpec::new("rt_get_host_target_code", &[], &[I64]), // () -> i64 host arch code
    RuntimeFuncSpec::new("rt_term_enable_ansi", &[], &[I64]), // () -> RuntimeValue (bool)
    RuntimeFuncSpec::new("rt_term_get_size", &[], &[I64]), // () -> RuntimeValue (tuple of i32, i32)
    RuntimeFuncSpec::new("rt_terminal_get_size", &[], &[I64]), // () -> RuntimeValue (tuple of i64, i64)
    RuntimeFuncSpec::new("rt_terminal_enable_raw_mode", &[], &[I8]), // () -> C bool (C, Rust and simple_core lanes agree)
    RuntimeFuncSpec::new("rt_terminal_disable_raw_mode", &[], &[I8]), // () -> C bool (C, Rust and simple_core lanes agree)
    RuntimeFuncSpec::new("rt_terminal_is_tty", &[], &[I8]), // () -> C bool (C, Rust and simple_core lanes agree)
    RuntimeFuncSpec::new("rt_terminal_is_tty_handle", &[I64], &[I8]), // (fd) -> C bool
    RuntimeFuncSpec::new("rt_terminal_signal_scope_begin", &[], &[I64]), // () -> opaque handle
    RuntimeFuncSpec::new("rt_terminal_read_byte_interruptible", &[I64], &[I64]), // handle -> byte/outcome
    RuntimeFuncSpec::new("rt_terminal_signal_scope_end", &[I64], &[I8]), // handle -> C bool
    RuntimeFuncSpec::new("rt_stdin_read_byte", &[], &[I64]), // () -> byte or -1
    RuntimeFuncSpec::new("stdin_read_char", &[], &[I64]), // legacy source-level char read -> RuntimeValue(text)
    RuntimeFuncSpec::new("rt_ssh_userauth_password_only_failure_payload", &[], &[I64]),
    // =========================================================================
    // File I/O Metadata Operations
    // =========================================================================
    // Memory-attribution owner tag (heap.rs). name_ptr/name_len -> void; see
    // text_arg_indices() in codegen/instr/calls.rs for the matching text-arg
    // expansion entry that turns the Simple-level `text` argument into this
    // (ptr, len) pair.
    RuntimeFuncSpec::new("rt_mem_attr_set_owner", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_file_exists", &[I64, I64], &[I8]), // path_ptr, path_len -> bool
    RuntimeFuncSpec::new("rt_file_exists_probe_begin", &[], &[I64]), // () -> generation token/error
    RuntimeFuncSpec::new("rt_file_exists_probe_end", &[I64], &[I64]), // token -> packed total/failed or error
    RuntimeFuncSpec::new("rt_file_is_regular_no_follow", &[I64, I64], &[I8]), // path_ptr, path_len -> bool
    RuntimeFuncSpec::new("rt_dir_exists", &[I64, I64], &[I8]),  // path_ptr, path_len -> bool
    RuntimeFuncSpec::new("rt_dir_is_real_no_follow", &[I64, I64], &[I8]), // path_ptr, path_len -> bool
    // Linux SOSIX owner C ABI. Register MACHINE signatures as well as semantic
    // text indices: otherwise signature adaptation truncates expanded ptr/len
    // pairs back to the Simple extern's argument count.
    RuntimeFuncSpec::new("rt_linux_group_available_capacity_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_parent_acquire_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_parent_acquire_at_v2", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_parent_release_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_launch_broker_v1", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_start_v1",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_poll_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_cancel_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_collect_v1", &[I64], &[I64]),
    // Cache authority machine signatures after semantic text expansion.
    RuntimeFuncSpec::new("rt_cache_host_open_root_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_open_read_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_open_child_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_open_cas_kind_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_open_cas_shard_v1", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_open_cas_leaf_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_open_pinned_cas_v1", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_publish_noreplace_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_publish_retained_noreplace_v2", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_host_quarantine_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_daemon_route_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cache_daemon_serve_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_shared_parse_cell_read_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_counterpart_open", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_counterpart_probe_abi", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_counterpart_invoke", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_stat", &[I64, I64], &[I64]),  // path_ptr, path_len -> i64 (mtime seconds)
    // =========================================================================
    // File I/O Operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_file_canonicalize", &[I64, I64], &[I64]), // path_ptr, path_len -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_read_text", &[I64, I64], &[I64]),    // path_ptr, path_len -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_read_regular_no_follow_bounded", &[I64, I64, I64], &[I64]), // path_ptr, path_len, max_bytes -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_read_regular_no_follow_bounded_raw", &[I64, I64, I64], &[I64]), // raw ABI twin (sffi_minimal); never text-expanded
    RuntimeFuncSpec::new("rt_file_read_text_raw", &[I64, I64], &[I64]), // raw ABI twin (sffi_minimal); never text-expanded
    RuntimeFuncSpec::new("rt_file_read_regular_no_follow_bounded_bytes", &[I64, I64, I64], &[I64]), // path_ptr, path_len, max_bytes -> RuntimeValue ([u8])
    RuntimeFuncSpec::new("rt_file_read_regular_no_follow_last_failure", &[], &[I64]), // -> arm code of the last NIL return
    RuntimeFuncSpec::new("rt_file_read_text_rv", &[I64], &[I64]), // RuntimeValue(string) -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_mmap_read_text", &[I64, I64], &[I64]), // path_ptr, path_len -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_mmap_len", &[I64, I64], &[I64]), // path_ptr, path_len -> byte length
    RuntimeFuncSpec::new("rt_file_mmap_read_text_rv", &[I64], &[I64]), // RuntimeValue(string) -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_mmap_read_bytes", &[I64, I64], &[I64]), // path_ptr, path_len -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_mmap_read_bytes_rv", &[I64], &[I64]), // RuntimeValue(string) -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_write_text", &[I64, I64, I64, I64], &[I8]), // path_ptr, path_len, content_ptr, content_len -> bool
    RuntimeFuncSpec::new("rt_file_fsync", &[I64, I64], &[I8]),                // path -> bool
    RuntimeFuncSpec::new("rt_file_fsync_cached", &[I64, I64], &[I8]),         // path -> bool, prefer write-at cache
    RuntimeFuncSpec::new("rt_crc32_text", &[I64, I64], &[I64]),               // text -> i64 (CRC32 checksum)
    RuntimeFuncSpec::new("rt_file_sync", &[I64, I64], &[I8]),                 // path -> bool (alias for fsync)
    RuntimeFuncSpec::new("rt_dir_sync", &[I64, I64], &[I8]),                  // dir path -> bool (fsync the directory)
    RuntimeFuncSpec::new("rt_file_read_under_root_bytes", &[I64, I64, I64, I64, I64], &[I64]), // root_ptr, root_len, rel_ptr, rel_len, max_bytes -> RuntimeValue ([u8])
    RuntimeFuncSpec::new("rt_file_write_under_root_bytes", &[I64, I64, I64], &[I8]), // root/rel/data RuntimeValues -> bool
    RuntimeFuncSpec::new("rt_file_apply_under_root_mode_tagged_v1", &[I64, I64, I64], &[I64]), // root/rel RuntimeValues + mode -> same receipt
    RuntimeFuncSpec::new("rt_dir_is_root_owned_no_follow_tagged_v1", &[I64], &[I64]), // path RuntimeValue -> 1/0
    RuntimeFuncSpec::new("rt_file_read_root_owned_no_follow_bounded_tagged_v1", &[I64, I64], &[I64]), // path RuntimeValue, max_bytes -> RuntimeValue ([u8])
    RuntimeFuncSpec::new("rt_file_create_excl", &[I64, I64, I64, I64], &[I8]), // path, content -> bool (O_EXCL)
    // Descriptor-pinned file views use tagged text values for root/path; they
    // are deliberately not part of the legacy ptr/len text-argument map.
    RuntimeFuncSpec::new("rt_file_view_open_beneath_no_follow_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_mapping_supported_v1", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_view_map_copy_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_prefetch_v1", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_view_close_v1", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_view_pread_exact_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_device_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_inode_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_size_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_map_ro_open_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_map_ro_size_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_map_ro_read_slice_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_map_ro_read_u32_le_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_map_ro_read_u64_le_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_map_ro_read_utf8_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_view_map_ro_close_v1", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_pinned_archive_open_beneath_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pinned_archive_device_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pinned_archive_inode_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pinned_archive_size_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pinned_archive_close_v1", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_copy_create_excl_no_follow", &[I64, I64, I64, I64], &[I8]), // src, dest -> bool (O_EXCL|O_NOFOLLOW)
    RuntimeFuncSpec::new("rt_file_link_create_excl_no_follow", &[I64, I64, I64, I64], &[I8]), // src, dest -> bool (link, O_NOFOLLOW)
    RuntimeFuncSpec::new("rt_file_clone_extents", &[I64, I64, I64, I64], &[I8]), // src, dest -> bool (block clone / reflink)
    RuntimeFuncSpec::new("rt_mem_snapshot_open", &[I64, I64], &[I64]),        // path -> owned fd
    RuntimeFuncSpec::new(
        "rt_mem_snapshot_record",
        &[
            I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64,
        ],
        &[I8],
    ),
    RuntimeFuncSpec::new("rt_mem_snapshot_close", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_mem_trace_append_bytes", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_mem_trace_append_array", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_write_text_at", &[I64, I64, I64], &[I64]), // path RuntimeValue, offset, data RuntimeValue -> bytes written
    RuntimeFuncSpec::new("rt_file_write_text_at_cached", &[I64, I64], &[I64]), // offset, data RuntimeValue -> bytes written on prepared cache
    RuntimeFuncSpec::new("rt_file_write_text_at_cached_repeat", &[I64, I64], &[I64]), // iterations, data RuntimeValue -> bytes written on prepared cache
    RuntimeFuncSpec::new("rt_file_copy", &[I64, I64, I64, I64], &[I8]),               // src, dest -> bool
    RuntimeFuncSpec::new("rt_file_delete", &[I64, I64], &[I8]),                       // path_ptr, path_len -> bool
    RuntimeFuncSpec::new("rt_file_remove", &[I64, I64], &[I8]),                       // path -> bool
    RuntimeFuncSpec::new("rt_file_size", &[I64, I64], &[I64]),                        // path -> i64
    RuntimeFuncSpec::new("rt_file_hash_sha256", &[I64, I64], &[I64]),                 // path -> RuntimeValue
    RuntimeFuncSpec::new("rt_file_rename", &[I64, I64, I64, I64], &[I8]),             // old, new -> bool
    RuntimeFuncSpec::new("rt_secure_temp_dir", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_publish_noreplace", &[I64, I64, I64, I64], &[I64]),
    // Cycle-170 split crossing: rt_secure_temp_dir's two-argument text-ABI
    // marshalling draws erased on candidate-seednew, so Simple crosses the
    // staging parent and prefix as two single-argument calls (thread-local
    // slot in the C runtime). Each setter takes ONE boxed text RuntimeValue
    // (no text_arg_indices row), so every seed vintage emits the same ABI.
    RuntimeFuncSpec::new("rt_secure_temp_dir_set_parent", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_secure_temp_dir_set_prefix", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_secure_temp_dir_make", &[], &[I64]),
    RuntimeFuncSpec::new("rt_file_read_lines", &[I64, I64], &[I64]), // path -> RuntimeValue (array)
    RuntimeFuncSpec::new("rt_file_append_text", &[I64, I64, I64, I64], &[I8]), // path_ptr, path_len, content_ptr, content_len -> bool
    RuntimeFuncSpec::new("rt_file_read_bytes", &[I64, I64], &[I64]),           // path -> RuntimeValue (array)
    RuntimeFuncSpec::new(
        "rt_hosted_safe_artifact_bundle_begin_v1",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_hosted_safe_artifact_bundle_read_stage_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hosted_safe_artifact_bundle_identity_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_hosted_safe_artifact_bundle_stage_scr1_v1",
        &[I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_hosted_safe_artifact_bundle_finish_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hosted_safe_artifact_bundle3_identity_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hosted_safe_artifact_bundle_n_identity_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hosted_safe_artifact_bundle_n_finish_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_bytes_from_raw", &[I64, I64], &[I64]), // ptr, len -> RuntimeValue (byte array)
    RuntimeFuncSpec::new("rt_u32s_from_raw", &[I64, I64], &[I64]),  // ptr, count -> RuntimeValue (u32 array)
    RuntimeFuncSpec::new("rt_write_u32s_to_raw", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_write_fill_u32s_to_raw_checksum",
        &[I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_write_u32s_strided_to_raw",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ), // ptr, capacity, row bytes, values, source stride/x/y, width/height -> copied pixels
    RuntimeFuncSpec::new("rt_file_write_bytes", &[I64, I64, I64, I64], &[I8]), // path, bytes -> bool
    RuntimeFuncSpec::new("rt_file_write_bytes_array", &[I64, I64], &[I8]), // path/data RuntimeValues -> bool
    RuntimeFuncSpec::new("rt_file_atomic_write", &[I64, I64], &[I64]),     // path/content RuntimeValues -> i64 (0/1)
    RuntimeFuncSpec::new("rt_file_atomic_write_mode", &[I64, I64, I32], &[I64]), // path/content/mode -> i64 (0/1)
    RuntimeFuncSpec::new("rt_file_atomic_write_last_error", &[], &[I64]), // -> packed domain<<40 | step<<32 | errno, 0 = none
    RuntimeFuncSpec::new("rt_file_atomic_write_bytes_array", &[I64, I64], &[I8]), // path/data RuntimeValues -> bool
    // SimpleOS syscall byte adapters. Every array occupies one RuntimeValue
    // slot so its owner stays live through the consuming runtime call. In
    // particular, rename retains both path owners and read/recv retain their
    // mutable output owner for provider-side validated copyback.
    RuntimeFuncSpec::new("rt_simpleos_file_open_bytes", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simpleos_file_read_bytes", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simpleos_file_write_bytes", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simpleos_file_rename_bytes", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simpleos_socket_bind_bytes", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simpleos_socket_connect_bytes", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simpleos_socket_send_bytes", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_simpleos_socket_recv_bytes", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_wrap_smf_dynlib", &[I64, I64, I64, I64, I64], &[I8]), // input, output, arch -> bool
    RuntimeFuncSpec::new("rt_file_extract_smf_dynlib", &[I64, I64, I64, I64], &[I8]),   // input, output -> bool
    RuntimeFuncSpec::new("rt_file_move", &[I64, I64, I64, I64], &[I8]),                 // src, dest -> bool
    // =========================================================================
    // Directory Operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_dir_create", &[I64, I64, I8], &[I8]), // path_ptr, path_len, recursive -> bool
    RuntimeFuncSpec::new("rt_dir_create_all", &[I64, I64], &[I8]), // path_ptr, path_len -> bool
    RuntimeFuncSpec::new("rt_dir_list", &[I64, I64], &[I64]),      // path -> RuntimeValue (array)
    RuntimeFuncSpec::new("rt_dir_remove", &[I64, I64, I8], &[I8]), // path_ptr, path_len, recursive -> bool
    RuntimeFuncSpec::new("rt_dir_remove_all", &[I64, I64], &[I8]), // path -> bool
    RuntimeFuncSpec::new("rt_file_find", &[I64, I64, I64, I64], &[I64]), // dir, pattern -> RuntimeValue
    RuntimeFuncSpec::new("rt_dir_glob", &[I64, I64], &[I64]),      // pattern -> RuntimeValue (array)
    RuntimeFuncSpec::new("rt_dir_walk", &[I64, I64], &[I64]),      // path -> RuntimeValue (array)
    RuntimeFuncSpec::new("rt_current_dir", &[], &[I64]),           // () -> RuntimeValue
    RuntimeFuncSpec::new("rt_set_current_dir", &[I64, I64], &[I8]), // path -> bool
    // =========================================================================
    // File Descriptor Operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_file_open", &[I64, I64, I64, I64], &[I32]), // path, mode -> fd
    // rt_io_file_open/_exists/_delete are the only three members of the
    // rt_io_file_* family that take a `text`. Without a spec here they never
    // enter the `ctx.runtime_funcs` branch in codegen/instr/calls.rs, so the
    // text-arg expansion table is never consulted for them and the JIT passed
    // the RuntimeString handle as `path_ptr` with the next register as
    // `path_len`: exists() returned false for files that exist and open()
    // returned -1, silently, at exit 0, while interpret mode was correct.
    // Signatures are the runtime's, post-expansion:
    // runtime/src/value/sffi/file_io/io_file.rs:82,331,340.
    // The other 13 members are i64/bool-only and already correct.
    RuntimeFuncSpec::new("rt_io_file_open", &[I64, I64, I64], &[I64]), // path_ptr, path_len, mode -> fd
    // Two-argument twins of rt_io_file_open for the modes Simple callers use
    // (runtime io_file.rs). The three-argument mixed (ptr,len,mode) form is
    // mis-passed by seed-produced candidates (path_len = -1 at the Rust ABI
    // boundary), while these expand correctly on every producer
    // (bug stage2_sanity_scv_snapshot_entry_zero_sources_2026-10-22).
    RuntimeFuncSpec::new("rt_io_file_open_read", &[I64, I64], &[I64]),   // path_ptr, path_len -> fd
    RuntimeFuncSpec::new("rt_io_file_open_write", &[I64, I64], &[I64]),  // path_ptr, path_len -> fd
    RuntimeFuncSpec::new("rt_io_file_open_append", &[I64, I64], &[I64]), // path_ptr, path_len -> fd
    // i64 twin of rt_io_file_close (bool return): the dynamic dispatcher
    // admits only all-i64 -> i64 contracts, and the hand-written interpreter
    // close adapter is a unix-only stub, so Windows closes always failed.
    RuntimeFuncSpec::new("rt_io_file_close_value", &[I64], &[I64]),       // fd -> 0/1
    RuntimeFuncSpec::new("rt_io_file_exists", &[I64, I64], &[I8]),     // path_ptr, path_len -> bool
    RuntimeFuncSpec::new("rt_io_file_delete", &[I64, I64], &[I8]),     // path_ptr, path_len -> bool
    // Descriptor members consumed by std.nogc_sync_mut.io's FileTextSession
    // read path (session open/read/close/seek/flush/meta). The Rust runtime
    // exports these (runtime/src/value/sffi/file_io/io_file.rs), but without
    // compiler-owned contracts AND RUNTIME_SYMBOL_NAMES entries the seed JIT
    // demotes them to the hybrid interp splice, where the FileTextSession read
    // silently returns nil and std.io_runtime file text reads come back empty
    // (the same seed gap family as rt_array_bytes_*; see
    // doc/08_tracking/bug/seed_file_write_bytes_noop_and_timeout_directive_2026-10-24.md).
    RuntimeFuncSpec::new("rt_io_file_read", &[I64, I64], &[I64]),        // fd, size -> RuntimeValue (array)
    RuntimeFuncSpec::new("rt_io_file_read_all", &[I64], &[I64]),         // fd -> RuntimeValue (array)
    RuntimeFuncSpec::new("rt_io_file_read_all_binary", &[I64], &[I64]),         // fd -> RuntimeValue (array)
    RuntimeFuncSpec::new("rt_io_file_close", &[I64], &[I8]),             // fd -> bool
    RuntimeFuncSpec::new("rt_io_file_seek", &[I64, I64, I64], &[I64]),   // fd, offset, whence -> pos
    RuntimeFuncSpec::new("rt_io_file_flush", &[I64], &[I8]),             // fd -> bool
    RuntimeFuncSpec::new("rt_io_file_meta_size", &[I64], &[I64]),        // fd -> size
    RuntimeFuncSpec::new("rt_file_get_size", &[I32], &[I64]),          // fd -> size
    RuntimeFuncSpec::new("rt_file_close", &[I32], &[I8]),              // fd -> bool
    RuntimeFuncSpec::new("rt_close_fd", &[I64], &[I64]),               // fd -> status
    // =========================================================================
    // Path Operations
    // =========================================================================
    RuntimeFuncSpec::new("rt_path_basename", &[I64, I64], &[I64]), // path -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_dirname", &[I64, I64], &[I64]),  // path -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_ext", &[I64, I64], &[I64]),      // path -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_absolute", &[I64, I64], &[I64]), // path -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_separator", &[], &[I64]),        // () -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_stem", &[I64, I64], &[I64]),     // path -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_relative", &[I64, I64, I64, I64], &[I64]), // from, to -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_join", &[I64, I64, I64, I64], &[I64]), // path1, path2 -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_parent", &[I64, I64], &[I64]),   // path -> RuntimeValue
    RuntimeFuncSpec::new("rt_path_normalize", &[I64], &[I64]),     // boxed path RuntimeValue -> RuntimeValue
    // =========================================================================
    // Runtime Configuration
    // =========================================================================
    RuntimeFuncSpec::new("rt_set_macro_trace", &[I8], &[]), // enable -> ()
    RuntimeFuncSpec::new("rt_is_macro_trace_enabled", &[], &[I8]), // () -> bool
    RuntimeFuncSpec::new("rt_set_debug_mode", &[I8], &[]),  // enable -> ()
    RuntimeFuncSpec::new("rt_is_debug_mode_enabled", &[], &[I8]), // () -> bool
    RuntimeFuncSpec::new("rt_is_interpreter_runtime", &[], &[I8]), // () -> bool
    RuntimeFuncSpec::new("rt_is_jit_runtime", &[], &[I8]),  // () -> bool
    // =========================================================================
    // Regex Operations
    // =========================================================================
    RuntimeFuncSpec::new("sffi_regex_is_match", &[I64, I64, I64, I64], &[I8]), // pattern, text -> bool
    RuntimeFuncSpec::new("sffi_regex_find", &[I64, I64, I64, I64], &[I64]),    // pattern, text -> RuntimeValue
    RuntimeFuncSpec::new("sffi_regex_find_all", &[I64, I64, I64, I64], &[I64]), // pattern, text -> RuntimeValue
    RuntimeFuncSpec::new("sffi_regex_captures", &[I64, I64, I64, I64], &[I64]), // pattern, text -> RuntimeValue
    RuntimeFuncSpec::new("sffi_regex_replace", &[I64, I64, I64, I64, I64, I64], &[I64]), // pattern, text, replacement -> RuntimeValue
    RuntimeFuncSpec::new("sffi_regex_replace_all", &[I64, I64, I64, I64, I64, I64], &[I64]), // pattern, text, replacement -> RuntimeValue
    RuntimeFuncSpec::new("sffi_regex_split", &[I64, I64, I64, I64], &[I64]), // pattern, text -> RuntimeValue
    RuntimeFuncSpec::new("sffi_regex_split_n", &[I64, I64, I64, I64, I64], &[I64]), // pattern, text, n -> RuntimeValue
    // =========================================================================
    // BDD test framework SFFI (for native/SMF test execution modes)
    // =========================================================================
    RuntimeFuncSpec::new("rt_bdd_describe_start", &[I64, I64], &[]), // name_ptr, name_len
    RuntimeFuncSpec::new("rt_bdd_describe_end", &[], &[]),
    RuntimeFuncSpec::new("rt_bdd_it_start", &[I64, I64], &[]), // name_ptr, name_len
    RuntimeFuncSpec::new("rt_bdd_it_end", &[I64], &[]),        // passed
    RuntimeFuncSpec::new("rt_bdd_has_failure", &[], &[I64]),
    RuntimeFuncSpec::new("rt_bdd_record_result", &[I64], &[]),
    RuntimeFuncSpec::new("rt_bdd_executed_total", &[], &[I64]),
    RuntimeFuncSpec::new("rt_bdd_failed_total", &[], &[I64]),
    RuntimeFuncSpec::new("rt_bdd_note_skip", &[], &[]),
    RuntimeFuncSpec::new("rt_bdd_skip_tag_rv", &[I64], &[]),
    RuntimeFuncSpec::new("rt_bdd_expect_fail", &[I64, I64], &[]), // msg_ptr, msg_len
    RuntimeFuncSpec::new("rt_bdd_fail_rv", &[I64], &[]),           // msg (RuntimeValue text)
    RuntimeFuncSpec::new("rt_bdd_expect_eq", &[I64, I64], &[]),   // actual, expected
    RuntimeFuncSpec::new("rt_bdd_expect_truthy", &[I64], &[]),    // value
    RuntimeFuncSpec::new("rt_bdd_before_each", &[I64], &[]),      // block (fn ptr)
    RuntimeFuncSpec::new("rt_bdd_after_each", &[I64], &[]),       // block (fn ptr)
    RuntimeFuncSpec::new("rt_bdd_format_results", &[], &[I64]),   // -> failures count
    RuntimeFuncSpec::new("rt_bdd_clear_state", &[], &[]),
    // RuntimeValue-based BDD wrappers (for Cranelift codegen)
    RuntimeFuncSpec::new("rt_bdd_describe_start_rv", &[I64], &[]), // name as RuntimeValue string
    RuntimeFuncSpec::new("rt_bdd_it_start_rv", &[I64], &[]),       // name as RuntimeValue string
    RuntimeFuncSpec::new("rt_bdd_expect_eq_rv", &[I64, I64], &[]), // actual, expected as RuntimeValues
    RuntimeFuncSpec::new("rt_bdd_expect_truthy_rv", &[I64], &[]),  // value as RuntimeValue
    // Runtime profiler SFFI
    RuntimeFuncSpec::new("rt_profiler_record_call", &[I64, I64], &[]), // name_ptr, name_len
    RuntimeFuncSpec::new("rt_profiler_record_return", &[], &[]),
    RuntimeFuncSpec::new("rt_profiler_is_active", &[], &[I32]),
    // =========================================================================
    // Dynamic Loading (WFFI)
    // =========================================================================
    // Pure-Simple collection helpers implemented by the C SFFI runtime.
    RuntimeFuncSpec::new("spl_ordered_key_cmp", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_erased_key_hash", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_begin", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_note_size", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_note_lookup", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_note_materialization", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_note_hash_probe", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_note_filter", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_note_loop", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_finish", &[], &[I64]),
    RuntimeFuncSpec::new("spl_collection_capture_abort", &[], &[I64]),
    // GPU registry raw ABI. path returns a borrowed C pointer represented as
    // an address-sized I64 in this runtime ABI, never a managed Text value.
    RuntimeFuncSpec::new("rt_gpu_provider_loaded", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_abi_version", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_backend_bits", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_capability_bits", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_identity", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_generation", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_provider_mapping_retain_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_provider_mapping_release_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_provider_mapping_selected_identity_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_provider_context_scope_enter_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_provider_context_scope_leave_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_provider_context_create_detached_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_provider_context_destroy_detached_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_artifact_digest_word", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_path", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_unload", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_session_open", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_session_close", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_resource_alloc", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_resource_release", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_submit_raw", &[I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_wait_raw", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_readback_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_device_identity_raw", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_completion_release", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_quarantine_drain", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_session_authority_word", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_resource_authority_word", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_completion_authority_word", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_gpu_provider_device_image_authority_word", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_dlopen", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_backend_plugin_run_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_backend_plugin_describe_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_dlopen_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_dlsym", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_dlsym_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_dlsym_process_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_dynlib_snapshot_linux", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_dlclose", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_wffi_call_i64", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_wffi_call_i32_i64_u32_u32_f64_bits", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_wffi_call_i64_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_wffi_try_call_i64_out", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_wffi_call_bool0_checked", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_wffi_call_bool1_checked", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "spl_wffi_call_i64_into_bytes",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("spl_wffi_call_i64_with_bytes", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "spl_wffi_call_i64_with_bytes_checked",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_provider_query_v1_call", &[I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_cli_command_v1_call", &[I64, I64, I64, I64, I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_host_dynlib_open", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_host_dynlib_symbol", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_host_dynlib_close", &[I64], &[I64]),
    RuntimeFuncSpec::new("spl_wffi_call_f64", &[I64, I64, I64], &[F64]),
    RuntimeFuncSpec::new("spl_wffi_call_f64_checked", &[I64, I64, I64], &[I64]),
    // Call-scoped packed-byte adapters for optional GPU/font providers.
    RuntimeFuncSpec::new("rt_font_load_array", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_metal_load_library_array", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_fonts_call_init_blob", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_fonts_call_init_path", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("spl_fonts_call_layout_text", &[I64, I64, I64, I64], &[I64]),
    // Restored 2026-08-11: entries dropped by the stale-snapshot half of 6e2f613d302.
    RuntimeFuncSpec::new("rt_array_each", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_free_deep", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_free_deep_numbers", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_map", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_reduce", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_remove", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_insert", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_reversed", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_clear", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_collection_remove", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_collection_set", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_memset_d32", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_drop", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_is_char_device", &[I64, I64], &[I8]), // path_ptr, path_len -> bool
    RuntimeFuncSpec::new("rt_find", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_map", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_native_cmp", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_package_chmod", &[I64, I64, I32], &[I32]), // path_ptr, path_len, mode -> i32
    RuntimeFuncSpec::new("rt_package_copy_file", &[I64, I64, I64, I64], &[I32]), // src(ptr,len), dst(ptr,len) -> i32
    RuntimeFuncSpec::new("rt_package_create_symlink", &[I64, I64, I64, I64], &[I32]), // target(ptr,len), link(ptr,len) -> i32
    RuntimeFuncSpec::new("rt_package_create_tarball", &[I64, I64, I64, I64], &[I32]), // src(ptr,len), out(ptr,len) -> i32
    RuntimeFuncSpec::new("rt_package_exists", &[I64, I64], &[I32]),                   // path_ptr, path_len -> i32
    RuntimeFuncSpec::new("rt_package_extract_tarball", &[I64, I64, I64, I64], &[I32]), // tar(ptr,len), dest(ptr,len) -> i32
    RuntimeFuncSpec::new("rt_package_file_size", &[I64, I64], &[I64]),                 // path_ptr, path_len -> i64
    RuntimeFuncSpec::new("rt_package_is_dir", &[I64, I64], &[I32]),                    // path_ptr, path_len -> i32
    RuntimeFuncSpec::new("rt_package_mkdir_all", &[I64, I64], &[I32]),                 // path_ptr, path_len -> i32
    RuntimeFuncSpec::new("rt_package_remove_dir_all", &[I64, I64], &[I32]),            // path_ptr, path_len -> i32
    RuntimeFuncSpec::new("rt_package_sha256", &[I64, I64], &[I64]), // path_ptr, path_len -> RuntimeValue(text)
    RuntimeFuncSpec::new("rt_pop", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_push", &[I64, I64], &[I64]),
    // dst, src, dst_off, src_off, count -> count written (bulk in-place span copy)
    RuntimeFuncSpec::new("rt_array_write_span", &[I64, I64, I64, I64, I64], &[I64]),
    // dst, dst_off, count, value -> count written (bulk in-place volatile fill)
    RuntimeFuncSpec::new("rt_array_fill_span", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_reverse", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_reverse_mut", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sha384_digest", &[I64], &[I64]), // [u8] -> 48-byte [u8]
    RuntimeFuncSpec::new("rt_sha512_digest", &[I64], &[I64]), // [u8] -> 64-byte [u8]
    RuntimeFuncSpec::new("rt_sort", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_capitalize", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_center", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_char_count", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_to_digit", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_chomp", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_find_all", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_is_alnum", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_is_alpha", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_is_digit", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_is_whitespace", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_pad_left", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_pad_right", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_partition", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_remove_prefix", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_remove_suffix", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_repeat", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_replace_first", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_rpartition", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_sorted", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_split_limit", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_squeeze", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_substr", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_substr_from", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_swapcase", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_title", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_trim_end_matches", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_trim_start_matches", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_zfill", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_take", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_terminal_stdout_is_tty", &[], &[I8]), // () -> C bool (C, Rust and simple_core lanes agree)
    RuntimeFuncSpec::new("rt_tls13_sha256", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_value_unbox_int", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_xxh3_128_text", &[I64], &[I64]), // text -> 32-hex XXH3-128
    // Caret JIT extern wave 1 (jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13).
    // Signatures transcribed from the `#[no_mangle] extern "C"` Rust definitions; text and
    // array parameters are tagged RuntimeValues (I64), `bool` is I8, raw pointers are I64.
    RuntimeFuncSpec::new("rt_debug_exit_success", &[], &[]),
    RuntimeFuncSpec::new("rt_fd_stat_snapshot_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_fd_pread", &[I32, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_fd_pwrite", &[I32, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_madvise", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_msync", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_exists_str", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_file_mode", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_modified", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_file_modified_time", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_heap_array_capacity_bytes", &[], &[I64]),
    RuntimeFuncSpec::new("rt_heap_aux_live_bytes", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mem_attr_enabled", &[], &[I64]),
    RuntimeFuncSpec::new("rt_io_file_meta_created", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_file_meta_flags", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_file_meta_modified", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_file_set_permissions", &[I64, I8], &[I8]),
    RuntimeFuncSpec::new("rt_io_file_write", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_io_file_write_all", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_par_atomic_i64_is_lock_free", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_atomic_load_i64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_atomic_add_i64", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_atomic_sub_i64", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_atomic_xchg_i64", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_atomic_cmpxchg_i64", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_atomic_min_i64", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_atomic_max_i64", &[I64, I64], &[I64]),
    // Structured logging configuration and emission (runtime_native.c == log_sffi.rs == src/app/io/mod.spl)
    RuntimeFuncSpec::new("rt_log_set_global_level", &[I64], &[]),
    RuntimeFuncSpec::new("rt_log_get_global_level", &[], &[I64]),
    RuntimeFuncSpec::new("rt_log_set_scope_level", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_get_scope_level", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_log_clear_scope_levels", &[], &[]),
    RuntimeFuncSpec::new("rt_log_emit", &[I64, I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_is_enabled", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_path_extension", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_path_filename", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_print_err", &[I64], &[]),
    RuntimeFuncSpec::new("rt_process_hwm_kib", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_last_child_peak_rss_kib", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_last_child_peak_commit_kib", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_last_child_cpu_ms", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_rss_kib", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_tuple", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_bounded_tuple", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_bounded_observed_tuple_v1", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_bounded_environment_tuple_v1", &[I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_bounded_admitted_tuple_v1", &[I64, I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_run_with_limits_tuple", &[I64, I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_async_environment_v1", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_async_env_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pty_close", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pty_exit_code_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pty_hangup", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_pty_is_running", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pty_read", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pty_resize", &[I64, I32, I32], &[I8]),
    RuntimeFuncSpec::new("rt_pty_write", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pty_write_bytes_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pty_open", &[I32, I32], &[I32]),
    RuntimeFuncSpec::new("rt_pty_spawn", &[I32, I64], &[I64]),
    RuntimeFuncSpec::new("rt_random_hex", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_random_randint", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_random_uniform", &[F64, F64], &[F64]),
    RuntimeFuncSpec::new("rt_dns_lookup", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dns_lookup_cancel", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_dns_lookup_poll", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dns_lookup_start", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dns_lookup_timeout_ms", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_interp_cstr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_parse_int", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_text_to_bytes", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pbkdf2_hmac_sha1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pbkdf2_hmac_sha256", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pbkdf2_hmac_sha384", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_pbkdf2_hmac_sha512", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_serial_open", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_serial_close", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_serial_read", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_serial_write", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_serial_set_timeout", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_serial_flush", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_serial_relay", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_shell_exec", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_stdin_read", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_stdin_read_all", &[], &[I64]),
    RuntimeFuncSpec::new("rt_stdin_read_timeout_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_from_byte_array", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_string_to_byte_array", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_term_flush", &[], &[I32]),
    RuntimeFuncSpec::new("rt_term_write", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_text_validate_utf8", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_transient_array_scope_identity_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_allocation_owner_identity_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_transient_array_scope_state_v1", &[], &[I64]),
    // Caret JIT extern wave 2: scalar-ABI C runtime exports (int64_t/double/void only).
    RuntimeFuncSpec::new("rt_alloc_probe_count_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_alloc_probe_coverage_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_alloc_probe_reset_v1", &[], &[]),
    RuntimeFuncSpec::new("rt_mem_guard_stats", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mem_harden_check_native", &[], &[I64]),
    RuntimeFuncSpec::new("rt_time_now_seconds", &[], &[I64]),
    RuntimeFuncSpec::new("rt_time_now_seconds_f64", &[], &[F64]),
    RuntimeFuncSpec::new("rt_linux_group_stream_release_inherited_v2", &[], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_alloc_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_free_v1", &[I64], &[]),
    RuntimeFuncSpec::new("rt_windows_private_root_open_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_root_ready_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_directory_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_file_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_check_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_file_write_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_file_seal_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_file_size_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_file_read_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_publish_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_root_close_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_file_close_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_root_open_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_root_ready_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_directory_v2", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_file_open_v2", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_file_check_v2", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_file_size_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_file_read_v2", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_root_close_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_read_file_close_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_roots_same_directory_v2", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_adopt_published_read_v2", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_private_stage_discard_v2", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_open_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_live_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_read_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_publish_v1", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_replace_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_compare_replace_v1", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_consumption_claim_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_windows_journal_close_v1", &[I64], &[I64]),
    // Host runtime & container/workspace capability ABIs
    RuntimeFuncSpec::new("rt_host_memory_headroom_bytes_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_mkdir", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sleep_nanos", &[I64], &[]),
    RuntimeFuncSpec::new("rt_win_compare_object_handles", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_windows_pty_owner_thread_guard_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_windows_pipe_file_mode_v1", &[I64, I64, I64, I32], &[I64]),
    RuntimeFuncSpec::new("rt_workspace_storage_open_v1", &[I64, I64, I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_workspace_storage_observe_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_workspace_storage_release_if_absent_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_workspace_storage_forget_released_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_workspace_storage_close_retained_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_workspace_storage_prepare_executable_v1",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_linux_container_user_open_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_container_user_observe_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_container_user_close_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_container_containment_capture_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_container_containment_observe_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_container_containment_close_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_linux_container_containment_kernel_observe_v1",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    // Direct Win32/NT system DLL SFFI specs (resolved at JIT link via dlsym_lookup)
    RuntimeFuncSpec::new("BCryptOpenAlgorithmProvider", &[I64, I64, I64, I32], &[I32]),
    RuntimeFuncSpec::new("BCryptCreateHash", &[I64, I64, I64, I32, I64, I32, I32], &[I32]),
    RuntimeFuncSpec::new("BCryptHashData", &[I64, I64, I32, I32], &[I32]),
    RuntimeFuncSpec::new("BCryptFinishHash", &[I64, I64, I32, I32], &[I32]),
    RuntimeFuncSpec::new("BCryptDestroyHash", &[I64], &[I32]),
    RuntimeFuncSpec::new("BCryptCloseAlgorithmProvider", &[I64, I32], &[I32]),
    RuntimeFuncSpec::new("BCryptGenRandom", &[I64, I64, I32, I32], &[I32]),
    RuntimeFuncSpec::new(
        "NtCreateFile",
        &[I64, I32, I64, I64, I64, I32, I32, I32, I32, I64, I32],
        &[I32],
    ),
    RuntimeFuncSpec::new("NtQueryVolumeInformationFile", &[I64, I64, I64, I32, I32], &[I32]),
    RuntimeFuncSpec::new("NtOpenDirectoryObject", &[I64, I32, I64], &[I32]),
    RuntimeFuncSpec::new("NtQueryDirectoryObject", &[I64, I64, I32, I8, I8, I64, I64], &[I32]),
    RuntimeFuncSpec::new("NtOpenSymbolicLinkObject", &[I64, I32, I64], &[I32]),
    RuntimeFuncSpec::new("NtQuerySymbolicLinkObject", &[I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("NtQuerySystemInformation", &[I32, I64, I32, I64], &[I32]),
    RuntimeFuncSpec::new("NtClose", &[I64], &[I32]),
    RuntimeFuncSpec::new("OpenThreadToken", &[I64, I32, I32, I64], &[I32]),
    RuntimeFuncSpec::new("OpenProcessToken", &[I64, I32, I64], &[I32]),
    RuntimeFuncSpec::new("GetTokenInformation", &[I64, I32, I64, I32, I64], &[I32]),
    RuntimeFuncSpec::new("EqualSid", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("GetSecurityInfo", &[I64, I32, I32, I64, I64, I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("GetSecurityDescriptorLength", &[I64], &[I32]),
    RuntimeFuncSpec::new("GetSecurityDescriptorControl", &[I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("IsValidAcl", &[I64], &[I32]),
    RuntimeFuncSpec::new("GetAclInformation", &[I64, I64, I32, I32], &[I32]),
    RuntimeFuncSpec::new("GetAce", &[I64, I32, I64], &[I32]),
    RuntimeFuncSpec::new("IsValidSid", &[I64], &[I32]),
    RuntimeFuncSpec::new("IsWellKnownSid", &[I64, I32], &[I32]),
    RuntimeFuncSpec::new("ConvertStringSecurityDescriptorToSecurityDescriptorW", &[I64, I32, I64, I64], &[I32]),
    RuntimeFuncSpec::new("LsaGetLogonSessionData", &[I64, I64], &[I32]),
    RuntimeFuncSpec::new("LsaFreeReturnBuffer", &[I64], &[I32]),
    RuntimeFuncSpec::new("SHGetKnownFolderPath", &[I64, I32, I64, I64], &[I32]),
    RuntimeFuncSpec::new("CoTaskMemFree", &[I64], &[]),
    // Seed-1 (#4411): JIT-reachable system/HTTP/piped-process/IPC SFFI bridges
    RuntimeFuncSpec::new("rt_black_box", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_hostname", &[], &[I64]),
    RuntimeFuncSpec::new("rt_http_request", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_piped", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_read_stdout", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_write_stdin_some", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_is_alive", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_process_close_piped", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_process_stdout_state", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_piped_exit_status_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_piped_generation_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_piped_environment_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_wait_readable_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_piped_split_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_read_stdout_bytes_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_read_stderr_bytes_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_read_stderr", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_stderr_state_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_write_stdin_bytes_some_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_close_stdin_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_piped_pid_for_generation_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_read_stdout_ref_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_stdout_state_ref_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_validate_piped_ref_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_write_stdin_some_ref_v1",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_process_is_piped_alive_ref_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_close_piped_ref_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_validate_byte_endpoint_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_byte_endpoint_state_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_read_byte_endpoint_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_close_byte_endpoint_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_connect_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_read_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_write_some_v1", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_local_unix_write_some_admitted_v1",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_local_unix_close_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_listen_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_accept_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_poll_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_read_now_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_write_some_now_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_listener_close_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_peer_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_shutdown_write_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_claim_request_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_local_unix_stage_stdout_v1",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_local_unix_read_handoff_now_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_adopt_byte_endpoint_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_local_unix_handoff_state_v1", &[I64], &[I64]),
    // Privilege drop + dropping spawn (runtime_privdrop_v1.h); text = (ptr, len).
    RuntimeFuncSpec::new("rt_privcred_new_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_from_user_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_add_group_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_uid_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_gid_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_group_count_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_group_at_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_drop_self_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privcred_free_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_new_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_arg_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_env_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_cred_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_join_procs_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_new_session_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_run_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_free_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_wait_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_stop_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_worker_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privspawn_socket_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_privdrop_jail_v1", &[], &[I64]),
    RuntimeFuncSpec::new("rt_file_open_under_root_read_v1", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_retained_private_credential_open_v1", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_retained_private_credential_state_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_retained_private_credential_error_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_retained_private_credential_read_v1", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_retained_private_credential_publish_v1",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_retained_private_credential_close_v1", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_stream_reserve_v2", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_stream_bind_v2", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_stream_abandon_unlaunched_v2",
        &[I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_process_stream_pid_v2", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_stream_retire_v2",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_process_read_stdout_owned_v2",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_process_stdout_state_owned_v2",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_process_validate_piped_owned_v2",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_process_write_stdin_some_owned_v2",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_process_input_enable_v1", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_input_install_v1",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_process_input_revoke_v1",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_process_input_state_v1", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_process_input_write_some_v1",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_linux_group_stream_admit_v2", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_linux_group_launch_stream_broker_v2",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_linux_group_stream_admit_profiled_v3",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_linux_group_launch_stream_broker_profiled_v3",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_linux_group_stream_verify_broker_profiled_v3",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_linux_group_parent_acquire_profiled_at_v3",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_linux_group_start_stream_profiled_v3",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new(
        "rt_linux_group_start_stream_v2",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_linux_group_collected_stream_v2", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_stream_no_child_scope_v2", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_stream_collect_no_child_v2", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_linux_group_stream_recover_lease_v2", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_hal_buffer_dispatch_compare_v3",
        &[I64, I64, I32, I32, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_buffer_dispatch_direct_v3",
        &[I64, I64, I32, I32, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_buffer_dispatch_configured_v3",
        &[I64, I64, I32, I32, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_buffer_access_issue_v3",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_hal_buffer_access_owner_init_v3", &[I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new(
        "rt_hal_buffer_access_publish_v3",
        &[I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_buffer_access_consume_v3",
        &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new("rt_hal_process_socket_lifecycle_init_v4", &[I64], &[I32]),
    RuntimeFuncSpec::new(
        "rt_hal_process_socket_register_spawn_v4",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_process_socket_register_attempt_v4",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_process_wait_dispatch_direct_v4",
        &[I64, I32, I32, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_process_wait_dispatch_compare_v4",
        &[I64, I32, I32, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_socket_connect_dispatch_direct_v4",
        &[I64, I32, I32, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new(
        "rt_hal_socket_connect_dispatch_compare_v4",
        &[I64, I32, I32, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
        &[I32],
    ),
    RuntimeFuncSpec::new("rt_hal_process_socket_hot_allocation_count_v4", &[], &[I64]),
    // Wave 8 (TODO 1446): exact Rust == Simple Bucket-5 contracts (without C twin).
    // Screenshot SFFI controls (`screenshot_sffi.rs` == `std/src/spec/screenshot.spl`).
    RuntimeFuncSpec::new("rt_screenshot_enable", &[], &[]),
    RuntimeFuncSpec::new("rt_screenshot_disable", &[], &[]),
    RuntimeFuncSpec::new("rt_screenshot_is_enabled", &[], &[I8]),
    RuntimeFuncSpec::new("rt_screenshot_set_refresh", &[I8], &[]),
    RuntimeFuncSpec::new("rt_screenshot_is_refresh", &[], &[I8]),
    RuntimeFuncSpec::new("rt_screenshot_clear_context", &[], &[]),
    RuntimeFuncSpec::new("rt_screenshot_clear_captures", &[], &[]),
    // Sandbox SFFI controls (`sffi/sandbox.rs` == `std/src/tooling/sandbox.spl`).
    RuntimeFuncSpec::new("rt_sandbox_reset", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_cpu_time", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_memory", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_fd_limit", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_thread_limit", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sandbox_disable_network", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_network_allowlist", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_network_blocklist", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_fs_readonly", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_set_fs_restricted", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_apply", &[], &[I8]),
    // Debugger SFFI hooks (`debug.rs` == `src/lib/nogc_sync_mut/sffi/debug.spl`).
    RuntimeFuncSpec::new("rt_debug_add_breakpoint", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_debug_continue", &[], &[]),
    RuntimeFuncSpec::new("rt_debug_current_file", &[], &[I64]),
    RuntimeFuncSpec::new("rt_debug_current_line", &[], &[I64]),
    RuntimeFuncSpec::new("rt_debug_is_active", &[], &[I64]),
    RuntimeFuncSpec::new("rt_debug_locals", &[], &[I64]),
    RuntimeFuncSpec::new("rt_debug_pause", &[], &[]),
    RuntimeFuncSpec::new("rt_debug_remove_all_breakpoints", &[], &[]),
    RuntimeFuncSpec::new("rt_debug_remove_breakpoint", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_debug_set_active", &[I64], &[]),
    RuntimeFuncSpec::new("rt_debug_set_step_mode", &[I64], &[]),
    RuntimeFuncSpec::new("rt_debug_stack_depth", &[], &[I64]),
    RuntimeFuncSpec::new("rt_debug_stack_trace", &[], &[I64]),
    // Diagram SFFI controls (`diagram_sffi.rs` == `std/src/spec/diagram.spl`).
    RuntimeFuncSpec::new("rt_diagram_enable", &[], &[]),
    RuntimeFuncSpec::new("rt_diagram_disable", &[], &[]),
    RuntimeFuncSpec::new("rt_diagram_clear", &[], &[]),
    RuntimeFuncSpec::new("rt_diagram_is_enabled", &[], &[I8]),
    RuntimeFuncSpec::new("rt_diagram_free_string", &[I64], &[]),
    // Curve25519 DH, sync primitives, hashers, CUDA event ns, WebSocket mask.
    RuntimeFuncSpec::new("rt_dh_curve25519_keypair", &[], &[I64]),
    RuntimeFuncSpec::new("rt_dh_curve25519_public_key", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dh_curve25519_shared_secret", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_dh_curve25519_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_once_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_once_call", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_once_is_completed", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_once_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_condvar_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_condvar_notify_one", &[I64], &[]),
    RuntimeFuncSpec::new("rt_condvar_notify_all", &[I64], &[]),
    RuntimeFuncSpec::new("rt_condvar_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_xxhash_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_xxhash_new_with_seed", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_xxhash_finish", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_xxhash_reset", &[I64], &[]),
    RuntimeFuncSpec::new("rt_xxhash_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sha1_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_sha1_reset", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sha1_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sha256_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_sha256_reset", &[I64], &[]),
    RuntimeFuncSpec::new("rt_sha256_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_cuda_event_elapsed_ns", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_ws_mask_bytes", &[I64, I64], &[I64]),
    // Wave 9 (TODO 1446): remaining exact Rust == Simple Bucket-5 contracts (without C twin).
    // Array ops (`value/collections.rs` == `simple_core/core_array_{query,ops}.spl`).
    RuntimeFuncSpec::new("rt_array_count", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_drop", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_fill", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_flatten", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_join", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_push_grow", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_push_no_grow", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_range", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_sort_desc", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_array_unique", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_array_zip", &[I64, I64], &[I64]),
    // Resource-limited isolated threads (`executor.rs` == `std/src/concurrency/threads.spl`).
    RuntimeFuncSpec::new("rt_thread_spawn_limited", &[I64, I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new(
        "rt_thread_spawn_limited_with_args",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_thread_join_limited", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_was_killed", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_get_violation_type", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_get_violation_value", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_is_done_limited", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_error_limited", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_id_limited", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_thread_free_limited", &[I64], &[]),
    // Concurrent map/queue/stack handles (`sffi/concurrent/{map,queue,stack}.rs` == `std/src/infra/concurrent.spl`).
    RuntimeFuncSpec::new("rt_concurrent_map_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_map_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_map_clear", &[I64], &[]),
    RuntimeFuncSpec::new("rt_concurrent_map_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_concurrent_queue_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_queue_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_queue_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_concurrent_stack_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_stack_free", &[I64], &[]),
    // Browser HTTP jobs (`value/net_http_job.rs` == `os/hosted/*` & `nogc_sync_mut/sffi/host.spl`).
    RuntimeFuncSpec::new(
        "rt_browser_http_job_start_public_limited",
        &[I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    RuntimeFuncSpec::new("rt_browser_http_job_poll", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_browser_http_job_take_response", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_browser_http_job_take_error", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_browser_http_job_cancel", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_browser_http_job_free", &[I64], &[I8]),
    // Pool handle queries/free (`sffi/concurrent/pool.rs` == `std/src/infra/alloc.spl`).
    RuntimeFuncSpec::new("rt_pool_available", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_capacity", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_free", &[I64], &[]),
    // Unix domain sockets (`value/net_uds.rs` == `nogc_sync_mut/service/extern.spl`).
    RuntimeFuncSpec::new("rt_unix_socket_accept", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_unix_socket_close", &[I64], &[I32]),
    // CLI dispatch/fix (`value/cli_sffi.rs` == `nogc_sync_mut/sffi/cli.spl`).
    RuntimeFuncSpec::new("rt_cli_dispatch_rust", &[I64, I64, I8, I8], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_fix", &[I64], &[I64]),
    // Numeric u64 kernels (`value/numeric_kernels.rs` == `simple_core/core_array_ops.spl`).
    RuntimeFuncSpec::new("rt_numeric_contains_u64", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_numeric_xor_sum_u64", &[I64, I64], &[I64]),
    // Future & mutex destructors (`async_gen.rs` == `core_async.spl`, `sync.rs` == `synchronization.spl`).
    RuntimeFuncSpec::new("rt_future_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_mutex_free", &[I64], &[]),
    // Wave 10 (TODO 1446): Bucket-6 Rust-only contracts (no C runtime.h or Simple extern fn twin).
    // BTreeSet SFFI (`value/hpcollections/btreeset.rs`).
    RuntimeFuncSpec::new("rt_btreeset_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_insert", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreeset_contains", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreeset_remove", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreeset_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_clear", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreeset_to_array", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_first", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_last", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_union", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_intersection", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_difference", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_symmetric_difference", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreeset_is_subset", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreeset_is_superset", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreeset_drop", &[I64], &[I8]),
    // HashSet SFFI (`value/hpcollections/hashset.rs`).
    RuntimeFuncSpec::new("rt_hashset_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_hashset_insert", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashset_contains", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashset_remove", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashset_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashset_clear", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashset_to_array", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashset_union", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashset_intersection", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashset_difference", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashset_symmetric_difference", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashset_is_subset", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashset_is_superset", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashset_drop", &[I64], &[I8]),
    // BTreeMap SFFI (`value/hpcollections/btreemap.rs`).
    RuntimeFuncSpec::new("rt_btreemap_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_insert", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreemap_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_contains_key", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreemap_remove", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_clear", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_btreemap_keys", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_values", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_entries", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_first_key", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_last_key", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_btreemap_drop", &[I64], &[I8]),
    // HashMap SFFI (`value/hpcollections/hashmap.rs`).
    RuntimeFuncSpec::new("rt_hashmap_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_hashmap_insert", &[I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashmap_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashmap_contains_key", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashmap_remove", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashmap_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashmap_clear", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_hashmap_keys", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashmap_values", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashmap_entries", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_hashmap_drop", &[I64], &[I8]),
    // Numeric kernels (`value/numeric_kernels.rs`).
    RuntimeFuncSpec::new("rt_numeric_active_simd_tier", &[], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_add_f32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_mul_f32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_fma_f32", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_dot_f32", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_sum_f32", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_min_f32", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_max_f32", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_add_f64", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_mul_f64", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_numeric_fma_f64", &[I64, I64, I64], &[I64]),
    // Structured logging convenience & RuntimeValue wrappers (`value/log_sffi.rs`).
    RuntimeFuncSpec::new("rt_log_emit_rv", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_fatal", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_error", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_warn", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_info", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_debug", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_trace", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_verbose", &[I64, I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_log_level_name", &[I64], &[I64]),
    // Resource leak registry (`value/sffi/resource_registry.rs`).
    RuntimeFuncSpec::new("rt_resource_registry_register", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_resource_registry_unregister", &[I64], &[]),
    RuntimeFuncSpec::new("rt_resource_registry_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_resource_registry_has_leaks", &[], &[I8]),
    RuntimeFuncSpec::new("rt_resource_registry_leak_report", &[], &[I64]),
    RuntimeFuncSpec::new("rt_resource_registry_clear", &[], &[]),
    RuntimeFuncSpec::new("rt_resource_registry_close_all", &[], &[]),
    RuntimeFuncSpec::new("rt_resource_registry_free_string", &[I64], &[]),
    // Sandbox remaining query/cleanup controls (`value/sffi/sandbox.rs`).
    RuntimeFuncSpec::new("rt_sandbox_set_fs_overlay", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_cleanup", &[], &[]),
    RuntimeFuncSpec::new("rt_sandbox_is_configured", &[], &[I8]),
    RuntimeFuncSpec::new("rt_sandbox_get_cpu_time", &[], &[I64]),
    RuntimeFuncSpec::new("rt_sandbox_get_memory", &[], &[I64]),
    RuntimeFuncSpec::new("rt_sandbox_get_network_mode", &[], &[I8]),
    RuntimeFuncSpec::new("rt_sandbox_get_fs_mode", &[], &[I8]),
    // Semaphore SFFI (`value/sync_semaphore.rs`).
    RuntimeFuncSpec::new("rt_semaphore_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_semaphore_acquire", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_semaphore_try_acquire", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_semaphore_acquire_timeout", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_semaphore_release", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_semaphore_count", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_semaphore_free", &[I64], &[]),
    // Barrier SFFI (`value/sync_barrier.rs`).
    RuntimeFuncSpec::new("rt_barrier_new", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_barrier_wait", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_barrier_thread_count", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_barrier_free", &[I64], &[]),
    // RwLock unlock compatibility no-ops (`value/sffi/sync.rs`).
    RuntimeFuncSpec::new("rt_rwlock_unlock_read", &[I64], &[]),
    RuntimeFuncSpec::new("rt_rwlock_unlock_write", &[I64], &[]),
    // Legacy SIMD AES lane-array ABI (`value/simd_aes_ops.rs`).
    RuntimeFuncSpec::new(
        "rt_simd_aes_round_u8x16_lanes",
        &[
            I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
            I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
            I64,
        ],
        &[],
    ),
    RuntimeFuncSpec::new(
        "rt_simd_aes_round_last_u8x16_lanes",
        &[
            I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
            I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
            I64,
        ],
        &[],
    ),
    // Wave 11 (TODO 1446): Remaining Bucket-6 Rust-only contracts (no C runtime.h or Simple extern fn twin).
    // Security runtime (`security_runtime.rs`).
    RuntimeFuncSpec::new("rt_security_audit_events", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_audit_failure", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_audit_start", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_security_audit_success", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_enter_gate", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_enter_sandbox", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_exit_gate", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_exit_sandbox", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_gate_depth", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_host_import_allowed", &[I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_security_host_import_denials", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_last_audit_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_last_gate_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_last_host_import_allowed", &[], &[I8]),
    RuntimeFuncSpec::new("rt_security_last_policy_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_last_sandbox_backend_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_last_sandbox_capability_allowed", &[], &[I8]),
    RuntimeFuncSpec::new("rt_security_last_sandbox_capability_handles", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_last_sandbox_id", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_load_registry_sdn", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_security_loaded_registry_entries", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_policy_allowed", &[], &[I8]),
    RuntimeFuncSpec::new("rt_security_policy_checks", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_register_policy", &[I64, I8], &[]),
    RuntimeFuncSpec::new("rt_security_register_sandbox", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_require_policy", &[I64], &[]),
    RuntimeFuncSpec::new("rt_security_reset_counters", &[], &[]),
    RuntimeFuncSpec::new("rt_security_sandbox_capability_allowed", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_security_sandbox_capability_denials", &[], &[I64]),
    RuntimeFuncSpec::new("rt_security_sandbox_registered", &[], &[I8]),
    // Parallel kernel runtime (`parallel.rs`).
    RuntimeFuncSpec::new("rt_par_barrier", &[], &[]),
    RuntimeFuncSpec::new("rt_par_global_id", &[I32], &[I64]),
    RuntimeFuncSpec::new("rt_par_global_size", &[I32], &[I64]),
    RuntimeFuncSpec::new("rt_par_group_id", &[I32], &[I64]),
    RuntimeFuncSpec::new("rt_par_launch", &[I64, I64, I64, I64, I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_par_launch_1d", &[I64, I64, I64], &[I32]),
    RuntimeFuncSpec::new("rt_par_local_id", &[I32], &[I64]),
    RuntimeFuncSpec::new("rt_par_local_size", &[I32], &[I64]),
    RuntimeFuncSpec::new("rt_par_mem_fence", &[I32], &[]),
    RuntimeFuncSpec::new("rt_par_num_groups", &[I32], &[I64]),
    RuntimeFuncSpec::new("rt_par_shared_alloc", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_par_shared_reset", &[], &[]),
    // GEMM / matrix runtime (`gemm_runtime.rs`).
    RuntimeFuncSpec::new("__simple_runtime_gemm_add", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("__simple_runtime_matrix_f64_cols", &[I64], &[I64]),
    RuntimeFuncSpec::new("__simple_runtime_matrix_f64_free", &[I64], &[]),
    RuntimeFuncSpec::new("__simple_runtime_matrix_f64_get", &[I64, I64, I64], &[F64]),
    RuntimeFuncSpec::new("__simple_runtime_matrix_f64_new", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("__simple_runtime_matrix_f64_rows", &[I64], &[I64]),
    // Diagram tracer SFFI (`value/diagram_sffi.rs`).
    RuntimeFuncSpec::new("rt_diagram_arch_entity_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_diagram_clear_context", &[], &[]),
    RuntimeFuncSpec::new("rt_diagram_event_count", &[], &[I64]),
    RuntimeFuncSpec::new("rt_diagram_is_architectural", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_diagram_set_context", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_diagram_trace_call", &[I64], &[]),
    // Thread-local storage SFFI (`value/sffi/concurrent/tls.rs`).
    RuntimeFuncSpec::new("rt_tls_clear", &[I64], &[]),
    RuntimeFuncSpec::new("rt_tls_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_tls_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_new", &[], &[I64]),
    RuntimeFuncSpec::new("rt_tls_remove", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls_set", &[I64, I64, I64], &[]),
    // Vulkan graphics runtime (`vulkan_graphics_runtime_*.rs`).
    RuntimeFuncSpec::new("rt_vulkan_acquire_next_image", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_fence", &[], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_map_memory", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_present", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_reset_fence", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_unmap_memory", &[I64], &[I64]),
    // GPU backend selector (`value/gpu_backend.rs`).
    RuntimeFuncSpec::new("rt_gpu_backend_available", &[I64, I32], &[I32]),
    RuntimeFuncSpec::new("rt_gpu_backend_get", &[], &[I32]),
    RuntimeFuncSpec::new("rt_gpu_backend_is_available", &[I32], &[I32]),
    RuntimeFuncSpec::new("rt_gpu_backend_name", &[I32, I64, I32], &[I32]),
    RuntimeFuncSpec::new("rt_gpu_backend_set", &[I32], &[I32]),
    // SFFI registry & object introspection (`value/sffi_registry.rs`, `value/sffi_object.rs`).
    RuntimeFuncSpec::new("rt_sffi_clear_registry", &[], &[]),
    RuntimeFuncSpec::new("rt_sffi_is_type", &[I64, I32], &[I8]),
    RuntimeFuncSpec::new("rt_sffi_object_handle", &[I64], &[I32]),
    RuntimeFuncSpec::new("rt_sffi_object_is_ffi", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_sffi_object_vtable", &[I64], &[I64]),
    // Cargo SFFI (`value/cargo_sffi.rs`).
    RuntimeFuncSpec::new("rt_cargo_build", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_cargo_check", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cargo_clean", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cargo_test", &[I64, I64], &[I64]),
    // CLI SFFI (`value/cli_sffi.rs`).
    RuntimeFuncSpec::new("rt_cli_handle_build", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_cli_run_qualify_ignore", &[I64], &[I64]),
    // DB bitmap ops (`value/db_accel_bitmap_ops.rs`).
    RuntimeFuncSpec::new("rt_db_accel_bitmap_and_words", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_db_accel_bitmap_or_words", &[I64, I64], &[I64]),
    // Debug (`debug.rs`).
    RuntimeFuncSpec::new("rt_debug_list_breakpoints", &[], &[I64]),
    // Remaining Bucket-6 Rust-only singletons (`sys_exit` aligned in Wave 14).
    RuntimeFuncSpec::new("SCOPE_LEVELS_dot_has", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_browser_http_job_start", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_clear_args", &[], &[]),
    RuntimeFuncSpec::new("rt_closure_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_concurrent_stack_len", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_dict_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_generator_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_mutex_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_net_free_addr_string", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_object_class_id", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_object_field_count", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_object_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_ps_torch_tensor_from_bits_1d", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_range_inclusive", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_read_file_str", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sha1_finish_base64", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tuple_free", &[I64], &[]),
    RuntimeFuncSpec::new("rt_unix_socket_free_buf", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_write_u32s_to_raw_checksum", &[I64, I64, I64], &[I64]),
    // Wave 12 Bucket 3: clean C+Simple without compiler_rust/runtime twin (8).
    // (Skipped in Wave 12: __simple_runtime_init/shutdown void in C vs -> i64 in core_values.spl;
    // rt_opencl_create_program/kernel reconciled in Wave 13 via (ptr, len) text_arg_indices.)
    RuntimeFuncSpec::new("rt_webgpu_is_available", &[], &[I8]),
    RuntimeFuncSpec::new("rt_webgpu_init", &[], &[I8]),
    RuntimeFuncSpec::new("rt_webgpu_shutdown", &[], &[I8]),
    RuntimeFuncSpec::new("rt_webgpu_create_surface", &[I32, I32], &[I64]),
    RuntimeFuncSpec::new("rt_webgpu_destroy_surface", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_simple_sandbox_section_start", &[], &[I64]),
    RuntimeFuncSpec::new("rt_simple_sandbox_section_end", &[], &[I64]),
    RuntimeFuncSpec::new("rt_process_spawn_session_value", &[I64, I64], &[I64]),
    // Wave 12 Bucket 4: clean C-only (5).
    RuntimeFuncSpec::new("rt_engine2d_simd_fill_u32", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_engine2d_simd_copy_u32", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_process_owned_cancel", &[I64, I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_process_owned_cancel_value", &[I64, I64, I64, I64], &[I8]),
    RuntimeFuncSpec::new("rt_process_owned_terminate", &[I64, I64], &[I8]),
    // Wave 12 Bucket 1: aligned C runtime_native.c int64_t -> bool matching Rust+Simple (2).
    RuntimeFuncSpec::new("rt_event_loop_close", &[I64], &[I8]),
    RuntimeFuncSpec::new("rt_event_loop_deregister", &[I64, I64], &[I8]),
    // Wave 12 Bucket 5: aligned text_arg_indices & RuntimeValue/I64 ABI parity (22).
    RuntimeFuncSpec::new("rt_sandbox_add_allowed_domain", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_sandbox_add_blocked_domain", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_sandbox_add_read_path", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_sandbox_add_write_path", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_unix_socket_listen", &[I64, I64, I32], &[I64]),
    RuntimeFuncSpec::new("rt_unix_socket_send", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_sha1_write", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_sha1_finish", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sha1_finish_bytes", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sha256", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sha256_write", &[I64, I64, I64], &[]),
    RuntimeFuncSpec::new("rt_sha256_finish", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_sha256_finish_bytes", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_condvar_wait", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_condvar_wait_timeout", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_map_get", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_map_remove", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_queue_push", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_concurrent_queue_pop", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_concurrent_stack_push", &[I64, I64], &[]),
    RuntimeFuncSpec::new("rt_concurrent_stack_pop", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_acquire", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_pool_release", &[I64, I64], &[]),
    // Wave 13 Bucket 1: aligned runtime_dynload.c rt_vulkan_* int8_t -> int64_t
    // matching vulkan_runtime_provider_v1.h / vulkan_graphics_runtime_*.rs (10) +
    // compile_glsl & create_compute_pipeline (2) + clean singletons (4).
    RuntimeFuncSpec::new("rt_vulkan_bind_buffer", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_bind_descriptors", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_bind_pipeline", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_compile_glsl", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_copy_buffer", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_create_compute_pipeline", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_descriptor_set", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_pipeline", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_destroy_swapchain", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_dispatch", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_submit_and_wait", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_vulkan_wait_idle", &[], &[I64]),
    RuntimeFuncSpec::new("rt_cuda_module_get_function", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_realloc", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_unix_socket_connect", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_webgpu_upload_pixels", &[I64, I64, I64, I32, I32], &[I8]),
    // Wave 13 Bucket 2: aligned runtime_https_openssl_core.c stub 4-arg -> 3-arg
    // matching Rust net_tls.rs (1; Bucket 2 exhausted).
    RuntimeFuncSpec::new("rt_tls_server_create_from_der", &[I64, I64, I64], &[I64]),
    // Wave 13 Bucket 3: aligned runtime_simd_dispatch.c + text_arg_indices (ptr, len) (2).
    RuntimeFuncSpec::new("rt_opencl_create_program", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_opencl_create_kernel", &[I64, I64, I64], &[I64]),
    // Wave 14 Bucket 6: aligned env_process.rs sys_exit_alias(code: i32 -> i64)
    // matching rt_exit (&[I64] -> &[]), runtime.h, and calls.rs alias (1; Bucket 6 exhausted).
    RuntimeFuncSpec::new("sys_exit", &[I64], &[]),
    // Wave 14 Bucket 7: baremetal C + Simple + interpreter verified TLS 1.3 HKDF (13)
    // and X25519 (2) RuntimeValue / i64 helpers (15; Bucket 7 exhausted).
    RuntimeFuncSpec::new("rt_tls13_hkdf_extract", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_extract_into", &[I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_into", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label", &[I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_into", &[I64, I64, I64, I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_derived", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_key", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_iv", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_finished", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_client_hs", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_server_hs", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_client_app", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_hkdf_expand_label_server_app", &[I64, I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_x25519_public_key", &[I64], &[I64]),
    RuntimeFuncSpec::new("rt_tls13_x25519_shared_secret", &[I64, I64], &[I64]),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simd_queries_preserve_native_return_widths() {
        for (name, result) in [
            ("rt_simd_has_sse", I8),
            ("rt_simd_has_avx", I8),
            ("rt_simd_has_avx2", I8),
            ("rt_simd_has_neon", I8),
            ("rt_simd_has_rvv", I8),
            ("rt_simd_detect_profile", I64),
            ("rt_simd_profile_name", I64),
            ("rt_simd_engine2d_neon_hits", I64),
            ("rt_simd_engine2d_neon_reset", I64),
            ("rt_mlkem_ntt_simd_backend", I64),
            ("rt_mlkem_ntt_simd_hits", I64),
            ("rt_mlkem_ntt_simd_observed_rvv_vlen_bits", I64),
            ("rt_mlkem_ntt_simd_reset", I64),
        ] {
            let spec = spec_for(name).unwrap_or_else(|| panic!("missing contract for {name}"));
            assert!(spec.params.is_empty(), "{name}");
            assert_eq!(spec.returns, [result], "{name}");
        }
        let batch = spec_for("rt_mlkem_ntt_simd_batch").expect("missing contract for rt_mlkem_ntt_simd_batch");
        assert_eq!(batch.params, [I64, I8]);
        assert_eq!(batch.returns, [I64]);
        assert_eq!(batch.tier(), RuntimeFuncTier::Ext);
        let as_int_wide = spec_for("rt_value_as_int_wide").expect("missing contract for rt_value_as_int_wide");
        assert_eq!(as_int_wide.params, [I64]);
        assert_eq!(as_int_wide.returns, [I64]);
        assert_eq!(as_int_wide.tier(), RuntimeFuncTier::Core);
    }

    #[test]
    fn linux_owner_machine_signatures_preserve_all_ptr_len_pairs() {
        for (name, machine_arity) in [
            ("rt_linux_group_available_capacity_v1", 2),
            ("rt_linux_group_parent_acquire_v1", 4),
            ("rt_linux_group_parent_acquire_at_v2", 6),
            ("rt_linux_group_parent_release_v1", 1),
            ("rt_linux_group_launch_broker_v1", 5),
            ("rt_linux_group_start_v1", 18),
            ("rt_linux_group_poll_v1", 1),
            ("rt_linux_group_cancel_v1", 1),
            ("rt_linux_group_collect_v1", 1),
        ] {
            let spec = spec_for(name).expect("Linux C owner requires an explicit runtime signature");
            assert_eq!(spec.params, vec![I64; machine_arity], "{name}");
            assert_eq!(spec.returns, [I64], "{name}");
            assert_eq!(spec.tier(), RuntimeFuncTier::Sys, "{name}");
        }
    }

    #[test]
    fn collection_set_abi_is_registered_for_native_codegen() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_collection_set")
            .expect("erased Dict.set must be registered for native codegen");
        assert_eq!(spec.params, [I64, I64, I64]);
        assert_eq!(spec.returns, [I64]);
    }

    #[test]
    fn all_funcs_have_unique_names() {
        let mut names: Vec<&str> = RUNTIME_FUNCS.iter().map(|f| f.name).collect();
        names.sort();
        let original_len = names.len();
        names.dedup();
        assert_eq!(names.len(), original_len, "Duplicate function names found");
    }

    #[test]
    fn build_signature_works() {
        let spec = RuntimeFuncSpec::new("test", &[I64, I64], &[I64]);
        let sig = spec.build_signature(crate::codegen::shared::platform_call_conv());
        assert_eq!(sig.params.len(), 2);
        assert_eq!(sig.returns.len(), 1);
    }

    #[test]
    fn tcp_configuration_uses_boolean_abi() {
        for name in [
            "rt_io_tcp_set_reuseaddr",
            "rt_io_tcp_set_reuseport",
            "rt_io_tcp_set_nonblocking",
            "rt_io_tcp_set_nodelay",
        ] {
            let spec = spec_for(name).expect("TCP configuration runtime spec");
            assert_eq!(spec.params, [I64, I8]);
            assert_eq!(spec.returns, [I8]);
        }
        for name in ["rt_io_tcp_bind_fd", "rt_io_tcp_listen"] {
            let spec = spec_for(name).expect("TCP descriptor runtime spec");
            assert_eq!(spec.params, [I64, I64]);
            assert_eq!(spec.returns, [I8]);
        }
    }

    #[test]
    fn tcp_flush_uses_boolean_abi() {
        let spec = spec_for("rt_io_tcp_flush").expect("TCP flush runtime spec");
        assert_eq!(spec.params, [I64]);
        assert_eq!(spec.returns, [I8]);
    }

    #[test]
    fn tcp_timeout_setters_use_scalar_boolean_abi() {
        for name in ["rt_io_tcp_set_read_timeout", "rt_io_tcp_set_write_timeout"] {
            let spec = spec_for(name).expect("TCP timeout runtime spec");
            assert_eq!(spec.params, [I64, I64]);
            assert_eq!(spec.returns, [I8]);
        }
    }

    #[test]
    fn tcp_shutdown_uses_boolean_abi() {
        let spec = spec_for("rt_io_tcp_shutdown").expect("TCP shutdown runtime spec");
        assert_eq!(spec.params, [I64, I64]);
        assert_eq!(spec.returns, [I8]);
    }

    #[test]
    fn tcp_connect_signatures_are_registered() {
        assert_eq!(spec_for("rt_io_tcp_connect").unwrap().params, [I64]);
        assert_eq!(spec_for("rt_io_tcp_connect_timeout").unwrap().params, [I64, I64]);
    }

    #[test]
    fn tcp_accept_timeout_signature_is_registered() {
        let spec = spec_for("rt_io_tcp_accept_timeout").expect("TCP accept timeout runtime spec");
        assert_eq!(spec.params, [I64, I64]);
        assert_eq!(spec.returns, [I64]);
    }

    #[test]
    fn udp_close_uses_boolean_abi() {
        let spec = spec_for("rt_io_udp_close").expect("UDP close runtime spec");
        assert_eq!(spec.params, [I64]);
        assert_eq!(spec.returns, [I8]);
    }

    #[test]
    fn udp_bind_uses_scalar_descriptor_abi() {
        let spec = spec_for("rt_io_udp_bind").expect("UDP bind runtime spec");
        assert_eq!(spec.params, [I64]);
        assert_eq!(spec.returns, [I64]);
    }

    #[test]
    fn all_funcs_have_a_tier() {
        // Every function should be classified into exactly one tier
        for spec in RUNTIME_FUNCS {
            let _tier = tier_of(spec.name);
            // Just ensure it doesn't panic
        }
    }

    #[test]
    fn rt_getpid_is_registered() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_getpid")
            .expect("rt_getpid must be registered for native codegen");
        assert!(spec.params.is_empty());
        assert_eq!(spec.returns, [I64]);
        assert_eq!(tier_of(spec.name), RuntimeFuncTier::Sys);
    }

    #[test]
    fn async_current_task_id_is_registered() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_async_current_task_id")
            .expect("rt_async_current_task_id must be registered for native codegen");
        assert!(spec.params.is_empty());
        assert_eq!(spec.returns, [I64]);
        assert_eq!(tier_of(spec.name), RuntimeFuncTier::Async);
    }

    #[test]
    fn executor_current_task_id_is_registered() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_executor_current_task_id")
            .expect("rt_executor_current_task_id must be registered for native codegen");
        assert!(spec.params.is_empty());
        assert_eq!(spec.returns, [I64]);
        assert_eq!(tier_of(spec.name), RuntimeFuncTier::Async);
    }

    #[test]
    fn array_extend_i64_is_registered_for_merge_lowering() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_array_extend_i64")
            .expect("rt_array_extend_i64 must be registered for Array.merge lowering");
        assert_eq!(spec.params, [I64, I64, I64]);
        assert_eq!(spec.returns, [I8]);
        assert_eq!(tier_of(spec.name), RuntimeFuncTier::Alloc);
    }

    #[test]
    fn fiber_task_identity_functions_are_registered() {
        let enter = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_fiber_enter_task_id")
            .expect("rt_fiber_enter_task_id must be registered for native codegen");
        assert_eq!(enter.params, [I64]);
        assert_eq!(enter.returns, [I64]);
        assert_eq!(tier_of(enter.name), RuntimeFuncTier::Async);

        let exit = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_fiber_exit_task_id")
            .expect("rt_fiber_exit_task_id must be registered for native codegen");
        assert_eq!(exit.params, [I64]);
        assert!(exit.returns.is_empty());
        assert_eq!(tier_of(exit.name), RuntimeFuncTier::Async);

        let current = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_fiber_current_task_id")
            .expect("rt_fiber_current_task_id must be registered for native codegen");
        assert!(current.params.is_empty());
        assert_eq!(current.returns, [I64]);
        assert_eq!(tier_of(current.name), RuntimeFuncTier::Async);
    }

    #[test]
    fn unified_current_task_id_is_registered() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_current_task_id")
            .expect("rt_current_task_id must be registered for native codegen");
        assert!(spec.params.is_empty());
        assert_eq!(spec.returns, [I64]);
        assert_eq!(tier_of(spec.name), RuntimeFuncTier::Async);
    }

    #[test]
    fn tier_classification_samples() {
        use RuntimeFuncTier::*;
        // Core
        assert_eq!(tier_of("rt_value_int"), Core);
        assert_eq!(tier_of("rt_enum_new"), Core);
        assert_eq!(tier_of("rt_function_not_found"), Core);
        assert_eq!(tier_of("simple_contract_check"), Core);
        assert_eq!(tier_of("rt_profiler_record_call"), Core);
        // Alloc
        assert_eq!(tier_of("rt_array_new"), Alloc);
        assert_eq!(tier_of("rt_string_concat"), Alloc);
        assert_eq!(tier_of("rt_object_new"), Alloc);
        assert_eq!(tier_of("rt_closure_new"), Alloc);
        assert_eq!(tier_of("rt_hashmap_new"), Alloc);
        assert_eq!(tier_of("rt_alloc"), Alloc);
        assert_eq!(tier_of("rt_struct_alloc"), Alloc);
        assert_eq!(tier_of("rt_struct_receiver_valid"), Alloc);
        // Sys
        assert_eq!(tier_of("rt_print_str"), Sys);
        assert_eq!(tier_of("rt_file_read_text"), Sys);
        assert_eq!(tier_of("rt_env_get"), Sys);
        assert_eq!(tier_of("rt_process_run"), Sys);
        assert_eq!(tier_of("sffi_regex_is_match"), Sys);
        assert_eq!(tier_of("rt_cli_version"), Sys);
        assert_eq!(tier_of("native_tcp_bind"), Sys);
        // Async
        assert_eq!(tier_of("rt_future_new"), Async);
        assert_eq!(tier_of("rt_actor_spawn"), Async);
        assert_eq!(tier_of("rt_channel_new"), Async);
        assert_eq!(tier_of("rt_channel_new_bounded"), Async);
        assert_eq!(tier_of("rt_channel_send_checked"), Async);
        assert_eq!(tier_of("rt_channel_recv_checked"), Async);
        assert_eq!(tier_of("rt_channel_try_recv_checked"), Async);
        assert_eq!(tier_of("rt_executor_start"), Async);
        assert_eq!(tier_of("rt_thread_spawn_isolated"), Async);
        assert_eq!(tier_of("rt_generator_new"), Async);
        assert_eq!(tier_of("rt_wait"), Async);
        // Ext
        assert_eq!(tier_of("rt_vec_sum"), Ext);
        assert_eq!(tier_of("rt_gpu_barrier"), Ext);
        assert_eq!(tier_of("rt_vk_available"), Ext);
        assert_eq!(tier_of("rt_metal_is_available"), Ext);
        assert_eq!(tier_of("rt_cranelift_module_new"), Ext);
        assert_eq!(tier_of("spl_cranelift_aot_isa_feature_v2"), Ext);
        assert_eq!(tier_of("rt_par_map"), Ext);
        assert_eq!(tier_of("rt_simd_aes_round_u8x16"), Ext);
    }

    #[test]
    fn struct_allocator_and_receiver_guard_signatures_are_registered() {
        let alloc = spec_for("rt_struct_alloc").expect("struct allocator runtime spec");
        assert_eq!(alloc.params, [I64]);
        assert_eq!(alloc.returns, [I64]);

        let valid = spec_for("rt_struct_receiver_valid").expect("struct receiver guard runtime spec");
        assert_eq!(valid.params, [I64, I64, I64]);
        assert_eq!(valid.returns, [I8]);
    }

    #[test]
    fn owned_process_receipt_abi_is_registered_with_bounded_inputs() {
        let spec = spec_for("rt_process_run_owned_bounded_value").expect("owned process runtime spec");
        assert_eq!(spec.params, [I64, I64, I64, I64, I64]);
        assert_eq!(spec.returns, [I64]);
        let v2 = spec_for("rt_process_run_owned_contained_bounded_v2_value")
            .expect("owned process v2 runtime spec");
        assert_eq!(v2.params, [I64, I64, I64, I64, I64, I64]);
        assert_eq!(v2.returns, [I64]);
        let pending = spec_for("rt_process_owned_v2_set_pending_limits")
            .expect("owned process v2 pending limits runtime spec");
        assert_eq!(pending.params, [I64, I64, I64, I64, I64]);
        assert_eq!(pending.returns, [I64]);
        let last = spec_for("rt_process_owned_v2_last_receipt_value")
            .expect("owned process v2 last receipt runtime spec");
        assert!(last.params.is_empty());
        assert_eq!(last.returns, [I64]);
    }

    #[test]
    fn owned_process_v3_opaque_adapter_abi_is_registered_without_authority_fields() {
        let start = spec_for("rt_process_owned_v3_start_value").expect("owned V3 start runtime spec");
        assert_eq!(start.params, [I64, I64, I64, I64, I64, I64, I64]);
        assert_eq!(start.returns, [I64]);
        for name in [
            "rt_process_owned_v3_poll_value",
            "rt_process_owned_v3_input_value",
            "rt_process_owned_v3_cancel_value",
            "rt_process_owned_v3_result_value",
            "rt_process_owned_v3_collect_value",
        ] {
            let spec = spec_for(name).unwrap_or_else(|| panic!("missing owned V3 adapter spec: {name}"));
            assert!(!spec.params.is_empty());
            assert_eq!(spec.returns, [I64]);
        }
        let release = spec_for("rt_process_owned_v3_release_value").expect("owned V3 release runtime spec");
        assert_eq!(release.params, [I64]);
        assert_eq!(release.returns, [I8]);
        let capabilities =
            spec_for("rt_process_owned_v3_capabilities_value").expect("owned V3 capability runtime spec");
        assert!(capabilities.params.is_empty());
        assert_eq!(capabilities.returns, [I64]);
        let limits = spec_for("rt_process_owned_v3_set_capture_limits_value")
            .expect("owned V3 independent capture runtime spec");
        assert_eq!(limits.params, [I64, I64, I64]);
        assert_eq!(limits.returns, [I64]);
        let observation = spec_for("rt_process_owned_v3_observation_value").expect("owned V3 observation runtime spec");
        assert_eq!(observation.params, [I64]);
        assert_eq!(observation.returns, [I64]);
    }

    #[test]
    fn owned_pinned_process_abi_is_length_safe_and_opaque() {
        let pin = spec_for("rt_process_pin_executable_owned_value").unwrap();
        assert_eq!(pin.params, [I64, I64]);
        assert_eq!(pin.returns, [I64]);
        let close = spec_for("rt_process_close_pinned_executable_owned_value").unwrap();
        assert_eq!(close.params, [I64]);
        assert_eq!(close.returns, [I32]);
        let digest = spec_for("rt_process_pinned_executable_sha256_value").unwrap();
        assert_eq!(digest.params, [I64]);
        assert_eq!(digest.returns, [I64]);
        let start = spec_for("rt_process_owned_v3_start_pinned_value").unwrap();
        assert_eq!(start.params, [I64, I64, I64, I64, I64, I64]);
        assert_eq!(start.returns, [I64]);
    }

    /// A C runtime function declared `bool rt_x(...)` only defines AL; x86-64
    /// SysV and Win64 leave RAX bits 8..63 undefined. Declaring such an import
    /// with an I64 return makes the caller read those bits: clang's
    /// `rt_process_is_running` ends `sete %bl; movl %ebx, %eax`, so the
    /// caller's saved RBX bits 8..31 leaked into the result and
    /// `not process_is_running(pid)` read false for an exited child
    /// (doc/08_tracking/bug/seed_native_inline_if_else_or_chain_false_2026-11-27.md).
    /// Every `bool` prototype in runtime.h with a spec must use I8, with no
    /// exceptions: the Rust and simple_core twins return plain `bool` too.
    /// Parser limit: only single-line prototypes that
    /// START with `bool` are seen (no `extern`/`static inline`/macro prefix, no
    /// split declarations) -- runtime.h has none of those forms today.
    #[test]
    fn runtime_h_bool_returns_use_i8_abi() {
        let header_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime/runtime.h");
        let header = std::fs::read_to_string(&header_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", header_path.display()));
        let mut checked = 0usize;
        let mut wrong = Vec::new();
        for line in header.lines() {
            let Some(rest) = line.trim_start().strip_prefix("bool") else {
                continue;
            };
            let rest = rest.trim_start();
            let Some(name) = rest.split(|c: char| c == '(' || c.is_whitespace()).next() else {
                continue;
            };
            if !name.starts_with("rt_") {
                continue;
            }
            let Some(spec) = spec_for(name) else { continue };
            checked += 1;
            if spec.returns != [I8] {
                wrong.push(format!("{name} returns {:?}", spec.returns));
            }
        }
        assert!(checked > 0, "no `bool rt_*` prototype in runtime.h matched a spec");
        assert!(
            wrong.is_empty(),
            "C `bool` runtime imports must declare an I8 return: {wrong:?}"
        );
    }

    /// Same garbage-high-bits class as the `bool` test above, for fixed-width
    /// integer returns: a C `uint8_t`/`uint16_t`/`uint32_t` function only defines
    /// the low bits of RAX, so its import must declare the narrow width and let
    /// the call site `uextend`/`sextend` it. Covers every single-line
    /// `[u]int{8,16,32}_t rt_*` prototype in runtime.h that has a spec (incl. the
    /// `rt_volatile_read_u*` family; the MMIO reads live in the baremetal runtime
    /// and are pinned by `mmio_and_volatile_reads_use_narrow_return_abi`).
    #[test]
    fn runtime_h_narrow_int_returns_use_narrow_abi() {
        let header_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime/runtime.h");
        let header = std::fs::read_to_string(&header_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", header_path.display()));
        let mut checked = 0usize;
        let mut wrong = Vec::new();
        for line in header.lines() {
            let line = line.trim_start();
            let Some((ty, rest)) = line.split_once(char::is_whitespace) else { continue };
            let want = match ty {
                "int8_t" | "uint8_t" => I8,
                "int16_t" | "uint16_t" => I16,
                "int32_t" | "uint32_t" => I32,
                _ => continue,
            };
            let Some(name) = rest.trim_start().split(|c: char| c == '(' || c.is_whitespace()).next() else {
                continue;
            };
            if !name.starts_with("rt_") {
                continue;
            }
            let Some(spec) = spec_for(name) else { continue };
            checked += 1;
            if spec.returns != [want] {
                wrong.push(format!("{name}: C {ty} but spec returns {:?}", spec.returns));
            }
        }
        assert!(checked > 0, "no narrow-int `rt_*` prototype in runtime.h matched a spec");
        assert!(wrong.is_empty(), "narrow C runtime returns must declare the narrow width: {wrong:?}");
    }

    #[test]
    fn mmio_and_volatile_reads_use_narrow_return_abi() {
        for (name, want) in [
            ("rt_mmio_read_u8", I8),
            ("rt_mmio_read_u16", I16),
            ("rt_mmio_read_u32", I32),
            ("rt_volatile_read_u8", I8),
            ("rt_volatile_read_u16", I16),
            ("rt_volatile_read_u32", I32),
            ("rt_volatile_read_u64", I64),
        ] {
            let spec = spec_for(name).unwrap_or_else(|| panic!("missing spec {name}"));
            assert_eq!(spec.params, [I64], "{name} params");
            assert_eq!(spec.returns, [want], "{name} return width");
        }
    }

    #[test]
    fn process_bool_sffi_specs_use_i8_return_abi() {
        let one: &[types::Type] = &[I64];
        let two: &[types::Type] = &[I64, I64];
        for (name, params) in [
            ("rt_process_is_running", one),
            ("rt_process_kill", one),
            ("rt_process_exists", one),
            ("rt_driver_cancel", two),
            ("rt_driver_supports_sendfile", one),
            ("rt_driver_supports_zero_copy", one),
        ] {
            let spec = spec_for(name).unwrap_or_else(|| panic!("missing bool-returning spec: {name}"));
            assert_eq!(spec.params, params, "{name} params");
            assert_eq!(spec.returns, [I8], "{name} must use I8 to match extern \"C\" fn -> bool");
        }
    }

    #[test]
    fn packed_byte_foreign_adapters_keep_array_owners_in_the_call_abi() {
        assert!(
            spec_for("rt_array_data_ptr_u8").is_none(),
            "the removed raw-pointer escape ABI must not be registerable"
        );
        let expected: &[(&str, &[cranelift_codegen::ir::Type])] = &[
            ("rt_cuda_module_load_data_array", &[I64]),
            (
                "rt_cuda_launch_kernel_name_array",
                &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
            ),
            ("rt_cuda_memcpy_htod_array", &[I64, I64, I64]),
            ("rt_font_load_array", &[I64]),
            ("rt_metal_load_library_array", &[I64, I64]),
            ("rt_vulkan_copy_to_buffer_array", &[I64, I64, I64, I64]),
            ("rt_vulkan_copy_to_buffer_u32_array", &[I64, I64, I64, I64]),
            ("rt_vulkan_copy_from_buffer_array", &[I64, I64, I64, I64]),
            ("rt_vulkan_copy_from_buffer_regions", &[I64, I64, I64]),
            ("rt_vulkan_copy_from_buffer_strided", &[I64, I64, I64, I64, I64, I64]),
            ("rt_vulkan_compile_spirv_array", &[I64]),
            ("rt_vulkan_push_constants_array", &[I64, I64, I64, I64]),
            ("rt_vulkan_present_buffer_regions", &[I64, I64, I64, I64, I64, I64]),
            ("spl_fonts_call_init_blob", &[I64, I64, I64]),
            ("spl_fonts_call_init_path", &[I64, I64]),
            ("spl_fonts_call_layout_text", &[I64, I64, I64, I64]),
            ("spl_wffi_call_i64_into_bytes", &[I64, I64, I64, I64, I64, I64, I64]),
            ("spl_wffi_call_i32_i64_u32_u32_f64_bits", &[I64, I64, I64, I64, I64]),
            ("spl_wffi_call_i64_with_bytes", &[I64, I64, I64, I64, I64, I64]),
        ];

        for &(name, params) in expected {
            let spec = spec_for(name).unwrap_or_else(|| panic!("missing packed-byte adapter ABI: {name}"));
            assert_eq!(spec.params, params, "wrong packed-byte adapter parameters for {name}");
            assert_eq!(spec.returns, [I64], "wrong packed-byte adapter result for {name}");
        }

        let file_write = spec_for("rt_file_write_bytes_array").expect("scoped file-write byte adapter ABI");
        assert_eq!(file_write.params, [I64, I64]);
        assert_eq!(file_write.returns, [I8]);
    }

    #[test]
    fn simpleos_syscall_adapters_keep_array_owners_in_the_call_abi() {
        let expected: &[(&str, &[cranelift_codegen::ir::Type])] = &[
            ("rt_simpleos_file_open_bytes", &[I64, I64]),
            ("rt_simpleos_file_read_bytes", &[I64, I64, I64]),
            ("rt_simpleos_file_write_bytes", &[I64, I64]),
            ("rt_simpleos_file_rename_bytes", &[I64, I64]),
            ("rt_simpleos_socket_bind_bytes", &[I64, I64]),
            ("rt_simpleos_socket_connect_bytes", &[I64, I64]),
            ("rt_simpleos_socket_send_bytes", &[I64, I64]),
            ("rt_simpleos_socket_recv_bytes", &[I64, I64, I64]),
        ];

        for &(name, params) in expected {
            let spec = spec_for(name).unwrap_or_else(|| panic!("missing SimpleOS syscall adapter ABI: {name}"));
            assert_eq!(spec.params, params, "wrong owner-preserving parameters for {name}");
            assert_eq!(spec.returns, [I64], "wrong syscall result ABI for {name}");
        }

        let rename = spec_for("rt_simpleos_file_rename_bytes").unwrap();
        assert_eq!(rename.params, [I64, I64], "rename must retain both array owners");
    }

    #[test]
    fn heap_registry_count_uses_hosted_counter_abi() {
        let spec = spec_for("rt_heap_registry_count").expect("hosted heap counter must be registered");
        assert!(spec.params.is_empty());
        assert_eq!(spec.returns, [I64]);
        assert_eq!(spec.tier(), RuntimeFuncTier::Sys);
    }

    #[test]
    fn heap_ref_formation_probe_uses_scalar_boolean_abi() {
        let mut specs = RUNTIME_FUNCS.iter().filter(|spec| spec.name == "rt_heap_ref_wellformed");
        let spec = specs.next().expect("heap reference formation probe must be registered");
        assert_eq!(spec.params, [I64]);
        assert_eq!(spec.returns, [I8]);
        assert!(specs.next().is_none());
    }

    #[test]
    fn js_typed_capacity_constructors_use_array_handle_abi() {
        let array_new = spec_for("rt_array_new").unwrap();
        assert_eq!(array_new.params, [I64]);
        assert_eq!(array_new.returns, [I64]);
        for name in [
            "rt_array_new_with_cap_i64",
            "rt_array_new_with_cap_text",
            "rt_array_new_with_cap_js_value",
            "rt_array_new_with_cap_bool",
        ] {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, array_new.params, "{name}");
            assert_eq!(spec.returns, array_new.returns, "{name}");
            assert_eq!(tier_of(name), RuntimeFuncTier::Alloc, "{name}");
        }
    }

    #[test]
    fn array_free_has_void_pointer_abi() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_array_free")
            .expect("rt_array_free must be registered for native codegen");
        assert_eq!(spec.params, [I64]);
        assert!(spec.returns.is_empty());
        assert_eq!(tier_of(spec.name), RuntimeFuncTier::Alloc);
    }

    #[test]
    fn path_mmap_abi_is_registered_exactly() {
        let map = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_mmap")
            .expect("rt_mmap must be registered for native codegen");
        assert_eq!(map.params, [I64, I64, I64, I64]);
        assert_eq!(map.returns, [I64]);

        let unmap = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_munmap")
            .expect("rt_munmap must be registered for native codegen");
        assert_eq!(unmap.params, [I64, I64]);
        assert_eq!(unmap.returns, [I8]);
    }

    #[test]
    fn ed25519_seed_signing_abi_is_registered_exactly() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_ed25519_sign_seed")
            .expect("rt_ed25519_sign_seed must be registered for native codegen");
        assert_eq!(spec.params, [I64, I64, I64]);
        assert_eq!(spec.returns, [I64]);
    }

    #[test]
    fn raw_integer_function_pointer_abis_are_registered_exactly() {
        let expected = [
            ("rt_call_ptr_0", &[I64][..]),
            ("rt_call_ptr_1", &[I64, I64][..]),
            ("rt_call_ptr_2", &[I64, I64, I64][..]),
            ("rt_call_ptr_3", &[I64, I64, I64, I64][..]),
        ];
        for (name, params) in expected {
            let spec = RUNTIME_FUNCS
                .iter()
                .find(|spec| spec.name == name)
                .unwrap_or_else(|| panic!("{name} must be registered for native codegen"));
            assert_eq!(spec.params, params);
            assert_eq!(spec.returns, [I64]);
        }
    }

    #[test]
    fn raw_pointer_write_abis_are_registered_exactly() {
        let expected = [
            ("rt_ptr_write_u8", &[I64, I64, I64][..]),
            ("rt_ptr_write_i16", &[I64, I64, I32][..]),
            ("rt_ptr_write_i32", &[I64, I64, I32][..]),
            ("rt_ptr_write_i64", &[I64, I64, I64][..]),
        ];
        for (name, params) in expected {
            let spec = RUNTIME_FUNCS
                .iter()
                .find(|spec| spec.name == name)
                .unwrap_or_else(|| panic!("{name} must be registered for native codegen"));
            assert_eq!(spec.params, params);
            assert!(spec.returns.is_empty());
        }
    }

    #[test]
    fn raw_pointer_read_abis_are_registered_exactly() {
        let expected = [
            ("rt_ptr_read_u8", &[I64][..]),
            ("rt_ptr_read_i32", &[I32][..]),
            ("rt_ptr_read_i64", &[I64][..]),
        ];
        for (name, returns) in expected {
            let spec = RUNTIME_FUNCS
                .iter()
                .find(|spec| spec.name == name)
                .unwrap_or_else(|| panic!("{name} must be registered for native codegen"));
            assert_eq!(spec.params, &[I64, I64]);
            assert_eq!(spec.returns, returns);
        }
    }

    #[test]
    fn cranelift_emit_object_raw_signature_is_registered() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_cranelift_emit_object_raw")
            .expect("raw Cranelift object emission must be registered for native codegen");
        assert_eq!(spec.params, [I64, I64, I64]);
        assert_eq!(spec.returns, [I8]);
        assert_eq!(spec.tier(), RuntimeFuncTier::Ext);
    }

    #[test]
    fn host_gpu_payload_text_queue_signature_is_registered() {
        let spec = RUNTIME_FUNCS
            .iter()
            .find(|spec| spec.name == "rt_host_gpu_queue_emit_payload_text")
            .expect("native Draw IR queue payload emission must be registered");
        assert_eq!(spec.params, [I64, I64, I64, I64, I64, I64]);
        assert_eq!(spec.returns, [I64]);
        assert_eq!(spec.tier(), RuntimeFuncTier::Ext);
    }

    #[test]
    fn tier_counts_are_reasonable() {
        let mut counts = std::collections::HashMap::new();
        for spec in RUNTIME_FUNCS {
            *counts.entry(tier_of(spec.name)).or_insert(0usize) += 1;
        }
        // Each tier should have at least a few functions
        assert!(
            *counts.get(&RuntimeFuncTier::Core).unwrap_or(&0) >= 5,
            "Core tier should have at least 5 functions"
        );
        assert!(
            *counts.get(&RuntimeFuncTier::Alloc).unwrap_or(&0) >= 20,
            "Alloc tier should have at least 20 functions"
        );
        assert!(
            *counts.get(&RuntimeFuncTier::Sys).unwrap_or(&0) >= 30,
            "Sys tier should have at least 30 functions"
        );
        assert!(
            *counts.get(&RuntimeFuncTier::Async).unwrap_or(&0) >= 10,
            "Async tier should have at least 10 functions"
        );
        assert!(
            *counts.get(&RuntimeFuncTier::Ext).unwrap_or(&0) >= 20,
            "Ext tier should have at least 20 functions"
        );
    }

    #[test]
    fn checked_channel_abis_are_registered_exactly() {
        let new_bounded = spec_for("rt_channel_new_bounded").expect("bounded channel runtime spec");
        assert_eq!(new_bounded.params, [I64]);
        assert_eq!(new_bounded.returns, [I64]);
        assert_eq!(new_bounded.tier(), RuntimeFuncTier::Async);

        let send_checked = spec_for("rt_channel_send_checked").expect("checked channel send runtime spec");
        assert_eq!(send_checked.params, [I64, I64]);
        assert_eq!(send_checked.returns, [I64]);
        assert_eq!(send_checked.tier(), RuntimeFuncTier::Async);

        let recv_checked = spec_for("rt_channel_recv_checked").expect("checked channel recv runtime spec");
        assert_eq!(recv_checked.params, [I64, I64]);
        assert_eq!(recv_checked.returns, [I64]);
        assert_eq!(recv_checked.tier(), RuntimeFuncTier::Async);

        let try_recv_checked = spec_for("rt_channel_try_recv_checked").expect("checked channel try_recv runtime spec");
        assert_eq!(try_recv_checked.params, [I64, I64]);
        assert_eq!(try_recv_checked.returns, [I64]);
        assert_eq!(try_recv_checked.tier(), RuntimeFuncTier::Async);
    }

    #[test]
    fn baremetal_target_includes_all_tiers() {
        use simple_common::target::{Target, TargetArch, TargetOS};
        let baremetal = Target {
            arch: TargetArch::Aarch64,
            os: TargetOS::None,
            ..Target::default()
        };
        let funcs = runtime_funcs_for_target(&baremetal);
        // All tiers declared as imports; OS shim resolves at link time
        assert!(funcs.iter().any(|f| tier_of(f.name) == RuntimeFuncTier::Core));
        assert!(funcs.iter().any(|f| tier_of(f.name) == RuntimeFuncTier::Alloc));
        assert!(funcs.iter().any(|f| tier_of(f.name) == RuntimeFuncTier::Sys));
        assert!(funcs.iter().any(|f| tier_of(f.name) == RuntimeFuncTier::Async));
    }

    #[test]
    fn crypto_v2_sffi_abis_are_registered_exactly() {
        let enc = spec_for("rt_tls13_aes256_gcm_encrypt").expect("aes256-gcm encrypt spec");
        assert_eq!(enc.params, [I64, I64, I64, I64]);
        assert_eq!(enc.returns, [I64]);

        let dec = spec_for("rt_tls13_aes256_gcm_decrypt").expect("aes256-gcm decrypt spec");
        assert_eq!(dec.params, [I64, I64, I64, I64, I64]);
        assert_eq!(dec.returns, [I64]);

        let ssh_v2 = spec_for("rt_ssh_aes256_gcm_decrypt_packet_v2").expect("ssh aes256-gcm v2 spec");
        assert_eq!(ssh_v2.params, [I64, I64, I64, I64]);
        assert_eq!(ssh_v2.returns, [I64]);

        let ed = spec_for("rt_ed25519_verify_checked").expect("ed25519 verify checked spec");
        assert_eq!(ed.params, [I64, I64, I64]);
        assert_eq!(ed.returns, [I64]);
    }

    #[test]
    fn session_process_tree_and_cpu_count_abis_are_registered_exactly() {
        let cases: &[(&str, &[types::Type], &[types::Type])] = &[
            ("rt_process_tree_support", &[], &[I64]),
            ("rt_process_spawn_session", &[I64, I64, I64], &[I64]),
            ("rt_process_session_wait", &[I64, I64], &[I64]),
            ("rt_process_session_is_running", &[I64], &[I64]),
            ("rt_process_kill_session", &[I64, I32], &[I64]),
            ("rt_process_kill_tree", &[I64], &[I64]),
            ("rt_proc_start_time", &[I64], &[I64]),
            ("rt_system_cpu_count", &[], &[I64]),
        ];
        for &(name, params, returns) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), RuntimeFuncTier::Sys, "{name}");
        }
    }

    #[test]
    fn mutex_and_rwlock_handle_abis_are_registered_exactly() {
        let cases: &[(&str, &[types::Type], &[types::Type])] = &[
            ("rt_mutex_new", &[I64], &[I64]),
            ("rt_mutex_lock", &[I64], &[I64]),
            ("rt_mutex_try_lock", &[I64], &[I64]),
            ("rt_mutex_unlock", &[I64, I64], &[I64]),
            ("rt_rwlock_new", &[I64], &[I64]),
            ("rt_rwlock_read", &[I64], &[I64]),
            ("rt_rwlock_try_read", &[I64], &[I64]),
            ("rt_rwlock_write", &[I64], &[I64]),
            ("rt_rwlock_try_write", &[I64], &[I64]),
            ("rt_rwlock_set", &[I64, I64], &[I64]),
            ("rt_rwlock_free", &[I64], &[]),
        ];
        for &(name, params, returns) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), RuntimeFuncTier::Core, "{name}");
        }
    }

    #[test]
    fn wave2_reconciled_3way_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // Thread-local handles (6)
            ("rt_thread_local_new", &[], &[I64], Async),
            ("rt_thread_local_get", &[I64], &[I64], Async),
            ("rt_thread_local_set", &[I64, I64], &[], Async),
            ("rt_thread_local_get_i64", &[I64], &[I64], Async),
            ("rt_thread_local_set_i64", &[I64, I64], &[], Async),
            ("rt_thread_local_free", &[I64], &[], Async),
            // Volatile MMIO writes (4)
            ("rt_volatile_write_u8", &[I64, I64], &[], Core),
            ("rt_volatile_write_u16", &[I64, I64], &[], Core),
            ("rt_volatile_write_u32", &[I64, I64], &[], Core),
            ("rt_volatile_write_u64", &[I64, I64], &[], Core),
            // Atomic bool RMW & parallel i64 atomics (6)
            ("rt_atomic_bool_fetch_and", &[I64, I8], &[I8], Core),
            ("rt_atomic_bool_fetch_or", &[I64, I8], &[I8], Core),
            ("rt_atomic_bool_fetch_not", &[I64], &[I8], Core),
            ("rt_par_atomic_add_i64", &[I64, I64], &[I64], Ext),
            ("rt_par_atomic_xchg_i64", &[I64, I64], &[I64], Ext),
            ("rt_par_atomic_cmpxchg_i64", &[I64, I64, I64], &[I64], Ext),
            // Serial port I/O (7)
            ("rt_serial_open", &[I64, I64], &[I64], Core),
            ("rt_serial_close", &[I64], &[I64], Core),
            ("rt_serial_read", &[I64, I64], &[I64], Core),
            ("rt_serial_write", &[I64, I64], &[I64], Core),
            ("rt_serial_set_timeout", &[I64, I64], &[I64], Core),
            ("rt_serial_flush", &[I64], &[I64], Core),
            ("rt_serial_relay", &[I64], &[I64], Core),
            // FD, mmap, PTY, TCP probe, file exists, DNS (9)
            ("rt_madvise", &[I64, I64, I64], &[I8], Core),
            ("rt_msync", &[I64, I64], &[I8], Core),
            ("rt_fd_pread", &[I32, I64, I64, I64], &[I64], Core),
            ("rt_fd_pwrite", &[I32, I64, I64, I64], &[I64], Core),
            ("rt_pty_open", &[I32, I32], &[I32], Core),
            ("rt_pty_spawn", &[I32, I64], &[I64], Core),
            ("rt_io_tcp_probe_peer", &[I64], &[I64], Sys),
            ("rt_file_exists_str", &[I64], &[I8], Sys),
            ("rt_dns_lookup", &[I64], &[I64], Core),
            // Core array, dict, string, crypto (17)
            ("rt_array_new_with_cap", &[I64], &[I64], Alloc),
            ("rt_array_concat", &[I64, I64], &[I64], Alloc),
            ("rt_array_take", &[I64, I64], &[I64], Alloc),
            ("rt_array_sorted", &[I64], &[I64], Alloc),
            ("rt_array_sum", &[I64], &[I64], Alloc),
            ("rt_array_min", &[I64], &[I64], Alloc),
            ("rt_array_max", &[I64], &[I64], Alloc),
            ("rt_array_enumerate", &[I64], &[I64], Alloc),
            ("rt_array_all_truthy", &[I64], &[I64], Alloc),
            ("rt_array_any_truthy", &[I64], &[I64], Alloc),
            ("rt_dict_entries", &[I64], &[I64], Alloc),
            ("rt_for_iterable", &[I64], &[I64], Core),
            ("rt_interp_cstr", &[I64], &[I64], Sys),
            ("rt_string_parse_int", &[I64], &[I64], Alloc),
            ("rt_text_to_bytes", &[I64], &[I64], Core),
            ("rt_random_hex", &[I64], &[I64], Core),
            ("rt_pbkdf2_hmac_sha512", &[I64, I64, I64, I64], &[I64], Core),
            // Metal raw GPU ops (6)
            ("rt_metal_buffer_upload_raw", &[I64, I64, I64], &[I64], Ext),
            ("rt_metal_buffer_download_raw", &[I64, I64, I64], &[I64], Ext),
            ("rt_metal_compile_shader_raw", &[I64, I64, I64], &[I64], Ext),
            ("rt_metal_load_library_raw", &[I64, I64, I64], &[I64], Ext),
            ("rt_metal_create_compute_pipeline_raw", &[I64, I64, I64, I64], &[I64], Ext),
            ("rt_metal_set_bytes_raw", &[I64, I64, I64, I64], &[I64], Ext),
        ];
        assert_eq!(cases.len(), 55);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave3_reconciled_3way_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // TLS client/server/info (23)
            ("rt_tls_client_connect", &[I64, I64], &[I64], Core),
            ("rt_tls_client_connect_with_sni", &[I64, I64, I64], &[I64], Core),
            (
                "rt_tls_client_connect_address_with_sni_timeout",
                &[I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            ("rt_tls_client_upgrade_tcp", &[I64, I64], &[I64], Core),
            ("rt_tls_client_write", &[I64, I64], &[I64], Core),
            ("rt_tls_client_write_timeout", &[I64, I64, I64], &[I64], Core),
            ("rt_tls_client_read_checked", &[I64, I64], &[I64], Core),
            ("rt_tls_client_read_timeout_checked", &[I64, I64, I64], &[I64], Core),
            (
                "rt_tls_client_read_bytes_timeout_checked",
                &[I64, I64, I64],
                &[I64],
                Core,
            ),
            ("rt_tls_client_close", &[I64], &[I8], Core),
            ("rt_tls_engine_config_server", &[I64, I64, I64], &[I64], Core),
            ("rt_tls_engine_config_client", &[I64, I64, I64], &[I64], Core),
            ("rt_tls_engine_config_free", &[I64], &[I8], Core),
            ("rt_tls_engine_new", &[I64], &[I64], Core),
            ("rt_tls_engine_free", &[I64], &[I8], Core),
            ("rt_tls_engine_feed", &[I64, I64], &[I64], Core),
            ("rt_tls_engine_take", &[I64], &[I64], Core),
            ("rt_tls_engine_read", &[I64, I64], &[I64], Core),
            ("rt_tls_engine_write", &[I64, I64], &[I64], Core),
            ("rt_tls_engine_finish", &[I64, I64], &[I8], Core),
            ("rt_tls_engine_number", &[I64, I64], &[I64], Core),
            ("rt_tls_engine_name", &[I64, I64], &[I64], Core),
            ("rt_tls_server_create", &[I64, I64, I64], &[I64], Core),
            ("rt_tls_server_create_on", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_tls_server_accept", &[I64], &[I64], Core),
            ("rt_tls_server_upgrade_tcp", &[I64, I64], &[I64], Core),
            ("rt_tls_server_write", &[I64, I64], &[I64], Core),
            ("rt_tls_server_write_bytes", &[I64, I64], &[I64], Core),
            ("rt_tls_server_read_checked", &[I64, I64], &[I64], Core),
            ("rt_tls_server_close_connection", &[I64], &[I8], Core),
            ("rt_tls_server_shutdown", &[I64], &[I8], Core),
            ("rt_tls_get_protocol_version", &[I64], &[I64], Core),
            ("rt_tls_get_cipher_suite", &[I64], &[I64], Core),
            ("rt_tls_get_negotiated_alpn", &[I64], &[I64], Core),
            ("rt_tls_is_handshake_complete", &[I64], &[I64], Core),
            // CUDA compute/event/f64 ops (13)
            ("rt_cuda_ctx_synchronize", &[], &[I64], Core),
            ("rt_cuda_event_create", &[I64], &[I64], Core),
            ("rt_cuda_event_destroy", &[I64], &[I64], Core),
            ("rt_cuda_event_record", &[I64, I64], &[I64], Core),
            ("rt_cuda_event_synchronize", &[I64], &[I64], Core),
            ("rt_cuda_event_elapsed_ms", &[I64, I64], &[F64], Core),
            ("rt_cuda_f64_binary_op", &[I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_cuda_f64_sum", &[I64, I64, I64], &[I64], Core),
            ("rt_cuda_f64_minmax", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_cuda_f64_sum_axis", &[I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_cuda_f64_scalar_div", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_cuda_f64_slice_1d", &[I64, I64, I64, I64, I64], &[I64], Core),
            (
                "rt_cuda_f64_slice_2d",
                &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            // Vulkan compute/swapchain/memory i64 ops (9)
            ("rt_vulkan_device_memory", &[I64], &[I64], Core),
            (
                "rt_vulkan_create_compute_pipeline_raw",
                &[I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            ("rt_vulkan_accepted_compute_submit_count", &[], &[I64], Core),
            ("rt_vulkan_init_headless_present", &[I64, I64, I64], &[I64], Core),
            ("rt_vulkan_init_window_present", &[I64, I64, I64], &[I64], Core),
            (
                "rt_vulkan_init_external_window_present",
                &[I64, I64, I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            ("rt_vulkan_present_buffer", &[I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_vulkan_copy_u32_slots", &[I64, I64, I64], &[I64], Core),
            ("rt_vulkan_readback_u32_checksum", &[I64, I64, I64, I64], &[I64], Core),
            // Engine2D SIMD row/span ops (5)
            ("rt_engine2d_simd_copy_row_u32", &[I64], &[I64], Core),
            ("rt_engine2d_simd_blend_row_u32", &[I64, I64], &[I64], Core),
            (
                "rt_engine2d_simd_copy_span_u32",
                &[I64, I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            (
                "rt_engine2d_simd_blend_span_u32",
                &[I64, I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            (
                "rt_engine2d_simd_blend_const_span_u32",
                &[I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            // Raw u32 memory writers (2)
            ("rt_write_u32s_to_raw", &[I64, I64], &[I64], Core),
            (
                "rt_write_fill_u32s_to_raw_checksum",
                &[I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            // WebGPU ops (2)
            ("rt_webgpu_present", &[I64], &[I8], Core),
            (
                "rt_webgpu_compute_draw",
                &[I64, I32, I32, I32, I32, I32, I32],
                &[I8],
                Core,
            ),
            // Core stdout aliases (2)
            ("print_raw", &[I64], &[I64], Core),
            ("rt_stdout_write", &[I64], &[I64], Core),
        ];
        assert_eq!(cases.len(), 56);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave4_reconciled_3way_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // Process/signal/atexit (5)
            ("rt_child_set_pdeathsig", &[I32], &[I64], Core),
            ("rt_signal_install", &[I64], &[I64], Core),
            ("rt_signal_check", &[I64], &[I64], Core),
            ("rt_atexit_install", &[], &[I64], Core),
            ("rt_atexit_check", &[], &[I64], Core),
            // Vulkan descriptor set handle (1)
            ("rt_vulkan_create_descriptor_set", &[I64], &[I64], Core),
            // OpenCL scalar ops (18)
            ("rt_opencl_is_available", &[], &[I8], Core),
            ("rt_opencl_platform_count", &[], &[I64], Core),
            ("rt_opencl_create_context", &[I64], &[I64], Core),
            ("rt_opencl_create_queue", &[I64], &[I64], Core),
            ("rt_opencl_build_program", &[I64], &[I8], Core),
            ("rt_opencl_mem_alloc", &[I64, I64], &[I64], Core),
            ("rt_opencl_mem_free", &[I64], &[I8], Core),
            ("rt_opencl_write_buffer", &[I64, I64, I64, I64], &[I8], Core),
            ("rt_opencl_write_buffer_at", &[I64, I64, I64, I64, I64], &[I8], Core),
            ("rt_opencl_read_buffer", &[I64, I64, I64, I64], &[I8], Core),
            ("rt_opencl_set_kernel_arg_i64", &[I64, I64, I64], &[I8], Core),
            ("rt_opencl_set_kernel_arg_buffer", &[I64, I64, I64], &[I8], Core),
            (
                "rt_opencl_enqueue_ndrange",
                &[I64, I64, I64, I64, I64, I64, I64, I64],
                &[I8],
                Core,
            ),
            ("rt_opencl_finish", &[I64], &[I8], Core),
            ("rt_opencl_release_kernel", &[I64], &[I8], Core),
            ("rt_opencl_release_program", &[I64], &[I8], Core),
            ("rt_opencl_release_queue", &[I64], &[I8], Core),
            ("rt_opencl_release_context", &[I64], &[I8], Core),
            // ROCm HIP & Engine2D ROCm ops (18)
            ("rt_rocm_init", &[], &[I8], Core),
            ("rt_rocm_is_available", &[], &[I8], Core),
            ("rt_rocm_device_count", &[], &[I64], Core),
            ("rt_rocm_device_name", &[I64], &[I64], Core),
            ("rt_rocm_device_memory", &[I64], &[I64], Core),
            ("rt_rocm_device_identity", &[I64], &[I64], Core),
            ("rt_rocm_get_device", &[], &[I64], Core),
            ("rt_rocm_malloc", &[I64], &[I64], Core),
            ("rt_rocm_free", &[I64], &[I8], Core),
            ("rt_rocm_memset", &[I64, I64, I64], &[I8], Core),
            ("rt_rocm_compile_hsaco", &[I64], &[I64], Core),
            ("rt_rocm_get_function", &[I64, I64], &[I64], Core),
            (
                "rt_rocm_launch_kernel",
                &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
                &[I8],
                Core,
            ),
            ("rt_rocm_unload_module", &[I64], &[I8], Core),
            ("rt_rocm_synchronize", &[], &[I8], Core),
            ("rt_engine2d_rocm_upload_pixels", &[I64, I64, I64], &[I64], Core),
            ("rt_engine2d_rocm_download_pixels", &[I64, I64, I64], &[I64], Core),
            ("rt_engine2d_rocm_upload_host_buf", &[I64, I64, I64], &[I64], Core),
            // Logging configuration and emission (6)
            ("rt_log_set_global_level", &[I64], &[], Core),
            ("rt_log_get_global_level", &[], &[I64], Core),
            ("rt_log_set_scope_level", &[I64, I64, I64], &[], Core),
            ("rt_log_get_scope_level", &[I64, I64], &[I64], Core),
            ("rt_log_clear_scope_levels", &[], &[], Core),
            ("rt_log_emit", &[I64, I64, I64, I64, I64], &[], Core),
        ];
        assert_eq!(cases.len(), 48);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave5_reconciled_3way_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            ("rt_array_push_i64_raw", &[I64, I64], &[I8], Alloc),
        ];
        assert_eq!(cases.len(), 1);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave6_reconciled_3way_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            ("rt_memcpy", &[I64, I64, I64], &[I64], Core),
            ("rt_vulkan_create_swapchain", &[I64, I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_engine2d_simd_fill_row_u32", &[I64, I64], &[I64], Core),
            ("rt_engine2d_simd_fill_rows_u32", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_cuda_module_load", &[I64, I64], &[I64], Core),
            ("sys_get_args", &[], &[I64], Sys),
            ("rt_log_is_enabled", &[I64, I64, I64], &[I64], Core),
        ];
        assert_eq!(cases.len(), 7);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave7_reconciled_2way_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            ("rt_array_all", &[I64, I64], &[I64], Alloc),
            ("rt_array_any", &[I64, I64], &[I64], Alloc),
            ("rt_closure_retain", &[I64], &[I64], Alloc),
            ("rt_closure_release", &[I64], &[I64], Alloc),
            ("rt_coverage_dump_sdn_cstr", &[], &[I64], Sys),
            ("rt_dict_get_i64_raw", &[I64, I64], &[I64], Alloc),
            ("rt_dict_set_i64_raw", &[I64, I64, I64], &[I8], Alloc),
            ("rt_dns_lookup_timeout_ms", &[I64, I64], &[I64], Core),
            (
                "rt_host_gpu_queue_emit_payload",
                &[I64, I64, I64, I64, I64],
                &[I64],
                Ext,
            ),
            ("rt_numeric_dot_f64", &[I64, I64], &[I64], Core),
            ("rt_numeric_sum_f64", &[I64], &[I64], Core),
            ("rt_par_atomic_max_i64", &[I64, I64], &[I64], Ext),
            ("rt_par_atomic_min_i64", &[I64, I64], &[I64], Ext),
            ("rt_par_atomic_sub_i64", &[I64, I64], &[I64], Ext),
            ("rt_pbkdf2_hmac_sha1", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_pbkdf2_hmac_sha256", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_pbkdf2_hmac_sha384", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_range", &[I64, I64], &[I64], Core),
            ("rt_value_print", &[I64], &[], Core),
            ("rt_value_println", &[I64], &[], Core),
            ("rt_vulkan_provider_device_count", &[], &[I64], Core),
            ("rt_vulkan_provider_is_available", &[], &[I64], Core),
        ];
        assert_eq!(cases.len(), 22);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave8_reconciled_rust_simple_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            ("rt_screenshot_enable", &[], &[], Core),
            ("rt_screenshot_disable", &[], &[], Core),
            ("rt_screenshot_is_enabled", &[], &[I8], Core),
            ("rt_screenshot_set_refresh", &[I8], &[], Core),
            ("rt_screenshot_is_refresh", &[], &[I8], Core),
            ("rt_screenshot_clear_context", &[], &[], Core),
            ("rt_screenshot_clear_captures", &[], &[], Core),
            ("rt_sandbox_reset", &[], &[], Sys),
            ("rt_sandbox_set_cpu_time", &[I64], &[], Sys),
            ("rt_sandbox_set_memory", &[I64], &[], Sys),
            ("rt_sandbox_set_fd_limit", &[I64], &[], Sys),
            ("rt_sandbox_set_thread_limit", &[I64], &[], Sys),
            ("rt_sandbox_disable_network", &[], &[], Sys),
            ("rt_sandbox_set_network_allowlist", &[], &[], Sys),
            ("rt_sandbox_set_network_blocklist", &[], &[], Sys),
            ("rt_sandbox_set_fs_readonly", &[], &[], Sys),
            ("rt_sandbox_set_fs_restricted", &[], &[], Sys),
            ("rt_sandbox_apply", &[], &[I8], Sys),
            ("rt_debug_add_breakpoint", &[I64, I64, I64], &[I64], Core),
            ("rt_debug_continue", &[], &[], Core),
            ("rt_debug_current_file", &[], &[I64], Core),
            ("rt_debug_current_line", &[], &[I64], Core),
            ("rt_debug_is_active", &[], &[I64], Core),
            ("rt_debug_locals", &[], &[I64], Core),
            ("rt_debug_pause", &[], &[], Core),
            ("rt_debug_remove_all_breakpoints", &[], &[], Core),
            ("rt_debug_remove_breakpoint", &[I64, I64, I64], &[I64], Core),
            ("rt_debug_set_active", &[I64], &[], Core),
            ("rt_debug_set_step_mode", &[I64], &[], Core),
            ("rt_debug_stack_depth", &[], &[I64], Core),
            ("rt_debug_stack_trace", &[], &[I64], Core),
            ("rt_diagram_enable", &[], &[], Core),
            ("rt_diagram_disable", &[], &[], Core),
            ("rt_diagram_clear", &[], &[], Core),
            ("rt_diagram_is_enabled", &[], &[I8], Core),
            ("rt_diagram_free_string", &[I64], &[], Core),
            ("rt_dh_curve25519_keypair", &[], &[I64], Core),
            ("rt_dh_curve25519_public_key", &[I64], &[I64], Core),
            ("rt_dh_curve25519_shared_secret", &[I64, I64], &[I64], Core),
            ("rt_dh_curve25519_free", &[I64], &[], Core),
            ("rt_once_new", &[], &[I64], Core),
            ("rt_once_call", &[I64, I64], &[], Core),
            ("rt_once_is_completed", &[I64], &[I8], Core),
            ("rt_once_free", &[I64], &[], Core),
            ("rt_condvar_new", &[], &[I64], Core),
            ("rt_condvar_notify_one", &[I64], &[], Core),
            ("rt_condvar_notify_all", &[I64], &[], Core),
            ("rt_condvar_free", &[I64], &[], Core),
            ("rt_xxhash_new", &[], &[I64], Core),
            ("rt_xxhash_new_with_seed", &[I64], &[I64], Core),
            ("rt_xxhash_finish", &[I64], &[I64], Core),
            ("rt_xxhash_reset", &[I64], &[], Core),
            ("rt_xxhash_free", &[I64], &[], Core),
            ("rt_sha1_new", &[], &[I64], Core),
            ("rt_sha1_reset", &[I64], &[], Core),
            ("rt_sha1_free", &[I64], &[], Core),
            ("rt_sha256_new", &[], &[I64], Core),
            ("rt_sha256_reset", &[I64], &[], Core),
            ("rt_sha256_free", &[I64], &[], Core),
            ("rt_cuda_event_elapsed_ns", &[I64, I64], &[I64], Core),
            ("rt_ws_mask_bytes", &[I64, I64], &[I64], Core),
        ];
        assert_eq!(cases.len(), 61);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave9_reconciled_rust_simple_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            ("rt_array_count", &[I64, I64], &[I64], Alloc),
            ("rt_array_drop", &[I64, I64], &[I64], Alloc),
            ("rt_array_fill", &[I64, I64], &[I8], Alloc),
            ("rt_array_flatten", &[I64], &[I64], Alloc),
            ("rt_array_join", &[I64, I64], &[I64], Alloc),
            ("rt_array_push_grow", &[I64, I64], &[I8], Alloc),
            ("rt_array_push_no_grow", &[I64, I64], &[I8], Alloc),
            ("rt_array_range", &[I64, I64, I64], &[I64], Alloc),
            ("rt_array_sort_desc", &[I64], &[I8], Alloc),
            ("rt_array_unique", &[I64], &[I64], Alloc),
            ("rt_array_zip", &[I64, I64], &[I64], Alloc),
            ("rt_thread_spawn_limited", &[I64, I64, I64, I64, I64, I64], &[I64], Async),
            (
                "rt_thread_spawn_limited_with_args",
                &[I64, I64, I64, I64, I64, I64, I64],
                &[I64],
                Async,
            ),
            ("rt_thread_join_limited", &[I64], &[I64], Async),
            ("rt_thread_was_killed", &[I64], &[I64], Async),
            ("rt_thread_get_violation_type", &[I64], &[I64], Async),
            ("rt_thread_get_violation_value", &[I64], &[I64], Async),
            ("rt_thread_is_done_limited", &[I64], &[I64], Async),
            ("rt_thread_error_limited", &[I64], &[I64], Async),
            ("rt_thread_id_limited", &[I64], &[I64], Async),
            ("rt_thread_free_limited", &[I64], &[], Async),
            ("rt_concurrent_map_new", &[], &[I64], Core),
            ("rt_concurrent_map_len", &[I64], &[I64], Core),
            ("rt_concurrent_map_clear", &[I64], &[], Core),
            ("rt_concurrent_map_free", &[I64], &[], Core),
            ("rt_concurrent_queue_new", &[], &[I64], Core),
            ("rt_concurrent_queue_len", &[I64], &[I64], Core),
            ("rt_concurrent_queue_free", &[I64], &[], Core),
            ("rt_concurrent_stack_new", &[], &[I64], Core),
            ("rt_concurrent_stack_free", &[I64], &[], Core),
            (
                "rt_browser_http_job_start_public_limited",
                &[I64, I64, I64, I64, I64, I64],
                &[I64],
                Core,
            ),
            ("rt_browser_http_job_poll", &[I64], &[I64], Core),
            ("rt_browser_http_job_take_response", &[I64], &[I64], Core),
            ("rt_browser_http_job_take_error", &[I64], &[I64], Core),
            ("rt_browser_http_job_cancel", &[I64], &[I8], Core),
            ("rt_browser_http_job_free", &[I64], &[I8], Core),
            ("rt_pool_available", &[I64], &[I64], Async),
            ("rt_pool_capacity", &[I64], &[I64], Async),
            ("rt_pool_free", &[I64], &[], Async),
            ("rt_unix_socket_accept", &[I64], &[I64], Core),
            ("rt_unix_socket_close", &[I64], &[I32], Core),
            ("rt_cli_dispatch_rust", &[I64, I64, I8, I8], &[I64], Sys),
            ("rt_cli_run_fix", &[I64], &[I64], Sys),
            ("rt_numeric_contains_u64", &[I64, I64], &[I8], Core),
            ("rt_numeric_xor_sum_u64", &[I64, I64], &[I64], Core),
            ("rt_future_free", &[I64], &[], Async),
            ("rt_mutex_free", &[I64], &[], Core),
        ];
        assert_eq!(cases.len(), 46);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave10_reconciled_rust_only_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // BTreeSet (16)
            ("rt_btreeset_new", &[], &[I64], Alloc),
            ("rt_btreeset_insert", &[I64, I64], &[I8], Alloc),
            ("rt_btreeset_contains", &[I64, I64], &[I8], Alloc),
            ("rt_btreeset_remove", &[I64, I64], &[I8], Alloc),
            ("rt_btreeset_len", &[I64], &[I64], Alloc),
            ("rt_btreeset_clear", &[I64], &[I8], Alloc),
            ("rt_btreeset_to_array", &[I64], &[I64], Alloc),
            ("rt_btreeset_first", &[I64], &[I64], Alloc),
            ("rt_btreeset_last", &[I64], &[I64], Alloc),
            ("rt_btreeset_union", &[I64, I64], &[I64], Alloc),
            ("rt_btreeset_intersection", &[I64, I64], &[I64], Alloc),
            ("rt_btreeset_difference", &[I64, I64], &[I64], Alloc),
            ("rt_btreeset_symmetric_difference", &[I64, I64], &[I64], Alloc),
            ("rt_btreeset_is_subset", &[I64, I64], &[I8], Alloc),
            ("rt_btreeset_is_superset", &[I64, I64], &[I8], Alloc),
            ("rt_btreeset_drop", &[I64], &[I8], Alloc),
            // HashSet (14)
            ("rt_hashset_new", &[], &[I64], Alloc),
            ("rt_hashset_insert", &[I64, I64], &[I8], Alloc),
            ("rt_hashset_contains", &[I64, I64], &[I8], Alloc),
            ("rt_hashset_remove", &[I64, I64], &[I8], Alloc),
            ("rt_hashset_len", &[I64], &[I64], Alloc),
            ("rt_hashset_clear", &[I64], &[I8], Alloc),
            ("rt_hashset_to_array", &[I64], &[I64], Alloc),
            ("rt_hashset_union", &[I64, I64], &[I64], Alloc),
            ("rt_hashset_intersection", &[I64, I64], &[I64], Alloc),
            ("rt_hashset_difference", &[I64, I64], &[I64], Alloc),
            ("rt_hashset_symmetric_difference", &[I64, I64], &[I64], Alloc),
            ("rt_hashset_is_subset", &[I64, I64], &[I8], Alloc),
            ("rt_hashset_is_superset", &[I64, I64], &[I8], Alloc),
            ("rt_hashset_drop", &[I64], &[I8], Alloc),
            // BTreeMap (13)
            ("rt_btreemap_new", &[], &[I64], Alloc),
            ("rt_btreemap_insert", &[I64, I64, I64], &[I8], Alloc),
            ("rt_btreemap_get", &[I64, I64], &[I64], Alloc),
            ("rt_btreemap_contains_key", &[I64, I64], &[I8], Alloc),
            ("rt_btreemap_remove", &[I64, I64], &[I64], Alloc),
            ("rt_btreemap_len", &[I64], &[I64], Alloc),
            ("rt_btreemap_clear", &[I64], &[I8], Alloc),
            ("rt_btreemap_keys", &[I64], &[I64], Alloc),
            ("rt_btreemap_values", &[I64], &[I64], Alloc),
            ("rt_btreemap_entries", &[I64], &[I64], Alloc),
            ("rt_btreemap_first_key", &[I64], &[I64], Alloc),
            ("rt_btreemap_last_key", &[I64], &[I64], Alloc),
            ("rt_btreemap_drop", &[I64], &[I8], Alloc),
            // HashMap (11)
            ("rt_hashmap_new", &[], &[I64], Alloc),
            ("rt_hashmap_insert", &[I64, I64, I64], &[I8], Alloc),
            ("rt_hashmap_get", &[I64, I64], &[I64], Alloc),
            ("rt_hashmap_contains_key", &[I64, I64], &[I8], Alloc),
            ("rt_hashmap_remove", &[I64, I64], &[I64], Alloc),
            ("rt_hashmap_len", &[I64], &[I64], Alloc),
            ("rt_hashmap_clear", &[I64], &[I8], Alloc),
            ("rt_hashmap_keys", &[I64], &[I64], Alloc),
            ("rt_hashmap_values", &[I64], &[I64], Alloc),
            ("rt_hashmap_entries", &[I64], &[I64], Alloc),
            ("rt_hashmap_drop", &[I64], &[I8], Alloc),
            // Numeric kernels (11)
            ("rt_numeric_active_simd_tier", &[], &[I64], Core),
            ("rt_numeric_add_f32", &[I64, I64], &[I64], Core),
            ("rt_numeric_mul_f32", &[I64, I64], &[I64], Core),
            ("rt_numeric_fma_f32", &[I64, I64, I64], &[I64], Core),
            ("rt_numeric_dot_f32", &[I64, I64], &[I64], Core),
            ("rt_numeric_sum_f32", &[I64], &[I64], Core),
            ("rt_numeric_min_f32", &[I64], &[I64], Core),
            ("rt_numeric_max_f32", &[I64], &[I64], Core),
            ("rt_numeric_add_f64", &[I64, I64], &[I64], Core),
            ("rt_numeric_mul_f64", &[I64, I64], &[I64], Core),
            ("rt_numeric_fma_f64", &[I64, I64, I64], &[I64], Core),
            // Log (9)
            ("rt_log_emit_rv", &[I64, I64, I64], &[], Core),
            ("rt_log_fatal", &[I64, I64, I64, I64], &[], Core),
            ("rt_log_error", &[I64, I64, I64, I64], &[], Core),
            ("rt_log_warn", &[I64, I64, I64, I64], &[], Core),
            ("rt_log_info", &[I64, I64, I64, I64], &[], Core),
            ("rt_log_debug", &[I64, I64, I64, I64], &[], Core),
            ("rt_log_trace", &[I64, I64, I64, I64], &[], Core),
            ("rt_log_verbose", &[I64, I64, I64, I64], &[], Core),
            ("rt_log_level_name", &[I64], &[I64], Core),
            // Resource registry (8)
            ("rt_resource_registry_register", &[I64, I64], &[I64], Core),
            ("rt_resource_registry_unregister", &[I64], &[], Core),
            ("rt_resource_registry_count", &[], &[I64], Core),
            ("rt_resource_registry_has_leaks", &[], &[I8], Core),
            ("rt_resource_registry_leak_report", &[], &[I64], Core),
            ("rt_resource_registry_clear", &[], &[], Core),
            ("rt_resource_registry_close_all", &[], &[], Core),
            ("rt_resource_registry_free_string", &[I64], &[], Core),
            // Sandbox (7)
            ("rt_sandbox_set_fs_overlay", &[], &[], Sys),
            ("rt_sandbox_cleanup", &[], &[], Sys),
            ("rt_sandbox_is_configured", &[], &[I8], Sys),
            ("rt_sandbox_get_cpu_time", &[], &[I64], Sys),
            ("rt_sandbox_get_memory", &[], &[I64], Sys),
            ("rt_sandbox_get_network_mode", &[], &[I8], Sys),
            ("rt_sandbox_get_fs_mode", &[], &[I8], Sys),
            // Semaphore (7)
            ("rt_semaphore_new", &[I64], &[I64], Core),
            ("rt_semaphore_acquire", &[I64], &[I64], Core),
            ("rt_semaphore_try_acquire", &[I64], &[I64], Core),
            ("rt_semaphore_acquire_timeout", &[I64, I64], &[I64], Core),
            ("rt_semaphore_release", &[I64], &[I64], Core),
            ("rt_semaphore_count", &[I64], &[I64], Core),
            ("rt_semaphore_free", &[I64], &[], Core),
            // Barrier (4)
            ("rt_barrier_new", &[I64], &[I64], Core),
            ("rt_barrier_wait", &[I64], &[I64], Core),
            ("rt_barrier_thread_count", &[I64], &[I64], Core),
            ("rt_barrier_free", &[I64], &[], Core),
            // RwLock unlock (2)
            ("rt_rwlock_unlock_read", &[I64], &[], Core),
            ("rt_rwlock_unlock_write", &[I64], &[], Core),
            // SIMD AES lanes (2)
            (
                "rt_simd_aes_round_u8x16_lanes",
                &[
                    I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
                    I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
                    I64,
                ],
                &[],
                Ext,
            ),
            (
                "rt_simd_aes_round_last_u8x16_lanes",
                &[
                    I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
                    I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8, I8,
                    I64,
                ],
                &[],
                Ext,
            ),
        ];
        assert_eq!(cases.len(), 104);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave11_reconciled_rust_only_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // Security runtime (30)
            ("rt_security_audit_events", &[], &[I64], Core),
            ("rt_security_audit_failure", &[I64], &[], Core),
            ("rt_security_audit_start", &[I64, I64], &[], Core),
            ("rt_security_audit_success", &[I64], &[], Core),
            ("rt_security_enter_gate", &[I64], &[], Core),
            ("rt_security_enter_sandbox", &[I64], &[], Core),
            ("rt_security_exit_gate", &[I64], &[], Core),
            ("rt_security_exit_sandbox", &[I64], &[], Core),
            ("rt_security_gate_depth", &[], &[I64], Core),
            ("rt_security_host_import_allowed", &[I64, I64], &[I8], Core),
            ("rt_security_host_import_denials", &[], &[I64], Core),
            ("rt_security_last_audit_id", &[], &[I64], Core),
            ("rt_security_last_gate_id", &[], &[I64], Core),
            ("rt_security_last_host_import_allowed", &[], &[I8], Core),
            ("rt_security_last_policy_id", &[], &[I64], Core),
            ("rt_security_last_sandbox_backend_id", &[], &[I64], Core),
            ("rt_security_last_sandbox_capability_allowed", &[], &[I8], Core),
            ("rt_security_last_sandbox_capability_handles", &[], &[I64], Core),
            ("rt_security_last_sandbox_id", &[], &[I64], Core),
            ("rt_security_load_registry_sdn", &[I64, I64], &[I64], Core),
            ("rt_security_loaded_registry_entries", &[], &[I64], Core),
            ("rt_security_policy_allowed", &[], &[I8], Core),
            ("rt_security_policy_checks", &[], &[I64], Core),
            ("rt_security_register_policy", &[I64, I8], &[], Core),
            ("rt_security_register_sandbox", &[I64], &[], Core),
            ("rt_security_require_policy", &[I64], &[], Core),
            ("rt_security_reset_counters", &[], &[], Core),
            ("rt_security_sandbox_capability_allowed", &[I64], &[I8], Core),
            ("rt_security_sandbox_capability_denials", &[], &[I64], Core),
            ("rt_security_sandbox_registered", &[], &[I8], Core),
            // Parallel kernel runtime (12)
            ("rt_par_barrier", &[], &[], Ext),
            ("rt_par_global_id", &[I32], &[I64], Ext),
            ("rt_par_global_size", &[I32], &[I64], Ext),
            ("rt_par_group_id", &[I32], &[I64], Ext),
            ("rt_par_launch", &[I64, I64, I64, I64, I64, I64, I64], &[I32], Ext),
            ("rt_par_launch_1d", &[I64, I64, I64], &[I32], Ext),
            ("rt_par_local_id", &[I32], &[I64], Ext),
            ("rt_par_local_size", &[I32], &[I64], Ext),
            ("rt_par_mem_fence", &[I32], &[], Ext),
            ("rt_par_num_groups", &[I32], &[I64], Ext),
            ("rt_par_shared_alloc", &[I64, I64], &[I64], Ext),
            ("rt_par_shared_reset", &[], &[], Ext),
            // GEMM / matrix runtime (6)
            ("__simple_runtime_gemm_add", &[I64, I64, I64], &[I64], Core),
            ("__simple_runtime_matrix_f64_cols", &[I64], &[I64], Core),
            ("__simple_runtime_matrix_f64_free", &[I64], &[], Core),
            ("__simple_runtime_matrix_f64_get", &[I64, I64, I64], &[F64], Core),
            ("__simple_runtime_matrix_f64_new", &[I64, I64, I64], &[I64], Core),
            ("__simple_runtime_matrix_f64_rows", &[I64], &[I64], Core),
            // Diagram tracer (6)
            ("rt_diagram_arch_entity_count", &[], &[I64], Core),
            ("rt_diagram_clear_context", &[], &[], Core),
            ("rt_diagram_event_count", &[], &[I64], Core),
            ("rt_diagram_is_architectural", &[I64], &[I8], Core),
            ("rt_diagram_set_context", &[I64, I64], &[], Core),
            ("rt_diagram_trace_call", &[I64], &[], Core),
            // TLS (6)
            ("rt_tls_clear", &[I64], &[], Core),
            ("rt_tls_free", &[I64], &[], Core),
            ("rt_tls_get", &[I64, I64], &[I64], Core),
            ("rt_tls_new", &[], &[I64], Core),
            ("rt_tls_remove", &[I64, I64], &[I64], Core),
            ("rt_tls_set", &[I64, I64, I64], &[], Core),
            // Vulkan graphics runtime (6)
            ("rt_vulkan_acquire_next_image", &[I64], &[I64], Core),
            ("rt_vulkan_create_fence", &[], &[I64], Core),
            ("rt_vulkan_map_memory", &[I64], &[I64], Core),
            ("rt_vulkan_present", &[I64, I64], &[I64], Core),
            ("rt_vulkan_reset_fence", &[I64], &[I64], Core),
            ("rt_vulkan_unmap_memory", &[I64], &[I64], Core),
            // GPU backend (5)
            ("rt_gpu_backend_available", &[I64, I32], &[I32], Ext),
            ("rt_gpu_backend_get", &[], &[I32], Ext),
            ("rt_gpu_backend_is_available", &[I32], &[I32], Ext),
            ("rt_gpu_backend_name", &[I32, I64, I32], &[I32], Ext),
            ("rt_gpu_backend_set", &[I32], &[I32], Ext),
            // SFFI registry & object introspection (5)
            ("rt_sffi_clear_registry", &[], &[], Sys),
            ("rt_sffi_is_type", &[I64, I32], &[I8], Sys),
            ("rt_sffi_object_handle", &[I64], &[I32], Sys),
            ("rt_sffi_object_is_ffi", &[I64], &[I8], Sys),
            ("rt_sffi_object_vtable", &[I64], &[I64], Sys),
            // Cargo SFFI (4)
            ("rt_cargo_build", &[I64, I64, I64], &[I64], Core),
            ("rt_cargo_check", &[], &[I64], Core),
            ("rt_cargo_clean", &[], &[I64], Core),
            ("rt_cargo_test", &[I64, I64], &[I64], Core),
            // CLI SFFI (2)
            ("rt_cli_handle_build", &[I64], &[I64], Sys),
            ("rt_cli_run_qualify_ignore", &[I64], &[I64], Sys),
            // DB bitmap ops (2)
            ("rt_db_accel_bitmap_and_words", &[I64, I64], &[I64], Alloc),
            ("rt_db_accel_bitmap_or_words", &[I64, I64], &[I64], Alloc),
            // Debug (1)
            ("rt_debug_list_breakpoints", &[], &[I64], Core),
            // Singletons (19)
            ("SCOPE_LEVELS_dot_has", &[I64], &[I8], Core),
            ("rt_browser_http_job_start", &[I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_clear_args", &[], &[], Core),
            ("rt_closure_free", &[I64], &[], Alloc),
            ("rt_concurrent_stack_len", &[I64], &[I64], Core),
            ("rt_dict_free", &[I64], &[], Alloc),
            ("rt_generator_free", &[I64], &[], Async),
            ("rt_mutex_id", &[I64], &[I64], Core),
            ("rt_net_free_addr_string", &[I64, I64], &[], Core),
            ("rt_object_class_id", &[I64], &[I64], Alloc),
            ("rt_object_field_count", &[I64], &[I64], Alloc),
            ("rt_object_free", &[I64], &[], Alloc),
            ("rt_ps_torch_tensor_from_bits_1d", &[I64, I64], &[I64], Core),
            ("rt_range_inclusive", &[I64, I64], &[I64], Core),
            ("rt_read_file_str", &[I64], &[I64], Core),
            ("rt_sha1_finish_base64", &[I64], &[I64], Core),
            ("rt_tuple_free", &[I64], &[], Alloc),
            ("rt_unix_socket_free_buf", &[I64, I64], &[], Core),
            ("rt_write_u32s_to_raw_checksum", &[I64, I64, I64], &[I64], Core),
        ];
        assert_eq!(cases.len(), 104);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave12_reconciled_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // Bucket 3: clean C+Simple without compiler_rust/runtime twin (8)
            ("rt_webgpu_is_available", &[], &[I8], Core),
            ("rt_webgpu_init", &[], &[I8], Core),
            ("rt_webgpu_shutdown", &[], &[I8], Core),
            ("rt_webgpu_create_surface", &[I32, I32], &[I64], Core),
            ("rt_webgpu_destroy_surface", &[I64], &[I8], Core),
            ("rt_simple_sandbox_section_start", &[], &[I64], Core),
            ("rt_simple_sandbox_section_end", &[], &[I64], Core),
            ("rt_process_spawn_session_value", &[I64, I64], &[I64], Sys),
            // Bucket 4: clean C-only (5)
            ("rt_engine2d_simd_fill_u32", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_engine2d_simd_copy_u32", &[I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_process_owned_cancel", &[I64, I64, I64, I64, I64], &[I8], Sys),
            ("rt_process_owned_cancel_value", &[I64, I64, I64, I64], &[I8], Sys),
            ("rt_process_owned_terminate", &[I64, I64], &[I8], Sys),
            // Bucket 1: aligned event-loop bool return (2)
            ("rt_event_loop_close", &[I64], &[I8], Core),
            ("rt_event_loop_deregister", &[I64, I64], &[I8], Core),
            // Bucket 5: aligned text_arg_indices & RuntimeValue/I64 ABI parity (22)
            ("rt_sandbox_add_allowed_domain", &[I64, I64], &[], Sys),
            ("rt_sandbox_add_blocked_domain", &[I64, I64], &[], Sys),
            ("rt_sandbox_add_read_path", &[I64, I64], &[], Sys),
            ("rt_sandbox_add_write_path", &[I64, I64], &[], Sys),
            ("rt_unix_socket_listen", &[I64, I64, I32], &[I64], Core),
            ("rt_unix_socket_send", &[I64, I64, I64], &[I64], Core),
            ("rt_sha1_write", &[I64, I64, I64], &[], Core),
            ("rt_sha1_finish", &[I64], &[I64], Core),
            ("rt_sha1_finish_bytes", &[I64], &[I64], Core),
            ("rt_sha256", &[I64], &[I64], Core),
            ("rt_sha256_write", &[I64, I64, I64], &[], Core),
            ("rt_sha256_finish", &[I64], &[I64], Core),
            ("rt_sha256_finish_bytes", &[I64], &[I64], Core),
            ("rt_condvar_wait", &[I64, I64], &[], Core),
            ("rt_condvar_wait_timeout", &[I64, I64, I64], &[I64], Core),
            ("rt_concurrent_map_get", &[I64, I64], &[I64], Core),
            ("rt_concurrent_map_remove", &[I64, I64], &[I64], Core),
            ("rt_concurrent_queue_push", &[I64, I64], &[], Core),
            ("rt_concurrent_queue_pop", &[I64], &[I64], Core),
            ("rt_concurrent_stack_push", &[I64, I64], &[], Core),
            ("rt_concurrent_stack_pop", &[I64], &[I64], Core),
            ("rt_pool_acquire", &[I64], &[I64], Async),
            ("rt_pool_release", &[I64, I64], &[], Async),
        ];
        assert_eq!(cases.len(), 38);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave13_reconciled_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // Bucket 1: Vulkan i64-aligned & compute/glsl specs (12)
            ("rt_vulkan_bind_buffer", &[I64, I64, I64], &[I64], Core),
            ("rt_vulkan_bind_descriptors", &[I64, I64], &[I64], Core),
            ("rt_vulkan_bind_pipeline", &[I64, I64], &[I64], Core),
            ("rt_vulkan_compile_glsl", &[I64], &[I64], Core),
            ("rt_vulkan_copy_buffer", &[I64, I64, I64], &[I64], Core),
            ("rt_vulkan_create_compute_pipeline", &[I64, I64, I64], &[I64], Core),
            ("rt_vulkan_destroy_descriptor_set", &[I64], &[I64], Core),
            ("rt_vulkan_destroy_pipeline", &[I64], &[I64], Core),
            ("rt_vulkan_destroy_swapchain", &[I64], &[I64], Core),
            ("rt_vulkan_dispatch", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_vulkan_submit_and_wait", &[I64], &[I64], Core),
            ("rt_vulkan_wait_idle", &[], &[I64], Core),
            // Bucket 1: clean & aligned singletons (4)
            ("rt_cuda_module_get_function", &[I64, I64], &[I64], Core),
            ("rt_realloc", &[I64, I64], &[I64], Core),
            ("rt_unix_socket_connect", &[I64, I64], &[I64], Core),
            ("rt_webgpu_upload_pixels", &[I64, I64, I64, I32, I32], &[I8], Core),
            // Bucket 2: C stub aligned 4-arg -> 3-arg matching Rust net_tls.rs (1)
            ("rt_tls_server_create_from_der", &[I64, I64, I64], &[I64], Core),
            // Bucket 3: OpenCL (ptr, len) text_arg_indices alignment (2)
            ("rt_opencl_create_program", &[I64, I64, I64], &[I64], Core),
            ("rt_opencl_create_kernel", &[I64, I64, I64], &[I64], Core),
        ];
        assert_eq!(cases.len(), 19);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave14_reconciled_runtime_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            // Bucket 6: sys_exit aligned to i64 matching rt_exit (1)
            ("sys_exit", &[I64], &[], Sys),
            // Bucket 7: TLS 1.3 HKDF helpers (13)
            ("rt_tls13_hkdf_extract", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_extract_into", &[I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_into", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_into", &[I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_derived", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_key", &[I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_iv", &[I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_finished", &[I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_client_hs", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_server_hs", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_client_app", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_server_app", &[I64, I64], &[I64], Core),
            // Bucket 7: TLS 1.3 / SSH X25519 helpers (2)
            ("rt_tls13_x25519_public_key", &[I64], &[I64], Core),
            ("rt_tls13_x25519_shared_secret", &[I64, I64], &[I64], Core),
        ];
        assert_eq!(cases.len(), 16);
        for &(name, params, returns, expected_tier) in cases {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name), "{name}");
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }

    #[test]
    fn wave_c3a_tls13_ed25519_simd_row_abis_are_registered_exactly() {
        use RuntimeFuncTier::*;
        let cases: &[(&str, &[types::Type], &[types::Type], RuntimeFuncTier)] = &[
            ("rt_ed25519_sign_seed", &[I64, I64, I64], &[I64], Core),
            ("rt_tls13_ed25519_sign", &[I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_extract", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_extract_into", &[I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_into", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label", &[I64, I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_into", &[I64, I64, I64, I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_derived", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_key", &[I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_iv", &[I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_finished", &[I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_client_hs", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_server_hs", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_client_app", &[I64, I64], &[I64], Core),
            ("rt_tls13_hkdf_expand_label_server_app", &[I64, I64], &[I64], Core),
            ("rt_tls13_x25519_public_key", &[I64], &[I64], Core),
            ("rt_tls13_x25519_shared_secret", &[I64, I64], &[I64], Core),
            ("rt_simd_fill_row_u32", &[I64, I64], &[I64], Ext),
            ("rt_simd_copy_row_u32", &[I64], &[I64], Ext),
        ];
        assert_eq!(cases.len(), 19);
        for &(name, params, returns, expected_tier) in cases {
            assert_eq!(
                simple_common::RUNTIME_SYMBOL_NAMES.iter().filter(|&&s| s == name).count(),
                1,
                "{name} must appear once in RUNTIME_SYMBOL_NAMES"
            );
            let mut entries = RUNTIME_FUNCS.iter().filter(|spec| spec.name == name);
            let spec = entries.next().unwrap_or_else(|| panic!("missing {name}"));
            assert!(entries.next().is_none(), "duplicate {name}");
            assert_eq!(spec.params, params, "{name}");
            assert_eq!(spec.returns, returns, "{name}");
            assert_eq!(spec.tier(), expected_tier, "{name}");
        }
    }
}
