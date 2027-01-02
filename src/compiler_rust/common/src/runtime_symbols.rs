//! Runtime symbol resolution abstraction.
//!
//! Provides a unified interface for resolving runtime SFFI symbols,
//! supporting both static linking (compiled into binary) and dynamic
//! loading (.so/.dylib/.dll).

/// Runtime ABI version for compatibility checking.
///
/// Uses semantic versioning where:
/// - `major`: Breaking changes (signature changes, removed symbols)
/// - `minor`: Additive changes (new symbols only)
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AbiVersion {
    pub major: u16,
    pub minor: u16,
}

impl AbiVersion {
    /// Current ABI version of the runtime.
    pub const CURRENT: Self = Self { major: 1, minor: 6 };

    /// Create a new ABI version.
    pub const fn new(major: u16, minor: u16) -> Self {
        Self { major, minor }
    }

    /// Check if this version is compatible with the required version.
    ///
    /// Compatible means:
    /// - Same major version (no breaking changes)
    /// - Same or higher minor version (additive changes OK)
    pub fn is_compatible_with(&self, required: &AbiVersion) -> bool {
        self.major == required.major && self.minor >= required.minor
    }

    /// Create from a packed u32 representation.
    pub fn from_u32(v: u32) -> Self {
        Self {
            major: (v >> 16) as u16,
            minor: (v & 0xFFFF) as u16,
        }
    }

    /// Convert to a packed u32 representation.
    pub fn to_u32(&self) -> u32 {
        ((self.major as u32) << 16) | (self.minor as u32)
    }
}

impl std::fmt::Display for AbiVersion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.major, self.minor)
    }
}

impl Default for AbiVersion {
    fn default() -> Self {
        Self::CURRENT
    }
}

/// Trait for resolving runtime SFFI symbols.
///
/// This trait abstracts over different symbol resolution strategies:
/// - `StaticSymbolProvider`: Compiled-in function pointers (zero runtime cost)
/// - `DynamicSymbolProvider`: Loaded from shared library (.so/.dylib/.dll)
/// - `ChainedProvider`: Multiple providers, first match wins (plugin support)
pub trait RuntimeSymbolProvider: Send + Sync {
    /// Get function pointer for a runtime symbol by name.
    ///
    /// Returns `None` if the symbol is not found.
    fn get_symbol(&self, name: &str) -> Option<*const u8>;

    /// Check if a symbol exists without retrieving it.
    fn has_symbol(&self, name: &str) -> bool {
        self.get_symbol(name).is_some()
    }

    /// Get list of all available symbol names.
    fn symbols(&self) -> &[&'static str];

    /// Get the ABI version of this provider.
    fn abi_version(&self) -> AbiVersion;

    /// Get the provider name (for logging/debugging).
    fn name(&self) -> &str;
}

/// Runtime symbol tier, matching the standard library hierarchy.
///
/// Used to filter which runtime symbols are available for a given target
/// configuration (e.g., baremetal targets only get Core + Alloc).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RuntimeSymbolTier {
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

/// Runtime ABI classification used by native lane selection.
///
/// `CoreRequired` is the narrow ABI that a `simple-core` archive must provide
/// before automatic native-build selection can prefer that lane.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RuntimeSymbolClass {
    CoreRequired,
    HostedOnly,
    Unported,
}

pub const CORE_REQUIRED_RUNTIME_SYMBOLS: &[&str] = &[
    "__simple_runtime_init",
    "__simple_runtime_shutdown",
    "rt_is_interpreter_runtime",
    "rt_is_jit_runtime",
    "rt_alloc",
    "rt_struct_alloc",
    "rt_struct_alloc_typed",
    "rt_struct_check_type",
    "rt_struct_type_id",
    "rt_struct_receiver_valid",
    "rt_free",
    "rt_realloc",
    "rt_memcpy",
    "rt_memset",
    "rt_value_as_int",
    "rt_value_as_u64",
    "rt_array_new",
    "rt_array_free",
    "rt_transient_array_scope_begin",
    "rt_transient_array_scope_pause",
    "rt_transient_heap_promote",
    "rt_transient_heap_promote_share_begin",
    "rt_transient_heap_promote_share_end",
    "rt_transient_array_scope_end",
    "rt_byte_array_new",
    "rt_byte_array_new_len",
    "rt_byte_array_from_hex",
    "rt_array_from_hex_bytes",
    "rt_array_get",
    "rt_array_get_text",
    "rt_array_last",
    "rt_array_data_ptr_text",
    "rt_array_set",
    "rt_array_set_text",
    "rt_array_set_len_known_text",
    "rt_array_push",
    "rt_array_pop",
    "rt_array_len",
    "rt_array_len_safe",
    "rt_bytes_u32_le_at",
    "rt_bytes_u64_le_at",
    "rt_typed_bytes_u8_push",
    "rt_typed_words_u32_at",
    "rt_typed_words_u32_push",
    "rt_typed_words_u32_set",
    "rt_string_new",
    "rt_string_len",
    "rt_string_data",
    "rt_string_bytes",
    "rt_string_concat",
    "rt_string_builder_new",
    "rt_string_builder_push",
    "rt_string_builder_finish",
    "rt_string_builder_len",
    "rt_string_builder_free",
    "rt_len",
    "rt_to_string",
    "rt_str_hash",
    "rt_native_eq",
    "rt_native_neq",
    "rt_native_cmp",
    "rt_slice",
    "rt_slice_text_bytes",
    "rt_string_contains",
    "rt_string_starts_with",
    "rt_string_ends_with",
    "rt_string_replace",
    "rt_string_trim",
    "rt_string_trim_start",
    "rt_string_trim_end",
    "rt_string_to_int",
    "rt_string_to_int_lenient",
    "stdin_read_char",
    "print_raw",
    "rt_stdout_write",
    "rt_stdout_flush",
    "rt_stderr_write",
    "rt_stderr_flush",
    "rt_exit",
    "rt_time_now_unix",
    "rt_time_now_nanos",
    "rt_time_now_micros",
    "rt_time_now_unix_micros",
    "rt_entropy_hardware_ready",
    "rt_sleep_ms",
    "rt_value_int",
    "rt_value_u64",
    "rt_value_u64_compact",
    "rt_value_is_u64",
    "rt_value_unit",
    "rt_value_is_unit",
    "rt_unit_type_id",
    "rt_unit_inner",
    "rt_value_float",
    "rt_value_bool",
    "rt_value_nil",
    "rt_panic",
];

pub fn symbol_class_of(name: &str) -> RuntimeSymbolClass {
    if CORE_REQUIRED_RUNTIME_SYMBOLS.contains(&name) {
        return RuntimeSymbolClass::CoreRequired;
    }
    match symbol_tier_of(name) {
        RuntimeSymbolTier::Sys | RuntimeSymbolTier::Async | RuntimeSymbolTier::Ext => RuntimeSymbolClass::HostedOnly,
        RuntimeSymbolTier::Core | RuntimeSymbolTier::Alloc => RuntimeSymbolClass::Unported,
    }
}

/// Classify a runtime symbol name into its tier.
pub fn symbol_tier_of(name: &str) -> RuntimeSymbolTier {
    use RuntimeSymbolTier::*;

    // Tier 4: Ext
    if name.starts_with("rt_vec_")
        || name.starts_with("rt_simd_")
        || name.starts_with("rt_mlkem_")
        || name.starts_with("rt_numeric_")
        || name.starts_with("rt_aes_")
        || name.starts_with("rt_aes128_")
        || name.starts_with("rt_tls13_")
        || name.starts_with("rt_neighbor_load")
        || name.starts_with("rt_gpu_")
        || name.starts_with("rt_host_gpu_")
        || name.starts_with("rt_cuda_")
        || name.starts_with("rt_vk_")
        || name.starts_with("rt_vulkan_")
        || name.starts_with("rt_metal_")
        || name.starts_with("rt_directx_")
        || name.starts_with("rt_cranelift_")
        || name.starts_with("rt_par_")
    {
        return Ext;
    }

    // Tier 3: Async
    if name.starts_with("rt_future_")
        || name.starts_with("rt_async_")
        || name.starts_with("rt_actor_")
        || name.starts_with("rt_channel_")
        || name.starts_with("rt_executor_")
        || name.starts_with("rt_thread_")
        || name.starts_with("rt_generator_")
        || name == "rt_wait"
    {
        return Async;
    }

    // Tier 2: Sys
    if name.starts_with("rt_print_")
        || name.starts_with("rt_println_")
        || name.starts_with("rt_eprint_")
        || name.starts_with("rt_eprintln_")
        || name.starts_with("rt_capture_")
        || name.starts_with("rt_env_")
        || name.starts_with("rt_get_env")
        || name.starts_with("rt_set_env")
        || name.starts_with("rt_get_args")
        || name.starts_with("rt_platform_name")
        || name.starts_with("rt_package_host_evidence")
        || name == "rt_get_host_target_code"
        || name.starts_with("rt_term_enable_ansi")
        || name.starts_with("rt_term_get_size")
        || name.starts_with("rt_exit")
        || name.starts_with("rt_file_")
        || name.starts_with("rt_dir_")
        || name.starts_with("rt_path_")
        || name.starts_with("rt_current_dir")
        || name.starts_with("rt_set_current_dir")
        || name.starts_with("rt_process_")
        || name.starts_with("rt_browser_http_job_")
        || name.starts_with("rt_pty_")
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
        || name.starts_with("rt_security_")
        || name.starts_with("rt_coverage_")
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
        || name.starts_with("rt_random_")
        || name.starts_with("rt_rsa_")
        || name.starts_with("rt_ed25519_")
        || name.starts_with("rt_ecdsa_")
        || name.starts_with("rt_dh_")
        || name.starts_with("doctest_")
        || name.starts_with("native_tcp_")
        || name.starts_with("native_udp_")
        || name.starts_with("native_http_")
    {
        return Sys;
    }

    // Tier 1: Alloc
    if name.starts_with("rt_array_")
        || name.starts_with("rt_tuple_")
        || name.starts_with("rt_db_table_")
        || name.starts_with("rt_db_put")
        || name.starts_with("rt_db_get")
        || name.starts_with("rt_db_scan")
        || name.starts_with("rt_db_delete")
        || name.starts_with("rt_db_row_")
        || name.starts_with("rt_db_col_")
        || name.starts_with("rt_dict_")
        || name.starts_with("rt_index_")
        || name.starts_with("rt_slice")
        || name.starts_with("rt_contains")
        || name.starts_with("rt_len")
        || name.starts_with("rt_string_")
        || name.starts_with("rt_utf8_")
        || name == "rt_text_count_codepoints"
        || name == "rt_text_cmp_any"
        || name == "rt_text_eq_any"
        // rt_native_cmp is the ordering counterpart of rt_native_eq; it can
        // strcmp tagged heap strings, so it belongs in the same tier as
        // rt_text_cmp_any rather than the pure-scalar tier.
        || name == "rt_native_cmp"
        || name.starts_with("rt_swi_")
        || name.starts_with("rt_rank_")
        || name == "rt_select_query"
        || name.starts_with("rt_to_string")
        || name == "rt_raw_u64_to_string"
        || name == "rt_raw_i64_to_string"
        || name == "rt_raw_f32_to_string"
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
        || name.starts_with("rt_free")
        || name.starts_with("rt_ptr_to_value")
        || name.starts_with("rt_value_to_ptr")
    {
        return Alloc;
    }

    // Tier 0: Core
    Core
}

/// Get runtime symbol names filtered for a given target.
///
/// Baremetal targets only get Core + Alloc symbols.
pub fn runtime_symbols_for_baremetal(is_baremetal: bool) -> Vec<&'static str> {
    RUNTIME_SYMBOL_NAMES
        .iter()
        .copied()
        .filter(|name| match symbol_tier_of(name) {
            RuntimeSymbolTier::Core | RuntimeSymbolTier::Alloc => true,
            RuntimeSymbolTier::Sys | RuntimeSymbolTier::Async => !is_baremetal,
            RuntimeSymbolTier::Ext => true,
        })
        .collect()
}

/// List of all runtime SFFI symbols.
///
/// These are the extern "C" functions exported by the runtime library
/// that can be called from compiled Simple code.
pub const RUNTIME_SYMBOL_NAMES: &[&str] = &[
    // Core-required symbols that used to live ONLY in
    // CORE_REQUIRED_RUNTIME_SYMBOLS: without entries here the generated
    // runtime-symbol table never contained them, so the seed JIT's static
    // provider could not resolve rt_struct_alloc and dropped every module to
    // the interpreter (~100-1000x slowdown on every `run`).
    "__simple_runtime_init",
    "__simple_runtime_shutdown",
    "rt_struct_alloc",
    "rt_struct_alloc_typed",
    "rt_struct_check_type",
    "rt_struct_type_id",
    "rt_realloc",
    "print_raw",
    "rt_time_now_unix",
    "rt_entropy_hardware_ready",
    // Contract checks (runtime/src/value/sffi/contracts.rs; emitted by codegen
    // as RuntimeFuncSpec in compiler/src/codegen/runtime_sffi.rs, tier Core).
    // Without these entries the generated static runtime-symbol table never
    // contained them, so the seed JIT hit "can't resolve symbol
    // simple_contract_check" at finalize and dropped the whole module to the
    // interpreter — reproduced 2026-11-05 with the pure-Simple native-build
    // app under SIMPLE_EXECUTION_MODE=jit while re-triaging
    // doc/08_tracking/bug/seed_codegen_interp_native_divergence_2026-10-12.md.
    "simple_contract_check",
    "simple_contract_check_msg",
    // AOP runtime operations
    "rt_aop_invoke_around",
    "rt_aop_proceed",
    "rt_heap_registry_count",
    "rt_heap_alloc_count",
    "rt_heap_free_count",
    "rt_heap_live_bytes",
    "rt_heap_peak_bytes",
    "rt_transient_array_scope_begin",
    "rt_transient_array_scope_pause",
    "rt_transient_heap_promote",
    "rt_transient_heap_promote_share_begin",
    "rt_transient_heap_promote_share_end",
    "rt_session_heap_begin",
    "rt_session_heap_end",
    "rt_session_alloc_begin",
    "rt_session_alloc_end",
    "rt_transient_heap_adopt",
    "rt_session_heap_id",
    "rt_transient_array_scope_end",
    "rt_rc_share",
    "rt_rc_retain",
    "rt_rc_release",
    "rt_rc_count",
    "rt_num_box_rc_share_fresh",
    "rt_num_box_rc_retain",
    "rt_num_box_rc_release",
    "rt_heap_graph_bytes",
    // Unconditionally defined in value/heap.rs and emitted by codegen; absent
    // from this list until 2026-08-01, so any module tagging heap ownership
    // silently fell back to the interpreter.
    "rt_mem_attr_set_owner",
    // Array operations
    "rt_array_new",
    "rt_byte_array_new",
    "rt_byte_array_new_len",
    "rt_byte_array_from_hex",
    "rt_array_from_hex_bytes",
    "rt_array_push",
    "rt_array_get",
    "rt_array_get_text",
    // rt_array_at / rt_at back the `.at()` Option accessor. Both are emitted by
    // codegen and both are unconditionally defined in value/collections.rs, so
    // omitting them de-JITted every module that uses `.at()` -- silently, and
    // ~1000x slower. Added 2026-08-01 when check-jit-runtime-symbol-manifest.shs
    // was wired into CI and reported them.
    "rt_array_at",
    "rt_at",
    // rt_get backs the `.get()` Option accessor on arrays (receiver-dispatched;
    // non-array receivers defer to rt_index_get). Added 2026-11-09 with the
    // `a.get(i) -> T?` contract (array_get_contract_drift_crypto_2026-10-18).
    "rt_get",
    "rt_array_data_ptr_text",
    // [u8] packed-backing validation + checked-copy providers
    // (runtime/src/value/collections.rs; contracts in
    // compiler/src/codegen/runtime_sffi.rs since 8ba019e7781). Without these
    // names the JIT cannot resolve the symbols, demotes every call to the
    // hybrid interp splice, and the bridge re-decodes a packed `[u8]` heap
    // array into a boxed element array — which the rt_array_bytes_* twins
    // reject with -22, so stdlib byte writes (std.io_runtime.file_write_bytes
    // via nogc_sync_mut.sffi.file_bytes) silently no-op'd under the seed.
    // See doc/08_tracking/bug/seed_parser_nondeterminism_and_array_bytes_gap_2026-10-23.md
    // and the seed_file_write_bytes no-op record.
    "rt_array_bytes_validate",
    "rt_array_bytes_copy_checked",
    "rt_array_bytes_basis_len",
    "rt_array_bytes_basis_ptr",
    // FileTextSession descriptor family (std.nogc_sync_mut.io file sessions):
    // the Rust runtime exports these (value/sffi/file_io/io_file.rs) but the
    // JIT provider could not resolve them without table entries, so session
    // reads were spliced through the interp bridge and returned nil — the seed
    // half of the file_read/timeout-directive gap (see the bug record dated
    // 2026-10-24 in doc/08_tracking/bug/). The rt_io_file_open_read/_write/
    // _append names landed with the seed-file-read-twins lane (#4283); the
    // descriptor members below are the ones this change adds.
    "rt_io_file_read",
    "rt_io_file_read_all",
    "rt_io_file_read_all_binary",
    "rt_io_file_close",
    "rt_io_file_seek",
    "rt_io_file_flush",
    "rt_io_file_meta_size",
    "rt_array_set",
    "rt_array_set_text",
    "rt_array_set_len_known_text",
    "rt_bytes_u8_at",
    "rt_bytes_u32_le_at",
    "rt_bytes_u64_le_at",
    "rt_typed_bytes_u8_push",
    "rt_typed_words_u32_at",
    "rt_typed_words_u32_push",
    "rt_typed_words_u32_set",
    "rt_array_pop",
    "rt_array_first",
    "rt_array_clear",
    "rt_array_len",
    "rt_array_len_safe",
    "rt_range",
    "rt_range_inclusive",
    // Tuple operations
    "rt_tuple_new",
    "rt_tuple_set",
    "rt_tuple_get",
    "rt_tuple_len",
    // Dict operations
    "rt_dict_new",
    "rt_dict_copy",
    "rt_dict_set",
    // Used by dynamic Dict.set lowering. Keep this registered so a JIT module
    // using the generic collection helper is not silently demoted.
    "rt_collection_set",
    "rt_dict_get",
    "rt_dict_len",
    "rt_dict_clear",
    "rt_dict_keys",
    "rt_dict_values",
    "rt_dict_scope_read_bound_v1",
    "rt_dict_scope_read_owner_v1",
    "rt_dict_scope_read_epoch_v1",
    "rt_dict_scope_read_meta_v1",
    "rt_dict_scope_read_slot_v1",
    // for-in iteration over dicts/arrays (cranelift for-loop lowering)
    "rt_dict_entries",
    "rt_for_iterable",
    // Fast DB operations (runtime_db.c)
    "rt_db_table_create",
    "rt_db_table_destroy",
    "rt_db_put",
    "rt_db_put_value_int",
    "rt_db_put_value_text",
    "rt_db_get",
    "rt_db_get_int",
    "rt_db_get_text",
    "rt_db_scan_range",
    "rt_db_scan_result",
    "rt_db_delete",
    "rt_db_row_count",
    "rt_db_col_count",
    // Batched DB operations (reduce extern call overhead)
    "rt_db_put_row3",
    "rt_db_get_int_by_pk",
    "rt_db_update_int",
    "rt_db_update_text",
    // Hosted linalg matrix-handle ABI.
    "__simple_runtime_matrix_f64_new",
    "__simple_runtime_matrix_f64_free",
    "__simple_runtime_matrix_f64_rows",
    "__simple_runtime_matrix_f64_cols",
    "__simple_runtime_matrix_f64_get",
    "__simple_runtime_gemm_add",
    // Integer-PK DB operations (zero string alloc from caller)
    "rt_db_iput3",
    "rt_db_iget_int",
    "rt_db_iupdate_int",
    "rt_db_idelete",
    // Index/slice operations
    "rt_index_get",
    "rt_index_set",
    "rt_slice",
    "rt_slice_text_bytes",
    "rt_contains",
    "rt_len",
    "rt_to_int_dynamic",
    "rt_any_to_int",
    "rt_any_to_int_opt",
    "rt_any_cast_int",
    "rt_any_cast_int_checked",
    "rt_any_cast_float_checked",
    "rt_char_to_string",
    // The final value of a `&mut` parameter, from the callee to its caller.
    "rt_mut_param_set",
    "rt_mut_param_take",
    // ANY+ANY dynamic add (tag-dispatched string-concat vs. integer add).
    // Emitted by MIR lowering (lowering_expr_ops.rs) whenever both operands are
    // ANY-typed (untyped params / erased receivers, e.g. inside the Simple Web
    // HTML layout renderer). Must be force-kept or `native`/`.smf` execution of
    // erased-add code fails to load with an undefined-symbol error for rt_any_add.
    // (Quoted text must not appear in comments here: build.rs takes the first
    // quoted token on every line in this list, so a quote creates a phantom name.)
    "rt_any_add",
    // ANY+ANY float-possible binops: runtime tag dispatch (int vs float lane)
    // for Sub/Mul/Div/Mod and ordered comparisons, mirroring rt_any_add.
    // Emitted by MIR lowering for ANY+ANY operands where UnboxInt/UnboxFloat
    // cannot be chosen statically (seed_mir_any_binop_result_unboxed doc).
    "rt_any_sub",
    "rt_any_mul",
    "rt_any_div",
    "rt_any_mod",
    "rt_any_lt",
    "rt_any_gt",
    "rt_any_le",
    "rt_any_ge",
    // String operations
    "rt_string_new",
    "rt_string_concat",
    "rt_string_builder_new",
    "rt_string_builder_push",
    "rt_string_builder_finish",
    "rt_string_builder_len",
    "rt_string_builder_free",
    "rt_string_len",
    "rt_string_data",
    "rt_cstring_to_text",
    "rt_string_char_at",
    "rt_string_index_char",
    "rt_string_split",
    "rt_string_split_limit",
    "rt_string_bytes",
    "rt_string_chars",
    "rt_string_lines",
    "rt_string_repeat",
    "rt_string_is_digit",
    "rt_string_is_alpha",
    "rt_string_is_alnum",
    "rt_string_is_whitespace",
    "rt_string_char_count",
    "rt_string_to_digit",
    "rt_string_capitalize",
    "rt_string_swapcase",
    "rt_string_title",
    "rt_string_chomp",
    "rt_string_trim_start_matches",
    "rt_string_trim_end_matches",
    "rt_string_remove_prefix",
    "rt_string_remove_suffix",
    "rt_string_squeeze",
    "rt_string_replace_first",
    "rt_string_pad_left",
    "rt_string_pad_right",
    "rt_string_center",
    "rt_string_zfill",
    "rt_string_find_all",
    "rt_string_substr",
    "rt_string_substr_from",
    "rt_reverse",
    "rt_reverse_mut",
    "rt_sort",
    "rt_push",
    "rt_pop",
    "rt_clear",
    "rt_take",
    "rt_drop",
    "rt_string_sorted",
    "rt_string_partition",
    "rt_string_rpartition",
    "rt_string_replace",
    "rt_string_trim",
    "rt_string_trim_start",
    "rt_string_trim_end",
    "rt_string_join",
    "rt_string_to_upper",
    "rt_string_to_lower",
    "rt_string_to_int",
    "rt_string_to_int_lenient",
    "rt_string_find",
    "rt_string_rfind",
    "rt_string_index_of",
    "rt_string_eq",
    "rt_string_contains",
    "rt_string_count",
    "rt_string_slice_fresh",
    "rt_string_starts_with",
    "rt_string_ends_with",
    "rt_utf8_count_codepoints",
    "rt_utf8_validate",
    "rt_utf8_find_invalid",
    "rt_text_count_codepoints",
    "rt_text_cmp_any",
    "rt_text_eq_any",
    // Time operations backed by runtime_time.c and runtime_timestamp.c.
    "rt_time_now_nanos",
    "rt_time_now_micros",
    "rt_time_now_unix_micros",
    "rt_progress_clock_now_nanos",
    "rt_progress_tls_clear",
    "rt_progress_tls_is_initialized",
    "rt_progress_tls_start_nanos",
    "rt_progress_tls_store_start_nanos",
    "rt_swi_build",
    "rt_swi_char_to_byte",
    "rt_swi_byte_to_char",
    "rt_swi_free",
    "rt_rank_select_build",
    "rt_rank_query",
    "rt_select_query",
    "rt_rank_select_free",
    "rt_hash_text",
    // Regex operations
    "sffi_regex_is_match",
    "sffi_regex_find",
    "sffi_regex_find_all",
    "sffi_regex_captures",
    "sffi_regex_replace",
    "sffi_regex_replace_all",
    "sffi_regex_split",
    "sffi_regex_split_n",
    // Math shims (f64 C ABI — must stay resolvable so the JIT emits direct
    // native calls instead of routing hot math through the interpreter bridge)
    "rt_math_pow",
    "rt_math_log",
    "rt_math_log10",
    "rt_math_log2",
    "rt_math_exp",
    "rt_math_sqrt",
    "rt_math_cbrt",
    "rt_math_sin",
    "rt_math_cos",
    "rt_math_tan",
    "rt_math_asin",
    "rt_math_acos",
    "rt_math_atan",
    "rt_math_atan2",
    "rt_math_sinh",
    "rt_math_cosh",
    "rt_math_tanh",
    "rt_math_floor",
    "rt_math_ceil",
    "rt_math_round",
    "rt_math_trunc",
    "rt_math_abs",
    "rt_math_hypot",
    "rt_math_gcd",
    "rt_math_min",
    "rt_math_max",
    "rt_math_clamp",
    "rt_math_fma",
    "rt_math_nan",
    "rt_math_inf",
    "rt_math_is_nan",
    "rt_math_is_inf",
    "rt_math_is_finite",
    // Value creation/conversion
    "rt_value_int",
    "rt_value_u64",
    "rt_value_u64_compact",
    "rt_value_is_u64",
    "rt_value_unit",
    "rt_value_is_unit",
    "rt_unit_type_id",
    "rt_unit_inner",
    "rt_value_float",
    "rt_value_bool",
    "rt_value_nil",
    // Object operations
    "rt_object_new",
    "rt_object_field_get",
    "rt_object_field_set",
    // Closure operations
    "rt_closure_new",
    "rt_closure_set_capture",
    "rt_closure_get_capture",
    "rt_closure_func_ptr",
    "rt_closure_set_boundary_facts",
    "rt_closure_release_fresh",
    "rt_closure_unscoped",
    "rt_closure_boundary_facts",
    "rt_closure_new_text_borrow",
    "rt_closure_borrows_text",
    "rt_closure_retain",
    "rt_closure_release",
    // Enum operations
    "rt_enum_check_discriminant",
    "rt_enum_check_variant",
    "rt_try_is_absent",
    "rt_enum_new",
    "rt_enum_new_none",
    "rt_enum_new_raw_f64",
    "rt_enum_register_name",
    "rt_enum_register_raw_f64_payload",
    "rt_enum_register_renderer",
    "rt_struct_register_any_renderer",
    "rt_enum_id",
    "rt_enum_discriminant",
    "rt_enum_payload",
    "rt_enum_payload_tagged",
    "rt_heap_ref_wellformed",
    // Raw memory allocation
    "rt_alloc",
    "rt_free",
    "rt_ptr_to_value",
    "rt_value_to_ptr",
    // Raw pointer operations
    "rt_ptr_read_i32",
    "rt_ptr_read_i64",
    "rt_ptr_read_u8",
    "rt_ptr_write_u8",
    "rt_ptr_write_bytes_raw",
    "rt_call_ptr_0",
    "rt_call_ptr_1",
    "rt_call_ptr_2",
    "rt_call_ptr_3",
    "rt_ptr_write_i16",
    "rt_ptr_write_i32",
    "rt_ptr_write_i64",
    "rt_provider_query_v1_call",
    "rt_cli_command_v1_call",
    "rt_host_dynlib_open",
    "rt_host_dynlib_symbol",
    "rt_host_dynlib_close",
    "rt_dyn_torch_tensor_from_bits_1d",
    "rt_memset",
    "rt_memcpy",
    // Async/concurrency operations
    "rt_wait",
    "rt_future_new",
    "rt_future_await",
    "rt_thread_spawn_isolated",
    "rt_thread_spawn_isolated_with_args",
    "rt_pool_submit",
    "rt_pool_join",
    "rt_pool_is_done",
    "rt_pool_set_parallelism",
    "rt_pool_get_parallelism",
    "rt_pool_uses_global_fifo_queue",
    "rt_pool_uses_work_stealing",
    "rt_pool_safepoint",
    "rt_pool_submitted_count",
    "rt_pool_completed_count",
    "rt_pool_pending_count",
    "rt_pool_busy_count",
    "rt_pool_blocked_count",
    "rt_pool_state_create_v1",
    "rt_pool_state_try_submit_i64_v1",
    "rt_pool_task_status_i64_v1",
    "rt_pool_task_join_i64_v1",
    "rt_pool_task_release_i64_v1",
    "rt_pool_state_close_v1",
    "rt_pool_state_join_idle_v1",
    "rt_pool_state_outstanding_v1",
    "rt_pool_state_pending_v1",
    "rt_pool_state_running_v1",
    "rt_pool_state_completed_v1",
    "rt_pool_state_destroy_v1",
    "rt_thread_join",
    "rt_thread_is_done",
    "rt_thread_error",
    "rt_thread_id",
    "rt_thread_free",
    "rt_thread_available_parallelism",
    "rt_cpu_affinity_avx2_acquire",
    "rt_cpu_affinity_avx2_generation",
    "rt_cpu_affinity_avx2_thread_id",
    "rt_cpu_affinity_avx2_cpu",
    "rt_cpu_affinity_avx2_validate",
    "rt_cpu_affinity_avx2_release",
    "rt_parser_mask_call_u8x32",
    "rt_parser_lexical_mask_call_u8x32",
    "spl_thread_cpu_count",
    "rt_thread_sleep",
    "rt_thread_sleep_ms",
    "rt_thread_yield",
    "rt_thread_spawn_limited",
    "rt_thread_spawn_limited_with_args",
    "rt_thread_join_limited",
    "rt_thread_was_killed",
    "rt_thread_get_violation_type",
    "rt_thread_get_violation_value",
    "rt_thread_is_done_limited",
    "rt_thread_error_limited",
    "rt_thread_id_limited",
    "rt_thread_free_limited",
    "rt_volatile_read_u8",
    "rt_volatile_read_u16",
    "rt_volatile_read_u32",
    "rt_volatile_read_u64",
    "rt_volatile_write_u8",
    "rt_volatile_write_u16",
    "rt_volatile_write_u32",
    "rt_volatile_write_u64",
    "rt_memory_barrier",
    "rt_load_barrier",
    "rt_store_barrier",
    "rt_read_cr3",
    "rt_write_cr3",
    "rt_invlpg",
    "rt_actor_spawn",
    "rt_actor_send",
    "rt_actor_stop",
    "rt_actor_try_send",
    "rt_actor_recv",
    // Generator operations
    "rt_generator_new",
    "rt_generator_next",
    "rt_generator_get_state",
    "rt_generator_set_state",
    "rt_generator_store_slot",
    "rt_generator_load_slot",
    "rt_generator_get_ctx",
    "rt_generator_mark_done",
    // Interpreter bridge SFFI
    "rt_interp_call",
    "rt_interp_eval",
    // Error handling
    "rt_function_not_found",
    "rt_method_not_found",
    "rt_value_not_callable",
    // I/O operations
    "rt_print_str",
    "rt_println_str",
    "rt_eprint_str",
    "rt_eprintln_str",
    "rt_stdout_write",
    "rt_stdout_flush",
    "rt_stderr_write",
    "rt_stderr_flush",
    "rt_print_value",
    "rt_println_value",
    "rt_value_print",
    "rt_value_println",
    "rt_eprint_value",
    "rt_eprintln_value",
    "rt_capture_stdout_start",
    "rt_capture_stderr_start",
    // Environment & Process operations
    "rt_env_get",
    "rt_env_get_raw",
    "rt_env_get_i64",
    "rt_lexer_source_set",
    "rt_lexer_source_slice",
    "rt_env_set",
    "rt_get_env",
    "rt_set_env",
    "rt_env_cwd",
    "rt_env_all",
    "rt_env_vars",
    "rt_env_exists",
    "rt_env_remove",
    "rt_env_home",
    "rt_env_temp",
    "rt_exit",
    "rt_process_run",
    "rt_process_run_inherit",
    "rt_process_spawn",
    "rt_process_spawn_async",
    "rt_process_spawn_async_value",
    "rt_process_spawn_guarded",
    "rt_process_spawn_inherit",
    "rt_process_is_running",
    "rt_process_wait",
    // rt_process_kill(pid) -> bool. THE contract (one symbol, four engines):
    //   * Signals the one process `pid`, never its descendants. A caller that
    //     needs the tree uses rt_process_kill_tree on a session-owned pid.
    //   * pid <= 0 is false. A pid that is already gone is NOT an error on the
    //     C/core owners (ESRCH -> true: the goal state holds).
    //   * Ownership: the C and core owners signal any pid the caller may
    //     signal (SIGTERM on POSIX, TerminateProcess on Windows) and do not
    //     reap. The Rust (env_process.rs) and interpreter (system.rs) twins
    //     kill-and-reap only pids in their own spawn table and answer false
    //     for every other pid. That divergence is recorded, not endorsed: the
    //     conformance surface every engine meets is "an owned pid, killed, is
    //     not running afterwards and its wait returns"; see
    //     src/runtime/test/process_tree_selfcheck.c and
    //     test/01_unit/lib/test_runner/runner_timeout_kills_tree_spec.spl.
    //     Making the twins delegate to one table is owned by the env_process.rs
    //     lane.
    "rt_process_kill",
    // Session-owned process trees (src/runtime/runtime_process_tree.c), the
    // one mechanism by which a timed-out test kills everything it started.
    // rt_process_spawn_session forks + setsid + exec, so pid == session id and
    // every descendant inherits it; rt_process_kill_tree(pid) SIGKILLs every
    // process whose session id is pid and reaps the leader. Hosts without an
    // arm (Windows: the Job object owns capture children; SimpleOS) answer
    // RT_PTREE_UNSUPPORTED (-100000), never success.
    "rt_process_tree_support",
    "rt_process_spawn_session",
    "rt_process_spawn_session_value",
    "rt_process_session_wait",
    "rt_process_session_is_running",
    "rt_process_kill_session",
    "rt_process_kill_tree",
    "rt_child_set_pdeathsig",
    "rt_proc_start_time",
    "rt_process_owned_cancel",
    "rt_process_owned_cancel_value",
    "rt_process_owned_terminate",
    // Runtime-owned opaque process V3 adapter.  The C owner is deliberately
    // additive and keeps RtOwnedProcessTokenV2 private; interpreter mode
    // registers these names only to reject them explicitly.
    "rt_process_owned_v3_start_value",
    "rt_process_owned_v3_poll_value",
    "rt_process_owned_v3_input_value",
    "rt_process_owned_v3_cancel_value",
    "rt_process_owned_v3_result_value",
    "rt_process_owned_v3_collect_value",
    "rt_process_owned_v3_release_value",
    "rt_process_owned_v3_capabilities_value",
    "rt_process_owned_v3_set_capture_limits_value",
    "rt_process_owned_v3_observation_value",
    "rt_process_pin_executable_owned_value",
    "rt_process_close_pinned_executable_owned_value",
    "rt_process_pinned_executable_sha256_value",
    "rt_process_pinned_executable_producer_sha256_value",
    "rt_process_owned_v3_start_pinned_value",
    // Process Observation V4: exact native provider; interpreter registers an
    // explicit unavailable capability receipt and rejects authority methods.
    "rt_sosix_darwin_snapshot_v1_capabilities_value",
    "rt_sosix_darwin_snapshot_v1_start_value",
    "rt_sosix_darwin_bound_image_v1_start_value",
    "rt_sosix_darwin_snapshot_v1_poll_value",
    "rt_sosix_darwin_snapshot_v1_cancel_value",
    "rt_sosix_darwin_snapshot_v1_output_value",
    "rt_sosix_darwin_snapshot_v1_ack_value",
    "rt_sosix_directory_pair_open_v1",
    "rt_sosix_directory_pair_revalidate_v1",
    "rt_sosix_directory_pair_snapshot_v1",
    "rt_sosix_directory_pair_close_v1",
    "rt_process_observation_v4_capabilities_value",
    "rt_process_observation_v4_pin_cwd_value",
    "rt_process_observation_v4_cwd_digest_value",
    "rt_process_observation_v4_close_cwd_value",
    "rt_process_observation_v4_reserved_matches_value",
    "rt_process_observation_v4_reserve_value",
    "rt_process_observation_v4_reserved_state_value",
    "rt_process_observation_v4_reserved_start_pinned_value",
    "rt_process_observation_v5_reserved_start_admitted_value",
    "rt_process_observation_v6_reserved_start_deferred_admitted_value",
    "rt_process_observation_v6_reserved_poll_launch_value",
    "rt_process_observation_v4_reserved_observe_value",
    "rt_process_observation_v4_reserved_ack_value",
    "rt_process_observation_v4_reserved_confirm_release_value",
    "rt_process_observation_v4_reserved_abandon_value",
    "rt_process_observation_v4_start_value",
    "rt_process_observation_v4_start_pinned_value",
    "rt_process_observation_v4_poll_value",
    "rt_process_observation_v4_cancel_value",
    "rt_process_observation_v4_collect_value",
    "rt_process_observation_v4_ack_collect_value",
    "rt_process_inspection_v1_start_pinned_value",
    "rt_process_inspection_v1_input_receipt_value",
    "rt_process_pin_executable",
    "rt_process_close_pinned_executable",
    "rt_process_spawn_pinned_piped",
    "rt_process_validate_byte_endpoint_v1",
    "rt_process_byte_endpoint_state_v1",
    "rt_process_read_byte_endpoint_v1",
    "rt_process_close_byte_endpoint_v1",
    "rt_process_execute",
    "rt_pty_open",
    "rt_pty_spawn",
    "rt_io_tcp_socket_create",
    "rt_io_tcp_bind",
    "rt_io_tcp_bind_fd",
    "rt_io_tcp_listen",
    "rt_io_tcp_accept",
    "rt_io_tcp_accept_timeout",
    "rt_io_tcp_connect",
    "rt_io_tcp_connect_poll",
    "rt_io_tcp_connect_start",
    "rt_io_tcp_connect_timeout",
    "rt_dns_lookup",
    "rt_dns_lookup_cancel",
    "rt_dns_lookup_poll",
    "rt_dns_lookup_start",
    "rt_dns_lookup_timeout_ms",
    "rt_browser_http_job_start",
    "rt_browser_http_job_start_public_limited",
    "rt_browser_http_job_poll",
    "rt_browser_http_job_take_response",
    "rt_browser_http_job_take_error",
    "rt_browser_http_job_cancel",
    "rt_browser_http_job_free",
    "rt_io_tcp_read",
    "rt_io_tcp_read_exact",
    "rt_io_tcp_read_exact_len",
    "rt_io_tcp_read_line",
    "rt_io_tcp_drain_line",
    "rt_io_tcp_write",
    "rt_io_tcp_write_text",
    "rt_io_tcp_write_text_read_exact_len",
    "rt_io_tcp_flush",
    "rt_io_tcp_probe_peer",
    "rt_io_tcp_close",
    "rt_io_tcp_local_addr",
    "rt_io_tcp_peer_addr",
    "rt_io_tcp_set_nodelay",
    "rt_io_tcp_set_nonblocking",
    "rt_socket_nonblock_prepare",
    "rt_socket_nonblock_commit",
    "rt_socket_nonblock_mask",
    "rt_io_tcp_set_reuseaddr",
    "rt_io_tcp_set_reuseport",
    "rt_io_tcp_set_read_timeout",
    "rt_io_tcp_set_write_timeout",
    "rt_io_tcp_shutdown",
    "rt_event_loop_create",
    "rt_event_loop_register",
    "rt_event_loop_deregister",
    "rt_event_loop_poll",
    "rt_event_loop_poll_get_fd",
    "rt_event_loop_poll_get_ready",
    "rt_event_loop_poll_get_token",
    "rt_event_loop_close",
    "rt_win32_window_raw_hwnd",
    "rt_win32_event_poll",
    "rt_win32_event_wparam",
    "rt_win32_event_lparam",
    "rt_value_raw_i64",
    "rt_tls_client_connect",
    "rt_tls_client_connect_with_sni",
    "rt_tls_client_connect_address_with_sni_timeout",
    "rt_tls_client_upgrade_tcp",
    "rt_tls_client_write",
    "rt_tls_client_read_checked",
    "rt_tls_client_write_timeout",
    "rt_tls_client_read_timeout_checked",
    "rt_tls_client_read_bytes_timeout_checked",
    "rt_tls_client_close",
    "rt_tls_get_protocol_version",
    "rt_platform_name",
    "rt_package_host_evidence",
    "rt_get_host_target_code",
    "rt_term_enable_ansi",
    "rt_term_get_size",
    "rt_terminal_get_size",
    "rt_terminal_enable_raw_mode",
    "rt_terminal_disable_raw_mode",
    "rt_terminal_is_tty",
    "rt_terminal_stdout_is_tty",
    "rt_stdin_read_byte",
    "stdin_read_char",
    "rt_cli_arg_count",
    "rt_cli_arg_at",
    "rt_cli_get_args",
    "rt_cli_print_help",
    "rt_cli_print_version",
    "rt_cli_version",
    "rt_cli_dispatch_rust",
    "rt_cli_exit",
    "rt_cli_file_exists",
    "rt_cli_read_file",
    "rt_cli_watch_file",
    "rt_cli_handle_compile",
    "rt_cli_handle_run",
    "rt_cli_handle_web",
    "rt_cli_handle_diagram",
    "rt_cli_handle_linkers",
    "rt_cli_run_file",
    "rt_cli_run_code",
    "rt_cli_run_repl",
    "rt_cli_run_tests",
    "rt_cli_run_tests_process_args",
    "rt_cli_run_verify",
    "rt_cli_run_check",
    "rt_cli_run_lint",
    "rt_cli_run_fmt",
    "rt_cli_run_fix",
    "rt_cli_run_lex",
    "rt_cli_run_migrate",
    "rt_cli_run_query",
    "rt_cli_run_sffi_gen",
    "rt_cli_run_gen_lean",
    "rt_compile_to_native",
    "rt_compile_to_native_with_opt",
    "rt_decision_probe",
    "rt_condition_probe",
    "rt_path_probe",
    "rt_simd_has_sse",
    "rt_simd_has_avx",
    "rt_simd_has_avx2",
    "rt_simd_has_neon",
    "rt_simd_has_rvv",
    "rt_simd_fill_row_u32",
    "rt_simd_copy_row_u32",
    "rt_simd_engine2d_neon_hits",
    "rt_simd_engine2d_neon_reset",
    "rt_mlkem_ntt_simd_backend",
    "rt_mlkem_ntt_simd_batch",
    "rt_mlkem_ntt_simd_hits",
    "rt_mlkem_ntt_simd_observed_rvv_vlen_bits",
    "rt_mlkem_ntt_simd_reset",
    "rt_simd_detect_profile",
    "rt_simd_profile_name",
    // Phase 1 SIMD int bitwise / shift externs.
    "rt_simd_xor_i32x4",
    "rt_simd_and_i32x4",
    "rt_simd_or_i32x4",
    "rt_simd_shl_i32x4",
    "rt_simd_shr_i32x4",
    "rt_simd_xor_i32x8",
    "rt_simd_and_i32x8",
    "rt_simd_or_i32x8",
    "rt_simd_shl_i32x8",
    "rt_simd_shr_i32x8",
    // Phase 2 seed — Vec16u8 byte ops.
    "rt_simd_add_u8x16",
    // Phase 2 — AES-NI / NEON / scalar AES round intrinsics.
    "rt_simd_aes_round_u8x16",
    "rt_simd_aes_round_last_u8x16",
    "rt_simd_str_search",
    "rt_simd_str_last_index_of",
    "rt_simd_str_equal",
    "rt_engine2d_simd_fill_u32",
    "rt_engine2d_simd_copy_u32",
    "rt_engine2d_simd_copy_span_u32",
    "rt_engine2d_simd_fill_span_u32",
    "rt_engine2d_simd_blend_span_u32",
    "rt_engine2d_simd_blend_const_span_u32",
    "rt_engine2d_simd_fill_row_u32",
    "rt_engine2d_simd_fill_rows_u32",
    "rt_engine2d_simd_copy_row_u32",
    "rt_engine2d_simd_blend_row_u32",
    "rt_opencl_is_available",
    "rt_opencl_platform_count",
    "rt_opencl_create_context",
    "rt_opencl_create_queue",
    "rt_opencl_create_program",
    "rt_opencl_build_program",
    "rt_opencl_create_kernel",
    "rt_opencl_mem_alloc",
    "rt_opencl_mem_free",
    "rt_opencl_write_buffer",
    "rt_opencl_write_buffer_at",
    "rt_opencl_read_buffer",
    "rt_opencl_set_kernel_arg_i64",
    "rt_opencl_set_kernel_arg_buffer",
    "rt_opencl_enqueue_ndrange",
    "rt_opencl_finish",
    "rt_opencl_release_kernel",
    "rt_opencl_release_program",
    "rt_opencl_release_queue",
    "rt_opencl_release_context",
    "rt_text_to_lower_ascii",
    "rt_text_to_upper_ascii",
    "rt_numeric_active_simd_tier",
    "rt_numeric_add_f32",
    "rt_numeric_mul_f32",
    "rt_numeric_fma_f32",
    "rt_numeric_dot_f32",
    "rt_numeric_sum_f32",
    "rt_numeric_min_f32",
    "rt_numeric_max_f32",
    "rt_numeric_add_f64",
    "rt_numeric_mul_f64",
    "rt_numeric_fma_f64",
    "rt_numeric_sum_f64",
    "rt_numeric_dot_f64",
    "rt_numeric_xor_sum_u64",
    "rt_numeric_contains_u64",
    "rt_aes_encrypt_block_with_expanded",
    "rt_aes_decrypt_block_with_expanded",
    "rt_aes_sbox",
    "rt_aes_rcon",
    "rt_aes128_encrypt_block_into",
    "rt_aes128_encrypt_block_pure",
    "rt_aes128_decrypt_block_pure",
    "rt_tls13_sha256",
    "rt_sha512_digest",
    "rt_sha384_digest",
    "rt_tls13_hkdf_extract",
    "rt_tls13_hkdf_extract_into",
    "rt_tls13_hkdf_expand_into",
    "rt_tls13_hkdf_expand_label",
    "rt_tls13_hkdf_expand_label_into",
    "rt_tls13_hkdf_expand_label_derived",
    "rt_tls13_hkdf_expand_label_key",
    "rt_tls13_hkdf_expand_label_iv",
    "rt_tls13_hkdf_expand_label_finished",
    "rt_tls13_hkdf_expand_label_client_hs",
    "rt_tls13_hkdf_expand_label_server_hs",
    "rt_tls13_hkdf_expand_label_client_app",
    "rt_tls13_hkdf_expand_label_server_app",
    "rt_tls13_aes128_gcm_encrypt",
    // Runtime configuration
    "rt_set_macro_trace",
    "rt_is_macro_trace_enabled",
    "rt_set_debug_mode",
    "rt_is_debug_mode_enabled",
    "rt_is_interpreter_runtime",
    "rt_is_jit_runtime",
    // File I/O operations - metadata
    "rt_file_exists",
    "rt_file_is_regular_no_follow",
    "rt_file_is_char_device",
    "rt_file_stat",
    // File I/O operations - file ops
    "rt_file_canonicalize",
    "rt_file_read_text",
    "rt_file_read_regular_no_follow_bounded",
    "rt_file_read_regular_no_follow_bounded_raw",
    "rt_file_read_text_raw",
    "rt_file_read_regular_no_follow_bounded_bytes",
    "rt_file_read_regular_no_follow_last_failure",
    "rt_file_read_text_rv",
    "rt_file_write_text",
    "rt_file_fsync",
    "rt_file_fsync_cached",
    "rt_file_sync",
    "rt_dir_sync",
    "rt_file_read_under_root_bytes",
    "rt_dir_is_root_owned_no_follow_tagged_v1",
    "rt_file_read_root_owned_no_follow_bounded_tagged_v1",
    "rt_file_write_under_root_bytes",
    "rt_file_create_excl",
    "rt_file_view_open_beneath_no_follow_v1",
    "rt_file_view_mapping_supported_v1",
    "rt_file_view_map_copy_v1",
    "rt_file_view_prefetch_v1",
    "rt_file_view_close_v1",
    "rt_file_view_pread_exact_v1",
    "rt_file_view_device_v1",
    "rt_file_view_inode_v1",
    "rt_file_view_size_v1",
    "rt_file_view_map_ro_open_v1",
    "rt_file_view_map_ro_size_v1",
    "rt_file_view_map_ro_read_slice_v1",
    "rt_file_view_map_ro_read_u32_le_v1",
    "rt_file_view_map_ro_read_u64_le_v1",
    "rt_file_view_map_ro_read_utf8_v1",
    "rt_file_view_map_ro_close_v1",
    "rt_phase_cell_wait_u32_v1",
    "rt_phase_cell_wake_v1",
    "rt_pinned_archive_open_beneath_v1",
    "rt_pinned_archive_device_v1",
    "rt_pinned_archive_inode_v1",
    "rt_pinned_archive_size_v1",
    "rt_pinned_archive_close_v1",
    "rt_file_copy",
    "rt_file_copy_create_excl_no_follow",
    "rt_file_link_create_excl_no_follow",
    "rt_file_clone_extents",
    "rt_file_remove",
    "rt_file_size",
    "rt_file_hash_sha256",
    "rt_file_lock",
    "rt_file_unlock",
    "rt_file_lock_owned_acquire_v2",
    "rt_file_lock_owned_state_v2",
    "rt_file_lock_owned_release_v2",
    "rt_file_rename",
    "rt_file_read_lines",
    "rt_file_append_text",
    "rt_file_read_bytes",
    "rt_file_mmap_read_text",
    "rt_file_mmap_len",
    "rt_file_mmap_read_text_rv",
    "rt_file_mmap_read_bytes",
    "rt_file_mmap_read_bytes_rv",
    "rt_file_read_text_at",
    "rt_file_read_text_at_checked",
    "rt_file_write_text_at",
    "rt_file_write_text_at_cached",
    "rt_file_write_text_at_cached_repeat",
    "rt_bytes_from_raw",
    "rt_u32s_from_raw",
    "rt_write_u32s_to_raw",
    "rt_write_u32s_strided_to_raw",
    "rt_write_u32s_to_raw_checksum",
    "rt_write_fill_u32s_to_raw_checksum",
    "rt_vulkan_readback_u32_array",
    "rt_vulkan_readback_u32_array_checksum",
    "rt_simple_sandbox_section_start",
    "rt_simple_sandbox_section_end",
    "rt_bytes_to_text",
    "rt_tls_wire_from_bytes",
    "rt_char_from_code",
    "rt_text_to_bytes",
    "rt_file_write_bytes",
    "rt_file_wrap_smf_dynlib",
    "rt_file_extract_smf_dynlib",
    "rt_file_move",
    "rt_mmap",
    "rt_mmap_create",
    "rt_cpu_topology_count",
    "rt_cpu_topology_field",
    "rt_thread_pin_current",
    "rt_thread_current_cpu",
    "rt_munmap",
    "rt_madvise",
    "rt_msync",
    // Async I/O driver
    "rt_driver_create",
    "rt_driver_destroy",
    "rt_driver_submit_accept",
    "rt_driver_submit_connect",
    "rt_driver_submit_recv",
    "rt_driver_submit_send",
    "rt_driver_submit_sendfile",
    "rt_driver_submit_read",
    "rt_driver_submit_write",
    "rt_driver_submit_open",
    "rt_driver_submit_close",
    "rt_driver_submit_fsync",
    "rt_driver_submit_timeout",
    "rt_driver_submit_child_exit",
    "rt_driver_flush",
    "rt_driver_poll",
    "rt_driver_poll_id",
    "rt_driver_poll_result",
    "rt_driver_poll_flags",
    "rt_driver_poll_data",
    "rt_driver_poll_data_len",
    "rt_driver_cancel",
    "rt_driver_backend_name",
    "rt_driver_supports_sendfile",
    "rt_driver_supports_zero_copy",
    // Random operations
    "rt_random_hex",
    // Hash operations
    "rt_sha1_new",
    "rt_sha1_write",
    "rt_sha1_finish",
    "rt_sha1_finish_base64",
    "rt_sha1_finish_bytes",
    "rt_sha1_reset",
    "rt_sha1_free",
    "rt_sha256",
    "rt_sha256_new",
    "rt_sha256_write",
    "rt_sha256_finish",
    "rt_sha256_finish_bytes",
    "rt_sha256_reset",
    "rt_sha256_free",
    "rt_xxhash_new",
    "rt_xxhash_new_with_seed",
    "rt_xxhash_write",
    "rt_xxhash_finish",
    "rt_xxhash_reset",
    "rt_xxhash_free",
    "rt_xxh3_128_text",
    // File I/O operations - directory
    "rt_dir_create",
    "rt_dir_list",
    "rt_dir_remove",
    "rt_file_find",
    "rt_dir_glob",
    "rt_dir_create_all",
    "rt_dir_walk",
    "rt_current_dir",
    "rt_set_current_dir",
    "rt_dir_remove_all",
    // File I/O operations - descriptor
    "rt_file_open",
    "rt_file_get_size",
    "rt_file_close",
    "rt_fd_pread",
    "rt_fd_pwrite",
    // File I/O operations - path
    "rt_path_basename",
    "rt_path_dirname",
    "rt_path_ext",
    "rt_path_absolute",
    "rt_path_separator",
    "rt_path_stem",
    "rt_path_relative",
    "rt_path_join",
    "rt_path_normalize",
    // File locking
    "rt_file_lock",
    "rt_file_unlock",
    "rt_file_lock_owned_acquire_v2",
    "rt_file_lock_owned_state_v2",
    "rt_file_lock_owned_release_v2",
    // System info
    "rt_getpid",
    "rt_getppid",
    "rt_parent_watchdog_start",
    "rt_process_exists",
    "rt_hostname",
    "rt_black_box",
    "rt_system_cpu_count",
    "rt_time_now_monotonic_ms",
    // High-performance collections (HashMap)
    "rt_hashmap_new",
    "rt_hashmap_insert",
    "rt_hashmap_get",
    "rt_hashmap_contains_key",
    "rt_hashmap_remove",
    "rt_hashmap_len",
    "rt_hashmap_clear",
    "rt_hashmap_keys",
    "rt_hashmap_values",
    "rt_hashmap_entries",
    "rt_hashmap_drop",
    // High-performance collections (BTreeMap)
    "rt_btreemap_new",
    "rt_btreemap_insert",
    "rt_btreemap_get",
    "rt_btreemap_contains_key",
    "rt_btreemap_remove",
    "rt_btreemap_len",
    "rt_btreemap_clear",
    "rt_btreemap_keys",
    "rt_btreemap_values",
    "rt_btreemap_entries",
    "rt_btreemap_first_key",
    "rt_btreemap_last_key",
    "rt_btreemap_drop",
    // High-performance collections (HashSet)
    "rt_hashset_new",
    "rt_hashset_insert",
    "rt_hashset_contains",
    "rt_hashset_remove",
    "rt_hashset_len",
    "rt_hashset_clear",
    "rt_hashset_to_array",
    "rt_hashset_union",
    "rt_hashset_intersection",
    "rt_hashset_difference",
    "rt_hashset_symmetric_difference",
    "rt_hashset_is_subset",
    "rt_hashset_is_superset",
    "rt_hashset_drop",
    // High-performance collections (BTreeSet)
    "rt_btreeset_new",
    "rt_btreeset_insert",
    "rt_btreeset_contains",
    "rt_btreeset_remove",
    "rt_btreeset_len",
    "rt_btreeset_clear",
    "rt_btreeset_to_array",
    "rt_btreeset_first",
    "rt_btreeset_last",
    "rt_btreeset_union",
    "rt_btreeset_intersection",
    "rt_btreeset_difference",
    "rt_btreeset_symmetric_difference",
    "rt_btreeset_is_subset",
    "rt_btreeset_is_superset",
    "rt_btreeset_drop",
    // Sandbox operations (Phase 13)
    "rt_sandbox_reset",
    "rt_sandbox_set_cpu_time",
    "rt_sandbox_set_memory",
    "rt_sandbox_set_fd_limit",
    "rt_sandbox_set_thread_limit",
    "rt_sandbox_disable_network",
    "rt_sandbox_set_network_allowlist",
    "rt_sandbox_set_network_blocklist",
    "rt_sandbox_add_allowed_domain",
    "rt_sandbox_add_blocked_domain",
    "rt_sandbox_set_fs_readonly",
    "rt_sandbox_set_fs_restricted",
    "rt_sandbox_set_fs_overlay",
    "rt_sandbox_add_read_path",
    "rt_sandbox_add_write_path",
    "rt_sandbox_apply",
    "rt_sandbox_cleanup",
    "rt_sandbox_is_configured",
    "rt_sandbox_get_cpu_time",
    "rt_sandbox_get_memory",
    "rt_sandbox_get_network_mode",
    "rt_sandbox_get_fs_mode",
    // Security gate AOP runtime operations
    "rt_security_enter_gate",
    "rt_security_exit_gate",
    "rt_security_require_policy",
    "rt_security_enter_sandbox",
    "rt_security_exit_sandbox",
    "rt_security_audit_start",
    "rt_security_audit_success",
    "rt_security_audit_failure",
    "rt_security_reset_counters",
    "rt_security_gate_depth",
    "rt_security_policy_checks",
    "rt_security_audit_events",
    "rt_security_last_gate_id",
    "rt_security_last_policy_id",
    "rt_security_last_sandbox_id",
    "rt_security_last_audit_id",
    "rt_security_load_registry_sdn",
    "rt_security_loaded_registry_entries",
    "rt_security_register_policy",
    "rt_security_policy_allowed",
    "rt_security_register_sandbox",
    "rt_security_sandbox_registered",
    "rt_security_host_import_allowed",
    "rt_security_last_host_import_allowed",
    "rt_security_host_import_denials",
    "rt_to_string",
    "rt_raw_u64_to_string",
    "rt_raw_i64_to_string",
    "rt_raw_f32_to_string",
    "rt_value_to_string",
    "rt_value_eq",
    "rt_native_eq",
    "rt_native_neq",
    "rt_native_cmp",
    "rt_value_compare",
    "rt_value_truthy",
    // Signature verification (RSA-SHA256/512, Ed25519, ECDSA-P256) for SSH host keys
    "rt_rsa_sha256_verify",
    "rt_rsa_sha256_verify_checked",
    "rt_rsa_sha512_verify",
    "rt_rsa_sha512_verify_checked",
    "rt_ed25519_verify",
    "rt_ed25519_verify_checked",
    "rt_ecdsa_p256_verify",
    "rt_ecdsa_p256_verify_checked",
    // Signature generation (RFC 8332 RSA + RFC 5656 ECDSA-P256) for SSH host keys
    "rt_rsa_sha256_sign",
    "rt_rsa_sha256_sign_checked",
    "rt_rsa_sha512_sign",
    "rt_rsa_sha512_sign_checked",
    "rt_ed25519_sign",
    "rt_ed25519_sign_checked",
    "rt_ecdsa_p256_sign",
    "rt_ecdsa_p256_sign_checked",
    // PBKDF2-HMAC native helpers (FR pbkdf2_native_runtime_helpers_2026-05-01)
    "rt_pbkdf2_hmac_sha1",
    "rt_pbkdf2_hmac_sha256",
    "rt_pbkdf2_hmac_sha384",
    "rt_pbkdf2_hmac_sha512",
    // Curve25519 DH key exchange for SSH KEX
    "rt_dh_curve25519_keypair",
    "rt_dh_curve25519_public_key",
    "rt_dh_curve25519_shared_secret",
    "rt_dh_curve25519_free",
    // TLS / X25519 helpers used by the baremetal SSH guest lane
    "rt_tls13_x25519_public_key",
    "rt_tls13_x25519_shared_secret",
    "rt_ed25519_sign_seed",
    "rt_tls13_ed25519_sign",
    "rt_ssh_userauth_password_only_failure_payload",
    // Signal handling
    "rt_signal_install",
    "rt_signal_check",
    "rt_atexit_install",
    "rt_atexit_check",
    // CUDA runtime
    "rt_cuda_available",
    "rt_cuda_init",
    "rt_cuda_device_get",
    "rt_cuda_ctx_create",
    "rt_cuda_ctx_set_current",
    "rt_cuda_ctx_destroy",
    "rt_cuda_mem_alloc",
    "rt_cuda_mem_free",
    "rt_cuda_memset",
    "rt_cuda_memcpy_dtoh",
    "rt_cuda_module_load_data",
    "rt_cuda_module_unload",
    "rt_cuda_launch_kernel",
    "rt_cuda_sync",
    // Optional libtorch scalar status/out contracts. Interpreter resolution is
    // cached once per symbol; native/JIT lanes retain typed direct-call ABIs.
    "rt_torch_torchtensor_sum_checked",
    "rt_torch_torchtensor_mean_checked",
    "rt_torch_torchtensor_min_checked",
    "rt_torch_torchtensor_max_checked",
    "rt_torch_torchtensor_norm_checked",
    "rt_torch_torchtensor_det_checked",
    "rt_torch_torchtensor_std_checked",
    "rt_torch_torchtensor_var_checked",
    // ROCm runtime. These names include canonical unsupported-host
    // implementations from runtime_rocm.c, so hosted dynamic artifacts must
    // retain them even on non-ROCm systems; otherwise dyld/ld.so aborts before
    // the selected Metal/CPU backend can run.
    "rt_rocm_init",
    "rt_rocm_is_available",
    "rt_rocm_device_count",
    "rt_rocm_device_name",
    "rt_rocm_device_memory",
    "rt_rocm_device_identity",
    "rt_rocm_get_device",
    "rt_rocm_malloc",
    "rt_rocm_free",
    "rt_rocm_memset",
    "rt_rocm_compile_hsaco",
    "rt_rocm_get_function",
    "rt_rocm_launch_kernel",
    "rt_rocm_unload_module",
    "rt_rocm_synchronize",
    "rt_engine2d_rocm_upload_pixels",
    "rt_engine2d_rocm_upload_host_buf",
    "rt_engine2d_rocm_download_pixels",
    "rt_webgpu_is_available",
    "rt_webgpu_init",
    "rt_webgpu_shutdown",
    "rt_webgpu_create_surface",
    "rt_webgpu_destroy_surface",
    "rt_webgpu_upload_pixels",
    "rt_webgpu_present",
    "rt_webgpu_compute_draw",
    // Metal runtime (macOS) — needed for JIT-compiled code to resolve calls
    "rt_metal_init",
    "rt_metal_is_available",
    "rt_metal_device_count",
    "rt_metal_device_name",
    "rt_metal_device_memory",
    "rt_metal_create_device",
    "rt_metal_destroy_device",
    "rt_metal_create_command_queue",
    "rt_metal_destroy_command_queue",
    "rt_metal_create_command_buffer",
    "rt_metal_destroy_command_buffer",
    "rt_metal_commit_command_buffer",
    "rt_metal_wait_completed",
    "rt_metal_alloc_buffer",
    "rt_metal_free_buffer",
    "rt_metal_buffer_upload",
    "rt_metal_buffer_download",
    "rt_metal_compile_shader",
    "rt_metal_destroy_shader",
    "rt_metal_create_compute_pipeline",
    "rt_metal_destroy_pipeline",
    "rt_metal_create_compute_encoder",
    "rt_metal_end_compute_encoder",
    "rt_metal_destroy_compute_encoder",
    "rt_metal_set_buffer",
    "rt_metal_set_bytes",
    "rt_metal_dispatch_compute",
    "rt_metal_get_last_error",
    "rt_metal_run_compute_frame",
    "rt_metal_run_blit_frame",
    "rt_directx_execute_readback_checked",
    "rt_directx_hardware_adapter_identity",
    "rt_directx_submission_submit",
    "rt_directx_submission_poll",
    "rt_directx_submission_complete",
    "rt_directx_submission_retire",
    "rt_directx_submission_abandon",
    "rt_directx_submission_readback_pixel",
    "rt_directx_create_fence",
    "rt_directx_wait_fence",
    "rt_directx_destroy_fence",
    "rt_directx_timestamp_queries_supported",
    "rt_directx_create_timestamp_query",
    "rt_directx_begin_timestamp_query",
    "rt_directx_end_timestamp_query",
    "rt_directx_resolve_timestamp_ns",
    "rt_directx_destroy_timestamp_query",
    "rt_directx_scale_timestamp_ns",
    // ---- Auto-completion: cfg-active exported runtime symbols ----
    // Symbols below carry #[no_mangle]/#[export_name] in runtime/src and are present
    // in the default bootstrap build's libsimple_runtime cdylib, but were previously
    // absent from this curated list. Listing them lets the Cranelift JIT register and
    // resolve any rt_* the compiled code references (e.g. rt_unwrap_or_self) instead of
    // panicking in finalize_definitions. cfg-gated families (vulkan, pytorch, monoio,
    // packaging-compression, bench-internals) are intentionally excluded.
    "rt_actor_id",
    "rt_actor_is_alive",
    "rt_actor_join",
    "rt_actor_reply",
    "rt_aes256_encrypt_block_into",
    "rt_aes256_encrypt_block_pure",
    "rt_arena_alloc",
    "rt_arena_capacity",
    "rt_arena_free",
    "rt_arena_new",
    "rt_arena_reset",
    "rt_arena_used",
    "rt_array_all_truthy",
    "rt_array_any_truthy",
    "rt_array_concat",
    "rt_array_concat_checked",
    "rt_array_copy",
    "rt_array_count",
    "rt_array_data_ptr",
    "rt_array_drop",
    "rt_array_enumerate",
    "rt_array_extend_i64",
    "rt_array_fill",
    "rt_array_flatten",
    "rt_array_write_span",
    "rt_array_fill_span",
    "rt_array_free",
    "rt_array_header_ptr",
    "rt_string_free",
    "rt_string_unscoped",
    "rt_object_unscoped",
    "rt_object_release_ok",
    "rt_string_release_fresh",
    "rt_array_index_of",
    // Receiver-polymorphic index_of (array or text). Codegen emits this name
    // for the `index_of` method; without a manifest entry it resolves to
    // nothing at JIT time and silently de-JITs the whole module.
    "rt_index_of",
    "rt_array_join",
    "rt_array_last",
    "rt_array_last_index_of",
    "rt_array_max",
    "rt_array_min",
    "rt_array_new_with_cap",
    "rt_array_new_with_cap_bool",
    "rt_array_new_with_cap_i64",
    "rt_array_new_with_cap_js_value",
    "rt_array_new_with_cap_text",
    "rt_array_new_with_cap_f64",
    "rt_array_new_with_cap_u64",
    "rt_array_push_grow",
    "rt_array_push_no_grow",
    "rt_array_range",
    "rt_array_repeat",
    "rt_array_reverse",
    "rt_array_reversed",
    "rt_array_set_len_known",
    "rt_array_sort",
    "rt_array_sort_desc",
    "rt_array_sorted",
    "rt_array_sum",
    "rt_array_take",
    "rt_array_unique",
    "rt_array_zip",
    "rt_async_current_task_id",
    "rt_async_get_ctx",
    "rt_async_get_state",
    "rt_async_mark_done",
    "rt_async_poll_tasks",
    "rt_async_run_until_complete",
    "rt_async_schedule_await",
    "rt_async_set_state",
    "rt_async_spawn",
    "rt_async_spawn_task",
    "rt_atomic_bool_free",
    "rt_atomic_bool_compare_exchange",
    "rt_atomic_bool_fetch_and",
    "rt_atomic_bool_fetch_not",
    "rt_atomic_bool_fetch_or",
    "rt_atomic_bool_load",
    "rt_atomic_bool_new",
    "rt_atomic_bool_store",
    "rt_atomic_bool_swap",
    "rt_atomic_compare_exchange",
    "rt_atomic_fetch_add",
    "rt_atomic_fetch_and",
    "rt_atomic_fetch_or",
    "rt_atomic_fetch_sub",
    "rt_atomic_flag_clear",
    "rt_atomic_flag_free",
    "rt_atomic_flag_new",
    "rt_atomic_flag_test_and_set",
    "rt_atomic_free",
    "rt_atomic_int_compare_exchange",
    "rt_atomic_int_fetch_add",
    "rt_atomic_int_fetch_and",
    "rt_atomic_int_fetch_or",
    "rt_atomic_int_fetch_sub",
    "rt_atomic_int_fetch_xor",
    "rt_atomic_int_free",
    "rt_atomic_int_load",
    "rt_atomic_int_new",
    "rt_atomic_int_store",
    "rt_atomic_int_swap",
    "rt_atomic_load",
    "rt_atomic_new",
    "rt_atomic_store",
    "rt_atomic_swap",
    "rt_barrier_free",
    "rt_barrier_new",
    "rt_barrier_thread_count",
    "rt_barrier_wait",
    "rt_bdd_after_each",
    "rt_bdd_before_each",
    "rt_bdd_clear_state",
    "rt_bdd_describe_end",
    "rt_bdd_describe_start",
    "rt_bdd_describe_start_rv",
    "rt_bdd_executed_total",
    "rt_bdd_expect_eq",
    "rt_bdd_expect_eq_rv",
    "rt_bdd_expect_fail",
    "rt_bdd_expect_truthy",
    "rt_bdd_expect_truthy_rv",
    "rt_bdd_fail_rv",
    "rt_bdd_failed_total",
    "rt_bdd_format_results",
    "rt_bdd_has_failure",
    "rt_bdd_it_end",
    "rt_bdd_it_start",
    "rt_bdd_it_start_rv",
    "rt_bdd_note_skip",
    "rt_bdd_record_result",
    "rt_bdd_skip_tag_rv",
    "rt_bytes_u8_set",
    "rt_cargo_build",
    "rt_cargo_check",
    "rt_cargo_clean",
    "rt_cargo_test",
    "rt_channel_close",
    "rt_channel_free",
    "rt_channel_id",
    "rt_channel_is_closed",
    "rt_channel_new",
    "rt_channel_recv",
    "rt_channel_recv_timeout",
    "rt_channel_send",
    "rt_channel_try_recv",
    "rt_pool_is_done",
    "rt_pool_join",
    "rt_pool_get_parallelism",
    "rt_pool_set_parallelism",
    "rt_pool_submit",
    "rt_pool_uses_global_fifo_queue",
    "rt_pool_uses_work_stealing",
    "rt_pool_safepoint",
    "rt_pool_submitted_count",
    "rt_pool_completed_count",
    "rt_pool_pending_count",
    "rt_pool_busy_count",
    "rt_pool_blocked_count",
    "rt_pool_state_create_v1",
    "rt_pool_state_try_submit_i64_v1",
    "rt_pool_task_status_i64_v1",
    "rt_pool_task_join_i64_v1",
    "rt_pool_task_release_i64_v1",
    "rt_pool_state_close_v1",
    "rt_pool_state_join_idle_v1",
    "rt_pool_state_outstanding_v1",
    "rt_pool_state_pending_v1",
    "rt_pool_state_running_v1",
    "rt_pool_state_completed_v1",
    "rt_pool_state_destroy_v1",
    "rt_clear_args",
    "rt_get_args",
    "rt_cli_handle_add",
    "rt_cli_handle_build",
    "rt_cli_handle_cache",
    "rt_cli_handle_env",
    "rt_cli_handle_init",
    "rt_cli_handle_install",
    "rt_cli_handle_list",
    "rt_cli_handle_lock",
    "rt_cli_handle_remove",
    "rt_cli_handle_targets",
    "rt_cli_handle_tree",
    "rt_cli_handle_update",
    "rt_cli_run_brief",
    "rt_cli_run_constr",
    "rt_cli_run_context",
    "rt_cli_run_diff",
    "rt_cli_run_feature_gen",
    "rt_cli_run_i18n",
    "rt_cli_run_info",
    "rt_cli_run_mcp",
    "rt_cli_run_qualify_ignore",
    "rt_cli_run_replay",
    "rt_cli_run_spec_coverage",
    "rt_cli_run_spec_gen",
    "rt_cli_run_spipe_docgen",
    "rt_cli_run_task_gen",
    "rt_cli_run_todo_gen",
    "rt_cli_run_todo_scan",
    "rt_closure_free",
    "rt_concurrent_map_clear",
    "rt_concurrent_map_contains",
    "rt_concurrent_map_free",
    "rt_concurrent_map_get",
    "rt_concurrent_map_insert",
    "rt_concurrent_map_len",
    "rt_concurrent_map_new",
    "rt_concurrent_map_remove",
    "rt_concurrent_queue_free",
    "rt_concurrent_queue_is_empty",
    "rt_concurrent_queue_len",
    "rt_concurrent_queue_new",
    "rt_concurrent_queue_pop",
    "rt_concurrent_queue_push",
    "rt_concurrent_stack_free",
    "rt_concurrent_stack_is_empty",
    "rt_concurrent_stack_len",
    "rt_concurrent_stack_new",
    "rt_concurrent_stack_pop",
    "rt_concurrent_stack_push",
    "rt_condvar_free",
    "rt_condvar_new",
    "rt_condvar_notify_all",
    "rt_condvar_notify_one",
    "rt_condvar_wait",
    "rt_condvar_wait_timeout",
    "rt_context_generate",
    "rt_context_stats",
    "rt_contract_violation_free",
    "rt_contract_violation_func_name",
    "rt_contract_violation_kind",
    "rt_contract_violation_message",
    "rt_contract_violation_new",
    "rt_panic",
    "rt_coverage_clear",
    "rt_coverage_condition_probe",
    "rt_coverage_decision_probe",
    "rt_coverage_dump_sdn",
    "rt_coverage_dump_sdn_cstr",
    "rt_coverage_enabled",
    "rt_coverage_free_sdn",
    "rt_coverage_path_finalize",
    "rt_coverage_path_probe",
    "rt_cuda_ctx_synchronize",
    "rt_cuda_event_create",
    "rt_cuda_mem_host_alloc",
    "rt_cuda_mem_host_free",
    "rt_cuda_mem_host_get_device_pointer",
    "rt_cuda_device_get_attribute",
    "rt_cuda_event_record",
    "rt_cuda_event_synchronize",
    "rt_cuda_event_elapsed_ns",
    "rt_cuda_event_destroy",
    "rt_cuda_event_elapsed_ms",
    "rt_cuda_stream_create",
    "rt_cuda_stream_destroy",
    "rt_cuda_stream_synchronize",
    "rt_cuda_memcpy_htod_async",
    "rt_cuda_memcpy_dtoh_async",
    "rt_cuda_launch_kernel_ex",
    "rt_vulkan_timestamp_supported",
    "rt_vulkan_timestamp_period_fnum",
    "rt_vulkan_query_elapsed_ns",
    "rt_cuda_device_compute_capability",
    "rt_cuda_device_count",
    "rt_cuda_device_identity",
    "rt_cuda_processing_device_snapshot_v1",
    "rt_cuda_processing_buffer_probe_begin_v1",
    "rt_cuda_processing_buffer_probe_drain_v1",
    "rt_cuda_device_name",
    "rt_cuda_vulkan_interop_supported",
    "rt_cuda_import_external_memory_fd",
    "rt_cuda_external_memory_devptr",
    "rt_cuda_destroy_external_memory",
    "rt_cuda_import_external_semaphore_fd",
    "rt_cuda_wait_external_semaphore",
    "rt_cuda_signal_external_semaphore",
    "rt_cuda_destroy_external_semaphore",
    "rt_cuda_f64_binary_op",
    "rt_cuda_f64_minmax",
    "rt_cuda_f64_scalar_div",
    "rt_cuda_f64_slice_1d",
    "rt_cuda_f64_slice_2d",
    "rt_cuda_f64_sum",
    "rt_cuda_f64_sum_axis",
    "rt_cuda_get_error_string",
    "rt_cuda_memcpy_dtod",
    "rt_cuda_memcpy_htod",
    "rt_cuda_module_get_function",
    "rt_cuda_module_load",
    "rt_current_task_id",
    "rt_db_accel_bitmap_and_words",
    "rt_db_accel_bitmap_or_words",
    "rt_debug_add_breakpoint",
    "rt_debug_continue",
    "rt_debug_current_file",
    "rt_debug_current_line",
    "rt_debug_is_active",
    "rt_debug_list_breakpoints",
    "rt_debug_locals",
    "rt_debug_pause",
    "rt_debug_remove_all_breakpoints",
    "rt_debug_remove_breakpoint",
    "rt_debug_set_active",
    "rt_debug_set_step_mode",
    "rt_debug_stack_depth",
    "rt_debug_stack_trace",
    "rt_diagram_arch_entity_count",
    "rt_diagram_clear",
    "rt_diagram_clear_context",
    "rt_diagram_disable",
    "rt_diagram_enable",
    "rt_diagram_event_count",
    "rt_diagram_free_string",
    "rt_diagram_generate_arch",
    "rt_diagram_generate_class",
    "rt_diagram_generate_sequence",
    "rt_diagram_is_architectural",
    "rt_diagram_is_enabled",
    "rt_diagram_mark_architectural",
    "rt_diagram_set_context",
    "rt_diagram_trace_call",
    "rt_diagram_trace_method",
    "rt_diagram_trace_method_with_args",
    "rt_diagram_trace_return",
    "rt_dict_free",
    "rt_dict_remove",
    "rt_executor_current_task_id",
    "rt_executor_get_mode",
    "rt_executor_is_manual",
    "rt_executor_pending_count",
    "rt_executor_poll",
    "rt_executor_poll_all",
    "rt_executor_set_mode",
    "rt_executor_set_workers",
    "rt_executor_shutdown",
    "rt_executor_start",
    "rt_fault_set_execution_limit",
    "rt_fault_set_max_recursion_depth",
    "rt_fault_set_stack_overflow_detection",
    "rt_fault_set_timeout",
    "rt_fiber_current_task_id",
    "rt_fiber_enter_task_id",
    "rt_fiber_exit_task_id",
    "rt_file_exists_str",
    "rt_file_hash",
    "rt_file_madvise",
    "rt_file_mmap",
    "rt_file_msync",
    "rt_file_munmap",
    "rt_future_all",
    "rt_future_free",
    "rt_future_get_result",
    "rt_future_is_ready",
    "rt_future_race",
    "rt_future_reject",
    "rt_future_resolve",
    "rt_generator_free",
    "rt_get_argc",
    "rt_gpu_atomic_add_i64",
    "rt_gpu_atomic_add_u32",
    "rt_gpu_atomic_and_i64",
    "rt_gpu_atomic_and_u32",
    "rt_gpu_atomic_cmpxchg_i64",
    "rt_gpu_atomic_cmpxchg_u32",
    "rt_gpu_atomic_max_i64",
    "rt_gpu_atomic_max_u32",
    "rt_gpu_atomic_min_i64",
    "rt_gpu_atomic_min_u32",
    "rt_gpu_atomic_or_i64",
    "rt_gpu_atomic_or_u32",
    "rt_gpu_atomic_sub_i64",
    "rt_gpu_atomic_sub_u32",
    "rt_gpu_atomic_xchg_i64",
    "rt_gpu_atomic_xchg_u32",
    "rt_gpu_atomic_xor_i64",
    "rt_gpu_atomic_xor_u32",
    "rt_gpu_backend_available",
    "rt_gpu_backend_get",
    "rt_gpu_backend_is_available",
    "rt_gpu_backend_name",
    "rt_gpu_backend_set",
    "rt_gpu_barrier",
    "rt_gpu_global_id",
    "rt_gpu_global_size",
    "rt_gpu_group_id",
    "rt_gpu_launch",
    "rt_gpu_launch_1d",
    "rt_gpu_local_id",
    "rt_gpu_local_size",
    "rt_gpu_mem_fence",
    "rt_gpu_num_groups",
    "rt_gpu_shared_alloc",
    "rt_gpu_shared_reset",
    "rt_host_gpu_lane_event",
    "rt_host_gpu_lane_reset",
    "rt_host_gpu_lane_event_count",
    "rt_host_gpu_lane_begin_count",
    "rt_host_gpu_lane_end_count",
    "rt_host_gpu_lane_last_lane",
    "rt_host_gpu_lane_last_phase",
    "rt_host_gpu_queue_reset",
    "rt_host_gpu_queue_emit",
    "rt_host_gpu_queue_emit_payload",
    "rt_host_gpu_queue_drain",
    "rt_host_gpu_queue_submit",
    "rt_host_gpu_queue_complete",
    "rt_host_gpu_queue_packet_count",
    "rt_host_gpu_queue_submitted_count",
    "rt_host_gpu_queue_completed_count",
    "rt_host_gpu_queue_in_flight_count",
    "rt_host_gpu_queue_last_status",
    "rt_host_gpu_queue_last_backend_handle",
    "rt_host_gpu_queue_last_device_time_us",
    "rt_host_gpu_queue_emit_payload_text",
    "rt_host_gpu_queue_last_payload_size",
    "rt_host_gpu_queue_last_payload_hash",
    "rt_host_gpu_queue_last_payload_text",
    "rt_handle_free",
    "rt_handle_get",
    "rt_handle_is_valid",
    "rt_handle_new",
    "rt_handle_set",
    "rt_is_contract_violation",
    "rt_is_none",
    "rt_is_none_variant",
    "rt_is_some",
    "rt_is_present",
    "rt_log_clear_scope_levels",
    "SCOPE_LEVELS_dot_has",
    // Array predicate/closure helpers. Codegen emits these names; without a
    // manifest entry the JIT import never resolves and the WHOLE module silently
    // falls back to the interpreter (correct but ~1000x slower).
    "rt_array_all",
    "rt_array_any",
    "rt_array_filter",
    "rt_array_find",
    // Receiver-polymorphic map (array or Option). See rt_map.
    "rt_map",
    "rt_array_map",
    "rt_array_each",
    "rt_array_reduce",
    "rt_log_debug",
    "rt_log_emit",
    "rt_log_emit_rv",
    "rt_log_error",
    "rt_log_fatal",
    "rt_log_get_global_level",
    "rt_log_get_scope_level",
    "rt_log_info",
    "rt_log_is_enabled",
    "rt_log_level_name",
    "rt_log_set_global_level",
    "rt_log_set_scope_level",
    "rt_log_trace",
    "rt_log_verbose",
    "rt_log_warn",
    "rt_metal_begin_render_pass",
    "rt_metal_create_render_pipeline",
    "rt_metal_create_sampler",
    "rt_metal_create_swapchain",
    "rt_metal_create_texture",
    "rt_metal_destroy_render_pipeline",
    "rt_metal_destroy_sampler",
    "rt_metal_destroy_swapchain",
    "rt_metal_draw_indexed",
    "rt_metal_draw_primitives",
    "rt_metal_end_render_pass",
    "rt_metal_free_texture",
    "rt_metal_present",
    "rt_metal_set_scissor",
    "rt_metal_set_viewport",
    "rt_mutex_free",
    "rt_mutex_id",
    "rt_mutex_lock",
    "rt_mutex_new",
    "rt_mutex_try_lock",
    "rt_mutex_unlock",
    "rt_net_free_addr_string",
    "rt_object_class_id",
    "rt_object_field_count",
    "rt_object_free",
    "rt_once_call",
    "rt_once_free",
    "rt_once_is_completed",
    "rt_once_new",
    "rt_option_map",
    "rt_box_flat_bool_option_for_any",
    "rt_box_flat_f64_option_for_any",
    "rt_box_flat_i64_option_for_any",
    "rt_box_tagged_option_for_any",
    "rt_float_option_release_word",
    "rt_option_float_bits",
    "rt_option_float_pack",
    "rt_option_float_tag",
    "rt_option_float_tagged",
    "rt_package_chmod",
    "rt_package_copy_file",
    "rt_package_create_symlink",
    "rt_package_create_tarball",
    "rt_package_exists",
    "rt_package_extract_tarball",
    "rt_package_file_size",
    "rt_package_is_dir",
    "rt_package_mkdir_all",
    "rt_package_remove_dir_all",
    "rt_package_sha256",
    "rt_par_atomic_add_i64",
    "rt_par_atomic_cmpxchg_i64",
    "rt_par_atomic_max_i64",
    "rt_par_atomic_min_i64",
    "rt_par_atomic_sub_i64",
    "rt_par_atomic_xchg_i64",
    "rt_par_barrier",
    "rt_par_global_id",
    "rt_par_global_size",
    "rt_par_group_id",
    "rt_par_launch",
    "rt_par_launch_1d",
    "rt_par_local_id",
    "rt_par_local_size",
    "rt_par_mem_fence",
    "rt_par_num_groups",
    "rt_par_shared_alloc",
    "rt_par_shared_reset",
    "rt_pool_acquire",
    "rt_pool_available",
    "rt_pool_capacity",
    "rt_pool_free",
    "rt_pool_new",
    "rt_pool_release",
    "rt_process_run_timeout",
    "rt_process_run_bounded",
    "rt_process_run_bounded_bytes",
    "rt_process_run_owned_bounded_value",
    "rt_process_run_owned_observed_bounded_value",
    "rt_process_run_owned_contained_bounded_v2_value",
    "rt_process_owned_v2_set_pending_limits",
    "rt_process_owned_v2_last_receipt_value",
    "rt_process_run_with_limits",
    "rt_profiler_is_active",
    "rt_profiler_record_call",
    "rt_profiler_record_return",
    "rt_ps_torch_tensor_from_bits_1d",
    "rt_read_file_str",
    "rt_read_stdin_line",
    "rt_stdin_read_line",
    "rt_resource_registry_clear",
    "rt_resource_registry_close_all",
    "rt_resource_registry_count",
    "rt_resource_registry_free_string",
    "rt_resource_registry_has_leaks",
    "rt_resource_registry_leak_report",
    "rt_resource_registry_register",
    "rt_resource_registry_unregister",
    "rt_rsa_pss_sha256_verify",
    "rt_rsa_pss_sha256_verify_checked",
    "rt_rsa_pss_sha384_verify",
    "rt_rsa_pss_sha384_verify_checked",
    "rt_rsa_pss_sha512_verify",
    "rt_rsa_pss_sha512_verify_checked",
    "rt_rwlock_free",
    "rt_rwlock_new",
    "rt_rwlock_read",
    "rt_rwlock_set",
    "rt_rwlock_try_read",
    "rt_rwlock_try_write",
    "rt_rwlock_unlock_read",
    "rt_rwlock_unlock_write",
    "rt_rwlock_write",
    "rt_screenshot_capture_after_terminal",
    "rt_screenshot_capture_before_terminal",
    "rt_screenshot_capture_count",
    "rt_screenshot_clear_captures",
    "rt_screenshot_clear_context",
    "rt_screenshot_disable",
    "rt_screenshot_enable",
    "rt_screenshot_exists",
    "rt_screenshot_free_string",
    "rt_screenshot_get_output_dir",
    "rt_screenshot_get_path",
    "rt_screenshot_is_enabled",
    "rt_screenshot_is_refresh",
    "rt_screenshot_set_context",
    "rt_screenshot_set_output_dir",
    "rt_screenshot_set_refresh",
    "rt_sdn_check",
    "rt_sdn_fmt",
    "rt_sdn_from_json",
    "rt_sdn_get",
    "rt_sdn_set",
    "rt_sdn_to_json",
    "rt_sdn_version",
    "rt_security_last_sandbox_backend_id",
    "rt_security_last_sandbox_capability_allowed",
    "rt_security_last_sandbox_capability_handles",
    "rt_security_sandbox_capability_allowed",
    "rt_security_sandbox_capability_denials",
    "rt_semaphore_acquire",
    "rt_semaphore_acquire_timeout",
    "rt_semaphore_count",
    "rt_semaphore_free",
    "rt_semaphore_new",
    "rt_semaphore_release",
    "rt_semaphore_try_acquire",
    "rt_serial_close",
    "rt_serial_flush",
    "rt_serial_open",
    "rt_serial_read",
    "rt_serial_relay",
    "rt_serial_set_timeout",
    "rt_serial_write",
    "rt_set_args",
    "rt_settlement_main",
    "rt_sffi_call_method",
    "rt_sffi_clear_registry",
    "rt_sffi_clone",
    "rt_sffi_drop",
    "rt_sffi_has_method",
    "rt_sffi_is_type",
    "rt_sffi_new",
    "rt_sffi_object_call_method",
    "rt_sffi_object_free",
    "rt_sffi_object_handle",
    "rt_sffi_object_has_method",
    "rt_sffi_object_is_ffi",
    "rt_sffi_object_new",
    "rt_sffi_object_type_id",
    "rt_sffi_object_type_name",
    "rt_sffi_object_vtable",
    "rt_sffi_type_id",
    "rt_sffi_type_name",
    "rt_sffi_type_register",
    "rt_shared_clone",
    "rt_shared_downgrade",
    "rt_shared_get",
    "rt_shared_needs_trace",
    "rt_shared_new",
    "rt_shared_ref_count",
    "rt_shared_release",
    "rt_simd_add_i32x4",
    "rt_simd_add_i32x8",
    "rt_simd_aes_round_last_u8x16_lanes",
    "rt_simd_aes_round_u8x16_lanes",
    "rt_simd_clmul_hi_u64",
    "rt_simd_clmul_lo_u64",
    "rt_simd_mul_i32x4",
    "rt_simd_mul_i32x8",
    "rt_simd_sub_i32x4",
    "rt_simd_sub_i32x8",
    "rt_simd_xor_u64x2",
    "rt_simd_xor_u8x16",
    "rt_spin_loop_hint",
    "rt_string_byte_at",
    "rt_string_char_code_at",
    "rt_string_to_float",
    "rt_test_db_cleanup_stale_runs",
    "rt_test_db_enable_validation",
    "rt_test_db_validate",
    "rt_test_run_is_stale",
    "rt_text_find",
    "rt_thread_local_free",
    "rt_thread_local_get",
    "rt_thread_local_get_i64",
    "rt_thread_local_new",
    "rt_thread_local_set",
    "rt_thread_local_set_i64",
    "rt_tls13_aes128_gcm_decrypt",
    "rt_ssh_aes256_gcm_decrypt_packet_v2",
    "rt_tls13_aes256_gcm_decrypt",
    "rt_tls13_aes256_gcm_encrypt",
    "rt_tls_clear",
    "rt_tls_free",
    "rt_tls_get",
    "rt_tls_get_cipher_suite",
    "rt_tls_get_negotiated_alpn",
    "rt_tls_is_handshake_complete",
    "rt_tls_new",
    "rt_tls_remove",
    "rt_tls_engine_config_client",
    "rt_tls_engine_config_free",
    "rt_tls_engine_config_server",
    "rt_tls_engine_feed",
    "rt_tls_engine_finish",
    "rt_tls_engine_free",
    "rt_tls_engine_name",
    "rt_tls_engine_new",
    "rt_tls_engine_number",
    "rt_tls_engine_read",
    "rt_tls_engine_take",
    "rt_tls_engine_write",
    "rt_tls_server_accept",
    "rt_tls_server_close_connection",
    "rt_tls_server_create",
    "rt_tls_server_create_from_der",
    "rt_tls_server_create_on",
    "rt_tls_server_read_checked",
    "rt_tls_server_shutdown",
    "rt_tls_server_upgrade_tcp",
    "rt_tls_server_write",
    "rt_tls_server_write_bytes",
    "rt_tls_set",
    "rt_tuple_free",
    "rt_typed_bytes_u8_data_at",
    "rt_typed_words_u32_data_at",
    "rt_typed_words_u32_push_known_at",
    "rt_typed_words_u32_push_known_data_at",
    "rt_typed_words_u32_store_known_data_at",
    "rt_typed_words_u32_unchecked",
    "rt_typed_f64_at",
    "rt_typed_f64_push",
    "rt_typed_f64_set",
    "rt_float_array_extend",
    "rt_float_array_numeric_input",
    "rt_typed_f64_store_type_trap",
    "rt_typed_words_i64_at",
    "rt_typed_words_i64_push",
    "rt_typed_words_i64_set",
    "rt_typed_words_u64_at",
    "rt_typed_words_u64_data_at",
    "rt_typed_words_u64_data_at_checked",
    "rt_typed_words_u64_push",
    "rt_typed_words_u64_push_known_at",
    "rt_typed_words_u64_push_known_data_at",
    "rt_typed_words_u64_raw_data_at",
    "rt_typed_words_u64_set",
    "rt_typed_words_u64_store_known_data_at",
    "rt_typed_words_u64_unchecked",
    "rt_unique_free",
    "rt_unique_get",
    "rt_unique_needs_trace",
    "rt_unique_new",
    "rt_unique_set",
    "rt_unix_socket_accept",
    "rt_unix_socket_close",
    "rt_unix_socket_connect",
    "rt_unix_socket_free_buf",
    "rt_unix_socket_listen",
    "rt_unix_socket_recv",
    "rt_unix_socket_send",
    "rt_unwrap_or_self",
    "rt_unwrap_or_trap",
    "rt_unwrap_or_trap_tagged",
    "rt_expect_or_trap",
    "rt_unwrap_or_value",
    "rt_unwrap_or_else",
    // 2026-08-11: these three are EMITTED by codegen (instr/mod.rs UnboxInt,
    // the native struct-receiver guard, and dict insert) and DEFINED in the
    // runtime, but were never listed here. `runtime/build.rs` generates
    // RUNTIME_SYMBOL_ENTRIES purely from this list, so an unlisted symbol is
    // never registered with the JIT -> unresolved external symbol at run
    // time and a silent fallback to the interpreter. Listing is the whole
    // registration mechanism; do not emit a call to a symbol absent here.
    "rt_dict_insert",
    "rt_struct_receiver_valid",
    "rt_value_unbox_int",
    "rt_value_format_string",
    "rt_vec_abs",
    "rt_vec_all",
    "rt_vec_any",
    "rt_vec_blend",
    "rt_vec_ceil",
    "rt_vec_clamp",
    "rt_vec_extract",
    "rt_vec_floor",
    "rt_vec_fma",
    "rt_vec_gather",
    "rt_vec_load",
    "rt_vec_masked_load",
    "rt_vec_masked_store",
    "rt_vec_max",
    "rt_vec_max_vec",
    "rt_vec_min",
    "rt_vec_min_vec",
    "rt_vec_product",
    "rt_vec_recip",
    "rt_vec_round",
    "rt_vec_scatter",
    "rt_vec_select",
    "rt_vec_shuffle",
    "rt_vec_sqrt",
    "rt_vec_store",
    "rt_vec_sum",
    "rt_vec_with",
    "rt_vulkan_acquire_next_image",
    "rt_vulkan_accepted_compute_submit_count",
    "rt_vulkan_async_session_acquire",
    "rt_vulkan_async_session_supported",
    "rt_vulkan_async_session_create_with_wait",
    "rt_vulkan_async_session_recover",
    "rt_vulkan_async_session_abandon_device",
    "rt_vulkan_async_session_snapshot",
    "rt_vulkan_async_session_snapshot_word",
    "rt_vulkan_async_session_cancel",
    "rt_vulkan_async_session_capacity",
    "rt_vulkan_async_session_close",
    "rt_vulkan_async_session_command",
    "rt_vulkan_async_session_create",
    "rt_vulkan_async_session_in_flight",
    "rt_vulkan_async_session_poll",
    "rt_vulkan_async_session_published_sequence",
    "rt_vulkan_async_session_receipt",
    "rt_vulkan_async_session_retire",
    "rt_vulkan_async_session_submit",
    "rt_vulkan_alloc_buffer",
    "rt_vulkan_alloc_external_buffer",
    "rt_vulkan_export_buffer_fd",
    "rt_vulkan_begin_compute",
    "rt_vulkan_begin_render_pass_gfx",
    "rt_vulkan_bind_buffer",
    "rt_vulkan_bind_descriptors",
    "rt_vulkan_bind_graphics_pipeline",
    "rt_vulkan_bind_index_buffer",
    "rt_vulkan_bind_pipeline",
    "rt_vulkan_bind_texture",
    "rt_vulkan_bind_vertex_buffer",
    "rt_vulkan_compile_glsl",
    "rt_vulkan_compile_spirv",
    "rt_vulkan_compile_spirv_raw",
    "rt_vulkan_compile_spirv_array",
    "rt_vulkan_copy_buffer",
    "rt_vulkan_copy_from_buffer",
    "rt_vulkan_copy_from_buffer_raw",
    "rt_vulkan_copy_from_buffer_array",
    "rt_vulkan_copy_from_buffer_regions_raw",
    "rt_vulkan_copy_from_buffer_regions",
    "rt_vulkan_copy_from_buffer_strided_raw",
    "rt_vulkan_copy_from_buffer_strided",
    "rt_vulkan_present_buffer_regions_raw",
    "rt_vulkan_present_buffer_regions",
    "rt_vulkan_last_present_copy_bytes",
    "rt_vulkan_last_present_copy_rects",
    "rt_vulkan_copy_to_buffer",
    "rt_vulkan_copy_to_buffer_u32",
    "rt_vulkan_copy_to_buffer_u32_array",
    "rt_vulkan_copy_to_buffer_raw",
    "rt_vulkan_copy_to_buffer_array",
    "rt_vulkan_copy_u32_slots",
    "rt_vulkan_cmd_compute_barrier",
    "rt_vulkan_create_compute_pipeline",
    "rt_vulkan_create_compute_pipeline_raw",
    "rt_vulkan_create_descriptor_set",
    "rt_vulkan_create_external_semaphore",
    "rt_vulkan_create_fence",
    "rt_vulkan_create_framebuffer",
    "rt_vulkan_create_graphics_pipeline",
    "rt_vulkan_create_image",
    "rt_vulkan_create_render_pass",
    "rt_vulkan_create_sampler",
    "rt_vulkan_create_swapchain",
    "rt_vulkan_destroy_descriptor_set",
    "rt_vulkan_discard_command",
    "rt_vulkan_destroy_fence",
    "rt_vulkan_destroy_framebuffer",
    "rt_vulkan_destroy_graphics_pipeline",
    "rt_vulkan_destroy_image",
    "rt_vulkan_destroy_pipeline",
    "rt_vulkan_destroy_render_pass",
    "rt_vulkan_destroy_sampler",
    "rt_vulkan_destroy_semaphore",
    "rt_vulkan_destroy_shader",
    "rt_vulkan_destroy_swapchain",
    "rt_vulkan_device_count",
    "rt_vulkan_dependency_quarantine_lock",
    "rt_vulkan_dependency_quarantine_unlock",
    "rt_vulkan_device_driver_identity",
    "rt_vulkan_device_memory",
    "rt_vulkan_device_name",
    "rt_vulkan_device_type",
    "rt_vulkan_device_uuid_identity",
    "rt_vulkan_dispatch",
    "rt_vulkan_dispatch_nobarrier",
    "rt_vulkan_draw",
    "rt_vulkan_draw_indexed",
    "rt_vulkan_end_compute",
    "rt_vulkan_end_render_pass_gfx",
    "rt_vulkan_export_semaphore_fd",
    "rt_vulkan_fence_submission_supported",
    "rt_vulkan_free_buffer",
    "rt_vulkan_get_device",
    "rt_vulkan_get_last_error",
    "rt_vulkan_init",
    "rt_vulkan_init_external_window_present",
    "rt_vulkan_init_headless_present",
    "rt_vulkan_init_window_present",
    "rt_vulkan_is_available",
    "rt_vulkan_map_memory",
    "rt_vulkan_present",
    "rt_vulkan_present_buffer",
    "rt_vulkan_provider_device_count",
    "rt_vulkan_provider_is_available",
    "rt_vulkan_push_constants",
    "rt_vulkan_push_constants_raw",
    "rt_vulkan_push_constants_array",
    "rt_vulkan_read_buffer_bytes",
    "rt_vulkan_readback_u32_checksum",
    "rt_vulkan_reset_fence",
    "rt_vulkan_selected_device_driver_identity",
    "rt_vulkan_selected_device_driver_identity_hash",
    "rt_vulkan_selected_device_type",
    "rt_vulkan_select_device",
    "rt_vulkan_set_scissor",
    "rt_vulkan_set_viewport",
    "rt_vulkan_shutdown",
    "rt_vulkan_submit_and_wait",
    "rt_vulkan_submit_and_wait_fence",
    "rt_vulkan_submit_no_wait",
    "rt_vulkan_submit_with_semaphores",
    "rt_vulkan_supports_external_interop",
    "rt_vulkan_unmap_memory",
    "rt_vulkan_wait_fence",
    "rt_vulkan_wait_idle",
    "rt_weak_free",
    "rt_weak_is_valid",
    "rt_weak_new",
    "rt_weak_upgrade",
    "rt_ws_mask_bytes",
    // Codegen-reachable, unconditionally exported runtime projection. Keep
    // this block lexicographically ordered so manifest updates are stable.
    "rt_array_free_deep",
    "rt_array_free_deep_numbers",
    "rt_array_remove",
    "rt_atomic_flag_load",
    "rt_collection_remove",
    "rt_cuda_memset_d32",
    "rt_file_exists_probe_begin",
    "rt_file_exists_probe_end",
    "rt_find",
    "rt_io_file_delete",
    "rt_io_file_exists",
    "rt_io_file_open",
    "rt_io_file_open_append",
    "rt_io_file_open_read",
    "rt_io_file_open_write",
    "rt_io_file_close_value",
    "rt_mem_snapshot_close",
    "rt_mem_snapshot_open",
    "rt_mem_snapshot_record",
    "rt_mem_trace_append_array",
    "rt_mem_trace_append_bytes",
    "rt_string_parse_int",
    "rt_value_as_bool",
    "rt_value_is_bool",
    "rt_value_is_int",
    "rt_value_is_nil",
    "rt_value_is_array",
    // ---- Codegen aliases (resolved via #[export_name] wrappers in runtime/src) ----
    // The compiler emits these Simple-facing names; the AOT loader rewrites them, but the
    // Cranelift JIT registers symbols by exact name, so each is exported as a real symbol
    // forwarding to its canonical target (see runtime/src/value/sffi/{file_io,io_print}).
    // Auto-registered: emitted by src/compiler backends, defined in src/runtime (JIT NULL-jump fix 2026-07-24).
    "rt_dict_contains",
    "rt_dir_exists",
    "rt_dir_is_real_no_follow",
    "rt_interp_cstr",
    "rt_mkdir_p",
    "rt_path_parent",
    "rt_string_new_literal",
    "rt_value_as_float",
    "rt_value_is_float",
    // Auto-registered batch 2: lib/app extern fns + dynamic rt_opt_* (JIT NULL-jump fix 2026-07-24).
    "rt_array_push_i64_raw",
    "rt_cuda_launch_kernel_name",
    "rt_cuda_launch_kernel_name_array",
    "rt_cuda_module_load_data_bytes",
    "rt_cuda_module_load_data_array",
    "rt_cuda_memcpy_htod_array",
    "rt_font_load_array",
    "rt_file_write_bytes_array",
    "rt_metal_load_library_array",
    "rt_metal_buffer_upload_raw",
    "rt_metal_buffer_download_raw",
    "rt_metal_set_bytes_raw",
    "rt_metal_compile_shader_raw",
    "rt_metal_load_library_raw",
    "rt_metal_create_compute_pipeline_raw",
    // SimpleOS syscall adapters consume owning RuntimeValues.  Byte backing is
    // projected only inside the target runtime provider; these names must not
    // be replaced with a raw array-data pointer escape.
    "rt_simpleos_file_open_bytes",
    "rt_simpleos_file_read_bytes",
    "rt_simpleos_file_write_bytes",
    "rt_simpleos_file_rename_bytes",
    "rt_simpleos_socket_bind_bytes",
    "rt_simpleos_socket_connect_bytes",
    "rt_simpleos_socket_send_bytes",
    "rt_simpleos_socket_recv_bytes",
    "spl_wffi_call_i64_into_bytes",
    "spl_wffi_call_i32_i64_u32_u32_f64_bits",
    "spl_wffi_call_i64_with_bytes",
    "spl_wffi_call_i64_with_bytes_checked",
    // Authenticated GPU registry (native-all C owner; no eager provider load).
    "rt_gpu_provider_loaded",
    "rt_gpu_provider_abi_version",
    "rt_gpu_provider_backend_bits",
    "rt_gpu_provider_capability_bits",
    "rt_gpu_provider_identity",
    "rt_gpu_provider_generation",
    "rt_cuda_provider_mapping_retain_v1",
    "rt_cuda_provider_mapping_release_v1",
    "rt_cuda_provider_mapping_selected_identity_v1",
    "rt_cuda_provider_context_scope_enter_v1",
    "rt_cuda_provider_context_scope_leave_v1",
    "rt_cuda_provider_context_create_detached_v1",
    "rt_cuda_provider_context_destroy_detached_v1",
    "rt_gpu_provider_artifact_digest_word",
    "rt_gpu_provider_path",
    "rt_gpu_provider_unload",
    "rt_gpu_provider_session_open",
    "rt_gpu_provider_session_close",
    "rt_gpu_provider_resource_alloc",
    "rt_gpu_provider_resource_release",
    "rt_gpu_provider_submit_raw",
    "rt_gpu_provider_wait_raw",
    "rt_gpu_provider_readback_raw",
    "rt_gpu_provider_device_identity_raw",
    "rt_gpu_provider_completion_release",
    "rt_gpu_provider_quarantine_drain",
    "rt_gpu_provider_session_authority_word",
    "rt_gpu_provider_resource_authority_word",
    "rt_gpu_provider_completion_authority_word",
    "rt_gpu_provider_device_image_authority_word",
    "spl_dlopen_checked",
    "spl_dlsym_checked",
    "spl_dlsym_process_checked",
    "spl_dynlib_snapshot_linux",
    "spl_wffi_call_i64_checked",
    "spl_wffi_try_call_i64_out",
    "spl_wffi_call_bool0_checked",
    "spl_wffi_call_bool1_checked",
    "spl_wffi_call_f64_checked",
    "spl_fonts_call_init_blob",
    "spl_fonts_call_init_path",
    "spl_fonts_call_layout_text",
    "spl_ordered_key_cmp",
    "spl_erased_key_hash",
    "spl_collection_capture_begin",
    "spl_collection_capture_note_size",
    "spl_collection_capture_note_lookup",
    "spl_collection_capture_note_materialization",
    "spl_collection_capture_note_hash_probe",
    "spl_collection_capture_note_filter",
    "spl_collection_capture_note_loop",
    "spl_collection_capture_finish",
    "spl_collection_capture_abort",
    "rt_dict_get_i64_raw",
    "rt_dict_set_i64_raw",
    "rt_exec",
    "rt_opt_bool_to_string",
    "rt_opt_f64_to_string",
    "rt_opt_i64_to_string",
    "rt_i64_to_hex",
    "rt_opt_value_to_string",
    "rt_opt_f64_value_to_string",
    "rt_file_delete", // -> rt_file_remove
    "rt_neighbor_load",
    "rt_print",   // -> rt_print_value
    "rt_println", // -> rt_println_value
    "rt_sleep_ms",
    "rt_sleep_nanos",
    "rt_str_hash",
    "rt_value_as_int",
    "rt_value_as_int_wide",
    "rt_value_as_u64",
    // Vulkan graphics entry points defined unconditionally in the
    // vulkan_graphics_runtime_* modules: a real implementation under the vulkan
    // feature and a stub under its negation, so they are always linkable. Their
    // siblings are already registered here.
    "rt_vulkan_begin_graphics",
    "rt_vulkan_bind_font_texture",
    "rt_vulkan_copy_from_image",
    "rt_vulkan_copy_to_image",
    "rt_vulkan_create_font_graphics_pipeline",
    "rt_vulkan_create_font_sampler",
    "rt_vulkan_create_font_world_graphics_pipeline",
    "rt_vulkan_create_offscreen_render_pass",
    "rt_vulkan_discard_graphics_command",
    "rt_vulkan_end_graphics",
    "rt_vulkan_selected_device_index",
    "rt_vulkan_selected_device_name",
    "rt_vulkan_selected_device_identity_v1",
    "rt_vulkan_selected_device_core_api_versions_v1",
    "rt_vulkan_selected_device_compute_queue_v1",
    "rt_vulkan_selected_device_compute_limits_v1",
    "rt_vulkan_selected_device_resource_bounds_v1",
    "rt_vulkan_async_session_static_origin_v1",
    "rt_vulkan_selected_device_fp32_controls_v1",
    "rt_vulkan_submit_graphics_and_wait_fence",
    "rt_write_file",
    // Native socket / HTTP externs. These use the no_mangle C ABI in
    // `simple_runtime` (`value/net_tcp.rs`, `value/net_udp.rs`) and are already
    // classified `Sys` by `symbol_tier_of` above and stubbed by the native
    // linker (`compiler/src/linker/native_binary/stubs.rs`) — but they were
    // absent from THIS manifest until 2026-08-17, and this manifest is the only
    // thing `register_runtime_symbols_from_provider`
    // (`compiler/src/codegen/jit.rs:387`) iterates. A symbol missing here is
    // never handed to `JITBuilder::symbol`, so any module declaring one failed
    // Cranelift JIT compilation with an unresolved external symbol and the WHOLE
    // module was silently demoted to the tree-walk interpreter. That made every
    // `SIMPLE_EXECUTION_MODE=jit` networking claim false and unfalsifiable.
    // See doc/08_tracking/bug/jit_cannot_resolve_native_socket_externs_2026-08-09.md
    "native_http_send",
    "rt_http_request_v2",
    "native_tcp_accept",
    "native_tcp_bind",
    "native_tcp_close",
    "native_tcp_connect",
    "native_tcp_connect_timeout",
    "native_tcp_flush",
    "native_tcp_get_nodelay",
    "native_tcp_peek",
    "native_tcp_read",
    "native_tcp_set_backlog",
    "native_tcp_set_keepalive",
    "native_tcp_set_nodelay",
    "native_tcp_set_read_timeout",
    "native_tcp_set_write_timeout",
    "native_tcp_shutdown",
    "native_tcp_write",
    "native_udp_bind",
    "native_udp_close",
    "native_udp_connect",
    "native_udp_get_broadcast",
    "native_udp_get_ttl",
    "native_udp_join_multicast_v4",
    "native_udp_join_multicast_v6",
    "native_udp_leave_multicast_v4",
    "native_udp_leave_multicast_v6",
    "native_udp_peek",
    "native_udp_peek_from",
    "native_udp_peer_addr",
    "native_udp_recv",
    "native_udp_recv_from",
    "native_udp_send",
    "native_udp_send_to",
    "native_udp_set_broadcast",
    "native_udp_set_multicast_loop",
    "native_udp_set_multicast_ttl",
    "native_udp_set_read_timeout",
    "native_udp_set_ttl",
    "native_udp_set_write_timeout",
    "rt_io_udp_bind",
    "rt_io_udp_close",
    "rt_io_udp_connect",
    "rt_io_udp_local_addr",
    "rt_io_udp_join_multicast",
    "rt_io_udp_leave_multicast",
    "rt_io_udp_recv",
    "rt_io_udp_recv_from",
    "rt_io_udp_send",
    "rt_io_udp_send_to",
    "rt_io_udp_set_broadcast",
    "rt_io_udp_set_multicast_loop",
    "rt_io_udp_set_nonblocking",
    "rt_io_udp_set_read_timeout",
    // Caret JIT extern wave 1 (jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13):
    // Rust-runtime `#[no_mangle] extern "C"` exports that were never in this manifest, so
    // `run_file_jit` spliced every call through the interpreter bridge. Each has an exact
    // `RuntimeFuncSpec` in codegen/runtime_sffi.rs checked against its Rust definition.
    "rt_arm_array_get_byte_u32",
    "rt_arm_array_len_u32",
    "rt_debug_exit_success",
    "rt_perf_dump_sdn",
    "rt_fd_stat_snapshot_v1",
    "rt_file_atomic_write",
    "rt_file_atomic_write_mode",
    "rt_file_atomic_write_bytes_array",
    "rt_file_atomic_write_last_error",
    "rt_file_mode",
    "rt_file_modified",
    "rt_file_modified_time",
    "rt_heap_array_capacity_bytes",
    "rt_heap_aux_live_bytes",
    "rt_mem_attr_enabled",
    "rt_io_file_meta_created",
    "rt_io_file_meta_flags",
    "rt_io_file_meta_modified",
    "rt_io_file_set_permissions",
    "rt_io_file_write",
    "rt_io_file_write_all",
    "rt_par_atomic_i64_is_lock_free",
    "rt_par_atomic_load_i64",
    "rt_path_extension",
    "rt_path_filename",
    "rt_print_err",
    "rt_process_hwm_kib",
    "rt_process_last_child_cpu_ms",
    "rt_process_last_child_peak_rss_kib",
    "rt_process_last_child_peak_commit_kib",
    "rt_process_rss_kib",
    "rt_process_run_tuple",
    "rt_process_run_bounded_tuple",
    "rt_process_run_bounded_observed_tuple_v1",
    "rt_process_run_bounded_environment_tuple_v1",
    "rt_process_run_bounded_admitted_tuple_v1",
    "rt_process_run_with_limits_tuple",
    "rt_process_spawn_async_environment_v1",
    "rt_process_spawn_async_env_v1",
    "rt_pty_close",
    "rt_pty_exit_code_v1",
    "rt_pty_hangup",
    "rt_pty_is_running",
    "rt_pty_read",
    "rt_pty_resize",
    "rt_pty_write",
    "rt_pty_write_bytes_v1",
    "rt_random_randint",
    "rt_random_uniform",
    "rt_shell_exec",
    "rt_stdin_read",
    "rt_stdin_read_all",
    "rt_string_from_byte_array",
    "rt_string_to_byte_array",
    "rt_term_flush",
    "rt_term_write",
    "rt_text_validate_utf8",
    "rt_transient_array_scope_identity_v1",
    "rt_allocation_owner_identity_v1",
    "rt_transient_array_scope_state_v1",
    "spl_dlclose",
    "spl_dlopen",
    "spl_dlsym",
    "spl_wffi_call_i64",
    // Caret JIT extern wave 2: scalar-ABI C exports of TUs linked into the seed archive.
    "rt_alloc_probe_count_v1",
    "rt_alloc_probe_coverage_v1",
    "rt_alloc_probe_reset_v1",
    "rt_mem_guard_stats",
    "rt_mem_harden_check_native",
    "rt_time_now_seconds",
    "rt_time_now_seconds_f64",
    "rt_linux_group_cancel_v1",
    "rt_linux_group_parent_release_v1",
    "rt_linux_group_stream_release_inherited_v2",
    "rt_linux_group_collected_stream_v2",
    "rt_linux_group_parent_acquire_profiled_at_v3",
    "rt_linux_group_start_stream_profiled_v3",
    "rt_linux_group_start_stream_v2",
    "rt_linux_group_stream_collect_no_child_v2",
    "rt_linux_group_stream_no_child_scope_v2",
    "rt_linux_group_stream_recover_lease_v2",
    "rt_linux_group_stream_verify_broker_profiled_v3",
    "rt_fork_parent_user_cpu_micros",
    "rt_fork_parent_system_cpu_micros",
    "rt_fork_parent_peak_rss_bytes",
    "rt_hosted_safe_artifact_bundle3_identity_v1",
    "rt_hosted_safe_artifact_bundle_n_finish_v1",
    "rt_hosted_safe_artifact_bundle_n_identity_v1",
    "rt_hal_buffer_dispatch_compare_v3",
    "rt_hal_buffer_dispatch_direct_v3",
    "rt_hal_buffer_dispatch_configured_v3",
    "rt_hal_buffer_access_issue_v3",
    "rt_hal_buffer_access_owner_init_v3",
    "rt_hal_buffer_access_publish_v3",
    "rt_hal_buffer_access_consume_v3",
    "rt_hal_process_socket_lifecycle_init_v4",
    "rt_hal_process_socket_register_spawn_v4",
    "rt_hal_process_socket_register_attempt_v4",
    "rt_hal_process_wait_dispatch_direct_v4",
    "rt_hal_process_wait_dispatch_compare_v4",
    "rt_hal_socket_connect_dispatch_direct_v4",
    "rt_hal_socket_connect_dispatch_compare_v4",
    "rt_hal_process_socket_hot_allocation_count_v4",
    "rt_local_unix_listen_v1",
    "rt_local_unix_accept_v1",
    "rt_local_unix_poll_v1",
    "rt_local_unix_read_now_v1",
    "rt_local_unix_write_some_now_v1",
    "rt_local_unix_listener_close_v1",
    "rt_local_unix_peer_v1",
    "rt_local_unix_shutdown_write_v1",
    "rt_local_unix_claim_request_v1",
    "rt_local_unix_stage_stdout_v1",
    "rt_local_unix_read_handoff_now_v1",
    "rt_local_unix_adopt_byte_endpoint_v1",
    "rt_local_unix_handoff_state_v1",
    "rt_windows_private_alloc_v1",
    "rt_windows_private_free_v1",
    "rt_windows_private_root_open_v1",
    "rt_windows_private_root_ready_v1",
    "rt_windows_private_directory_v1",
    "rt_windows_private_file_v1",
    "rt_windows_private_check_v1",
    "rt_windows_private_file_write_v1",
    "rt_windows_private_file_seal_v1",
    "rt_windows_private_file_size_v1",
    "rt_windows_private_file_read_v1",
    "rt_windows_private_publish_v1",
    "rt_windows_private_root_close_v1",
    "rt_windows_private_file_close_v1",
    "rt_windows_private_read_root_open_v2",
    "rt_windows_private_read_root_ready_v2",
    "rt_windows_private_read_directory_v2",
    "rt_windows_private_read_file_open_v2",
    "rt_windows_private_read_file_check_v2",
    "rt_windows_private_read_file_size_v2",
    "rt_windows_private_read_file_read_v2",
    "rt_windows_private_read_root_close_v2",
    "rt_windows_private_read_file_close_v2",
    "rt_windows_private_roots_same_directory_v2",
    "rt_windows_private_adopt_published_read_v2",
    "rt_windows_private_stage_discard_v2",
    "rt_windows_journal_open_v1",
    "rt_windows_journal_live_v1",
    "rt_windows_journal_read_v1",
    "rt_windows_journal_publish_v1",
    "rt_windows_journal_replace_v1",
    "rt_windows_journal_compare_replace_v1",
    "rt_windows_journal_consumption_claim_v1",
    "rt_windows_journal_close_v1",
    "rt_file_publish_noreplace",
    "rt_host_memory_headroom_bytes_v1",
    "rt_linux_container_containment_capture_v1",
    "rt_linux_container_containment_close_v1",
    "rt_linux_container_containment_kernel_observe_v1",
    "rt_linux_container_containment_observe_v1",
    "rt_linux_container_user_close_v1",
    "rt_linux_container_user_observe_v1",
    "rt_linux_container_user_open_v1",
    "rt_mkdir",
    "rt_secure_temp_dir",
    "rt_secure_temp_dir_make",
    "rt_secure_temp_dir_set_parent",
    "rt_secure_temp_dir_set_prefix",
    "rt_win_compare_object_handles",
    "rt_windows_pipe_file_mode_v1",
    "rt_windows_pty_owner_thread_guard_v1",
    "rt_workspace_storage_close_retained_v1",
    "rt_workspace_storage_forget_released_v1",
    "rt_workspace_storage_observe_v1",
    "rt_workspace_storage_open_v1",
    "rt_workspace_storage_prepare_executable_v1",
    "rt_workspace_storage_release_if_absent_v1",
    "rt_array_insert",
    "rt_array_is_byte_packed",
    "rt_array_reserve",
    "rt_cache_daemon_route_v1",
    "rt_cache_daemon_serve_v1",
    "rt_cache_host_open_cas_kind_v1",
    "rt_cache_host_open_cas_leaf_v1",
    "rt_cache_host_open_cas_shard_v1",
    "rt_cache_host_open_child_v1",
    "rt_cache_host_open_pinned_cas_v1",
    "rt_cache_host_open_read_v1",
    "rt_cache_host_open_root_v1",
    "rt_cache_host_publish_noreplace_v1",
    "rt_cache_host_publish_retained_noreplace_v2",
    "rt_cache_host_quarantine_v1",
    "rt_channel_new_bounded",
    "rt_channel_recv_checked",
    "rt_channel_send_checked",
    "rt_channel_try_recv_checked",
    "rt_close_fd",
    "rt_entropy_fill",
    "rt_enum_box_free",
    "rt_option_release_local",
    "rt_enum_release_fresh",
    "rt_float_release_fresh",
    "rt_float_release_fresh_unless_returned",
    "rt_float_unscoped_token",
    "rt_file_apply_under_root_mode_tagged_v1",
    "rt_file_open_under_root_read_v1",
    "rt_privcred_add_group_v1",
    "rt_privcred_drop_self_v1",
    "rt_privcred_free_v1",
    "rt_privcred_from_user_v1",
    "rt_privcred_gid_v1",
    "rt_privcred_group_at_v1",
    "rt_privcred_group_count_v1",
    "rt_privcred_new_v1",
    "rt_privcred_uid_v1",
    "rt_privspawn_arg_v1",
    "rt_privspawn_cred_v1",
    "rt_privspawn_env_v1",
    "rt_privspawn_free_v1",
    "rt_privspawn_join_procs_v1",
    "rt_privspawn_new_session_v1",
    "rt_privspawn_new_v1",
    "rt_privspawn_run_v1",
    "rt_privspawn_wait_v1",
    "rt_privspawn_stop_v1",
    "rt_privspawn_worker_v1",
    "rt_privspawn_socket_v1",
    "rt_privdrop_jail_v1",
    "rt_stdin_read_timeout_v1",
    "rt_trap_div_zero",
    "rt_trap_index_oob",
    "rt_trap_negative_exponent",
    "rt_typed_words_byte_write_trap",
    "rt_win_https_stream_close_v1",
    "rt_win_https_stream_open_v1",
    "rt_win_https_stream_read_v1",
    "spl_thread_current_id",
    "sys_get_args", // -> rt_get_args
    "sys_exit",     // -> rt_exit
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jit_string_exports_are_registered_once() {
        for name in ["rt_raw_f32_to_string", "rt_string_count", "rt_string_slice_fresh"] {
            assert_eq!(RUNTIME_SYMBOL_NAMES.iter().filter(|&&n| n == name).count(), 1, "{name}");
            assert_eq!(symbol_tier_of(name), RuntimeSymbolTier::Alloc, "{name}");
        }
    }

    #[test]
    fn native_perf_dump_is_in_the_runtime_manifest() {
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_perf_dump_sdn"));
    }

    #[test]
    fn struct_allocator_pair_is_present_in_core_and_full_manifests() {
        for symbol in [
            "rt_struct_alloc",
            "rt_struct_receiver_valid",
            "rt_struct_alloc_typed",
            "rt_struct_check_type",
            "rt_struct_type_id",
        ] {
            assert!(CORE_REQUIRED_RUNTIME_SYMBOLS.contains(&symbol));
            assert!(RUNTIME_SYMBOL_NAMES.contains(&symbol));
        }
    }

    #[test]
    fn contract_check_pair_is_present_in_full_manifest() {
        // Both are defined in runtime/src/value/sffi/contracts.rs and emitted
        // by codegen (RuntimeFuncSpec in compiler/src/codegen/runtime_sffi.rs,
        // tier Core), but they were absent from this list, so the generated
        // static runtime-symbol table never contained them and the seed JIT
        // panicked at finalize ("can't resolve symbol simple_contract_check")
        // and dropped the whole module to the interpreter. Reproduced
        // 2026-11-05 while re-triaging
        // doc/08_tracking/bug/seed_codegen_interp_native_divergence_2026-10-12.md:
        // the pure-Simple native-build app de-JITed in full under
        // SIMPLE_EXECUTION_MODE=jit. See also
        // doc/08_tracking/bug/jit_silent_interpreter_fallback_on_unresolved_extern_2026-11-03.md.
        for symbol in ["simple_contract_check", "simple_contract_check_msg"] {
            assert!(RUNTIME_SYMBOL_NAMES.contains(&symbol));
            assert_eq!(symbol_tier_of(symbol), RuntimeSymbolTier::Core);
        }
    }

    #[test]
    fn raw_allocator_symbols_are_registered_once_and_required() {
        for symbol in ["rt_alloc", "rt_realloc"] {
            assert_eq!(
                RUNTIME_SYMBOL_NAMES
                    .iter()
                    .filter(|&&name| name == symbol)
                    .count(),
                1,
                "{symbol} must occur exactly once in the runtime manifest"
            );
            assert!(
                CORE_REQUIRED_RUNTIME_SYMBOLS.contains(&symbol),
                "{symbol} must be available in the core runtime"
            );
        }
    }

    /// REPRODUCING TEST for
    /// doc/08_tracking/bug/jit_cannot_resolve_native_socket_externs_2026-08-09.md
    ///
    /// `register_runtime_symbols_from_provider` (compiler/src/codegen/jit.rs:387)
    /// iterates ONLY `RUNTIME_SYMBOL_NAMES`. Before 2026-08-17 these four names
    /// were absent, so Cranelift never received an address for them, JIT
    /// compilation failed with "unresolved external symbol", and the whole
    /// module was silently demoted to the interpreter. Fails without the fix.
    #[test]
    fn native_socket_externs_are_registered_for_the_jit() {
        for symbol in [
            "native_tcp_bind",
            "native_tcp_close",
            "native_udp_bind",
            "native_udp_close",
        ] {
            assert!(
                RUNTIME_SYMBOL_NAMES.contains(&symbol),
                "`{symbol}` is missing from RUNTIME_SYMBOL_NAMES, so the Cranelift \
                 JIT will never be given its address and any module declaring it \
                 is silently demoted to the tree-walk interpreter"
            );
        }
    }

    /// SIMILAR-PROBLEM DETECTION TEST for the same defect CLASS: an extern
    /// family that `symbol_tier_of` claims to know about, but that the
    /// registration manifest has never heard of.
    ///
    /// The socket bug was not one typo — it was an entire family classified as
    /// `Sys` by the tier table and stubbed by the native linker while being
    /// completely absent from the only list the JIT reads. This test makes that
    /// shape impossible to reintroduce for any family, not just sockets:
    ///   (a) every prefix family the tier table special-cases must have at
    ///       least one representative in the manifest, and
    ///   (b) conversely, every `native_*` name already in the manifest must be
    ///       classified `Sys`, so the two tables cannot silently drift apart.
    #[test]
    fn every_classified_native_extern_family_has_manifest_coverage() {
        use RuntimeSymbolTier::Sys;

        for prefix in ["native_tcp_", "native_udp_", "native_http_"] {
            assert_eq!(
                symbol_tier_of(&format!("{prefix}probe")),
                Sys,
                "tier table no longer classifies the `{prefix}*` family — update \
                 this test deliberately rather than letting coverage lapse"
            );
            assert!(
                RUNTIME_SYMBOL_NAMES.iter().any(|name| name.starts_with(prefix)),
                "the `{prefix}*` extern family is classified Sys but has ZERO \
                 entries in RUNTIME_SYMBOL_NAMES — the JIT cannot resolve any of \
                 them and every module using one is silently demoted to the \
                 interpreter (same defect class as the 2026-08-09 socket bug)"
            );
        }

        for name in RUNTIME_SYMBOL_NAMES.iter().filter(|name| name.starts_with("native_")) {
            assert_eq!(
                symbol_tier_of(name),
                Sys,
                "`{name}` is registered for the JIT but the tier table does not \
                 classify it as Sys — the manifest and the classifier have drifted"
            );
        }
    }

    #[test]
    fn test_abi_version_compatibility() {
        let v1_0 = AbiVersion::new(1, 0);
        let v1_1 = AbiVersion::new(1, 1);
        let v2_0 = AbiVersion::new(2, 0);

        // Same version is compatible
        assert!(v1_0.is_compatible_with(&v1_0));

        // Higher minor is compatible
        assert!(v1_1.is_compatible_with(&v1_0));

        // Lower minor is NOT compatible
        assert!(!v1_0.is_compatible_with(&v1_1));

        // Different major is NOT compatible
        assert!(!v2_0.is_compatible_with(&v1_0));
        assert!(!v1_0.is_compatible_with(&v2_0));
    }

    #[test]
    fn test_abi_version_u32_roundtrip() {
        let v = AbiVersion::new(1, 5);
        let packed = v.to_u32();
        let unpacked = AbiVersion::from_u32(packed);
        assert_eq!(v, unpacked);
    }

    #[test]
    fn test_abi_version_display() {
        let v = AbiVersion::new(1, 2);
        assert_eq!(format!("{}", v), "1.2");
    }

    #[test]
    fn test_symbol_list_not_empty() {
        // Verify the list has a reasonable number of symbols
        assert!(RUNTIME_SYMBOL_NAMES.len() > 10);
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_array_new"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_heap_registry_count"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_transient_array_scope_begin"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_transient_array_scope_pause"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_transient_heap_promote"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_transient_array_scope_end"));
        assert_eq!(symbol_tier_of("rt_heap_registry_count"), RuntimeSymbolTier::Sys);
        assert_eq!(
            symbol_class_of("rt_heap_registry_count"),
            RuntimeSymbolClass::HostedOnly
        );
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_byte_array_new"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_len"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_string_trim_start"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_time_now_unix_micros"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_random_hex"));
        assert!(!RUNTIME_SYMBOL_NAMES.contains(&"rt_random_hex_exact"));
        assert_eq!(symbol_tier_of("rt_random_hex"), RuntimeSymbolTier::Sys);
        assert_eq!(symbol_class_of("rt_random_hex"), RuntimeSymbolClass::HostedOnly);
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_println_value"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_volatile_read_u64"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_volatile_write_u64"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_ptr_read_i32"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_ptr_read_u8"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_write_u32s_to_raw_checksum"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_write_u32s_strided_to_raw"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_write_fill_u32s_to_raw_checksum"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_rocm_init"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_engine2d_rocm_download_pixels"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_vulkan_discard_command"));
        for reduction in ["sum", "mean", "min", "max", "norm", "det", "std", "var"] {
            let symbol = format!("rt_torch_torchtensor_{reduction}_checked");
            assert!(RUNTIME_SYMBOL_NAMES.contains(&symbol.as_str()));
        }
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_memory_barrier"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_load_barrier"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_store_barrier"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_get_args"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_value_print"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"rt_value_println"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"SCOPE_LEVELS_dot_has"));
        assert!(RUNTIME_SYMBOL_NAMES.contains(&"stdin_read_char"));
    }

    #[test]
    fn tls_wire_provider_is_registered_exactly_once() {
        assert_eq!(
            RUNTIME_SYMBOL_NAMES
                .iter()
                .filter(|&&name| name == "rt_tls_wire_from_bytes")
                .count(),
            1
        );
        assert_eq!(symbol_tier_of("rt_tls_wire_from_bytes"), RuntimeSymbolTier::Core);
    }

    #[test]
    fn packed_byte_foreign_adapters_are_jit_visible() {
        let adapters = [
            "rt_cuda_module_load_data_array",
            "rt_cuda_launch_kernel_name_array",
            "rt_cuda_memcpy_htod_array",
            "rt_font_load_array",
            "rt_file_write_bytes_array",
            "rt_metal_load_library_array",
            "rt_vulkan_copy_to_buffer_array",
            "rt_vulkan_copy_to_buffer_u32_array",
            "rt_vulkan_copy_from_buffer_array",
            "rt_vulkan_copy_from_buffer_regions",
            "rt_vulkan_copy_from_buffer_strided",
            "rt_vulkan_compile_spirv_array",
            "rt_vulkan_push_constants_array",
            "rt_vulkan_present_buffer_regions",
            "spl_fonts_call_init_blob",
            "spl_fonts_call_init_path",
            "spl_fonts_call_layout_text",
            "spl_wffi_call_i64_into_bytes",
            "spl_wffi_call_i32_i64_u32_u32_f64_bits",
            "spl_wffi_call_i64_with_bytes",
            "spl_wffi_call_i64_with_bytes_checked",
            "spl_wffi_call_i64_checked",
            "spl_wffi_call_f64_checked",
        ];

        for name in adapters {
            assert!(
                RUNTIME_SYMBOL_NAMES.contains(&name),
                "missing JIT runtime symbol: {name}"
            );
        }
    }

    #[test]
    fn simpleos_syscall_byte_adapters_are_codegen_visible() {
        for name in [
            "rt_simpleos_file_open_bytes",
            "rt_simpleos_file_read_bytes",
            "rt_simpleos_file_write_bytes",
            "rt_simpleos_file_rename_bytes",
            "rt_simpleos_socket_bind_bytes",
            "rt_simpleos_socket_connect_bytes",
            "rt_simpleos_socket_send_bytes",
            "rt_simpleos_socket_recv_bytes",
        ] {
            assert!(
                RUNTIME_SYMBOL_NAMES.contains(&name),
                "missing SimpleOS owner-preserving syscall adapter: {name}"
            );
        }
    }

    #[test]
    fn test_symbol_classification_marks_core_abi_and_hosted_symbols() {
        assert_eq!(symbol_class_of("rt_alloc"), RuntimeSymbolClass::CoreRequired);
        assert_eq!(symbol_class_of("rt_array_free"), RuntimeSymbolClass::CoreRequired);
        assert_eq!(
            symbol_class_of("rt_transient_array_scope_begin"),
            RuntimeSymbolClass::CoreRequired
        );
        assert_eq!(
            symbol_class_of("rt_transient_array_scope_pause"),
            RuntimeSymbolClass::CoreRequired
        );
        assert_eq!(
            symbol_class_of("rt_transient_heap_promote"),
            RuntimeSymbolClass::CoreRequired
        );
        assert_eq!(
            symbol_class_of("rt_transient_array_scope_end"),
            RuntimeSymbolClass::CoreRequired
        );
        assert_eq!(symbol_class_of("rt_byte_array_new"), RuntimeSymbolClass::CoreRequired);
        assert_eq!(symbol_class_of("rt_stdout_flush"), RuntimeSymbolClass::CoreRequired);
        assert_eq!(
            symbol_class_of("rt_string_trim_start"),
            RuntimeSymbolClass::CoreRequired
        );
        assert_eq!(symbol_class_of("rt_file_read_text"), RuntimeSymbolClass::HostedOnly);
        assert_eq!(
            symbol_class_of("rt_security_enter_gate"),
            RuntimeSymbolClass::HostedOnly
        );
        assert_eq!(
            symbol_class_of("rt_vulkan_compile_spirv_raw"),
            RuntimeSymbolClass::HostedOnly
        );
        assert_eq!(symbol_class_of("rt_array_clear"), RuntimeSymbolClass::Unported);
    }
}
