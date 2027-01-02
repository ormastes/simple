//! Runtime value representation for compiled code.
//!
//! This module provides a tagged pointer value representation that can be
//! used by the code generator. It mirrors the interpreter's `Value` enum
//! but uses a compact 64-bit representation suitable for machine code.
//!
//! ## Tagged Pointer Layout (64-bit)
//!
//! ```text
//! | Payload (61 bits)                              | Tag (3 bits) |
//! ```
//!
//! Tag values:
//! - 000 (0): Signed integer (61-bit, sign-extended)
//! - 001 (1): Heap pointer to object
//! - 010 (2): Float (uses NaN-boxing trick)
//! - 011 (3): Special values (nil, bool, symbol ID)
//! - 100-111: Reserved for future use

mod actors;
pub mod aes;
mod args;
pub mod bdd_sffi;
mod async_gen;
mod byte_kernels;
mod channels;
pub mod cli_sffi;
pub mod cargo_sffi;
// time_sffi and fs_ffi removed - duplicates of ffi/file_io and ffi/env_process
mod collections;
mod array_i64;
pub mod string_builder;
pub mod log_sffi;
mod contracts;
mod core;
pub mod diagram_sffi;
pub mod profiler_sffi;
mod dict;
mod dict_scope_read;
pub mod db_accel_bitmap_ops;
// SFFI object-based system
pub mod sffi_example;
pub mod sffi_macros;
pub mod sffi_object;
pub mod sffi_registry;
pub mod sdn_sffi;
// High-performance collections module (using Rust std::collections)
pub mod hpcollections;
mod doctest_io;
pub mod sffi;
mod file_io;
pub mod gpu;
pub mod gpu_backend;
#[cfg(feature = "vulkan")]
pub mod gpu_vulkan;
pub mod heap;
#[cfg(feature = "monoio-direct")]
pub mod monoio_future;
pub mod net;
mod tls_engine;
mod numeric_kernels;
mod objects;
mod rc_graph;
pub use rc_graph::{
    rt_heap_graph_bytes, rt_num_box_rc_release, rt_num_box_rc_retain, rt_num_box_rc_share_fresh,
    rt_rc_count, rt_rc_release, rt_rc_release_value, rt_rc_retain, rt_rc_retain_value, rt_rc_share,
    rt_rc_share_fresh_value,
};
mod ownership;
pub mod pbkdf2_native;
mod process;
mod process_transfer;
pub mod primitive_sort;
pub mod pty;
pub mod serial;
// Always compile ratatui_tui module (it has stubs when feature is disabled)
pub mod ratatui_tui;
pub mod screenshot_sffi;
pub mod engine2d_simd_ops;
pub mod mlkem_simd_ops;
pub mod simd;
pub mod simd_aes_ops;
pub mod simd_byte_ops;
pub mod simd_clmul_ops;
pub mod simd_int_ops;
mod sync;
mod transfer;
pub mod tags;
mod utf8_kernels;
pub mod value_struct_layout;
#[cfg(feature = "bench-internals")]
pub mod bench_support;
#[cfg(feature = "pytorch")]
pub mod torch;
#[cfg(any(unix, windows))]
pub mod wsffi_native;

// Re-export core types
pub use core::RuntimeValue;
pub use heap::{HeapHeader, HeapObjectType};

// Re-export collection types
pub use collections::{RuntimeArray, RuntimeString, RuntimeTuple};
pub use dict::RuntimeDict;
pub use aes::{
    rt_aes128_decrypt_block_pure, rt_aes128_encrypt_block_into, rt_aes128_encrypt_block_pure,
    rt_aes256_encrypt_block_into, rt_aes256_encrypt_block_pure, rt_aes_decrypt_block_with_expanded,
    rt_aes_encrypt_block_with_expanded, rt_aes_rcon, rt_aes_sbox, rt_tls13_aes128_gcm_decrypt,
    rt_tls13_aes128_gcm_encrypt, rt_tls13_aes256_gcm_decrypt, rt_tls13_aes256_gcm_encrypt,
    rt_ssh_aes256_gcm_decrypt_packet_v2,
};

// Re-export object types
pub use objects::jit_literal_index_reader;
pub use objects::{RuntimeClosure, RuntimeEnum, RuntimeObject, RuntimeShared, RuntimeUnique, RuntimeWeak};
pub use objects::{CLOSURE_FACTS_ARITY_MASK, CLOSURE_FACTS_ARITY_SHIFT, CLOSURE_FACTS_FRESH_RESULT_BIT};
pub use value_struct_layout::{
    alloc_typed_struct_raw, decode_struct_char_slot, lookup_struct_display_layout, lookup_value_struct,
    read_struct_i64, read_struct_u32, read_struct_u64, register_class_display_layout, register_value_struct_layout,
    rt_struct_type_id_of, unregister_value_struct_layout, write_struct_i64, write_struct_u32, write_struct_u64,
    ValueStructFieldKind, ValueStructFieldLayout, ValueStructLayout,
};

// Re-export SFFI object types
pub use sffi_object::{
    FfiMethodEntry, FfiVtable, RuntimeFfiObject, fnv1a_hash, fnv1a_hash_str, method_flags, rt_sffi_object_call_method,
    rt_sffi_object_free, rt_sffi_object_handle, rt_sffi_object_has_method, rt_sffi_object_is_ffi, rt_sffi_object_new,
    rt_sffi_object_type_id, rt_sffi_object_type_name, rt_sffi_object_vtable,
};

// Re-export SFFI registry types and functions
pub use sffi_registry::{
    FfiObjectStorage, FfiTypeMetadata, FfiTypeRegistry, get_registry, rt_sffi_call_method, rt_sffi_clear_registry,
    rt_sffi_clone, rt_sffi_drop, rt_sffi_has_method, rt_sffi_is_type, rt_sffi_new, rt_sffi_type_id, rt_sffi_type_name,
    rt_sffi_type_register,
};

// Re-export SFFI macro helpers and traits
pub use sffi_macros::{
    FfiError, FfiResult, FromRuntimeValue, IntoRuntimeValue, get_arg, get_arg_as, get_bool_arg, get_float_arg,
    get_int_arg, get_string_arg, sort_method_entries,
};

// Re-export SFFI example (Counter) for demonstration and testing
pub use sffi_example::{Counter, counter_new_sffi, counter_register_type, counter_vtable};

// Re-export channel types
pub use channels::RuntimeChannel;

// Re-export collection SFFI functions
pub use collections::{
    rt_array_clear, rt_array_copy, rt_array_data_ptr, rt_array_data_ptr_text, rt_array_extend_i64, rt_array_fill_span, rt_array_free,
    rt_array_free_deep, rt_array_free_deep_numbers,
    rt_array_first, rt_array_get, rt_array_get_i64_raw, rt_array_get_text, rt_array_header_ptr, rt_array_len,
    rt_array_len_safe, rt_arm_array_get_byte_u32, rt_arm_array_len_u32, rt_array_new, rt_array_new_with_cap_u64, rt_array_pop, rt_array_push, rt_array_push_i64_raw,
    rt_array_reserve, rt_array_set, rt_array_set_len_known, rt_array_set_len_known_text, rt_array_set_text,
    rt_transient_array_scope_begin, rt_transient_array_scope_end, rt_transient_array_scope_pause,
    rt_transient_array_scope_state_v1, rt_transient_array_scope_identity_v1, rt_allocation_owner_identity_v1,
    rt_transient_heap_promote, rt_transient_heap_promote_share_begin, rt_transient_heap_promote_share_end,
    rt_session_alloc_begin, rt_session_alloc_end, rt_session_heap_begin, rt_session_heap_end, rt_session_heap_id,
    rt_transient_heap_adopt, session_adopt_visits_debug, session_heap_owns,
    transient_heap_scope_paused, rt_byte_array_new, rt_byte_array_new_len, rt_byte_array_from_hex, rt_array_from_hex_bytes, rt_bytes_u32_le_at, rt_bytes_u64_le_at,
    rt_array_u8_index_checked, rt_bytes_u8_at, rt_bytes_u8_set, rt_collection_set, rt_contains, rt_cstring_to_text, rt_hash_text, rt_for_iterable, rt_index_get, rt_get,
    rt_index_set, rt_len, rt_range, rt_range_inclusive, rt_slice, rt_slice_text_bytes, rt_string_slice_fresh, rt_string_char_at, rt_string_index_char, rt_interp_cstr, rt_string_bytes,
    rt_string_chars, rt_string_lines, rt_string_byte_at, rt_string_char_code_at, rt_string_concat, rt_string_contains,
    rt_string_data, rt_string_ends_with, rt_string_eq, rt_string_find, rt_string_free, rt_string_release_fresh, rt_string_unscoped, rt_object_unscoped, rt_object_release_ok, rt_string_capitalize,
    rt_string_char_count, rt_string_to_digit, rt_string_chomp, rt_string_index_of, rt_string_is_alnum, rt_string_is_alpha,
    rt_string_is_digit, rt_string_is_whitespace, rt_string_join, rt_string_len, rt_string_new, rt_string_new_literal,
    rt_string_remove_prefix, rt_string_remove_suffix, rt_string_repeat, rt_string_replace, rt_string_replace_first,
    rt_string_rfind, rt_string_squeeze, rt_string_swapcase, rt_string_title, rt_string_trim_end_matches,
    rt_string_trim_start_matches, rt_string_center, rt_string_find_all, rt_string_pad_left, rt_string_pad_right,
    rt_string_substr, rt_string_substr_from, rt_string_zfill, rt_drop, rt_reverse, rt_reverse_mut, rt_sort,
    rt_string_partition, rt_string_rpartition, rt_string_sorted, rt_take, rt_string_parse_int, rt_any_to_int_opt, rt_string_split, rt_string_count,
    rt_string_split_limit, rt_string_starts_with, rt_string_to_float, rt_string_to_int, rt_string_to_int_lenient,
    rt_string_to_lower, rt_string_to_upper, rt_string_trim, rt_string_trim_end, rt_string_trim_start, rt_to_string,
    rt_tuple_get, rt_tuple_len, rt_tuple_new, rt_tuple_set, rt_typed_bytes_u8_data_at, rt_array_is_byte_packed, rt_typed_bytes_u8_push,
    rt_typed_words_u32_at, rt_typed_words_u32_data_at, rt_typed_words_u32_push, rt_typed_words_u32_push_known_at,
    rt_typed_words_u32_push_known_data_at, rt_typed_words_u32_set, rt_typed_words_u32_store_known_data_at,
    rt_typed_words_u32_unchecked, rt_typed_words_u64_at, rt_typed_words_u64_data_at,
    rt_typed_words_u64_data_at_checked, rt_typed_words_u64_push, rt_typed_words_u64_push_known_at,
    rt_typed_words_u64_push_known_data_at, rt_typed_words_u64_raw_data_at, rt_typed_words_u64_set,
    rt_typed_words_u64_store_known_data_at, rt_typed_words_u64_unchecked, rt_typed_words_i64_at,
    rt_typed_words_i64_push, rt_typed_words_i64_set, rt_typed_words_byte_write_trap, rt_trap_index_oob, rt_trap_div_zero,
    rt_trap_negative_exponent,
    rt_array_concat_checked, rt_float_array_extend, rt_float_array_numeric_input,
    rt_array_new_with_cap_f64, rt_typed_f64_at, rt_typed_f64_push, rt_typed_f64_set, rt_typed_f64_store_type_trap,
};
pub use collections::note_user_threads_started;
pub use collections::{
    sandbox_heap_free, sandbox_heap_new, sandbox_heap_swap, sandbox_string_set_shared, SandboxHeap,
};
pub(crate) use collections::{byte_array_bytes, byte_array_write, rt_array_new_uninit, word_array_le_bytes};
pub use collections::{
    rt_any_add, rt_tagged_add, rt_array_all, rt_array_any, rt_array_each, rt_array_filter, rt_array_find, rt_array_map,
    rt_array_reduce, rt_map,
};
pub use utf8_kernels::{
    rt_rank_query, rt_rank_select_build, rt_rank_select_free, rt_select_query, rt_swi_build, rt_swi_byte_to_char,
    rt_swi_char_to_byte, rt_swi_free, rt_text_count_codepoints, rt_utf8_count_codepoints, rt_utf8_find_invalid,
    rt_utf8_validate,
};

// Re-export dict SFFI functions
pub use dict::{
    rt_dict_clear, rt_dict_contains, rt_dict_copy, rt_dict_entries, rt_dict_get, rt_dict_get_i64_raw, rt_dict_keys,
    rt_dict_len, rt_dict_new, rt_dict_remove, rt_dict_set, rt_dict_set_i64_raw, rt_dict_values,
};

// Re-export high-performance collection SFFI functions (Rust std::collections)
pub use dict_scope_read::{
    rt_dict_scope_read_bound_v1, rt_dict_scope_read_owner_v1, rt_dict_scope_read_epoch_v1,
    rt_dict_scope_read_meta_v1, rt_dict_scope_read_slot_v1,
};

pub use hpcollections::{
    // HashMap
    rt_hashmap_clear,
    rt_hashmap_contains_key,
    rt_hashmap_drop,
    rt_hashmap_entries,
    rt_hashmap_get,
    rt_hashmap_insert,
    rt_hashmap_keys,
    rt_hashmap_len,
    rt_hashmap_new,
    rt_hashmap_remove,
    rt_hashmap_values,
    // BTreeMap
    rt_btreemap_clear,
    rt_btreemap_contains_key,
    rt_btreemap_drop,
    rt_btreemap_entries,
    rt_btreemap_first_key,
    rt_btreemap_get,
    rt_btreemap_insert,
    rt_btreemap_keys,
    rt_btreemap_last_key,
    rt_btreemap_len,
    rt_btreemap_new,
    rt_btreemap_remove,
    rt_btreemap_values,
    // HashSet
    rt_hashset_clear,
    rt_hashset_contains,
    rt_hashset_difference,
    rt_hashset_drop,
    rt_hashset_insert,
    rt_hashset_intersection,
    rt_hashset_is_subset,
    rt_hashset_is_superset,
    rt_hashset_len,
    rt_hashset_new,
    rt_hashset_remove,
    rt_hashset_symmetric_difference,
    rt_hashset_to_array,
    rt_hashset_union,
    // BTreeSet
    rt_btreeset_clear,
    rt_btreeset_contains,
    rt_btreeset_difference,
    rt_btreeset_drop,
    rt_btreeset_first,
    rt_btreeset_insert,
    rt_btreeset_intersection,
    rt_btreeset_is_subset,
    rt_btreeset_is_superset,
    rt_btreeset_last,
    rt_btreeset_len,
    rt_btreeset_new,
    rt_btreeset_remove,
    rt_btreeset_symmetric_difference,
    rt_btreeset_to_array,
    rt_btreeset_union,
};

// Object lifetime for isolated threads (executor.rs)
pub(crate) use collections::{adopt_joined_orphans, free_transient_heap};
pub(crate) use objects::{heap_pin, heap_unpin};

// Re-export object SFFI functions
pub use objects::{
    declared_variant_discriminant, enum_display_name, hash_variant_discriminant, register_enum_display_name, register_enum_variants, rt_closure_borrows_text, rt_closure_new_text_borrow, rt_closure_boundary_facts, rt_closure_func_ptr, rt_closure_set_boundary_facts, rt_closure_get_capture, rt_closure_new, rt_closure_release, rt_closure_release_fresh, rt_closure_unscoped,
    rt_closure_retain, rt_closure_set_capture, closure_pin_stats,
    rt_enum_check_discriminant, rt_enum_check_variant, rt_enum_discriminant, rt_enum_id, rt_enum_new, rt_enum_new_none, rt_enum_new_raw_f64, rt_enum_payload, rt_enum_payload_tagged, rt_enum_box_free, rt_enum_release_fresh, rt_float_release_fresh, rt_float_release_fresh_unless_returned, rt_float_unscoped_token, rt_is_none_variant, rt_enum_register_name, rt_enum_register_renderer, enum_renderer,
    rt_option_release_local,
    rt_try_is_absent,
    rt_option_map,
    rt_object_class_id, rt_object_field_count, rt_object_field_get, rt_object_field_set, rt_object_new, rt_is_some,
    rt_option_float_bits,
    rt_option_float_pack,
    rt_option_float_tag,
    rt_option_float_tagged,
    rt_float_option_release_word,
    rt_box_flat_i64_option_for_any,
    rt_box_flat_bool_option_for_any,
    rt_box_flat_f64_option_for_any,
    rt_box_tagged_option_for_any,
    rt_unwrap_or_self, rt_unwrap_or_trap, rt_unwrap_or_trap_tagged, rt_unwrap_or_value, rt_unwrap_or_else, rt_expect_or_trap, rt_heap_ref_wellformed,
};

// Re-export unique pointer SFFI functions
pub use objects::{rt_unique_free, rt_unique_get, rt_unique_needs_trace, rt_unique_new, rt_unique_set};

// Re-export shared pointer SFFI functions
pub use objects::{
    rt_shared_clone, rt_shared_downgrade, rt_shared_get, rt_shared_needs_trace, rt_shared_new, rt_shared_ref_count,
    rt_shared_release,
};

// Re-export weak pointer SFFI functions
pub use objects::{rt_weak_free, rt_weak_is_valid, rt_weak_new, rt_weak_upgrade};

// Re-export actor SFFI functions
pub use actors::{
    rt_actor_id, rt_actor_is_alive, rt_actor_join, rt_actor_recv, rt_actor_send, rt_actor_spawn, rt_actor_stop,
    rt_actor_try_send, rt_wait,
};

// Re-export channel SFFI functions
pub use channels::{
    rt_channel_close, rt_channel_free, rt_channel_id, rt_channel_is_closed, rt_channel_new, rt_channel_new_bounded,
    rt_channel_recv, rt_channel_recv_checked, rt_channel_recv_timeout, rt_channel_send, rt_channel_send_checked,
    rt_channel_try_recv, rt_channel_try_recv_checked,
};

// Re-export synchronization primitives SFFI functions
pub use sync::{
    // Atomic
    rt_atomic_compare_exchange,
    rt_atomic_fetch_add,
    rt_atomic_fetch_and,
    rt_atomic_fetch_or,
    rt_atomic_fetch_sub,
    rt_atomic_free,
    rt_atomic_load,
    rt_atomic_new,
    rt_atomic_store,
    rt_atomic_swap,
    // Barrier
    rt_barrier_free,
    rt_barrier_new,
    rt_barrier_thread_count,
    rt_barrier_wait,
    // Mutex
    rt_mutex_free,
    rt_mutex_id,
    rt_mutex_lock,
    rt_mutex_new,
    rt_mutex_try_lock,
    rt_mutex_unlock,
    // RwLock
    rt_rwlock_free,
    rt_rwlock_new,
    rt_rwlock_read,
    rt_rwlock_set,
    rt_rwlock_try_read,
    rt_rwlock_try_write,
    rt_rwlock_write,
    // Semaphore
    rt_semaphore_acquire,
    rt_semaphore_acquire_timeout,
    rt_semaphore_count,
    rt_semaphore_free,
    rt_semaphore_new,
    rt_semaphore_release,
    rt_semaphore_try_acquire,
};

pub use sffi::sync::rt_spin_loop_hint;

// Re-export synchronization types
pub use sync::{RuntimeAtomic, RuntimeBarrier, RuntimeMutex, RuntimeRwLock, RuntimeSemaphore};

// Re-export async/generator SFFI functions
pub(crate) use async_gen::{rt_future_free, RuntimeFuture};
pub use async_gen::{
    rt_async_get_ctx, rt_async_get_state, rt_async_mark_done, rt_async_set_state, rt_future_all, rt_future_await,
    rt_future_get_result, rt_future_is_ready, rt_future_new, rt_future_race, rt_future_reject, rt_future_resolve,
    rt_future_wrap, rt_generator_get_ctx, rt_generator_get_state, rt_generator_load_slot, rt_generator_mark_done,
    rt_generator_new, rt_generator_next, rt_generator_set_state, rt_generator_store_slot,
};

// Re-export core SFFI functions
pub use sffi::{
    rt_alloc, rt_free, rt_function_not_found, rt_interp_call, rt_interp_eval, rt_memcpy, rt_memset,
    rt_method_not_found, rt_ptr_read_i64, rt_ptr_read_u8, rt_ptr_to_value, rt_ptr_write_bytes_raw_shim,
    rt_ptr_write_i32, rt_ptr_write_i64, rt_ptr_write_u8, rt_value_as_bool, rt_value_as_float, rt_value_as_int,
    rt_value_as_int_wide,
    rt_value_as_u64, rt_value_u64, rt_value_u64_compact, rt_value_is_u64,
    rt_value_unit, rt_value_is_unit, rt_unit_type_id, rt_unit_inner,
    rt_value_bool, rt_value_compare, rt_value_eq, rt_value_float, rt_value_int,
    rt_value_is_array, rt_value_is_bool, rt_value_is_float, rt_value_is_heap, rt_value_is_int, rt_value_is_nil,
    rt_value_nil, rt_value_not_callable, rt_value_to_ptr, rt_value_truthy, rt_value_unbox_int,
};
pub use objects::{enum_payload_is_raw_f64, rt_enum_register_raw_f64_payload, RT_ENUM_FLAG_RAW_F64_PAYLOAD};
pub use objects::rt_struct_register_any_renderer;

// Re-export interpreter bridge handler setters (for compiler crate)
pub use sffi::{set_interp_call_handler, set_interp_eval_handler, InterpCallFn, InterpEvalFn};

// Re-export argument handling functions
pub use args::{rt_clear_args, rt_get_argc, rt_get_args, rt_set_args, rt_set_args_vec};

// Re-export I/O capture functions (for testing)
pub use sffi::{
    rt_capture_stderr_start, rt_capture_stderr_stop, rt_capture_stdout_start, rt_capture_stdout_stop,
    rt_clear_captured_stderr, rt_clear_captured_stdout, rt_get_captured_stderr, rt_get_captured_stdout,
    rt_is_stderr_capturing, rt_is_stdout_capturing,
};

// Re-export stdin mock functions (for testing)
pub use sffi::{rt_clear_stdin, rt_has_mock_stdin, rt_read_stdin_char, rt_read_stdin_line, rt_set_stdin};
pub use sffi::io_print::rt_stdin_read_line;

// Re-export print SFFI functions
pub use sffi::{
    rt_eprint_str, rt_eprint_value, rt_eprintln_str, rt_eprintln_value, rt_print_str, rt_print_value, rt_println_str,
    rt_debug_exit_success, rt_perf_dump_sdn, rt_print_err,
    rt_println_value, rt_raw_f32_to_string, rt_raw_i64_to_string, rt_raw_u64_to_string, rt_stderr_flush, rt_stderr_write, rt_stdout_flush,
    rt_stdout_write, rt_value_format_string, rt_value_to_string, rt_opt_bool_to_string, rt_opt_f64_to_string,
    rt_opt_i64_to_string,
    rt_i64_to_hex,
    rt_opt_value_to_string, rt_opt_f64_value_to_string,
};

// Re-export log SFFI functions
pub use log_sffi::{
    rt_log_clear_scope_levels, rt_log_debug, rt_log_emit, rt_log_emit_rv, rt_log_error, rt_log_fatal,
    rt_log_get_global_level, rt_log_get_scope_level, rt_log_info, rt_log_is_enabled, rt_log_level_name,
    rt_log_set_global_level, rt_log_set_scope_level, rt_log_trace, rt_log_verbose, rt_log_warn,
};

// Re-export time SFFI functions used by the interpreter crate. Keep the legacy
// integer-seconds ABI and the fractional ABI separately named.
pub use sffi::{fractional_seconds_to_millis, rt_time_now_seconds, rt_time_now_seconds_f64};

// Re-export environment & process SFFI functions
pub use sffi::bounded_win_https::rt_win_https_get_bounded_v1;
pub use sffi::bounded_win_https::{rt_win_https_stream_open_v1, rt_win_https_stream_read_v1, rt_win_https_stream_close_v1};
pub use sffi::{
    rt_condition_probe, rt_decision_probe, rt_env_all, rt_env_cwd, rt_env_exists, rt_env_get, rt_env_get_i64, rt_env_get_raw,
    rt_package_host_evidence,
    rt_env_home, rt_env_remove, rt_env_set, rt_env_temp, rt_env_vars, rt_exit, rt_get_env, rt_lexer_source_set,
    rt_lexer_source_slice, rt_path_probe, rt_platform_name, rt_get_host_target_code, rt_process_execute, rt_process_is_running, rt_process_kill,
    rt_process_run, rt_process_run_bounded, rt_process_run_bounded_bytes, rt_process_run_inherit, rt_process_run_timeout, rt_process_spawn,
    rt_process_spawn_async, rt_process_spawn_async_value, rt_process_spawn_guarded, rt_process_spawn_inherit, rt_process_wait, rt_set_env,
    rt_term_enable_ansi, rt_term_get_size,
};

// Re-export runtime configuration SFFI functions
pub use sffi::{
    rt_is_debug_mode_enabled, rt_is_interpreter_runtime, rt_is_jit_runtime, rt_is_macro_trace_enabled,
    rt_set_debug_mode, rt_set_jit_runtime, rt_set_macro_trace,
};

// Re-export CLI SFFI functions
pub use cli_sffi::{
    rt_cli_dispatch_rust, rt_cli_exit, rt_cli_file_exists, rt_cli_get_args, rt_cli_handle_compile,
    rt_cli_handle_diagram, rt_cli_handle_linkers, rt_cli_handle_run, rt_cli_handle_web, rt_cli_print_help,
    rt_cli_print_version, rt_cli_read_file, rt_cli_run_check, rt_cli_run_code, rt_cli_run_sffi_gen, rt_cli_run_file,
    rt_cli_run_fix, rt_cli_run_fmt, rt_cli_run_gen_lean, rt_cli_run_lex, rt_cli_run_lint, rt_cli_run_migrate,
    rt_cli_run_query, rt_cli_run_repl, rt_cli_run_tests, rt_cli_run_tests_process_args, rt_cli_run_verify,
    rt_cli_version, rt_cli_watch_file, rt_compile_to_native, rt_compile_to_native_with_opt, rt_exec, rt_exec_output,
};

// Re-export dynamic-loading / WFFI SFFI functions.
#[cfg(any(unix, windows))]
pub use wsffi_native::{
    rt_host_dynlib_close, rt_host_dynlib_open, rt_host_dynlib_symbol, spl_dlclose, spl_dlopen,
    spl_backend_plugin_describe_v1, spl_backend_plugin_run_v1, spl_dlopen_checked, spl_dlsym, spl_dlsym_checked, spl_dlsym_process_checked,
    spl_dynlib_snapshot_linux, dynlib_snapshot_linux_path,
    spl_fonts_call_init_blob, spl_fonts_call_init_path, spl_fonts_call_layout_text, spl_wffi_call_bool0_checked,
    spl_wffi_call_bool1_checked, spl_wffi_call_f64, spl_wffi_call_f64_checked, spl_wffi_call_i64,
    spl_wffi_call_i32_i64_u32_u32_f64_bits, spl_wffi_call_i64_checked, spl_wffi_call_i64_into_bytes, spl_wffi_call_i64_with_bytes,
    spl_wffi_call_i64_with_bytes_checked,
    spl_wffi_try_call_i64, spl_wffi_try_call_i64_out,
};

// Re-export file I/O SFFI functions
pub use sffi::{
    // Metadata
    rt_file_exists,
    rt_file_exists_probe_begin,
    rt_file_exists_probe_end,
    rt_file_is_char_device,
    rt_file_is_regular_no_follow,
    rt_file_modified,
    rt_file_modified_time,
    rt_file_stat,
    // File ops
    rt_file_canonicalize,
    rt_file_read_text,
    rt_file_read_regular_no_follow_bounded,
    rt_file_read_regular_no_follow_bounded_raw,
    rt_file_read_text_raw,
    rt_file_read_regular_no_follow_last_failure,
    rt_file_read_text_rv,
    rt_file_write_text,
    rt_file_copy,
    rt_file_remove,
    rt_file_size,
    rt_file_hash_sha256,
    rt_file_fsync,
    rt_dir_sync,
    rt_file_read_under_root_bytes, rt_file_open_under_root_read_v1,
    rt_file_write_under_root_bytes,
    rt_file_apply_under_root_posix_mode,
    rt_file_apply_under_root_mode_tagged_v1,
    rt_dir_is_root_owned_no_follow_tagged_v1,
    rt_file_read_root_owned_no_follow_bounded_tagged_v1,
    rt_file_fsync_cached,
    rt_file_lock,
    rt_file_unlock,
    rt_file_mmap_read_text,
    rt_file_mmap_len,
    rt_file_mmap_read_text_rv,
    rt_file_mmap_read_bytes,
    rt_file_mmap_read_bytes_rv,
    rt_file_read_text_at,
    rt_file_read_text_at_checked,
    rt_file_write_text_at,
    rt_file_write_text_at_cached,
    rt_file_write_text_at_cached_repeat,
    rt_mmap,
    rt_mmap_create,
    rt_munmap,
    rt_madvise,
    rt_msync,
    rt_getpid,
    rt_getppid,
    rt_parent_watchdog_start,
    rt_file_rename,
    rt_file_read_lines,
    rt_file_append_text,
    rt_file_read_bytes,
    rt_bytes_from_raw,
    rt_write_u32s_to_raw,
    rt_write_u32s_strided_to_raw,
    rt_write_u32s_to_raw_checksum,
    rt_write_fill_u32s_to_raw_checksum,
    rt_bytes_to_text,
    rt_tls_wire_from_bytes,
    rt_text_to_bytes,
    rt_file_write_bytes,
    rt_file_write_bytes_array,
    rt_file_atomic_write,
    rt_file_atomic_write_mode,
    rt_file_atomic_write_last_error,
    rt_file_atomic_write_bytes_array,
    rt_file_wrap_smf_dynlib,
    rt_file_extract_smf_dynlib,
    rt_file_move,
    // Directory ops
    rt_dir_create,
    rt_dir_list,
    rt_dir_remove,
    rt_file_find,
    rt_dir_glob,
    rt_dir_create_all,
    rt_dir_walk,
    rt_current_dir,
    rt_set_current_dir,
    rt_dir_remove_all,
    // Descriptor ops
    rt_file_open,
    rt_file_get_size,
    rt_file_close,
    // Path ops
    rt_path_basename,
    rt_path_dirname,
    rt_path_ext,
    rt_path_absolute,
    rt_path_separator,
    rt_path_stem,
    rt_path_relative,
    rt_path_join,
    rt_path_normalize,
    normalize_lexical_path,
    path_component,
};

// Re-export hash, TLS 1.3 HKDF/X25519, and Ed25519 seed-signing SFFI functions
pub use sffi::{
    rt_ed25519_sign_seed, rt_sha1_finish, rt_sha1_finish_base64, rt_sha1_finish_bytes, rt_sha1_free, rt_sha1_new,
    rt_sha1_reset, rt_sha1_write, rt_sha256, rt_sha256_finish, rt_sha256_finish_bytes, rt_sha256_free, rt_sha256_new,
    rt_sha256_reset, rt_sha256_write, rt_sha384_digest, rt_sha512_digest, rt_tls13_ed25519_sign,
    rt_tls13_hkdf_expand_into, rt_tls13_hkdf_expand_label, rt_tls13_hkdf_expand_label_client_app,
    rt_tls13_hkdf_expand_label_client_hs, rt_tls13_hkdf_expand_label_derived, rt_tls13_hkdf_expand_label_finished,
    rt_tls13_hkdf_expand_label_into, rt_tls13_hkdf_expand_label_iv, rt_tls13_hkdf_expand_label_key,
    rt_tls13_hkdf_expand_label_server_app, rt_tls13_hkdf_expand_label_server_hs, rt_tls13_hkdf_extract,
    rt_tls13_hkdf_extract_into, rt_tls13_sha256, rt_tls13_x25519_public_key, rt_tls13_x25519_shared_secret,
    rt_xxh3_128_text, rt_xxhash_finish, rt_xxhash_free, rt_xxhash_new, rt_xxhash_new_with_seed, rt_xxhash_reset,
    rt_xxhash_write,
};
pub use engine2d_simd_ops::{rt_simd_copy_row_u32, rt_simd_fill_row_u32};
pub use mlkem_simd_ops::{
    rt_mlkem_ntt_simd_backend, rt_mlkem_ntt_simd_batch, rt_mlkem_ntt_simd_hits,
    rt_mlkem_ntt_simd_observed_rvv_vlen_bits, rt_mlkem_ntt_simd_reset,
};

// Re-export atomic operations SFFI functions
pub use sffi::{
    rt_atomic_bool_compare_exchange, rt_atomic_bool_free, rt_atomic_bool_load, rt_atomic_bool_new,
    rt_atomic_bool_store, rt_atomic_bool_swap, rt_atomic_flag_clear, rt_atomic_flag_free, rt_atomic_flag_load,
    rt_atomic_flag_new, rt_atomic_flag_test_and_set, rt_atomic_int_compare_exchange, rt_atomic_int_fetch_add,
    rt_atomic_int_fetch_and, rt_atomic_int_fetch_or, rt_atomic_int_fetch_sub, rt_atomic_int_fetch_xor,
    rt_atomic_int_free, rt_atomic_int_load, rt_atomic_int_new, rt_atomic_int_store, rt_atomic_int_swap,
};

// Re-export doctest I/O SFFI functions
pub use doctest_io::{
    doctest_is_dir, doctest_is_file, doctest_path_contains, doctest_path_exists, doctest_path_has_extension,
    doctest_read_file, doctest_walk_directory,
};

// Re-export contract violation types and SFFI functions (CTR-050-054)
pub use contracts::{
    rt_contract_violation_free, rt_contract_violation_func_name, rt_contract_violation_kind,
    rt_contract_violation_message, rt_contract_violation_new, rt_is_contract_violation, ContractViolationKind,
    RuntimeContractViolation,
};

// Re-export GPU runtime SFFI functions
pub use gpu::{
    execute_kernel_1d,
    execute_kernel_3d,
    get_work_item_state,
    // Atomic operations (i64)
    rt_gpu_atomic_add_i64,
    // Atomic operations (u32)
    rt_gpu_atomic_add_u32,
    rt_gpu_atomic_and_i64,
    rt_gpu_atomic_and_u32,
    rt_gpu_atomic_cmpxchg_i64,
    rt_gpu_atomic_cmpxchg_u32,
    rt_gpu_atomic_max_i64,
    rt_gpu_atomic_max_u32,
    rt_gpu_atomic_min_i64,
    rt_gpu_atomic_min_u32,
    rt_gpu_atomic_or_i64,
    rt_gpu_atomic_or_u32,
    rt_gpu_atomic_sub_i64,
    rt_gpu_atomic_sub_u32,
    rt_gpu_atomic_xchg_i64,
    rt_gpu_atomic_xchg_u32,
    rt_gpu_atomic_xor_i64,
    rt_gpu_atomic_xor_u32,
    // Synchronization
    rt_gpu_barrier,
    // Work item identification
    rt_gpu_global_id,
    rt_gpu_global_size,
    rt_gpu_group_id,
    // Kernel launch
    rt_gpu_launch,
    rt_gpu_launch_1d,
    rt_gpu_local_id,
    rt_gpu_local_size,
    rt_gpu_mem_fence,
    rt_gpu_num_groups,
    // Shared memory
    rt_gpu_shared_alloc,
    rt_gpu_shared_reset,
    set_work_item_state,
    GpuKernelFn,
    // Types and utilities
    GpuWorkItemState,
};

// Re-export Vulkan GPU SFFI functions
#[cfg(feature = "vulkan")]
pub use gpu_vulkan::{
    // Device management
    rt_vk_available,
    // Buffer management
    rt_vk_buffer_alloc,
    rt_vk_buffer_download,
    rt_vk_buffer_free,
    rt_vk_buffer_upload,
    rt_vk_device_create,
    rt_vk_device_create_for_window,
    rt_vk_device_free,
    rt_vk_device_sync,
    // Kernel management
    rt_vk_kernel_compile,
    rt_vk_kernel_free,
    rt_vk_kernel_launch,
    rt_vk_kernel_launch_1d,
    // Graphics pipeline management
    rt_vk_framebuffer_create,
    rt_vk_framebuffer_create_for_swapchain,
    rt_vk_framebuffer_free,
    rt_vk_framebuffer_get_dimensions,
    rt_vk_graphics_pipeline_create,
    rt_vk_graphics_pipeline_free,
    rt_vk_render_pass_create_simple,
    rt_vk_render_pass_create_with_depth,
    rt_vk_render_pass_free,
    rt_vk_render_pass_get_color_format,
    rt_vk_shader_module_create,
    rt_vk_shader_module_free,
    // Image management
    rt_vk_image_create_2d,
    rt_vk_image_download,
    rt_vk_image_free,
    rt_vk_image_get_view,
    rt_vk_image_upload,
    rt_vk_sampler_create,
    rt_vk_sampler_free,
    // Command buffer management
    rt_vk_cmd_begin_render_pass,
    rt_vk_cmd_bind_index_buffer,
    rt_vk_cmd_bind_pipeline,
    rt_vk_cmd_bind_vertex_buffer,
    rt_vk_cmd_draw,
    rt_vk_cmd_draw_indexed,
    rt_vk_cmd_end_render_pass,
    rt_vk_cmd_set_scissor,
    rt_vk_cmd_set_viewport,
    rt_vk_command_buffer_begin,
    rt_vk_command_buffer_end,
    rt_vk_command_buffer_free,
    rt_vk_command_buffer_submit,
    // Error codes
    VulkanFfiError,
};

#[cfg(feature = "pytorch")]
pub use torch::{
    rt_torch_adam_new,
    rt_torch_adamw_new,
    rt_torch_adaptive_avg_pool2d,
    rt_torch_adaptive_max_pool2d,
    // Element-wise binary operations
    rt_torch_add,
    // Scalar operations
    rt_torch_add_scalar,
    rt_torch_arange,
    rt_torch_argmax,
    rt_torch_argmin,
    // Availability
    rt_torch_available,
    rt_torch_avg_pool2d,
    // Autograd - backward pass
    rt_torch_backward,
    rt_torch_batchnorm2d_forward,
    rt_torch_batchnorm2d_get_running_mean,
    rt_torch_batchnorm2d_get_running_var,
    // Neural Network Modules - BatchNorm
    rt_torch_batchnorm2d_new,
    rt_torch_bmm,
    rt_torch_cat,
    rt_torch_clone,
    rt_torch_conv2d_forward,
    // Neural Network Modules - Conv2d
    rt_torch_conv2d_new,
    // Data access
    rt_torch_copy_data_to_cpu,
    rt_torch_cross_entropy,
    rt_torch_cuda_available,
    rt_torch_cuda_device_count,
    rt_torch_cuda_memory_allocated,
    rt_torch_cuda_reset_peak_memory_stats,
    // Memory management
    rt_torch_cuda_synchronize,
    rt_torch_dataloader_free,
    // Data Loading - DataLoader
    rt_torch_dataloader_new,
    rt_torch_dataloader_next,
    rt_torch_dataloader_reset,
    rt_torch_dataset_free,
    rt_torch_dataset_get,
    rt_torch_dataset_len,
    rt_torch_detach,
    rt_torch_device,
    rt_torch_div,
    rt_torch_div_scalar,
    rt_torch_dropout,
    rt_torch_dropout_forward,
    // Neural Network Modules - Dropout
    rt_torch_dropout_new,
    rt_torch_dtype,
    rt_torch_elu,
    rt_torch_embedding_forward,
    rt_torch_embedding_from_pretrained,
    rt_torch_embedding_get_weight,
    // Neural Network Modules - Embedding
    rt_torch_embedding_new,
    // Comparison operations
    rt_torch_eq,
    rt_torch_exp,
    // Memory management
    rt_torch_free,
    rt_torch_ge,
    // Neural Network - advanced activations
    rt_torch_gelu,
    // Neural Network Modules - Global & Adaptive Pooling
    rt_torch_global_avg_pool2d,
    rt_torch_global_max_pool2d,
    // Autograd - gradient access
    rt_torch_grad,
    rt_torch_gru_forward,
    rt_torch_gru_new,
    rt_torch_gt,
    rt_torch_is_grad_enabled,
    rt_torch_is_leaf,
    rt_torch_item,
    rt_torch_kaiming_uniform_,
    // Neural Network - normalization & dropout
    rt_torch_layer_norm,
    rt_torch_layernorm_forward,
    rt_torch_layernorm_get_bias,
    rt_torch_layernorm_get_weight,
    // Neural Network Modules - LayerNorm
    rt_torch_layernorm_new,
    rt_torch_le,
    rt_torch_leaky_relu,
    rt_torch_linear_forward,
    rt_torch_linear_get_bias,
    rt_torch_linear_get_weight,
    // Neural Network Modules - Linear
    rt_torch_linear_new,
    rt_torch_log,
    rt_torch_log_softmax,
    rt_torch_lstm_forward,
    // Neural Network Modules - RNN (LSTM, GRU)
    rt_torch_lstm_new,
    rt_torch_lt,
    // Matrix operations
    rt_torch_matmul,
    // Reduction operations
    rt_torch_max,
    // Neural Network Modules - Pooling
    rt_torch_max_pool2d,
    rt_torch_mean,
    rt_torch_min,
    rt_torch_mish,
    // Neural Network Modules - Management
    rt_torch_module_free,
    // Neural Network - loss functions
    rt_torch_mse_loss,
    rt_torch_mul,
    rt_torch_mul_scalar,
    rt_torch_ne,
    rt_torch_nll_loss,
    // Neural Network - initialization
    rt_torch_normal_,
    rt_torch_numel,
    rt_torch_ones,
    rt_torch_optimizer_free,
    rt_torch_optimizer_get_lr,
    rt_torch_optimizer_set_lr,
    // Optimizers - operations
    rt_torch_optimizer_step,
    rt_torch_optimizer_zero_grad,
    rt_torch_permute,
    // Unary operations
    rt_torch_pow,
    rt_torch_randn,
    // Activation functions
    rt_torch_relu,
    rt_torch_requires_grad,
    // Shape operations
    rt_torch_reshape,
    rt_torch_retain_grad,
    rt_torch_scheduler_cosine_new,
    rt_torch_scheduler_exponential_new,
    rt_torch_scheduler_free,
    rt_torch_scheduler_plateau_new,
    // Learning Rate Schedulers - Operations
    rt_torch_scheduler_step,
    // Learning Rate Schedulers - Creation
    rt_torch_scheduler_step_new,
    rt_torch_scheduler_step_with_metric,
    // Autograd - advanced
    rt_torch_set_grad_enabled,
    // Autograd - gradient tracking
    rt_torch_set_requires_grad,
    // Optimizers - creation
    rt_torch_sgd_new,
    rt_torch_shallow_clone,
    // Metadata
    rt_torch_shape,
    rt_torch_sigmoid,
    rt_torch_silu,
    rt_torch_slice,
    rt_torch_softmax,
    rt_torch_softplus,
    rt_torch_sqrt,
    rt_torch_squeeze,
    rt_torch_stack,
    rt_torch_sub,
    rt_torch_sub_scalar,
    rt_torch_sum,
    rt_torch_tanh,
    rt_torch_tensor,
    rt_torch_tensor_from_data,
    // Data Loading - Dataset
    rt_torch_tensor_dataset_new,
    rt_torch_to_cpu,
    rt_torch_to_cuda,
    // Device operations
    rt_torch_to_device,
    rt_torch_transpose,
    rt_torch_uniform_,
    rt_torch_unsqueeze,
    rt_torch_xavier_uniform_,
    rt_torch_zero_grad,
    // Tensor creation
    rt_torch_zeros,
    // Error codes
    TorchFfiError,
};

// Re-export Ratatui TUI SFFI functions
#[cfg(feature = "ratatui-tui")]
pub use ratatui_tui::{
    // Cleanup
    ratatui_object_destroy,
    // Event handling
    ratatui_read_event,
    ratatui_read_event_timeout,
    // Rendering
    ratatui_render_textbuffer,
    ratatui_terminal_cleanup,
    ratatui_terminal_clear,
    // Terminal operations
    ratatui_terminal_new,
    ratatui_textbuffer_backspace,
    ratatui_textbuffer_get_text,
    ratatui_textbuffer_insert_char,
    // Text buffer operations
    ratatui_textbuffer_new,
    ratatui_textbuffer_newline,
    ratatui_textbuffer_set_text,
};

// Re-export networking SFFI functions
pub use net::{
    native_http_response_free,
    rt_event_loop_close,
    rt_event_loop_create,
    rt_event_loop_deregister,
    rt_event_loop_poll,
    rt_event_loop_poll_get_fd,
    rt_event_loop_poll_get_ready,
    rt_event_loop_poll_get_token,
    rt_event_loop_register,
    // HTTP functions
    native_http_send,
    native_tcp_accept,
    // TCP functions
    native_tcp_bind,
    native_tcp_close,
    native_tcp_connect,
    native_tcp_connect_timeout,
    native_tcp_flush,
    native_tcp_get_nodelay,
    native_tcp_peek,
    native_tcp_read,
    native_tcp_set_backlog,
    native_tcp_set_keepalive,
    native_tcp_set_nodelay,
    native_tcp_set_read_timeout,
    native_tcp_set_write_timeout,
    native_tcp_shutdown,
    native_tcp_write,
    rt_browser_http_job_cancel,
    rt_browser_http_job_free,
    rt_browser_http_job_poll,
    rt_browser_http_job_start,
    rt_browser_http_job_start_public_limited,
    rt_browser_http_job_take_error,
    rt_browser_http_job_take_response,
    rt_dns_lookup,
    rt_dns_lookup_cancel,
    rt_dns_lookup_poll,
    rt_dns_lookup_start,
    rt_dns_lookup_timeout_ms,
    rt_io_tcp_accept,
    rt_io_tcp_accept_timeout,
    rt_io_tcp_bind,
    rt_io_tcp_bind_fd,
    rt_io_tcp_close,
    rt_io_tcp_connect,
    rt_io_tcp_connect_poll,
    rt_io_tcp_connect_start,
    rt_io_tcp_connect_timeout,
    rt_io_tcp_drain_line,
    rt_io_tcp_flush,
    rt_io_tcp_probe_peer,
    rt_io_tcp_listen,
    rt_io_tcp_local_addr,
    rt_io_tcp_peer_addr,
    rt_io_tcp_read,
    rt_io_tcp_read_exact,
    rt_io_tcp_read_exact_len,
    rt_io_tcp_read_line,
    rt_io_tcp_set_nonblocking,
    rt_io_tcp_set_nodelay,
    rt_io_tcp_set_read_timeout,
    rt_io_tcp_set_reuseaddr,
    rt_io_tcp_set_reuseport,
    rt_io_tcp_set_write_timeout,
    rt_io_tcp_shutdown,
    rt_io_tcp_socket_create,
    rt_io_tcp_write,
    rt_io_tcp_write_text,
    rt_io_tcp_write_text_read_exact_len,
    // UDP functions
    native_udp_bind,
    native_udp_close,
    native_udp_connect,
    native_udp_get_broadcast,
    native_udp_get_ttl,
    native_udp_join_multicast_v4,
    native_udp_join_multicast_v6,
    native_udp_leave_multicast_v4,
    native_udp_leave_multicast_v6,
    native_udp_peek,
    native_udp_peek_from,
    native_udp_peer_addr,
    native_udp_recv,
    native_udp_recv_from,
    native_udp_send,
    native_udp_send_to,
    native_udp_set_broadcast,
    native_udp_set_multicast_loop,
    native_udp_set_multicast_ttl,
    native_udp_set_read_timeout,
    native_udp_set_ttl,
    native_udp_set_write_timeout,
    rt_io_udp_bind,
    rt_io_udp_close,
    rt_io_udp_connect,
    rt_io_udp_join_multicast,
    rt_io_udp_leave_multicast,
    rt_io_udp_local_addr,
    rt_io_udp_recv,
    rt_io_udp_recv_from,
    rt_io_udp_send,
    rt_io_udp_send_to,
    rt_io_udp_set_broadcast,
    rt_io_udp_set_multicast_loop,
    rt_io_udp_set_nonblocking,
    rt_io_udp_set_read_timeout,
    // Error types
    NetError,
};

pub use tls_engine::{
    rt_tls_engine_config_server, rt_tls_engine_config_client, rt_tls_engine_config_free,
    rt_tls_engine_new, rt_tls_engine_free, rt_tls_engine_feed,
    rt_tls_engine_take, rt_tls_engine_read, rt_tls_engine_write,
    rt_tls_engine_finish, rt_tls_engine_number, rt_tls_engine_name,
};

#[cfg(feature = "runtime-tls")]
pub use net::{
    rt_tls_client_close, rt_tls_client_connect, rt_tls_client_connect_address_with_sni_timeout,
    rt_tls_client_connect_with_sni, rt_tls_client_read_bytes_timeout_checked, rt_tls_client_read_checked,
    rt_tls_client_read_timeout_checked, tls_client_read_bytes_timeout,
    rt_tls_client_write, rt_tls_client_write_timeout, rt_tls_get_cipher_suite, rt_tls_get_negotiated_alpn,
    rt_tls_get_protocol_version, rt_tls_is_handshake_complete, rt_tls_server_accept, rt_tls_server_close_connection,
    rt_tls_server_create, rt_tls_server_create_from_der, rt_tls_server_create_on, rt_tls_server_read_checked,
    rt_tls_client_upgrade_tcp, rt_tls_server_shutdown, rt_tls_server_upgrade_tcp, rt_tls_server_write, rt_tls_server_write_bytes,
};

// Re-export file I/O SFFI functions - Mold-inspired optimizations
pub use file_io::{
    async_yield,
    // Async file loading (#1765-#1769)
    native_async_file_create,
    native_async_file_get_state,
    native_async_file_is_ready,
    native_async_file_start_loading,
    native_async_file_wait,
    native_copy_file_range,
    native_fadvise_dontneed,
    native_fadvise_random,
    // File I/O hints
    native_fadvise_sequential,
    native_fadvise_willneed,
    native_file_close,
    native_file_flush,
    native_file_read,
    native_file_seek,
    native_file_sync,
    native_file_write,
    // Standard file operations
    native_fs_open,
    // Memory-mapped file operations
    native_mmap_create,
    native_mmap_create_shared,
    native_mmap_read,
    native_mmap_unmap,
    // Path resolution and async primitives
    native_path_resolve,
    native_process_is_alive,
    native_process_kill,
    native_process_wait,
    // Zero-copy operations
    native_sendfile,
    // Process management with staging
    native_spawn_worker,
    sys_close,
    sys_file_exists,
    sys_file_size,
    sys_madvise,
    // Low-level system calls
    sys_mmap,
    sys_munmap,
    sys_open,
};

// Re-export SIMD vector operations
pub use simd::{
    rt_neighbor_load, rt_simd_detect_profile, rt_simd_has_avx, rt_simd_has_avx2, rt_simd_has_neon, rt_simd_has_rvv,
    rt_simd_has_sse, rt_simd_profile_name, rt_vec_abs, rt_vec_all, rt_vec_any, rt_vec_blend, rt_vec_ceil, rt_vec_clamp,
    rt_vec_extract, rt_vec_floor, rt_vec_fma, rt_vec_gather, rt_vec_load, rt_vec_masked_load, rt_vec_masked_store,
    rt_vec_max, rt_vec_max_vec, rt_vec_min, rt_vec_min_vec, rt_vec_product, rt_vec_recip, rt_vec_round, rt_vec_scatter,
    rt_vec_select, rt_vec_shuffle, rt_vec_sqrt, rt_vec_store, rt_vec_sum, rt_vec_with,
};
pub use numeric_kernels::{
    rt_numeric_active_simd_tier, rt_numeric_add_f32, rt_numeric_add_f64, rt_numeric_dot_f32, rt_numeric_dot_f64,
    rt_numeric_contains_u64, rt_numeric_fma_f32, rt_numeric_fma_f64, rt_numeric_max_f32, rt_numeric_min_f32,
    rt_numeric_mul_f32, rt_numeric_mul_f64, rt_numeric_sum_f32, rt_numeric_sum_f64, rt_numeric_xor_sum_u64,
};

// Phase 1 SIMD int bitwise/shift/arithmetic `#[no_mangle]` wrappers
// (rt_simd_{add,sub,mul,xor,and,or,shl,shr}_i32x{4,8}) were REMOVED
// 2026-09-07 as dead/wrong-ABI duplicates of the C implementations in
// runtime_simd_dispatch.c — see
// doc/08_tracking/bug/simple_runtime_cdylib_rt_simd_duplicate_symbol_2026-09-07.md.
// The private lane-kernel functions (`add_i32x4` etc.) are still used
// directly by `compiler/src/interpreter_extern/simd.rs` and are not
// re-exported here.

// Phase 2 (seed) SIMD byte SFFI symbol `rt_simd_add_u8x16` was REMOVED for
// the same reason (see above); `rt_simd_xor_u8x16` was never re-exported
// here either.

// Re-export Phase 2 SIMD AES round SFFI symbols. Unlike the removals above,
// these ARE the correct, RUNTIME_FUNCS-registered, actively-used ABI, so
// they stay; the C definitions of the same two names in
// runtime_simd_dispatch.c are weak-linked so these win when both are linked
// (see that file's SIMPLE_RUNTIME_RUST_PROVIDES_AES_ROUND_U8X16 gate).
pub use simd_aes_ops::{rt_simd_aes_round_last_u8x16, rt_simd_aes_round_u8x16};

// Phase 3 SIMD u64x2 + PCLMUL SFFI symbols (rt_simd_clmul_lo_u64,
// rt_simd_clmul_hi_u64, rt_simd_xor_u64x2) were REMOVED 2026-09-07 for the
// same dead/wrong-ABI reason as the Phase 1 symbols above.

// Re-export regex SFFI functions
pub use sffi::{
    sffi_regex_captures, sffi_regex_find, sffi_regex_find_all, sffi_regex_is_match, sffi_regex_replace,
    sffi_regex_replace_all, sffi_regex_split, sffi_regex_split_n,
};

// Re-export sandbox SFFI functions
pub use sffi::sandbox::{
    rt_sandbox_add_allowed_domain, rt_sandbox_add_blocked_domain, rt_sandbox_add_read_path, rt_sandbox_add_write_path,
    rt_sandbox_apply, rt_sandbox_cleanup, rt_sandbox_disable_network, rt_sandbox_get_cpu_time, rt_sandbox_get_fs_mode,
    rt_sandbox_get_memory, rt_sandbox_get_network_mode, rt_sandbox_is_configured, rt_sandbox_reset,
    rt_sandbox_set_cpu_time, rt_sandbox_set_fd_limit, rt_sandbox_set_fs_overlay, rt_sandbox_set_fs_readonly,
    rt_sandbox_set_fs_restricted, rt_sandbox_set_memory, rt_sandbox_set_network_allowlist,
    rt_sandbox_set_network_blocklist, rt_sandbox_set_thread_limit,
};

// Re-export diagram SFFI functions (for spec framework)
pub use diagram_sffi::{
    rt_diagram_clear, rt_diagram_disable, rt_diagram_enable, rt_diagram_free_string, rt_diagram_generate_arch,
    rt_diagram_generate_class, rt_diagram_generate_sequence, rt_diagram_is_enabled, rt_diagram_mark_architectural,
    rt_diagram_trace_method, rt_diagram_trace_method_with_args, rt_diagram_trace_return,
};

// Re-export screenshot SFFI functions (for spec framework)
pub use screenshot_sffi::{
    rt_screenshot_capture_after_terminal, rt_screenshot_capture_before_terminal, rt_screenshot_capture_count,
    rt_screenshot_clear_captures, rt_screenshot_clear_context, rt_screenshot_disable, rt_screenshot_enable,
    rt_screenshot_exists, rt_screenshot_free_string, rt_screenshot_get_output_dir, rt_screenshot_get_path,
    rt_screenshot_is_enabled, rt_screenshot_is_refresh, rt_screenshot_set_context, rt_screenshot_set_output_dir,
    rt_screenshot_set_refresh,
};
pub use screenshot_sffi::{CaptureType, ImageFormat};

// Re-export MonoioFuture types and SFFI functions
#[cfg(feature = "monoio-direct")]
pub use monoio_future::{
    rt_monoio_future_free, rt_monoio_future_get_async_state, rt_monoio_future_get_ctx, rt_monoio_future_get_io_handle,
    rt_monoio_future_get_operation_type, rt_monoio_future_get_result, rt_monoio_future_get_state,
    rt_monoio_future_is_pending, rt_monoio_future_is_ready, rt_monoio_future_new, rt_monoio_future_set_async_state,
    rt_monoio_future_set_error, rt_monoio_future_set_result, rt_monoio_is_pending, IoOperationType, MonoioFuture,
    FUTURE_STATE_ERROR, FUTURE_STATE_PENDING, FUTURE_STATE_READY, PENDING_MARKER,
};

// Re-export BDD SFFI functions (for native/SMF test execution)
pub use bdd_sffi::{
    rt_bdd_after_each, rt_bdd_before_each, rt_bdd_clear_state, rt_bdd_describe_end, rt_bdd_describe_start,
    rt_bdd_expect_eq, rt_bdd_expect_fail, rt_bdd_expect_truthy, rt_bdd_fail_rv, rt_bdd_format_results, rt_bdd_has_failure,
    rt_bdd_executed_total, rt_bdd_failed_total, rt_bdd_it_end, rt_bdd_it_start, rt_bdd_record_result, rt_bdd_note_skip, rt_bdd_skipped_count, rt_bdd_snapshot_results,
};

// ============================================================================
// Registry Cleanup Functions (for test isolation)
// ============================================================================

// Re-export individual registry clear functions
pub use hpcollections::hashmap::clear_hashmap_registry;
pub use hpcollections::hashset::clear_hashset_registry;
pub use hpcollections::btreemap::clear_btreemap_registry;
pub use hpcollections::btreeset::clear_btreeset_registry;
pub use sffi::clear_regex_cache;
pub use sffi::sync::clear_sync_registries;
pub use sffi::atomic::clear_atomic_registries;
pub use sffi::atomic::{rt_atomic_bool_fetch_and, rt_atomic_bool_fetch_not, rt_atomic_bool_fetch_or};
pub use sffi::hash::clear_hash_registries;
pub use sffi::concurrent::clear_concurrent_registries;
pub use net::clear_socket_registry;

// ============================================================================
// Global Variables (Module-level mutable state)
// ============================================================================

use std::sync::Mutex;
use std::collections::HashMap as StdHashMap;

#[cfg(test)]
pub(crate) fn runtime_env_registry_test_lock() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::OnceLock<std::sync::Mutex<()>> = std::sync::OnceLock::new();
    LOCK.get_or_init(|| std::sync::Mutex::new(()))
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

lazy_static::lazy_static! {
    static ref GLOBAL_VARIABLES: Mutex<StdHashMap<String, i64>> = Mutex::new(StdHashMap::new());
}

// NOTE: rt_global_get and rt_global_set have been removed.
// Global variables are now handled directly by Cranelift using GlobalLoad/GlobalStore
// instructions, which compile to native global variable access without runtime calls.

fn clear_global_variables() {
    GLOBAL_VARIABLES.lock().unwrap().clear();
}

/// Clear all runtime registries to prevent memory leaks between test runs.
/// This should be called before each test to ensure clean state.
pub fn clear_all_runtime_registries() {
    numeric_kernels::clear_numeric_kernel_provider_cache();
    collections::clear_collection_provider_cache();
    // The cached SIMPLE_SIMD_TIER override lives in the simd crate's host
    // config cache (cached per epoch since 2026-10-18; a per-call getenv was
    // an O(environ) scan on every kernel dispatch). Every registry clear must
    // reset it too or a tier-sensitive test sees a stale epoch.
    simple_simd::clear_host_cpu_config_cache();

    // Clear HP collections registries
    clear_hashmap_registry();
    clear_hashset_registry();
    clear_btreemap_registry();
    clear_btreeset_registry();

    // Clear regex cache
    clear_regex_cache();

    // Clear sync registries (condvar, thread-local)
    clear_sync_registries();

    // Clear atomic registries
    clear_atomic_registries();

    // Clear hash registries (sha1, sha256, xxhash)
    clear_hash_registries();

    // Clear concurrent data structure registries (arena, map, pool, queue, stack, tls)
    clear_concurrent_registries();

    // Clear socket registry (TCP, UDP)
    clear_socket_registry();

    // Clear actor registry
    actors::clear_actor_registry();

    // Clear heap allocation registry
    heap::clear_heap_allocation_registry();
    collections::reregister_short_string_cache();

    // Clear memory-mapped file registry
    file_io::clear_mmap_registry();

    // Clear global variables
    clear_global_variables();

    // Clear SFFI type registry
    rt_sffi_clear_registry();

    // Clear ratatui registry (if enabled)
    #[cfg(feature = "ratatui-tui")]
    ratatui_tui::clear_ratatui_registry();

    // Clear diagram state
    diagram_sffi::clear_diagram_data();

    // Clear screenshot captures
    screenshot_sffi::rt_screenshot_clear_captures();

    // Clear log state
    log_sffi::clear_log_state();
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
#[path = "mod_tests.rs"]
mod tests;
