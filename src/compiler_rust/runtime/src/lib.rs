// Allow warnings for incomplete features and SFFI code
#![allow(clippy::missing_safety_doc)]
#![allow(clippy::type_complexity)]
#![allow(clippy::not_unsafe_ptr_arg_deref)]
#![allow(clippy::fn_to_numeric_cast)]
#![allow(clippy::fn_to_numeric_cast_with_truncation)]
#![allow(improper_ctypes_definitions)]
#![allow(dead_code)]

include!(concat!(env!("OUT_DIR"), "/runtime_symbol_entries.rs"));

// Keep the selected provider linked into this crate's cdylib too: the
// generated symbol table takes its ABI addresses before the compiler links.
#[cfg(feature = "hosted-webgpu-provider")]
extern crate spl_hosted_runtime;

#[cfg(all(target_os = "macos", not(feature = "native-all-provider")))]
mod cocoa_dynload_owner;

// runtime_memory.c is always linked into the bootstrap runtime and provides
// the allocator used by struct lowering.  Some already-materialized generated
// symbol tables omitted this one provider even though they retained its paired
// receiver validator, which made the JIT demote an entire source module.  Add
// the real C entry at registration time so a cached/generated table cannot
// suppress the provider.
#[cfg(feature = "runtime-symbol-table")]
unsafe extern "C" {
    fn rt_struct_alloc(size: i64) -> *mut u8;
    fn rt_struct_alloc_typed(size: i64, type_id: i64) -> *mut u8;
    fn rt_struct_check_type(value: i64, expected_type_id: i64) -> i8;
    fn rt_struct_type_id(value: i64) -> i64;
}

#[cfg(feature = "runtime-symbol-table")]
static REGISTERED_RUNTIME_SYMBOL_ENTRIES: std::sync::OnceLock<Box<[simple_runtime_abi::RuntimeSymbolEntry]>> =
    std::sync::OnceLock::new();

#[cfg(feature = "runtime-symbol-table")]
fn static_runtime_symbol_entries() -> &'static [simple_runtime_abi::RuntimeSymbolEntry] {
    REGISTERED_RUNTIME_SYMBOL_ENTRIES
        .get_or_init(|| {
            let mut entries = RUNTIME_SYMBOL_ENTRIES.to_vec();
            for (name, ptr) in [
                ("rt_struct_alloc", rt_struct_alloc as *const u8),
                ("rt_struct_alloc_typed", rt_struct_alloc_typed as *const u8),
                ("rt_struct_check_type", rt_struct_check_type as *const u8),
                ("rt_struct_type_id", rt_struct_type_id as *const u8),
            ] {
                if !entries.iter().any(|entry| entry.name == name) {
                    entries.push(simple_runtime_abi::RuntimeSymbolEntry::new(name, ptr));
                }
            }
            entries.into_boxed_slice()
        })
        .as_ref()
}

// The build script consumes this scanner directly; include it in the library
// test target as well so its definition/prototype discrimination is executed.
#[cfg(test)]
mod runtime_export_scan;
mod runtime_signature_scan;

pub mod hir_core;
pub mod sandbox_exit;
mod oom;
pub mod loader;
pub mod aop;
pub mod async_runtime;
pub mod async_driver_sffi;
pub mod bytecode;
#[cfg(feature = "packaging-compression")]
pub mod compress;
pub mod concurrency;
pub mod concurrent;
pub mod coverage;
pub mod cache_daemon_host_authority_v1;
pub mod cache_daemon_process_v1;
pub mod cache_host_authority_v1;
pub mod fork_shared_heap_v1;
mod cuda_processing_buffer_probe;
pub mod cuda_runtime;
pub mod process_observation_v4_twins;
pub mod process_owned_twins;
pub mod process_tree_observation_v1;
pub mod debug;
pub mod directx_submission_twins;
pub mod d3d12_submission_twins;
pub mod executor;
pub mod cpu_topology;
pub mod fiber_identity;
pub mod gemm_runtime;
pub mod gpu_provider_twins;
pub mod optional_gpu_backfill_twins;
pub mod webgpu_backfill_twins;
pub mod gui_html_session_twins;
pub mod jit_sandbox_twins;
pub mod host_gpu_lane;
pub mod memory;
pub mod child_peak_rss;
pub mod mem_snapshot;
#[cfg(feature = "monoio-net")]
pub mod monoio_runtime;
#[cfg(feature = "monoio-net")]
pub mod monoio_tcp_v2;
#[cfg(feature = "monoio-net")]
pub mod monoio_thread;
#[cfg(feature = "monoio-net")]
pub mod monoio_udp_v2;
// Direct monoio integration (zero-overhead async I/O)
#[cfg(feature = "monoio-direct")]
pub mod monoio_buffer;
#[cfg(feature = "monoio-direct")]
pub mod monoio_direct;
#[cfg(feature = "monoio-direct")]
pub mod monoio_executor;
#[cfg(feature = "monoio-direct")]
pub mod monoio_waker;
#[cfg(feature = "vulkan")]
pub mod vulkan;
pub mod vulkan_create_device_retry;
pub mod vulkan_async_protocol;
pub mod vulkan_graphics_runtime;
pub mod metal_graphics_runtime;
pub mod x86_simd_probe;

/// Stable metadata queried by the core runtime before it admits this artifact
/// as a dynamically loaded GPU provider. Operation tables are backend-specific
/// and append-only; version 1 never passes RuntimeValue across the boundary.
#[no_mangle]
pub extern "C" fn rt_simple_gpu_provider_abi_version() -> i64 {
    1
}

#[no_mangle]
pub extern "C" fn rt_simple_gpu_provider_backend_bits() -> i64 {
    let mut bits = 0;
    if cfg!(feature = "cuda") {
        bits |= 1;
    }
    if cfg!(feature = "vulkan") {
        bits |= 2;
    }
    if cfg!(all(target_os = "macos", feature = "metal")) {
        bits |= 4;
    }
    bits
}

// Initialize runtime thread on first use
#[cfg(feature = "monoio-net")]
#[ctor::ctor]
fn init_monoio() {
    monoio_thread::init_runtime_thread();
}

#[cfg(feature = "runtime-symbol-table")]
#[ctor::ctor]
fn register_static_runtime_symbols_with_abi() {
    register_static_runtime_symbols();
}
pub mod parallel;
#[cfg(test)]
mod own_process_test;
pub mod phase_cell_wait;
pub mod packed_byte_adapters;
pub mod sdl_native_bridge;
pub mod winit_dlopen;
pub mod sandbox;
pub mod security_runtime;
/// UTF-8 slice-boundary audit (counting mode). See the module docs: this is
/// stage 1 of the mid-codepoint-slice rollout and is DEFAULT OFF.
pub mod text_slice_audit;
pub mod value;
pub mod file_view;
pub mod fd_stat_v1;

// Keep a small set of dynamic-loader exports alive only when static runtime
// symbol registration is enabled. Tiny standalone binaries do not need these
// roots, and retaining them defeats section GC in the minimal app lane.
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_DECISION_PROBE: extern "C" fn(u64, bool) = value::rt_decision_probe;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_CONDITION_PROBE: extern "C" fn(u64, u32, bool) = value::rt_condition_probe;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_PATH_PROBE: extern "C" fn(u64, u32) = value::rt_path_probe;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_RAW_U64_TO_STRING: extern "C" fn(i64) -> RuntimeValue = value::rt_raw_u64_to_string;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_RAW_F32_TO_STRING: extern "C" fn(f64) -> RuntimeValue = value::rt_raw_f32_to_string;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_STRING_SLICE_FRESH: extern "C" fn(RuntimeValue, i64, i64, i64) -> RuntimeValue =
    value::rt_string_slice_fresh;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_STRING_COUNT: extern "C" fn(RuntimeValue, RuntimeValue) -> i64 = value::rt_string_count;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_RAW_I64_TO_STRING: extern "C" fn(i64) -> RuntimeValue = value::rt_raw_i64_to_string;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_OPT_I64_TO_STRING: extern "C" fn(i64) -> RuntimeValue = value::rt_opt_i64_to_string;
#[used]
static SIMPLE_KEEP_RT_I64_TO_HEX: extern "C" fn(i64) -> RuntimeValue = value::rt_i64_to_hex;
#[used]
static SIMPLE_KEEP_RT_OPT_VALUE_TO_STRING: extern "C" fn(RuntimeValue) -> RuntimeValue = value::rt_opt_value_to_string;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_OPT_BOOL_TO_STRING: extern "C" fn(i64) -> RuntimeValue = value::rt_opt_bool_to_string;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_OPT_F64_TO_STRING: extern "C" fn(i64) -> RuntimeValue = value::rt_opt_f64_to_string;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_OPT_F64_VALUE_TO_STRING: extern "C" fn(RuntimeValue) -> RuntimeValue =
    value::rt_opt_f64_value_to_string;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_HEAP_REGISTRY_COUNT: extern "C" fn() -> i64 = value::heap::rt_heap_registry_count;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_DYN_TORCH_TENSOR_FROM_BITS_1D: extern "C" fn(*const i64, i64) -> u64 =
    rt_dyn_torch_tensor_from_bits_1d;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_PS_TORCH_TENSOR_FROM_BITS_1D: extern "C" fn(*const i64, i64) -> u64 =
    rt_ps_torch_tensor_from_bits_1d;

#[allow(clashing_extern_declarations)]
unsafe extern "C" {
    pub fn rt_pool_submit(entry: extern "C" fn(i64) -> i64, closure_ptr: i64) -> i64;
    pub fn rt_pool_join(handle: i64) -> i64;
    pub fn rt_pool_is_done(handle: i64) -> i64;
    pub fn rt_pool_set_parallelism(workers: i64) -> i64;
    pub fn rt_pool_get_parallelism() -> i64;
    pub fn rt_pool_uses_global_fifo_queue() -> i64;
    pub fn rt_pool_uses_work_stealing() -> i64;
    pub fn rt_pool_safepoint() -> i64;
    pub fn rt_pool_worker_active() -> i64;
    pub fn rt_pool_submitted_count() -> i64;
    pub fn rt_pool_completed_count() -> i64;
    pub fn rt_pool_pending_count() -> i64;
    pub fn rt_pool_busy_count() -> i64;
    pub fn rt_pool_blocked_count() -> i64;
    pub fn rt_pool_state_create_v1(capacity: i64) -> i64;
    pub fn rt_pool_state_try_submit_i64_v1(state: i64, entry: i64, input: i64) -> i64;
    pub fn rt_pool_state_try_submit_i64_kind_v1(state: i64, kind: i64, entry: i64, input: i64) -> i64;
    pub fn rt_pool_task_status_i64_v1(handle: i64) -> i64;
    pub fn rt_pool_task_join_i64_v1(handle: i64) -> i64;
    pub fn rt_pool_task_release_i64_v1(handle: i64) -> i64;
    pub fn rt_pool_state_close_v1(state: i64) -> i64;
    pub fn rt_pool_state_join_idle_v1(state: i64) -> i64;
    pub fn rt_pool_state_outstanding_v1(state: i64) -> i64;
    pub fn rt_pool_state_pending_v1(state: i64) -> i64;
    pub fn rt_pool_state_running_v1(state: i64) -> i64;
    pub fn rt_pool_state_completed_v1(state: i64) -> i64;
    pub fn rt_pool_state_destroy_v1(state: i64) -> i64;
}

#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_SUBMITTED_COUNT: unsafe extern "C" fn() -> i64 = rt_pool_submitted_count;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_COMPLETED_COUNT: unsafe extern "C" fn() -> i64 = rt_pool_completed_count;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_PENDING_COUNT: unsafe extern "C" fn() -> i64 = rt_pool_pending_count;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_BUSY_COUNT: unsafe extern "C" fn() -> i64 = rt_pool_busy_count;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_BLOCKED_COUNT: unsafe extern "C" fn() -> i64 = rt_pool_blocked_count;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_SAFEPOINT: unsafe extern "C" fn() -> i64 = rt_pool_safepoint;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_WORKER_ACTIVE: unsafe extern "C" fn() -> i64 = rt_pool_worker_active;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_CREATE: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_create_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_TRY_SUBMIT_I64: unsafe extern "C" fn(i64, i64, i64) -> i64 =
    rt_pool_state_try_submit_i64_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_TRY_SUBMIT_I64_KIND: unsafe extern "C" fn(i64, i64, i64, i64) -> i64 =
    rt_pool_state_try_submit_i64_kind_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_TASK_STATUS_I64: unsafe extern "C" fn(i64) -> i64 = rt_pool_task_status_i64_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_TASK_JOIN_I64: unsafe extern "C" fn(i64) -> i64 = rt_pool_task_join_i64_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_TASK_RELEASE_I64: unsafe extern "C" fn(i64) -> i64 = rt_pool_task_release_i64_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_CLOSE: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_close_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_JOIN_IDLE: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_join_idle_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_OUTSTANDING: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_outstanding_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_PENDING: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_pending_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_RUNNING: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_running_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_COMPLETED: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_completed_v1;
#[cfg(feature = "runtime-symbol-table")]
#[used]
static SIMPLE_KEEP_RT_POOL_STATE_DESTROY: unsafe extern "C" fn(i64) -> i64 = rt_pool_state_destroy_v1;

#[cfg(not(feature = "pytorch"))]
fn torch_runtime_library() -> Option<&'static libloading::Library> {
    use std::sync::OnceLock;
    static TORCH_RUNTIME: OnceLock<Option<&'static libloading::Library>> = OnceLock::new();

    TORCH_RUNTIME
        .get_or_init(|| {
            let mut paths = Vec::new();
            for name in ["SIMPLE_TORCH_RUNTIME_PATH", "SIMPLE_RUNTIME_PATH"] {
                if let Ok(value) = std::env::var(name) {
                    let trimmed = value.trim();
                    if !trimmed.is_empty() {
                        paths.push(trimmed.to_string());
                    }
                }
            }
            if let Some(sffi_paths) = std::env::var_os("SIMPLE_SFFI_PATH") {
                for dir in std::env::split_paths(&sffi_paths) {
                    paths.push(dir.join(torch_sffi_library_name()).to_string_lossy().into_owned());
                }
            }
            paths.push(default_runtime_library_name().to_string());
            for path in paths {
                if let Ok(lib) = unsafe { open_torch_runtime_library(&path) } {
                    return Some(Box::leak(Box::new(lib)));
                }
            }
            None
        })
        .as_ref()
        .copied()
}

#[cfg(all(not(feature = "pytorch"), unix))]
unsafe fn open_torch_runtime_library(path: &str) -> Result<libloading::Library, libloading::Error> {
    let lib = libloading::os::unix::Library::open(
        Some(std::ffi::OsStr::new(path)),
        libloading::os::unix::RTLD_LAZY | libloading::os::unix::RTLD_LOCAL,
    )?;
    Ok(lib.into())
}

#[cfg(all(not(feature = "pytorch"), not(unix)))]
unsafe fn open_torch_runtime_library(path: &str) -> Result<libloading::Library, libloading::Error> {
    libloading::Library::new(path)
}

#[cfg(not(feature = "pytorch"))]
fn torch_sffi_library_name() -> &'static str {
    #[cfg(target_os = "windows")]
    {
        "spl_torch.dll"
    }
    #[cfg(target_os = "macos")]
    {
        "libspl_torch.dylib"
    }
    #[cfg(not(any(target_os = "windows", target_os = "macos")))]
    {
        "libspl_torch.so"
    }
}

#[cfg(not(feature = "pytorch"))]
fn default_runtime_library_name() -> &'static str {
    #[cfg(target_os = "windows")]
    {
        "simple_runtime.dll"
    }
    #[cfg(target_os = "macos")]
    {
        "libsimple_runtime.dylib"
    }
    #[cfg(not(any(target_os = "windows", target_os = "macos")))]
    {
        "libsimple_runtime.so"
    }
}

#[cfg(not(feature = "pytorch"))]
#[no_mangle]
pub extern "C" fn rt_dyn_torch_tensor_from_bits_1d(data_bits_ptr: *const i64, data_len: i64) -> u64 {
    let Some(lib) = torch_runtime_library() else {
        return 0;
    };
    unsafe {
        let Ok(func) = lib.get::<unsafe extern "C" fn(*const i64, i64) -> u64>(b"rt_dyn_torch_tensor_from_bits_1d")
        else {
            return 0;
        };
        func(data_bits_ptr, data_len)
    }
}

#[cfg(feature = "pytorch")]
pub use value::torch::rt_dyn_torch_tensor_from_bits_1d;

#[cfg(not(feature = "pytorch"))]
#[no_mangle]
pub extern "C" fn rt_ps_torch_tensor_from_bits_1d(data_bits_ptr: *const i64, data_len: i64) -> u64 {
    rt_dyn_torch_tensor_from_bits_1d(data_bits_ptr, data_len)
}

#[cfg(feature = "pytorch")]
pub use value::torch::rt_ps_torch_tensor_from_bits_1d;

// Re-export executor types and functions
pub use executor::{
    configure_async_mode,
    configure_worker_count,
    executor,
    is_manual_mode,
    pending_count,
    poll_all,
    poll_one,
    // Executor SFFI functions
    rt_executor_get_mode,
    rt_executor_current_task_id,
    rt_executor_is_manual,
    rt_executor_pending_count,
    rt_executor_poll,
    rt_executor_poll_all,
    rt_executor_set_mode,
    rt_executor_set_workers,
    rt_executor_shutdown,
    rt_executor_start,
    rt_thread_available_parallelism,
    spl_thread_cpu_count,
    rt_thread_free,
    rt_thread_id,
    rt_thread_is_done,
    rt_thread_error,
    rt_thread_join,
    rt_thread_join_limited,
    rt_thread_sleep,
    // Isolated thread SFFI functions
    rt_thread_free_limited,
    rt_thread_get_violation_type,
    rt_thread_get_violation_value,
    rt_thread_id_limited,
    rt_thread_is_done_limited,
    rt_thread_error_limited,
    rt_thread_spawn_isolated,
    rt_thread_spawn_limited,
    rt_thread_spawn_limited_with_args,
    rt_thread_was_killed,
    rt_thread_yield,
    spawn,
    AsyncMode,
    FutureExecutor,
    Promise,
    PromiseState,
};

// Preserve the public `gc` module path for callers.
pub use memory::gc;
pub use memory::no_gc::NoGcAllocator;

/// ABI version exported for dynamic library loading.
///
/// This function is called by DynamicSymbolProvider to verify that the
/// loaded runtime library is compatible with the compiler/interpreter.
///
/// The version is encoded as: (major << 16) | minor
/// - major: Breaking changes (signature changes, removed symbols)
/// - minor: Additive changes (new symbols only)
#[no_mangle]
pub extern "C" fn simple_runtime_abi_version() -> u32 {
    simple_runtime_abi::AbiVersion::CURRENT.to_u32()
}

pub fn register_static_runtime_symbols() {
    #[cfg(feature = "runtime-symbol-table")]
    let _ = simple_runtime_abi::register_static_runtime_symbols(static_runtime_symbol_entries());
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_contains_vulkan_discard_command() {
    assert!(RUNTIME_SYMBOL_ENTRIES
        .iter()
        .any(|entry| entry.name == "rt_vulkan_discard_command" && !entry.ptr.is_null()));
}

#[cfg(all(test, feature = "runtime-symbol-table", target_os = "linux"))]
#[test]
fn runtime_symbol_table_contains_bootstrap_directory_provider() {
    assert!(RUNTIME_SYMBOL_ENTRIES
        .iter()
        .any(|entry| entry.name == "rt_dir_is_real_no_follow" && !entry.ptr.is_null()));
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_contains_scope_read_provider() {
    for name in [
        "rt_dict_scope_read_bound_v1",
        "rt_dict_scope_read_owner_v1",
        "rt_dict_scope_read_epoch_v1",
        "rt_dict_scope_read_meta_v1",
        "rt_dict_scope_read_slot_v1",
    ] {
        assert_eq!(RUNTIME_SYMBOL_ENTRIES.iter().filter(|entry| entry.name == name && !entry.ptr.is_null()).count(), 1, "{name}");
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_contains_processing_wire_helpers() {
    for name in [
        "rt_write_u32s_to_raw_checksum",
        "rt_write_u32s_strided_to_raw",
        "rt_write_fill_u32s_to_raw_checksum",
    ] {
        assert!(RUNTIME_SYMBOL_ENTRIES
            .iter()
            .any(|entry| entry.name == name && !entry.ptr.is_null()));
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_contains_monotonic_time() {
    let entry = RUNTIME_SYMBOL_ENTRIES
        .iter()
        .find(|entry| entry.name == "rt_time_now_monotonic_ms")
        .expect("monotonic-time provider must be registered");
    assert!(!entry.ptr.is_null());

    let now: extern "C" fn() -> i64 = unsafe { std::mem::transmute(entry.ptr) };
    let first = now();
    let second = now();
    assert!(first >= 0);
    assert!(second >= first);
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_contains_char_from_code() {
    let entry = RUNTIME_SYMBOL_ENTRIES
        .iter()
        .find(|entry| entry.name == "rt_char_from_code")
        .expect("char-from-code provider must be registered so the seed JIT does not de-JIT");
    assert!(!entry.ptr.is_null());
}

#[cfg(all(test, feature = "runtime-symbol-table", not(feature = "runtime-tls")))]
#[test]
fn runtime_symbol_table_excludes_disabled_tls_providers() {
    // `rt_tls_{new,get,set,...}` are unrelated thread-local-storage owners;
    // pin only the cfg-gated network transport surface from net_tls.rs.
    let transport_names = [
        "rt_tls_client_connect",
        "rt_tls_client_connect_with_sni",
        "rt_tls_client_connect_address_with_sni_timeout",
        "rt_tls_client_write",
        "rt_tls_client_read_checked",
        "rt_tls_client_write_timeout",
        "rt_tls_client_read_timeout_checked",
        "rt_tls_client_read_bytes_timeout_checked",
        "rt_tls_client_close",
        "rt_tls_get_protocol_version",
        "rt_tls_get_cipher_suite",
        "rt_tls_get_negotiated_alpn",
        "rt_tls_is_handshake_complete",
        "rt_tls_server_accept",
        "rt_tls_server_close_connection",
        "rt_tls_server_create",
        "rt_tls_server_create_from_der",
        "rt_tls_server_create_on",
        "rt_tls_server_read_checked",
        "rt_tls_server_shutdown",
        "rt_tls_server_upgrade_tcp",
        "rt_tls_client_upgrade_tcp",
        "rt_tls_server_write",
        "rt_tls_server_write_bytes",
    ];
    for name in transport_names {
        assert!(
            !RUNTIME_SYMBOL_ENTRIES.iter().any(|entry| entry.name == name),
            "cfg-disabled TLS transport provider leaked into the runtime table: {name}"
        );
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_typed_memory_contracts_dispatch() {
    fn entry(name: &str) -> *const u8 {
        RUNTIME_SYMBOL_ENTRIES
            .iter()
            .find(|entry| entry.name == name)
            .unwrap_or_else(|| panic!("{name} provider must be registered"))
            .ptr
    }

    let alloc: extern "C" fn(i64) -> *mut u8 = unsafe { std::mem::transmute(entry("rt_alloc")) };
    let write: extern "C" fn(i64, i64, i64) = unsafe { std::mem::transmute(entry("rt_ptr_write_i64")) };
    let read: extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(entry("rt_ptr_read_i64")) };
    let free: extern "C" fn(*mut u8) = unsafe { std::mem::transmute(entry("rt_free")) };

    let ptr = alloc(8);
    assert!(!ptr.is_null());
    write(ptr as i64, 0, 0x1234_5678);
    assert_eq!(read(ptr as i64, 0), 0x1234_5678);
    free(ptr);

    for name in ["rt_time_now_nanos", "rt_time_now_micros", "rt_time_now_unix_micros"] {
        let now: extern "C" fn() -> i64 = unsafe { std::mem::transmute(entry(name)) };
        assert!(now() >= 0, "{name} returned a negative timestamp");
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_atomic_contracts_dispatch() {
    fn entry(name: &str) -> *const u8 {
        RUNTIME_SYMBOL_ENTRIES
            .iter()
            .find(|entry| entry.name == name)
            .unwrap_or_else(|| panic!("{name} provider must be registered"))
            .ptr
    }

    let int_new: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(entry("rt_atomic_int_new")) };
    let int_add: extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(entry("rt_atomic_int_fetch_add")) };
    let int_load: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(entry("rt_atomic_int_load")) };
    let int_free: extern "C" fn(i64) = unsafe { std::mem::transmute(entry("rt_atomic_int_free")) };
    let int_handle = int_new(7);
    assert_ne!(int_handle, 0);
    assert_eq!(int_add(int_handle, 5), 7);
    assert_eq!(int_load(int_handle), 12);
    int_free(int_handle);

    let bool_new: extern "C" fn(bool) -> i64 = unsafe { std::mem::transmute(entry("rt_atomic_bool_new")) };
    let bool_swap: extern "C" fn(i64, bool) -> bool = unsafe { std::mem::transmute(entry("rt_atomic_bool_swap")) };
    let bool_free: extern "C" fn(i64) = unsafe { std::mem::transmute(entry("rt_atomic_bool_free")) };
    let bool_handle = bool_new(false);
    assert_ne!(bool_handle, 0);
    assert!(!bool_swap(bool_handle, true));
    assert!(bool_swap(bool_handle, false));
    bool_free(bool_handle);
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_signature_contracts_resolve_exact_providers() {
    for (name, expected) in [
        (
            "rt_rsa_sha256_verify_checked",
            value::sffi::signature::rt_rsa_sha256_verify_checked as *const u8,
        ),
        (
            "rt_ed25519_verify_checked",
            value::sffi::signature::rt_ed25519_verify_checked as *const u8,
        ),
        (
            "rt_ecdsa_p256_sign_checked",
            value::sffi::signature::rt_ecdsa_p256_sign_checked as *const u8,
        ),
    ] {
        let actual = RUNTIME_SYMBOL_ENTRIES
            .iter()
            .find(|entry| entry.name == name)
            .unwrap_or_else(|| panic!("{name} provider must be registered"))
            .ptr;
        assert_eq!(actual, expected, "{name} resolved to a different provider");
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_crypto_v2_contracts_resolve_exact_providers() {
    for (name, expected) in [
        (
            "rt_tls13_aes256_gcm_encrypt",
            value::rt_tls13_aes256_gcm_encrypt as *const u8,
        ),
        (
            "rt_tls13_aes256_gcm_decrypt",
            value::rt_tls13_aes256_gcm_decrypt as *const u8,
        ),
        (
            "rt_ssh_aes256_gcm_decrypt_packet_v2",
            value::rt_ssh_aes256_gcm_decrypt_packet_v2 as *const u8,
        ),
        (
            "rt_ed25519_verify_checked",
            value::sffi::signature::rt_ed25519_verify_checked as *const u8,
        ),
    ] {
        let actual = RUNTIME_SYMBOL_ENTRIES
            .iter()
            .find(|entry| entry.name == name)
            .unwrap_or_else(|| panic!("{name} provider must be registered"))
            .ptr;
        assert_eq!(actual, expected, "{name} resolved to a different provider");
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_tls13_ed25519_simd_row_contracts_resolve_exact_providers() {
    for (name, expected) in [
        ("rt_sha256", value::rt_sha256 as *const u8),
        ("rt_ed25519_sign_seed", value::rt_ed25519_sign_seed as *const u8),
        ("rt_tls13_ed25519_sign", value::rt_tls13_ed25519_sign as *const u8),
        ("rt_tls13_x25519_public_key", value::rt_tls13_x25519_public_key as *const u8),
        ("rt_tls13_x25519_shared_secret", value::rt_tls13_x25519_shared_secret as *const u8),
        ("rt_tls13_hkdf_extract", value::rt_tls13_hkdf_extract as *const u8),
        ("rt_tls13_hkdf_extract_into", value::rt_tls13_hkdf_extract_into as *const u8),
        ("rt_tls13_hkdf_expand_into", value::rt_tls13_hkdf_expand_into as *const u8),
        ("rt_tls13_hkdf_expand_label", value::rt_tls13_hkdf_expand_label as *const u8),
        ("rt_tls13_hkdf_expand_label_into", value::rt_tls13_hkdf_expand_label_into as *const u8),
        ("rt_tls13_hkdf_expand_label_derived", value::rt_tls13_hkdf_expand_label_derived as *const u8),
        ("rt_tls13_hkdf_expand_label_key", value::rt_tls13_hkdf_expand_label_key as *const u8),
        ("rt_tls13_hkdf_expand_label_iv", value::rt_tls13_hkdf_expand_label_iv as *const u8),
        ("rt_tls13_hkdf_expand_label_finished", value::rt_tls13_hkdf_expand_label_finished as *const u8),
        ("rt_tls13_hkdf_expand_label_client_hs", value::rt_tls13_hkdf_expand_label_client_hs as *const u8),
        ("rt_tls13_hkdf_expand_label_server_hs", value::rt_tls13_hkdf_expand_label_server_hs as *const u8),
        ("rt_tls13_hkdf_expand_label_client_app", value::rt_tls13_hkdf_expand_label_client_app as *const u8),
        ("rt_tls13_hkdf_expand_label_server_app", value::rt_tls13_hkdf_expand_label_server_app as *const u8),
        ("rt_simd_fill_row_u32", value::rt_simd_fill_row_u32 as *const u8),
        ("rt_simd_copy_row_u32", value::rt_simd_copy_row_u32 as *const u8),
    ] {
        let matches: Vec<_> = RUNTIME_SYMBOL_ENTRIES
            .iter()
            .filter(|entry| entry.name == name)
            .collect();
        assert_eq!(matches.len(), 1, "{name} must appear exactly once in RUNTIME_SYMBOL_ENTRIES");
        assert_eq!(matches[0].ptr, expected, "{name} resolved to a different provider");
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_file_lock_contracts_resolve_exact_providers() {
    for (name, expected) in [
        ("rt_file_lock", value::sffi::file_io::rt_file_lock as *const u8),
        ("rt_file_unlock", value::sffi::file_io::rt_file_unlock as *const u8),
        ("rt_file_lock_owned_acquire_v2", value::sffi::file_lock_owned_v2::rt_file_lock_owned_acquire_v2 as *const u8),
        ("rt_file_lock_owned_state_v2", value::sffi::file_lock_owned_v2::rt_file_lock_owned_state_v2 as *const u8),
        ("rt_file_lock_owned_release_v2", value::sffi::file_lock_owned_v2::rt_file_lock_owned_release_v2 as *const u8),
    ] {
        let actual = RUNTIME_SYMBOL_ENTRIES
            .iter()
            .find(|entry| entry.name == name)
            .unwrap_or_else(|| panic!("{name} provider must be registered"))
            .ptr;
        assert_eq!(actual, expected, "{name} resolved to a different provider");
    }
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_checked_offset_read_resolves_exact_provider() {
    let actual = RUNTIME_SYMBOL_ENTRIES
        .iter()
        .find(|entry| entry.name == "rt_file_read_text_at_checked")
        .expect("checked offset-read provider must be registered")
        .ptr;
    assert_eq!(actual, value::sffi::file_io::rt_file_read_text_at_checked as *const u8);
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_keeps_struct_allocator_and_receiver_validator_paired() {
    let allocator = static_runtime_symbol_entries()
        .iter()
        .find(|entry| entry.name == "rt_struct_alloc")
        .expect("struct allocator provider must be registered");
    let validator = static_runtime_symbol_entries()
        .iter()
        .find(|entry| entry.name == "rt_struct_receiver_valid")
        .expect("struct receiver validator provider must be registered");
    assert!(!allocator.ptr.is_null());
    assert!(!validator.ptr.is_null());

    let alloc: extern "C" fn(i64) -> *mut u8 = unsafe { std::mem::transmute(allocator.ptr) };
    let valid: extern "C" fn(i64, i64, i64) -> i8 = unsafe { std::mem::transmute(validator.ptr) };
    let realloc: extern "C" fn(*mut u8, i64) -> *mut u8 = unsafe {
        let entry = RUNTIME_SYMBOL_ENTRIES
            .iter()
            .find(|entry| entry.name == "rt_realloc")
            .expect("runtime realloc provider must be registered");
        std::mem::transmute(entry.ptr)
    };
    let free: extern "C" fn(*mut u8) = unsafe {
        let entry = RUNTIME_SYMBOL_ENTRIES
            .iter()
            .find(|entry| entry.name == "rt_free")
            .expect("runtime free provider must be registered");
        std::mem::transmute(entry.ptr)
    };

    let ptr = alloc(16);
    assert!(!ptr.is_null());
    let tagged = (ptr as i64) | 1;
    assert_eq!(valid(tagged, 0, 8), 1);
    assert_eq!(valid(tagged, 8, 8), 1);
    assert_eq!(valid(tagged, 9, 8), 0);
    assert_eq!(valid(9, 0, 8), 0);
    unsafe { ptr.write(0x5a) };
    let grown = realloc(ptr, 24);
    assert!(!grown.is_null());
    assert_eq!(valid(tagged, 0, 8), 0);
    let grown_tagged = (grown as i64) | 1;
    assert_eq!(valid(grown_tagged, 16, 8), 1);
    assert_eq!(unsafe { grown.read() }, 0x5a);
    free(grown);
    assert_eq!(valid(grown_tagged, 0, 8), 0);
}

#[cfg(all(test, feature = "runtime-symbol-table"))]
#[test]
fn runtime_symbol_table_contains_panic() {
    assert!(RUNTIME_SYMBOL_ENTRIES
        .iter()
        .any(|entry| entry.name == "rt_panic" && !entry.ptr.is_null()));
}

#[no_mangle]
pub extern "C" fn rt_memory_barrier() {
    std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
}

#[no_mangle]
pub extern "C" fn rt_load_barrier() {
    std::sync::atomic::fence(std::sync::atomic::Ordering::Acquire);
}

#[no_mangle]
pub extern "C" fn rt_store_barrier() {
    std::sync::atomic::fence(std::sync::atomic::Ordering::Release);
}

// CPU control-register / TLB primitives, implemented as host no-ops.
//
// These three are real instructions in the C runtimes (`runtime_native.c`,
// baremetal `runtime_minimal.c`) used by native/freestanding kernel builds.
// Under the interpreter there is no CR3 or TLB to touch: the kernel-memory
// integration specs (test/02_integration/os/) run PMM/VMM flows on the host
// and previously died here with "extern is declared in Simple but backed by
// no implementation". `rt_read_cr3` returns 0 — the current address space on
// the host is a fiction the specs never assert against.
#[no_mangle]
pub extern "C" fn rt_read_cr3() -> u64 {
    0
}

#[no_mangle]
pub extern "C" fn rt_write_cr3(_value: i64) {}

#[no_mangle]
pub extern "C" fn rt_invlpg(_addr: i64) {}

/// Optimization barrier for constant-time code -- returns its argument.
///
/// Contract: `extern fn rt_black_box(value: i64) -> i64`
/// (`src/os/crypto/scram_common.spl:17`; `src/lib/common/crypto/constant_time.spl:7`
/// spells the return `i64?`, which is a Simple-side nullability annotation
/// over the same raw-i64 C ABI -- cf. `extern fn rt_free(ptr: i64) -> i64?`
/// against `void rt_free(void*)`).
///
/// Semantically the identity function, but the optimizer must not be able
/// to see that: callers (`ct_eq`, HTTP Basic auth, SCRAM) XOR-accumulate a
/// difference and test it once, and without a barrier the compiler may
/// rewrite that into an early-exit branch, reintroducing exactly the
/// data-dependent timing the accumulate loop removes.
///
/// The C runtime defines this symbol WEAKLY (`runtime_native.c`, next to
/// `rt_memory_barrier`) so this strong definition wins in any link that
/// carries both -- same precedence rule as `rt_heap_live_bytes`.
#[no_mangle]
pub extern "C" fn rt_black_box(value: i64) -> i64 {
    std::hint::black_box(value)
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_read_u8(addr: i64) -> u8 {
    (addr as usize as *const u8).read_volatile()
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_read_u16(addr: i64) -> u16 {
    (addr as usize as *const u16).read_volatile()
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_read_u32(addr: i64) -> u32 {
    (addr as usize as *const u32).read_volatile()
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_read_u64(addr: i64) -> u64 {
    (addr as usize as *const u64).read_volatile()
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_write_u8(addr: i64, value: i64) {
    (addr as usize as *mut u8).write_volatile(value as u8);
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_write_u16(addr: i64, value: i64) {
    (addr as usize as *mut u16).write_volatile(value as u16);
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_write_u32(addr: i64, value: i64) {
    (addr as usize as *mut u32).write_volatile(value as u32);
}

#[no_mangle]
pub unsafe extern "C" fn rt_volatile_write_u64(addr: i64, value: i64) {
    (addr as usize as *mut u64).write_volatile(value as u64);
}

#[cfg(test)]
mod volatile_tests {
    use super::*;

    #[test]
    fn volatile_integer_round_trip() {
        unsafe {
            let mut v8 = 0u8;
            let mut v16 = 0u16;
            let mut v32 = 0u32;
            let mut v64 = 0u64;
            rt_volatile_write_u8((&mut v8 as *mut u8) as i64, 0x12);
            rt_volatile_write_u16((&mut v16 as *mut u16) as i64, 0x1234);
            rt_volatile_write_u32((&mut v32 as *mut u32) as i64, 0x12345678);
            rt_volatile_write_u64((&mut v64 as *mut u64) as i64, 0x123456789abcdef0);
            assert_eq!(rt_volatile_read_u8((&v8 as *const u8) as i64), 0x12);
            assert_eq!(rt_volatile_read_u16((&v16 as *const u16) as i64), 0x1234);
            assert_eq!(rt_volatile_read_u32((&v32 as *const u32) as i64), 0x12345678);
            assert_eq!(rt_volatile_read_u64((&v64 as *const u64) as i64), 0x123456789abcdef0);
        }
    }
}

pub use security_runtime::{
    rt_security_audit_events, rt_security_audit_failure, rt_security_audit_start, rt_security_audit_success,
    rt_security_enter_gate, rt_security_enter_sandbox, rt_security_exit_gate, rt_security_exit_sandbox,
    rt_security_gate_depth, rt_security_last_audit_id, rt_security_last_gate_id, rt_security_last_policy_id,
    rt_security_last_sandbox_backend_id, rt_security_last_sandbox_capability_handles, rt_security_last_sandbox_id,
    rt_security_last_sandbox_capability_allowed, rt_security_load_registry_sdn, rt_security_loaded_registry_entries,
    rt_security_policy_allowed, rt_security_policy_checks, rt_security_register_policy, rt_security_register_sandbox,
    rt_security_require_policy, rt_security_reset_counters, rt_security_sandbox_capability_allowed,
    rt_security_sandbox_capability_denials, rt_security_sandbox_registered, rt_security_host_import_allowed,
    rt_security_last_host_import_allowed, rt_security_host_import_denials,
};

pub use fiber_identity::{rt_fiber_current_task_id, rt_fiber_enter_task_id, rt_fiber_exit_task_id};

#[no_mangle]
pub extern "C" fn rt_sleep_ms(milliseconds: i64) {
    rt_thread_sleep(milliseconds);
}

// Re-export runtime value types for codegen
pub use value::{
    HeapHeader, HeapObjectType, RuntimeArray, RuntimeChannel, RuntimeClosure, RuntimeEnum, RuntimeObject,
    RuntimeShared, RuntimeString, RuntimeTuple, RuntimeUnique, RuntimeValue, RuntimeWeak,
};

// Re-export the seed-JIT lane flag for the driver (set around JIT main execution)
pub use value::{rt_is_jit_runtime, rt_set_jit_runtime};

// Re-export async runtime scheduler SFFI functions
pub use async_runtime::{
    rt_async_current_task_id, rt_async_poll_tasks, rt_async_run_until_complete, rt_async_schedule_await,
    rt_async_spawn, rt_async_spawn_task, AsyncScheduler,
};

/// Return the active runtime task id for the current thread.
///
/// FutureExecutor task identity is preferred over fiber identity because
/// executor tasks can host fiber runtimes. Fiber identity is preferred over
/// cooperative async scheduler identity because fibers can host scheduler
/// polling. A value of 0 means no runtime task identity is active on this
/// thread.
#[no_mangle]
pub extern "C" fn rt_current_task_id() -> i64 {
    let executor_task_id = executor::rt_executor_current_task_id();
    if executor_task_id != 0 {
        return executor_task_id;
    }
    let fiber_task_id = fiber_identity::rt_fiber_current_task_id();
    if fiber_task_id != 0 {
        return fiber_task_id;
    }
    async_runtime::rt_async_current_task_id()
}

// Re-export AOP runtime SFFI functions
pub use aop::{rt_aop_invoke_around, rt_aop_proceed, AopAroundFn, AopTargetFn, ProceedContext};

#[cfg(test)]
mod task_identity_tests {
    use super::*;

    #[test]
    fn unified_current_task_id_defaults_to_zero() {
        assert_eq!(rt_current_task_id(), 0);
    }

    #[test]
    fn unified_current_task_id_uses_fiber_identity() {
        let previous = rt_fiber_enter_task_id(123);
        assert_eq!(previous, 0);
        assert_eq!(rt_current_task_id(), 123);
        rt_fiber_exit_task_id(previous);
        assert_eq!(rt_current_task_id(), 0);
    }
}

// Re-export runtime SFFI functions for codegen
pub use value::{
    // Doctest I/O operations
    doctest_is_dir,
    doctest_is_file,
    doctest_path_contains,
    doctest_path_exists,
    doctest_path_has_extension,
    doctest_read_file,
    doctest_walk_directory,
    // Actor operations
    rt_actor_id,
    rt_actor_is_alive,
    rt_actor_join,
    rt_actor_recv,
    rt_actor_send,
    rt_actor_spawn,
    rt_actor_stop,
    rt_actor_try_send,
    // Raw memory allocation (zero-cost struct support)
    rt_alloc,
    // Array operations
    rt_array_all,
    rt_array_any,
    rt_array_data_ptr,
    rt_array_data_ptr_text,
    rt_array_each,
    rt_array_filter,
    rt_array_find,
    rt_array_map,
    rt_array_reduce,
    // Receiver-polymorphic map (array or Option). See rt_map.
    rt_map,
    rt_array_header_ptr,
    rt_array_get,
    rt_array_get_i64_raw,
    rt_array_get_text,
    rt_array_len,
    rt_arm_array_get_byte_u32,
    rt_arm_array_len_u32,
    rt_array_new,
    rt_array_pop,
    rt_array_push,
    rt_array_push_i64_raw,
    rt_array_set_len_known,
    rt_array_set_len_known_text,
    rt_array_set,
    rt_array_set_text,
    rt_collection_set,
    rt_typed_bytes_u8_push,
    rt_typed_bytes_u8_data_at,
    rt_array_is_byte_packed,
    rt_typed_words_u32_at,
    rt_typed_words_u32_data_at,
    rt_typed_words_u32_push,
    rt_typed_words_u32_push_known_data_at,
    rt_typed_words_u32_push_known_at,
    rt_typed_words_u32_store_known_data_at,
    rt_typed_words_u32_unchecked,
    rt_typed_words_u64_at,
    rt_typed_words_u64_data_at_checked,
    rt_typed_words_u64_data_at,
    rt_typed_words_u64_push,
    rt_typed_words_u64_push_known_data_at,
    rt_typed_words_u64_push_known_at,
    rt_typed_words_u64_raw_data_at,
    rt_typed_words_u64_store_known_data_at,
    rt_typed_words_u64_unchecked,
    // Channel operations
    rt_channel_close,
    rt_channel_free,
    rt_channel_id,
    rt_channel_is_closed,
    rt_channel_new,
    rt_channel_new_bounded,
    rt_channel_recv,
    rt_channel_recv_checked,
    rt_channel_recv_timeout,
    rt_channel_send,
    rt_channel_send_checked,
    rt_channel_try_recv,
    rt_channel_try_recv_checked,
    // Closure operations
    rt_closure_borrows_text, rt_closure_new_text_borrow, rt_closure_boundary_facts,
    rt_closure_func_ptr,
    rt_closure_set_boundary_facts,
    rt_closure_get_capture,
    rt_closure_new,
    rt_closure_release,
    rt_closure_release_fresh,
    rt_closure_unscoped,
    rt_closure_retain,
    rt_closure_set_capture,
    // Dict operations
    rt_dict_copy,
    rt_dict_entries,
    rt_dict_get,
    rt_dict_get_i64_raw,
    rt_dict_len,
    rt_dict_new,
    rt_dict_set,
    rt_dict_set_i64_raw,
    rt_dict_scope_read_bound_v1,
    rt_dict_scope_read_owner_v1,
    rt_dict_scope_read_epoch_v1,
    rt_dict_scope_read_meta_v1,
    rt_dict_scope_read_slot_v1,
    // Enum operations
    rt_enum_check_discriminant,
    rt_enum_check_variant,
    rt_try_is_absent,
    rt_enum_discriminant,
    rt_enum_id,
    rt_enum_new,
    rt_enum_new_none,
    rt_enum_new_raw_f64,
    rt_is_none_variant,
    rt_enum_register_name,
    rt_enum_register_raw_f64_payload,
    rt_enum_register_renderer,
    rt_struct_register_any_renderer,
    rt_enum_payload,
    rt_enum_payload_tagged,
    rt_enum_box_free,
    rt_option_release_local,
    rt_enum_release_fresh,
    rt_float_release_fresh,
    rt_float_release_fresh_unless_returned,
    rt_float_unscoped_token,
    rt_num_box_rc_share_fresh,
    rt_num_box_rc_retain,
    rt_num_box_rc_release,
    rt_option_float_bits,
    rt_option_float_pack,
    rt_option_float_tag,
    rt_option_float_tagged,
    rt_float_option_release_word,
    rt_box_flat_i64_option_for_any,
    rt_box_flat_bool_option_for_any,
    rt_box_flat_f64_option_for_any,
    rt_box_tagged_option_for_any,
    rt_free,
    // Memory operations (raw pointer)
    rt_memcpy,
    rt_memset,
    // Future operations
    rt_future_all,
    rt_future_await,
    rt_future_get_result,
    rt_future_is_ready,
    rt_future_new,
    rt_future_race,
    rt_future_reject,
    rt_future_resolve,
    // Generator operations
    rt_generator_get_ctx,
    rt_generator_get_state,
    rt_generator_load_slot,
    rt_generator_mark_done,
    rt_generator_new,
    rt_generator_next,
    rt_generator_set_state,
    rt_generator_store_slot,
    // Generic collection operations
    rt_array_new_with_cap_u64,
    rt_byte_array_new,
    rt_byte_array_new_len,
    rt_byte_array_from_hex,
    rt_array_from_hex_bytes,
    rt_bytes_u32_le_at,
    rt_bytes_u64_le_at,
    rt_array_u8_index_checked,
    rt_bytes_u8_at,
    rt_bytes_u8_set,
    rt_typed_words_u32_set,
    rt_typed_words_u64_set,
    rt_typed_words_i64_at,
    rt_typed_words_i64_push,
    rt_typed_words_i64_set,
    rt_typed_words_byte_write_trap,
    rt_trap_index_oob,
    rt_trap_div_zero,
    rt_trap_negative_exponent,
    rt_array_new_with_cap_f64,
    rt_typed_f64_at,
    rt_typed_f64_push,
    rt_typed_f64_set,
    rt_array_concat_checked, rt_float_array_extend, rt_float_array_numeric_input,
    rt_typed_f64_store_type_trap,
    rt_for_iterable,
    rt_index_get,
    rt_get,
    rt_index_set,
    // Object operations
    rt_object_class_id,
    rt_object_field_count,
    rt_object_field_get,
    rt_object_field_set,
    rt_object_new,
    rt_ptr_read_i64,
    rt_ptr_read_u8,
    rt_ptr_to_value,
    rt_ptr_write_bytes_raw_shim,
    rt_ptr_write_i32,
    rt_ptr_write_i64,
    rt_ptr_write_u8,
    // Shared pointer operations
    rt_shared_clone,
    rt_shared_downgrade,
    rt_shared_get,
    rt_shared_needs_trace,
    rt_shared_new,
    rt_shared_ref_count,
    rt_shared_release,
    rt_slice,
    rt_slice_text_bytes,
    rt_string_count,
    rt_string_slice_fresh,
    // String operations
    rt_any_add,
    rt_tagged_add,
    rt_transient_array_scope_state_v1,
    rt_cstring_to_text,
    rt_string_byte_at,
    rt_string_char_code_at,
    rt_string_index_char,
    rt_string_concat,
    rt_string_data,
    rt_string_eq,
    rt_string_len,
    rt_string_new,
    rt_string_new_literal,
    // Tuple operations
    rt_tuple_get,
    rt_tuple_len,
    rt_tuple_new,
    rt_tuple_set,
    // Unique pointer operations
    rt_unique_free,
    rt_unique_get,
    rt_unique_needs_trace,
    rt_unique_new,
    rt_unique_set,
    // ML-KEM NTT SIMD operations (portable scalar fallback in Rust seed)
    rt_mlkem_ntt_simd_backend,
    rt_mlkem_ntt_simd_batch,
    rt_mlkem_ntt_simd_hits,
    rt_mlkem_ntt_simd_observed_rvv_vlen_bits,
    rt_mlkem_ntt_simd_reset,
    // Value extraction
    rt_value_as_bool,
    rt_value_as_float,
    rt_value_as_int,
    rt_value_as_int_wide,
    rt_value_as_u64,
    // Value creation
    rt_value_bool,
    rt_value_float,
    rt_value_int,
    rt_value_u64,
    rt_value_u64_compact,
    rt_value_is_u64,
    rt_value_unit,
    rt_value_is_unit,
    rt_unit_type_id,
    rt_unit_inner,
    // Value type checking
    rt_value_is_array,
    rt_value_is_bool,
    rt_value_is_float,
    rt_value_is_heap,
    rt_value_is_int,
    rt_value_is_nil,
    rt_value_nil,
    rt_value_to_ptr,
    rt_value_truthy,
    // Tag-aware UnboxInt decode used by compiled code (wide-int aware)
    rt_value_unbox_int,
    // Wait operation
    rt_wait,
    // Weak pointer operations
    rt_weak_free,
    rt_weak_is_valid,
    rt_weak_new,
    rt_weak_upgrade,
};

// Re-export RuntimeDict struct
pub use value::RuntimeDict;
pub use value::sffi::rt_provider_query_v1_call;
pub use value::rt_raw_u64_to_string;
pub use value::rt_raw_f32_to_string;
pub use value::rt_raw_i64_to_string;
pub use value::rt_opt_i64_to_string;
pub use value::rt_i64_to_hex;
pub use value::rt_opt_value_to_string;
pub use value::rt_opt_bool_to_string;
pub use value::rt_opt_f64_to_string;
pub use value::rt_opt_f64_value_to_string;

// Re-export network SFFI functions used by compiled host SMFs.
pub use value::{
    native_tcp_accept, native_tcp_bind, native_tcp_close, native_tcp_connect, native_tcp_connect_timeout,
    native_tcp_flush, native_tcp_get_nodelay, native_tcp_peek, native_tcp_read, native_tcp_set_backlog,
    native_tcp_set_keepalive, native_tcp_set_nodelay, native_tcp_set_read_timeout, native_tcp_set_write_timeout,
    native_tcp_shutdown, native_tcp_write, rt_io_tcp_accept, rt_io_tcp_accept_timeout, rt_io_tcp_bind, rt_io_tcp_close,
    rt_browser_http_job_cancel, rt_browser_http_job_free, rt_browser_http_job_poll, rt_browser_http_job_start,
    rt_browser_http_job_start_public_limited, rt_browser_http_job_take_error, rt_browser_http_job_take_response,
    rt_dns_lookup, rt_dns_lookup_cancel, rt_dns_lookup_poll, rt_dns_lookup_start, rt_dns_lookup_timeout_ms,
    rt_io_tcp_connect, rt_io_tcp_connect_poll, rt_io_tcp_connect_start, rt_io_tcp_connect_timeout,
    rt_io_tcp_drain_line, rt_io_tcp_flush,
    rt_io_tcp_probe_peer,
    rt_io_tcp_local_addr, rt_io_tcp_peer_addr, rt_io_tcp_read, rt_io_tcp_read_exact, rt_io_tcp_read_exact_len,
    rt_io_tcp_read_line, rt_io_tcp_set_nodelay, rt_io_tcp_set_read_timeout, rt_io_tcp_set_write_timeout,
    rt_io_tcp_shutdown, rt_io_tcp_write, rt_io_tcp_write_text, rt_io_tcp_write_text_read_exact_len, rt_io_udp_bind,
    rt_io_udp_close, rt_io_udp_connect, rt_io_udp_local_addr, rt_io_udp_recv, rt_io_udp_recv_from, rt_io_udp_send,
    rt_io_udp_send_to, rt_io_udp_set_broadcast, rt_io_udp_set_nonblocking, rt_io_udp_set_read_timeout,
};

pub use value::{
    rt_tls_engine_config_server, rt_tls_engine_config_client, rt_tls_engine_config_free,
    rt_tls_engine_new, rt_tls_engine_free, rt_tls_engine_feed,
    rt_tls_engine_take, rt_tls_engine_read, rt_tls_engine_write,
    rt_tls_engine_finish, rt_tls_engine_number, rt_tls_engine_name,
};

#[cfg(feature = "runtime-tls")]
pub use value::{
    rt_tls_client_close, rt_tls_client_connect, rt_tls_client_connect_with_sni,
    rt_tls_client_connect_address_with_sni_timeout, rt_tls_client_read_bytes_timeout_checked, rt_tls_client_read_checked,
    rt_tls_client_read_timeout_checked,
    rt_tls_client_write, rt_tls_client_write_timeout, rt_tls_get_cipher_suite, rt_tls_get_negotiated_alpn,
    rt_tls_get_protocol_version, rt_tls_is_handshake_complete, rt_tls_server_accept, rt_tls_server_close_connection,
    rt_tls_server_create, rt_tls_server_create_from_der, rt_tls_server_create_on, rt_tls_server_read_checked, rt_tls_server_shutdown,
    rt_tls_client_upgrade_tcp, rt_tls_server_upgrade_tcp, rt_tls_server_write, rt_tls_server_write_bytes,
};

// Re-export contract violation types and SFFI functions (CTR-050-054)
pub use value::{
    rt_contract_violation_free, rt_contract_violation_func_name, rt_contract_violation_kind,
    rt_contract_violation_message, rt_contract_violation_new, rt_is_contract_violation, ContractViolationKind,
    RuntimeContractViolation,
};

// Re-export incremental string builder SFFI functions (bug
// rt_string_concat_quadratic_2026-06-12: O(1) amortized push instead of O(n^2)
// acc = acc + piece accumulation).
pub use value::string_builder::{
    rt_string_builder_finish, rt_string_builder_free, rt_string_builder_len, rt_string_builder_new,
    rt_string_builder_push,
};

// Re-export GPU runtime SFFI functions
pub use value::{
    execute_kernel_1d,
    execute_kernel_3d,
    get_work_item_state,
    // GPU atomic operations (i64)
    rt_gpu_atomic_add_i64,
    // GPU atomic operations (u32)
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
    // GPU synchronization
    rt_gpu_barrier,
    // GPU work item identification
    rt_gpu_global_id,
    rt_gpu_global_size,
    rt_gpu_group_id,
    // GPU kernel launch
    rt_gpu_launch,
    rt_gpu_launch_1d,
    rt_gpu_local_id,
    rt_gpu_local_size,
    rt_gpu_mem_fence,
    rt_gpu_num_groups,
    // GPU shared memory
    rt_gpu_shared_alloc,
    rt_gpu_shared_reset,
    set_work_item_state,
    GpuKernelFn,
    // GPU types and utilities
    GpuWorkItemState,
};

// Re-export CUDA runtime types and SFFI functions
pub use cuda_runtime::{
    get_device_count, rt_cuda_available, rt_cuda_device_count, rt_cuda_init, CudaDevice, CudaDevicePtr, CudaError,
    CudaKernel, CudaModule, CudaResult,
};

// Re-export Vulkan runtime types and functions
#[cfg(feature = "vulkan")]
pub use vulkan::{
    // Utility functions
    is_available as vulkan_is_available,
    BufferUsage,
    ComputePipeline,
    StagingBuffer,
    VulkanBuffer,
    // Core types
    VulkanDevice,
    // Error types
    VulkanError,
    VulkanInstance,
    VulkanPhysicalDevice,
    VulkanResult,
};

// Re-export Vulkan SFFI functions
#[cfg(feature = "vulkan")]
pub use value::{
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
    // Error codes
    VulkanFfiError,
};

// Re-export Ratatui TUI SFFI functions
#[cfg(feature = "ratatui-tui")]
pub use value::{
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

// Re-export CPU parallel runtime SFFI functions (Rayon backend)
pub use parallel::{
    // Atomic operations
    rt_par_atomic_add_i64,
    rt_par_atomic_cmpxchg_i64,
    rt_par_atomic_i64_is_lock_free,
    rt_par_atomic_load_i64,
    rt_par_atomic_max_i64,
    rt_par_atomic_min_i64,
    rt_par_atomic_sub_i64,
    rt_par_atomic_xchg_i64,
    // Synchronization
    rt_par_barrier,
    // Work item identification
    rt_par_global_id,
    rt_par_global_size,
    rt_par_group_id,
    rt_par_launch,
    // Kernel launch
    rt_par_launch_1d,
    rt_par_local_id,
    rt_par_local_size,
    rt_par_mem_fence,
    rt_par_num_groups,
    // Shared memory
    rt_par_shared_alloc,
    rt_par_shared_reset,
    // Kernel context
    KernelContext,
    KernelFn,
};

// Re-export 32-bit phase-cell futex/parking primitives
pub use phase_cell_wait::{rt_phase_cell_wait_u32_v1, rt_phase_cell_wake_v1};

// Re-export coverage instrumentation types and SFFI functions
pub use coverage::{
    rt_coverage_clear, rt_coverage_condition_probe, rt_coverage_decision_probe, rt_coverage_dump_sdn,
    rt_coverage_dump_sdn_cstr, rt_coverage_enabled, rt_coverage_free_sdn, rt_coverage_path_finalize,
    rt_coverage_path_probe, CoverageData,
};

// Re-export debug SFFI functions
pub use debug::{
    rt_debug_add_breakpoint, rt_debug_continue, rt_debug_current_file, rt_debug_current_line, rt_debug_is_active,
    rt_debug_list_breakpoints, rt_debug_locals, rt_debug_pause, rt_debug_remove_all_breakpoints,
    rt_debug_remove_breakpoint, rt_debug_set_active, rt_debug_set_step_mode, rt_debug_stack_depth,
    rt_debug_stack_trace, DebugFrame, DebugState, StepMode,
};

// Re-export concurrent collections types and SFFI functions (#1108-#1112)
pub use concurrent::{
    simple_concurrent_map_clear,
    simple_concurrent_map_contains_key,
    simple_concurrent_map_free,
    simple_concurrent_map_get,
    simple_concurrent_map_insert,
    simple_concurrent_map_is_empty,
    simple_concurrent_map_len,
    // ConcurrentMap SFFI
    simple_concurrent_map_new,
    simple_concurrent_map_remove,
    simple_concurrent_map_with_capacity,
    simple_concurrent_queue_free,
    simple_concurrent_queue_is_empty,
    simple_concurrent_queue_len,
    // ConcurrentQueue SFFI
    simple_concurrent_queue_new,
    simple_concurrent_queue_push,
    simple_concurrent_queue_try_pop,
    simple_concurrent_stack_free,
    simple_concurrent_stack_is_empty,
    simple_concurrent_stack_len,
    // ConcurrentStack SFFI
    simple_concurrent_stack_new,
    simple_concurrent_stack_push,
    simple_concurrent_stack_try_pop,
    simple_gc_barrier_end_collection,
    simple_gc_barrier_epoch,
    // Write barrier SFFI
    simple_gc_barrier_start_collection,
    ConcurrentMap,
    // Types
    ConcurrentQueue,
    ConcurrentStack,
    GcWriteBarrier,
    TraceConcurrent,
};

// Re-export sandbox types and functions (#916-923)
pub use sandbox::{
    apply_sandbox, FilesystemIsolation, FilesystemMode, NetworkIsolation, NetworkMode, ResourceLimits, SandboxConfig,
    SandboxError, SandboxResult,
};

// Re-export monoio runtime types and functions (#1730-1759)
#[cfg(feature = "monoio-net")]
pub use monoio_runtime::{
    monoio_block_on,
    monoio_configure_entries,
    // Configuration
    monoio_get_num_cores,
    // Statistics
    monoio_get_stats,
    monoio_reset_stats,
    // Runtime lifecycle
    monoio_runtime_init,
    monoio_runtime_init_global,
    monoio_runtime_shutdown,
    monoio_runtime_shutdown_global,
    // Task management
    monoio_spawn_local,
};

// Re-export monoio TCP functions (#1745-1749)
#[cfg(feature = "monoio-net")]
pub use monoio_tcp_v2::{
    monoio_tcp_accept,
    monoio_tcp_close,
    // Client operations
    monoio_tcp_connect,
    monoio_tcp_flush,
    // Server operations
    monoio_tcp_listen,
    monoio_tcp_listener_close,
    monoio_tcp_local_addr,
    monoio_tcp_peer_addr,
    // I/O operations
    monoio_tcp_read,
    monoio_tcp_set_keepalive,
    // Socket options
    monoio_tcp_set_nodelay,
    // Connection management
    monoio_tcp_shutdown,
    monoio_tcp_write,
};

// Re-export monoio UDP functions (#1745-1749)
#[cfg(feature = "monoio-net")]
pub use monoio_udp_v2::{
    // Socket operations
    monoio_udp_bind,
    monoio_udp_close,
    monoio_udp_connect,
    // Multicast
    monoio_udp_join_multicast,
    monoio_udp_leave_multicast,
    // Socket info
    monoio_udp_local_addr,
    monoio_udp_recv,
    monoio_udp_recv_from,
    // Connected I/O
    monoio_udp_send,
    // Unconnected I/O
    monoio_udp_send_to,
    // Socket options
    monoio_udp_set_broadcast,
    monoio_udp_set_multicast_ttl,
};

// Re-export monoio-direct types and SFFI functions (zero-overhead async I/O)
#[cfg(feature = "monoio-direct")]
pub use monoio_buffer::{OwnedBuf, SimpleBuf};

#[cfg(feature = "monoio-direct")]
pub use monoio_direct::{
    // Runtime
    rt_monoio_init,
    rt_monoio_direct_stats,
    // TCP operations
    rt_monoio_tcp_accept,
    rt_monoio_tcp_accept_async,
    rt_monoio_tcp_close,
    rt_monoio_tcp_connect,
    rt_monoio_tcp_connect_async,
    rt_monoio_tcp_flush,
    rt_monoio_tcp_listen,
    rt_monoio_tcp_listener_close,
    rt_monoio_tcp_local_addr,
    rt_monoio_tcp_peer_addr,
    rt_monoio_tcp_read,
    rt_monoio_tcp_read_async,
    rt_monoio_tcp_set_keepalive,
    rt_monoio_tcp_set_nodelay,
    rt_monoio_tcp_shutdown,
    rt_monoio_tcp_write,
    rt_monoio_tcp_write_async,
    // UDP operations
    rt_monoio_udp_bind,
    rt_monoio_udp_close,
    rt_monoio_udp_connect,
    rt_monoio_udp_join_multicast,
    rt_monoio_udp_leave_multicast,
    rt_monoio_udp_local_addr,
    rt_monoio_udp_recv,
    rt_monoio_udp_recv_from,
    rt_monoio_udp_send,
    rt_monoio_udp_send_to,
    rt_monoio_udp_set_broadcast,
    rt_monoio_udp_set_multicast_ttl,
    // Future polling
    rt_monoio_poll,
};

#[cfg(feature = "monoio-direct")]
pub use monoio_waker::{
    rt_monoio_waker_free, rt_monoio_waker_get_wake_count, rt_monoio_waker_new, rt_monoio_waker_wake, SimpleWaker,
    WakerContext,
};

#[cfg(feature = "monoio-direct")]
pub use monoio_runtime::direct::{
    block_on as monoio_direct_block_on, has_direct_runtime as monoio_direct_has_runtime,
    init_direct_runtime as monoio_direct_init, shutdown_direct_runtime as monoio_direct_shutdown,
    with_registry as monoio_direct_with_registry, rt_monoio_direct_available, rt_monoio_direct_init,
    rt_monoio_direct_resource_count, rt_monoio_direct_shutdown, IoRegistry,
};

#[cfg(feature = "monoio-direct")]
pub use value::{
    rt_monoio_future_free, rt_monoio_future_get_async_state, rt_monoio_future_get_ctx, rt_monoio_future_get_io_handle,
    rt_monoio_future_get_operation_type, rt_monoio_future_get_result, rt_monoio_future_get_state,
    rt_monoio_future_is_pending, rt_monoio_future_is_ready, rt_monoio_future_new, rt_monoio_future_set_async_state,
    rt_monoio_future_set_error, rt_monoio_future_set_result, rt_monoio_is_pending, IoOperationType, MonoioFuture,
    FUTURE_STATE_ERROR, FUTURE_STATE_PENDING, FUTURE_STATE_READY, PENDING_MARKER,
};

// Re-export async executor types and SFFI functions
#[cfg(feature = "monoio-direct")]
pub use monoio_executor::{
    with_executor,
    // SFFI functions
    rt_monoio_async_init,
    rt_monoio_async_pending_count,
    rt_monoio_async_poll_all,
    rt_monoio_async_poll_one,
    // TCP async operations
    rt_monoio_async_tcp_accept,
    rt_monoio_async_tcp_close,
    rt_monoio_async_tcp_connect,
    rt_monoio_async_tcp_listen,
    rt_monoio_async_tcp_listener_close,
    rt_monoio_async_tcp_read,
    rt_monoio_async_tcp_write,
    // UDP async operations
    rt_monoio_async_udp_bind,
    rt_monoio_async_udp_close,
    // Types
    AsyncExecutor,
    HandleStore,
    OpResult,
    OpState,
    OpType,
    PendingOp,
};

// Unit tests
#[cfg(test)]
#[path = "../tests"]
mod tests {
    mod aop_around_tests;
    mod concurrency_tests;
    mod gc_allocator;
    mod gc_logging;
    mod no_gc_allocator;
    mod pool_state_tests;
    #[cfg(feature = "vulkan")]
    mod vulkan_sffi_tests;
}
