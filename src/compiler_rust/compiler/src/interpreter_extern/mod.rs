//! Extern function dispatcher for the Simple language interpreter
//!
//! This module provides the central dispatch mechanism for all extern functions
//! callable from Simple code. Functions are organized into focused modules by category.
//!
//! ## Module Organization
//!
//! ### Common Utilities
//! - `common`: Shared utilities (effect checking, argument extraction, error handling)
//!
//! ### Simple Operations
//! - `conversion`: Type conversions (to_string, to_int)
//! - `process`: Process control (exit)
//! - `time`: Time operations (rt_time_now_seconds)
//! - `math`: Math operations (abs, min, max, sqrt, pow, etc.)
//! - `layout`: Layout profiling (simple_layout_mark)
//! - `system`: System operations (sys_get_args, sys_exit)
//!
//! ### I/O Operations
//! - `io`: Input/output (print, eprint, input, stdin/stdout/stderr operations)
//!
//! ### Network Operations
//! - `network`: TCP, UDP, HTTP operations
//!
//! ### Filesystem Operations
//! - `filesystem`: File and directory operations
//! - `terminal`: Terminal I/O operations
//!
//! ### SFFI Operations
//! - `atomic`: Atomic operations (AtomicBool, AtomicInt, AtomicFlag)
//! - `tui`: Ratatui TUI bindings
//! - `repl`: REPL runner integration
//! - `gpu`: Vulkan GPU compute operations (feature-gated)

use std::sync::{Arc, LazyLock};
use crate::error::CompileError;
use crate::value::{Env, Value};
use simple_parser::ast::{Argument, ClassDef, EnumDef, Expr, FunctionDef, UnaryOp};
use std::collections::HashMap;

/// Function pointer type for extern dispatches.
type ExternHandler = fn(
    &[Value],
    &mut Env,
    &mut HashMap<String, Arc<FunctionDef>>,
    &mut HashMap<String, Arc<ClassDef>>,
    &Enums,
    &ImplMethods,
) -> Result<Value, CompileError>;

/// Static dispatch table for O(1) extern function lookup.
static EXTERN_DISPATCH: LazyLock<HashMap<&'static str, ExternHandler>> = LazyLock::new(init_dispatch_table);

// Module declarations
pub mod common;
pub mod conversion;
pub mod dl_compat;
pub mod process;
#[cfg(target_os = "macos")]
pub mod process_observation_v4;
pub mod process_owned_v3;
pub mod privdrop_v1;
pub mod pty;
pub mod memtrack;
pub mod time;
pub mod math;
pub mod random;
pub mod serial;
pub mod layout;
pub mod system;
pub mod io;
pub mod network;
pub mod filesystem;
pub mod file_io;
#[cfg(any(unix, windows))]
mod snapshot_links;
pub mod bootstrap_runtime;
pub mod io_file;
pub mod browser_renderer;
pub mod terminal;
pub mod torch;
pub mod atomic;
pub mod concurrency;
pub mod collection_capture;
#[cfg(feature = "tui")]
pub mod tui;
pub mod repl;
pub mod gpu;
pub mod font;
pub mod gpu_rocm;
pub mod simd;
pub mod diagram;
pub mod mem_guard;
pub mod memory;
pub mod cli;
pub mod cargo;
pub mod sdn;
pub mod sdl2;
pub mod glfw;
pub mod sdl3;
pub mod audio;
pub mod framebuffer;
pub mod image;
pub mod simpleos_log;
pub mod socket_nonblock;
pub mod opengl;
pub mod oneapi;
pub mod capability_gap;
pub mod coverage;
pub mod cranelift;
#[cfg(not(doctest))]
pub mod jit_jir;
#[cfg(not(doctest))]
pub mod jit_native;
pub mod jit_sandbox_native;
pub mod sandbox;
pub mod mock_policy;
pub mod sffi_value;
pub mod sffi_array;
pub mod arm_loader;
pub mod sffi_db;
pub mod sffi_dict;
pub mod signatures;
pub mod pbkdf2;
pub mod sffi_string;
pub mod collections;
pub mod lexer_sffi;
pub mod tls13;
pub mod net_tls_client;
pub mod net_tls_engine;
mod win_https_stream;
pub mod i18n;
pub mod native_sffi;
pub mod package;
pub mod packed_span;
pub mod regex;
pub mod hosted;
pub mod ast_sffi;
pub mod env_sffi;
pub mod error_sffi;
pub mod span_sffi;
pub mod rc;
pub mod wsffi;
pub mod crypto;
pub mod sha256;
pub mod sha512;
pub mod dynamic_sffi;
pub mod host_dynlib;
pub mod host_capacity;
#[cfg(feature = "gui")]
pub mod winit_sffi;
pub mod rapier2d_sffi;
pub mod screenshot_sffi;
pub mod io_driver;
pub mod qmp_socket;
pub mod host_wm_bridge;
pub mod host_gpu_lane;
pub mod win32_hosted;
#[cfg(windows)]
pub mod windows_abi;
#[cfg(unix)]
pub mod posix_abi;
pub mod cache_host;
pub mod enum_sffi;
pub mod vulkan;

// Import parent interpreter types
type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

// Import shared functions from parent module
use super::{evaluate_expr, is_debug_mode};
use crate::interpreter::interpreter_call::exec_function_with_values;
use crate::interpreter::interpreter_native_net;
use crate::interpreter::interpreter_event_loop;

// Import diagram tracing
use simple_runtime::value::diagram_sffi;

/// Resolve fmt() methods on Object values for print functions.
/// Converts Objects with fmt() methods to their string representation.
fn resolve_fmt_for_print(
    values: &[Value],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Vec<Value> {
    use super::interpreter_control::call_method_if_exists;
    values
        .iter()
        .map(|v| {
            if let Value::Object { .. } = v {
                if let Ok(Some(result)) =
                    call_method_if_exists(v, "fmt", &[], env, functions, classes, enums, impl_methods)
                {
                    return result;
                }
            }
            v.clone()
        })
        .collect()
}

fn call_loaded_function_by_name(
    lookup_name: &str,
    args: &[Value],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let func = functions
        .get(lookup_name)
        .cloned()
        .ok_or_else(|| CompileError::semantic(format!("function `{lookup_name}` not found for extern bridge")))?;
    exec_function_with_values(&func, args, env, functions, classes, enums, impl_methods)
}

// ---------------------------------------------------------------------------
// Stub wrappers for functions whose natural call-site passes an empty slice
// or returns a fixed value — needed so they match `ExternFn = fn(&[Value])`.
// ---------------------------------------------------------------------------

/// `rt_stdin_read_line` — read a line from stdin (ignores all args)
fn rt_stdin_read_line_stub(_args: &[Value]) -> Result<Value, CompileError> {
    io::input::input(&[])
}

fn rt_browser_http_job_start_stub(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(-1))
}

fn rt_browser_http_job_poll_stub(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(-1))
}

fn rt_browser_http_job_take_response_stub(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::array(Vec::new()))
}

fn rt_browser_http_job_take_error_stub(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::text(String::new()))
}

fn rt_browser_http_job_bool_stub(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Bool(false))
}

fn rt_hosted_safe_artifact_bundle_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(0))
}

fn rt_hosted_safe_artifact_bundle_identity_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(-1))
}

fn rt_hosted_safe_artifact_bundle_finish_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "hosted safe artifact bundle_n requires the native runtime; interpreter cannot commit bundle transactions",
    ))
}

fn rt_cli_command_v1_call_interpreter(args: &[Value]) -> Result<Value, CompileError> {
    let [Value::Int(fn_ptr), Value::Int(interface_handle), Value::Int(provider_context), Value::Int(request_ptr), Value::Int(request_len), Value::Int(result_ptr), Value::Int(result_capacity)] =
        args
    else {
        return Ok(Value::Int(-1));
    };
    Ok(Value::Int(simple_runtime::value::sffi::rt_cli_command_v1_call(
        *fn_ptr,
        *interface_handle,
        *provider_context,
        *request_ptr,
        *request_len,
        *result_ptr,
        *result_capacity,
    ) as i64))
}

/// Build the dispatch table mapping extern function names to their implementations.
/// Only includes "simple" functions that take `&[Value]` and return `Result<Value, CompileError>`.
/// Complex functions (needing env, functions, classes, etc.) remain in the match fallback.
fn init_dispatch_table() -> HashMap<&'static str, ExternHandler> {
    let mut m = HashMap::with_capacity(1200);
    macro_rules! insert_simple {
        ($name:literal, $handler:path) => {
            m.insert(
                $name,
                (|evaluated, _env, _functions, _classes, _enums, _impl_methods| $handler(evaluated)) as ExternHandler,
            );
        };
    }
    // A refused owned-process entry names itself, so the caller can see which
    // operation needs the native provider.
    macro_rules! insert_owned_v3_unavailable {
        ($name:literal) => {
            m.insert(
                $name,
                (|_evaluated, _env, _functions, _classes, _enums, _impl_methods| {
                    system::rt_process_owned_v3_adapter_unavailable($name)
                }) as ExternHandler,
            );
        };
    }
    insert_simple!("abs", math::abs);
    insert_simple!("rt_bdd_executed_total", crate::interpreter::interpreter_call::bdd::rt_bdd_executed_total);
    insert_simple!("rt_bdd_failed_total", crate::interpreter::interpreter_call::bdd::rt_bdd_failed_total);
    insert_simple!("rt_bdd_record_result", crate::interpreter::interpreter_call::bdd::rt_bdd_record_result);
    insert_simple!("rt_host_memory_headroom_bytes_v1", host_capacity::memory_headroom);
    insert_simple!("rt_host_commit_headroom_bytes_v1", host_capacity::commit_headroom);
    insert_simple!("rt_host_disk_headroom_bytes_v1", host_capacity::disk_headroom);
    insert_simple!("rt_host_dynlib_open", host_dynlib::rt_host_dynlib_open);
    insert_simple!("rt_host_dynlib_symbol", host_dynlib::rt_host_dynlib_symbol);
    insert_simple!("rt_host_dynlib_close", host_dynlib::rt_host_dynlib_close);
    insert_simple!("arc_box_dec_strong", rc::arc_box_dec_strong);
    insert_simple!("arc_box_dec_weak", rc::arc_box_dec_weak);
    insert_simple!("arc_box_drop_value", rc::arc_box_drop_value);
    insert_simple!("arc_box_get_value", rc::arc_box_get_value);
    insert_simple!("arc_box_inc_strong", rc::arc_box_inc_strong);
    insert_simple!("arc_box_inc_weak", rc::arc_box_inc_weak);
    insert_simple!("arc_box_init", rc::arc_box_init);
    insert_simple!("arc_box_size", rc::arc_box_size);
    insert_simple!("arc_box_strong_count", rc::arc_box_strong_count);
    insert_simple!("arc_box_weak_count", rc::arc_box_weak_count);
    insert_simple!("bytes_to_string", conversion::rt_string_from_byte_array_fn);
    // `rt_string_from_byte_array` is the freestanding-kernel-runtime name for
    // the identical byte-array-to-text contract as `rt_bytes_to_text`/
    // `bytes_to_string` above (see src/os/kernel/arch/riscv64/boot/
    // freestanding_runtime.c's rt_string_from_byte_array). Several kernel
    // `.spl` files (syscall_process.spl, syscall.spl, executable_source.spl,
    // x86_64_fs_exec_spawn.spl, sosix/process.spl, sshd/dbd) declare it as an
    // extern but no interpreter registry entry existed for it, so any hosted
    // spec that reached it failed with "unknown extern function". Register it
    // as an alias for the existing, already-implemented converter rather than
    // duplicating logic.
    insert_simple!("rt_string_from_byte_array", conversion::rt_string_from_byte_array_fn);
    // Hosted C runtime names this same UTF-8 text-to-byte conversion
    // rt_string_to_byte_array. Keep both facade names on one converter.
    insert_simple!("rt_string_to_byte_array", conversion::rt_text_to_bytes_fn);
    insert_simple!("rt_screenshot_enable", screenshot_sffi::rt_screenshot_enable);
    insert_simple!("rt_screenshot_disable", screenshot_sffi::rt_screenshot_disable);
    insert_simple!("rt_screenshot_is_enabled", screenshot_sffi::rt_screenshot_is_enabled);
    insert_simple!("rt_screenshot_set_refresh", screenshot_sffi::rt_screenshot_set_refresh);
    insert_simple!("rt_screenshot_is_refresh", screenshot_sffi::rt_screenshot_is_refresh);
    insert_simple!(
        "rt_screenshot_set_output_dir",
        screenshot_sffi::rt_screenshot_set_output_dir
    );
    insert_simple!(
        "rt_screenshot_get_output_dir",
        screenshot_sffi::rt_screenshot_get_output_dir
    );
    insert_simple!("rt_screenshot_set_context", screenshot_sffi::rt_screenshot_set_context);
    insert_simple!(
        "rt_screenshot_clear_context",
        screenshot_sffi::rt_screenshot_clear_context
    );
    insert_simple!(
        "rt_screenshot_clear_captures",
        screenshot_sffi::rt_screenshot_clear_captures
    );
    insert_simple!(
        "rt_screenshot_capture_before_terminal",
        screenshot_sffi::rt_screenshot_capture_before_terminal
    );
    insert_simple!(
        "rt_screenshot_capture_after_terminal",
        screenshot_sffi::rt_screenshot_capture_after_terminal
    );
    insert_simple!("rt_screenshot_exists", screenshot_sffi::rt_screenshot_exists);
    insert_simple!("rt_screenshot_get_path", screenshot_sffi::rt_screenshot_get_path);
    insert_simple!(
        "rt_screenshot_capture_count",
        screenshot_sffi::rt_screenshot_capture_count
    );
    insert_simple!("rt_screenshot_free_string", screenshot_sffi::rt_screenshot_free_string);
    insert_simple!("bytes_to_u16_be", conversion::bytes_to_u16_be_fn);
    insert_simple!("bytes_to_u16_le", conversion::bytes_to_u16_le_fn);
    insert_simple!("bytes_to_u32_be", conversion::bytes_to_u32_be_fn);
    insert_simple!("bytes_to_u32_le", conversion::bytes_to_u32_le_fn);
    insert_simple!("bytes_to_u64_be", conversion::bytes_to_u64_be_fn);
    insert_simple!("bytes_to_u64_le", conversion::bytes_to_u64_le_fn);
    insert_simple!("ceil", math::ceil);
    insert_simple!("coverage_check", coverage::coverage_check);
    insert_simple!("coverage_class", coverage::coverage_class);
    insert_simple!("coverage_func", coverage::coverage_func);
    insert_simple!("coverage_generate", coverage::coverage_generate);
    insert_simple!("coverage_report", coverage::coverage_report);
    insert_simple!("coverage_scan", coverage::coverage_scan);
    insert_simple!("coverage_summary", coverage::coverage_summary);
    insert_simple!("_current_time_unix", time::_current_time_unix);
    insert_simple!("default_memory_limit", memory::default_memory_limit);
    // rt_enum_* — registered for codegen but were missing here entirely, so
    // interpreting .spl source that uses the disc-dispatch idiom (the compiler
    // source itself) failed with "unknown extern function" (task #113).
    insert_simple!("rt_enum_discriminant", enum_sffi::rt_enum_discriminant_fn);
    insert_simple!("rt_enum_payload", enum_sffi::rt_enum_payload_fn);
    insert_simple!("rt_enum_id", enum_sffi::rt_enum_id_fn);
    insert_simple!("rt_enum_new", enum_sffi::rt_enum_new_fn);
    insert_simple!("rt_unwrap_or_self", enum_sffi::rt_unwrap_or_self_fn);
    insert_simple!("dprint", io::print::dprint);
    insert_simple!("eprintln", io::print::eprintln);
    insert_simple!("exit", process::exit);
    insert_simple!("f32_from_bits", memory::f32_from_bits);
    insert_simple!("sffi_regex_captures", regex::captures);
    insert_simple!("sffi_regex_find_all", regex::find_all);
    insert_simple!("sffi_regex_find", regex::find);
    insert_simple!("sffi_regex_is_match", regex::is_match);
    insert_simple!("sffi_regex_replace_all", regex::replace_all);
    insert_simple!("sffi_regex_replace", regex::replace);
    insert_simple!("sffi_regex_split_n", regex::split_n);
    insert_simple!("sffi_regex_split", regex::split);
    // Canonical legacy regex ABI. Handles are generation-checked O(1) slab
    // indices; calls never enter dynamic_sffi or perform symbol-name lookup.
    insert_simple!("rt_regex_new", regex::rt_regex_new);
    insert_simple!("rt_regex_destroy", regex::rt_regex_destroy);
    insert_simple!("rt_regex_is_match", regex::rt_regex_is_match);
    insert_simple!("rt_regex_find", regex::rt_regex_find);
    insert_simple!("rt_regex_find_all", regex::rt_regex_find_all);
    insert_simple!("rt_regex_captures", regex::rt_regex_captures);
    insert_simple!("rt_regex_captures_len", regex::rt_regex_captures_len);
    insert_simple!("rt_regex_replace", regex::rt_regex_replace);
    insert_simple!("rt_regex_replace_all", regex::rt_regex_replace_all);
    insert_simple!("rt_regex_split", regex::rt_regex_split);
    insert_simple!("rt_regex_is_match_quick", regex::rt_regex_is_match_quick);
    insert_simple!("rt_regex_find_quick", regex::rt_regex_find_quick);
    insert_simple!("rt_regex_replace_quick", regex::rt_regex_replace_quick);
    insert_simple!("rt_regex_replace_all_quick", regex::rt_regex_replace_all_quick);
    insert_simple!("rt_regex_split_quick", regex::rt_regex_split_quick);
    insert_simple!("floor", math::floor);
    insert_simple!("format_bytes", memory::format_bytes);
    insert_simple!("input", io::input::input);
    insert_simple!("is_memory_limited", memory::is_memory_limited);
    insert_simple!("lexer_tokenize", lexer_sffi::simple_lexer_tokenize);
    insert_simple!("max", math::max);
    insert_simple!("memory_limit", memory::memory_limit);
    insert_simple!("memory_usage", memory::memory_usage);
    insert_simple!("memory_usage_percent", memory::memory_usage_percent);
    insert_simple!("rt_heap_registry_count", memory::rt_heap_registry_count);
    insert_simple!("rt_heap_live_bytes", memory::rt_heap_live_bytes);
    insert_simple!("rt_heap_peak_bytes", memory::rt_heap_peak_bytes);
    insert_simple!("rt_heap_alloc_count", memory::rt_heap_alloc_count);
    insert_simple!("rt_heap_free_count", memory::rt_heap_free_count);
    insert_simple!("rt_heap_aux_live_bytes", memory::rt_heap_aux_live_bytes);
    insert_simple!("rt_heap_array_capacity_bytes", memory::rt_heap_array_capacity_bytes);
    insert_simple!("rt_heap_live_bytes_by_kind", memory::rt_heap_live_bytes_by_kind);
    insert_simple!("rt_heap_live_count_by_kind", memory::rt_heap_live_count_by_kind);
    insert_simple!("rt_mem_profile_abi_version", memory::rt_mem_profile_abi_version);
    insert_simple!("rt_mem_profile_features", memory::rt_mem_profile_features);
    insert_simple!("rt_mem_attr_enabled", memory::rt_mem_attr_enabled);
    insert_simple!("rt_mem_attr_set_owner", memory::rt_mem_attr_set_owner);
    insert_simple!("rt_mem_attr_report", memory::rt_mem_attr_report);
    insert_simple!("rt_mem_attr_report_print", memory::rt_mem_attr_report_print);
    insert_simple!("rt_mem_harden_check", memory::rt_mem_harden_check);
    // Same capability under the C-runtime spelling. `runtime_memory.c:240`
    // exports `rt_mem_harden_check_native`, and Simple sources written against
    // a native/AOT lane use that name. Both the interpreter and the Cranelift
    // JIT resolve externs through THIS table (the JIT emits a call to the
    // `rt_interp_call` trampoline, it does not dlsym the process), so without
    // this entry a `_native`-spelled probe hit "unknown extern function" and
    // the call silently yielded 0 — bit-identical to "quarantine is off",
    // which made the sabotage control of
    // test/01_unit/lib/mem_infra/harden_backend_parity_spec.spl vacuous.
    // Resolves doc/08_tracking/bug/mem_infra_harden_check_symbol_divergence_2026-08-02.md.
    insert_simple!("rt_mem_harden_check_native", memory::rt_mem_harden_check);
    insert_simple!("rt_mem_guard_stats", memory::rt_mem_guard_stats);
    insert_simple!("rt_transient_array_scope_begin", memory::rt_transient_array_scope_begin);
    insert_simple!("rt_transient_array_scope_pause", memory::rt_transient_array_scope_pause);
    insert_simple!("rt_transient_array_scope_end", memory::rt_transient_array_scope_end);
    insert_simple!("rt_transient_array_scope_state_v1", memory::rt_transient_array_scope_state_v1);
    insert_simple!("rt_transient_array_scope_identity_v1", memory::rt_transient_array_scope_identity_v1);
    insert_simple!("rt_allocation_owner_identity_v1", memory::rt_allocation_owner_identity_v1);
    insert_simple!("rt_transient_heap_promote", memory::rt_transient_heap_promote);
    insert_simple!("rt_transient_heap_promote_share_begin", memory::rt_transient_heap_promote_share_begin);
    insert_simple!("rt_transient_heap_promote_share_end", memory::rt_transient_heap_promote_share_end);
    insert_simple!("rt_enum_box_free", memory::rt_enum_box_free);
    insert_simple!("rt_rc_share", memory::rt_rc_share);
    insert_simple!("rt_rc_retain", memory::rt_rc_retain);
    insert_simple!("rt_rc_release", memory::rt_rc_release);
    insert_simple!("rt_rc_count", memory::rt_rc_count);
    insert_simple!("rt_heap_graph_bytes", memory::rt_heap_graph_bytes);
    insert_simple!("rt_session_heap_begin", memory::rt_session_heap_begin);
    insert_simple!("rt_session_heap_end", memory::rt_session_heap_end);
    insert_simple!("rt_session_alloc_begin", memory::rt_session_alloc_begin);
    insert_simple!("rt_session_alloc_end", memory::rt_session_alloc_end);
    insert_simple!("rt_transient_heap_adopt", memory::rt_transient_heap_adopt);
    insert_simple!("rt_session_heap_id", memory::rt_session_heap_id);
    insert_simple!("min", math::min);
    insert_simple!("__mock_policy_check", mock_policy::mock_policy_check);
    insert_simple!("__mock_policy_disable", mock_policy::mock_policy_disable);
    insert_simple!("__mock_policy_get_mode", mock_policy::mock_policy_get_mode);
    insert_simple!("__mock_policy_init_all", mock_policy::mock_policy_init_all);
    insert_simple!("__mock_policy_init_hal_only", mock_policy::mock_policy_init_hal_only);
    insert_simple!("__mock_policy_init_patterns", mock_policy::mock_policy_init_patterns);
    insert_simple!("__mock_policy_try_check", mock_policy::mock_policy_try_check);
    insert_simple!("native_disable_raw_mode", terminal::native_disable_raw_mode);
    insert_simple!("native_enable_raw_mode", terminal::native_enable_raw_mode);
    insert_simple!("native_file_close", filesystem::native_file_close);
    insert_simple!("native_file_flush", filesystem::native_file_flush);
    insert_simple!("native_file_read", filesystem::native_file_read);
    insert_simple!("native_file_seek", filesystem::native_file_seek);
    insert_simple!("native_file_sync", filesystem::native_file_sync);
    insert_simple!("native_file_write", filesystem::native_file_write);
    insert_simple!("native_fs_append", filesystem::native_fs_append);
    insert_simple!("native_fs_copy", filesystem::native_fs_copy);
    insert_simple!("native_fs_create_dir", filesystem::native_fs_create_dir);
    insert_simple!("native_fs_exists", filesystem::native_fs_exists);
    insert_simple!("native_fs_metadata", filesystem::native_fs_metadata);
    insert_simple!("native_fs_open", filesystem::native_fs_open);
    insert_simple!("native_fs_read_dir", filesystem::native_fs_read_dir);
    insert_simple!("native_fs_read", filesystem::native_fs_read);
    insert_simple!("native_fs_read_string", filesystem::native_fs_read_string);
    insert_simple!("native_fs_remove_dir", filesystem::native_fs_remove_dir);
    insert_simple!("native_fs_remove_file", filesystem::native_fs_remove_file);
    insert_simple!("native_fs_rename", filesystem::native_fs_rename);
    insert_simple!("native_fs_write", filesystem::native_fs_write);
    insert_simple!("native_fs_write_string", filesystem::native_fs_write_string);
    insert_simple!("native_get_term_size", terminal::native_get_term_size);
    // rt_-prefixed adapters for src/lib/nogc_sync_mut/tui/terminal.spl's
    // terminal extern declarations (were missing from this table entirely — see
    // doc/08_tracking/bug/raw_mode_extern_registry_2026-07-03.md).
    insert_simple!("rt_stdin_read_byte", terminal::rt_stdin_read_byte);
    insert_simple!("rt_stdin_read_timeout_v1", terminal::rt_stdin_read_timeout_v1);
    insert_simple!("rt_terminal_enable_raw_mode", terminal::rt_terminal_enable_raw_mode);
    insert_simple!("rt_terminal_disable_raw_mode", terminal::rt_terminal_disable_raw_mode);
    insert_simple!("rt_terminal_is_tty", terminal::rt_terminal_is_tty);
    insert_simple!("rt_terminal_stdout_is_tty", terminal::rt_terminal_stdout_is_tty);
    insert_simple!("rt_terminal_get_size", terminal::rt_terminal_get_size);
    // See doc/08_tracking/bug/caret_tui_mode_dies_rt_atexit_install_unregistered_2026-09-06.md —
    // `rt_atexit_install` was the one extern in terminal.spl never bridged here;
    // `rt_signal_install`/`rt_signal_check` (used by the very next line in
    // `terminal_install_recovery`) were found missing during the same fix.
    insert_simple!("rt_atexit_install", terminal::rt_atexit_install);
    insert_simple!("rt_signal_install", terminal::rt_signal_install);
    insert_simple!("rt_signal_check", terminal::rt_signal_check);
    insert_simple!("native_http_send", network::native_http_send);
    insert_simple!("rt_http_request", network::rt_http_request);
    insert_simple!("rt_http_request_v2", network::rt_http_request_v2);
    insert_simple!("native_is_tty", terminal::native_is_tty);
    insert_simple!("native_stderr", terminal::native_stderr);
    insert_simple!("rt_host_gpu_lane_event", host_gpu_lane::rt_host_gpu_lane_event);
    insert_simple!("rt_host_gpu_lane_reset", host_gpu_lane::rt_host_gpu_lane_reset);
    insert_simple!(
        "rt_host_gpu_lane_event_count",
        host_gpu_lane::rt_host_gpu_lane_event_count
    );
    insert_simple!(
        "rt_host_gpu_lane_begin_count",
        host_gpu_lane::rt_host_gpu_lane_begin_count
    );
    insert_simple!("rt_host_gpu_lane_end_count", host_gpu_lane::rt_host_gpu_lane_end_count);
    insert_simple!("rt_host_gpu_lane_last_lane", host_gpu_lane::rt_host_gpu_lane_last_lane);
    insert_simple!(
        "rt_host_gpu_lane_last_phase",
        host_gpu_lane::rt_host_gpu_lane_last_phase
    );
    insert_simple!("rt_host_gpu_queue_reset", host_gpu_lane::rt_host_gpu_queue_reset);
    insert_simple!("rt_host_gpu_queue_emit", host_gpu_lane::rt_host_gpu_queue_emit);
    insert_simple!(
        "rt_host_gpu_queue_emit_payload",
        host_gpu_lane::rt_host_gpu_queue_emit_payload
    );
    insert_simple!("rt_host_gpu_queue_drain", host_gpu_lane::rt_host_gpu_queue_drain);
    insert_simple!("rt_host_gpu_queue_submit", host_gpu_lane::rt_host_gpu_queue_submit);
    insert_simple!("rt_host_gpu_queue_complete", host_gpu_lane::rt_host_gpu_queue_complete);
    insert_simple!(
        "rt_host_gpu_queue_packet_count",
        host_gpu_lane::rt_host_gpu_queue_packet_count
    );
    insert_simple!(
        "rt_host_gpu_queue_submitted_count",
        host_gpu_lane::rt_host_gpu_queue_submitted_count
    );
    insert_simple!(
        "rt_host_gpu_queue_completed_count",
        host_gpu_lane::rt_host_gpu_queue_completed_count
    );
    insert_simple!(
        "rt_host_gpu_queue_in_flight_count",
        host_gpu_lane::rt_host_gpu_queue_in_flight_count
    );
    insert_simple!(
        "rt_host_gpu_queue_last_status",
        host_gpu_lane::rt_host_gpu_queue_last_status
    );
    insert_simple!(
        "rt_host_gpu_queue_last_backend_handle",
        host_gpu_lane::rt_host_gpu_queue_last_backend_handle
    );
    insert_simple!(
        "rt_host_gpu_queue_last_device_time_us",
        host_gpu_lane::rt_host_gpu_queue_last_device_time_us
    );
    insert_simple!(
        "rt_host_gpu_queue_emit_payload_text",
        host_gpu_lane::rt_host_gpu_queue_emit_payload_text
    );
    insert_simple!(
        "rt_host_gpu_queue_last_payload_size",
        host_gpu_lane::rt_host_gpu_queue_last_payload_size
    );
    insert_simple!(
        "rt_host_gpu_queue_last_payload_hash",
        host_gpu_lane::rt_host_gpu_queue_last_payload_hash
    );
    insert_simple!(
        "rt_host_gpu_queue_last_payload_text",
        host_gpu_lane::rt_host_gpu_queue_last_payload_text
    );
    insert_simple!("native_stdin", terminal::native_stdin);
    insert_simple!("native_stdout", terminal::native_stdout);
    insert_simple!("native_tcp_accept", network::native_tcp_accept);
    insert_simple!("native_tcp_bind", network::native_tcp_bind);
    insert_simple!("native_tcp_close", network::native_tcp_close);
    insert_simple!("native_tcp_connect", network::native_tcp_connect);
    insert_simple!("native_tcp_connect_timeout", network::native_tcp_connect_timeout);
    insert_simple!("native_tcp_flush", network::native_tcp_flush);
    insert_simple!("native_tcp_get_nodelay", network::native_tcp_get_nodelay);
    insert_simple!("native_tcp_peek", network::native_tcp_peek);
    insert_simple!("native_tcp_read", network::native_tcp_read);
    insert_simple!("native_tcp_set_backlog", network::native_tcp_set_backlog);
    insert_simple!("native_tcp_set_keepalive", network::native_tcp_set_keepalive);
    insert_simple!("native_tcp_set_nodelay", network::native_tcp_set_nodelay);
    insert_simple!("native_tcp_set_read_timeout", network::native_tcp_set_read_timeout);
    insert_simple!("native_tcp_set_write_timeout", network::native_tcp_set_write_timeout);
    insert_simple!("native_tcp_shutdown", network::native_tcp_shutdown);
    insert_simple!("native_tcp_write", network::native_tcp_write);
    insert_simple!("native_term_flush", terminal::native_term_flush);
    insert_simple!("native_term_poll", terminal::native_term_poll);
    insert_simple!("native_term_read", terminal::native_term_read);
    insert_simple!("native_term_read_timeout", terminal::native_term_read_timeout);
    insert_simple!("native_term_write", terminal::native_term_write);
    insert_simple!("native_udp_bind", network::native_udp_bind);
    insert_simple!("native_udp_close", network::native_udp_close);
    insert_simple!("native_udp_connect", network::native_udp_connect);
    insert_simple!("native_udp_get_broadcast", network::native_udp_get_broadcast);
    insert_simple!("native_udp_get_ttl", network::native_udp_get_ttl);
    insert_simple!("native_udp_join_multicast_v4", network::native_udp_join_multicast_v4);
    insert_simple!("native_udp_join_multicast_v6", network::native_udp_join_multicast_v6);
    insert_simple!("native_udp_leave_multicast_v4", network::native_udp_leave_multicast_v4);
    insert_simple!("native_udp_leave_multicast_v6", network::native_udp_leave_multicast_v6);
    insert_simple!("native_udp_peek_from", network::native_udp_peek_from);
    insert_simple!("native_udp_peek", network::native_udp_peek);
    insert_simple!("native_udp_peer_addr", network::native_udp_peer_addr);
    insert_simple!("native_udp_recv_from", network::native_udp_recv_from);
    insert_simple!("native_udp_recv", network::native_udp_recv);
    insert_simple!("native_udp_send", network::native_udp_send);
    insert_simple!("native_udp_send_to", network::native_udp_send_to);
    insert_simple!("native_udp_set_broadcast", network::native_udp_set_broadcast);
    insert_simple!("native_udp_set_multicast_loop", network::native_udp_set_multicast_loop);
    insert_simple!("native_udp_set_multicast_ttl", network::native_udp_set_multicast_ttl);
    insert_simple!("native_udp_set_read_timeout", network::native_udp_set_read_timeout);
    insert_simple!("native_udp_set_ttl", network::native_udp_set_ttl);
    insert_simple!("native_udp_set_write_timeout", network::native_udp_set_write_timeout);
    insert_simple!(
        "rt_io_udp_bind",
        crate::interpreter::interpreter_native_net::rt_io_udp_bind_interp
    );
    insert_simple!(
        "rt_io_udp_close",
        crate::interpreter::interpreter_native_net::rt_io_udp_close_interp
    );
    insert_simple!(
        "rt_io_udp_connect",
        crate::interpreter::interpreter_native_net::rt_io_udp_connect_interp
    );
    insert_simple!(
        "rt_io_udp_local_addr",
        crate::interpreter::interpreter_native_net::rt_io_udp_local_addr_interp
    );
    insert_simple!(
        "rt_io_udp_join_multicast",
        crate::interpreter::interpreter_native_net::rt_io_udp_join_multicast_interp
    );
    insert_simple!(
        "rt_io_udp_leave_multicast",
        crate::interpreter::interpreter_native_net::rt_io_udp_leave_multicast_interp
    );
    insert_simple!(
        "rt_io_udp_recv",
        crate::interpreter::interpreter_native_net::rt_io_udp_recv_interp
    );
    insert_simple!(
        "rt_io_udp_recv_from",
        crate::interpreter::interpreter_native_net::rt_io_udp_recv_from_interp
    );
    insert_simple!(
        "rt_io_udp_send",
        crate::interpreter::interpreter_native_net::rt_io_udp_send_interp
    );
    insert_simple!(
        "rt_io_udp_send_to",
        crate::interpreter::interpreter_native_net::rt_io_udp_send_to_interp
    );
    insert_simple!(
        "rt_io_udp_set_broadcast",
        crate::interpreter::interpreter_native_net::rt_io_udp_set_broadcast_interp
    );
    insert_simple!(
        "rt_io_udp_set_multicast_loop",
        crate::interpreter::interpreter_native_net::rt_io_udp_set_multicast_loop_interp
    );
    insert_simple!(
        "rt_io_udp_set_nonblocking",
        crate::interpreter::interpreter_native_net::rt_io_udp_set_nonblocking_interp
    );
    insert_simple!(
        "rt_io_udp_set_read_timeout",
        crate::interpreter::interpreter_native_net::rt_io_udp_set_read_timeout_interp
    );
    insert_simple!("panic", process::panic);
    insert_simple!("parse_memory_size", memory::parse_memory_size);
    insert_simple!("pow", math::pow);
    insert_simple!("println", io::print::println);
    insert_simple!("rc_box_dec_strong", rc::rc_box_dec_strong);
    insert_simple!("rc_box_dec_weak", rc::rc_box_dec_weak);
    insert_simple!("rc_box_drop_value", rc::rc_box_drop_value);
    insert_simple!("rc_box_get_value", rc::rc_box_get_value);
    insert_simple!("rc_box_inc_strong", rc::rc_box_inc_strong);
    insert_simple!("rc_box_inc_weak", rc::rc_box_inc_weak);
    insert_simple!("rc_box_init", rc::rc_box_init);
    insert_simple!("rc_box_size", rc::rc_box_size);
    insert_simple!("rc_box_strong_count", rc::rc_box_strong_count);
    insert_simple!("rc_box_weak_count", rc::rc_box_weak_count);
    insert_simple!("rt_aes128_decrypt_block_pure", simd::rt_aes128_decrypt_block_pure);
    insert_simple!("rt_aes128_encrypt_block_into", simd::rt_aes128_encrypt_block_into);
    insert_simple!("rt_aes128_encrypt_block_pure", simd::rt_aes128_encrypt_block_pure);
    insert_simple!("rt_aes256_encrypt_block_into", simd::rt_aes256_encrypt_block_into);
    insert_simple!("rt_aes256_encrypt_block_pure", simd::rt_aes256_encrypt_block_pure);
    insert_simple!(
        "rt_aes_decrypt_block_with_expanded",
        simd::rt_aes_decrypt_block_with_expanded
    );
    insert_simple!(
        "rt_aes_encrypt_block_with_expanded",
        simd::rt_aes_encrypt_block_with_expanded
    );
    insert_simple!("rt_aes_rcon", simd::rt_aes_rcon);
    insert_simple!("rt_aes_sbox", simd::rt_aes_sbox);
    insert_simple!("rt_alloc", memory::rt_alloc);
    insert_simple!("rt_array_clear", sffi_array::rt_array_clear_fn);
    insert_simple!("rt_array_reserve", sffi_array::rt_array_reserve_fn);
    insert_simple!("rt_array_concat", sffi_array::rt_array_concat_fn);
    insert_simple!("rt_array_extend_i64", sffi_array::rt_array_extend_i64_fn);
    insert_simple!("rt_array_free", sffi_array::rt_array_free_fn);
    insert_simple!("rt_array_free_deep", sffi_array::rt_array_free_deep_fn);
    insert_simple!("rt_array_free_deep_numbers", sffi_array::rt_array_free_deep_numbers_fn);
    insert_simple!("rt_array_get", sffi_array::rt_array_get_fn);
    insert_simple!("rt_array_get_text", sffi_array::rt_array_get_fn);
    insert_simple!("rt_array_len", sffi_array::rt_array_len_fn);
    insert_simple!("rt_array_len_safe", sffi_array::rt_array_len_safe_fn);
    insert_simple!("rt_array_new", sffi_array::rt_array_new_fn);
    insert_simple!("rt_array_new_with_cap", sffi_array::rt_array_new_with_cap_fn);
    insert_simple!("rt_array_new_with_cap_text", sffi_array::rt_array_new_with_cap_fn);
    insert_simple!("rt_array_pop", sffi_array::rt_array_pop_fn);
    insert_simple!("rt_array_push", sffi_array::rt_array_push_fn);
    insert_simple!("rt_array_repeat", sffi_array::rt_array_repeat_fn);
    insert_simple!("rt_array_set", sffi_array::rt_array_set_fn);
    insert_simple!("rt_array_set_len_known", sffi_array::rt_array_set_len_known_fn);
    insert_simple!("rt_array_set_len_known_text", sffi_array::rt_array_set_len_known_fn);
    insert_simple!("rt_array_set_text", sffi_array::rt_array_set_fn);
    insert_simple!("rt_ast_arg_free", ast_sffi::rt_ast_arg_free);
    insert_simple!("rt_ast_arg_name", ast_sffi::rt_ast_arg_name);
    insert_simple!("rt_ast_arg_value", ast_sffi::rt_ast_arg_value);
    insert_simple!("rt_ast_expr_array_get", ast_sffi::rt_ast_expr_array_get);
    insert_simple!("rt_ast_expr_array_len", ast_sffi::rt_ast_expr_array_len);
    insert_simple!("rt_ast_expr_binary_left", ast_sffi::rt_ast_expr_binary_left);
    insert_simple!("rt_ast_expr_binary_op", ast_sffi::rt_ast_expr_binary_op);
    insert_simple!("rt_ast_expr_binary_right", ast_sffi::rt_ast_expr_binary_right);
    insert_simple!("rt_ast_expr_bool_value", ast_sffi::rt_ast_expr_bool_value);
    insert_simple!("rt_ast_expr_call_arg", ast_sffi::rt_ast_expr_call_arg);
    insert_simple!("rt_ast_expr_call_arg_count", ast_sffi::rt_ast_expr_call_arg_count);
    insert_simple!("rt_ast_expr_call_callee", ast_sffi::rt_ast_expr_call_callee);
    insert_simple!("rt_ast_expr_field_name", ast_sffi::rt_ast_expr_field_name);
    insert_simple!("rt_ast_expr_field_receiver", ast_sffi::rt_ast_expr_field_receiver);
    insert_simple!("rt_ast_expr_float_value", ast_sffi::rt_ast_expr_float_value);
    insert_simple!("rt_ast_expr_free", ast_sffi::rt_ast_expr_free);
    insert_simple!("rt_ast_expr_ident_name", ast_sffi::rt_ast_expr_ident_name);
    insert_simple!("rt_ast_expr_int_value", ast_sffi::rt_ast_expr_int_value);
    insert_simple!("rt_ast_expr_method_arg", ast_sffi::rt_ast_expr_method_arg);
    insert_simple!("rt_ast_expr_method_arg_count", ast_sffi::rt_ast_expr_method_arg_count);
    insert_simple!("rt_ast_expr_method_name", ast_sffi::rt_ast_expr_method_name);
    insert_simple!("rt_ast_expr_method_receiver", ast_sffi::rt_ast_expr_method_receiver);
    insert_simple!("rt_ast_expr_string_value", ast_sffi::rt_ast_expr_string_value);
    insert_simple!("rt_ast_expr_tag", ast_sffi::rt_ast_expr_tag);
    insert_simple!("rt_ast_expr_unary_op", ast_sffi::rt_ast_expr_unary_op);
    insert_simple!("rt_ast_expr_unary_operand", ast_sffi::rt_ast_expr_unary_operand);
    insert_simple!("rt_ast_node_free", ast_sffi::rt_ast_node_free);
    insert_simple!("rt_ast_registry_clear", ast_sffi::rt_ast_registry_clear);
    insert_simple!("rt_ast_registry_count", ast_sffi::rt_ast_registry_count);
    insert_simple!("rt_async_ws_read_raw", network::rt_async_ws_read_raw);
    insert_simple!("rt_async_ws_write_raw", network::rt_async_ws_write_raw);
    insert_simple!("rt_atomic_bool_free", atomic::rt_atomic_bool_free);
    insert_simple!(
        "rt_atomic_bool_compare_exchange",
        atomic::rt_atomic_bool_compare_exchange
    );
    insert_simple!("rt_atomic_bool_load", atomic::rt_atomic_bool_load);
    insert_simple!("rt_atomic_bool_new", atomic::rt_atomic_bool_new);
    insert_simple!("rt_atomic_bool_store", atomic::rt_atomic_bool_store);
    insert_simple!("rt_atomic_bool_swap", atomic::rt_atomic_bool_swap);
    insert_simple!("rt_atomic_compare_exchange", atomic::rt_atomic_compare_exchange_fn);
    insert_simple!("rt_atomic_fetch_add", atomic::rt_atomic_fetch_add_fn);
    insert_simple!("rt_atomic_fetch_add_u64", atomic::rt_atomic_fetch_add_u64);
    insert_simple!("rt_atomic_fetch_and", atomic::rt_atomic_fetch_and_fn);
    insert_simple!("rt_atomic_fetch_or", atomic::rt_atomic_fetch_or_fn);
    insert_simple!("rt_atomic_fetch_sub", atomic::rt_atomic_fetch_sub_fn);
    insert_simple!("rt_atomic_flag_clear", atomic::rt_atomic_flag_clear);
    insert_simple!("rt_atomic_flag_free", atomic::rt_atomic_flag_free);
    insert_simple!("rt_atomic_flag_load", atomic::rt_atomic_flag_load);
    insert_simple!("rt_atomic_flag_new", atomic::rt_atomic_flag_new);
    insert_simple!("rt_atomic_flag_test_and_set", atomic::rt_atomic_flag_test_and_set);
    insert_simple!("rt_atomic_int_compare_exchange", atomic::rt_atomic_int_compare_exchange);
    insert_simple!("rt_atomic_int_fetch_add", atomic::rt_atomic_int_fetch_add);
    insert_simple!("rt_atomic_int_fetch_and", atomic::rt_atomic_int_fetch_and);
    insert_simple!("rt_atomic_int_fetch_or", atomic::rt_atomic_int_fetch_or);
    insert_simple!("rt_atomic_int_fetch_sub", atomic::rt_atomic_int_fetch_sub);
    insert_simple!("rt_atomic_int_fetch_xor", atomic::rt_atomic_int_fetch_xor);
    insert_simple!("rt_atomic_int_free", atomic::rt_atomic_int_free);
    insert_simple!("rt_atomic_int_load", atomic::rt_atomic_int_load);
    insert_simple!("rt_atomic_int_new", atomic::rt_atomic_int_new);
    insert_simple!("rt_atomic_int_store", atomic::rt_atomic_int_store);
    insert_simple!("rt_atomic_int_swap", atomic::rt_atomic_int_swap);
    insert_simple!("rt_atomic_load", atomic::rt_atomic_load_fn);
    insert_simple!("rt_atomic_load_u32", atomic::rt_atomic_load_u32);
    insert_simple!("rt_atomic_load_u64", atomic::rt_atomic_load_u64);
    insert_simple!("rt_atomic_new", atomic::rt_atomic_new_fn);
    insert_simple!("rt_atomic_store", atomic::rt_atomic_store_fn);
    insert_simple!("rt_atomic_store_u32", atomic::rt_atomic_store_u32);
    insert_simple!("rt_atomic_store_u64", atomic::rt_atomic_store_u64);
    insert_simple!("rt_atomic_store_u8", atomic::rt_atomic_store_u8);
    insert_simple!("rt_atomic_swap", atomic::rt_atomic_swap_fn);
    insert_simple!("rt_spin_loop_hint", atomic::rt_spin_loop_hint);
    insert_simple!("rt_base64_decode", crypto::rt_base64_decode);
    insert_simple!("rt_base64_encode", crypto::rt_base64_encode);
    insert_simple!("rt_base64url_decode", crypto::rt_base64url_decode);
    insert_simple!("rt_base64url_encode", crypto::rt_base64url_encode);
    insert_simple!("rt_xxh3_128_text", crypto::rt_xxh3_128_text);
    insert_simple!("rt_black_box", file_io::rt_black_box);
    insert_simple!("__rt_btreemap_clear", collections::__rt_btreemap_clear);
    insert_simple!("__rt_btreemap_contains_key", collections::__rt_btreemap_contains_key);
    insert_simple!("__rt_btreemap_entries", collections::__rt_btreemap_entries);
    insert_simple!("__rt_btreemap_first_key", collections::__rt_btreemap_first_key);
    insert_simple!("__rt_btreemap_get", collections::__rt_btreemap_get);
    insert_simple!("__rt_btreemap_insert", collections::__rt_btreemap_insert);
    insert_simple!("__rt_btreemap_keys", collections::__rt_btreemap_keys);
    insert_simple!("__rt_btreemap_last_key", collections::__rt_btreemap_last_key);
    insert_simple!("__rt_btreemap_len", collections::__rt_btreemap_len);
    insert_simple!("__rt_btreemap_new", collections::__rt_btreemap_new);
    insert_simple!("__rt_btreemap_remove", collections::__rt_btreemap_remove);
    insert_simple!("__rt_btreemap_values", collections::__rt_btreemap_values);
    insert_simple!("__rt_btreeset_clear", collections::__rt_btreeset_clear);
    insert_simple!("__rt_btreeset_contains", collections::__rt_btreeset_contains);
    insert_simple!("__rt_btreeset_difference", collections::__rt_btreeset_difference);
    insert_simple!("__rt_btreeset_first", collections::__rt_btreeset_first);
    insert_simple!("__rt_btreeset_insert", collections::__rt_btreeset_insert);
    insert_simple!("__rt_btreeset_intersection", collections::__rt_btreeset_intersection);
    insert_simple!("__rt_btreeset_is_subset", collections::__rt_btreeset_is_subset);
    insert_simple!("__rt_btreeset_is_superset", collections::__rt_btreeset_is_superset);
    insert_simple!("__rt_btreeset_last", collections::__rt_btreeset_last);
    insert_simple!("__rt_btreeset_len", collections::__rt_btreeset_len);
    insert_simple!("__rt_btreeset_new", collections::__rt_btreeset_new);
    insert_simple!("__rt_btreeset_remove", collections::__rt_btreeset_remove);
    insert_simple!(
        "__rt_btreeset_symmetric_difference",
        collections::__rt_btreeset_symmetric_difference
    );
    insert_simple!("__rt_btreeset_to_array", collections::__rt_btreeset_to_array);
    insert_simple!("__rt_btreeset_union", collections::__rt_btreeset_union);
    insert_simple!("rt_byte_array_new", sffi_array::rt_byte_array_new_fn);
    insert_simple!("rt_byte_array_new_len", sffi_array::rt_byte_array_new_len_fn);
    insert_simple!("rt_byte_array_from_hex", sffi_array::rt_byte_array_from_hex_fn);
    insert_simple!("rt_array_from_hex_bytes", sffi_array::rt_array_from_hex_bytes_fn);
    insert_simple!("rt_byte_char", conversion::rt_byte_char_fn);
    insert_simple!("rt_tls_wire_from_bytes", conversion::rt_tls_wire_from_bytes_fn);
    insert_simple!("rt_char_from_code", conversion::rt_char_from_code_fn);
    insert_simple!("rt_tuple_get", conversion::rt_tuple_get_fn);
    insert_simple!("rt_tuple_len", conversion::rt_tuple_len_fn);
    insert_simple!("rt_tuple_new", conversion::rt_tuple_new_fn);
    insert_simple!("rt_tuple_set", conversion::rt_tuple_set_fn);
    insert_simple!("rt_bytes_alloc", file_io::rt_bytes_alloc);
    insert_simple!("rt_bytes_from_raw", file_io::rt_bytes_from_raw);
    insert_simple!("rt_u32s_from_raw", file_io::rt_u32s_from_raw);
    insert_simple!("rt_write_u32s_to_raw", file_io::rt_write_u32s_to_raw);
    insert_simple!("rt_write_u32s_strided_to_raw", file_io::rt_write_u32s_strided_to_raw);
    insert_simple!("rt_bytes_to_text", conversion::rt_bytes_to_text_fn);
    insert_simple!("rt_bytes_u32_le_at", sffi_array::rt_bytes_u32_le_at_fn);
    insert_simple!("rt_bytes_u64_le_at", sffi_array::rt_bytes_u64_le_at_fn);
    insert_simple!("rt_bytes_u8_at", sffi_array::rt_bytes_u8_at_fn);
    insert_simple!("rt_arm_array_len_u32", sffi_array::rt_arm_array_len_u32_fn);
    insert_simple!("rt_arm_array_get_byte_u32", sffi_array::rt_arm_array_get_byte_u32_fn);
    insert_simple!("rt_bytes_u8_set", sffi_array::rt_bytes_u8_set_fn);
    // @cfg(arm64) loader byte helpers: the interpreter selects @cfg by host arch,
    // so an aarch64 host reaches these from os/kernel/loader. See arm_loader.rs.
    insert_simple!("rt_arm_array_clone_bytes", arm_loader::rt_arm_array_clone_bytes_fn);
    insert_simple!("rt_arm_array_slice_bytes", arm_loader::rt_arm_array_slice_bytes_fn);
    insert_simple!("rt_arm_elf64_pt_load_count", arm_loader::rt_arm_elf64_pt_load_count_fn);
    insert_simple!("rt_arm_elf64_entry", arm_loader::rt_arm_elf64_entry_fn);
    insert_simple!("rt_arm_elf64_pt_load_offset", arm_loader::rt_arm_elf64_pt_load_offset_fn);
    insert_simple!("rt_arm_elf64_pt_load_vaddr", arm_loader::rt_arm_elf64_pt_load_vaddr_fn);
    insert_simple!("rt_arm_elf64_pt_load_filesz", arm_loader::rt_arm_elf64_pt_load_filesz_fn);
    insert_simple!("rt_arm_elf64_pt_load_memsz", arm_loader::rt_arm_elf64_pt_load_memsz_fn);
    insert_simple!("rt_arm_elf64_pt_load_flags", arm_loader::rt_arm_elf64_pt_load_flags_fn);
    insert_simple!("rt_arm_elf64_pt_load_align", arm_loader::rt_arm_elf64_pt_load_align_fn);
    insert_simple!("rt_arm_smf_elf_stub_size", arm_loader::rt_arm_smf_elf_stub_size_fn);
    insert_simple!("rt_f64_array_alloc", file_io::rt_f64_array_alloc);
    insert_simple!("rt_f32_array_alloc", file_io::rt_f32_array_alloc);
    insert_simple!("rt_i64_array_alloc", file_io::rt_i64_array_alloc);
    insert_simple!("rt_i32_array_alloc", file_io::rt_i32_array_alloc);
    // CPU identity + CPUID. Defined only in src/runtime/runtime_native.c until
    // 2026-08-21, so interpreter mode reported "unknown extern function" and
    // simd_capabilities.spl's detect_capabilities() could not run. See
    // doc/08_tracking/bug/interpreter_raw_array_and_glob_import_gaps_2026-08-21.md item 6.
    insert_simple!("rt_cpu_is_x86_64", simd::rt_cpu_is_x86_64);
    insert_simple!("rt_cpu_is_aarch64", simd::rt_cpu_is_aarch64);
    insert_simple!("rt_cpu_is_riscv64", simd::rt_cpu_is_riscv64);
    insert_simple!("rt_cpuid", simd::rt_cpuid);
    insert_simple!("rt_cpuid_tuple", simd::rt_cpuid);
    insert_simple!("rt_xgetbv", simd::rt_xgetbv);
    // Host SIMD probes used by simd_capabilities.spl (missing until 2026-10-31:
    // the seed native-build worker died with `unknown extern function:
    // rt_is_darwin_arm64`).
    insert_simple!("rt_getauxval", simd::rt_getauxval);
    insert_simple!("rt_is_darwin_arm64", simd::rt_is_darwin_arm64);
    insert_simple!("rt_sysctlbyname_i32", simd::rt_sysctlbyname_i32);
    insert_simple!("rt_riscv_read_vlenb", simd::rt_riscv_read_vlenb);
    insert_simple!("rt_sve_read_vl_bytes", simd::rt_sve_read_vl_bytes);
    insert_simple!("rt_riscv_has_v_ext", simd::rt_riscv_has_v_ext);
    insert_simple!("rt_riscv_hwprobe", simd::rt_riscv_hwprobe);
    insert_simple!("rt_cuda_sm_version", simd::rt_cuda_sm_version);
    insert_simple!("rt_cargo_build", cargo::rt_cargo_build);
    insert_simple!("rt_cargo_check", cargo::rt_cargo_check);
    insert_simple!("rt_cargo_clean", cargo::rt_cargo_clean);
    insert_simple!("rt_cargo_fmt", cargo::rt_cargo_fmt);
    insert_simple!("rt_cargo_lint", cargo::rt_cargo_lint);
    insert_simple!("rt_cargo_test", cargo::rt_cargo_test);
    insert_simple!("rt_cargo_test_doc", cargo::rt_cargo_test_doc);
    insert_simple!("rt_channel_close", concurrency::rt_channel_close);
    insert_simple!("rt_channel_is_closed", concurrency::rt_channel_is_closed);
    insert_simple!("rt_channel_new", concurrency::rt_channel_new);
    insert_simple!("rt_channel_new_bounded", concurrency::rt_channel_new_bounded);
    insert_simple!("rt_pool_is_done", concurrency::rt_pool_is_done);
    insert_simple!("rt_pool_join", concurrency::rt_pool_join);
    insert_simple!("rt_pool_submit", concurrency::rt_pool_submit);
    insert_simple!("rt_pool_set_parallelism", concurrency::rt_pool_set_parallelism);
    insert_simple!("rt_pool_get_parallelism", concurrency::rt_pool_get_parallelism);
    insert_simple!("rt_pool_submitted_count", concurrency::rt_pool_submitted_count);
    insert_simple!("rt_pool_completed_count", concurrency::rt_pool_completed_count);
    insert_simple!("rt_pool_pending_count", concurrency::rt_pool_pending_count);
    insert_simple!("rt_pool_busy_count", concurrency::rt_pool_busy_count);
    insert_simple!("rt_pool_blocked_count", concurrency::rt_pool_blocked_count);
    insert_simple!(
        "rt_pool_uses_global_fifo_queue",
        concurrency::rt_pool_uses_global_fifo_queue
    );
    insert_simple!("rt_pool_uses_work_stealing", concurrency::rt_pool_uses_work_stealing);
    insert_simple!("rt_pool_safepoint", concurrency::rt_pool_safepoint);
    insert_simple!("rt_pool_state_create_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!(
        "rt_pool_state_try_submit_i64_v1",
        concurrency::rt_pool_state_v1_unavailable
    );
    insert_simple!("rt_pool_task_status_i64_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_pool_task_join_i64_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_pool_task_release_i64_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_pool_state_close_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_pool_state_join_idle_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!(
        "rt_pool_state_outstanding_v1",
        concurrency::rt_pool_state_v1_unavailable
    );
    insert_simple!("rt_pool_state_pending_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_pool_state_running_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_pool_state_completed_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_pool_state_destroy_v1", concurrency::rt_pool_state_v1_unavailable);
    insert_simple!("rt_channel_recv", concurrency::rt_channel_recv);
    insert_simple!("rt_channel_recv_checked", concurrency::rt_channel_recv_checked);
    insert_simple!("rt_channel_send", concurrency::rt_channel_send);
    insert_simple!("rt_channel_send_checked", concurrency::rt_channel_send_checked);
    insert_simple!("rt_channel_try_recv", concurrency::rt_channel_try_recv);
    insert_simple!("rt_channel_try_recv_checked", concurrency::rt_channel_try_recv_checked);
    insert_simple!("rt_native_eq", sffi_value::rt_native_eq_fn);
    insert_simple!("rt_native_neq", sffi_value::rt_native_neq_fn);
    insert_simple!("rt_text_eq_any", sffi_string::rt_text_eq_any_fn);
    insert_simple!("rt_cli_exit", cli::rt_cli_exit);
    insert_simple!("rt_cli_file_exists", cli::rt_cli_file_exists);
    insert_simple!("rt_cli_read_file", cli::rt_cli_read_file);
    insert_simple!("rt_cli_dispatch_rust", cli::rt_cli_dispatch_rust);
    insert_simple!("rt_cli_arg_at", cli::rt_cli_arg_at);
    insert_simple!("rt_cli_arg_count", cli::rt_cli_arg_count);
    insert_simple!("rt_cli_get_args", cli::rt_cli_get_args);
    insert_simple!("rt_cli_handle_add", cli::rt_cli_handle_add);
    insert_simple!("rt_cli_handle_cache", cli::rt_cli_handle_cache);
    insert_simple!("rt_cli_handle_compile", cli::rt_cli_handle_compile);
    insert_simple!("rt_cli_handle_diagram", cli::rt_cli_handle_diagram);
    insert_simple!("rt_cli_handle_env", cli::rt_cli_handle_env);
    insert_simple!("rt_cli_handle_init", cli::rt_cli_handle_init);
    insert_simple!("rt_cli_handle_install", cli::rt_cli_handle_install);
    insert_simple!("rt_cli_handle_linkers", cli::rt_cli_handle_linkers);
    insert_simple!("rt_cli_handle_list", cli::rt_cli_handle_list);
    insert_simple!("rt_cli_handle_lock", cli::rt_cli_handle_lock);
    insert_simple!("rt_cli_handle_remove", cli::rt_cli_handle_remove);
    insert_simple!("rt_cli_handle_run", cli::rt_cli_handle_run);
    insert_simple!("rt_cli_handle_targets", cli::rt_cli_handle_targets);
    insert_simple!("rt_cli_handle_tree", cli::rt_cli_handle_tree);
    insert_simple!("rt_cli_handle_update", cli::rt_cli_handle_update);
    insert_simple!("rt_cli_handle_web", cli::rt_cli_handle_web);
    insert_simple!("rt_cli_print_help", cli::rt_cli_print_help);
    insert_simple!("rt_cli_print_version", cli::rt_cli_print_version);
    insert_simple!("rt_cli_run_check", cli::rt_cli_run_check);
    insert_simple!("rt_cli_run_code", cli::rt_cli_run_code);
    insert_simple!("rt_cli_run_constr", cli::rt_cli_run_constr);
    insert_simple!("rt_cli_run_context", cli::rt_cli_run_context);
    insert_simple!("rt_cli_run_diff", cli::rt_cli_run_diff);
    insert_simple!("rt_cli_run_feature_gen", cli::rt_cli_run_feature_gen);
    insert_simple!("rt_cli_run_sffi_gen", cli::rt_cli_run_sffi_gen);
    insert_simple!("rt_cli_run_file", cli::rt_cli_run_file);
    insert_simple!("rt_cli_run_fmt", cli::rt_cli_run_fmt);
    insert_simple!("rt_cli_run_gen_lean", cli::rt_cli_run_gen_lean);
    insert_simple!("rt_cli_run_i18n", cli::rt_cli_run_i18n);
    insert_simple!("rt_cli_run_info", cli::rt_cli_run_info);
    insert_simple!("rt_cli_run_lint", cli::rt_cli_run_lint);
    insert_simple!("rt_cli_run_mcp", cli::rt_cli_run_mcp);
    insert_simple!("rt_cli_run_migrate", cli::rt_cli_run_migrate);
    insert_simple!("rt_cli_run_query", cli::rt_cli_run_query);
    insert_simple!("rt_cli_run_replay", cli::rt_cli_run_replay);
    insert_simple!("rt_cli_run_repl", cli::rt_cli_run_repl);
    insert_simple!("rt_cli_run_spec_coverage", cli::rt_cli_run_spec_coverage);
    insert_simple!("rt_cli_run_spec_gen", cli::rt_cli_run_spec_gen);
    insert_simple!("rt_cli_run_spipe_docgen", cli::rt_cli_run_spipe_docgen);
    insert_simple!("rt_cli_run_task_gen", cli::rt_cli_run_task_gen);
    insert_simple!("rt_cli_run_tests", cli::rt_cli_run_tests);
    insert_simple!("rt_cli_run_tests_process_args", cli::rt_cli_run_tests_process_args);
    insert_simple!("rt_cli_run_todo_gen", cli::rt_cli_run_todo_gen);
    insert_simple!("rt_cli_run_todo_scan", cli::rt_cli_run_todo_scan);
    insert_simple!("rt_cli_run_verify", cli::rt_cli_run_verify);
    insert_simple!("rt_cli_version", cli::rt_cli_version);
    insert_simple!("rt_cli_watch_file", cli::rt_cli_watch_file);
    insert_simple!("rt_compile_to_native", native_sffi::rt_compile_to_native);
    insert_simple!("rt_compile_to_native_with_opt", native_sffi::rt_compile_to_native);
    insert_simple!("rt_constant_time_compare", crypto::rt_constant_time_compare);
    insert_simple!("rt_context_generate", cli::rt_context_generate);
    insert_simple!("rt_context_stats", cli::rt_context_stats);
    insert_simple!("rt_coverage_clear", coverage::rt_coverage_clear);
    insert_simple!("rt_coverage_condition_probe", coverage::rt_coverage_condition_probe_fn);
    insert_simple!("rt_coverage_decision_probe", coverage::rt_coverage_decision_probe_fn);
    insert_simple!("rt_coverage_dump_sdn", coverage::rt_coverage_dump_sdn);
    insert_simple!("rt_coverage_enable", coverage::rt_coverage_enable_fn);
    insert_simple!("rt_coverage_enabled", coverage::rt_coverage_enabled);
    insert_simple!("rt_coverage_enable_timed", coverage::rt_coverage_enable_timed_fn);
    insert_simple!("rt_coverage_free_sdn", coverage::rt_coverage_free_sdn);
    insert_simple!(
        "rt_cranelift_append_block_param",
        cranelift::rt_cranelift_append_block_param
    );
    insert_simple!(
        "rt_cranelift_append_func_params",
        cranelift::rt_cranelift_append_func_params
    );
    insert_simple!(
        "rt_cranelift_aot_define_function",
        cranelift::rt_cranelift_aot_define_function
    );
    insert_simple!("rt_cranelift_band", cranelift::rt_cranelift_band);
    insert_simple!("rt_cranelift_bconst", cranelift::rt_cranelift_bconst);
    insert_simple!("rt_cranelift_begin_function", cranelift::rt_cranelift_begin_function);
    insert_simple!("rt_cranelift_bitcast", cranelift::rt_cranelift_bitcast);
    insert_simple!("rt_cranelift_block_param", cranelift::rt_cranelift_block_param);
    insert_simple!("rt_cranelift_bnot", cranelift::rt_cranelift_bnot);
    insert_simple!("rt_cranelift_bor", cranelift::rt_cranelift_bor);
    insert_simple!("rt_cranelift_brif", cranelift::rt_cranelift_brif);
    insert_simple!("rt_cranelift_bxor", cranelift::rt_cranelift_bxor);
    insert_simple!("rt_cranelift_call_args_clear", cranelift::rt_cranelift_call_args_clear);
    insert_simple!("rt_cranelift_call_arg", cranelift::rt_cranelift_call_arg);
    insert_simple!("rt_cranelift_call", cranelift::rt_cranelift_call);
    insert_simple!(
        "rt_cranelift_call_function_ptr",
        cranelift::rt_cranelift_call_function_ptr
    );
    insert_simple!("rt_cranelift_call_indirect", cranelift::rt_cranelift_call_indirect);
    insert_simple!("rt_cranelift_create_block", cranelift::rt_cranelift_create_block);
    insert_simple!(
        "rt_cranelift_declare_function",
        cranelift::rt_cranelift_declare_function
    );
    insert_simple!(
        "rt_cranelift_declare_string_data",
        cranelift::rt_cranelift_declare_string_data
    );
    insert_simple!(
        "rt_cranelift_declare_global_data",
        cranelift::rt_cranelift_declare_global_data
    );
    insert_simple!(
        "rt_cranelift_declare_global_data_v2",
        cranelift::rt_cranelift_declare_global_data_v2
    );
    insert_simple!(
        "rt_cranelift_data_addr_in_func",
        cranelift::rt_cranelift_data_addr_in_func
    );
    insert_simple!(
        "rt_cranelift_function_addr_in_func",
        cranelift::rt_cranelift_function_addr_in_func
    );
    insert_simple!("rt_cranelift_define_function", cranelift::rt_cranelift_define_function);
    insert_simple!("rt_cranelift_emit_object", cranelift::rt_cranelift_emit_object);
    insert_simple!("rt_cranelift_emit_object_raw", cranelift::rt_cranelift_emit_object_raw);
    insert_simple!("rt_cranelift_end_function", cranelift::rt_cranelift_end_function);
    insert_simple!("rt_cranelift_fadd", cranelift::rt_cranelift_fadd);
    insert_simple!("rt_cranelift_fcmp", cranelift::rt_cranelift_fcmp);
    insert_simple!("rt_cranelift_fconst", cranelift::rt_cranelift_fconst);
    insert_simple!("rt_cranelift_fcvt_from_sint", cranelift::rt_cranelift_fcvt_from_sint);
    insert_simple!("rt_cranelift_fcvt_from_uint", cranelift::rt_cranelift_fcvt_from_uint);
    insert_simple!("rt_cranelift_fcvt_to_sint", cranelift::rt_cranelift_fcvt_to_sint);
    insert_simple!("rt_cranelift_fcvt_to_uint", cranelift::rt_cranelift_fcvt_to_uint);
    insert_simple!("rt_cranelift_fdiv", cranelift::rt_cranelift_fdiv);
    insert_simple!("rt_cranelift_fdemote", cranelift::rt_cranelift_fdemote);
    insert_simple!("rt_cranelift_finalize_module", cranelift::rt_cranelift_finalize_module);
    insert_simple!("rt_cranelift_fmul", cranelift::rt_cranelift_fmul);
    insert_simple!("rt_cranelift_fpromote", cranelift::rt_cranelift_fpromote);
    insert_simple!("rt_cranelift_free_module", cranelift::rt_cranelift_free_module);
    insert_simple!("rt_cranelift_fsub", cranelift::rt_cranelift_fsub);
    insert_simple!(
        "rt_cranelift_get_function_ptr",
        cranelift::rt_cranelift_get_function_ptr
    );
    insert_simple!("rt_cranelift_iadd", cranelift::rt_cranelift_iadd);
    insert_simple!("rt_cranelift_icmp", cranelift::rt_cranelift_icmp);
    insert_simple!("rt_cranelift_iconst", cranelift::rt_cranelift_iconst);
    insert_simple!("rt_cranelift_imul", cranelift::rt_cranelift_imul);
    insert_simple!("rt_cranelift_ireduce", cranelift::rt_cranelift_ireduce);
    insert_simple!("rt_cranelift_ishl", cranelift::rt_cranelift_ishl);
    insert_simple!("rt_cranelift_isub", cranelift::rt_cranelift_isub);
    insert_simple!("rt_cranelift_import_function", cranelift::rt_cranelift_import_function);
    insert_simple!("rt_cranelift_jump", cranelift::rt_cranelift_jump);
    insert_simple!("rt_cranelift_load", cranelift::rt_cranelift_load);
    insert_simple!("rt_cranelift_module_new", cranelift::rt_cranelift_module_new);
    insert_simple!("rt_cranelift_new_aot_module", cranelift::rt_cranelift_new_aot_module);
    insert_simple!(
        "rt_cranelift_new_aot_module_triple",
        cranelift::rt_cranelift_new_aot_module_triple
    );
    insert_simple!(
        "spl_cranelift_new_aot_module_config_v2",
        cranelift::spl_cranelift_new_aot_module_config_v2
    );
    insert_simple!("spl_cranelift_aot_isa_feature_v2", cranelift::spl_cranelift_aot_isa_feature_v2);
    insert_simple!("spl_cranelift_aot_opt_level_v2", cranelift::spl_cranelift_aot_opt_level_v2);
    insert_simple!("rt_cranelift_new_module", cranelift::rt_cranelift_new_module);
    insert_simple!("rt_cranelift_new_signature", cranelift::rt_cranelift_new_signature);
    insert_simple!("rt_cranelift_null", cranelift::rt_cranelift_null);
    insert_simple!("rt_cranelift_return", cranelift::rt_cranelift_return);
    insert_simple!("rt_cranelift_return_void", cranelift::rt_cranelift_return_void);
    insert_simple!("rt_cranelift_sdiv", cranelift::rt_cranelift_sdiv);
    insert_simple!("rt_cranelift_seal_all_blocks", cranelift::rt_cranelift_seal_all_blocks);
    insert_simple!("rt_cranelift_seal_block", cranelift::rt_cranelift_seal_block);
    insert_simple!("rt_cranelift_sextend", cranelift::rt_cranelift_sextend);
    insert_simple!("rt_cranelift_sig_add_param", cranelift::rt_cranelift_sig_add_param);
    insert_simple!("rt_cranelift_sig_set_return", cranelift::rt_cranelift_sig_set_return);
    insert_simple!("rt_cranelift_srem", cranelift::rt_cranelift_srem);
    insert_simple!("rt_cranelift_sshr", cranelift::rt_cranelift_sshr);
    insert_simple!("rt_cranelift_stack_addr", cranelift::rt_cranelift_stack_addr);
    insert_simple!("rt_cranelift_stack_slot", cranelift::rt_cranelift_stack_slot);
    insert_simple!("rt_cranelift_store", cranelift::rt_cranelift_store);
    insert_simple!("rt_cranelift_switch_to_block", cranelift::rt_cranelift_switch_to_block);
    insert_simple!("rt_cranelift_trap", cranelift::rt_cranelift_trap);
    insert_simple!("rt_cranelift_udiv", cranelift::rt_cranelift_udiv);
    insert_simple!("rt_cranelift_uextend", cranelift::rt_cranelift_uextend);
    insert_simple!("rt_cranelift_urem", cranelift::rt_cranelift_urem);
    insert_simple!("rt_cranelift_ushr", cranelift::rt_cranelift_ushr);
    insert_simple!("rt_cstring_to_text", coverage::rt_cstring_to_text);
    insert_simple!("rt_cstring_to_text", wsffi::rt_cstring_to_text);
    insert_simple!("rt_cuda_available", gpu::rt_cuda_available_fn);
    insert_simple!("rt_cuda_ctx_create", gpu::rt_cuda_ctx_create_fn);
    insert_simple!("rt_cuda_ctx_set_current", gpu::rt_cuda_ctx_set_current_fn);
    insert_simple!("rt_cuda_ctx_destroy", gpu::rt_cuda_ctx_destroy_fn);
    insert_simple!("rt_cuda_ctx_synchronize", gpu::rt_cuda_ctx_synchronize_fn);
    insert_simple!("rt_cuda_event_create", gpu::rt_cuda_event_create_fn);
    insert_simple!("rt_cuda_mem_host_alloc", gpu::rt_cuda_mem_host_alloc_fn);
    insert_simple!("rt_cuda_mem_host_free", gpu::rt_cuda_mem_host_free_fn);
    insert_simple!("rt_cuda_mem_host_get_device_pointer", gpu::rt_cuda_mem_host_get_device_pointer_fn);
    insert_simple!("rt_cuda_device_get_attribute", gpu::rt_cuda_device_get_attribute_fn);
    insert_simple!("rt_cuda_event_record", gpu::rt_cuda_event_record_fn);
    insert_simple!("rt_cuda_event_synchronize", gpu::rt_cuda_event_synchronize_fn);
    insert_simple!("rt_cuda_event_elapsed_ns", gpu::rt_cuda_event_elapsed_ns_fn);
    insert_simple!("rt_cuda_event_destroy", gpu::rt_cuda_event_destroy_fn);
    insert_simple!("rt_vulkan_timestamp_supported", gpu::rt_vulkan_timestamp_supported_fn);
    insert_simple!(
        "rt_vulkan_timestamp_period_fnum",
        gpu::rt_vulkan_timestamp_period_fnum_fn
    );
    insert_simple!("rt_vulkan_query_elapsed_ns", gpu::rt_vulkan_query_elapsed_ns_fn);
    insert_simple!(
        "rt_cuda_device_compute_capability",
        gpu::rt_cuda_device_compute_capability_fn
    );
    insert_simple!("rt_cuda_device_count", gpu::rt_cuda_device_count_fn);
    insert_simple!("rt_cuda_device_get", gpu::rt_cuda_device_get_fn);
    insert_simple!("rt_cuda_device_identity", gpu::rt_cuda_device_identity_fn);
    insert_simple!("rt_cuda_device_name", gpu::rt_cuda_device_name_fn);
    insert_simple!("rt_cuda_f64_binary_op", gpu::rt_cuda_f64_binary_op_fn);
    insert_simple!("rt_cuda_f64_minmax", gpu::rt_cuda_f64_minmax_fn);
    insert_simple!("rt_cuda_f64_scalar_div", gpu::rt_cuda_f64_scalar_div_fn);
    insert_simple!("rt_cuda_f64_slice_1d", gpu::rt_cuda_f64_slice_1d_fn);
    insert_simple!("rt_cuda_f64_slice_2d", gpu::rt_cuda_f64_slice_2d_fn);
    insert_simple!("rt_cuda_f64_sum_axis", gpu::rt_cuda_f64_sum_axis_fn);
    insert_simple!("rt_cuda_f64_sum", gpu::rt_cuda_f64_sum_fn);
    insert_simple!("rt_cuda_get_error_string", gpu::rt_cuda_get_error_string_fn);
    insert_simple!("rt_cuda_init", gpu::rt_cuda_init_fn);
    insert_simple!("rt_cuda_launch_kernel", gpu::rt_cuda_launch_kernel_fn);
    insert_simple!("rt_cuda_launch_kernel_ex", gpu::rt_cuda_launch_kernel_ex_fn);
    insert_simple!("rt_cuda_mem_alloc", gpu::rt_cuda_mem_alloc_fn);
    insert_simple!("rt_cuda_memcpy_dtod", gpu::rt_cuda_memcpy_dtod_fn);
    insert_simple!("rt_cuda_memcpy_dtoh", gpu::rt_cuda_memcpy_dtoh_fn);
    insert_simple!("rt_cuda_memcpy_htod", gpu::rt_cuda_memcpy_htod_fn);
    insert_simple!("rt_cuda_memcpy_htod_array", gpu::rt_cuda_memcpy_htod_array_fn);
    insert_simple!("rt_cuda_mem_free", gpu::rt_cuda_mem_free_fn);
    insert_simple!("rt_cuda_memset", gpu::rt_cuda_memset_fn);
    insert_simple!("rt_cuda_stream_create", gpu::rt_cuda_stream_create_fn);
    insert_simple!("rt_cuda_stream_destroy", gpu::rt_cuda_stream_destroy_fn);
    insert_simple!("rt_cuda_stream_synchronize", gpu::rt_cuda_stream_synchronize_fn);
    insert_simple!("rt_cuda_memset_d32", gpu::rt_cuda_memset_d32_fn);
    insert_simple!("rt_cuda_module_get_function", gpu::rt_cuda_module_get_function_fn);
    insert_simple!("rt_cuda_module_load_data", gpu::rt_cuda_module_load_data_fn);
    insert_simple!("rt_cuda_module_load_data_array", gpu::rt_cuda_module_load_data_array_fn);
    insert_simple!("rt_cuda_module_load_data_bytes", gpu::rt_cuda_module_load_data_bytes_fn);
    insert_simple!(
        "rt_cuda_launch_kernel_name_array",
        gpu::rt_cuda_launch_kernel_name_array_fn
    );
    insert_simple!("rt_cuda_module_load", gpu::rt_cuda_module_load_fn);
    insert_simple!("rt_cuda_module_unload", gpu::rt_cuda_module_unload_fn);
    insert_simple!("rt_cuda_sync", gpu::rt_cuda_sync_fn);
    insert_simple!(
        "rt_cuda_vulkan_interop_supported",
        gpu::rt_cuda_vulkan_interop_supported_fn
    );
    insert_simple!(
        "rt_cuda_import_external_memory_fd",
        gpu::rt_cuda_import_external_memory_fd_fn
    );
    insert_simple!(
        "rt_cuda_external_memory_devptr",
        gpu::rt_cuda_external_memory_devptr_fn
    );
    insert_simple!(
        "rt_cuda_destroy_external_memory",
        gpu::rt_cuda_destroy_external_memory_fn
    );
    insert_simple!(
        "rt_cuda_import_external_semaphore_fd",
        gpu::rt_cuda_import_external_semaphore_fd_fn
    );
    insert_simple!(
        "rt_cuda_wait_external_semaphore",
        gpu::rt_cuda_wait_external_semaphore_fn
    );
    insert_simple!(
        "rt_cuda_signal_external_semaphore",
        gpu::rt_cuda_signal_external_semaphore_fn
    );
    insert_simple!(
        "rt_cuda_destroy_external_semaphore",
        gpu::rt_cuda_destroy_external_semaphore_fn
    );
    insert_simple!("rt_gpu_mem_live_bytes", gpu::rt_gpu_mem_live_bytes_fn);
    insert_simple!("rt_gpu_mem_peak_bytes", gpu::rt_gpu_mem_peak_bytes_fn);
    insert_simple!(
        "rt_engine2d_rocm_download_pixels",
        gpu_rocm::rt_engine2d_rocm_download_pixels_fn
    );
    insert_simple!(
        "rt_engine2d_rocm_upload_host_buf",
        gpu_rocm::rt_engine2d_rocm_upload_host_buf_fn
    );
    insert_simple!(
        "rt_engine2d_rocm_upload_pixels",
        gpu_rocm::rt_engine2d_rocm_upload_pixels_fn
    );
    insert_simple!("rt_metal_alloc_buffer", gpu::rt_metal_alloc_buffer_fn);
    insert_simple!("rt_metal_begin_render_pass", gpu::rt_metal_begin_render_pass_fn);
    insert_simple!("rt_metal_buffer_download", gpu::rt_metal_buffer_download_fn);
    insert_simple!("rt_metal_buffer_download_raw", gpu::rt_metal_buffer_download_raw_fn);
    insert_simple!("rt_metal_buffer_upload", gpu::rt_metal_buffer_upload_fn);
    insert_simple!("rt_metal_buffer_upload_raw", gpu::rt_metal_buffer_upload_raw_fn);
    insert_simple!("rt_metal_commit_command_buffer", gpu::rt_metal_commit_command_buffer_fn);
    insert_simple!("rt_metal_compile_shader", gpu::rt_metal_compile_shader_fn);
    insert_simple!("rt_metal_load_library_array", gpu::rt_metal_load_library_array_fn);
    insert_simple!("rt_font_load_array", gpu::rt_font_load_array_fn);
    // Font SFFI behind a generation-checked handle table (font.rs): Simple
    // never sees a raw FontData*/BitmapData* pointer.
    insert_simple!("rt_font_load", font::rt_font_load_fn);
    insert_simple!("rt_font_free", font::rt_font_free_fn);
    insert_simple!("rt_font_glyph_index", font::rt_font_glyph_index_fn);
    insert_simple!("rt_font_glyph_bitmap", font::rt_font_glyph_bitmap_fn);
    insert_simple!("rt_font_glyph_advance", font::rt_font_glyph_advance_fn);
    insert_simple!("rt_font_glyph_bitmap_index", font::rt_font_glyph_bitmap_index_fn);
    insert_simple!("rt_font_glyph_advance_index", font::rt_font_glyph_advance_index_fn);
    insert_simple!("rt_font_line_height", font::rt_font_line_height_fn);
    insert_simple!("rt_font_ascent", font::rt_font_ascent_fn);
    insert_simple!("rt_font_bitmap_width", font::rt_font_bitmap_width_fn);
    insert_simple!("rt_font_bitmap_height", font::rt_font_bitmap_height_fn);
    insert_simple!("rt_font_bitmap_get_pixel", font::rt_font_bitmap_get_pixel_fn);
    insert_simple!("rt_font_bitmap_free", font::rt_font_bitmap_free_fn);
    insert_simple!("rt_metal_create_command_buffer", gpu::rt_metal_create_command_buffer_fn);
    insert_simple!(
        "rt_metal_destroy_command_buffer",
        gpu::rt_metal_destroy_command_buffer_fn
    );
    insert_simple!("rt_metal_create_command_queue", gpu::rt_metal_create_command_queue_fn);
    insert_simple!(
        "rt_metal_create_compute_encoder",
        gpu::rt_metal_create_compute_encoder_fn
    );
    insert_simple!(
        "rt_metal_create_compute_pipeline",
        gpu::rt_metal_create_compute_pipeline_fn
    );
    insert_simple!("rt_metal_create_device", gpu::rt_metal_create_device_fn);
    insert_simple!(
        "rt_metal_create_render_pipeline",
        gpu::rt_metal_create_render_pipeline_fn
    );
    insert_simple!("rt_metal_create_sampler", gpu::rt_metal_create_sampler_fn);
    insert_simple!("rt_metal_create_swapchain", gpu::rt_metal_create_swapchain_fn);
    insert_simple!("rt_metal_create_texture", gpu::rt_metal_create_texture_fn);
    insert_simple!("rt_metal_destroy_command_queue", gpu::rt_metal_destroy_command_queue_fn);
    insert_simple!("rt_metal_destroy_device", gpu::rt_metal_destroy_device_fn);
    insert_simple!("rt_metal_destroy_pipeline", gpu::rt_metal_destroy_pipeline_fn);
    insert_simple!(
        "rt_metal_destroy_render_pipeline",
        gpu::rt_metal_destroy_render_pipeline_fn
    );
    insert_simple!("rt_metal_destroy_sampler", gpu::rt_metal_destroy_sampler_fn);
    insert_simple!("rt_metal_destroy_shader", gpu::rt_metal_destroy_shader_fn);
    insert_simple!("rt_metal_destroy_swapchain", gpu::rt_metal_destroy_swapchain_fn);
    insert_simple!("rt_metal_device_count", gpu::rt_metal_device_count_fn);
    insert_simple!("rt_metal_device_memory", gpu::rt_metal_device_memory_fn);
    insert_simple!("rt_metal_device_name", gpu::rt_metal_device_name_fn);
    insert_simple!("rt_metal_dispatch_compute", gpu::rt_metal_dispatch_compute_fn);
    insert_simple!("rt_metal_draw_indexed", gpu::rt_metal_draw_indexed_fn);
    insert_simple!("rt_metal_draw_primitives", gpu::rt_metal_draw_primitives_fn);
    insert_simple!("rt_metal_end_compute_encoder", gpu::rt_metal_end_compute_encoder_fn);
    insert_simple!(
        "rt_metal_destroy_compute_encoder",
        gpu::rt_metal_destroy_compute_encoder_fn
    );
    insert_simple!("rt_metal_end_render_pass", gpu::rt_metal_end_render_pass_fn);
    insert_simple!("rt_metal_free_buffer", gpu::rt_metal_free_buffer_fn);
    insert_simple!("rt_metal_free_texture", gpu::rt_metal_free_texture_fn);
    insert_simple!("rt_metal_get_last_error", gpu::rt_metal_get_last_error_fn);
    insert_simple!("rt_metal_init", gpu::rt_metal_init_fn);
    insert_simple!("rt_metal_is_available", gpu::rt_metal_is_available_fn);
    insert_simple!("rt_metal_present", gpu::rt_metal_present_fn);
    insert_simple!("rt_metal_run_blit_frame", gpu::rt_metal_run_blit_frame_fn);
    insert_simple!("rt_metal_run_compute_frame", gpu::rt_metal_run_compute_frame_fn);
    insert_simple!("rt_metal_set_buffer", gpu::rt_metal_set_buffer_fn);
    insert_simple!("rt_metal_set_bytes", gpu::rt_metal_set_bytes_fn);
    insert_simple!("rt_metal_set_bytes_raw", gpu::rt_metal_set_bytes_raw_fn);
    insert_simple!("rt_metal_set_scissor", gpu::rt_metal_set_scissor_fn);
    insert_simple!("rt_metal_set_viewport", gpu::rt_metal_set_viewport_fn);
    insert_simple!("rt_metal_wait_completed", gpu::rt_metal_wait_completed_fn);
    insert_simple!(
        "rt_directx_execute_readback_checked",
        gpu::rt_directx_execute_readback_checked_fn
    );
    insert_simple!(
        "rt_directx_hardware_adapter_identity",
        gpu::rt_directx_hardware_adapter_identity_fn
    );
    insert_simple!("rt_rocm_device_count", gpu_rocm::rt_rocm_device_count_fn);
    insert_simple!("rt_rocm_device_get", gpu_rocm::rt_rocm_device_get_fn);
    insert_simple!("rt_rocm_device_identity", gpu_rocm::rt_rocm_device_identity_fn);
    insert_simple!("rt_rocm_device_memory", gpu_rocm::rt_rocm_device_memory_fn);
    insert_simple!("rt_rocm_device_name", gpu_rocm::rt_rocm_device_name_fn);
    insert_simple!("rt_rocm_compile_hsaco", gpu_rocm::rt_rocm_compile_hsaco_fn);
    insert_simple!("rt_rocm_create_stream", gpu_rocm::rt_rocm_create_stream_fn);
    insert_simple!("rt_rocm_destroy_stream", gpu_rocm::rt_rocm_destroy_stream_fn);
    insert_simple!("rt_rocm_free", gpu_rocm::rt_rocm_free_fn);
    insert_simple!("rt_rocm_get_device", gpu_rocm::rt_rocm_get_device_fn);
    insert_simple!("rt_rocm_get_function", gpu_rocm::rt_rocm_get_function_fn);
    insert_simple!("rt_rocm_get_last_error", gpu_rocm::rt_rocm_get_last_error_fn);
    insert_simple!("rt_rocm_init", gpu_rocm::rt_rocm_init_fn);
    insert_simple!("rt_rocm_is_available", gpu_rocm::rt_rocm_is_available_fn);
    insert_simple!("rt_rocm_kernel_get", gpu_rocm::rt_rocm_kernel_get_fn);
    insert_simple!("rt_rocm_launch_kernel", gpu_rocm::rt_rocm_launch_kernel_fn);
    insert_simple!("rt_rocm_malloc", gpu_rocm::rt_rocm_malloc_fn);
    insert_simple!("rt_rocm_mem_alloc", gpu_rocm::rt_rocm_mem_alloc_fn);
    insert_simple!("rt_rocm_mem_free", gpu_rocm::rt_rocm_mem_free_fn);
    insert_simple!("rt_rocm_memcpy_d2d", gpu_rocm::rt_rocm_memcpy_d2d_fn);
    insert_simple!("rt_rocm_memcpy_d2h", gpu_rocm::rt_rocm_memcpy_d2h_fn);
    insert_simple!("rt_rocm_memcpy_dtoh", gpu_rocm::rt_rocm_memcpy_dtoh_fn);
    insert_simple!("rt_rocm_memcpy_h2d", gpu_rocm::rt_rocm_memcpy_h2d_fn);
    insert_simple!("rt_rocm_memcpy_htod", gpu_rocm::rt_rocm_memcpy_htod_fn);
    insert_simple!("rt_rocm_memset", gpu_rocm::rt_rocm_memset_fn);
    insert_simple!("rt_rocm_module_load", gpu_rocm::rt_rocm_module_load_fn);
    insert_simple!("rt_rocm_set_device", gpu_rocm::rt_rocm_set_device_fn);
    insert_simple!("rt_rocm_shutdown", gpu_rocm::rt_rocm_shutdown_fn);
    insert_simple!("rt_rocm_stream_synchronize", gpu_rocm::rt_rocm_stream_synchronize_fn);
    insert_simple!("rt_rocm_synchronize", gpu_rocm::rt_rocm_synchronize_fn);
    insert_simple!("rt_rocm_unload_module", gpu_rocm::rt_rocm_unload_module_fn);
    insert_simple!("rt_current_dir", file_io::rt_current_dir);
    insert_simple!("rt_current_time_ms", time::rt_current_time_ms);
    insert_simple!("rt_time_now_unix_millis", time::rt_time_now_unix_millis);
    insert_simple!("rt_db_accel_bitmap_and_words", simd::rt_db_accel_bitmap_and_words);
    insert_simple!("rt_db_accel_bitmap_or_words", simd::rt_db_accel_bitmap_or_words);
    insert_simple!("rt_db_col_count", sffi_db::rt_db_col_count_fn);
    insert_simple!("rt_db_delete", sffi_db::rt_db_delete_fn);
    insert_simple!("rt_db_get", sffi_db::rt_db_get_fn);
    insert_simple!("rt_db_get_int", sffi_db::rt_db_get_int_fn);
    insert_simple!("rt_db_get_text", sffi_db::rt_db_get_text_fn);
    insert_simple!("rt_db_put", sffi_db::rt_db_put_fn);
    insert_simple!("rt_db_put_value_int", sffi_db::rt_db_put_value_int_fn);
    insert_simple!("rt_db_put_value_text", sffi_db::rt_db_put_value_text_fn);
    insert_simple!("rt_db_row_count", sffi_db::rt_db_row_count_fn);
    insert_simple!("rt_db_scan_range", sffi_db::rt_db_scan_range_fn);
    insert_simple!("rt_db_scan_result", sffi_db::rt_db_scan_result_fn);
    insert_simple!("rt_db_table_create", sffi_db::rt_db_table_create_fn);
    insert_simple!("rt_db_table_destroy", sffi_db::rt_db_table_destroy_fn);
    insert_simple!("rt_db_put_row3", sffi_db::rt_db_put_row3_fn);
    insert_simple!("rt_db_get_int_by_pk", sffi_db::rt_db_get_int_by_pk_fn);
    insert_simple!("rt_db_update_int", sffi_db::rt_db_update_int_fn);
    insert_simple!("rt_db_update_text", sffi_db::rt_db_update_text_fn);
    insert_simple!("rt_db_iput3", sffi_db::rt_db_iput3_fn);
    insert_simple!("rt_db_iget_int", sffi_db::rt_db_iget_int_fn);
    insert_simple!("rt_db_iupdate_int", sffi_db::rt_db_iupdate_int_fn);
    insert_simple!("rt_db_idelete", sffi_db::rt_db_idelete_fn);
    insert_simple!("rt_sqlite_open", sffi_db::rt_sqlite_open_fn);
    insert_simple!("rt_sqlite_open_memory", sffi_db::rt_sqlite_open_memory_fn);
    insert_simple!("rt_sqlite_close", sffi_db::rt_sqlite_close_fn);
    insert_simple!("rt_sqlite_execute", sffi_db::rt_sqlite_execute_fn);
    insert_simple!("rt_sqlite_execute_batch", sffi_db::rt_sqlite_execute_batch_fn);
    insert_simple!("rt_sqlite_query", sffi_db::rt_sqlite_query_fn);
    insert_simple!("rt_sqlite_query_next", sffi_db::rt_sqlite_query_next_fn);
    insert_simple!("rt_sqlite_query_done", sffi_db::rt_sqlite_query_done_fn);
    insert_simple!("rt_sqlite_column_count", sffi_db::rt_sqlite_column_count_fn);
    insert_simple!("rt_sqlite_column_name", sffi_db::rt_sqlite_column_name_fn);
    insert_simple!("rt_sqlite_column_text", sffi_db::rt_sqlite_column_text_fn);
    insert_simple!("rt_sqlite_column_int", sffi_db::rt_sqlite_column_int_fn);
    insert_simple!("rt_sqlite_column_float", sffi_db::rt_sqlite_column_float_fn);
    insert_simple!("rt_sqlite_column_type", sffi_db::rt_sqlite_column_type_fn);
    insert_simple!("rt_sqlite_prepare", sffi_db::rt_sqlite_prepare_fn);
    insert_simple!("rt_sqlite_bind_text", sffi_db::rt_sqlite_bind_text_fn);
    insert_simple!("rt_sqlite_bind_int", sffi_db::rt_sqlite_bind_int_fn);
    insert_simple!("rt_sqlite_bind_float", sffi_db::rt_sqlite_bind_float_fn);
    insert_simple!("rt_sqlite_bind_null", sffi_db::rt_sqlite_bind_null_fn);
    insert_simple!("rt_sqlite_reset", sffi_db::rt_sqlite_reset_fn);
    insert_simple!("rt_sqlite_finalize", sffi_db::rt_sqlite_finalize_fn);
    insert_simple!("rt_sqlite_begin", sffi_db::rt_sqlite_begin_fn);
    insert_simple!("rt_sqlite_commit", sffi_db::rt_sqlite_commit_fn);
    insert_simple!("rt_sqlite_rollback", sffi_db::rt_sqlite_rollback_fn);
    insert_simple!("rt_sqlite_last_insert_rowid", sffi_db::rt_sqlite_last_insert_rowid_fn);
    insert_simple!("rt_sqlite_changes", sffi_db::rt_sqlite_changes_fn);
    insert_simple!("rt_sqlite_error_message", sffi_db::rt_sqlite_error_message_fn);
    insert_simple!("rt_diagram_clear", diagram::rt_diagram_clear);
    insert_simple!("rt_diagram_disable", diagram::rt_diagram_disable);
    insert_simple!("rt_diagram_enable", diagram::rt_diagram_enable);
    insert_simple!("rt_diagram_free_string", diagram::rt_diagram_free_string);
    insert_simple!("rt_diagram_generate_arch", diagram::rt_diagram_generate_arch);
    insert_simple!("rt_diagram_generate_class", diagram::rt_diagram_generate_class);
    insert_simple!("rt_diagram_generate_sequence", diagram::rt_diagram_generate_sequence);
    insert_simple!("rt_diagram_is_enabled", diagram::rt_diagram_is_enabled);
    insert_simple!("rt_diagram_mark_architectural", diagram::rt_diagram_mark_architectural);
    insert_simple!("rt_diagram_trace_method", diagram::rt_diagram_trace_method);
    insert_simple!(
        "rt_diagram_trace_method_with_args",
        diagram::rt_diagram_trace_method_with_args
    );
    insert_simple!("rt_diagram_trace_return", diagram::rt_diagram_trace_return);
    insert_simple!("rt_dict_clear", sffi_dict::rt_dict_clear_fn);
    insert_simple!("rt_dict_contains", sffi_dict::rt_dict_contains_fn);
    insert_simple!("rt_dict_get", sffi_dict::rt_dict_get_fn);
    insert_simple!("rt_dict_keys", sffi_dict::rt_dict_keys_fn);
    insert_simple!("rt_dict_len", sffi_dict::rt_dict_len_fn);
    insert_simple!("rt_dict_new", sffi_dict::rt_dict_new_fn);
    insert_simple!("rt_dict_set", sffi_dict::rt_dict_set_fn);
    insert_simple!("rt_dict_values", sffi_dict::rt_dict_values_fn);
    insert_simple!("rt_dict_scope_read_bound_v1", sffi_dict::rt_dict_scope_read_bound_v1_fn);
    insert_simple!("rt_dict_scope_read_owner_v1", sffi_dict::rt_dict_scope_read_owner_v1_fn);
    insert_simple!("rt_dict_scope_read_epoch_v1", sffi_dict::rt_dict_scope_read_epoch_v1_fn);
    insert_simple!("rt_dict_scope_read_meta_v1", sffi_dict::rt_dict_scope_read_meta_v1_fn);
    insert_simple!("rt_dict_scope_read_slot_v1", sffi_dict::rt_dict_scope_read_slot_v1_fn);
    insert_simple!("rt_dir_create_all", file_io::rt_dir_create_all);
    insert_simple!("rt_dir_create", file_io::rt_dir_create);
    insert_simple!("rt_dir_exists", file_io::rt_dir_exists);
    insert_simple!("rt_dir_is_real_no_follow", file_io::rt_dir_is_real_no_follow);
    #[cfg(any(unix, windows))]
    {
        insert_simple!("rt_snapshot_symlink_create_nofollow_v1", snapshot_links::create);
        insert_simple!("rt_snapshot_symlink_match_nofollow_v1", snapshot_links::matches);
        insert_simple!("rt_snapshot_readonly_nofollow_v1", snapshot_links::readonly);
    }
    insert_simple!("rt_dir_glob", file_io::rt_dir_glob);
    insert_simple!("rt_dir_list", file_io::rt_dir_list);
    insert_simple!("rt_dir_remove_all", file_io::rt_dir_remove_all);
    insert_simple!("rt_dir_remove", file_io::rt_dir_remove);
    insert_simple!("rt_dir_walk", file_io::rt_dir_walk);
    insert_simple!("rt_list_dir_recursive", file_io::rt_list_dir_recursive);
    insert_simple!("rt_dns_lookup", interpreter_native_net::rt_dns_lookup_interp);
    insert_simple!(
        "rt_dns_lookup_cancel",
        interpreter_native_net::rt_dns_lookup_cancel_interp
    );
    insert_simple!(
        "rt_dns_lookup_poll",
        interpreter_native_net::rt_dns_lookup_poll_interp
    );
    insert_simple!(
        "rt_dns_lookup_start",
        interpreter_native_net::rt_dns_lookup_start_interp
    );
    insert_simple!(
        "rt_dyn_torch_tensor_from_bits_1d",
        torch::rt_dyn_torch_tensor_from_bits_1d
    );
    insert_simple!("rt_ecdsa_p256_sign", signatures::rt_ecdsa_p256_sign);
    insert_simple!("rt_ecdsa_p256_sign_checked", signatures::rt_ecdsa_p256_sign_checked);
    insert_simple!("rt_ecdsa_p256_verify", signatures::rt_ecdsa_p256_verify);
    insert_simple!("rt_ecdsa_p256_verify_checked", signatures::rt_ecdsa_p256_verify_checked);
    insert_simple!("rt_ed25519_sign", signatures::rt_ed25519_sign);
    insert_simple!("rt_ed25519_sign_checked", signatures::rt_ed25519_sign_checked);
    insert_simple!("rt_ed25519_sign_seed", signatures::rt_ed25519_sign_seed);
    insert_simple!("rt_ed25519_verify", signatures::rt_ed25519_verify);
    insert_simple!("rt_ed25519_verify_checked", signatures::rt_ed25519_verify_checked);
    insert_simple!("rt_entropy_hardware_ready", random::rt_entropy_hardware_ready_fn);
    insert_simple!("rt_entropy_fill", random::rt_entropy_fill_fn);
    insert_simple!("rt_env_all", system::rt_env_all);
    insert_simple!("rt_env_vars", system::rt_env_all);
    insert_simple!("rt_env_cwd", system::rt_env_cwd);
    insert_simple!("rt_env_define_var", env_sffi::rt_env_define);
    insert_simple!("rt_env_exists", system::rt_env_exists);
    insert_simple!("rt_env_free_handle", env_sffi::rt_env_free_handle);
    insert_simple!("rt_env_get_i64", system::rt_env_get_i64);
    insert_simple!("rt_env_get", system::rt_env_get);
    insert_simple!("rt_env_get_raw", system::rt_env_get_raw);
    insert_simple!("rt_env_get_counter_read", system::rt_env_get_counter_read);
    insert_simple!("rt_env_get_counter_reset", system::rt_env_get_counter_reset);
    insert_simple!("rt_lexer_source_set", system::rt_lexer_source_set);
    insert_simple!("rt_lexer_source_slice", system::rt_lexer_source_slice);
    insert_simple!("rt_env_get_var", env_sffi::rt_env_get_var);
    insert_simple!("rt_env_has_var", env_sffi::rt_env_has_var);
    insert_simple!("rt_env_home", system::rt_env_home);
    insert_simple!("sys_env_bool", system::sys_env_bool);
    insert_simple!("rt_env_new_handle", env_sffi::rt_env_new);
    insert_simple!("rt_env_pop_scope", env_sffi::rt_env_pop_scope);
    insert_simple!("rt_env_push_scope", env_sffi::rt_env_push_scope);
    insert_simple!("rt_env_remove", system::rt_env_remove);
    insert_simple!("rt_env_scope_depth", env_sffi::rt_env_scope_depth);
    insert_simple!("rt_env_set", system::rt_env_set);
    insert_simple!("rt_env_set_var", env_sffi::rt_env_set_var);
    insert_simple!("rt_env_snapshot", env_sffi::rt_env_snapshot);
    insert_simple!("rt_env_temp", system::rt_env_temp);
    insert_simple!("rt_env_var_count", env_sffi::rt_env_var_count);
    insert_simple!("rt_env_var_names", env_sffi::rt_env_var_names);
    insert_simple!(
        "rt_event_loop_close",
        interpreter_event_loop::rt_event_loop_close_interp
    );
    insert_simple!(
        "rt_event_loop_create",
        interpreter_event_loop::rt_event_loop_create_interp
    );
    insert_simple!(
        "rt_event_loop_deregister",
        interpreter_event_loop::rt_event_loop_deregister_interp
    );
    insert_simple!("rt_event_loop_poll", interpreter_event_loop::rt_event_loop_poll_interp);
    insert_simple!(
        "rt_event_loop_poll_get_fd",
        interpreter_event_loop::rt_event_loop_poll_get_fd_interp
    );
    insert_simple!(
        "rt_event_loop_poll_get_ready",
        interpreter_event_loop::rt_event_loop_poll_get_ready_interp
    );
    insert_simple!(
        "rt_event_loop_poll_get_token",
        interpreter_event_loop::rt_event_loop_poll_get_token_interp
    );
    insert_simple!(
        "rt_event_loop_register",
        interpreter_event_loop::rt_event_loop_register_interp
    );
    // Per-backend event loop externs for cross-platform PlatformEvent dispatch
    insert_simple!("rt_kqueue_create", interpreter_event_loop::rt_kqueue_create_interp);
    insert_simple!("rt_kqueue_register", interpreter_event_loop::rt_kqueue_register_interp);
    insert_simple!(
        "rt_kqueue_deregister",
        interpreter_event_loop::rt_kqueue_deregister_interp
    );
    insert_simple!("rt_kqueue_poll", interpreter_event_loop::rt_kqueue_poll_interp);
    insert_simple!("rt_kqueue_close", interpreter_event_loop::rt_kqueue_close_interp);
    insert_simple!("rt_iocp_create", interpreter_event_loop::rt_iocp_create_interp);
    insert_simple!("rt_iocp_register", interpreter_event_loop::rt_iocp_register_interp);
    insert_simple!("rt_iocp_deregister", interpreter_event_loop::rt_iocp_deregister_interp);
    insert_simple!("rt_iocp_poll", interpreter_event_loop::rt_iocp_poll_interp);
    insert_simple!("rt_iocp_close", interpreter_event_loop::rt_iocp_close_interp);
    insert_simple!(
        "rt_event_ports_create",
        interpreter_event_loop::rt_event_ports_create_interp
    );
    insert_simple!(
        "rt_event_ports_register",
        interpreter_event_loop::rt_event_ports_register_interp
    );
    insert_simple!(
        "rt_event_ports_deregister",
        interpreter_event_loop::rt_event_ports_deregister_interp
    );
    insert_simple!(
        "rt_event_ports_poll",
        interpreter_event_loop::rt_event_ports_poll_interp
    );
    insert_simple!(
        "rt_event_ports_close",
        interpreter_event_loop::rt_event_ports_close_interp
    );
    insert_simple!("rt_error_arg_count", error_sffi::rt_error_arg_count);
    insert_simple!("rt_error_division_by_zero", error_sffi::rt_error_division_by_zero);
    insert_simple!("rt_error_free", error_sffi::rt_error_free);
    insert_simple!("rt_error_index_oob", error_sffi::rt_error_index_oob);
    insert_simple!("rt_error_message", error_sffi::rt_error_message);
    insert_simple!("rt_error_semantic", error_sffi::rt_error_semantic);
    insert_simple!("rt_error_throw", error_sffi::rt_error_throw);
    insert_simple!("rt_error_type_mismatch", error_sffi::rt_error_type_mismatch);
    insert_simple!("rt_error_undefined_var", error_sffi::rt_error_undefined_var);
    insert_simple!("rt_exec", cranelift::rt_exec);
    insert_simple!("rt_execute_native", native_sffi::rt_execute_native);
    insert_simple!("rt_exit", system::rt_exit);
    insert_simple!("rt_fault_set_execution_limit", cli::rt_fault_set_execution_limit);
    insert_simple!(
        "rt_fault_set_max_recursion_depth",
        cli::rt_fault_set_max_recursion_depth
    );
    insert_simple!(
        "rt_fault_set_stack_overflow_detection",
        cli::rt_fault_set_stack_overflow_detection
    );
    insert_simple!("rt_fault_set_timeout", cli::rt_fault_set_timeout);
    insert_simple!("rt_fd_close", qmp_socket::rt_fd_close);
    insert_simple!("rt_fd_read_until", qmp_socket::rt_fd_read_until);
    insert_simple!("rt_fd_write", qmp_socket::rt_fd_write);
    insert_simple!("rt_win32_window_new", win32_hosted::rt_win32_window_new);
    insert_simple!("rt_win32_window_close", win32_hosted::rt_win32_window_close);
    insert_simple!("rt_win32_dib_create", win32_hosted::rt_win32_dib_create);
    insert_simple!("rt_win32_dib_fill_rect", win32_hosted::rt_win32_dib_fill_rect);
    insert_simple!("rt_win32_dib_present", win32_hosted::rt_win32_dib_present);
    insert_simple!("rt_win32_dib_free", win32_hosted::rt_win32_dib_free);
    insert_simple!("rt_win32_dib_read_pixel", win32_hosted::rt_win32_dib_read_pixel);
    insert_simple!("rt_win32_message_pump", win32_hosted::rt_win32_message_pump);
    insert_simple!("rt_win32_window_raw_hwnd", win32_hosted::rt_win32_window_raw_hwnd);
    insert_simple!("rt_win32_event_poll", win32_hosted::rt_win32_event_poll);
    insert_simple!("rt_win32_event_wparam", win32_hosted::rt_win32_event_wparam);
    insert_simple!("rt_win32_event_lparam", win32_hosted::rt_win32_event_lparam);
    insert_simple!("rt_file_append_text", file_io::rt_file_append_text);
    insert_simple!("rt_secure_temp_dir", file_io::rt_secure_temp_dir);
    insert_simple!("rt_secure_temp_dir_set_parent", file_io::rt_secure_temp_dir_set_parent);
    insert_simple!("rt_secure_temp_dir_set_prefix", file_io::rt_secure_temp_dir_set_prefix);
    insert_simple!("rt_secure_temp_dir_make", file_io::rt_secure_temp_dir_make);
    insert_simple!("rt_file_atomic_write", file_io::rt_file_atomic_write);
    insert_simple!("rt_file_atomic_write_last_error", file_io::rt_file_atomic_write_last_error);
    insert_simple!("rt_file_atomic_write_bytes_array", file_io::rt_file_atomic_write_bytes);
    insert_simple!("rt_file_atomic_write_mode", file_io::rt_file_atomic_write_mode);
    insert_simple!("rt_file_mode", file_io::rt_file_mode);
    insert_simple!("rt_file_canonicalize", file_io::rt_file_canonicalize);
    insert_simple!("rt_file_close", file_io::rt_file_close);
    insert_simple!("rt_fd_pread", file_io::rt_fd_pread);
    insert_simple!("rt_fd_pwrite", file_io::rt_fd_pwrite);
    insert_simple!("rt_file_copy", file_io::rt_file_copy);
    insert_simple!("rt_file_copy_create_excl_no_follow", bootstrap_runtime::rt_file_copy_create_excl_no_follow);
    insert_simple!("rt_file_link_create_excl_no_follow", bootstrap_runtime::rt_file_link_create_excl_no_follow);
    insert_simple!("rt_file_clone_extents", bootstrap_runtime::rt_file_clone_extents);
    insert_simple!("rt_pinned_archive_open_beneath_v1", bootstrap_runtime::rt_pinned_archive_open_beneath_v1);
    insert_simple!("rt_pinned_archive_device_v1", bootstrap_runtime::rt_pinned_archive_device_v1);
    insert_simple!("rt_pinned_archive_inode_v1", bootstrap_runtime::rt_pinned_archive_inode_v1);
    insert_simple!("rt_pinned_archive_size_v1", bootstrap_runtime::rt_pinned_archive_size_v1);
    insert_simple!("rt_pinned_archive_close_v1", bootstrap_runtime::rt_pinned_archive_close_v1);
    insert_simple!("rt_crc32_text", file_io::rt_crc32_text);
    insert_simple!("rt_file_create_excl", file_io::rt_file_create_excl);
    insert_simple!("rt_file_publish_noreplace", file_io::rt_file_publish_noreplace);
    insert_simple!("rt_shared_parse_cell_read_v1", file_io::rt_shared_parse_cell_read_v1);
    insert_simple!("rt_process_rss_kib", file_io::rt_process_rss_kib);
    insert_simple!("rt_process_hwm_kib", file_io::rt_process_hwm_kib);
    insert_simple!("rt_process_last_child_peak_rss_kib", file_io::rt_process_last_child_peak_rss_kib);
    insert_simple!("rt_process_last_child_peak_commit_kib", file_io::rt_process_last_child_peak_commit_kib);
    insert_simple!("rt_process_last_child_cpu_ms", file_io::rt_process_last_child_cpu_ms);
    insert_simple!("rt_mem_snapshot_open", file_io::rt_mem_snapshot_open);
    insert_simple!("rt_mem_snapshot_record", file_io::rt_mem_snapshot_record);
    insert_simple!("rt_mem_snapshot_close", file_io::rt_mem_snapshot_close);
    insert_simple!("rt_mem_trace_append_array", file_io::rt_mem_trace_append_array);
    insert_simple!("rt_file_delete", native_sffi::rt_file_delete);
    insert_simple!("rt_file_exists", file_io::rt_file_exists);
    insert_simple!("rt_file_exists_probe_begin", file_io::rt_file_exists_probe_begin);
    insert_simple!("rt_file_exists_probe_end", file_io::rt_file_exists_probe_end);
    insert_simple!("rt_file_is_regular_no_follow", file_io::rt_file_is_regular_no_follow);
    insert_simple!(
        "rt_file_read_regular_no_follow_bounded",
        file_io::rt_file_read_regular_no_follow_bounded
    );
    insert_simple!(
        "rt_file_read_regular_no_follow_bounded_raw",
        file_io::rt_file_read_regular_no_follow_bounded_raw
    );
    insert_simple!("rt_file_read_text_raw", file_io::rt_file_read_text_raw);
    insert_simple!(
        "rt_file_open_under_root_read_v1",
        file_io::rt_file_open_under_root_read_v1
    );
    insert_simple!("rt_fd_stat_snapshot_v1", file_io::rt_fd_stat_snapshot_v1);
    insert_simple!(
        "rt_file_read_regular_no_follow_bounded_bytes",
        file_io::rt_file_read_regular_no_follow_bounded_bytes
    );
    insert_simple!(
        "rt_file_read_regular_no_follow_last_failure",
        file_io::rt_file_read_regular_no_follow_last_failure
    );
    insert_simple!("rt_file_is_char_device", file_io::rt_file_is_char_device);
    insert_simple!("rt_file_exists_str", file_io::rt_file_exists);
    insert_simple!("rt_file_find", file_io::rt_file_find);
    insert_simple!("rt_file_fsync_cached", file_io::rt_file_fsync_cached);
    insert_simple!("rt_file_fsync", file_io::rt_file_fsync);
    insert_simple!("rt_file_sync", file_io::rt_file_fsync);
    insert_simple!("rt_dir_sync", file_io::rt_dir_sync);
    insert_simple!("rt_file_read_under_root_bytes", file_io::rt_file_read_under_root_bytes);
    insert_simple!(
        "rt_dir_is_root_owned_no_follow_tagged_v1",
        file_io::rt_dir_is_root_owned_no_follow_tagged_v1
    );
    insert_simple!(
        "rt_file_read_root_owned_no_follow_bounded_tagged_v1",
        file_io::rt_file_read_root_owned_no_follow_bounded_tagged_v1
    );
    insert_simple!("rt_file_write_under_root_bytes", file_io::rt_file_write_under_root_bytes);
    insert_simple!("rt_file_get_size", file_io::rt_file_get_size);
    insert_simple!("rt_file_hash", cranelift::rt_file_hash);
    insert_simple!("rt_file_hash_sha256", file_io::rt_file_hash_sha256);
    insert_simple!("rt_file_is_dir", file_io::rt_file_is_dir);
    insert_simple!("rt_file_list_dir", file_io::rt_dir_list);
    insert_simple!("rt_file_lock", file_io::rt_file_lock);
    insert_simple!("rt_file_mmap_read_bytes", file_io::rt_file_mmap_read_bytes);
    insert_simple!("rt_file_mmap_read_text", file_io::rt_file_mmap_read_text);
    insert_simple!("rt_file_modified", file_io::rt_file_modified);
    insert_simple!("rt_file_modified_time", file_io::rt_file_modified_time);
    insert_simple!("rt_file_move", file_io::rt_file_move);
    insert_simple!("rt_file_open", file_io::rt_file_open);
    insert_simple!("rt_file_read_bytes", file_io::rt_file_read_bytes);
    insert_simple!("rt_file_read_lines", file_io::rt_file_read_lines);
    insert_simple!("rt_file_read_text", file_io::rt_file_read_text);
    insert_simple!("rt_file_read_text_at", file_io::rt_file_read_text_at);
    insert_simple!("rt_file_read_text_at_checked", file_io::rt_file_read_text_at_checked);
    // rt_file_read_text_rv is the RuntimeValue-ABI variant of rt_file_read_text
    // (same logical signature `(path: text) -> text`). The compiler frontend
    // reads bootstrap source through it (parser.spl -> parser_get_bootstrap_source,
    // fed by lexer.spl SIMPLE_BOOTSTRAP_LEX_PATH). Without a direct handler here,
    // interpreting the compiler source during a self-hosted native-build fell
    // through to the dynamic dlsym fallback, which returns None in the worker
    // process and surfaced as "unknown extern function: rt_file_read_text_rv"
    // (same class as the rt_enum_* gap in task #113). Alias to the Value-based
    // reader; the _rv boxing is transparent at the interpreter level.
    insert_simple!("rt_file_read_text_rv", file_io::rt_file_read_text);
    // sffi/fs.spl `fs_read_text`: byte-exact, nil only on failure (C runtime
    // parity) -- deliberately NOT aliased to the CR-stripping reader above.
    insert_simple!("rt_fs_read_text", file_io::rt_fs_read_text);
    insert_simple!("rt_file_remove", file_io::rt_file_remove);
    insert_simple!("rt_file_rename", file_io::rt_file_rename);
    insert_simple!("rt_file_size", file_io::rt_file_size);
    insert_simple!("rt_file_stat", file_io::rt_file_stat);
    insert_simple!("rt_file_stat_free", file_io::rt_file_stat_free);
    insert_simple!("rt_file_stat_is_dir", file_io::rt_file_stat_is_dir);
    insert_simple!("rt_file_stat_is_file", file_io::rt_file_stat_is_file);
    insert_simple!("rt_file_stat_mtime", file_io::rt_file_stat_mtime);
    insert_simple!("rt_file_stat_size", file_io::rt_file_stat_size);
    insert_simple!("rt_file_truncate", file_io::rt_file_truncate);
    insert_simple!("rt_mmap", file_io::rt_mmap);
    insert_simple!("rt_mmap_create", file_io::rt_mmap_create);
    insert_simple!("rt_munmap", file_io::rt_munmap);
    insert_simple!("rt_msync", file_io::rt_msync);
    insert_simple!("rt_file_unlock", file_io::rt_file_unlock);
    insert_simple!("rt_file_lock_owned_acquire_v2", file_io::rt_file_lock_owned_acquire_v2);
    insert_simple!("rt_file_lock_owned_state_v2", file_io::rt_file_lock_owned_state_v2);
    insert_simple!("rt_file_lock_owned_release_v2", file_io::rt_file_lock_owned_release_v2);
    insert_simple!("rt_privcred_new_v1", privdrop_v1::rt_privcred_new_v1);
    insert_simple!("rt_privcred_from_user_v1", privdrop_v1::rt_privcred_from_user_v1);
    insert_simple!("rt_privcred_add_group_v1", privdrop_v1::rt_privcred_add_group_v1);
    insert_simple!("rt_privcred_uid_v1", privdrop_v1::rt_privcred_uid_v1);
    insert_simple!("rt_privcred_gid_v1", privdrop_v1::rt_privcred_gid_v1);
    insert_simple!("rt_privcred_group_count_v1", privdrop_v1::rt_privcred_group_count_v1);
    insert_simple!("rt_privcred_group_at_v1", privdrop_v1::rt_privcred_group_at_v1);
    insert_simple!("rt_privcred_drop_self_v1", privdrop_v1::rt_privcred_drop_self_v1);
    insert_simple!("rt_privcred_free_v1", privdrop_v1::rt_privcred_free_v1);
    insert_simple!("rt_privspawn_new_v1", privdrop_v1::rt_privspawn_new_v1);
    insert_simple!("rt_privspawn_arg_v1", privdrop_v1::rt_privspawn_arg_v1);
    insert_simple!("rt_privspawn_env_v1", privdrop_v1::rt_privspawn_env_v1);
    insert_simple!("rt_privspawn_cred_v1", privdrop_v1::rt_privspawn_cred_v1);
    insert_simple!("rt_privspawn_join_procs_v1", privdrop_v1::rt_privspawn_join_procs_v1);
    insert_simple!("rt_privspawn_new_session_v1", privdrop_v1::rt_privspawn_new_session_v1);
    insert_simple!("rt_privspawn_run_v1", privdrop_v1::rt_privspawn_run_v1);
    insert_simple!("rt_privspawn_free_v1", privdrop_v1::rt_privspawn_free_v1);
    insert_simple!("rt_privspawn_wait_v1", privdrop_v1::rt_privspawn_wait_v1);
    insert_simple!("rt_privspawn_stop_v1", privdrop_v1::rt_privspawn_stop_v1);
    insert_simple!("rt_privspawn_worker_v1", privdrop_v1::rt_privspawn_worker_v1);
    insert_simple!("rt_privspawn_socket_v1", privdrop_v1::rt_privspawn_socket_v1);
    insert_simple!("rt_privdrop_jail_v1", privdrop_v1::rt_privdrop_jail_v1);
    insert_simple!("rt_file_write_bytes", file_io::rt_file_write_bytes);
    insert_simple!("rt_file_write_bytes_array", file_io::rt_file_write_bytes);
    insert_simple!("rt_file_wrap_smf_dynlib", file_io::rt_file_wrap_smf_dynlib);
    insert_simple!("rt_file_extract_smf_dynlib", file_io::rt_file_extract_smf_dynlib);
    insert_simple!("rt_file_write_text_at", file_io::rt_file_write_text_at);
    insert_simple!("rt_file_write_text", file_io::rt_file_write_text);
    insert_simple!(
        "rt_hosted_safe_artifact_bundle_begin_v1",
        rt_hosted_safe_artifact_bundle_unavailable
    );
    insert_simple!(
        "rt_hosted_safe_artifact_bundle_read_stage_v1",
        rt_hosted_safe_artifact_bundle_unavailable
    );
    insert_simple!(
        "rt_hosted_safe_artifact_bundle_identity_v1",
        rt_hosted_safe_artifact_bundle_identity_unavailable
    );
    insert_simple!(
        "rt_hosted_safe_artifact_bundle_stage_scr1_v1",
        rt_hosted_safe_artifact_bundle_unavailable
    );
    insert_simple!(
        "rt_hosted_safe_artifact_bundle_finish_v1",
        rt_hosted_safe_artifact_bundle_unavailable
    );
    insert_simple!(
        "rt_hosted_safe_artifact_bundle3_identity_v1",
        rt_hosted_safe_artifact_bundle_identity_unavailable
    );
    insert_simple!(
        "rt_hosted_safe_artifact_bundle_n_identity_v1",
        rt_hosted_safe_artifact_bundle_identity_unavailable
    );
    insert_simple!(
        "rt_hosted_safe_artifact_bundle_n_finish_v1",
        rt_hosted_safe_artifact_bundle_finish_unavailable
    );
    // rt_io_file_* backs std.nogc_sync_mut.io.file (FileHandle/File) -- a
    // separate family from rt_file_* above with its own fd-based, real-OS-fd
    // semantics (see io_file.rs module doc). Previously unregistered here,
    // which made every FileHandle/File call fail closed with "unknown extern
    // function" under interpret mode even after the native runtime symbols
    // were implemented -- see
    // doc/08_tracking/bug/rt_io_file_family_undefined_stubbed_silent_data_loss_2026-08-05.md
    insert_simple!("rt_io_file_open", io_file::rt_io_file_open);
    insert_simple!("rt_io_file_open_read", io_file::rt_io_file_open_read);
    insert_simple!("rt_io_file_open_write", io_file::rt_io_file_open_write);
    insert_simple!("rt_io_file_open_append", io_file::rt_io_file_open_append);
    insert_simple!("rt_io_file_read", io_file::rt_io_file_read);
    insert_simple!("rt_io_file_read_all", io_file::rt_io_file_read_all);
    insert_simple!("rt_io_file_read_all_binary", io_file::rt_io_file_read_all);
    insert_simple!("rt_io_file_read_line", io_file::rt_io_file_read_line);
    insert_simple!("rt_io_file_write", io_file::rt_io_file_write);
    insert_simple!("rt_io_file_write_all", io_file::rt_io_file_write_all);
    insert_simple!("rt_io_file_seek", io_file::rt_io_file_seek);
    insert_simple!("rt_io_file_flush", io_file::rt_io_file_flush);
    insert_simple!("rt_io_file_close", io_file::rt_io_file_close);
    insert_simple!("rt_io_file_close_value", io_file::rt_io_file_close_value);
    insert_simple!("rt_io_file_meta_size", io_file::rt_io_file_meta_size);
    insert_simple!("rt_io_file_meta_flags", io_file::rt_io_file_meta_flags);
    insert_simple!("rt_io_file_meta_modified", io_file::rt_io_file_meta_modified);
    insert_simple!("rt_io_file_meta_created", io_file::rt_io_file_meta_created);
    insert_simple!("rt_io_file_set_permissions", io_file::rt_io_file_set_permissions);
    insert_simple!("rt_io_file_exists", io_file::rt_io_file_exists);
    insert_simple!("rt_browser_renderer_spawn_sandboxed", browser_renderer::rt_browser_renderer_spawn_sandboxed);
    insert_simple!("rt_browser_renderer_sandbox_enter", browser_renderer::rt_browser_renderer_sandbox_enter);
    insert_simple!("rt_browser_renderer_sandbox_netns_active", browser_renderer::rt_browser_renderer_sandbox_netns_active);
    insert_simple!("rt_browser_renderer_namespaces_active", browser_renderer::rt_browser_renderer_namespaces_active);
    insert_simple!("rt_browser_renderer_read_stdin_some", browser_renderer::rt_browser_renderer_read_stdin_some);
    insert_simple!("rt_browser_renderer_write_stdout_some", browser_renderer::rt_browser_renderer_write_stdout_some);
    insert_simple!("rt_browser_renderer_write_protocol_some", browser_renderer::rt_browser_renderer_write_protocol_some);
    insert_simple!("rt_io_file_delete", io_file::rt_io_file_delete);
    insert_simple!("rt_free", memory::rt_free);
    insert_simple!("rt_function_not_found", sffi_value::rt_function_not_found_fn);
    insert_simple!("rt_get_concurrent_backend", concurrency::rt_get_concurrent_backend);
    insert_simple!("rt_get_cwd", file_io::rt_get_cwd);
    insert_simple!("rt_get_host_target_code", file_io::rt_get_host_target_code);
    insert_simple!("rt_getpid", file_io::rt_getpid);
    insert_simple!("rt_getppid", file_io::rt_getppid);
    insert_simple!("rt_parent_watchdog_start", file_io::rt_parent_watchdog_start);
    insert_simple!("spl_memtrack_enable", memtrack::memtrack_enable);
    insert_simple!("spl_memtrack_disable", memtrack::memtrack_disable);
    insert_simple!("spl_memtrack_is_enabled", memtrack::memtrack_is_enabled);
    insert_simple!("spl_memtrack_snapshot", memtrack::memtrack_snapshot);
    insert_simple!("spl_memtrack_live_count", memtrack::memtrack_live_count);
    insert_simple!("spl_memtrack_live_bytes", memtrack::memtrack_live_bytes);
    insert_simple!("spl_memtrack_reset", memtrack::memtrack_reset);
    insert_simple!("spl_memtrack_count_since", memtrack::memtrack_count_since);
    insert_simple!("spl_memtrack_bytes_since", memtrack::memtrack_bytes_since);
    insert_simple!("spl_memtrack_clear_listener", memtrack::memtrack_clear_listener);
    insert_simple!("rt_win_compare_object_handles", file_io::rt_win_compare_object_handles);
    insert_simple!("rt_windows_pipe_file_mode_v1", file_io::rt_windows_pipe_file_mode_v1);
    insert_simple!("rt_windows_pty_owner_thread_guard_v1", file_io::rt_windows_pty_owner_thread_guard_v1);
    insert_simple!("rt_workspace_storage_open_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_workspace_storage_observe_v1", file_io::rt_workspace_storage_fail_closed_text);
    insert_simple!("rt_workspace_storage_release_if_absent_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_workspace_storage_forget_released_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_workspace_storage_close_retained_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_workspace_storage_prepare_executable_v1", file_io::rt_workspace_storage_fail_closed_text);
    insert_simple!("rt_linux_container_user_open_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_linux_container_user_observe_v1", file_io::rt_workspace_storage_fail_closed_text);
    insert_simple!("rt_linux_container_user_close_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_linux_container_containment_capture_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_linux_container_containment_observe_v1", file_io::rt_workspace_storage_fail_closed_text);
    insert_simple!("rt_linux_container_containment_close_v1", file_io::rt_workspace_storage_fail_closed_int);
    insert_simple!("rt_linux_container_containment_kernel_observe_v1", file_io::rt_workspace_storage_fail_closed_text);
    insert_simple!("rt_gui_get_glyph_8x16", conversion::rt_gui_get_glyph_8x16_fn);
    insert_simple!("rt_intern_symbol", file_io::rt_intern_symbol);
    insert_simple!("__rt_hashmap_clear", collections::__rt_hashmap_clear);
    insert_simple!("__rt_hashmap_contains_key", collections::__rt_hashmap_contains_key);
    insert_simple!("__rt_hashmap_entries", collections::__rt_hashmap_entries);
    insert_simple!("__rt_hashmap_get", collections::__rt_hashmap_get);
    insert_simple!("__rt_hashmap_insert", collections::__rt_hashmap_insert);
    insert_simple!("__rt_hashmap_keys", collections::__rt_hashmap_keys);
    insert_simple!("__rt_hashmap_len", collections::__rt_hashmap_len);
    insert_simple!("__rt_hashmap_new", collections::__rt_hashmap_new);
    insert_simple!("__rt_hashmap_remove", collections::__rt_hashmap_remove);
    insert_simple!("__rt_hashmap_values", collections::__rt_hashmap_values);
    insert_simple!("__rt_hashset_clear", collections::__rt_hashset_clear);
    insert_simple!("__rt_hashset_contains", collections::__rt_hashset_contains);
    insert_simple!("__rt_hashset_difference", collections::__rt_hashset_difference);
    insert_simple!("__rt_hashset_insert", collections::__rt_hashset_insert);
    insert_simple!("__rt_hashset_intersection", collections::__rt_hashset_intersection);
    insert_simple!("__rt_hashset_is_subset", collections::__rt_hashset_is_subset);
    insert_simple!("__rt_hashset_is_superset", collections::__rt_hashset_is_superset);
    insert_simple!("__rt_hashset_len", collections::__rt_hashset_len);
    insert_simple!("__rt_hashset_new", collections::__rt_hashset_new);
    insert_simple!("__rt_hashset_remove", collections::__rt_hashset_remove);
    insert_simple!(
        "__rt_hashset_symmetric_difference",
        collections::__rt_hashset_symmetric_difference
    );
    insert_simple!("__rt_hashset_to_array", collections::__rt_hashset_to_array);
    insert_simple!("__rt_hashset_union", collections::__rt_hashset_union);
    insert_simple!("rt_hash_text", conversion::rt_hash_text);
    insert_simple!("rt_hosted_select_surface", hosted::select_surface);
    insert_simple!("rt_hosted_set_surface_override", hosted::set_surface_override);
    insert_simple!("rt_hostname", file_io::rt_hostname);
    insert_simple!("rt_host_wm_client_connect", host_wm_bridge::rt_host_wm_client_connect);
    insert_simple!(
        "rt_host_wm_client_poll_event",
        host_wm_bridge::rt_host_wm_client_poll_event
    );
    insert_simple!("rt_host_wm_client_request", host_wm_bridge::rt_host_wm_client_request);
    insert_simple!("rt_host_wm_server_cleanup", host_wm_bridge::rt_host_wm_server_cleanup);
    insert_simple!("rt_host_wm_server_poll", host_wm_bridge::rt_host_wm_server_poll);
    insert_simple!(
        "rt_host_wm_server_reply_create",
        host_wm_bridge::rt_host_wm_server_reply_create
    );
    insert_simple!(
        "rt_host_wm_server_reply_status",
        host_wm_bridge::rt_host_wm_server_reply_status
    );
    insert_simple!(
        "rt_host_wm_server_send_event",
        host_wm_bridge::rt_host_wm_server_send_event
    );
    insert_simple!("rt_host_wm_server_start", host_wm_bridge::rt_host_wm_server_start);
    insert_simple!("rt_http_get", network::rt_http_get);
    insert_simple!("rt_io_tcp_accept", interpreter_native_net::rt_io_tcp_accept_interp);
    insert_simple!(
        "rt_tls_server_upgrade_tcp",
        interpreter_native_net::rt_tls_server_upgrade_tcp_interp
    );
    insert_simple!(
        "rt_io_tcp_accept_timeout",
        interpreter_native_net::rt_io_tcp_accept_timeout_interp
    );
    insert_simple!("rt_io_tcp_bind", interpreter_native_net::rt_io_tcp_bind_interp);
    insert_simple!("rt_io_tcp_close", interpreter_native_net::rt_io_tcp_close_interp);
    insert_simple!("rt_io_tcp_connect", interpreter_native_net::rt_io_tcp_connect_interp);
    insert_simple!(
        "rt_io_tcp_connect_poll",
        interpreter_native_net::rt_io_tcp_connect_poll_interp
    );
    insert_simple!(
        "rt_io_tcp_connect_start",
        interpreter_native_net::rt_io_tcp_connect_start_interp
    );
    insert_simple!(
        "rt_io_tcp_connect_timeout",
        interpreter_native_net::rt_io_tcp_connect_timeout_interp
    );
    insert_simple!(
        "rt_io_tcp_drain_line",
        interpreter_native_net::rt_io_tcp_drain_line_interp
    );
    insert_simple!("rt_io_tcp_flush", interpreter_native_net::rt_io_tcp_flush_interp);
    insert_simple!(
        "rt_io_tcp_probe_peer",
        interpreter_native_net::rt_io_tcp_probe_peer_interp
    );
    insert_simple!(
        "rt_tls_client_upgrade_tcp",
        interpreter_native_net::rt_tls_client_upgrade_tcp_interp
    );
    insert_simple!(
        "rt_io_tcp_local_addr",
        interpreter_native_net::rt_io_tcp_local_addr_interp
    );
    insert_simple!(
        "rt_io_tcp_peer_addr",
        interpreter_native_net::rt_io_tcp_peer_addr_interp
    );
    insert_simple!(
        "rt_io_tcp_read_exact",
        interpreter_native_net::rt_io_tcp_read_exact_interp
    );
    insert_simple!(
        "rt_io_tcp_read_exact_len",
        interpreter_native_net::rt_io_tcp_read_exact_len_interp
    );
    insert_simple!("rt_io_tcp_read", interpreter_native_net::rt_io_tcp_read_interp);
    insert_simple!(
        "rt_io_tcp_read_line",
        interpreter_native_net::rt_io_tcp_read_line_interp
    );
    insert_simple!(
        "rt_io_tcp_set_nodelay",
        interpreter_native_net::rt_io_tcp_set_nodelay_interp
    );
    insert_simple!(
        "rt_io_tcp_set_nonblocking",
        interpreter_native_net::rt_io_tcp_set_nonblocking_interp
    );
    insert_simple!(
        "rt_io_tcp_socket_create",
        interpreter_native_net::rt_io_tcp_socket_create_interp
    );
    insert_simple!("rt_io_tcp_bind_fd", interpreter_native_net::rt_io_tcp_bind_fd_interp);
    insert_simple!("rt_io_tcp_listen", interpreter_native_net::rt_io_tcp_listen_interp);
    insert_simple!(
        "rt_io_tcp_set_reuseport",
        interpreter_native_net::rt_io_tcp_set_reuseport_interp
    );
    insert_simple!(
        "rt_io_tcp_set_reuseaddr",
        interpreter_native_net::rt_io_tcp_set_reuseaddr_interp
    );
    insert_simple!(
        "rt_io_tcp_set_read_timeout",
        interpreter_native_net::rt_io_tcp_set_read_timeout_interp
    );
    insert_simple!(
        "rt_io_tcp_set_write_timeout",
        interpreter_native_net::rt_io_tcp_set_write_timeout_interp
    );
    insert_simple!("rt_io_tcp_shutdown", interpreter_native_net::rt_io_tcp_shutdown_interp);
    insert_simple!(
        "rt_io_tcp_write_all",
        interpreter_native_net::rt_io_tcp_write_all_interp
    );
    insert_simple!(
        "rt_io_tcp_write_http",
        interpreter_native_net::rt_io_tcp_write_http_interp
    );
    insert_simple!("rt_io_tcp_write", interpreter_native_net::rt_io_tcp_write_interp);
    insert_simple!("rt_io_tcp_write_bytes", interpreter_native_net::rt_io_tcp_write_interp);
    insert_simple!(
        "rt_io_tcp_write_text",
        interpreter_native_net::rt_io_tcp_write_text_interp
    );
    insert_simple!(
        "rt_io_tcp_write_text_read_exact_len",
        interpreter_native_net::rt_io_tcp_write_text_read_exact_len_interp
    );
    insert_simple!("rt_is_debug_mode_enabled", system::rt_is_debug_mode_enabled);
    insert_simple!("rt_is_interpreter_runtime", system::rt_is_interpreter_runtime);
    insert_simple!("rt_is_jit_runtime", system::rt_is_jit_runtime);
    insert_simple!("rt_is_error", sffi_value::rt_is_error_fn);
    insert_simple!("rt_heap_ref_wellformed", sffi_value::rt_heap_ref_wellformed_fn);
    insert_simple!("rt_heap_ref_registered", sffi_value::rt_heap_ref_registered_fn);
    insert_simple!("rt_is_macro_trace_enabled", system::rt_is_macro_trace_enabled);
    #[cfg(not(doctest))]
    {
        insert_simple!("rt_jit_call_desc", jit_jir::rt_jit_call_desc);
        insert_simple!("rt_jit_compile_ir", jit_jir::rt_jit_compile_ir);
        insert_simple!("rt_jit_entry_count", jit_jir::rt_jit_entry_count);
        insert_simple!("rt_jit_ir_function_count", jit_jir::rt_jit_ir_function_count);
        insert_simple!("rt_jit_backend_name", jit_native::rt_jit_backend_name);
        insert_simple!("rt_jit_call_i64_i64", jit_native::rt_jit_call_i64_i64);
        insert_simple!("rt_jit_call_i64", jit_native::rt_jit_call_i64);
        insert_simple!("rt_jit_call_void", jit_native::rt_jit_call_void);
        insert_simple!("rt_jit_cleanup", jit_native::rt_jit_cleanup);
        insert_simple!("rt_jit_compile_source", jit_native::rt_jit_compile_source);
        insert_simple!("rt_jit_create", jit_native::rt_jit_create);
        insert_simple!("rt_jit_create_for_target", jit_native::rt_jit_create_for_target);
        insert_simple!("rt_jit_has_function", jit_native::rt_jit_has_function);
        insert_simple!("rt_jit_sandbox_arg_any", jit_sandbox_native::rt_jit_sandbox_arg_any);
        insert_simple!("rt_jit_sandbox_arg_bool", jit_sandbox_native::rt_jit_sandbox_arg_bool);
        insert_simple!("rt_jit_sandbox_arg_f64", jit_sandbox_native::rt_jit_sandbox_arg_f64);
        insert_simple!("rt_jit_sandbox_arg_i64", jit_sandbox_native::rt_jit_sandbox_arg_i64);
        insert_simple!("rt_jit_sandbox_arg_text", jit_sandbox_native::rt_jit_sandbox_arg_text);
        insert_simple!("rt_jit_sandbox_cleanup", jit_sandbox_native::rt_jit_sandbox_cleanup);
        insert_simple!("rt_jit_sandbox_compile", jit_sandbox_native::rt_jit_sandbox_compile);
        insert_simple!("rt_jit_sandbox_create", jit_sandbox_native::rt_jit_sandbox_create);
        insert_simple!("rt_jit_sandbox_error", jit_sandbox_native::rt_jit_sandbox_error);
        insert_simple!("rt_jit_sandbox_has_function", jit_sandbox_native::rt_jit_sandbox_has_function);
        m.insert("rt_jit_sandbox_invoke", jit_sandbox_native::rt_jit_sandbox_invoke as ExternHandler);
        insert_simple!("rt_jit_sandbox_result_any", jit_sandbox_native::rt_jit_sandbox_result_any);
        insert_simple!("rt_jit_sandbox_result_bool", jit_sandbox_native::rt_jit_sandbox_result_bool);
        insert_simple!("rt_jit_sandbox_result_f64", jit_sandbox_native::rt_jit_sandbox_result_f64);
        insert_simple!("rt_jit_sandbox_result_i64", jit_sandbox_native::rt_jit_sandbox_result_i64);
        insert_simple!("rt_jit_sandbox_result_text", jit_sandbox_native::rt_jit_sandbox_result_text);
        insert_simple!("rt_jit_sandbox_set_budget", jit_sandbox_native::rt_jit_sandbox_set_budget);
        insert_simple!(
            "rt_jit_sandbox_set_process_memory",
            jit_sandbox_native::rt_jit_sandbox_set_process_memory
        );
        insert_simple!("rt_jit_sandbox_steps_used", jit_sandbox_native::rt_jit_sandbox_steps_used);
    }
    insert_simple!("rt_math_acos", math::rt_math_acos_fn);
    insert_simple!("rt_math_asin", math::rt_math_asin_fn);
    insert_simple!("rt_math_atan2", math::rt_math_atan2_fn);
    insert_simple!("rt_math_atan", math::rt_math_atan_fn);
    insert_simple!("rt_math_cbrt", math::rt_math_cbrt_fn);
    insert_simple!("rt_math_ceil", math::rt_math_ceil_fn);
    insert_simple!("rt_math_cosh", math::rt_math_cosh_fn);
    insert_simple!("rt_math_cos", math::rt_math_cos_fn);
    insert_simple!("rt_math_exp", math::rt_math_exp_fn);
    insert_simple!("rt_math_floor", math::rt_math_floor_fn);
    insert_simple!("rt_math_fma", math::rt_math_fma_fn);
    insert_simple!("rt_math_hypot", math::rt_math_hypot_fn);
    insert_simple!("rt_math_inf", math::rt_math_inf_fn);
    insert_simple!("rt_math_is_finite", math::rt_math_is_finite_fn);
    insert_simple!("rt_math_is_inf", math::rt_math_is_inf_fn);
    insert_simple!("rt_math_is_nan", math::rt_math_is_nan_fn);
    insert_simple!("rt_math_log10", math::rt_math_log10_fn);
    insert_simple!("rt_math_log2", math::rt_math_log2_fn);
    insert_simple!("rt_math_log", math::rt_math_log_fn);
    insert_simple!("rt_math_nan", math::rt_math_nan_fn);
    insert_simple!("rt_math_pow", math::rt_math_pow_fn);
    insert_simple!("rt_math_sinh", math::rt_math_sinh_fn);
    insert_simple!("rt_math_sin", math::rt_math_sin_fn);
    insert_simple!("rt_math_sqrt", math::rt_math_sqrt_fn);
    insert_simple!("rt_math_tanh", math::rt_math_tanh_fn);
    insert_simple!("rt_math_tan", math::rt_math_tan_fn);
    insert_simple!("rt_memcpy", memory::rt_memcpy);
    insert_simple!("rt_memset", memory::rt_memset);
    insert_simple!("rt_method_not_found", sffi_value::rt_method_not_found_fn);
    insert_simple!("rt_mkdir", file_io::rt_mkdir);
    insert_simple!("rt_mkdir_p", file_io::rt_dir_create_all);
    insert_simple!("rt_mutex_lock", atomic::rt_mutex_lock_fn);
    insert_simple!("rt_mutex_new", atomic::rt_mutex_new_fn);
    insert_simple!("rt_mutex_try_lock", atomic::rt_mutex_try_lock_fn);
    insert_simple!("rt_mutex_unlock", atomic::rt_mutex_unlock_fn);
    insert_simple!("rt_native_build", cli::rt_native_build);
    insert_simple!("rt_package_chmod", package::chmod);
    insert_simple!("rt_package_copy_file", package::copy_file);
    insert_simple!("rt_package_create_symlink", package::create_symlink);
    insert_simple!("rt_package_create_tarball", package::create_tarball);
    insert_simple!("rt_package_exists", package::exists);
    insert_simple!("rt_package_extract_tarball", package::extract_tarball);
    insert_simple!("rt_package_file_size", package::file_size);
    insert_simple!("rt_package_is_dir", package::is_dir);
    insert_simple!("rt_package_mkdir_all", package::mkdir_all);
    insert_simple!("rt_package_remove_dir_all", package::remove_dir_all);
    insert_simple!("rt_package_sha256", package::sha256);
    insert_simple!(
        "rt_packed_span_v1_resolve_base",
        packed_span::rt_packed_span_v1_resolve_base_fn
    );
    insert_simple!(
        "rt_packed_span_v1_probe_verdict",
        packed_span::rt_packed_span_v1_probe_verdict_fn
    );
    insert_simple!(
        "rt_packed_span_v1_flags_bits",
        packed_span::rt_packed_span_v1_flags_bits_fn
    );
    insert_simple!(
        "rt_packed_span_v1_last_verdict",
        packed_span::rt_packed_span_v1_last_verdict_fn
    );
    insert_simple!(
        "rt_packed_span_v1_last_rejection",
        packed_span::rt_packed_span_v1_last_rejection_fn
    );
    insert_simple!(
        "rt_packed_span_v1_rejected_count",
        packed_span::rt_packed_span_v1_rejected_count_fn
    );
    insert_simple!(
        "rt_packed_span_v1_resolve_count",
        packed_span::rt_packed_span_v1_resolve_count_fn
    );
    insert_simple!(
        "rt_packed_span_v1_admitted_element_count",
        packed_span::rt_packed_span_v1_admitted_element_count_fn
    );
    insert_simple!(
        "rt_packed_span_v1_struct_size",
        packed_span::rt_packed_span_v1_struct_size_fn
    );
    insert_simple!("rt_path_absolute", file_io::rt_path_absolute);
    insert_simple!("rt_path_basename", file_io::rt_path_basename);
    insert_simple!("rt_path_dirname", file_io::rt_path_dirname);
    insert_simple!("rt_path_ext", file_io::rt_path_ext);
    insert_simple!("rt_path_extension", file_io::rt_path_extension);
    insert_simple!("rt_path_filename", file_io::rt_path_filename);
    insert_simple!("rt_path_join", file_io::rt_path_join);
    insert_simple!("rt_path_normalize", file_io::rt_path_normalize);
    insert_simple!("rt_path_relative", file_io::rt_path_relative);
    insert_simple!("rt_path_separator", file_io::rt_path_separator);
    insert_simple!("rt_path_stem", file_io::rt_path_stem);
    insert_simple!("rt_package_host_evidence", system::rt_package_host_evidence);
    insert_simple!("rt_platform_name", system::rt_platform_name);
    insert_simple!("rt_process_execute", system::rt_process_execute);
    insert_simple!("rt_process_exists", file_io::rt_process_exists);
    insert_simple!("rt_process_is_running", system::rt_process_is_running);
    insert_simple!("rt_process_start_identity", bootstrap_runtime::rt_process_start_identity);
    // Session-owned process trees: one C owner (runtime_process_tree.c) for
    // every engine; these bridges only unpack Values.
    insert_simple!("rt_process_tree_support", bootstrap_runtime::rt_process_tree_support);
    insert_simple!("rt_process_spawn_session_value", bootstrap_runtime::rt_process_spawn_session_value);
    insert_simple!("rt_process_session_wait", bootstrap_runtime::rt_process_session_wait);
    insert_simple!("rt_process_session_is_running", bootstrap_runtime::rt_process_session_is_running);
    insert_simple!("rt_process_kill_session", bootstrap_runtime::rt_process_kill_session);
    insert_simple!("rt_process_kill_tree", bootstrap_runtime::rt_process_kill_tree);
    insert_simple!("rt_child_set_pdeathsig", bootstrap_runtime::rt_child_set_pdeathsig);
    insert_simple!("rt_simple_abi_version", bootstrap_runtime::rt_simple_abi_version);
    insert_simple!("rt_simple_abi_version_deferred", bootstrap_runtime::rt_simple_abi_version_deferred);
    insert_simple!("rt_process_kill", system::rt_process_kill);
    insert_simple!("rt_process_run", system::rt_process_run);
    insert_simple!("rt_process_run_bounded", system::rt_process_run_bounded);
    insert_simple!("rt_process_run_bounded_bytes", system::rt_process_run_bounded_bytes);
    insert_simple!("rt_process_run_inherit", system::rt_process_run_inherit);
    // Declared by src/lib/nogc_sync_mut/io/resource_scope.spl and reached by
    // every directory-mode `simple test` run via _run_scoped_child; the C
    // definition is compiled into the runtime crate but had no interpreter
    // dispatch entry, so directory mode died with `unknown extern function`.
    insert_simple!(
        "rt_process_run_owned_observed_bounded_value",
        system::rt_process_run_owned_observed_bounded_value
    );
    insert_simple!(
        "rt_process_run_owned_contained_bounded_v2_value",
        system::rt_process_run_owned_contained_bounded_v2_value
    );
    insert_simple!(
        "rt_process_owned_v2_set_pending_limits",
        system::rt_process_owned_v2_set_pending_limits
    );
    insert_simple!(
        "rt_process_owned_v2_last_receipt_value",
        system::rt_process_owned_v2_last_receipt_value
    );
    // Opaque V3 lifecycle is marshalled to the C adapter (process_owned_v3.rs);
    // pinned starts and the observation projection still fail closed below.
    insert_simple!(
        "rt_process_owned_v3_start_value",
        process_owned_v3::start
    );
    insert_simple!(
        "rt_process_owned_v3_poll_value",
        process_owned_v3::poll
    );
    insert_simple!(
        "rt_process_owned_v3_input_value",
        process_owned_v3::input
    );
    insert_simple!(
        "rt_process_owned_v3_cancel_value",
        process_owned_v3::cancel
    );
    insert_simple!(
        "rt_process_owned_v3_result_value",
        process_owned_v3::result
    );
    insert_simple!(
        "rt_process_owned_v3_collect_value",
        process_owned_v3::collect
    );
    insert_simple!(
        "rt_process_owned_v3_release_value",
        process_owned_v3::release
    );
    insert_simple!(
        "rt_process_owned_v3_capabilities_value",
        system::rt_process_owned_v3_capabilities_unavailable
    );
    insert_owned_v3_unavailable!("rt_process_owned_v3_set_capture_limits_value");
    insert_owned_v3_unavailable!("rt_process_owned_v3_observation_value");
#[cfg(not(target_os = "macos"))]
{
    insert_owned_v3_unavailable!("rt_process_pin_executable_owned_value");
    insert_owned_v3_unavailable!("rt_process_close_pinned_executable_owned_value");
    insert_owned_v3_unavailable!("rt_process_pinned_executable_sha256_value");
    insert_owned_v3_unavailable!("rt_process_pinned_executable_producer_sha256_value");
}
    insert_owned_v3_unavailable!("rt_process_owned_v3_start_pinned_value");
    insert_simple!("rt_sosix_darwin_snapshot_v1_capabilities_value", system::rt_sosix_darwin_snapshot_v1_capabilities_unavailable);
    insert_simple!("rt_sosix_darwin_snapshot_v1_start_value", system::rt_sosix_darwin_snapshot_v1_provider_unavailable);
    insert_simple!("rt_sosix_darwin_snapshot_v1_poll_value", system::rt_sosix_darwin_snapshot_v1_provider_unavailable);
    insert_simple!("rt_sosix_darwin_snapshot_v1_cancel_value", system::rt_sosix_darwin_snapshot_v1_provider_unavailable);
    insert_simple!("rt_sosix_darwin_snapshot_v1_output_value", system::rt_sosix_darwin_snapshot_v1_provider_unavailable);
    insert_simple!("rt_sosix_darwin_snapshot_v1_ack_value", system::rt_sosix_darwin_snapshot_v1_provider_unavailable);
    insert_simple!("rt_sosix_darwin_bound_image_v1_start_value", system::rt_sosix_darwin_snapshot_v1_provider_unavailable);
    insert_simple!("rt_sosix_directory_pair_open_v1", system::rt_sosix_directory_pair_v1_unavailable);
    insert_simple!("rt_sosix_directory_pair_check_v1", system::rt_sosix_directory_pair_check_v1);
    insert_simple!("rt_sosix_directory_pair_revalidate_v1", system::rt_sosix_directory_pair_v1_unavailable);
    insert_simple!("rt_sosix_directory_pair_snapshot_v1", system::rt_sosix_directory_pair_v1_unavailable);
    insert_simple!("rt_sosix_directory_pair_close_v1", system::rt_sosix_directory_pair_v1_unavailable);
    // Darwin: marshal to the C V4 owner and its snapshot pin (C only; see
    // process_observation_v4.rs). Every other host keeps the refusal below.
    #[cfg(target_os = "macos")]
    {
        use process_observation_v4 as pov4;
        insert_simple!("rt_process_observation_v4_capabilities_value", pov4::capabilities);
        insert_simple!("rt_process_observation_v4_pin_cwd_value", pov4::pin_cwd);
        insert_simple!("rt_process_observation_v4_cwd_digest_value", pov4::cwd_digest);
        insert_simple!("rt_process_observation_v4_close_cwd_value", pov4::close_cwd);
        insert_simple!("rt_process_observation_v4_reserved_matches_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_reserve_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_reserved_state_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_reserved_start_pinned_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_reserved_observe_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_reserved_ack_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_reserved_confirm_release_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_reserved_abandon_value", pov4::reservation_unavailable);
        insert_simple!("rt_process_observation_v4_start_value", system::rt_process_observation_v4_provider_unavailable);
        insert_simple!("rt_process_observation_v4_start_pinned_value", pov4::start_pinned);
        insert_simple!("rt_process_observation_v4_poll_value", pov4::poll);
        insert_simple!("rt_process_observation_v4_cancel_value", pov4::cancel);
        insert_simple!("rt_process_observation_v4_collect_value", pov4::collect);
        insert_simple!("rt_process_observation_v4_ack_collect_value", pov4::ack_collect);
        insert_simple!("rt_process_pin_executable_owned_value", pov4::pin_executable);
        insert_simple!("rt_process_close_pinned_executable_owned_value", pov4::close_executable);
        insert_simple!("rt_process_pinned_executable_sha256_value", pov4::executable_digest);
        insert_simple!("rt_process_pinned_executable_producer_sha256_value", pov4::executable_digest);
    }
    #[cfg(not(target_os = "macos"))]
    {
    insert_simple!(
        "rt_process_observation_v4_capabilities_value",
        system::rt_process_observation_v4_capabilities_unavailable
    );
    insert_simple!("rt_process_observation_v4_pin_cwd_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_cwd_digest_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_close_cwd_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_start_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_start_pinned_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_poll_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_cancel_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_collect_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_ack_collect_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserved_matches_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserve_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserved_state_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserved_start_pinned_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserved_observe_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserved_ack_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserved_confirm_release_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v4_reserved_abandon_value", system::rt_process_observation_v4_provider_unavailable);
    }
    insert_simple!("rt_process_observation_v5_reserved_start_admitted_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v6_reserved_start_deferred_admitted_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_observation_v6_reserved_poll_launch_value", system::rt_process_observation_v4_provider_unavailable);
    insert_simple!("rt_process_inspection_v1_start_pinned_value", system::rt_process_inspection_v1_unavailable);
    insert_simple!("rt_process_inspection_v1_input_receipt_value", system::rt_process_inspection_v1_unavailable);
    insert_simple!("rt_process_pin_executable", system::rt_process_pinned_unavailable);
    insert_simple!("rt_process_close_pinned_executable", system::rt_process_pinned_unavailable);
    insert_simple!("rt_process_spawn_pinned_piped", system::rt_process_pinned_unavailable);
    insert_simple!("rt_process_validate_byte_endpoint_v1", system::rt_process_byte_endpoint_v1_unavailable);
    insert_simple!("rt_process_byte_endpoint_state_v1", system::rt_process_byte_endpoint_v1_unavailable);
    insert_simple!("rt_process_read_byte_endpoint_v1", system::rt_process_byte_endpoint_v1_unavailable);
    insert_simple!("rt_process_close_byte_endpoint_v1", system::rt_process_byte_endpoint_v1_unavailable);
    insert_simple!("rt_fork_parent_user_cpu_micros", system::rt_fork_parent_unavailable);
    insert_simple!("rt_fork_parent_system_cpu_micros", system::rt_fork_parent_unavailable);
    insert_simple!("rt_fork_parent_peak_rss_bytes", system::rt_fork_parent_unavailable);
    insert_simple!("rt_hal_buffer_dispatch_compare_v3", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_buffer_dispatch_direct_v3", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_buffer_dispatch_configured_v3", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_buffer_access_issue_v3", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_buffer_access_owner_init_v3", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_buffer_access_publish_v3", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_buffer_access_consume_v3", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_process_socket_lifecycle_init_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_process_socket_register_spawn_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_process_socket_register_attempt_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_process_wait_dispatch_direct_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_process_wait_dispatch_compare_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_socket_connect_dispatch_direct_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_socket_connect_dispatch_compare_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_hal_process_socket_hot_allocation_count_v4", system::rt_hal_dispatch_unavailable);
    insert_simple!("rt_linux_group_collected_stream_v2", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_linux_group_parent_acquire_profiled_at_v3", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_linux_group_start_stream_profiled_v3", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_linux_group_start_stream_v2", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_linux_group_stream_collect_no_child_v2", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_linux_group_stream_no_child_scope_v2", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_linux_group_stream_recover_lease_v2", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_linux_group_stream_verify_broker_profiled_v3", system::rt_linux_group_v2_unavailable);
    insert_simple!("rt_local_unix_listen_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_accept_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_poll_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_read_now_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_write_some_now_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_listener_close_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_peer_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_shutdown_write_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_claim_request_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_stage_stdout_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_read_handoff_now_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_adopt_byte_endpoint_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_local_unix_handoff_state_v1", system::rt_local_unix_v1_unavailable);
    insert_simple!("rt_process_run_timeout", system::rt_process_run_timeout);
    insert_simple!("rt_process_spawn_async", system::rt_process_spawn_async);
    insert_simple!("rt_process_spawn_async_value", system::rt_process_spawn_async);
    // Piped-process family -- present in the C runtime and declared by real
    // `.spl` callers, but unregistered here until 2026-08-17. See
    // doc/08_tracking/bug/interpreter_sffi_missing_piped_process_externs_2026-07-29.md
    insert_simple!("rt_process_spawn_piped", system::rt_process_spawn_piped);
    insert_simple!("rt_process_spawn_piped_generation_v1", system::rt_process_spawn_piped_generation_v1);
    insert_simple!("rt_process_spawn_piped_split_v1", system::rt_process_spawn_piped_split_v1);
    insert_simple!("rt_process_read_stdout_bytes_v1", system::rt_process_read_stdout_bytes_v1);
    insert_simple!("rt_process_read_stderr_bytes_v1", system::rt_process_read_stderr_bytes_v1);
    insert_simple!("rt_process_read_stderr", system::rt_process_read_stderr);
    insert_simple!("rt_process_stderr_state_v1", system::rt_process_stderr_state_v1);
    insert_simple!("rt_process_write_stdin_bytes_some_v1", system::rt_process_write_stdin_bytes_some_v1);
    insert_simple!("rt_process_close_stdin_v1", system::rt_process_close_stdin_v1);
    insert_simple!("rt_process_piped_pid_for_generation_v1", system::rt_process_piped_pid_for_generation_v1);
    insert_simple!("rt_process_read_stdout_ref_v1", system::rt_process_read_stdout_ref_v1);
    insert_simple!("rt_process_stdout_state_ref_v1", system::rt_process_stdout_state_ref_v1);
    insert_simple!("rt_process_validate_piped_ref_v1", system::rt_process_validate_piped_ref_v1);
    insert_simple!("rt_process_write_stdin_some_ref_v1", system::rt_process_write_stdin_some_ref_v1);
    insert_simple!("rt_process_read_stdout_owned_v2", system::rt_process_read_stdout_owned_v2);
    insert_simple!("rt_process_stdout_state_owned_v2", system::rt_process_stdout_state_owned_v2);
    insert_simple!("rt_process_validate_piped_owned_v2", system::rt_process_validate_piped_owned_v2);
    insert_simple!("rt_process_write_stdin_some_owned_v2", system::rt_process_write_stdin_some_owned_v2);
    insert_simple!("rt_process_is_piped_alive_ref_v1", system::rt_process_is_piped_alive_ref_v1);
    insert_simple!("rt_process_close_piped_ref_v1", system::rt_process_close_piped_ref_v1);
    insert_simple!("rt_process_write_stdin", system::rt_process_write_stdin);
    // Implemented in system.rs and declared by process_ops.spl, but never
    // registered here (found by the same extern census as the entry above).
    insert_simple!("rt_process_write_stdin_some", system::rt_process_write_stdin_some);
    insert_simple!("rt_process_read_stdout", system::rt_process_read_stdout);
    insert_simple!("rt_process_piped_exit_status_value", system::rt_process_piped_exit_status_value);
    insert_simple!("rt_process_stdout_state", system::rt_process_stdout_state);
    insert_simple!("rt_process_is_alive", system::rt_process_is_alive);
    insert_simple!("rt_process_close_piped", system::rt_process_close_piped);
    insert_simple!("rt_process_spawn_piped_environment_v1", system::rt_process_spawn_piped_environment_v1);
    insert_simple!("rt_process_wait_readable_v1", system::rt_process_wait_readable_v1);
    insert_simple!("rt_process_spawn_async_env_v1", system::rt_process_spawn_async_env_v1);
    insert_simple!("rt_process_spawn_guarded", system::rt_process_spawn_guarded);
    insert_simple!("rt_process_wait", system::rt_process_wait);
    insert_simple!("rt_profiler_is_active", time::rt_profiler_is_active_fn);
    insert_simple!("rt_profiler_record_call", time::rt_profiler_record_call_fn);
    insert_simple!("rt_profiler_record_return", time::rt_profiler_record_return_fn);
    insert_simple!("rt_progress_get_elapsed_seconds", time::rt_progress_get_elapsed_seconds);
    insert_simple!("rt_progress_init", time::rt_progress_init);
    insert_simple!("rt_progress_reset", time::rt_progress_reset);
    insert_simple!("rt_progress_clock_now_nanos", time::rt_progress_clock_now_nanos);
    insert_simple!("rt_progress_tls_clear", time::rt_progress_tls_clear);
    insert_simple!("rt_progress_tls_is_initialized", time::rt_progress_tls_is_initialized);
    insert_simple!("rt_progress_tls_start_nanos", time::rt_progress_tls_start_nanos);
    insert_simple!(
        "rt_progress_tls_store_start_nanos",
        time::rt_progress_tls_store_start_nanos
    );
    insert_simple!(
        "rt_ps_torch_tensor_from_bits_1d",
        torch::rt_ps_torch_tensor_from_bits_1d
    );
    insert_simple!("rt_ps_torch_tensor_from_data", torch::rt_ps_torch_tensor_from_data);
    insert_simple!("rt_ps_torch_tensor", torch::rt_ps_torch_tensor);
    insert_simple!("rt_ps_torch_tensor_zeros", torch::rt_ps_torch_tensor_zeros);
    insert_simple!("rt_ptr_read_i32", memory::rt_ptr_read_i32);
    insert_simple!("rt_ptr_read_i64", memory::rt_ptr_read_i64);
    insert_simple!("rt_ptr_read_u8", memory::rt_ptr_read_u8);
    insert_simple!("unsafe_addr_of", memory::unsafe_addr_of);
    insert_simple!("rt_x86_syscall", memory::rt_x86_syscall);
    insert_simple!("rt_mmap_raw", memory::rt_mmap_raw);
    insert_simple!("rt_munmap_raw", memory::rt_munmap_raw);
    insert_simple!("rt_mprotect", memory::rt_mprotect);
    insert_simple!("rt_page_size", memory::rt_page_size);
    insert_simple!("rt_madvise_raw", memory::rt_madvise_raw);
    insert_simple!("rt_msync_flags", memory::rt_msync_flags);
    insert_simple!("rt_mlock", memory::rt_mlock);
    insert_simple!("rt_munlock", memory::rt_munlock);
    insert_simple!("rt_open_fd", file_io::rt_open_fd);
    insert_simple!("rt_close_fd", file_io::rt_close_fd);
    insert_simple!("rt_ptr_write_i32", memory::rt_ptr_write_i32);
    insert_simple!("rt_ptr_write_i16", memory::rt_ptr_write_i16);
    insert_simple!("rt_ptr_write_i64", memory::rt_ptr_write_i64);
    insert_simple!("rt_mmio_read_u32", memory::rt_mmio_read_u32);
    insert_simple!("rt_mmio_write_u32", memory::rt_mmio_write_u32);
    insert_simple!("rt_mmio_read_u16", memory::rt_mmio_read_u16);
    insert_simple!("rt_mmio_write_u16", memory::rt_mmio_write_u16);
    insert_simple!("rt_mmio_read_u8", memory::rt_mmio_read_u8);
    insert_simple!("rt_mmio_write_u8", memory::rt_mmio_write_u8);
    // rt_volatile_* — interpreter counterparts of the native runtime's
    // volatile MMIO accessors (runtime/src/lib.rs). Without these, any spec
    // touching an ivshmem/mmio path died with "unknown extern function"; see
    // doc/08_tracking/bug/interpreter_missing_rt_volatile_externs_blocks_ivshmem_specs_2026-08-15.md.
    insert_simple!("rt_volatile_read_u8", memory::rt_volatile_read_u8);
    insert_simple!("rt_volatile_read_u16", memory::rt_volatile_read_u16);
    insert_simple!("rt_volatile_read_u32", memory::rt_volatile_read_u32);
    insert_simple!("rt_volatile_read_u64", memory::rt_volatile_read_u64);
    insert_simple!("rt_volatile_write_u8", memory::rt_volatile_write_u8);
    insert_simple!("rt_volatile_write_u16", memory::rt_volatile_write_u16);
    insert_simple!("rt_volatile_write_u32", memory::rt_volatile_write_u32);
    insert_simple!("rt_volatile_write_u64", memory::rt_volatile_write_u64);
    insert_simple!("rt_memory_barrier", memory::rt_memory_barrier);
    insert_simple!("rt_load_barrier", memory::rt_load_barrier);
    insert_simple!("rt_store_barrier", memory::rt_store_barrier);
    // CPU control-register / TLB primitives: host no-ops (see the handlers in
    // memory.rs) so kernel-memory specs can run VMM flows on the interpreter.
    insert_simple!("rt_read_cr3", memory::rt_read_cr3);
    insert_simple!("rt_write_cr3", memory::rt_write_cr3);
    insert_simple!("rt_invlpg", memory::rt_invlpg);
    insert_simple!("rt_ptr_write_u8", memory::rt_ptr_write_u8);
    insert_simple!("rt_ptr_write_bytes", memory::rt_ptr_write_bytes);
    insert_simple!("rt_ptr_write_bytes_raw", memory::rt_ptr_write_bytes_raw);
    insert_simple!("rt_array_data_ptr", memory::rt_array_data_ptr);
    insert_simple!("rt_array_data_ptr_text", memory::rt_array_data_ptr_text);
    insert_simple!("rt_array_bytes_basis_len", memory::rt_array_bytes_basis_len);
    insert_simple!("rt_array_bytes_basis_ptr", memory::rt_array_bytes_basis_ptr);
    insert_simple!("rt_array_bytes_validate", memory::rt_array_bytes_validate);
    insert_simple!("rt_array_bytes_copy_checked", memory::rt_array_bytes_copy_checked);
    insert_simple!("rt_call_ptr_0", memory::rt_call_ptr_0);
    insert_simple!("rt_call_ptr_1", memory::rt_call_ptr_1);
    insert_simple!("rt_call_ptr_2", memory::rt_call_ptr_2);
    insert_simple!("rt_call_ptr_3", memory::rt_call_ptr_3);
    insert_simple!("rt_copy_user_byte", memory::rt_copy_user_byte);
    insert_simple!("rt_random_getstate", random::rt_random_getstate_fn);
    insert_simple!("rt_random_hex", random::rt_random_hex_fn);
    insert_simple!("rt_random_i64", random::rt_random_i64_fn);
    insert_simple!("rt_random_next", random::rt_random_next_fn);
    insert_simple!("rt_random_randint", random::rt_random_randint_fn);
    insert_simple!("rt_random_random", random::rt_random_random_fn);
    insert_simple!("rt_random_seed", random::rt_random_seed_fn);
    insert_simple!("rt_random_setstate", random::rt_random_setstate_fn);
    insert_simple!("rt_random_uniform", random::rt_random_uniform_fn);
    insert_simple!("rt_rank_query", simd::rt_rank_query);
    insert_simple!("rt_rank_select_build", simd::rt_rank_select_build);
    insert_simple!("rt_rank_select_free", simd::rt_rank_select_free);
    insert_simple!("rt_readdir_count", file_io::rt_readdir_count);
    insert_simple!("rt_readdir_entry", file_io::rt_readdir_entry);
    insert_simple!("rt_readdir", file_io::rt_readdir);
    insert_simple!("rt_readdir_free", file_io::rt_readdir_free);
    insert_simple!("rt_remove", file_io::rt_remove);
    insert_simple!("rt_rsa_pss_sha256_verify", signatures::rt_rsa_pss_sha256_verify);
    insert_simple!(
        "rt_rsa_pss_sha256_verify_checked",
        signatures::rt_rsa_pss_sha256_verify_checked
    );
    insert_simple!("rt_rsa_pss_sha384_verify", signatures::rt_rsa_pss_sha384_verify);
    insert_simple!(
        "rt_rsa_pss_sha384_verify_checked",
        signatures::rt_rsa_pss_sha384_verify_checked
    );
    insert_simple!("rt_rsa_pss_sha512_verify", signatures::rt_rsa_pss_sha512_verify);
    insert_simple!(
        "rt_rsa_pss_sha512_verify_checked",
        signatures::rt_rsa_pss_sha512_verify_checked
    );
    insert_simple!("rt_rsa_sha256_sign", signatures::rt_rsa_sha256_sign);
    insert_simple!("rt_rsa_sha256_sign_checked", signatures::rt_rsa_sha256_sign_checked);
    insert_simple!("rt_rsa_sha256_verify", signatures::rt_rsa_sha256_verify);
    insert_simple!("rt_rsa_sha256_verify_checked", signatures::rt_rsa_sha256_verify_checked);
    insert_simple!("rt_rsa_sha512_sign", signatures::rt_rsa_sha512_sign);
    insert_simple!("rt_rsa_sha512_sign_checked", signatures::rt_rsa_sha512_sign_checked);
    insert_simple!("rt_rsa_sha512_verify", signatures::rt_rsa_sha512_verify);
    insert_simple!("rt_rsa_sha512_verify_checked", signatures::rt_rsa_sha512_verify_checked);
    insert_simple!("rt_rwlock_new", atomic::rt_rwlock_new_fn);
    insert_simple!("rt_rwlock_read", atomic::rt_rwlock_read_fn);
    insert_simple!("rt_rwlock_set", atomic::rt_rwlock_set_fn);
    insert_simple!("rt_rwlock_try_read", atomic::rt_rwlock_try_read_fn);
    insert_simple!("rt_rwlock_try_write", atomic::rt_rwlock_try_write_fn);
    insert_simple!("rt_rwlock_write", atomic::rt_rwlock_write_fn);
    insert_simple!(
        "rt_sandbox_add_allowed_domain",
        sandbox::rt_sandbox_add_allowed_domain_fn
    );
    insert_simple!(
        "rt_sandbox_add_blocked_domain",
        sandbox::rt_sandbox_add_blocked_domain_fn
    );
    insert_simple!("rt_sandbox_add_read_path", sandbox::rt_sandbox_add_read_path_fn);
    insert_simple!("rt_sandbox_add_write_path", sandbox::rt_sandbox_add_write_path_fn);
    insert_simple!("rt_sandbox_apply", sandbox::rt_sandbox_apply_fn);
    insert_simple!("rt_sandbox_cleanup", sandbox::rt_sandbox_cleanup_fn);
    insert_simple!("rt_sandbox_disable_network", sandbox::rt_sandbox_disable_network_fn);
    insert_simple!("rt_sandbox_get_cpu_time", sandbox::rt_sandbox_get_cpu_time_fn);
    insert_simple!("rt_sandbox_get_fs_mode", sandbox::rt_sandbox_get_fs_mode_fn);
    insert_simple!("rt_sandbox_get_memory", sandbox::rt_sandbox_get_memory_fn);
    insert_simple!("rt_sandbox_get_network_mode", sandbox::rt_sandbox_get_network_mode_fn);
    insert_simple!("rt_sandbox_is_configured", sandbox::rt_sandbox_is_configured_fn);
    insert_simple!("rt_sandbox_reset", sandbox::rt_sandbox_reset_fn);
    insert_simple!("rt_sandbox_set_cpu_time", sandbox::rt_sandbox_set_cpu_time_fn);
    insert_simple!("rt_sandbox_set_fd_limit", sandbox::rt_sandbox_set_fd_limit_fn);
    insert_simple!("rt_sandbox_set_fs_overlay", sandbox::rt_sandbox_set_fs_overlay_fn);
    insert_simple!("rt_sandbox_set_fs_readonly", sandbox::rt_sandbox_set_fs_readonly_fn);
    insert_simple!("rt_sandbox_set_fs_restricted", sandbox::rt_sandbox_set_fs_restricted_fn);
    insert_simple!("rt_sandbox_set_memory", sandbox::rt_sandbox_set_memory_fn);
    insert_simple!(
        "rt_sandbox_set_network_allowlist",
        sandbox::rt_sandbox_set_network_allowlist_fn
    );
    insert_simple!(
        "rt_sandbox_set_network_blocklist",
        sandbox::rt_sandbox_set_network_blocklist_fn
    );
    insert_simple!("rt_sandbox_set_thread_limit", sandbox::rt_sandbox_set_thread_limit_fn);
    insert_simple!("rt_serial_close", serial::rt_serial_close);
    insert_simple!("rt_serial_flush", serial::rt_serial_flush);
    insert_simple!("rt_serial_open", serial::rt_serial_open);
    insert_simple!("rt_serial_read", serial::rt_serial_read);
    insert_simple!("rt_serial_relay", serial::rt_serial_relay);
    insert_simple!("rt_serial_set_timeout", serial::rt_serial_set_timeout);
    insert_simple!("rt_serial_write", serial::rt_serial_write);
    insert_simple!("rt_sdn_check", sdn::rt_sdn_check);
    insert_simple!("rt_sdn_fmt", sdn::rt_sdn_fmt);
    insert_simple!("rt_sdn_from_json", sdn::rt_sdn_from_json);
    insert_simple!("rt_sdn_get", sdn::rt_sdn_get);
    insert_simple!("rt_sdn_set", sdn::rt_sdn_set);
    insert_simple!("rt_sdn_to_json", sdn::rt_sdn_to_json);
    insert_simple!("rt_sdn_version", sdn::rt_sdn_version);
    insert_simple!("rt_select_query", simd::rt_select_query);
    insert_simple!("rt_set_concurrent_backend", concurrency::rt_set_concurrent_backend);
    insert_simple!("rt_set_current_dir", file_io::rt_set_current_dir);
    insert_simple!("rt_set_debug_mode", system::rt_set_debug_mode);
    insert_simple!("rt_set_macro_trace", system::rt_set_macro_trace);
    insert_simple!("rt_settlement_main", cli::rt_settlement_main);
    insert_simple!("rt_sha1", crypto::rt_sha1);
    insert_simple!("rt_sha1_finish_base64", crypto::rt_sha1_finish_base64);
    insert_simple!("rt_sha1_finish_bytes", crypto::rt_sha1_finish_bytes);
    insert_simple!("rt_sha1_finish", crypto::rt_sha1_finish);
    insert_simple!("rt_sha1_free", crypto::rt_sha1_free);
    insert_simple!("rt_sha1_new", crypto::rt_sha1_new);
    insert_simple!("rt_sha1_reset", crypto::rt_sha1_reset);
    insert_simple!("rt_sha1_write", crypto::rt_sha1_write);
    // SHA-256 hasher family. Previously AOT-only: the native symbols exist in
    // `simple_runtime` but `rt_sha256_write` takes a tagged `text | [u8]`
    // RuntimeValue (it took a raw `(*const u8, u64)` pair until 2026-10-05) and
    // `rt_sha256_finish` returns a packed `RuntimeValue`, neither of which the
    // `dynamic_sffi` i64-coercing fallthrough can express.
    // See `interpreter_extern/sha256.rs` and
    // doc/08_tracking/bug/vulkan_font_whole_atlas_sha256_per_upload_2026-08-04.md.
    insert_simple!("rt_sha256", sha256::rt_sha256);
    insert_simple!("rt_sha256_finish", sha256::rt_sha256_finish);
    insert_simple!("rt_sha256_finish_bytes", sha256::rt_sha256_finish_bytes);
    insert_simple!("rt_sha256_free", sha256::rt_sha256_free);
    insert_simple!("rt_sha256_new", sha256::rt_sha256_new);
    insert_simple!("rt_sha256_reset", sha256::rt_sha256_reset);
    insert_simple!("rt_sha256_write", sha256::rt_sha256_write);
    insert_simple!("rt_shell_exec", system::rt_shell_exec);
    insert_simple!("rt_shell_exec_tuple", system::rt_shell_exec_tuple);
    insert_simple!("rt_shell_exit_code", system::rt_shell_exit_code);
    insert_simple!("rt_simd_add_f32x4", simd::rt_simd_add_f32x4);
    insert_simple!("rt_simd_add_f32x8", simd::rt_simd_add_f32x8);
    insert_simple!("rt_simd_add_f64x4", simd::rt_simd_add_f64x4);
    insert_simple!("rt_simd_add_i32x4", simd::rt_simd_add_i32x4);
    insert_simple!("rt_simd_add_i32x8", simd::rt_simd_add_i32x8);
    insert_simple!("rt_simd_add_i64x4", simd::rt_simd_add_i64x4);
    insert_simple!("rt_simd_add_u32x4", simd::rt_simd_add_u32x4);
    insert_simple!("rt_simd_add_u8x16", simd::rt_simd_add_u8x16);
    insert_simple!("rt_simd_copy_row_u32", simd::rt_simd_copy_row_u32);
    insert_simple!("rt_simd_engine2d_neon_hits", simd::rt_simd_engine2d_neon_hits);
    insert_simple!("rt_simd_engine2d_neon_reset", simd::rt_simd_engine2d_neon_reset);
    insert_simple!("rt_mlkem_ntt_simd_backend", simd::rt_mlkem_ntt_simd_backend);
    insert_simple!("rt_mlkem_ntt_simd_batch", simd::rt_mlkem_ntt_simd_batch);
    insert_simple!("rt_mlkem_ntt_simd_hits", simd::rt_mlkem_ntt_simd_hits);
    insert_simple!(
        "rt_mlkem_ntt_simd_observed_rvv_vlen_bits",
        simd::rt_mlkem_ntt_simd_observed_rvv_vlen_bits
    );
    insert_simple!("rt_mlkem_ntt_simd_reset", simd::rt_mlkem_ntt_simd_reset);
    insert_simple!("rt_simd_fill_row_u32", simd::rt_simd_fill_row_u32);
    insert_simple!("rt_engine2d_simd_fill_row_u32", simd::rt_engine2d_simd_fill_row_u32);
    insert_simple!("rt_engine2d_simd_fill_rows_u32", simd::rt_engine2d_simd_fill_rows_u32);
    insert_simple!("rt_engine2d_simd_fill_span_u32", simd::rt_engine2d_simd_fill_span_u32);
    insert_simple!("rt_engine2d_simd_copy_span_u32", simd::rt_engine2d_simd_copy_span_u32);
    insert_simple!("rt_engine2d_simd_blend_span_u32", simd::rt_engine2d_simd_blend_span_u32);
    insert_simple!(
        "rt_engine2d_simd_blend_const_span_u32",
        simd::rt_engine2d_simd_blend_const_span_u32
    );
    insert_simple!(
        "rt_engine2d_blend_const_span_pct_u32",
        simd::rt_engine2d_blend_const_span_pct_u32
    );
    insert_simple!("rt_engine2d_blend_mask_span_u32", simd::rt_engine2d_blend_mask_span_u32);
    insert_simple!("rt_engine2d_blend_cov_span_u32", simd::rt_engine2d_blend_cov_span_u32);
    insert_simple!("rt_engine2d_box_blur_rect_u32", simd::rt_engine2d_box_blur_rect_u32);
    insert_simple!("rt_engine2d_scale_nearest_row_u32", simd::rt_engine2d_scale_nearest_row_u32);
    insert_simple!("rt_engine2d_scale_bilinear_row_u32", simd::rt_engine2d_scale_bilinear_row_u32);
    insert_simple!("rt_engine2d_gradient_ramp_span_u32", simd::rt_engine2d_gradient_ramp_span_u32);
    insert_simple!("rt_simd_find_byte_span", simd::rt_simd_find_byte_span);
    insert_simple!("rt_simd_bytes_equal_span", simd::rt_simd_bytes_equal_span);
    insert_simple!("rt_db_bitmap_and_u32", simd::rt_db_bitmap_and_u32);
    insert_simple!("rt_db_bitmap_or_u32", simd::rt_db_bitmap_or_u32);
    insert_simple!("rt_db_bitmap_andnot_u32", simd::rt_db_bitmap_andnot_u32);
    insert_simple!("rt_engine2d_simd_copy_row_u32", simd::rt_engine2d_simd_copy_row_u32);
    insert_simple!("rt_engine2d_simd_blend_row_u32", simd::rt_engine2d_simd_blend_row_u32);
    insert_simple!("rt_simd_aes_round_last_u8x16", simd::rt_simd_aes_round_last_u8x16);
    insert_simple!("rt_simd_aes_round_u8x16", simd::rt_simd_aes_round_u8x16);
    insert_simple!("rt_simd_and_i32x4", simd::rt_simd_and_i32x4);
    insert_simple!("rt_simd_and_i32x8", simd::rt_simd_and_i32x8);
    insert_simple!("rt_simd_and_u32x4", simd::rt_simd_and_u32x4);
    insert_simple!("rt_simd_and_u64x4", simd::rt_simd_and_u64x4);
    insert_simple!("rt_simd_clmul_hi_u64", simd::rt_simd_clmul_hi_u64);
    insert_simple!("rt_simd_clmul_lo_u64", simd::rt_simd_clmul_lo_u64);
    insert_simple!("rt_simd_detect_profile", simd::rt_simd_detect_profile);
    insert_simple!("rt_simd_div_f32x4", simd::rt_simd_div_f32x4);
    insert_simple!("rt_simd_div_f32x8", simd::rt_simd_div_f32x8);
    insert_simple!("rt_simd_div_f64x4", simd::rt_simd_div_f64x4);
    insert_simple!("rt_simd_fma_f32x4", simd::rt_simd_fma_f32x4);
    insert_simple!("rt_simd_fma_f32x8", simd::rt_simd_fma_f32x8);
    insert_simple!("rt_simd_fma_f64x4", simd::rt_simd_fma_f64x4);
    insert_simple!("rt_simd_hadd_f32x4", simd::rt_simd_hadd_f32x4);
    insert_simple!("rt_simd_hmax_f32x4", simd::rt_simd_hmax_f32x4);
    insert_simple!("rt_simd_hmin_f32x4", simd::rt_simd_hmin_f32x4);
    insert_simple!("rt_simd_has_avx2", simd::rt_simd_has_avx2);
    insert_simple!("rt_simd_has_avx", simd::rt_simd_has_avx);
    insert_simple!("rt_simd_has_neon", simd::rt_simd_has_neon);
    insert_simple!("rt_simd_has_rvv", simd::rt_simd_has_rvv);
    insert_simple!("rt_simd_has_sse", simd::rt_simd_has_sse);
    insert_simple!("rt_simd_mul_f32x4", simd::rt_simd_mul_f32x4);
    insert_simple!("rt_simd_mul_f32x8", simd::rt_simd_mul_f32x8);
    insert_simple!("rt_simd_mul_f64x4", simd::rt_simd_mul_f64x4);
    insert_simple!("rt_simd_mul_i32x4", simd::rt_simd_mul_i32x4);
    insert_simple!("rt_simd_mul_i32x8", simd::rt_simd_mul_i32x8);
    insert_simple!("rt_simd_or_i32x4", simd::rt_simd_or_i32x4);
    insert_simple!("rt_simd_or_i32x8", simd::rt_simd_or_i32x8);
    insert_simple!("rt_simd_or_u32x4", simd::rt_simd_or_u32x4);
    insert_simple!("rt_simd_or_u64x4", simd::rt_simd_or_u64x4);
    insert_simple!("rt_simd_profile_name", simd::rt_simd_profile_name);
    insert_simple!("rt_simd_shl_i32x4", simd::rt_simd_shl_i32x4);
    insert_simple!("rt_simd_shl_i32x8", simd::rt_simd_shl_i32x8);
    insert_simple!("rt_simd_shl_u64x4", simd::rt_simd_shl_u64x4);
    insert_simple!("rt_simd_shuffle_u8x16", simd::rt_simd_shuffle_u8x16);
    insert_simple!("rt_simd_shr_i32x4", simd::rt_simd_shr_i32x4);
    insert_simple!("rt_simd_shr_i32x8", simd::rt_simd_shr_i32x8);
    insert_simple!("rt_simd_shr_u64x4", simd::rt_simd_shr_u64x4);
    // Interpreter-internal string acceleration helpers. These are deliberately
    // not part of the public std.simd extern surface in simd.spl.
    insert_simple!("rt_simd_str_equal", simd::rt_simd_str_equal);
    insert_simple!("rt_simd_str_last_index_of", simd::rt_simd_str_last_index_of);
    insert_simple!("rt_simd_str_search", simd::rt_simd_str_search);
    insert_simple!("rt_simd_sub_f32x4", simd::rt_simd_sub_f32x4);
    insert_simple!("rt_simd_sub_f32x8", simd::rt_simd_sub_f32x8);
    insert_simple!("rt_simd_sub_f64x4", simd::rt_simd_sub_f64x4);
    insert_simple!("rt_simd_sub_i32x4", simd::rt_simd_sub_i32x4);
    insert_simple!("rt_simd_sub_i32x8", simd::rt_simd_sub_i32x8);
    insert_simple!("rt_simd_sub_i64x4", simd::rt_simd_sub_i64x4);
    insert_simple!("rt_simd_sub_u32x4", simd::rt_simd_sub_u32x4);
    insert_simple!("rt_simd_vec2u64_hi", simd::rt_simd_vec2u64_hi);
    insert_simple!("rt_simd_vec2u64_lo", simd::rt_simd_vec2u64_lo);
    insert_simple!("rt_simd_vec2u64_new", simd::rt_simd_vec2u64_new);
    insert_simple!("rt_simd_vec4u64_get", simd::rt_simd_vec4u64_get);
    insert_simple!("rt_simd_vec4u64_new", simd::rt_simd_vec4u64_new);
    insert_simple!("rt_simd_xor_i32x4", simd::rt_simd_xor_i32x4);
    insert_simple!("rt_simd_xor_i32x8", simd::rt_simd_xor_i32x8);
    insert_simple!("rt_simd_xor_u32x4", simd::rt_simd_xor_u32x4);
    insert_simple!("rt_simd_xor_u64x2", simd::rt_simd_xor_u64x2);
    insert_simple!("rt_simd_xor_u64x4", simd::rt_simd_xor_u64x4);
    insert_simple!("rt_simd_xor_u8x16", simd::rt_simd_xor_u8x16);
    insert_simple!("rt_sleep_ms", time::rt_sleep_ms);
    insert_simple!("rt_sleep_nanos", time::rt_sleep_nanos);
    insert_simple!("rt_smf_parse_relocs", file_io::rt_smf_parse_relocs);
    insert_simple!("rt_smf_relocs_from_path", file_io::rt_smf_relocs_from_path);
    insert_simple!("rt_span_column", span_sffi::rt_span_column);
    insert_simple!("rt_span_create", span_sffi::rt_span_create);
    insert_simple!("rt_span_end", span_sffi::rt_span_end);
    insert_simple!("rt_span_free", span_sffi::rt_span_free);
    insert_simple!("rt_span_line", span_sffi::rt_span_line);
    insert_simple!("rt_span_start", span_sffi::rt_span_start);
    insert_simple!("rt_stat_open", file_io::rt_stat_open);
    insert_simple!("rt_stderr_write", io::stderr_write);
    insert_simple!("rt_stdout_write_text", io::stdout_write);
    insert_simple!("rt_string_concat", sffi_string::rt_string_concat_fn);
    insert_simple!("rt_string_free", sffi_string::rt_string_free_fn);
    insert_simple!("rt_string_find", sffi_string::rt_string_find_fn);
    insert_simple!("rt_string_builder_new", sffi_string::rt_string_builder_new_fn);
    insert_simple!("rt_string_builder_push", sffi_string::rt_string_builder_push_fn);
    insert_simple!("rt_string_builder_finish", sffi_string::rt_string_builder_finish_fn);
    insert_simple!("rt_string_builder_len", sffi_string::rt_string_builder_len_fn);
    insert_simple!("rt_string_builder_free", sffi_string::rt_string_builder_free_fn);
    // seed_flat_registry_len_i64_2026-07-17: native handler (fixes crash on interpreted array-returning extern calls)
    insert_simple!("rt_string_bytes", sffi_string::rt_string_bytes_fn);
    insert_simple!("rt_string_data", sffi_string::rt_string_data_fn);
    insert_simple!("rt_string_eq", sffi_string::rt_string_eq_fn);
    // sdoctest_mode_unknown_extern_rt_string_ends_with_2026-08-07: registered in
    // every codegen backend and defined in the C runtime, but absent here, so
    // `--sdoctest` (which interprets sdoctest/discovery.spl's
    // `file_path.ends_with(".md")`) failed on every input.
    insert_simple!("rt_string_ends_with", sffi_string::rt_string_ends_with_fn);
    // ...and rt_string_rfind is the identical gap on the next line of text.spl
    // (backs `text.last_index_of`), so it is registered in the same change.
    insert_simple!("rt_string_rfind", sffi_string::rt_string_rfind_fn);
    insert_simple!("rt_string_len", sffi_string::rt_string_len_fn);
    insert_simple!("rt_string_substr_from", sffi_string::rt_string_substr_from_fn);
    insert_simple!("rt_string_new", sffi_string::rt_string_new_fn);
    // host_wm_showcase_unknown_extern_rt_string_to_int_2026-07-28: the JIT/native
    // lanes resolve these two through codegen/runtime_sffi.rs, but the interpreter
    // lane had no entry, so an interpreted call to a legally declared
    // `extern fn rt_string_to_int` / `rt_raw_i64_to_string` died with
    // "semantic: unknown extern function".
    insert_simple!("rt_string_to_int", sffi_string::rt_string_to_int_fn);
    insert_simple!("rt_raw_i64_to_string", sffi_string::rt_raw_i64_to_string_fn);
    insert_simple!("rt_swi_build", simd::rt_swi_build);
    insert_simple!("rt_swi_byte_to_char", simd::rt_swi_byte_to_char);
    insert_simple!("rt_swi_char_to_byte", simd::rt_swi_char_to_byte);
    insert_simple!("rt_swi_free", simd::rt_swi_free);
    insert_simple!("rt_system_cpu_count", file_io::rt_system_cpu_count);
    insert_simple!("rt_term_enable_ansi", system::rt_term_enable_ansi);
    insert_simple!("rt_term_get_size", system::rt_term_get_size);
    insert_simple!("rt_test_db_cleanup_stale_runs", cli::rt_test_db_cleanup_stale_runs);
    insert_simple!("rt_test_db_enable_validation", cli::rt_test_db_enable_validation);
    insert_simple!("rt_test_db_validate", cli::rt_test_db_validate);
    insert_simple!("rt_test_run_is_stale", cli::rt_test_run_is_stale);
    insert_simple!("rt_text_count_codepoints_cached", simd::rt_text_count_codepoints_cached);
    insert_simple!("rt_text_count_codepoints", simd::rt_text_count_codepoints);
    insert_simple!("rt_text_find_invalid_utf8", simd::rt_text_find_invalid_utf8);
    insert_simple!("rt_text_is_ascii", simd::rt_text_is_ascii);
    insert_simple!("rt_string_byte_at", conversion::rt_string_byte_at_fn);
    insert_simple!("rt_text_to_bytes", conversion::rt_text_to_bytes_fn);
    insert_simple!("rt_text_to_lower_ascii", simd::rt_text_to_lower_ascii);
    insert_simple!("rt_text_to_upper_ascii", simd::rt_text_to_upper_ascii);
    insert_simple!("rt_text_validate_utf8", simd::rt_text_validate_utf8);
    insert_simple!(
        "rt_thread_available_parallelism",
        concurrency::rt_thread_available_parallelism
    );
    insert_simple!("spl_ordered_key_cmp", collection_capture::spl_ordered_key_cmp);
    insert_simple!("spl_collection_capture_begin", collection_capture::capture_begin);
    insert_simple!("spl_collection_capture_note_size", collection_capture::capture_note_size);
    insert_simple!("spl_collection_capture_note_lookup", collection_capture::capture_note_lookup);
    insert_simple!(
        "spl_collection_capture_note_materialization",
        collection_capture::capture_note_materialization
    );
    insert_simple!("spl_collection_capture_note_hash_probe", collection_capture::capture_note_hash_probe);
    insert_simple!("spl_collection_capture_note_filter", collection_capture::capture_note_filter);
    insert_simple!("spl_collection_capture_note_loop", collection_capture::capture_note_loop);
    insert_simple!("spl_collection_capture_finish", collection_capture::capture_finish);
    insert_simple!("spl_collection_capture_abort", collection_capture::capture_abort);
    insert_simple!("spl_thread_cpu_count", concurrency::rt_thread_available_parallelism);
    insert_simple!(
        "spl_thread_pool_spawn_worker",
        concurrency::spl_thread_pool_spawn_worker
    );
    insert_simple!("spl_thread_join", concurrency::rt_thread_join);
    insert_simple!("spl_thread_detach", concurrency::rt_thread_free);
    insert_simple!("spl_thread_current_id", concurrency::spl_thread_current_id);
    insert_simple!(
        "rt_cpu_affinity_avx2_acquire",
        concurrency::rt_cpu_affinity_avx2_unavailable_i64
    );
    insert_simple!(
        "rt_cpu_affinity_avx2_generation",
        concurrency::rt_cpu_affinity_avx2_unavailable_i64
    );
    insert_simple!(
        "rt_cpu_affinity_avx2_thread_id",
        concurrency::rt_cpu_affinity_avx2_unavailable_i64
    );
    insert_simple!(
        "rt_cpu_affinity_avx2_cpu",
        concurrency::rt_cpu_affinity_avx2_unavailable_cpu
    );
    insert_simple!(
        "rt_cpu_affinity_avx2_validate",
        concurrency::rt_cpu_affinity_avx2_unavailable_bool
    );
    insert_simple!(
        "rt_cpu_affinity_avx2_release",
        concurrency::rt_cpu_affinity_avx2_unavailable_bool
    );
    insert_simple!(
        "rt_cpu_affinity_avx2_call_enter",
        concurrency::rt_cpu_affinity_avx2_unavailable_bool
    );
    insert_simple!(
        "rt_cpu_affinity_avx2_call_exit",
        concurrency::rt_cpu_affinity_avx2_unavailable_bool
    );
    insert_simple!(
        "rt_parser_mask_call_u8x32",
        concurrency::rt_cpu_affinity_avx2_unavailable_cpu
    );
    insert_simple!(
        "rt_parser_lexical_mask_call_u8x32",
        concurrency::rt_cpu_affinity_avx2_unavailable_cpu
    );
    insert_simple!("spl_thread_sleep", concurrency::rt_thread_sleep);
    insert_simple!("spl_thread_yield", concurrency::rt_thread_yield);
    insert_simple!("spl_mutex_create", concurrency::spl_mutex_create);
    insert_simple!("spl_mutex_lock", concurrency::spl_mutex_lock);
    insert_simple!("spl_mutex_try_lock", concurrency::spl_mutex_try_lock);
    insert_simple!("spl_mutex_unlock", concurrency::spl_mutex_unlock);
    insert_simple!("spl_mutex_destroy", concurrency::spl_mutex_destroy);
    insert_simple!("spl_condvar_create", concurrency::spl_condvar_create);
    insert_simple!("spl_condvar_wait", concurrency::spl_condvar_wait);
    insert_simple!("spl_condvar_wait_timeout", concurrency::spl_condvar_wait_timeout);
    insert_simple!("spl_condvar_signal", concurrency::spl_condvar_signal);
    insert_simple!("spl_condvar_broadcast", concurrency::spl_condvar_broadcast);
    insert_simple!("spl_condvar_destroy", concurrency::spl_condvar_destroy);
    insert_simple!("rt_thread_free", concurrency::rt_thread_free);
    insert_simple!("rt_thread_id", concurrency::rt_thread_id);
    insert_simple!("rt_thread_is_done", concurrency::rt_thread_is_done);
    insert_simple!("rt_thread_error", concurrency::rt_thread_error);
    insert_simple!("rt_thread_join", concurrency::rt_thread_join);
    insert_simple!("rt_thread_local_free", concurrency::rt_thread_local_free);
    insert_simple!("rt_thread_local_get", concurrency::rt_thread_local_get);
    insert_simple!("rt_thread_local_get_i64", concurrency::rt_thread_local_get_i64);
    insert_simple!("rt_thread_local_new", concurrency::rt_thread_local_new);
    insert_simple!("rt_thread_local_set", concurrency::rt_thread_local_set);
    insert_simple!("rt_thread_local_set_i64", concurrency::rt_thread_local_set_i64);
    insert_simple!("rt_thread_sleep", concurrency::rt_thread_sleep);
    insert_simple!("rt_thread_sleep_ms", concurrency::rt_thread_sleep);
    insert_simple!("rt_thread_yield", concurrency::rt_thread_yield);
    insert_simple!("rt_cpu_topology_count", concurrency::rt_cpu_topology_count);
    insert_simple!("rt_cpu_topology_field", concurrency::rt_cpu_topology_field);
    insert_simple!("rt_thread_pin_current", concurrency::rt_thread_pin_current);
    insert_simple!("rt_thread_current_cpu", concurrency::rt_thread_current_cpu);
    insert_simple!("rt_par_atomic_i64_is_lock_free", concurrency::rt_par_atomic_i64_is_lock_free);
    insert_simple!("rt_par_atomic_load_i64", concurrency::rt_par_atomic_load_i64);
    insert_simple!("rt_par_atomic_add_i64", concurrency::rt_par_atomic_add_i64);
    insert_simple!("rt_par_atomic_xchg_i64", concurrency::rt_par_atomic_xchg_i64);
    insert_simple!("rt_par_atomic_cmpxchg_i64", concurrency::rt_par_atomic_cmpxchg_i64);
    insert_simple!("rt_time_format", time::rt_time_format);
    insert_simple!("rt_time_monotonic_ns", time::rt_time_monotonic_ns);
    insert_simple!("rt_time_ms", time::rt_time_ms_fn);
    insert_simple!("rt_time_now_micros", time::rt_time_now_micros);
    insert_simple!("rt_time_now_monotonic_ms", file_io::rt_time_now_monotonic_ms);
    insert_simple!("rt_time_now_ms", time::rt_time_now_ms);
    insert_simple!("rt_time_now_nanos", time::rt_time_now_nanos);
    insert_simple!("rt_time_now_seconds", time::rt_time_now_seconds);
    insert_simple!("rt_time_now_seconds_f64", time::rt_time_now_seconds_f64);
    insert_simple!("rt_time_now", time::rt_time_now);
    insert_simple!("rt_time_now_unix_micros", time::rt_time_now_unix_micros);
    insert_simple!("rt_timestamp_add_days", time::rt_timestamp_add_days);
    insert_simple!("rt_timestamp_diff_days", time::rt_timestamp_diff_days);
    insert_simple!("rt_timestamp_from_components", time::rt_timestamp_from_components);
    insert_simple!("rt_timestamp_get_day", time::rt_timestamp_get_day);
    insert_simple!("rt_timestamp_get_hour", time::rt_timestamp_get_hour);
    insert_simple!("rt_timestamp_get_microsecond", time::rt_timestamp_get_microsecond);
    insert_simple!("rt_timestamp_get_minute", time::rt_timestamp_get_minute);
    insert_simple!("rt_timestamp_get_month", time::rt_timestamp_get_month);
    insert_simple!("rt_timestamp_get_second", time::rt_timestamp_get_second);
    insert_simple!("rt_timestamp_get_year", time::rt_timestamp_get_year);
    insert_simple!("rt_timestamp_oracle_add_days", time::rt_timestamp_oracle_add_days);
    insert_simple!("rt_timestamp_oracle_diff_days", time::rt_timestamp_oracle_diff_days);
    insert_simple!(
        "rt_timestamp_oracle_from_components",
        time::rt_timestamp_oracle_from_components
    );
    insert_simple!("rt_timestamp_oracle_get_day", time::rt_timestamp_get_day);
    insert_simple!("rt_timestamp_oracle_get_hour", time::rt_timestamp_get_hour);
    insert_simple!(
        "rt_timestamp_oracle_get_microsecond",
        time::rt_timestamp_get_microsecond
    );
    insert_simple!("rt_timestamp_oracle_get_minute", time::rt_timestamp_get_minute);
    insert_simple!("rt_timestamp_oracle_get_month", time::rt_timestamp_get_month);
    insert_simple!("rt_timestamp_oracle_get_second", time::rt_timestamp_get_second);
    insert_simple!("rt_timestamp_oracle_get_year", time::rt_timestamp_get_year);
    insert_simple!("rt_timestamp_iso8601", time::rt_timestamp_iso8601);
    insert_simple!("rt_tls13_aes128_gcm_decrypt", simd::rt_tls13_aes128_gcm_decrypt);
    insert_simple!("rt_tls13_aes128_gcm_encrypt", simd::rt_tls13_aes128_gcm_encrypt);
    insert_simple!("rt_tls13_aes256_gcm_decrypt", simd::rt_tls13_aes256_gcm_decrypt);
    insert_simple!("rt_tls13_aes256_gcm_encrypt", simd::rt_tls13_aes256_gcm_encrypt);
    insert_simple!(
        "rt_ssh_aes256_gcm_decrypt_packet_v2",
        simd::rt_ssh_aes256_gcm_decrypt_packet_v2
    );
    insert_simple!("rt_tls13_ed25519_sign", signatures::rt_tls13_ed25519_sign);
    insert_simple!("rt_tls13_ed25519_verify", signatures::rt_ed25519_verify);
    insert_simple!("rt_torch_available", torch::rt_torch_available);
    insert_simple!("rt_torch_autograd_backward", torch::rt_torch_autograd_backward);
    insert_simple!("rt_torch_autograd_grad", torch::rt_torch_autograd_grad);
    insert_simple!(
        "rt_torch_autograd_no_grad_begin",
        torch::rt_torch_autograd_no_grad_begin
    );
    insert_simple!("rt_torch_autograd_no_grad_end", torch::rt_torch_autograd_no_grad_end);
    insert_simple!(
        "rt_torch_autograd_set_requires_grad",
        torch::rt_torch_autograd_set_requires_grad
    );
    insert_simple!("rt_torch_autograd_zero_grad", torch::rt_torch_autograd_zero_grad);
    insert_simple!("rt_torch_cuda_available", torch::rt_torch_cuda_available);
    insert_simple!("rt_torch_clone", torch::rt_torch_clone);
    insert_simple!("rt_torch_copy_data_to_cpu", torch::rt_torch_copy_data_to_cpu);
    insert_simple!("rt_torch_free", torch::rt_torch_free);
    insert_simple!("rt_torch_tensor", torch::rt_torch_tensor);
    insert_simple!("rt_torch_tensor_from_data", torch::rt_torch_tensor_from_data);
    insert_simple!("rt_torch_torchtensor_add", torch::rt_torch_torchtensor_add);
    insert_simple!(
        "rt_torch_torchtensor_add_scalar",
        torch::rt_torch_torchtensor_add_scalar
    );
    insert_simple!("rt_torch_torchtensor_cuda", torch::rt_torch_torchtensor_cuda);
    insert_simple!("rt_torch_torchtensor_device", torch::rt_torch_torchtensor_device);
    insert_simple!("rt_torch_torchtensor_free", torch::rt_torch_torchtensor_free);
    insert_simple!("rt_torch_torchtensor_is_cuda", torch::rt_torch_torchtensor_is_cuda);
    insert_simple!("rt_torch_torchtensor_mul", torch::rt_torch_torchtensor_mul);
    insert_simple!(
        "rt_torch_torchtensor_mul_scalar",
        torch::rt_torch_torchtensor_mul_scalar
    );
    insert_simple!("rt_torch_torchtensor_ndim", torch::rt_torch_torchtensor_ndim);
    insert_simple!("rt_torch_torchtensor_numel", torch::rt_torch_torchtensor_numel);
    insert_simple!("rt_torch_torchtensor_shape", torch::rt_torch_torchtensor_shape);
    insert_simple!("rt_torch_torchtensor_sub", torch::rt_torch_torchtensor_sub);
    insert_simple!("rt_torch_torchtensor_abs", torch::rt_torch_torchtensor_abs);
    insert_simple!("rt_torch_torchtensor_acos", torch::rt_torch_torchtensor_acos);
    insert_simple!("rt_torch_torchtensor_asin", torch::rt_torch_torchtensor_asin);
    insert_simple!("rt_torch_torchtensor_clone", torch::rt_torch_torchtensor_clone);
    insert_simple!("rt_torch_torchtensor_contiguous", torch::rt_torch_torchtensor_contiguous);
    insert_simple!("rt_torch_torchtensor_cos", torch::rt_torch_torchtensor_cos);
    insert_simple!("rt_torch_torchtensor_exp", torch::rt_torch_torchtensor_exp);
    insert_simple!("rt_torch_torchtensor_gelu", torch::rt_torch_torchtensor_gelu);
    insert_simple!("rt_torch_torchtensor_inverse", torch::rt_torch_torchtensor_inverse);
    insert_simple!("rt_torch_torchtensor_log", torch::rt_torch_torchtensor_log);
    insert_simple!("rt_torch_torchtensor_neg", torch::rt_torch_torchtensor_neg);
    insert_simple!("rt_torch_torchtensor_relu", torch::rt_torch_torchtensor_relu);
    insert_simple!("rt_torch_torchtensor_sigmoid", torch::rt_torch_torchtensor_sigmoid);
    insert_simple!("rt_torch_torchtensor_sin", torch::rt_torch_torchtensor_sin);
    insert_simple!("rt_torch_torchtensor_sqrt", torch::rt_torch_torchtensor_sqrt);
    insert_simple!("rt_torch_torchtensor_tan", torch::rt_torch_torchtensor_tan);
    insert_simple!("rt_torch_torchtensor_tanh", torch::rt_torch_torchtensor_tanh);
    insert_simple!("rt_torch_torchtensor_atan2", torch::rt_torch_torchtensor_atan2);
    insert_simple!("rt_torch_torchtensor_div", torch::rt_torch_torchtensor_div);
    insert_simple!("rt_torch_torchtensor_dot", torch::rt_torch_torchtensor_dot);
    insert_simple!("rt_torch_torchtensor_matmul", torch::rt_torch_torchtensor_matmul);
    insert_simple!("rt_torch_torchtensor_linalg_solve", torch::rt_torch_torchtensor_linalg_solve);
    insert_simple!("rt_torch_torchtensor_sum", torch::rt_torch_torchtensor_sum);
    insert_simple!(
        "rt_torch_torchtensor_sum_checked",
        torch::rt_torch_torchtensor_sum_checked
    );
    insert_simple!(
        "rt_torch_torchtensor_mean_checked",
        torch::rt_torch_torchtensor_mean_checked
    );
    insert_simple!(
        "rt_torch_torchtensor_min_checked",
        torch::rt_torch_torchtensor_min_checked
    );
    insert_simple!(
        "rt_torch_torchtensor_max_checked",
        torch::rt_torch_torchtensor_max_checked
    );
    insert_simple!(
        "rt_torch_torchtensor_norm_checked",
        torch::rt_torch_torchtensor_norm_checked
    );
    insert_simple!(
        "rt_torch_torchtensor_det_checked",
        torch::rt_torch_torchtensor_det_checked
    );
    insert_simple!(
        "rt_torch_torchtensor_std_checked",
        torch::rt_torch_torchtensor_std_checked
    );
    insert_simple!(
        "rt_torch_torchtensor_var_checked",
        torch::rt_torch_torchtensor_var_checked
    );
    insert_simple!("rt_torch_to_cpu", torch::rt_torch_to_cpu);
    insert_simple!("rt_torch_to_cuda", torch::rt_torch_to_cuda);
    insert_simple!("rt_typed_bytes_u32_le_at", sffi_array::rt_bytes_u32_le_at_fn);
    // JIT/interpreter parity for declared accessors the Cranelift backend
    // lowers inline (codegen::instr::calls::is_inline_lowered_byte_accessor).
    insert_simple!("rt_typed_bytes_u32_le_unchecked", sffi_array::rt_bytes_u32_le_at_fn);
    insert_simple!("rt_typed_bytes_u8_at", sffi_array::rt_bytes_u8_at_fn);
    insert_simple!("rt_typed_bytes_u64_le_at", sffi_array::rt_bytes_u64_le_at_fn);
    insert_simple!("rt_typed_bytes_u64_le_unchecked", sffi_array::rt_bytes_u64_le_at_fn);
    insert_simple!("rt_typed_bytes_u8_push", sffi_array::rt_typed_bytes_u8_push_fn);
    insert_simple!("rt_typed_bytes_u8_unchecked", sffi_array::rt_bytes_u8_at_fn);
    insert_simple!("rt_typed_words_u32_at", sffi_array::rt_typed_words_u32_at_fn);
    insert_simple!("rt_typed_words_u32_push", sffi_array::rt_typed_words_u32_push_fn);
    insert_simple!("rt_typed_words_u32_set", sffi_array::rt_typed_words_u32_set_fn);
    insert_simple!(
        "rt_typed_words_u32_unchecked",
        sffi_array::rt_typed_words_u32_unchecked_fn
    );
    insert_simple!("rt_typed_words_u64_at", sffi_array::rt_typed_words_u64_at_fn);
    insert_simple!(
        "rt_typed_words_u64_unchecked",
        sffi_array::rt_typed_words_u64_unchecked_fn
    );
    insert_simple!("rt_unix_socket_accept", qmp_socket::rt_unix_socket_accept);
    insert_simple!("rt_unix_socket_close", qmp_socket::rt_unix_socket_close);
    insert_simple!("rt_unix_socket_connect", qmp_socket::rt_unix_socket_connect);
    insert_simple!("rt_unix_socket_listen", qmp_socket::rt_unix_socket_listen);
    insert_simple!("rt_unix_socket_recv", qmp_socket::rt_unix_socket_recv);
    insert_simple!("rt_unix_socket_send", qmp_socket::rt_unix_socket_send);
    insert_simple!("rt_utf8_count_codepoints", simd::rt_utf8_count_codepoints);
    insert_simple!("rt_utf8_find_invalid", simd::rt_utf8_find_invalid);
    insert_simple!("rt_utf8_validate", simd::rt_utf8_validate);
    insert_simple!("rt_value_as_bool", sffi_value::rt_value_as_bool_fn);
    insert_simple!("rt_value_as_float", sffi_value::rt_value_as_float_fn);
    insert_simple!("rt_value_as_int", sffi_value::rt_value_as_int_fn);
    insert_simple!("rt_value_as_int_wide", sffi_value::rt_value_as_int_wide_fn);
    insert_simple!("rt_value_unbox_int", sffi_value::rt_value_unbox_int_fn);
    insert_simple!("rt_value_bool", sffi_value::rt_value_bool_fn);
    insert_simple!("rt_value_float", sffi_value::rt_value_float_fn);
    insert_simple!("rt_value_int", sffi_value::rt_value_int_fn);
    insert_simple!("rt_value_is_bool", sffi_value::rt_value_is_bool_fn);
    insert_simple!("rt_value_is_float", sffi_value::rt_value_is_float_fn);
    insert_simple!("rt_value_is_heap", sffi_value::rt_value_is_heap_fn);
    insert_simple!("rt_value_is_int", sffi_value::rt_value_is_int_fn);
    insert_simple!("rt_value_is_nil", sffi_value::rt_value_is_nil_fn);
    insert_simple!("rt_value_nil", sffi_value::rt_value_nil_fn);
    insert_simple!("rt_value_truthy", sffi_value::rt_value_truthy_fn);
    insert_simple!("rt_value_type_tag", sffi_value::rt_value_type_tag_fn);
    insert_simple!("rt_vk_available", gpu::rt_vk_available_fn);
    insert_simple!("rt_vulkan_begin_graphics_frame", gpu::rt_vulkan_begin_graphics_frame_fn);
    insert_simple!("rt_vulkan_begin_render_pass", gpu::rt_vulkan_begin_render_pass_fn);
    insert_simple!(
        "rt_vulkan_cmd_bind_index_buffer",
        gpu::rt_vulkan_cmd_bind_index_buffer_fn
    );
    insert_simple!("rt_vulkan_cmd_bind_texture", gpu::rt_vulkan_cmd_bind_texture_fn);
    insert_simple!(
        "rt_vulkan_cmd_bind_uniform_buffer",
        gpu::rt_vulkan_cmd_bind_uniform_buffer_fn
    );
    insert_simple!(
        "rt_vulkan_cmd_bind_vertex_buffer",
        gpu::rt_vulkan_cmd_bind_vertex_buffer_fn
    );
    insert_simple!("rt_vulkan_cmd_draw_indexed", gpu::rt_vulkan_cmd_draw_indexed_fn);
    insert_simple!("rt_vulkan_cmd_set_pipeline", gpu::rt_vulkan_cmd_set_pipeline_fn);
    insert_simple!("rt_vulkan_alloc_buffer", gpu::rt_vulkan_alloc_buffer_fn);
    insert_simple!("rt_vulkan_begin_compute", gpu::rt_vulkan_begin_compute_fn);
    insert_simple!("rt_vulkan_begin_graphics", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_bind_buffer", gpu::rt_vulkan_bind_buffer_fn);
    insert_simple!("rt_vulkan_bind_descriptors", gpu::rt_vulkan_bind_descriptors_fn);
    insert_simple!("rt_vulkan_bind_pipeline", gpu::rt_vulkan_bind_pipeline_fn);
    insert_simple!("rt_vulkan_copy_to_buffer", gpu::rt_vulkan_copy_to_buffer_fn);
    insert_simple!("rt_vulkan_copy_to_buffer_u32", gpu::rt_vulkan_copy_to_buffer_u32_fn);
    insert_simple!("rt_vulkan_copy_to_buffer_array", gpu::rt_vulkan_copy_to_buffer_array_fn);
    // Vulkan readback mutates its destination array. The interpreter extern
    // ABI receives cloned Values and cannot write that mutation back to the
    // caller's place, so these three owner-preserving adapters are native/JIT
    // only. Registering clone-and-discard handlers would report false success.
    insert_simple!("rt_vulkan_copy_to_image", gpu::rt_vulkan_copy_to_image_fn);
    insert_simple!("rt_vulkan_copy_from_image", gpu::rt_vulkan_copy_from_image_fn);
    insert_simple!("rt_vulkan_create_render_pass", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!(
        "rt_vulkan_create_offscreen_render_pass",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!("rt_vulkan_discard_command", gpu::rt_vulkan_discard_command_fn);
    insert_simple!(
        "rt_vulkan_discard_graphics_command",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!("rt_vulkan_destroy_render_pass", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!(
        "rt_vulkan_destroy_graphics_pipeline",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!("rt_vulkan_destroy_image", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_create_sampler", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_create_font_sampler", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_destroy_sampler", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_create_framebuffer", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_destroy_framebuffer", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!(
        "rt_vulkan_begin_render_pass_gfx",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!("rt_vulkan_end_render_pass_gfx", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!(
        "rt_vulkan_bind_graphics_pipeline",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!("rt_vulkan_bind_vertex_buffer", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_bind_index_buffer", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_bind_texture", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_bind_font_texture", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_set_viewport", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_set_scissor", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_draw", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_draw_indexed", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_compile_glsl", gpu::rt_vulkan_compile_glsl_fn);
    insert_simple!("rt_vulkan_compile_spirv", gpu::rt_vulkan_compile_spirv_fn);
    insert_simple!("rt_vulkan_compile_spirv_array", gpu::rt_vulkan_compile_spirv_array_fn);
    insert_simple!("rt_vulkan_read_buffer_bytes", gpu::rt_vulkan_read_buffer_bytes_fn);
    insert_simple!("rt_vulkan_readback_u32_array", gpu::rt_vulkan_readback_u32_array_fn);
    insert_simple!(
        "rt_vulkan_readback_u32_array_checksum",
        gpu::rt_vulkan_readback_u32_array_checksum_fn
    );
    insert_simple!(
        "rt_vulkan_fence_submission_supported",
        gpu::rt_vulkan_fence_submission_supported_fn
    );
    insert_simple!(
        "rt_vulkan_submit_and_wait_fence",
        gpu::rt_vulkan_submit_and_wait_fence_fn
    );
    insert_simple!("rt_vulkan_submit_no_wait", gpu::rt_vulkan_submit_no_wait_fn);
    insert_simple!("rt_vulkan_wait_fence", gpu::rt_vulkan_wait_fence_fn);
    insert_simple!("rt_vulkan_destroy_fence", gpu::rt_vulkan_destroy_fence_fn);
    insert_simple!(
        "rt_vulkan_create_compute_pipeline",
        gpu::rt_vulkan_create_compute_pipeline_fn
    );
    insert_simple!(
        "rt_vulkan_create_descriptor_set",
        gpu::rt_vulkan_create_descriptor_set_fn
    );
    insert_simple!(
        "rt_vulkan_create_graphics_buffer",
        gpu::rt_vulkan_create_graphics_buffer_fn
    );
    insert_simple!(
        "rt_vulkan_destroy_descriptor_set",
        gpu::rt_vulkan_destroy_descriptor_set_fn
    );
    insert_simple!("rt_vulkan_destroy_pipeline", gpu::rt_vulkan_destroy_pipeline_fn);
    insert_simple!("rt_vulkan_destroy_shader", gpu::rt_vulkan_destroy_shader_fn);
    insert_simple!("rt_vulkan_device_count", gpu::rt_vulkan_device_count_fn);
    insert_simple!("rt_vulkan_device_name", gpu::rt_vulkan_device_name_fn);
    insert_simple!(
        "rt_vulkan_device_driver_identity",
        gpu::rt_vulkan_device_driver_identity_fn
    );
    insert_simple!(
        "rt_vulkan_selected_device_driver_identity",
        gpu::rt_vulkan_selected_device_driver_identity_fn
    );
    insert_simple!(
        "rt_vulkan_selected_device_driver_identity_hash",
        gpu::rt_vulkan_selected_device_driver_identity_hash_fn
    );
    insert_simple!("rt_vulkan_selected_device_name", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_device_type", gpu::rt_vulkan_device_type_fn);
    insert_simple!("rt_vulkan_selected_device_type", gpu::rt_vulkan_selected_device_type_fn);
    insert_simple!(
        "rt_vulkan_selected_device_core_api_versions_v1",
        gpu::rt_vulkan_selected_device_core_api_versions_v1_fn
    );
    insert_simple!(
        "rt_vulkan_selected_device_compute_queue_v1",
        gpu::rt_vulkan_selected_device_compute_queue_v1_fn
    );
    insert_simple!(
        "rt_vulkan_selected_device_compute_limits_v1",
        gpu::rt_vulkan_selected_device_compute_limits_v1_fn
    );
    insert_simple!(
        "rt_vulkan_selected_device_resource_bounds_v1",
        gpu::rt_vulkan_selected_device_resource_bounds_v1_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_static_origin_v1",
        gpu::rt_vulkan_async_session_static_origin_v1_fn
    );
    insert_simple!(
        "rt_vulkan_selected_device_fp32_controls_v1",
        gpu::rt_vulkan_selected_device_fp32_controls_v1_fn
    );
    insert_simple!("rt_vulkan_dispatch", gpu::rt_vulkan_dispatch_fn);
    insert_simple!("rt_vulkan_end_compute", gpu::rt_vulkan_end_compute_fn);
    insert_simple!("rt_vulkan_end_graphics", gpu::rt_vulkan_graphics_unavailable_fn);
    insert_simple!("rt_vulkan_free_buffer", gpu::rt_vulkan_free_buffer_fn);
    insert_simple!("rt_vulkan_get_device", gpu::rt_vulkan_get_device_fn);
    insert_simple!(
        "rt_vulkan_selected_device_index",
        gpu::rt_vulkan_selected_device_index_fn
    );
    insert_simple!(
        "rt_vulkan_get_renderdoc_device_pointer",
        gpu::rt_vulkan_get_renderdoc_device_pointer_fn
    );
    insert_simple!("rt_vulkan_get_last_error", gpu::rt_vulkan_get_last_error_fn);
    insert_simple!("rt_vulkan_init", gpu::rt_vulkan_init_fn);
    insert_simple!("rt_opengl_is_available", gpu::rt_opengl_is_available_fn);
    insert_simple!("rt_oneapi_is_available", gpu::rt_oneapi_is_available_fn);
    insert_simple!("rt_renderdoc_available", gpu::rt_renderdoc_available_fn);
    insert_simple!(
        "rt_renderdoc_set_capture_file_path_template",
        gpu::rt_renderdoc_set_capture_file_path_template_fn
    );
    insert_simple!(
        "rt_renderdoc_capture_file_path_template_from_env",
        gpu::rt_renderdoc_capture_file_path_template_from_env_fn
    );
    insert_simple!(
        "rt_renderdoc_configure_capture_file_path_template_from_env",
        gpu::rt_renderdoc_configure_capture_file_path_template_from_env_fn
    );
    insert_simple!(
        "rt_renderdoc_is_frame_capturing",
        gpu::rt_renderdoc_is_frame_capturing_fn
    );
    insert_simple!("rt_renderdoc_start_capture", gpu::rt_renderdoc_start_capture_fn);
    insert_simple!(
        "rt_renderdoc_start_capture_for_device",
        gpu::rt_renderdoc_start_capture_for_device_fn
    );
    insert_simple!("rt_renderdoc_end_capture", gpu::rt_renderdoc_end_capture_fn);
    insert_simple!(
        "rt_renderdoc_end_capture_for_device",
        gpu::rt_renderdoc_end_capture_for_device_fn
    );
    insert_simple!("rt_renderdoc_num_captures", gpu::rt_renderdoc_num_captures_fn);
    insert_simple!("rt_vulkan_is_available", gpu::rt_vulkan_is_available_fn);
    insert_simple!(
        "rt_vulkan_dependency_quarantine_lock",
        gpu::rt_vulkan_dependency_quarantine_lock_fn
    );
    insert_simple!(
        "rt_vulkan_dependency_quarantine_unlock",
        gpu::rt_vulkan_dependency_quarantine_unlock_fn
    );
    insert_simple!("rt_vulkan_push_constants", gpu::rt_vulkan_push_constants_fn);
    insert_simple!("rt_vulkan_push_constants_array", gpu::rt_vulkan_push_constants_array_fn);
    insert_simple!(
        "rt_vulkan_present_buffer_regions",
        gpu::rt_vulkan_present_buffer_regions_fn
    );
    insert_simple!("rt_vulkan_select_device", gpu::rt_vulkan_select_device_fn);
    insert_simple!("rt_vulkan_shutdown", gpu::rt_vulkan_shutdown_fn);
    insert_simple!("rt_vulkan_submit_and_wait", gpu::rt_vulkan_submit_and_wait_fn);
    insert_simple!(
        "rt_vulkan_accepted_compute_submit_count",
        gpu::rt_vulkan_accepted_compute_submit_count_fn
    );
    insert_simple!(
        "rt_vulkan_fence_submission_supported",
        gpu::rt_vulkan_fence_submission_supported_fn
    );
    insert_simple!(
        "rt_vulkan_submit_and_wait_fence",
        gpu::rt_vulkan_submit_and_wait_fence_fn
    );
    insert_simple!("rt_vulkan_submit_no_wait", gpu::rt_vulkan_submit_no_wait_fn);
    insert_simple!(
        "rt_vulkan_submit_graphics_and_wait_fence",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!("rt_vulkan_wait_fence", gpu::rt_vulkan_wait_fence_fn);
    insert_simple!("rt_vulkan_destroy_fence", gpu::rt_vulkan_destroy_fence_fn);
    insert_simple!("rt_vulkan_wait_idle", gpu::rt_vulkan_wait_idle_fn);
    // Bounded async submission ring. The interpreter runs compute on the
    // bridge device, so the bridge owns the ring too; the runtime crate's ring
    // (reached by dlsym through `vulkan::dispatch`) cannot see that device.
    // `snapshot`, `snapshot_word` and `abandon_device` are not served here.
    insert_simple!(
        "rt_vulkan_async_session_supported",
        gpu::rt_vulkan_async_session_supported_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_create",
        gpu::rt_vulkan_async_session_create_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_create_with_wait",
        gpu::rt_vulkan_async_session_create_with_wait_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_acquire",
        gpu::rt_vulkan_async_session_acquire_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_command",
        gpu::rt_vulkan_async_session_command_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_submit",
        gpu::rt_vulkan_async_session_submit_fn
    );
    insert_simple!("rt_vulkan_async_session_poll", gpu::rt_vulkan_async_session_poll_fn);
    insert_simple!(
        "rt_vulkan_async_session_retire",
        gpu::rt_vulkan_async_session_retire_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_receipt",
        gpu::rt_vulkan_async_session_receipt_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_cancel",
        gpu::rt_vulkan_async_session_cancel_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_close",
        gpu::rt_vulkan_async_session_close_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_capacity",
        gpu::rt_vulkan_async_session_capacity_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_in_flight",
        gpu::rt_vulkan_async_session_in_flight_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_published_sequence",
        gpu::rt_vulkan_async_session_published_sequence_fn
    );
    insert_simple!(
        "rt_vulkan_async_session_recover",
        gpu::rt_vulkan_async_session_recover_fn
    );
    insert_simple!("rt_opencl_is_available", gpu::rt_opencl_is_available_fn);
    insert_simple!("rt_opencl_platform_count", gpu::rt_opencl_platform_count_fn);
    insert_simple!("rt_opencl_create_context", gpu::rt_opencl_create_context_fn);
    insert_simple!("rt_opencl_create_queue", gpu::rt_opencl_create_queue_fn);
    insert_simple!("rt_opencl_create_program", gpu::rt_opencl_create_program_fn);
    insert_simple!("rt_opencl_build_program", gpu::rt_opencl_build_program_fn);
    insert_simple!("rt_opencl_create_kernel", gpu::rt_opencl_create_kernel_fn);
    insert_simple!("rt_opencl_mem_alloc", gpu::rt_opencl_mem_alloc_fn);
    insert_simple!("rt_opencl_mem_free", gpu::rt_opencl_mem_free_fn);
    insert_simple!("rt_opencl_write_buffer", gpu::rt_opencl_write_buffer_fn);
    insert_simple!("rt_opencl_write_buffer_at", gpu::rt_opencl_write_buffer_at_fn);
    insert_simple!("rt_opencl_read_buffer", gpu::rt_opencl_read_buffer_fn);
    insert_simple!("rt_opencl_set_kernel_arg_i64", gpu::rt_opencl_set_kernel_arg_i64_fn);
    insert_simple!(
        "rt_opencl_set_kernel_arg_buffer",
        gpu::rt_opencl_set_kernel_arg_buffer_fn
    );
    insert_simple!("rt_opencl_enqueue_ndrange", gpu::rt_opencl_enqueue_ndrange_fn);
    insert_simple!("rt_opencl_finish", gpu::rt_opencl_finish_fn);
    insert_simple!("rt_opencl_release_kernel", gpu::rt_opencl_release_kernel_fn);
    insert_simple!("rt_opencl_release_program", gpu::rt_opencl_release_program_fn);
    insert_simple!("rt_opencl_release_queue", gpu::rt_opencl_release_queue_fn);
    insert_simple!("rt_opencl_release_context", gpu::rt_opencl_release_context_fn);
    insert_simple!(
        "rt_vulkan_create_graphics_pipeline",
        gpu::rt_vulkan_create_graphics_pipeline_fn
    );
    insert_simple!(
        "rt_vulkan_create_font_graphics_pipeline",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!(
        "rt_vulkan_create_font_world_graphics_pipeline",
        gpu::rt_vulkan_graphics_unavailable_fn
    );
    insert_simple!("rt_vulkan_create_image", gpu::rt_vulkan_create_image_fn);
    insert_simple!("rt_vulkan_end_graphics_frame", gpu::rt_vulkan_end_graphics_frame_fn);
    insert_simple!("rt_vulkan_end_render_pass", gpu::rt_vulkan_end_render_pass_fn);
    insert_simple!("rt_vulkan_graphics_present", gpu::rt_vulkan_graphics_present_fn);
    insert_simple!("rt_vulkan_init_graphics", gpu::rt_vulkan_init_graphics_fn);
    insert_simple!("rt_vulkan_shutdown_graphics", gpu::rt_vulkan_shutdown_graphics_fn);
    insert_simple!(
        "rt_vulkan_upload_graphics_buffer",
        gpu::rt_vulkan_upload_graphics_buffer_fn
    );
    insert_simple!("rt_vulkan_upload_image", gpu::rt_vulkan_upload_image_fn);
    insert_simple!("rt_webgpu_compute_draw", gpu::rt_webgpu_compute_draw_fn);
    insert_simple!("rt_webgpu_create_surface", gpu::rt_webgpu_create_surface_fn);
    insert_simple!("rt_webgpu_destroy_surface", gpu::rt_webgpu_destroy_surface_fn);
    insert_simple!("rt_webgpu_init", gpu::rt_webgpu_init_fn);
    insert_simple!("rt_webgpu_is_available", gpu::rt_webgpu_is_available_fn);
    insert_simple!("rt_webgpu_present", gpu::rt_webgpu_present_fn);
    insert_simple!("rt_webgpu_shutdown", gpu::rt_webgpu_shutdown_fn);
    insert_simple!("rt_webgpu_upload_pixels", gpu::rt_webgpu_upload_pixels_fn);
    insert_simple!("rt_wgpu_3d_begin_frame", gpu::rt_wgpu_3d_begin_frame_fn);
    insert_simple!("rt_wgpu_3d_begin_render_pass", gpu::rt_wgpu_3d_begin_render_pass_fn);
    insert_simple!(
        "rt_wgpu_3d_cmd_bind_index_buffer",
        gpu::rt_wgpu_3d_cmd_bind_index_buffer_fn
    );
    insert_simple!("rt_wgpu_3d_cmd_bind_texture", gpu::rt_wgpu_3d_cmd_bind_texture_fn);
    insert_simple!(
        "rt_wgpu_3d_cmd_bind_uniform_buffer",
        gpu::rt_wgpu_3d_cmd_bind_uniform_buffer_fn
    );
    insert_simple!(
        "rt_wgpu_3d_cmd_bind_vertex_buffer",
        gpu::rt_wgpu_3d_cmd_bind_vertex_buffer_fn
    );
    insert_simple!("rt_wgpu_3d_cmd_draw_indexed", gpu::rt_wgpu_3d_cmd_draw_indexed_fn);
    insert_simple!("rt_wgpu_3d_cmd_set_pipeline", gpu::rt_wgpu_3d_cmd_set_pipeline_fn);
    insert_simple!("rt_wgpu_3d_create_buffer", gpu::rt_wgpu_3d_create_buffer_fn);
    insert_simple!("rt_wgpu_3d_create_pipeline", gpu::rt_wgpu_3d_create_pipeline_fn);
    insert_simple!("rt_wgpu_3d_create_texture", gpu::rt_wgpu_3d_create_texture_fn);
    insert_simple!("rt_wgpu_3d_end_frame", gpu::rt_wgpu_3d_end_frame_fn);
    insert_simple!("rt_wgpu_3d_end_render_pass", gpu::rt_wgpu_3d_end_render_pass_fn);
    insert_simple!("rt_wgpu_3d_init", gpu::rt_wgpu_3d_init_fn);
    insert_simple!("rt_wgpu_3d_present", gpu::rt_wgpu_3d_present_fn);
    insert_simple!("rt_wgpu_3d_shutdown", gpu::rt_wgpu_3d_shutdown_fn);
    insert_simple!("rt_wgpu_3d_upload_buffer", gpu::rt_wgpu_3d_upload_buffer_fn);
    insert_simple!("rt_wgpu_3d_upload_texture", gpu::rt_wgpu_3d_upload_texture_fn);
    insert_simple!("rt_write_file", cranelift::rt_write_file);
    insert_simple!("serial_println", host_wm_bridge::serial_println);
    insert_simple!("simple_layout_mark", layout::simple_layout_mark);
    insert_simple!("simple_repl_runner_cleanup", repl::simple_repl_runner_cleanup_fn);
    insert_simple!("simple_repl_runner_init", repl::simple_repl_runner_init_fn);
    insert_simple!("spl_bits_to_f64", wsffi::spl_bits_to_f64);
    insert_simple!("spl_dlclose", wsffi::spl_dlclose);
    insert_simple!("spl_dlopen", wsffi::spl_dlopen);
    insert_simple!("spl_backend_plugin_run_v1", wsffi::spl_backend_plugin_run_v1);
    insert_simple!("spl_backend_plugin_describe_v1", wsffi::spl_backend_plugin_describe_v1);
    insert_simple!("spl_dlopen_checked", wsffi::spl_dlopen_checked);
    insert_simple!("spl_dlsym", wsffi::spl_dlsym);
    insert_simple!("spl_dlsym_checked", wsffi::spl_dlsym_checked);
    insert_simple!("spl_dlsym_process_checked", wsffi::spl_dlsym_process_checked);
    insert_simple!("spl_dynlib_snapshot_linux", wsffi::spl_dynlib_snapshot_linux);
    insert_simple!("spl_f64_to_bits", wsffi::spl_f64_to_bits);
    insert_simple!("spl_i64_is_zero", memory::spl_i64_is_zero);
    insert_simple!("spl_str_ptr", wsffi::spl_str_ptr);
    insert_simple!("spl_wffi_call_bool0_checked", wsffi::spl_wffi_call_bool0_checked);
    insert_simple!("spl_wffi_call_bool1_checked", wsffi::spl_wffi_call_bool1_checked);
    insert_simple!("spl_wffi_call_f64", wsffi::spl_wffi_call_f64);
    insert_simple!("spl_wffi_call_f64_checked", wsffi::spl_wffi_call_f64_checked);
    insert_simple!("spl_wffi_call_i64", wsffi::spl_wffi_call_i64);
    insert_simple!("spl_wffi_call_i32_i64_u32_u32_f64_bits", wsffi::spl_wffi_call_i32_i64_u32_u32_f64_bits);
    insert_simple!("spl_wffi_call_i64_checked", wsffi::spl_wffi_call_i64_checked);
    insert_simple!("spl_wffi_try_call_i64_out", wsffi::spl_wffi_try_call_i64_out);
    insert_simple!(
        "spl_wffi_call_i64_into_bytes",
        dynamic_sffi::spl_wffi_call_i64_into_bytes_fn
    );
    insert_simple!(
        "spl_wffi_call_i64_with_bytes",
        dynamic_sffi::spl_wffi_call_i64_with_bytes_fn
    );
    insert_simple!(
        "spl_wffi_call_i64_with_bytes_checked",
        dynamic_sffi::spl_wffi_call_i64_with_bytes_checked_fn
    );
    insert_simple!("spl_fonts_call_init_blob", dynamic_sffi::spl_fonts_call_init_blob_fn);
    insert_simple!("spl_fonts_call_init_path", dynamic_sffi::spl_fonts_call_init_path_fn);
    insert_simple!(
        "spl_fonts_call_layout_text",
        dynamic_sffi::spl_fonts_call_layout_text_fn
    );
    insert_simple!("rt_provider_query_v1_call", dynamic_sffi::rt_provider_query_v1_call_fn);
    insert_simple!("rt_cli_command_v1_call", rt_cli_command_v1_call_interpreter);
    insert_simple!("sqrt", math::sqrt);
    insert_simple!("stderr_flush", io::stderr_flush);
    insert_simple!("stderr_write", io::stderr_write);
    insert_simple!("stdin_read_char", io::input::stdin_read_char);
    insert_simple!("stdout_flush", io::stdout_flush);
    insert_simple!("stdout_write", io::stdout_write);
    insert_simple!("sys_exit", system::sys_exit);
    insert_simple!("sys_free", memory::sys_free);
    insert_simple!("sys_get_args", system::sys_get_args);
    insert_simple!("sys_malloc", memory::sys_malloc);
    insert_simple!("sys_realloc", memory::sys_realloc);
    // Native/codegen paths call the runtime-facing `rt_get_args` name directly
    // (see codegen/instr/calls.rs and codegen/llvm/functions/calls.rs, which
    // both alias `sys_get_args` -> `rt_get_args`), and much of the .spl stdlib
    // (`std.sys`, `nogc_sync_mut.ffi.system`, etc.) declares
    // `extern fn rt_get_args()` and calls it directly rather than going
    // through `sys_get_args`. The interpreter only had `sys_get_args`
    // registered, so any standalone-run script that calls `rt_get_args()`
    // failed with "unknown extern function: rt_get_args" (task #152). Same
    // handler as `sys_get_args` — it just reads process argv either way.
    insert_simple!("rt_get_args", system::sys_get_args);
    insert_simple!("to_int", conversion::to_int);
    insert_simple!("to_string", conversion::to_string);

    // TUI (ratatui) operations — feature-gated
    #[cfg(feature = "tui")]
    {
        insert_simple!("ratatui_object_destroy", tui::ratatui_object_destroy_fn);
        insert_simple!("ratatui_terminal_cleanup", tui::ratatui_terminal_cleanup_fn);
        insert_simple!("ratatui_terminal_clear", tui::ratatui_terminal_clear_fn);
        insert_simple!("ratatui_terminal_new", tui::ratatui_terminal_new_fn);
        insert_simple!("ratatui_textbuffer_backspace", tui::ratatui_textbuffer_backspace_fn);
        insert_simple!("ratatui_textbuffer_insert_char", tui::ratatui_textbuffer_insert_char_fn);
        insert_simple!("ratatui_textbuffer_newline", tui::ratatui_textbuffer_newline_fn);
        insert_simple!("ratatui_textbuffer_new", tui::ratatui_textbuffer_new_fn);
    }

    // Vulkan GPU operations — feature-gated
    #[cfg(feature = "vulkan")]
    {
        insert_simple!("rt_vk_buffer_alloc", gpu::rt_vk_buffer_alloc_fn);
        insert_simple!("rt_vk_buffer_download", gpu::rt_vk_buffer_download_fn);
        insert_simple!("rt_vk_buffer_free", gpu::rt_vk_buffer_free_fn);
        insert_simple!("rt_vk_buffer_upload", gpu::rt_vk_buffer_upload_fn);
        insert_simple!("rt_vk_device_create", gpu::rt_vk_device_create_fn);
        insert_simple!("rt_vk_device_create_for_window", gpu::rt_vk_device_create_for_window_fn);
        insert_simple!("rt_vk_device_free", gpu::rt_vk_device_free_fn);
        insert_simple!("rt_vk_device_sync", gpu::rt_vk_device_sync_fn);
        insert_simple!("rt_vk_kernel_compile", gpu::rt_vk_kernel_compile_fn);
        insert_simple!("rt_vk_kernel_free", gpu::rt_vk_kernel_free_fn);
        insert_simple!("rt_vk_kernel_launch_1d", gpu::rt_vk_kernel_launch_1d_fn);
        insert_simple!("rt_vk_kernel_launch", gpu::rt_vk_kernel_launch_fn);
    }

    // Previously missing from HashMap — simple &[Value] functions
    // PBKDF2, SHA-512, TLS 1.3 crypto helpers
    insert_simple!("rt_pbkdf2_hmac_sha1", pbkdf2::rt_pbkdf2_hmac_sha1);
    insert_simple!("rt_pbkdf2_hmac_sha256", pbkdf2::rt_pbkdf2_hmac_sha256);
    insert_simple!("rt_pbkdf2_hmac_sha384", pbkdf2::rt_pbkdf2_hmac_sha384);
    insert_simple!("rt_pbkdf2_hmac_sha512", pbkdf2::rt_pbkdf2_hmac_sha512);
    insert_simple!("rt_sha512_hash", sha512::rt_sha512_hash);
    insert_simple!("rt_sha512_byte", sha512::rt_sha512_byte);
    insert_simple!("rt_sha512_K", sha512::rt_sha512_k);
    insert_simple!("rt_sha512_H", sha512::rt_sha512_h);
    insert_simple!("rt_sha512_digest", sha512::rt_sha512_digest);
    insert_simple!("rt_sha384_digest", sha512::rt_sha384_digest);
    insert_simple!("rt_tls13_sha256", tls13::rt_tls13_sha256);
    insert_simple!("rt_tls13_hkdf_extract", tls13::rt_tls13_hkdf_extract);
    insert_simple!("rt_tls13_hkdf_extract_into", tls13::rt_tls13_hkdf_extract_into);
    insert_simple!("rt_tls13_hkdf_expand_into", tls13::rt_tls13_hkdf_expand_into);
    insert_simple!("rt_tls13_hkdf_expand_label", tls13::rt_tls13_hkdf_expand_label);
    insert_simple!(
        "rt_tls13_hkdf_expand_label_into",
        tls13::rt_tls13_hkdf_expand_label_into
    );
    insert_simple!(
        "rt_tls13_hkdf_expand_label_derived",
        tls13::rt_tls13_hkdf_expand_label_derived
    );
    insert_simple!("rt_tls13_hkdf_expand_label_key", tls13::rt_tls13_hkdf_expand_label_key);
    insert_simple!("rt_tls13_hkdf_expand_label_iv", tls13::rt_tls13_hkdf_expand_label_iv);
    insert_simple!(
        "rt_tls13_hkdf_expand_label_finished",
        tls13::rt_tls13_hkdf_expand_label_finished
    );
    insert_simple!(
        "rt_tls13_hkdf_expand_label_client_hs",
        tls13::rt_tls13_hkdf_expand_label_client_hs
    );
    insert_simple!(
        "rt_tls13_hkdf_expand_label_server_hs",
        tls13::rt_tls13_hkdf_expand_label_server_hs
    );
    insert_simple!(
        "rt_tls13_hkdf_expand_label_client_app",
        tls13::rt_tls13_hkdf_expand_label_client_app
    );
    insert_simple!(
        "rt_tls13_hkdf_expand_label_server_app",
        tls13::rt_tls13_hkdf_expand_label_server_app
    );
    insert_simple!("rt_tls13_x25519_public_key", tls13::rt_tls13_x25519_public_key);
    insert_simple!("rt_tls13_x25519_shared_secret", tls13::rt_tls13_x25519_shared_secret);
    // TLS client — delegates to the runtime's rustls implementation
    // (net_tls_client.rs). Falls back to the runtime's own refusing stubs
    // only when the build lacks the `runtime-tls` feature; never fakes
    // success. Replaced the old always-`-1` interpreter stubs 2026-08-16.
    insert_simple!("rt_win_https_stream_open_v1", win_https_stream::open);
    insert_simple!("rt_win_https_stream_read_v1", win_https_stream::read);
    insert_simple!("rt_win_https_stream_close_v1", win_https_stream::close);
    insert_simple!("rt_tls_engine_config_client", net_tls_engine::refuse_number);
    insert_simple!("rt_tls_engine_config_server", net_tls_engine::refuse_number);
    insert_simple!("rt_tls_engine_feed", net_tls_engine::refuse_number);
    insert_simple!("rt_tls_engine_new", net_tls_engine::refuse_number);
    insert_simple!("rt_tls_engine_number", net_tls_engine::refuse_number);
    insert_simple!("rt_tls_engine_write", net_tls_engine::refuse_number);
    insert_simple!("rt_tls_engine_config_free", net_tls_engine::refuse_flag);
    insert_simple!("rt_tls_engine_finish", net_tls_engine::refuse_flag);
    insert_simple!("rt_tls_engine_free", net_tls_engine::refuse_flag);
    insert_simple!("rt_tls_engine_name", net_tls_engine::refuse_value);
    insert_simple!("rt_tls_engine_read", net_tls_engine::refuse_value);
    insert_simple!("rt_tls_engine_take", net_tls_engine::refuse_value);
    insert_simple!("rt_tls_client_connect", net_tls_client::rt_tls_client_connect);
    insert_simple!(
        "rt_tls_client_connect_with_sni",
        net_tls_client::rt_tls_client_connect_with_sni
    );
    insert_simple!(
        "rt_tls_client_connect_address_with_sni_timeout",
        net_tls_client::rt_tls_client_connect_address_with_sni_timeout
    );
    insert_simple!("rt_tls_client_write", net_tls_client::rt_tls_client_write);
    insert_simple!(
        "rt_tls_client_read_checked",
        net_tls_client::rt_tls_client_read_checked
    );
    insert_simple!(
        "rt_tls_client_write_timeout",
        net_tls_client::rt_tls_client_write_timeout
    );
    insert_simple!(
        "rt_tls_client_read_timeout_checked",
        net_tls_client::rt_tls_client_read_timeout_checked
    );
    insert_simple!(
        "rt_tls_client_read_bytes_timeout_checked",
        net_tls_client::rt_tls_client_read_bytes_timeout_checked
    );
    insert_simple!("rt_tls_client_close", net_tls_client::rt_tls_client_close);
    insert_simple!(
        "rt_tls_get_protocol_version",
        net_tls_client::rt_tls_get_protocol_version
    );
    insert_simple!("rt_browser_http_job_start", rt_browser_http_job_start_stub);
    insert_simple!(
        "rt_browser_http_job_start_public_limited",
        rt_browser_http_job_start_stub
    );
    insert_simple!("rt_browser_http_job_poll", rt_browser_http_job_poll_stub);
    insert_simple!(
        "rt_browser_http_job_take_response",
        rt_browser_http_job_take_response_stub
    );
    insert_simple!("rt_browser_http_job_take_error", rt_browser_http_job_take_error_stub);
    insert_simple!("rt_browser_http_job_cancel", rt_browser_http_job_bool_stub);
    insert_simple!("rt_browser_http_job_free", rt_browser_http_job_bool_stub);
    // PTY (pseudo-terminal) operations
    insert_simple!("rt_pty_open", pty::rt_pty_open);
    insert_simple!("rt_pty_spawn", pty::rt_pty_spawn);
    insert_simple!("rt_pty_read", pty::rt_pty_read);
    insert_simple!("rt_pty_write", pty::rt_pty_write);
    insert_simple!("rt_pty_close", pty::rt_pty_close);
    insert_simple!("rt_pty_is_running", pty::rt_pty_is_running);
    insert_simple!("rt_pty_hangup", pty::rt_pty_hangup);
    insert_simple!("rt_pty_resize", pty::rt_pty_resize);
    insert_simple!("rt_pty_spawn_exec_v1", pty::rt_pty_spawn_exec_v1);
    insert_simple!("rt_pty_write_bytes_v1", pty::rt_pty_write_bytes_v1);
    insert_simple!("rt_pty_exit_code_v1", pty::rt_pty_exit_code_v1);
    // I/O wrappers that pass empty slice or alias another function
    insert_simple!("rt_stdin_read_line", rt_stdin_read_line_stub);
    insert_simple!("rt_stdout_flush", io::stdout_flush);
    insert_simple!("rt_stderr_flush", io::stderr_flush);
    // Hosted surface selection
    insert_simple!("rt_hosted_select_surface", hosted::select_surface);
    insert_simple!("rt_hosted_set_surface_override", hosted::set_surface_override);
    // Native compilation & execution
    insert_simple!("rt_compile_to_native", native_sffi::rt_compile_to_native);
    insert_simple!("rt_compile_to_native_with_opt", native_sffi::rt_compile_to_native);
    insert_simple!("rt_execute_native", native_sffi::rt_execute_native);
    // Package management
    insert_simple!("rt_package_sha256", package::sha256);
    insert_simple!("rt_package_create_tarball", package::create_tarball);
    insert_simple!("rt_package_extract_tarball", package::extract_tarball);
    insert_simple!("rt_package_file_size", package::file_size);
    insert_simple!("rt_package_copy_file", package::copy_file);
    insert_simple!("rt_package_mkdir_all", package::mkdir_all);
    insert_simple!("rt_package_remove_dir_all", package::remove_dir_all);
    insert_simple!("rt_package_create_symlink", package::create_symlink);
    insert_simple!("rt_package_chmod", package::chmod);
    insert_simple!("rt_package_exists", package::exists);
    insert_simple!("rt_package_is_dir", package::is_dir);
    // Performance primitives (Lane L observability — real impl, time.rs)
    insert_simple!("rt_perf_enable", time::rt_perf_enable_fn);
    insert_simple!("rt_perf_enabled", time::rt_perf_enabled_fn);
    insert_simple!("rt_perf_clock_ns", time::rt_perf_clock_ns_fn);
    insert_simple!("rt_perf_rdtsc", time::rt_perf_rdtsc_fn);
    insert_simple!("rt_perf_cycles_to_ns", time::rt_perf_cycles_to_ns_fn);
    insert_simple!("rt_perf_region_enter", time::rt_perf_region_enter_fn);
    insert_simple!("rt_perf_region_exit", time::rt_perf_region_exit_fn);
    insert_simple!("rt_perf_dump_sdn", time::rt_perf_dump_sdn_fn);
    insert_simple!("rt_perf_free_sdn", time::rt_perf_free_sdn_fn);
    insert_simple!("rt_perf_clear", time::rt_perf_clear_fn);
    // sffi/diag.spl wrappers (native twins: runtime io_print.rs / runtime_native.c).
    // Without these an interpreted `print_err` / `debug_exit_success` call died
    // with "unknown extern function".
    insert_simple!("rt_print_err", io::stderr_write);
    insert_simple!("rt_debug_exit_success", system::rt_debug_exit_success);
    // Descriptor-pinned file-view family backed by simple_runtime::file_view
    // via cache_host::dispatch. Explicit EXTERN_DISPATCH rows keep the O(1)
    // interpreter fast path and static registry-gap gate aligned.
    insert_simple!("rt_file_view_open_beneath_no_follow_v1", cache_host::rt_file_view_open_beneath_no_follow_v1);
    insert_simple!("rt_file_view_mapping_supported_v1", cache_host::rt_file_view_mapping_supported_v1);
    insert_simple!("rt_file_view_map_copy_v1", cache_host::rt_file_view_map_copy_v1);
    insert_simple!("rt_file_view_prefetch_v1", cache_host::rt_file_view_prefetch_v1);
    insert_simple!("rt_file_view_close_v1", cache_host::rt_file_view_close_v1);
    insert_simple!("rt_file_view_pread_exact_v1", cache_host::rt_file_view_pread_exact_v1);
    insert_simple!("rt_file_view_device_v1", cache_host::rt_file_view_device_v1);
    insert_simple!("rt_file_view_inode_v1", cache_host::rt_file_view_inode_v1);
    insert_simple!("rt_file_view_size_v1", cache_host::rt_file_view_size_v1);
    insert_simple!("rt_file_view_map_ro_open_v1", cache_host::rt_file_view_map_ro_open_v1);
    insert_simple!("rt_file_view_map_ro_size_v1", cache_host::rt_file_view_map_ro_size_v1);
    insert_simple!("rt_file_view_map_ro_read_slice_v1", cache_host::rt_file_view_map_ro_read_slice_v1);
    insert_simple!("rt_file_view_map_ro_read_u32_le_v1", cache_host::rt_file_view_map_ro_read_u32_le_v1);
    insert_simple!("rt_file_view_map_ro_read_u64_le_v1", cache_host::rt_file_view_map_ro_read_u64_le_v1);
    insert_simple!("rt_file_view_map_ro_read_utf8_v1", cache_host::rt_file_view_map_ro_read_utf8_v1);
    insert_simple!("rt_file_view_map_ro_close_v1", cache_host::rt_file_view_map_ro_close_v1);

    m.insert(
        "compiler__driver__driver__compiler_driver_create",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            call_loaded_function_by_name(
                "compiler_driver_create",
                evaluated,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )
        }) as ExternHandler,
    );
    m.insert(
        "compiler__driver__driver__CompilerDriver_dot_compile",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            call_loaded_function_by_name(
                "CompilerDriver_dot_compile",
                evaluated,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )
        }) as ExternHandler,
    );
    m.insert(
        "print",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            let resolved = resolve_fmt_for_print(evaluated, env, functions, classes, enums, impl_methods);
            io::print::print(&resolved)
        }) as ExternHandler,
    );
    // `rt_print` is the raw runtime primitive `print`/`print_raw` desugar to
    // (see codegen/instr/calls.rs:3111 `"rt_print" => Some("rt_print_value")`
    // and runtime/src/value/sffi/io_print.rs `#[export_name = "rt_print"]`,
    // a no-newline alias for `rt_print_value`). It was never registered in
    // this interpreter dispatch table -- only the builtin names `print` /
    // `print_raw` were -- because ordinary Simple source calls `print_raw`,
    // never `rt_print` directly. That stopped being true once
    // `src/lib/nogc_sync_mut/sffi/diag.spl` started wrapping it
    // (`fn print_raw(msg): unsafe: rt_print(msg)`) as one of the rt_*
    // migration aliases: that wrapper globally SHADOWS the builtin
    // `print_raw` (Simple's interpreter function table is name-keyed and
    // program-wide), so as soon as any transitively-imported module pulls in
    // diag.spl, every call to `print_raw` anywhere in the program routes to
    // this wrapper, which calls the still-unregistered `rt_print` and dies
    // with "unknown extern function: rt_print" -- observed breaking
    // `src/app/mcp/main.spl` (JSON-RPC response) and the interpreted test
    // runner. See
    // doc/08_tracking/bug/interpreter_rt_print_unregistered_diag_shadow_2026-08-31.md.
    m.insert(
        "rt_print",
        (|evaluated, _env, _functions, _classes, _enums, _impl_methods| io::print::print_raw(evaluated))
            as ExternHandler,
    );
    // `rt_println` through the same `sffi/diag.spl` wrapper shadowing: a program
    // that imports it, however far away, calls the wrapper for `println`.
    // Bug: seed_spec_println_deprecated_or_unregistered_rt_println_2026-12-24.
    m.insert(
        "rt_println",
        (|evaluated, _env, _functions, _classes, _enums, _impl_methods| io::print::print(evaluated)) as ExternHandler,
    );
    m.insert(
        "print_raw",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            let resolved = resolve_fmt_for_print(evaluated, env, functions, classes, enums, impl_methods);
            io::print::print_raw(&resolved)
        }) as ExternHandler,
    );
    m.insert(
        "eprint",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            let resolved = resolve_fmt_for_print(evaluated, env, functions, classes, enums, impl_methods);
            io::print::eprint(&resolved)
        }) as ExternHandler,
    );
    m.insert(
        "eprint_raw",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            let resolved = resolve_fmt_for_print(evaluated, env, functions, classes, enums, impl_methods);
            io::print::eprint_raw(&resolved)
        }) as ExternHandler,
    );
    m.insert(
        "dbg",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            let resolved = resolve_fmt_for_print(evaluated, env, functions, classes, enums, impl_methods);
            io::print::dbg(&resolved)
        }) as ExternHandler,
    );
    m.insert(
        "spl_thread_create",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            concurrency::rt_thread_spawn_isolated_with_context(evaluated, env, functions, classes, enums, impl_methods)
        }) as ExternHandler,
    );
    m.insert(
        "rt_thread_spawn_isolated",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            concurrency::rt_thread_spawn_isolated_with_context(evaluated, env, functions, classes, enums, impl_methods)
        }) as ExternHandler,
    );
    m.insert(
        "rt_thread_spawn_isolated_with_args",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            concurrency::rt_thread_spawn_isolated_with_args_context(
                evaluated,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )
        }) as ExternHandler,
    );
    // Legacy numbered spelling (src/lib/nogc_sync_mut/sffi/concurrent.spl); same ABI as _with_args.
    m.insert(
        "rt_thread_spawn_isolated2",
        (|evaluated, env, functions, classes, enums, impl_methods| {
            concurrency::rt_thread_spawn_isolated_with_args_context(
                evaluated,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )
        }) as ExternHandler,
    );
    m.insert(
        "rt_i18n_context_new",
        (|_evaluated, env, _functions, _classes, _enums, _impl_methods| i18n::rt_i18n_context_new(env))
            as ExternHandler,
    );
    m.insert(
        "rt_i18n_context_insert",
        (|evaluated, env, _functions, _classes, _enums, _impl_methods| i18n::rt_i18n_context_insert(evaluated, env))
            as ExternHandler,
    );
    m.insert(
        "rt_i18n_context_free",
        (|evaluated, env, _functions, _classes, _enums, _impl_methods| i18n::rt_i18n_context_free(evaluated, env))
            as ExternHandler,
    );
    m.insert(
        "rt_i18n_get_message",
        (|evaluated, env, _functions, _classes, _enums, _impl_methods| i18n::rt_i18n_get_message(evaluated, env))
            as ExternHandler,
    );
    m.insert(
        "rt_i18n_severity_name",
        (|evaluated, env, _functions, _classes, _enums, _impl_methods| i18n::rt_i18n_severity_name(evaluated, env))
            as ExternHandler,
    );
    // One Vulkan device: handle-bound rt_vulkan_* rows move off the gpu.rs
    // bridge onto the runtime crate device the vulkan.rs fallback serves.
    #[cfg(feature = "vulkan")]
    gpu::vulkan_runtime_device::install(&mut m);
    m
}

/// Central extern function dispatcher
///
/// Routes extern function calls to the appropriate module based on function name.
/// Uses O(1) HashMap lookup for ~1038 simple extern functions, with a match
/// fallback for ~20 complex externs that need env/functions/classes.
///
/// # Arguments
/// * `name` - The extern function name
/// * `args` - Unevaluated argument expressions
/// * `env` - Current environment
/// * `functions` - Function definitions
/// * `classes` - Class definitions
/// * `enums` - Enum definitions
/// * `impl_methods` - Implementation methods
///
/// # Returns
/// * `Ok(Value)` - Function result
/// * `Err(CompileError)` - Error during execution
pub(crate) fn call_extern_function(
    name: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let alias = crate::interpreter::extern_link_target(name);
    call_runtime_symbol(alias.as_deref().unwrap_or(name), args, env, functions, classes, enums, impl_methods)
}

/// Invoke a resolved runtime symbol in the tree-walk lane.
pub(crate) fn call_runtime_symbol(
    name: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Evaluate all arguments upfront
    crate::perf_counters::bump(&crate::perf_counters::EXTERN_CALLS, 1);
    let t = crate::perf_counters::phase_start();
    let mut evaluated: Vec<Value> = args
        .iter()
        .map(|a| evaluate_expr(&a.value, env, functions, classes, enums, impl_methods))
        .collect::<Result<Vec<_>, _>>()?;
    if matches!(
        name,
        "print" | "println" | "print_raw" | "eprint" | "eprintln" | "eprint_raw" | "dprint"
    ) {
        for (arg, val) in args.iter().zip(evaluated.iter_mut()) {
            if crate::interpreter::expr_is_optional_scalar_for_bare_display(
                &arg.value,
                env,
                functions,
                classes,
                impl_methods,
            ) {
                *val = crate::interpreter::unwrap_optional_scalar_for_bare_display(val.clone());
            }
        }
    }
    crate::perf_counters::phase_end(&crate::perf_counters::EXTERN_NS_ARGS, t);

    let t = crate::perf_counters::phase_start();
    let result = call_runtime_symbol_with_values(name, &evaluated, env, functions, classes, enums, impl_methods);
    crate::perf_counters::phase_end(&crate::perf_counters::EXTERN_NS_DISPATCH, t);
    // `&mut x` on an extern argument must actually write back to `x`.
    //
    // `UnaryOp::RefMut` evaluates its operand to a COPY and wraps that copy
    // (`interpreter/expr/ops.rs:1575,1660`), so an extern that fills a
    // caller-owned out slot -- `spl_wffi_try_call_i64_out`'s `*mut i64`, and
    // the bounded out-byte-buffer call -- wrote into a value nothing could
    // observe, and the caller silently saw its variable unchanged. The native
    // lane has no such gap: there `&mut` is a real pointer and `[u8]` is a
    // heap object mutated in place, so leaving this unwired made the two lanes
    // disagree on the same source.
    //
    // The borrow is shared through an `Arc`, so the callee's writes are already
    // in `evaluated`; all that is missing is publishing them back to the named
    // variable. Only `&mut <identifier>` is written back -- a borrow of a
    // temporary has no slot to write to, and nothing else is touched.
    for (argument, value) in args.iter().zip(evaluated.iter()) {
        let Expr::Unary {
            op: UnaryOp::RefMut,
            operand,
        } = &argument.value
        else {
            continue;
        };
        let Value::BorrowMut(borrow) = value else {
            continue;
        };
        let Expr::Identifier(target) = operand.as_ref() else {
            continue;
        };
        let updated = borrow.inner().clone();
        if let Some(slot) = env.get_mut(target) {
            *slot = updated;
        }
    }
    result
}

/// Dispatch an extern function with pre-evaluated argument values.
///
/// Used by `call_extern_function` after argument evaluation, and directly by
/// the JIT interp-call bridge for extern declarations the JIT could not link
/// natively (e.g. rt_torch_* in a torch-less build).
pub(crate) fn call_extern_function_with_values(
    name: &str,
    evaluated: &[Value],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    // Diagram tracing for extern function calls
    // A body-less `@extern("runtime", "rt_x") fn alias(...)` dispatches its
    // link symbol (todo 1138), before the sandbox check so a deny on the real
    // symbol cannot be sidestepped through an alias.
    let aliased = crate::interpreter::extern_link_target(name);
    let name = aliased.as_deref().unwrap_or(name);
    call_runtime_symbol_with_values(name, evaluated, env, functions, classes, enums, impl_methods)
}

/// Dispatch a resolved runtime symbol without resolving it as a Simple alias again.
pub(crate) fn call_runtime_symbol_with_values(
    name: &str,
    evaluated: &[Value],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    if diagram_sffi::is_diagram_enabled() {
        diagram_sffi::trace_call(name);
    }

    if !simple_runtime::rt_security_host_import_allowed(name.as_ptr(), name.len() as u64) {
        return Err(CompileError::runtime(format!(
            "host import '{name}' denied by active sandbox"
        )));
    }

    // Fast path: O(1) HashMap lookup for extern functions.
    if let Some(func) = EXTERN_DISPATCH.get(name) {
        return func(evaluated, env, functions, classes, enums, impl_methods);
    }

    // Prefix dispatches remain outside the table because they are wildcard namespaces.
    #[cfg(feature = "gui")]
    if name.starts_with("rt_winit_") {
        return winit_sffi::dispatch(name, &evaluated);
    }

    if name.starts_with("rt_rapier2d_") {
        return rapier2d_sffi::dispatch(name, &evaluated);
    }

    // The rt_sdl2_* family is implemented in C (src/runtime/runtime_sdl2.c) and
    // was previously absent from every interpreter path, so any SDL2 call died
    // with "unknown extern function: rt_sdl2_init". That message is
    // indistinguishable from "SDL2 is not installed", which made host-WM
    // dispatch report a missing capability when what was actually missing was
    // this registration. Route the family to the same C implementation the
    // native build links, so failures are reported at the SDL2 level instead.
    //
    // Restored here 2026-08-05: a concurrent commit (f1aa8ec2, "land
    // Vulkan/SDL2/OpenGL dispatch cleanup") applied a stale ~300-line
    // uncommitted worktree diff whose base predated this arm (and the
    // rt_audio_*/rt_opengl_*/rt_oneapi_*/rt_io_file_* registrations below),
    // so committing it silently deleted all of them despite the commit
    // message claiming the opposite for sdl2/opengl/oneapi ("routes ... to
    // their real C implementations") and for io_file ("re-registers"). The
    // real, deliberate part of that commit -- migrating rt_vulkan_* off the
    // constant-stub prefix arm onto the new EXTERN_DISPATCH table rows -- is
    // correct and is NOT touched here. See
    // doc/08_tracking/bug/interpreter_extern_dispatch_cleanup_reverted_sibling_families_2026-08-05.md.
    if name.starts_with("rt_sdl2_") {
        return sdl2::dispatch(name, &evaluated);
    }

    // The rt_glfw_* and rt_sdl3_* families are implemented in C
    // (src/runtime/runtime_glfw.c, src/runtime/runtime_sdl3.c) and linked
    // into every native build via the default runtime source list, but the
    // interpreter runs inside a separate process image (the Rust seed) that
    // does not compile either file in. Before this registration, any call
    // died with "unknown extern function: rt_glfw_init" /
    // "unknown extern function: rt_sdl3_init" — indistinguishable from "not
    // installed". Route both families to the same C implementation the
    // native build links, mirroring the rt_sdl2_ satellite-dlopen arm above.
    // See doc/03_plan/runtime/native_binding/interpreter_extern_registration_lanes.md
    // lane R1. (Wiring was clobbered by unrelated commit 9c80ba664160 on
    // 2026-08-05 and restored 2026-08-17; see
    // doc/08_tracking/bug/interpreter_extern_registration_wiring_clobbered_2026-08-17.md.)
    if name.starts_with("rt_glfw_") {
        return glfw::dispatch(name, &evaluated);
    }

    if name.starts_with("rt_sdl3_") {
        return sdl3::dispatch(name, &evaluated);
    }

    // The rt_audio_* family (31 names) is implemented once, in C, at
    // src/runtime/runtime_audio.c (a real miniaudio-backed engine). It was
    // absent from every interpreter path -- not a registration gap alone,
    // but because runtime_audio.c itself was absent from BOTH C-source lists
    // that gate linkage: the native-product-build list
    // (runtime_compiler.spl's `sources` array) and the C sources this
    // crate's own build script compiles (src/compiler_rust/runtime/build.rs).
    // Same "source-list-absent" shape as rt_sdl2_*/rt_opengl_*/rt_oneapi_*,
    // just missing from both lists instead of one. Deliberately excludes
    // rt_audio_sdl2_* -- a distinct satellite family (census bucket (b),
    // native def already in the default source list, just unregistered) out
    // of scope for this lane. See
    // doc/08_tracking/bug/interpreter_extern_unreachable_names.md bucket (a)
    // and doc/03_plan/runtime/native_binding/interpreter_extern_registration_lanes.md.
    if name.starts_with("rt_audio_") && !name.starts_with("rt_audio_sdl2_") {
        return audio::dispatch(name, &evaluated);
    }

    // rt_fb_*/rt_image_*/rt_simpleos_log_*+rt_log_target_* were bucket (a)
    // "source-list-absent" names left after the rt_audio_* lane above; see
    // doc/08_tracking/bug/interpreter_extern_unreachable_names.md bucket (a).
    // The other 6, rt_mmio_read_u8/u16/u32 + rt_mmio_write_u8/u16/u32,
    // stayed unregistered on purpose: every call site (baremetal
    // allocator/interrupt/syscall .spl plus SimpleOS kernel GUI/driver code)
    // is genuine kernel/baremetal code, never reachable from a hosted
    // interpreter session, so there is no registration gap to fix.
    if name.starts_with("rt_fb_") {
        return framebuffer::dispatch(name, &evaluated);
    }
    if name.starts_with("rt_image_") {
        return image::dispatch(name, &evaluated);
    }
    if name.starts_with("rt_simpleos_log_") || name.starts_with("rt_log_target_") {
        return simpleos_log::dispatch(name, &evaluated);
    }
    // Pure Simple owns rt_socket_set_nonblocking; only its scalar syscall
    // shims are interpreter externs.
    if name == "rt_socket_nonblock_prepare" || name == "rt_socket_nonblock_commit" || name == "rt_socket_nonblock_mask"
    {
        return socket_nonblock::dispatch(name, &evaluated);
    }

    // The rt_opengl_* / rt_oneapi_* families are implemented once, in C, at
    // src/runtime/runtime_native.c (fixed-value capability stubs: no real GL
    // or oneAPI/SYCL binding exists in the core C runtime). Both were absent
    // from every interpreter path -- not because of a registration gap alone,
    // but because runtime_native.c itself was absent from the C sources this
    // crate's build script compiles (src/compiler_rust/runtime/build.rs),
    // leaving nothing linked for a dispatcher to call through. That is the
    // same "source-list-absent" shape the rt_sdl2_* lane found, just against
    // this crate's build list rather than the native-product-build source
    // list at runtime_compiler.spl (which already listed runtime_native). See
    // doc/03_plan/runtime/native_binding/interpreter_extern_registration_lanes.md
    // lane R2.
    if name.starts_with("rt_opengl_") {
        return opengl::dispatch(name, &evaluated);
    }
    if name.starts_with("rt_oneapi_") {
        return oneapi::dispatch(name, &evaluated);
    }

    if name.starts_with("rt_host_gpu_lane_") {
        return match name {
            "rt_host_gpu_lane_event" => host_gpu_lane::rt_host_gpu_lane_event(evaluated),
            "rt_host_gpu_lane_reset" => host_gpu_lane::rt_host_gpu_lane_reset(evaluated),
            "rt_host_gpu_lane_event_count" => host_gpu_lane::rt_host_gpu_lane_event_count(evaluated),
            "rt_host_gpu_lane_begin_count" => host_gpu_lane::rt_host_gpu_lane_begin_count(evaluated),
            "rt_host_gpu_lane_end_count" => host_gpu_lane::rt_host_gpu_lane_end_count(evaluated),
            "rt_host_gpu_lane_last_lane" => host_gpu_lane::rt_host_gpu_lane_last_lane(evaluated),
            "rt_host_gpu_lane_last_phase" => host_gpu_lane::rt_host_gpu_lane_last_phase(evaluated),
            _ => Err(common::unknown_function(name)),
        };
    }

    if name.starts_with("rt_host_gpu_queue_") {
        return match name {
            "rt_host_gpu_queue_reset" => host_gpu_lane::rt_host_gpu_queue_reset(evaluated),
            "rt_host_gpu_queue_emit" => host_gpu_lane::rt_host_gpu_queue_emit(evaluated),
            "rt_host_gpu_queue_emit_payload" => host_gpu_lane::rt_host_gpu_queue_emit_payload(evaluated),
            "rt_host_gpu_queue_drain" => host_gpu_lane::rt_host_gpu_queue_drain(evaluated),
            "rt_host_gpu_queue_submit" => host_gpu_lane::rt_host_gpu_queue_submit(evaluated),
            "rt_host_gpu_queue_complete" => host_gpu_lane::rt_host_gpu_queue_complete(evaluated),
            "rt_host_gpu_queue_packet_count" => host_gpu_lane::rt_host_gpu_queue_packet_count(evaluated),
            "rt_host_gpu_queue_submitted_count" => host_gpu_lane::rt_host_gpu_queue_submitted_count(evaluated),
            "rt_host_gpu_queue_completed_count" => host_gpu_lane::rt_host_gpu_queue_completed_count(evaluated),
            "rt_host_gpu_queue_in_flight_count" => host_gpu_lane::rt_host_gpu_queue_in_flight_count(evaluated),
            "rt_host_gpu_queue_last_status" => host_gpu_lane::rt_host_gpu_queue_last_status(evaluated),
            "rt_host_gpu_queue_last_backend_handle" => host_gpu_lane::rt_host_gpu_queue_last_backend_handle(evaluated),
            "rt_host_gpu_queue_last_device_time_us" => host_gpu_lane::rt_host_gpu_queue_last_device_time_us(evaluated),
            "rt_host_gpu_queue_emit_payload_text" => host_gpu_lane::rt_host_gpu_queue_emit_payload_text(evaluated),
            "rt_host_gpu_queue_last_payload_size" => host_gpu_lane::rt_host_gpu_queue_last_payload_size(evaluated),
            "rt_host_gpu_queue_last_payload_hash" => host_gpu_lane::rt_host_gpu_queue_last_payload_hash(evaluated),
            "rt_host_gpu_queue_last_payload_text" => host_gpu_lane::rt_host_gpu_queue_last_payload_text(evaluated),
            _ => Err(common::unknown_function(name)),
        };
    }

    if name.starts_with("rt_driver_") {
        if let Some(result) = io_driver::dispatch(name, &evaluated) {
            return result;
        }
        return Err(common::unknown_function(name));
    }

    // Typed `rt_vulkan_*` marshalling MUST precede `try_call_dynamic`, which
    // marshals every return as `i64` and would hand back the seven
    // `*const c_char` returns as raw pointers (observable as `.len() == -1`).
    if name.starts_with("rt_vulkan_") && vulkan::signature_of(name).is_some() {
        return vulkan::dispatch(name, &evaluated);
    }

    // Direct Win64 ABI externs declared in
    // src/lib/nogc_sync_mut/io/windows_process_owner_abi.spl (GetProcessHeap,
    // HeapAlloc/HeapFree, CreateProcessW, JobObject management, the
    // ProcThread attribute-list trio, ReadFile/CreateFileW, and the BCrypt
    // family). The final native link already admits these names (see
    // is_windows_system_prefix in the native project tooling), but the
    // interpreter's extern dispatch had no registration for them, so the JIT
    // interp-call bridge died with "function not found: GetProcessHeap" once
    // stub fallback was disabled (windows_pty_owner.spl reaches them while
    // the native-build driver spawns worker processes). Route the exact
    // declared set to real Win32 FFI in windows_abi; Windows hosts only.
    #[cfg(windows)]
    if windows_abi::is_supported_name(name) {
        return windows_abi::dispatch(name, &evaluated);
    }

    // Bare POSIX libc externs declared by path_identity_abi.spl,
    // _PathIdentityPosix/errno_abi.spl and retained_file_abi.spl (malloc,
    // free, realpath, readlink, errno address, open/read/pread/write/close/
    // fsync, Linux statx). Must precede try_call_dynamic: the errno-address
    // extern returns a bridge-owned cell, which is only correct when this
    // module also owns the calls that set errno. posix_abi also keeps an
    // ownership registry (free refuses foreign or double frees). See posix_abi.rs.
    #[cfg(unix)]
    if posix_abi::is_supported_name(name) {
        return posix_abi::dispatch(name, &evaluated);
    }

    // capability gap. None of these five families has a real native
    // implementation anywhere in this tree (no C translation unit, no linked
    // Rust runtime crate) for a dispatcher to resolve against. Registering
    // them here cannot conjure an implementation, so this arm returns an
    // honest, family-named capability-gap error instead of letting them fall
    // into the generic "unknown extern function" text below, which is
    // indistinguishable from a typo or a genuinely unregistered symbol. See
    // capability_gap.rs and
    // doc/03_plan/runtime/native_binding/interpreter_extern_registration_lanes.md
    // lane R3. Deliberately excludes rt_vulkan_ (real family). (Wiring was
    // clobbered by unrelated commit cb71c629f611 on 2026-08-05 and restored
    // 2026-08-17; see
    // doc/08_tracking/bug/interpreter_extern_registration_wiring_clobbered_2026-08-17.md.)
    // Cache host authority + descriptor-pinned file view families, backed
    // by the linked runtime crate (see cache_host.rs).
    if cache_host::is_supported_name(name) {
        return cache_host::dispatch(name, &evaluated);
    }

    if capability_gap::matches(name) {
        return capability_gap::dispatch(name);
    }

    if let Some(result) = dynamic_sffi::try_call_dynamic(name, &evaluated) {
        return result;
    }

    Err(common::unknown_function(name))
}

#[cfg(test)]
#[path = "extern_drift_tests.rs"]
mod extern_drift_tests;

#[cfg(test)]
mod tests {
    use super::*;

    /// Extern return-shape canonicalisation, GPU batch: the registry must hand
    /// back the declared shape (bool availability probes, i64 CUDA status).
    #[test]
    fn gpu_batch_externs_dispatch_canonical_shapes() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut call = |name: &str, args: Vec<Value>| {
            let handler = EXTERN_DISPATCH.get(name).unwrap_or_else(|| panic!("{name} must be registered"));
            handler(&args, &mut env, &mut functions, &mut classes, &enums, &impl_methods).unwrap()
        };
        assert!(matches!(call("rt_webgpu_is_available", vec![]), Value::Bool(false)));
        assert!(matches!(call("rt_opencl_is_available", vec![]), Value::Bool(_)));
        assert!(matches!(call("rt_cuda_stream_destroy", vec![Value::Int(0)]), Value::Int(0)));
        let Value::Int(bad) = call("rt_cuda_stream_destroy", vec![Value::Int(-5)]) else {
            panic!("rt_cuda_stream_destroy must return an i64 status")
        };
        assert!(bad < 0, "negative stream handle must be rejected, got {bad}");
        assert!(matches!(call("rt_vulkan_fence_submission_supported", vec![]), Value::Int(_)));
    }

    /// One Vulkan device: a buffer allocated through the interpreter's
    /// registered `rt_vulkan_*` rows must belong to the same device that the
    /// runtime-served interop names (`vulkan.rs`) operate on. Skips on a host
    /// where Vulkan cannot initialise.
    #[cfg(feature = "vulkan")]
    #[test]
    fn vulkan_registered_rows_share_the_runtime_device() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let mut call = |name: &str, args: Vec<Value>| {
            let handler = EXTERN_DISPATCH.get(name).unwrap_or_else(|| panic!("{name} must be registered"));
            handler(&args, &mut env, &mut functions, &mut classes, &enums, &impl_methods).unwrap()
        };
        if !matches!(call("rt_vulkan_init", vec![]), Value::Bool(true)) {
            eprintln!("skip: Vulkan did not initialise on this host");
            return;
        }
        // storage | transfer src | transfer dst
        let Value::Int(handle) = call("rt_vulkan_alloc_buffer", vec![Value::Int(64), Value::Int(0x23)]) else {
            panic!("rt_vulkan_alloc_buffer must return an i64 handle")
        };
        assert!(handle > 0, "alloc_buffer failed on an initialised device");
        let freed = vulkan::dispatch("rt_vulkan_free_buffer", &[Value::Int(handle)]).unwrap();
        assert!(
            matches!(freed, Value::Int(1)),
            "buffer {handle} from the registered row is unknown to the runtime device: {freed:?}"
        );
        assert!(matches!(call("rt_vulkan_shutdown", vec![]), Value::Bool(true)));
    }

    #[test]
    fn host_capacity_externs_dispatch_typed_snapshots() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        for (name, args) in [
            ("rt_host_memory_headroom_bytes_v1", vec![]),
            ("rt_host_commit_headroom_bytes_v1", vec![]),
            ("rt_host_disk_headroom_bytes_v1", vec![Value::text(".")]),
        ] {
            let handler = EXTERN_DISPATCH.get(name).expect("capacity extern must bypass dynamic SFFI");
            let value = handler(&args, &mut env, &mut functions, &mut classes, &enums, &impl_methods).unwrap();
            let Value::Int(bytes) = value else { panic!("{name} returned a non-integer") };
            #[cfg(windows)]
            assert!(bytes > 0, "{name} returned unavailable capacity");
            #[cfg(unix)]
            assert_eq!(bytes > 0, name == "rt_host_disk_headroom_bytes_v1", "{name}");
            #[cfg(not(any(windows, unix)))]
            assert_eq!(bytes, 0);
        }
        assert!(host_capacity::disk_headroom(&[]).is_err());
        assert!(host_capacity::disk_headroom(&[Value::Int(1)]).is_err());
    }

    #[test]
    fn env_snapshot_aliases_have_identical_typed_results_and_arity() {
        let all = EXTERN_DISPATCH.get("rt_env_all").expect("registered rt_env_all");
        let vars = EXTERN_DISPATCH.get("rt_env_vars").expect("registered rt_env_vars");
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let all_value =
            all(&[], &mut env, &mut functions, &mut classes, &enums, &impl_methods).expect("rt_env_all snapshot");
        let vars_value =
            vars(&[], &mut env, &mut functions, &mut classes, &enums, &impl_methods).expect("rt_env_vars snapshot");
        assert_eq!(format!("{all_value:?}"), format!("{vars_value:?}"));

        for handler in [all, vars] {
            assert!(handler(
                &[Value::Int(1)],
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .is_err());
        }
    }

    #[test]
    fn loader_memory_extern_family_includes_page_size_alignment_query() {
        for symbol in ["rt_mmap_raw", "rt_munmap_raw", "rt_mprotect", "rt_page_size"] {
            assert!(EXTERN_DISPATCH.contains_key(symbol), "missing {symbol}");
        }
    }

    #[test]
    fn dispatches_lexer_shallow_free_without_reclaiming_managed_array() {
        let handler = EXTERN_DISPATCH
            .get("rt_array_free")
            .expect("lexer snapshot cleanup requires rt_array_free registration");
        let managed = Value::array(vec![Value::Int(11), Value::Int(22)]);
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let result = handler(
            &[managed.clone()],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("managed array shallow-free dispatch should succeed");

        assert_eq!(result, Value::Nil);
        // `Value` has never exposed `as_array` -- the call that made 398665ef526
        // delete this test instead of fixing it. Assert the same property
        // directly: the managed array must still carry both original elements.
        assert_eq!(managed, Value::array(vec![Value::Int(11), Value::Int(22)]));
    }

    #[test]
    fn dispatch_registers_cranelift_emit_object_raw() {
        assert!(EXTERN_DISPATCH.contains_key("rt_cranelift_emit_object_raw"));
    }

    /// The seed interprets native_build_main.spl, whose batch children arm
    /// this at entry; an unregistered name is "unknown extern function".
    #[test]
    fn dispatch_registers_child_pdeathsig() {
        assert!(EXTERN_DISPATCH.contains_key("rt_child_set_pdeathsig"));
    }

    #[test]
    fn dispatch_registers_scalar_stage4_test_bridge() {
        assert!(EXTERN_DISPATCH.contains_key("rt_cli_run_tests_process_args"));
    }

    #[test]
    fn dispatch_registers_host_dynlib_family() {
        for name in ["rt_host_dynlib_open", "rt_host_dynlib_symbol", "rt_host_dynlib_close"] {
            assert!(EXTERN_DISPATCH.contains_key(name), "{name} not registered");
        }
    }

    #[test]
    fn actor_hosted_symbols_keep_dynamic_fallback() {
        for name in [
            "rt_actor_spawn",
            "rt_actor_send",
            "rt_actor_stop",
            "rt_actor_try_send",
            "rt_actor_recv",
        ] {
            assert!(simple_common::RUNTIME_SYMBOL_NAMES.contains(&name));
            assert!(!EXTERN_DISPATCH.contains_key(name));
        }
        assert!(!EXTERN_DISPATCH.contains_key("rt_random_hex_exact"));
    }

    /// Guard for #159: a deployed seed binary built before commit
    /// 7714fcb27838 ("fix(runtime): expose scalar CLI argument access")
    /// does not register these externs, and any .spl module calling them
    /// dies with "unknown extern function: rt_cli_arg_count", breaking
    /// `bin/simple test` repo-wide on that binary. This guards the
    /// registration so a future stale-WC sync/revert (see
    /// doc/08_tracking/bug/regression_fn_type_registry_reverted_by_wc_sync_e6fa51c872e_2026-07-17.md
    /// for a precedent of exactly this failure mode) is caught immediately.
    #[test]
    fn dispatch_registers_rt_cli_arg_count_and_at() {
        assert!(EXTERN_DISPATCH.contains_key("rt_cli_arg_count"));
        assert!(EXTERN_DISPATCH.contains_key("rt_cli_arg_at"));
    }

    /// The SHA-256 hasher family must stay registered for the interpreter.
    ///
    /// Before this registration the family was AOT-only, so every interpreted
    /// caller fell through to `dynamic_sffi`, which cannot express either the
    /// native `(*const u8, u64)` argument pair or the packed `RuntimeValue`
    /// return. Interpreted SHA-256 therefore had to be done in pure Simple at
    /// ~7.2 KB/s — a 624 s cost on a single 4 MB font atlas
    /// (doc/08_tracking/bug/vulkan_font_whole_atlas_sha256_per_upload_2026-08-04.md).
    /// A stale-WC sync that dropped these lines would silently reinstate that
    /// cliff, so it is guarded here.
    #[test]
    fn dispatch_registers_sha256_hasher_family() {
        for name in [
            "rt_sha256",
            "rt_sha256_new",
            "rt_sha256_write",
            "rt_sha256_finish",
            "rt_sha256_reset",
            "rt_sha256_free",
        ] {
            assert!(EXTERN_DISPATCH.contains_key(name), "{} not registered", name);
        }
    }

    #[test]
    fn dispatch_registers_rt_heap_registry_count() {
        assert!(EXTERN_DISPATCH.contains_key("rt_heap_registry_count"));

        let mut header = simple_runtime::value::heap::HeapHeader::new(
            simple_runtime::value::heap::HeapObjectType::String,
            std::mem::size_of::<simple_runtime::value::heap::HeapHeader>() as u32,
        );
        simple_runtime::value::heap::register_heap_ptr(&mut header);

        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let result = call_extern_function_with_values(
            "rt_heap_registry_count",
            &[],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        );

        simple_runtime::value::heap::unregister_heap_ptr(&mut header);
        assert!(
            matches!(result, Ok(Value::Int(count)) if count >= 1),
            "rt_heap_registry_count() should observe a registered heap pointer: {result:?}"
        );
    }

    #[test]
    fn dispatch_registers_heap_metric_queries() {
        let names = [
            "rt_heap_live_bytes",
            "rt_heap_aux_live_bytes",
            "rt_heap_array_capacity_bytes",
        ];
        for name in names {
            assert!(EXTERN_DISPATCH.contains_key(name), "missing {name}");
        }

        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        for name in names {
            let result = call_extern_function_with_values(
                name,
                &[],
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            );
            assert!(
                matches!(result, Ok(Value::Int(value)) if value >= 0),
                "{name}() should return a non-negative metric: {result:?}"
            );
        }
    }

    #[test]
    fn dispatch_registers_transient_array_scope_hooks() {
        for name in [
            "rt_transient_array_scope_begin",
            "rt_transient_array_scope_pause",
            "rt_transient_array_scope_end",
            "rt_transient_array_scope_state_v1",
            "rt_transient_array_scope_identity_v1",
            "rt_allocation_owner_identity_v1",
            "rt_transient_heap_promote",
            "rt_transient_heap_promote_share_begin",
            "rt_transient_heap_promote_share_end",
            "rt_rc_share",
            "rt_rc_retain",
            "rt_rc_release",
            "rt_rc_count",
            "rt_heap_graph_bytes",
            "rt_session_heap_begin",
            "rt_session_heap_end",
            "rt_session_alloc_begin",
            "rt_session_alloc_end",
            "rt_transient_heap_adopt",
            "rt_session_heap_id",
        ] {
            assert!(EXTERN_DISPATCH.contains_key(name));
        }
    }

    #[test]
    fn dispatch_registers_rt_get_args_alias_of_sys_get_args() {
        // task #152: standalone `simple run script.spl` scripts declare
        // `extern fn rt_get_args()` directly (std.sys, nogc_sync_mut ffi,
        // native/codegen paths all alias sys_get_args -> rt_get_args), so the
        // interpreter must resolve the bare `rt_get_args` name too, not just
        // `sys_get_args`.
        assert!(EXTERN_DISPATCH.contains_key("rt_get_args"), "missing rt_get_args");
        assert!(EXTERN_DISPATCH.contains_key("sys_get_args"), "missing sys_get_args");

        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let rt_result = call_extern_function_with_values(
            "rt_get_args",
            &[],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        );
        assert!(
            rt_result.is_ok(),
            "rt_get_args() should resolve under interpretation: {rt_result:?}"
        );
    }

    #[test]
    fn dispatch_registers_serial_runtime_family() {
        for name in [
            "rt_serial_open",
            "rt_serial_close",
            "rt_serial_read",
            "rt_serial_write",
            "rt_serial_set_timeout",
            "rt_serial_flush",
            "rt_serial_relay",
        ] {
            assert!(EXTERN_DISPATCH.contains_key(name), "missing {name}");
        }
    }

    #[test]
    fn bytes_to_string_dispatches_through_shared_converter() {
        let handler = EXTERN_DISPATCH.get("bytes_to_string").expect("registered converter");
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let bytes = Value::array(vec![Value::Int(0x68), Value::Int(0xc3), Value::Int(0xa9)]);

        let result = handler(&[bytes], &mut env, &mut functions, &mut classes, &enums, &impl_methods).unwrap();

        assert_eq!(result, Value::text("hé"));
    }

    /// Regression for bug seed_flat_registry_len_i64_2026-07-17: minimal
    /// repro is `extern fn rt_string_bytes(value: text) -> [i64]` +
    /// `rt_string_bytes("abc").len()` under the interpreter. Before the fix
    /// (no `EXTERN_DISPATCH` entry for `rt_string_bytes`), the call fell
    /// through to `interpreter_extern::dynamic_sffi`'s dlopen-based fallback,
    /// which returned a raw `RuntimeValue` array handle from a *separate*
    /// runtime instance wrapped as `Value::Int` — every array method call on
    /// it (starting with `.len()`) crashed with `method 'len' not found on
    /// type 'i64' (receiver value: <pointer-shaped number>)`. This asserts
    /// the dispatch table has a native handler and that it returns a real
    /// `Value::Array` of the correct byte values (not just "doesn't crash").
    #[test]
    fn rt_string_bytes_dispatches_through_native_handler_seed_flat_registry_len_i64_2026_07_17() {
        assert!(
            EXTERN_DISPATCH.contains_key("rt_string_bytes"),
            "missing rt_string_bytes"
        );

        let handler = EXTERN_DISPATCH.get("rt_string_bytes").expect("registered handler");
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let result = handler(
            &[Value::text("abc")],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("rt_string_bytes should not error on a plain text argument");

        assert_eq!(
            result,
            Value::array(vec![
                Value::Int(b'a' as i64),
                Value::Int(b'b' as i64),
                Value::Int(b'c' as i64)
            ]),
            "rt_string_bytes(\"abc\") must be a real Value::Array([97, 98, 99]), not an opaque handle"
        );
    }

    /// sdoctest_mode_unknown_extern_rt_string_ends_with_2026-08-07.
    ///
    /// `extern fn rt_string_ends_with` (src/lib/text.spl:52) had no
    /// `EXTERN_DISPATCH` entry, so every interpreted call — including the one
    /// `--sdoctest` makes via `sdoctest/discovery.spl`'s
    /// `file_path.ends_with(".md")` — died with
    /// `semantic: unknown extern function: rt_string_ends_with`.
    /// Asserts the entry exists AND computes the right answer (a registration
    /// that always returned false would still make `--sdoctest` find no files).
    #[test]
    fn rt_string_ends_with_is_registered_and_correct_sdoctest_2026_08_07() {
        assert!(
            EXTERN_DISPATCH.contains_key("rt_string_ends_with"),
            "missing rt_string_ends_with"
        );
        let handler = EXTERN_DISPATCH.get("rt_string_ends_with").expect("registered handler");

        let cases: &[(&str, &str, bool)] = &[
            ("notes.md", ".md", true),
            ("notes.mdx", ".md", false),
            ("md", ".md", false),
            (".md", ".md", true),
            ("anything", "", true),
            ("", ".md", false),
            // multi-byte suffix: byte-wise tail compare must not split a
            // codepoint or report a false hit
            ("héllo…", "…", true),
            ("héllo…", "o…", true),
        ];

        for &(subject, suffix, expected) in cases {
            let mut env = Env::new();
            let mut functions = HashMap::new();
            let mut classes = HashMap::new();
            let enums = HashMap::new();
            let impl_methods = HashMap::new();
            let result = handler(
                &[Value::text(subject), Value::text(suffix)],
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .expect("rt_string_ends_with should not error on two text arguments");
            assert_eq!(
                result,
                Value::Bool(expected),
                "rt_string_ends_with({subject:?}, {suffix:?})"
            );
        }
    }

    /// Same gap, next line of `src/lib/text.spl`. Pins the C runtime's exact
    /// contract: LAST BYTE offset (owner decision 2026-11-07), -1 on miss, and
    /// the empty needle returning the subject's byte LENGTH rather than 0.
    #[test]
    fn rt_string_rfind_is_registered_and_matches_c_runtime_semantics() {
        assert!(
            EXTERN_DISPATCH.contains_key("rt_string_rfind"),
            "missing rt_string_rfind"
        );
        let handler = EXTERN_DISPATCH.get("rt_string_rfind").expect("registered handler");

        let cases: &[(&str, &str, i64)] = &[
            ("a/b/c", "/", 3),
            ("abcabc", "abc", 3),
            ("abc", "abc", 0),
            ("abc", "zz", -1),
            ("ab", "abc", -1),
            ("abc", "", 3),
            ("", "", 0),
            ("", "a", -1),
            ("é🙂xé", "é", 7),
            ("é🙂xé", "", 9),
        ];

        for &(subject, needle, expected) in cases {
            let mut env = Env::new();
            let mut functions = HashMap::new();
            let mut classes = HashMap::new();
            let enums = HashMap::new();
            let impl_methods = HashMap::new();
            let result = handler(
                &[Value::text(subject), Value::text(needle)],
                &mut env,
                &mut functions,
                &mut classes,
                &enums,
                &impl_methods,
            )
            .expect("rt_string_rfind should not error on two text arguments");
            assert_eq!(result, Value::Int(expected), "rt_string_rfind({subject:?}, {needle:?})");
        }
    }

    /// Compiler core/types.spl uses raw byte offsets, not Option or character indices.
    #[test]
    fn rt_string_find_is_registered_and_returns_raw_byte_offsets() {
        let handler = EXTERN_DISPATCH.get("rt_string_find").expect("registered rt_string_find handler");
        let cases: &[(&str, &str, i64)] = &[
            ("abcabc", "abc", 0),
            ("a/b/c", "/", 1),
            ("abc", "c", 2),
            ("abc", "zz", -1),
            ("ab", "abc", -1),
            ("abc", "", 0),
            ("", "", 0),
            ("", "a", -1),
            ("é🙂xé", "x", 6),
            ("é🙂xé", "é", 0),
            ("a\0b\0c", "b\0", 2),
            ("a\0b", "\0", 1),
            ("a\0b", "\0c", -1),
        ];
        for &(subject, needle, expected) in cases {
            let result = handler(
                &[Value::text(subject), Value::text(needle)],
                &mut Env::new(),
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            ).expect("two text arguments");
            assert_eq!(result, Value::Int(expected), "find({subject:?}, {needle:?})");
        }
    }

    #[test]
    fn rt_string_find_preserves_runtime_handle_bytes_and_mixed_arguments() {
        use simple_runtime::value::{rt_string_free, rt_string_new};
        let handler = EXTERN_DISPATCH.get("rt_string_find").expect("registered rt_string_find handler");
        // A runtime string is a byte span; lossy UTF-8 decoding would move 'x'
        // from byte 2 to byte 4 and corrupt the raw-byte needle match.
        let subject_bytes = b"\xff\0x\xff";
        let needle_bytes = b"\xff";
        let subject = rt_string_new(subject_bytes.as_ptr(), subject_bytes.len() as u64);
        let needle = rt_string_new(needle_bytes.as_ptr(), needle_bytes.len() as u64);
        let cases = [
            (Value::Int(subject.to_raw() as i64), Value::text("x"), 2),
            (Value::Int(subject.to_raw() as i64), Value::Int(needle.to_raw() as i64), 0),
            (Value::text("text"), Value::Int(needle.to_raw() as i64), -1),
            (Value::Int(subject.to_raw() as i64), Value::text(""), 0),
        ];
        for (subject_value, needle_value, expected) in cases {
            let result = handler(
                &[subject_value, needle_value],
                &mut Env::new(),
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            ).expect("valid runtime string handle");
            assert_eq!(result, Value::Int(expected));
        }
        rt_string_free(subject);
        rt_string_free(needle);
    }

    #[test]
    fn rt_string_find_rejects_wrong_arity_and_non_text_arguments() {
        let handler = EXTERN_DISPATCH.get("rt_string_find").expect("registered rt_string_find handler");
        for args in [
            vec![],
            vec![Value::text("one")],
            vec![Value::text("one"), Value::text("two"), Value::text("three")],
            vec![Value::Nil, Value::text("")],
            vec![Value::text(""), Value::Nil],
            vec![Value::Int(42), Value::text("x")],
        ] {
            let result = handler(
                &args,
                &mut Env::new(),
                &mut HashMap::new(),
                &mut HashMap::new(),
                &HashMap::new(),
                &HashMap::new(),
            );
            assert!(result.is_err(), "rt_string_find accepted invalid arguments {args:?}");
        }
    }

    /// Arity is enforced rather than silently defaulting: a 1-argument call
    /// must be an error, not `false`.
    #[test]
    fn rt_string_ends_with_rejects_missing_second_argument() {
        let handler = EXTERN_DISPATCH.get("rt_string_ends_with").expect("registered handler");
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let result = handler(
            &[Value::text("notes.md")],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        );
        assert!(
            result.is_err(),
            "rt_string_ends_with with 1 argument must error, got {result:?}"
        );
    }

    #[test]
    fn rt_string_bytes_rejects_non_text_argument() {
        let handler = EXTERN_DISPATCH.get("rt_string_bytes").expect("registered handler");
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let result = handler(
            &[Value::Int(42)],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        );
        assert!(
            result.is_err(),
            "rt_string_bytes should reject a non-text argument, not silently misbehave"
        );
    }

    #[test]
    fn temporary_text_pointer_externs_are_registered_and_dispatch() {
        let handler = EXTERN_DISPATCH.get("rt_string_data").expect("registered handler");
        assert!(EXTERN_DISPATCH.contains_key("rt_string_len"));
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let result = handler(
            &[Value::text("abc")],
            &mut env,
            &mut functions,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .expect("rt_string_data should accept interpreter text");
        let ptr = match result {
            Value::Int(ptr) => ptr,
            other => panic!("rt_string_data must return a pointer, got {other:?}"),
        };
        assert_eq!(unsafe { std::slice::from_raw_parts(ptr as *const u8, 3) }, b"abc");
    }

    #[test]
    fn rt_string_data_rejects_missing_argument() {
        let handler = EXTERN_DISPATCH.get("rt_string_data").expect("registered handler");
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        assert!(handler(&[], &mut env, &mut functions, &mut classes, &enums, &impl_methods).is_err());
    }

    #[test]
    fn packed_span_contract_family_is_registered() {
        for symbol in [
            "rt_packed_span_v1_resolve_base",
            "rt_packed_span_v1_probe_verdict",
            "rt_packed_span_v1_flags_bits",
            "rt_packed_span_v1_last_verdict",
            "rt_packed_span_v1_last_rejection",
            "rt_packed_span_v1_rejected_count",
            "rt_packed_span_v1_resolve_count",
            "rt_packed_span_v1_admitted_element_count",
            "rt_packed_span_v1_struct_size",
        ] {
            assert!(EXTERN_DISPATCH.contains_key(symbol), "missing {symbol}");
        }
    }

    #[test]
    fn mutating_vulkan_readback_adapters_are_native_only() {
        for symbol in [
            "rt_vulkan_copy_from_buffer_array",
            "rt_vulkan_copy_from_buffer_regions",
            "rt_vulkan_copy_from_buffer_strided",
        ] {
            assert!(
                !EXTERN_DISPATCH.contains_key(symbol),
                "{symbol} cannot be registered until interpreter place writeback is supported"
            );
        }
    }

    #[test]
    fn seed_extern_registry_wave_handlers_register_and_fail_closed() {
        let mut env = Env::new();
        let mut functions = HashMap::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();

        let sleep = EXTERN_DISPATCH
            .get("rt_thread_sleep_ms")
            .expect("rt_thread_sleep_ms registered");
        assert_eq!(
            sleep(&[Value::Int(0)], &mut env, &mut functions, &mut classes, &enums, &impl_methods).unwrap(),
            Value::Nil
        );

        for name in [
            "rt_hosted_safe_artifact_bundle3_identity_v1",
            "rt_hosted_safe_artifact_bundle_n_identity_v1",
        ] {
            let handler = EXTERN_DISPATCH.get(name).unwrap_or_else(|| panic!("missing {name}"));
            assert_eq!(
                handler(&[], &mut env, &mut functions, &mut classes, &enums, &impl_methods).unwrap(),
                Value::Int(-1),
                "{name}"
            );
        }

        for name in [
            "rt_hosted_safe_artifact_bundle_n_finish_v1",
            "rt_fork_parent_peak_rss_bytes",
            "rt_hal_buffer_dispatch_compare_v3",
            "rt_hal_process_socket_lifecycle_init_v4",
            "rt_linux_group_start_stream_v2",
            "rt_linux_group_stream_verify_broker_profiled_v3",
            "rt_local_unix_listen_v1",
            "rt_process_pin_executable",
            "rt_process_validate_byte_endpoint_v1",
            "rt_process_inspection_v1_start_pinned_value",
            "rt_process_observation_v5_reserved_start_admitted_value",
            "rt_process_observation_v6_reserved_poll_launch_value",
            "rt_sosix_darwin_bound_image_v1_start_value",
            "rt_sosix_directory_pair_open_v1",
        ] {
            let handler = EXTERN_DISPATCH.get(name).unwrap_or_else(|| panic!("missing {name}"));
            assert!(
                handler(&[], &mut env, &mut functions, &mut classes, &enums, &impl_methods).is_err(),
                "{name} must fail closed in interpreter mode"
            );
        }
    }
}
