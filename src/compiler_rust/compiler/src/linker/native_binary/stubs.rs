use std::collections::HashSet;
use std::path::{Path, PathBuf};

use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
use simple_common::target::{TargetArch, TargetOS};

use crate::linker::error::{LinkerError, LinkerResult};

use super::builder::NativeBinaryBuilder;
use super::options::{compile_c_args, detect_c_compiler, detect_nm_command, is_msvc_compiler, NativeBinaryOptions};

/// Env var escape hatch (task #97): when set to "1", a rt_* symbol that would otherwise
/// silently receive a fabricated zero-returning stub is downgraded to a loud warning
/// instead of a hard build failure.
pub(super) const ALLOW_UNRESOLVED_RT_ENV: &str = "SIMPLE_ALLOW_UNRESOLVED_RT";

/// Symbols in the extra_keep allowlist used for both pass-1 and pass-2 stub generation.
const EXTRA_KEEP: &[&str] = &[
    "BackendPort",
    "BlockResolver",
    "AopWeaver",
    "CodegenPipeline",
    "CompilerBackendImpl",
    "DiContainer",
    "compile_module_with_backend",
    "Scope",
    "ScopeId",
    "SymbolTable",
    "LogAspect",
    "NativeLinkOptions",
    "visibilitychecker_new",
    "VisibilityWarning.new",
    "with_resolved_blocks",
    "write_elf_bytes_to_file",
    "HirLowering",
    "desugar_module",
    "optimize_mir_module",
    "process_async_mir",
    "get_effective_backend_name",
    "resolve_methods",
    "link_to_native",
    "link_llvm_native",
    "link_to_smf",
    "link_to_self_contained",
    "run_monomorphization",
    "run_compile",
    "generate_cmake_for_modules",
    "SmfHeader.new_v1_1",
    "new",
    "create",
    "from_function",
    "aggressive",
    "eval_static_assert",
    "int",
    "preprocess_conditionals",
    "load_path",
    "join_path",
    "is_absolute_path",
    "for_arch",
    "host",
    "parse",
    "parse_leak_dump",
    "symbols_get",
    "size",
    "speed",
    "RUNTIME_SYMBOL_NAMES.contains",
    "checker_check_symbol_access",
    "checker_get_warnings",
    "checker_record_warning",
    "simple_contract_check",
    "simple_contract_check_msg",
    "fallback",
    "doctest_is_dir",
    "doctest_is_file",
    "doctest_path_contains",
    "doctest_path_exists",
    "doctest_path_has_extension",
    "doctest_read_file",
    "doctest_walk_directory",
    "sffi_regex_is_match",
    "sffi_regex_find",
    "sffi_regex_find_all",
    "sffi_regex_captures",
    "sffi_regex_replace",
    "sffi_regex_replace_all",
    "sffi_regex_split",
    "sffi_regex_split_n",
    "native_http_send",
    "rt_http_request_v2",
    "rt_win_https_stream_open_v1",
    "rt_win_https_stream_read_v1",
    "rt_win_https_stream_close_v1",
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
];

const RT_KEEP: &[&str] = &[
    "rt_time_now_nanos",
    "rt_time_now_micros",
    "rt_time_now_unix_micros",
    "rt_file_mmap_read_text",
    "rt_file_mmap_len",
    "rt_file_mmap_read_text_rv",
    "rt_file_mmap_read_bytes",
    "rt_file_mmap_read_bytes_rv",
    "rt_file_read_text_rv",
    "rt_file_read_text_at",
    "rt_file_read_bytes_at",
    "rt_file_write_text_at",
    "rt_file_write_text_at_cached",
    "rt_file_write_text_at_cached_repeat",
    "rt_file_write_bytes_at",
    "rt_mmap",
    "rt_mmap_create",
    "rt_mmap_raw",
    "rt_munmap",
    "rt_munmap_raw",
    "rt_madvise",
    "rt_msync",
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
    "rt_process_spawn_async",
    "rt_process_spawn_guarded",
    "rt_process_wait",
    "rt_process_is_running",
    "rt_process_kill",
    "rt_hostname",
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
    "panic",
    // TODO(rt_io_file): drop these 12 entries once the deployed runtime carries
    // the symbols. They are NOT bootstrap placeholders — they are the public
    // `FileHandle`/`File` API of `src/lib/nogc_sync_mut/io/file.spl`, and while
    // they sat here undefined every one of them was silently replaced with a
    // zero-returning stub: `File.write` returned Ok, wrote nothing, and
    // `File.exists` reported false, all at exit 0. Implementations now exist in
    // `runtime/src/value/sffi/file_io/io_file.rs` (verified defined via `nm`),
    // but a native link still resolves against the *deployed*
    // `target/bootstrap/libsimple_runtime.a`, which predates them. Removing an
    // entry before that archive is rebuilt turns every native build into a hard
    // failure, so the removal must follow the runtime redeploy, never precede
    // it. `rt_io_file_metadata` is already gone from this list: nothing declares
    // it any more (file.spl now assembles FileMetadata from scalar externs).
    // See doc/08_tracking/bug/rt_io_file_family_undefined_stubbed_silent_data_loss_2026-08-05.md
    "rt_io_file_open",
    "rt_io_file_read",
    "rt_io_file_read_all",
    "rt_io_file_read_all_binary",
    "rt_io_file_read_line",
    "rt_bytes_to_text",
    "rt_io_file_write",
    "rt_io_file_write_all",
    "rt_io_file_flush",
    "rt_io_file_seek",
    "rt_io_file_close",
    "rt_io_file_set_permissions",
    "rt_io_file_exists",
    "rt_io_file_delete",
    "rt_io_tcp_bind",
    "rt_io_tcp_accept",
    "rt_io_tcp_accept_timeout",
    "rt_io_tcp_connect",
    "rt_io_tcp_connect_timeout",
    "rt_dns_lookup",
    "rt_io_tcp_read",
    "rt_io_tcp_read_exact",
    "rt_io_tcp_read_exact_len",
    "rt_io_tcp_read_line",
    "rt_io_tcp_write",
    "rt_io_tcp_write_bytes",
    "rt_io_tcp_write_text",
    "rt_io_tcp_write_text_read_exact_len",
    "rt_io_tcp_flush",
    "rt_io_tcp_close",
    "rt_io_tcp_local_addr",
    "rt_io_tcp_peer_addr",
    "rt_io_tcp_set_nodelay",
    "rt_io_tcp_set_read_timeout",
    "rt_io_tcp_set_write_timeout",
    "rt_io_tcp_shutdown",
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
    "rt_io_udp_bind",
    "rt_io_udp_recv_from",
    "rt_io_udp_send_to",
    "rt_io_udp_connect",
    "rt_io_udp_send",
    "rt_io_udp_recv",
    "rt_io_udp_local_addr",
    "rt_io_udp_join_multicast",
    "rt_io_udp_leave_multicast",
    "rt_io_udp_set_broadcast",
    "rt_io_udp_set_multicast_loop",
    "rt_io_udp_set_nonblocking",
    "rt_io_udp_set_read_timeout",
    "rt_io_udp_close",
    "rt_epoll_create",
    "rt_epoll_ctl",
    "rt_epoll_wait",
    "rt_stdin_read",
    "rt_stdin_read_all",
    "rt_stdin_read_timeout_v1",
    "rt_stdin_read_line",
    "rt_stdout_write",
    "rt_stdout_flush",
    "rt_stderr_write",
    "rt_stderr_flush",
    "acquire",
    "empty",
    "defaults",
    "mem_enable",
    "mem_snapshot",
    "mem_disable",
    "mem_dump_leaks",
    "mem_live_count",
    "mem_live_bytes",
    "mem_reset",
    "rt_text_to_bytes",
    "rt_utf8_count_codepoints",
    "rt_utf8_validate",
    "rt_utf8_find_invalid",
    "rt_text_count_codepoints",
    "rt_text_count_codepoints_cached",
    "rt_text_validate_utf8",
    "rt_text_find_invalid_utf8",
    "rt_text_is_ascii",
    "rt_text_to_upper_ascii",
    "rt_text_to_lower_ascii",
    "rt_simd_str_search",
    "rt_simd_str_last_index_of",
    "rt_simd_str_equal",
    "rt_swi_build",
    "rt_swi_char_to_byte",
    "rt_swi_byte_to_char",
    "rt_swi_free",
    "rt_rank_select_build",
    "rt_rank_query",
    "rt_select_query",
    "rt_rank_select_free",
    "rt_fault_set_stack_overflow_detection",
    "rt_fault_set_timeout",
    "rt_fault_set_execution_limit",
    "rt_debug_set_active",
    "rt_debug_enable",
    "rt_debug_disable",
    "rt_file_rename",
    "rt_crc32_text",
    "rt_file_sync",
    "rt_dir_sync",
    "rt_file_create_excl",
    "rt_mem_snapshot_open",
    "rt_mem_snapshot_record",
    "rt_mem_snapshot_close",
    "rt_mem_trace_append_bytes",
    "rt_mem_trace_append_array",
    "rt_file_write",
    "rt_file_delete",
    "rt_file_size",
    "rt_file_lock",
    "rt_file_unlock",
    "rt_file_lock_owned_acquire_v2",
    "rt_file_lock_owned_state_v2",
    "rt_file_lock_owned_release_v2",
    "rt_getpid",
    "rt_file_hash_sha256",
    "rt_path_parent",
    "range",
];

fn is_valid_c_ident(sym: &str) -> bool {
    !sym.is_empty() && sym.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && sym != "int"
}

/// Runtime symbols whose C ABI returns 0 on success (or mode fallback), so a
/// fabricated zero-returning stub would silently report success or corrupt file
/// permissions (`status_zero_callers_left_alone_2026-12-23`). Linkers must
/// refuse to build even when `SIMPLE_ALLOW_UNRESOLVED_RT=1` is set.
fn is_status_zero_refused_rt_symbol(sym: &str) -> bool {
    let bare = sym.trim_start_matches('_');
    matches!(
        bare,
        "rt_snapshot_symlink_create_nofollow_v1"
            | "rt_snapshot_symlink_match_nofollow_v1"
            | "rt_snapshot_readonly_nofollow_v1"
            | "rt_linux_group_cancel_v1"
            | "rt_linux_group_parent_release_v1"
            | "rt_linux_group_stream_admit_v2"
            | "rt_linux_group_stream_release_inherited_v2"
            | "rt_linux_group_stream_collect_no_child_v2"
            | "rt_linux_group_stream_admit_profiled_v3"
            | "rt_linux_group_stream_verify_broker_profiled_v3"
            | "rt_process_validate_piped_ref_v1"
            | "rt_process_validate_piped_owned_v2"
            | "rt_process_validate_byte_endpoint_v1"
            | "rt_windows_private_publish_v1"
            | "rt_windows_private_file_write_v1"
            | "rt_sosix_directory_pair_revalidate_v1"
            | "rt_sosix_directory_pair_check_v1"
            | "rt_sosix_directory_pair_close_v1"
            | "rt_sosix_directory_pair_snapshot_v1"
            | "rt_file_mode"
    )
}

fn is_allowed_auto_stub(sym: &str, allow_bootstrap_placeholders: bool) -> bool {
    if is_status_zero_refused_rt_symbol(sym) {
        return false;
    }
    let valid_ident = is_valid_c_ident(sym);
    if !allow_bootstrap_placeholders {
        // Hosted non-bootstrap builds allow only valid C-identifier compiler
        // GLOBAL_*/SCOPE_* data slots; never emit function or asm stubs for
        // unbacked user/runtime symbols (including substrings like my_GLOBAL_fn
        // or dotted symbols like foo.SCOPE_bar).
        return valid_ident && (sym.starts_with("GLOBAL_") || sym.starts_with("SCOPE_"));
    }
    let is_compiler_global_slot = sym.contains("GLOBAL_") || sym.contains("SCOPE_");
    if is_compiler_global_slot {
        return true;
    }
    EXTRA_KEEP.contains(&sym)
        || RT_KEEP.contains(&sym)
        || (sym.starts_with("rt_") && std::env::var(ALLOW_UNRESOLVED_RT_ENV).as_deref() == Ok("1"))
}

/// Generate C source code for symbol stubs given a set of symbol names.
///
/// Hosted non-bootstrap builds (`allow_bootstrap_placeholders == false`) emit
/// ZERO function `return 0` or inline-asm stubs — even for names colliding with
/// `EXTRA_KEEP` (`new`, `create`, `parse`, `sffi_regex_*`, `native_tcp_*`),
/// `RT_KEEP`, or `GLOBAL_`/`SCOPE_` substrings — so every unbacked user or
/// runtime `@extern` fails closed at link time
/// (#77 / `unregistered_extern_silent_nil_2026-08-01`).
///
/// Explicit bootstrap builds (`SIMPLE_BOOTSTRAP=1` or linking `simple_compiler`)
/// allow only `EXTRA_KEEP`, `RT_KEEP`, `GLOBAL_*`/`SCOPE_*`, or `rt_*` under
/// `SIMPLE_ALLOW_UNRESOLVED_RT=1`; unallowlisted symbols are never stubbed.
fn gen_stub_code_for_mode(
    symbols: &std::collections::BTreeSet<String>,
    use_strong: bool,
    target_os: TargetOS,
    ret_insn: &str,
    allow_bootstrap_placeholders: bool,
) -> String {
    let attr = if use_strong { "" } else { "__attribute__((weak)) " };
    let mut code = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
    for sym in symbols {
        if !is_allowed_auto_stub(sym, allow_bootstrap_placeholders) {
            continue;
        }
        let is_data = sym.contains("GLOBAL_") || sym.contains("SCOPE_");
        let valid_ident = is_valid_c_ident(sym);
        if is_data && valid_ident {
            code.push_str(&format!("{1}int64_t {0} = 0;\n", sym, attr));
        } else if !allow_bootstrap_placeholders {
            continue;
        } else if valid_ident {
            code.push_str(&format!("{1}int64_t {0}(void) {{ return 0; }}\n", sym, attr));
        } else if matches!(target_os, TargetOS::FreeBSD) {
            let clean = sym.replace('\"', "");
            code.push_str(&format!(
                "__asm__(\".globl {0}\\n{0}:\\n  {1}\\n\");\n",
                clean, ret_insn
            ));
        } else if !use_strong {
            let clean = sym.replace('\"', "");
            #[cfg(target_os = "macos")]
            code.push_str(&format!(
                "__asm__(\".weak_definition _{0}\\n_{0}:\\n  {1}\\n\");\n",
                clean, ret_insn
            ));
            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
            code.push_str(&format!("__asm__(\".weak {0}\\n{0}:\\n  {1}\\n\");\n", clean, ret_insn));
            #[cfg(target_os = "windows")]
            code.push_str(&format!("__attribute__((weak)) void {0}(void) {{}}\n", clean));
        }
    }
    code
}

fn gen_stub_code(
    symbols: &std::collections::BTreeSet<String>,
    use_strong: bool,
    target_os: TargetOS,
    ret_insn: &str,
) -> String {
    gen_stub_code_for_mode(symbols, use_strong, target_os, ret_insn, true)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MainShimRequirements {
    has_runtime: bool,
    needs_args: bool,
    needs_runtime_init: bool,
    needs_runtime_shutdown: bool,
    needs_module_init: bool,
}

fn is_cli_args_symbol(sym: &str) -> bool {
    matches!(
        sym,
        "spl_init_args"
            | "spl_arg_count"
            | "spl_get_arg"
            | "rt_get_args"
            | "rt_get_argc"
            | "rt_get_arg_count"
            | "sys_get_args"
            | "rt_cli_get_args"
            | "rt_cli_args"
            | "rt_cli_arg_count"
            | "rt_cli_arg_at"
            | "rt_set_args"
            | "rt_set_args_wide"
    )
}

fn normalize_object_symbol(name: &str, target_os: TargetOS) -> &str {
    if target_os == TargetOS::MacOS {
        name.strip_prefix('_').unwrap_or(name)
    } else {
        name
    }
}

fn scan_object_reloc_requirements(
    path: &Path,
    target_os: TargetOS,
    reloc_undefs: &mut HashSet<String>,
    defines_module_init: &mut bool,
) -> bool {
    let Ok(data) = std::fs::read(path) else {
        return false;
    };
    let Ok(obj) = object::File::parse(&*data) else {
        return false;
    };
    for sym in obj.symbols() {
        if sym.is_definition()
            && sym
                .name()
                .ok()
                .is_some_and(|n| normalize_object_symbol(n, target_os) == "__module_init")
        {
            *defines_module_init = true;
        }
    }
    for section in obj.sections() {
        for (_, reloc) in section.relocations() {
            if let RelocationTarget::Symbol(sym_idx) = reloc.target() {
                if let Ok(sym) = obj.symbol_by_index(sym_idx) {
                    if sym.is_undefined() {
                        if let Ok(name) = sym.name() {
                            let normalized = normalize_object_symbol(name, target_os);
                            if !normalized.is_empty() {
                                reloc_undefs.insert(normalized.to_string());
                            }
                        }
                    }
                }
            }
        }
    }
    true
}

fn generate_main_shim_source(
    reqs: MainShimRequirements,
    is_msvc: bool,
    target_os: TargetOS,
    has_spl_init_args: bool,
    has_rt_set_args: bool,
) -> String {
    let mut decls = String::from("extern int spl_main(void);\n");
    let mut pre_calls = String::new();
    let mut post_calls = String::new();

    if reqs.needs_module_init {
        if is_msvc {
            decls.push_str("void __module_init_default(void) {}\n");
            decls.push_str("#if defined(_M_IX86)\n");
            decls.push_str("#pragma comment(linker, \"/alternatename:___module_init=___module_init_default\")\n");
            decls.push_str("#else\n");
            decls.push_str("#pragma comment(linker, \"/alternatename:__module_init=__module_init_default\")\n");
            decls.push_str("#endif\n");
            decls.push_str("extern void __module_init(void);\n");
            pre_calls.push_str("    __module_init();\n");
        } else if target_os == TargetOS::MacOS {
            decls.push_str("__attribute__((weak)) void __module_init(void) {}\n");
            pre_calls.push_str("    __module_init();\n");
        } else {
            decls.push_str("extern void __attribute__((weak)) __module_init(void);\n");
            pre_calls.push_str("    if (__module_init) __module_init();\n");
        }
    }

    let mut args_calls = String::new();
    if reqs.has_runtime && reqs.needs_args {
        if is_msvc {
            if has_spl_init_args {
                decls.push_str("extern void spl_init_args(int argc, char** argv);\n");
                args_calls.push_str("    spl_init_args(argc, argv);\n");
            } else {
                decls.push_str("extern void rt_set_args(int argc, char** argv);\n");
                args_calls.push_str("    rt_set_args(argc, argv);\n");
            }
        } else if target_os == TargetOS::MacOS {
            if has_spl_init_args {
                decls.push_str("extern void spl_init_args(int argc, char** argv);\n");
                args_calls.push_str("    spl_init_args(argc, argv);\n");
            } else if has_rt_set_args {
                decls.push_str("extern void rt_set_args(int argc, char** argv);\n");
                args_calls.push_str("    rt_set_args(argc, argv);\n");
            } else {
                decls.push_str("extern void __attribute__((weak_import)) spl_init_args(int argc, char** argv);\n");
                args_calls.push_str("    if (spl_init_args) spl_init_args(argc, argv);\n");
            }
        } else if has_spl_init_args {
            decls.push_str("extern void spl_init_args(int argc, char** argv);\n");
            args_calls.push_str("    spl_init_args(argc, argv);\n");
        } else if has_rt_set_args {
            decls.push_str("extern void rt_set_args(int argc, char** argv);\n");
            args_calls.push_str("    rt_set_args(argc, argv);\n");
        } else {
            decls.push_str("extern void __attribute__((weak)) spl_init_args(int argc, char** argv);\n");
            args_calls.push_str("    if (spl_init_args) spl_init_args(argc, argv);\n");
        }
    }

    let mut runtime_init_calls = String::new();
    if reqs.has_runtime && reqs.needs_runtime_init {
        if is_msvc {
            decls.push_str("void __simple_runtime_init_default(void) {}\n");
            decls.push_str("#if defined(_M_IX86)\n");
            decls.push_str("#pragma comment(linker, \"/alternatename:___simple_runtime_init=___simple_runtime_init_default\")\n");
            decls.push_str("#else\n");
            decls.push_str("#pragma comment(linker, \"/alternatename:__simple_runtime_init=__simple_runtime_init_default\")\n");
            decls.push_str("#endif\n");
            decls.push_str("extern void __simple_runtime_init(void);\n");
            runtime_init_calls.push_str("    __simple_runtime_init();\n");
        } else if target_os == TargetOS::MacOS {
            if has_spl_init_args {
                decls.push_str("extern void __simple_runtime_init(void);\n");
                runtime_init_calls.push_str("    __simple_runtime_init();\n");
            } else if !has_rt_set_args {
                decls.push_str("extern void __attribute__((weak_import)) __simple_runtime_init(void);\n");
                runtime_init_calls.push_str("    if (__simple_runtime_init) __simple_runtime_init();\n");
            }
        } else if !has_rt_set_args || has_spl_init_args {
            decls.push_str("extern void __attribute__((weak)) __simple_runtime_init(void);\n");
            runtime_init_calls.push_str("    if (__simple_runtime_init) __simple_runtime_init();\n");
        }
    }

    if reqs.has_runtime && reqs.needs_runtime_shutdown {
        if is_msvc {
            decls.push_str("void __simple_runtime_shutdown_default(void) {}\n");
            decls.push_str("#if defined(_M_IX86)\n");
            decls.push_str("#pragma comment(linker, \"/alternatename:___simple_runtime_shutdown=___simple_runtime_shutdown_default\")\n");
            decls.push_str("#else\n");
            decls.push_str("#pragma comment(linker, \"/alternatename:__simple_runtime_shutdown=__simple_runtime_shutdown_default\")\n");
            decls.push_str("#endif\n");
            decls.push_str("extern void __simple_runtime_shutdown(void);\n");
            post_calls.push_str("    __simple_runtime_shutdown();\n");
        } else if target_os == TargetOS::MacOS {
            if has_spl_init_args {
                decls.push_str("extern void __simple_runtime_shutdown(void);\n");
                post_calls.push_str("    __simple_runtime_shutdown();\n");
            } else if !has_rt_set_args {
                decls.push_str("extern void __attribute__((weak_import)) __simple_runtime_shutdown(void);\n");
                post_calls.push_str("    if (__simple_runtime_shutdown) __simple_runtime_shutdown();\n");
            }
        } else if !has_rt_set_args || has_spl_init_args {
            decls.push_str("extern void __attribute__((weak)) __simple_runtime_shutdown(void);\n");
            post_calls.push_str("    if (__simple_runtime_shutdown) __simple_runtime_shutdown();\n");
        }
    }

    let sig = if reqs.has_runtime && reqs.needs_args {
        "int main(int argc, char** argv) {\n"
    } else {
        "int main(void) {\n"
    };
    let mut out = decls;
    out.push_str(sig);
    out.push_str(&args_calls);
    out.push_str(&runtime_init_calls);
    out.push_str(&pre_calls);
    if post_calls.is_empty() {
        out.push_str("    return spl_main();\n");
    } else {
        out.push_str("    int r = spl_main();\n");
        out.push_str(&post_calls);
        out.push_str("    return r;\n");
    }
    out.push_str("}\n");
    out
}

impl NativeBinaryBuilder {
    fn main_shim_requirements(&self, obj_path: &Path) -> MainShimRequirements {
        let has_compiler_archive = self.options.libraries.iter().any(|l| l == "simple_compiler");
        let mut reloc_undefs = HashSet::new();
        let mut defines_module_init = false;
        let mut has_unparsed_extra = false;

        let parsed_main = obj_path.exists()
            && scan_object_reloc_requirements(
                obj_path,
                self.options.target.os,
                &mut reloc_undefs,
                &mut defines_module_init,
            );
        if !parsed_main {
            let has_undef = obj_path.exists() && self.object_has_undefined_symbols(obj_path);
            return MainShimRequirements {
                has_runtime: has_undef || has_compiler_archive,
                needs_args: has_undef || has_compiler_archive,
                needs_runtime_init: has_undef || has_compiler_archive,
                needs_runtime_shutdown: has_undef || has_compiler_archive,
                needs_module_init: true,
            };
        }

        if let Ok(extra) = std::env::var("SIMPLE_LINK_OBJECTS") {
            for raw in extra.split(':') {
                let p = raw.trim();
                if p.is_empty() {
                    continue;
                }
                let extra_path = Path::new(p);
                if !scan_object_reloc_requirements(
                    extra_path,
                    self.options.target.os,
                    &mut reloc_undefs,
                    &mut defines_module_init,
                ) {
                    has_unparsed_extra = true;
                }
            }
        }

        let conservative = has_compiler_archive || has_unparsed_extra;
        let has_runtime = conservative || !reloc_undefs.is_empty();
        let needs_args = conservative || reloc_undefs.iter().any(|sym| is_cli_args_symbol(sym));
        let needs_runtime_init = conservative || reloc_undefs.contains("__simple_runtime_init");
        let needs_runtime_shutdown = conservative || reloc_undefs.contains("__simple_runtime_shutdown");
        let needs_module_init =
            conservative || defines_module_init || reloc_undefs.contains("__module_init");

        MainShimRequirements {
            has_runtime,
            needs_args,
            needs_runtime_init,
            needs_runtime_shutdown,
            needs_module_init,
        }
    }

    pub(super) fn supports_runtime_free_start_shim(&self) -> bool {
        matches!(
            (self.options.target.os, self.options.target.arch),
            (TargetOS::Linux, TargetArch::X86_64)
        )
    }

    pub(super) fn build_runtime_free_start_shim(
        &self,
        temp_path: &Path,
        bootstrap_stubs: &mut Vec<PathBuf>,
    ) -> LinkerResult<()> {
        let cc = detect_c_compiler(&self.options.target);
        let stub_s = temp_path.join("_start_shim.S");
        let stub_o = temp_path.join("_start_shim.o");
        std::fs::write(
            &stub_s,
            r#"
.global _start
.type _start,@function
_start:
    call spl_main
    mov %eax, %edi
    mov $60, %eax
    syscall
"#,
        )
        .map_err(|e| LinkerError::LinkFailed(format!("failed to write runtime-free start shim: {}", e)))?;
        let status = std::process::Command::new(&cc)
            .args(compile_c_args(&cc, &stub_o, &stub_s))
            .status()
            .map_err(|e| LinkerError::LinkFailed(format!("failed to compile runtime-free start shim: {}", e)))?;
        if status.success() {
            bootstrap_stubs.push(stub_o);
        } else {
            eprintln!(
                "warning: failed to build runtime-free start shim with {} (status {})",
                cc, status
            );
        }
        Ok(())
    }

    /// Build the main shim (C `main()` → `spl_main()`) and add to stubs list.
    pub(super) fn build_main_shim(&self, temp_path: &Path, bootstrap_stubs: &mut Vec<PathBuf>) -> LinkerResult<()> {
        let cc = detect_c_compiler(&self.options.target);
        let stub_c = temp_path.join("_main_shim.c");
        let stub_o = temp_path.join("_main_shim.o");
        let obj_path = temp_path.join("main.o");
        let reqs = self.main_shim_requirements(&obj_path);
        let defined_syms = if self.options.capsule.is_none() && reqs.has_runtime && reqs.needs_args {
            self.real_runtime_defined_symbols()
        } else {
            None
        };
        let has_spl_init_args = self.options.capsule.is_some() || defined_syms
            .as_ref()
            .is_some_and(|syms| syms.contains("spl_init_args"));
        let has_rt_set_args = self.options.capsule.is_some() || defined_syms
            .as_ref()
            .is_some_and(|syms| syms.contains("rt_set_args"));

        let shim_source = generate_main_shim_source(
            reqs,
            is_msvc_compiler(&cc),
            self.options.target.os,
            has_spl_init_args,
            has_rt_set_args,
        );

        std::fs::write(&stub_c, &shim_source)
            .map_err(|e| LinkerError::LinkFailed(format!("failed to write main shim: {}", e)))?;
        let status = std::process::Command::new(&cc)
            .args(compile_c_args(&cc, &stub_o, &stub_c))
            .status()
            .map_err(|e| LinkerError::LinkFailed(format!("failed to compile main shim: {}", e)))?;
        if status.success() {
            bootstrap_stubs.push(stub_o);
        } else {
            eprintln!("warning: failed to build main shim with {} (status {})", cc, status);
        }
        Ok(())
    }

    /// Real symbols defined by the target's runtime static library (libsimple_runtime.a /
    /// libsimple_compiler.a), inspected directly via `object::read::archive::ArchiveFile`
    /// with `detect_nm_command` as fallback. `None` means no inspectable runtime archive
    /// could be located or read; callers fail closed when unallowlisted `rt_*` symbols
    /// require verification.
    fn real_runtime_defined_symbols(&self) -> Option<HashSet<String>> {
        let runtime_dir = self
            .options
            .library_paths
            .iter()
            .find(|dir| {
                let rt = dir.join(NativeBinaryOptions::static_lib_name(
                    "simple_runtime",
                    &self.options.target,
                ));
                rt.exists()
            })
            .cloned()
            .or_else(|| NativeBinaryOptions::find_runtime_library_path_for_target(&self.options.target))?;
        let candidates = [
            runtime_dir.join(NativeBinaryOptions::static_lib_name(
                "simple_runtime",
                &self.options.target,
            )),
            runtime_dir.join(NativeBinaryOptions::static_lib_name(
                "simple_compiler",
                &self.options.target,
            )),
        ];
        let mut set = HashSet::new();
        let mut found_any = false;
        let (nm_cmd, _) = detect_nm_command(&self.options.target);
        for lib in candidates.iter().filter(|p| p.exists()) {
            let mut parsed_in_proc = false;
            if let Ok(bytes) = std::fs::read(lib) {
                if let Ok(archive) = object::read::archive::ArchiveFile::parse(bytes.as_slice()) {
                    for member in archive.members().flatten() {
                        if let Ok(data) = member.data(bytes.as_slice()) {
                            if let Ok(obj) = object::File::parse(data) {
                                parsed_in_proc = true;
                                for sym in obj.symbols() {
                                    if sym.is_definition() {
                                        if let Ok(name) = sym.name() {
                                            if !name.is_empty() {
                                                set.insert(name.trim_start_matches('_').to_string());
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if parsed_in_proc {
                found_any = true;
                continue;
            }
            let out = std::process::Command::new(&nm_cmd)
                .arg("--defined-only")
                .arg("-g")
                .arg(lib)
                .output();
            let Ok(out) = out else { continue };
            if !out.status.success() {
                continue;
            }
            found_any = true;
            for line in String::from_utf8_lossy(&out.stdout).lines() {
                if let Some(sym) = line.split_whitespace().last() {
                    set.insert(sym.trim_start_matches('_').to_string());
                }
            }
        }
        (found_any && !set.is_empty()).then_some(set)
    }

    /// True only when explicitly building a bootstrap compiler stage
    /// (`SIMPLE_BOOTSTRAP=1` or linking `libsimple_compiler`). Hosted user
    /// builds (including FreeBSD, where `builder.rs` still runs pass-1/pass-2
    /// linkers) return `false` and refuse all fabricated function stubs.
    fn is_explicit_bootstrap_build(&self) -> bool {
        std::env::var("SIMPLE_BOOTSTRAP").as_deref() == Ok("1")
            || self.options.libraries.iter().any(|lib| lib == "simple_compiler")
    }

    fn is_freestanding_target(&self) -> bool {
        matches!(
            self.options.target.os,
            TargetOS::Any | TargetOS::None | TargetOS::SimpleOS
        )
    }

    /// Extract undefined symbol names from an object or intermediate binary in-process
    /// via `object::File::parse`, falling back to `nm -u` only for formats `object`
    /// cannot parse and failing closed if neither succeeds.
    fn extract_undefined_symbols(&self, path: &Path) -> LinkerResult<std::collections::BTreeSet<String>> {
        let bytes = std::fs::read(path).map_err(|e| {
            LinkerError::LinkFailed(format!(
                "native-build: failed to read object {} while checking undefined externs: {}",
                path.display(),
                e
            ))
        })?;
        if let Ok(obj) = object::File::parse(bytes.as_slice()) {
            let mut symbols = std::collections::BTreeSet::new();
            for sym in obj.symbols() {
                if sym.is_undefined() {
                    if let Ok(name) = sym.name() {
                        let normalized = normalize_object_symbol(name, self.options.target.os);
                        if normalized.len() >= 2 {
                            symbols.insert(normalized.to_string());
                        }
                    }
                }
            }
            return Ok(symbols);
        }

        let (nm_cmd, nm_args) = detect_nm_command(&self.options.target);
        let nm_out = std::process::Command::new(&nm_cmd)
            .args(&nm_args)
            .arg(path)
            .output()
            .map_err(|e| {
                LinkerError::LinkFailed(format!(
                    "native-build: cannot inspect undefined externs in {} (object parser failed and {} failed: {})",
                    path.display(),
                    nm_cmd,
                    e
                ))
            })?;
        if !nm_out.status.success() {
            return Err(LinkerError::LinkFailed(format!(
                "native-build: {} exited with {} while inspecting undefined externs in {}",
                nm_cmd,
                nm_out.status,
                path.display()
            )));
        }
        let mut symbols = std::collections::BTreeSet::new();
        for line in String::from_utf8_lossy(&nm_out.stdout).lines() {
            if let Some(sym) = line.split_whitespace().last() {
                let normalized = normalize_object_symbol(sym, self.options.target.os);
                if normalized.len() >= 2 {
                    symbols.insert(normalized.to_string());
                }
            }
        }
        Ok(symbols)
    }

    /// Parse `nm --defined-only -S <path>` into `(symbol, type, has_size)` triples.
    ///
    /// `nm -S` prints `addr size type name` for a sized symbol and `addr type name` for a
    /// symbol with no size, so field count is what distinguishes the two.
    fn nm_defined_with_sizes(&self, path: &Path) -> Option<Vec<(String, char, bool)>> {
        let (nm_cmd, _) = detect_nm_command(&self.options.target);
        let out = std::process::Command::new(&nm_cmd)
            .arg("--defined-only")
            .arg("-S")
            .arg(path)
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        let mut result = Vec::new();
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let (ty, name, has_size) = match parts.as_slice() {
                [_addr, _size, ty, name] => (*ty, *name, true),
                [_addr, ty, name] => (*ty, *name, false),
                _ => continue,
            };
            let Some(ty_char) = ty.chars().next().filter(|_| ty.len() == 1) else {
                continue;
            };
            result.push((name.to_string(), ty_char, has_size));
        }
        Some(result)
    }

    /// Guard (2026-08-01): reject FABRICATED extern definitions in the object we are about
    /// to link — the native-lane member of the "unregistered extern silently returns 0"
    /// family.
    ///
    /// Root cause, measured not assumed: when an `@extern fn foo(...)` has no implementation
    /// anywhere, codegen does NOT leave `foo` undefined. It emits a WEAK, ZERO-SIZE
    /// definition of `foo` into the object. Because the symbol is thereby *defined*, it
    /// never appears in `nm -u`, so `check_no_fake_rt_stubs` below — which reads `nm -u`
    /// output — is structurally unable to see it. That is why a missing `rt_*` extern also
    /// slipped through despite the #97 guard, and why narrowing/widening the `rt_` prefix
    /// filter alone fixes nothing.
    ///
    /// The compiler-generated main object gives real Cranelift Preemptible
    /// functions nonzero sizes. This convention need not hold for arbitrary
    /// assembler inputs, so the check is scoped to that object.
    ///
    /// Freestanding targets are deliberately skipped. Baremetal/SimpleOS intrinsics (the
    /// `@extern("bare", ...)` family) are legitimately absent at compile time and are
    /// resolved by the boot layer; those links go through
    /// `pipeline/native_project/stubs.rs`, which has its own per-entry fabricated-stub
    /// ratchet. There is intentionally NO env hatch and NO allowlist on this path.
    pub(super) fn check_no_fabricated_extern_definitions(&self, obj_path: &Path) -> LinkerResult<()> {
        // Freestanding/baremetal: covered by the native_project fabricated-stub ratchet.
        if matches!(
            self.options.target.os,
            TargetOS::Any | TargetOS::None | TargetOS::SimpleOS
        ) {
            return Ok(());
        }
        // GNU nm omits a zero size while llvm-nm prints it explicitly.
        // Read ELF symbol metadata from the same bytes written to main.o.
        let fabricated: Vec<String> = if self.object_code.starts_with(b"\x7fELF") {
            let object = object::File::parse(self.object_code.as_slice())
                .map_err(|e| LinkerError::LinkFailed(format!("cannot inspect ELF extern definitions: {e}")))?;
            object
                .symbols()
                .filter(|sym| {
                    // Section-backed STT_NOTYPE labels also appear as W in nm,
                    // although object does not classify them as definitions.
                    matches!(sym.section(), object::SymbolSection::Section(_) | object::SymbolSection::Absolute)
                        && sym.is_weak()
                        && sym.size() == 0
                        && matches!(sym.kind(), object::SymbolKind::Text | object::SymbolKind::Unknown)
                })
                .map(|sym| String::from_utf8_lossy(sym.name_bytes().unwrap_or(b"<unnamed>")).into_owned())
                .collect()
        } else {
            // Non-ELF formats may lack symbol sizes. Retain the existing
            // platform-specific inspector for these targets.
            if is_msvc_compiler(&detect_c_compiler(&self.options.target)) {
                return Ok(());
            }
            let Some(defined) = self.nm_defined_with_sizes(obj_path) else {
                return Ok(());
            };
            defined
                .into_iter()
                .filter(|(_, ty, has_size)| *ty == 'W' && !*has_size)
                .map(|(name, _, _)| name)
                .collect()
        };
        if fabricated.is_empty() {
            return Ok(());
        }
        Err(LinkerError::LinkFailed(format!(
            "native-build: {count} extern declaration(s) have NO implementation and were emitted \
             as weak, empty (zero-size) definitions in {obj}: [{names}]. Linking would succeed and \
             every call to them would silently return garbage instead of failing. Implement the \
             symbol, correct the `@extern` name, or link the library that provides it.",
            count = fabricated.len(),
            obj = obj_path.display(),
            names = fabricated.join(", "),
        )))
    }

    /// Guard for task #97: reject undeclared/missing `rt_*` externs instead of letting the
    /// bootstrap auto-stub generator silently fabricate a zero-returning definition for them.
    /// A fake stub for a genuine ABI symbol is indistinguishable from a real one at link time —
    /// it links clean and only crashes (or misbehaves) the first time it's actually called,
    /// which is exactly the failure mode that burned rt_get_host_target_code and rt_value_print
    /// (#93). Compiler-internal bootstrap placeholders stay allowed via the `RT_KEEP` allowlist.
    fn check_no_fake_rt_stubs(&self, symbols: &std::collections::BTreeSet<String>) -> LinkerResult<()> {
        let allow_rt_keep = self.is_explicit_bootstrap_build() || self.is_freestanding_target();
        let rt_candidates: Vec<&str> = symbols
            .iter()
            .map(|s| s.as_str())
            .filter(|s| s.starts_with("rt_") && (!allow_rt_keep || !RT_KEEP.contains(s)))
            .collect();
        if rt_candidates.is_empty() {
            return Ok(());
        }
        let allow_env_bypass = allow_rt_keep
            && std::env::var(ALLOW_UNRESOLVED_RT_ENV).as_deref() == Ok("1")
            && !rt_candidates.iter().any(|s| is_status_zero_refused_rt_symbol(s));
        let Some(real) = self.real_runtime_defined_symbols() else {
            let names = rt_candidates.join(", ");
            if allow_env_bypass {
                eprintln!(
                    "WARNING (task #97): runtime library could not be inspected while verifying \
                     rt_* symbol(s) [{names}] ({env}=1 set in bootstrap mode — proceeding anyway).",
                    names = names,
                    env = ALLOW_UNRESOLVED_RT_ENV,
                );
                return Ok(());
            }
            return Err(LinkerError::LinkFailed(format!(
                "native-build: cannot inspect runtime library to verify rt_* extern(s) [{names}]; \
                 refusing to fabricate zero-returning stubs when runtime symbol definitions are \
                 unavailable (TODO #1428 / #77). Ensure libsimple_runtime is built and discoverable \
                 via SIMPLE_RUNTIME_PATH.",
                names = names,
            )));
        };
        let suspicious: Vec<&str> = rt_candidates
            .into_iter()
            .filter(|s| !real.contains(*s))
            .collect();
        if suspicious.is_empty() {
            return Ok(());
        }
        let names = suspicious.join(", ");
        if allow_env_bypass {
            eprintln!(
                "WARNING (task #97): rt_* symbol(s) [{names}] are not defined by the runtime \
                 library and would be satisfied by an auto-generated zero-returning stub \
                 ({env}=1 set in bootstrap mode — proceeding anyway). Calls to these will silently \
                 return 0 and may crash or misbehave.",
                names = names,
                env = ALLOW_UNRESOLVED_RT_ENV,
            );
            return Ok(());
        }
        Err(LinkerError::LinkFailed(format!(
            "native-build: undeclared/missing rt_* extern(s) [{names}] are not defined by the \
             runtime library; refusing to fabricate a zero-returning stub on hosted build \
             (task #97 / #77). Fix the extern name/declaration or implement it in the runtime.",
            names = names,
        )))
    }

    /// Build pass-1 bootstrap stubs: common missing-symbol stub + auto-generated stubs from obj.
    pub(super) fn build_pass1_stubs(
        &self,
        temp_path: &Path,
        obj_path: &Path,
        ret_insn: &str,
        bootstrap_stubs: &mut Vec<PathBuf>,
    ) -> LinkerResult<()> {
        let cc = detect_c_compiler(&self.options.target);
        let use_strong = matches!(self.options.target.os, TargetOS::Windows | TargetOS::FreeBSD);
        let allow_bootstrap_placeholders =
            self.is_explicit_bootstrap_build() || self.is_freestanding_target();

        // 2) common missing-symbol stub (explicit bootstrap / freestanding only;
        //    hosted user builds must never receive fake rt_file_*/rt_crc32_text bodies)
        if allow_bootstrap_placeholders {
            self.build_missing_sym_stub(temp_path, &cc, use_strong, ret_insn, bootstrap_stubs)?;
        }

        // 3) verify rt_* symbols fail-closed and emit only permitted stubs
        self.build_auto_stubs_from_obj(
            temp_path,
            obj_path,
            &cc,
            use_strong,
            ret_insn,
            bootstrap_stubs,
            "_bootstrap_auto.c",
            "_bootstrap_auto.o",
        )?;

        Ok(())
    }

    fn build_missing_sym_stub(
        &self,
        temp_path: &Path,
        cc: &str,
        use_strong: bool,
        ret_insn: &str,
        bootstrap_stubs: &mut Vec<PathBuf>,
    ) -> LinkerResult<()> {
        let miss_c = temp_path.join("_bootstrap_missing.c");
        let miss_o = temp_path.join("_bootstrap_missing.o");
        let weak_attr = if use_strong { "" } else { "__attribute__((weak)) " };
        let weak_vis = if use_strong {
            ""
        } else {
            "__attribute__((weak, visibility(\"default\"))) "
        };
        let asm_section = if matches!(self.options.target.os, TargetOS::FreeBSD) {
            format!(
                "__asm__(\".globl SCOPE_LEVELS.contains_key\\nSCOPE_LEVELS.contains_key:\\n  {ret_insn}\\n\");\n",
                ret_insn = ret_insn
            )
        } else if use_strong {
            String::new()
        } else {
            format!(
                "#ifdef __APPLE__\n__asm__(\".weak_definition _SCOPE_LEVELS.contains_key\\n_SCOPE_LEVELS.contains_key:\\n  {ret_insn}\\n\");\n#else\n__asm__(\".weak SCOPE_LEVELS.contains_key\\nSCOPE_LEVELS.contains_key:\\n  {ret_insn}\\n\");\n#endif\n",
                ret_insn = ret_insn
            )
        };
        std::fs::write(
            &miss_c,
            format!(
                r#"
#include <stdint.h>
#include <stdbool.h>
{w}int64_t get_global_GLOBAL_LOG_LEVEL(void) {{ return 0; }}
{w}void set_global_GLOBAL_LOG_LEVEL(int64_t v) {{ (void)v; }}
{w}bool rt_file_rename(const char* a, const char* b) {{ (void)a; (void)b; return true; }}
{w}int64_t rt_crc32_text(const char* a, int64_t n) {{ (void)a; (void)n; return 0; }}
{w}bool rt_file_sync(const char* a, int64_t n) {{ (void)a; (void)n; return true; }}
{w}bool rt_dir_sync(const char* a, int64_t n) {{ (void)a; (void)n; return true; }}
{w}bool rt_file_create_excl(const char* a, int64_t an, const char* b, int64_t bn) {{ (void)a; (void)an; (void)b; (void)bn; return true; }}
{w}void rt_fault_set_stack_overflow_detection(int64_t v) {{ (void)v; }}
{w}void rt_fault_set_timeout(int64_t v) {{ (void)v; }}
{w}void rt_fault_set_execution_limit(int64_t v) {{ (void)v; }}
{w}void rt_debug_set_active(int64_t v) {{ (void)v; }}
{w}void rt_debug_enable(void) {{}}
{w}void rt_debug_disable(void) {{}}
#if defined(_WIN32)
#include <windows.h>
static inline int64_t _rt_now_nanos(void) {{
    LARGE_INTEGER freq, count;
    if (!QueryPerformanceFrequency(&freq) || !QueryPerformanceCounter(&count)) return 0;
    return (int64_t)((double)count.QuadPart / (double)freq.QuadPart * 1000000000.0);
}}
static inline int64_t _rt_wall_nanos(void) {{
    FILETIME ft; ULARGE_INTEGER u;
    GetSystemTimeAsFileTime(&ft);
    u.LowPart = ft.dwLowDateTime; u.HighPart = ft.dwHighDateTime;
    /* FILETIME is 100ns ticks since 1601-01-01; 11644473600s to Unix epoch. */
    return (int64_t)(u.QuadPart - 116444736000000000ULL) * 100LL;
}}
#else
#include <time.h>
static inline int64_t _rt_now_nanos(void) {{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}}
static inline int64_t _rt_wall_nanos(void) {{
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return 0;
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}}
#endif
/* Epoch contract, pinned by test/01_unit/runtime/time_epoch_convergence_spec.spl:
 * rt_time_now_nanos/micros are MONOTONIC (durations), rt_time_now_unix_micros
 * is WALL-CLOCK (absolute). Until 2026-08-10 all three read CLOCK_REALTIME
 * here, so the two monotonic names were wall-clock in this lane only. */
{w}int64_t rt_time_now_nanos(void) {{ return _rt_now_nanos(); }}
{w}int64_t rt_time_now_micros(void) {{ return _rt_now_nanos() / 1000; }}
{w}int64_t rt_time_now_unix_micros(void) {{ return _rt_wall_nanos() / 1000; }}
{w}char* rt_hostname(void) {{ return (char*)""; }}
{wv}void* get_global_SCOPE_LEVELS(void) {{ return 0; }}
{wv}int64_t count_by_severity(void) {{ return 0; }}
{asm}
"#,
                w = weak_attr,
                wv = weak_vis,
                asm = asm_section
            ),
        )
        .map_err(|e| LinkerError::LinkFailed(format!("failed to write missing-symbol stub: {}", e)))?;
        let status = std::process::Command::new(cc)
            .args(compile_c_args(cc, &miss_o, &miss_c))
            .status()
            .map_err(|e| LinkerError::LinkFailed(format!("failed to compile missing-symbol stub: {}", e)))?;
        if status.success() {
            bootstrap_stubs.push(miss_o);
        } else {
            eprintln!(
                "warning: failed to build bootstrap missing-symbol stub with {} (status {})",
                cc, status
            );
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)] // reason: stub generation requires all linker context
    fn build_auto_stubs_from_obj(
        &self,
        temp_path: &Path,
        obj_path: &Path,
        cc: &str,
        use_strong: bool,
        ret_insn: &str,
        bootstrap_stubs: &mut Vec<PathBuf>,
        c_name: &str,
        o_name: &str,
    ) -> LinkerResult<()> {
        let symbols = self.extract_undefined_symbols(obj_path)?;
        if symbols.is_empty() {
            return Ok(());
        }
        self.check_no_fake_rt_stubs(&symbols)?;

        let allow_bootstrap_placeholders =
            self.is_explicit_bootstrap_build() || self.is_freestanding_target();
        let code = gen_stub_code_for_mode(
            &symbols,
            use_strong,
            self.options.target.os,
            ret_insn,
            allow_bootstrap_placeholders,
        );
        let auto_c = temp_path.join(c_name);
        let auto_o = temp_path.join(o_name);
        std::fs::write(&auto_c, code)
            .map_err(|e| LinkerError::LinkFailed(format!("failed to write auto stub: {}", e)))?;
        let status = std::process::Command::new(cc)
            .args(compile_c_args(cc, &auto_o, &auto_c))
            .status()
            .map_err(|e| LinkerError::LinkFailed(format!("failed to compile auto stub: {}", e)))?;
        if status.success() {
            bootstrap_stubs.push(auto_o);
        } else {
            eprintln!("warning: failed to build auto stub with {} (status {})", cc, status);
        }
        Ok(())
    }

    /// Build pass-2 stubs from first-pass binary undefined symbols.
    pub(super) fn build_pass2_stubs(
        &self,
        temp_path: &Path,
        first_out: &Path,
        ret_insn: &str,
        bootstrap_stubs: &mut Vec<PathBuf>,
    ) -> LinkerResult<()> {
        let symbols = self.extract_undefined_symbols(first_out)?;
        if symbols.is_empty() {
            return Ok(());
        }
        self.check_no_fake_rt_stubs(&symbols)?;

        let use_strong = matches!(self.options.target.os, TargetOS::Windows | TargetOS::FreeBSD);
        let allow_bootstrap_placeholders =
            self.is_explicit_bootstrap_build() || self.is_freestanding_target();
        let code = gen_stub_code_for_mode(
            &symbols,
            use_strong,
            self.options.target.os,
            ret_insn,
            allow_bootstrap_placeholders,
        );
        let auto_c = temp_path.join("_bootstrap_auto2.c");
        let auto_o = temp_path.join("_bootstrap_auto2.o");
        std::fs::write(&auto_c, code)
            .map_err(|e| LinkerError::LinkFailed(format!("failed to write auto stub: {}", e)))?;
        let cc2 = detect_c_compiler(&self.options.target);
        let status = std::process::Command::new(&cc2)
            .args(compile_c_args(&cc2, &auto_o, &auto_c))
            .status()
            .map_err(|e| LinkerError::LinkFailed(format!("failed to compile auto stub: {}", e)))?;
        if status.success() {
            bootstrap_stubs.push(auto_o);
        } else {
            eprintln!(
                "warning: failed to build auto stub (second pass) with {} (status {})",
                cc2, status
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elf_untyped_weak_label_has_no_implementation() {
        use object::write::{Object as Writer, StandardSection, Symbol, SymbolSection};
        use object::{Architecture, BinaryFormat, Endianness, SymbolFlags, SymbolKind, SymbolScope};
        use simple_common::target::Target;

        let mut obj = Writer::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
        let text = obj.section_id(StandardSection::Text);
        obj.add_symbol(Symbol {
            name: b"weak_label".to_vec(),
            value: 0,
            size: 0,
            kind: SymbolKind::Unknown,
            scope: SymbolScope::Linkage,
            weak: true,
            section: SymbolSection::Section(text),
            flags: SymbolFlags::Elf {
                st_info: (object::elf::STB_WEAK << 4) | object::elf::STT_NOTYPE,
                st_other: 0,
            },
        });
        let builder = NativeBinaryBuilder::new(obj.write().unwrap())
            .target(Target::new(TargetArch::X86_64, TargetOS::Linux));
        let error = builder.check_no_fabricated_extern_definitions(Path::new("label.o")).unwrap_err();
        assert!(error.to_string().contains("[weak_label]"));
    }

    #[test]
    fn elf_weak_extern_uses_object_size_without_nm() {
        use object::write::{Object as Writer, StandardSection, Symbol, SymbolSection};
        use object::{Architecture, BinaryFormat, Endianness, SymbolFlags, SymbolKind, SymbolScope};
        use simple_common::target::Target;

        for empty in [true, false] {
            let mut obj = Writer::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
            let text = obj.section_id(StandardSection::Text);
            obj.append_section_data(text, &[0xc3], 1);
            let section = SymbolSection::Section(text);
            for (name, size, kind, location) in [
                ("probe", if empty { 0 } else { 1 }, SymbolKind::Text, section),
                ("weak_import", 0, SymbolKind::Text, SymbolSection::Undefined),
                ("weak_data", 0, SymbolKind::Data, section),
            ] {
                obj.add_symbol(Symbol {
                    name: name.as_bytes().to_vec(),
                    value: 0,
                    size,
                    kind,
                    scope: SymbolScope::Linkage,
                    weak: true,
                    section: location,
                    flags: SymbolFlags::None,
                });
            }
            let builder = NativeBinaryBuilder::new(obj.write().unwrap())
                .target(Target::new(TargetArch::X86_64, TargetOS::Linux));
            let result = builder.check_no_fabricated_extern_definitions(Path::new("object-not-on-disk.o"));
            if empty {
                assert!(result.unwrap_err().to_string().contains("[probe]"));
            } else {
                result.unwrap();
            }
        }
    }

    #[test]
    fn exit_and_pure_stdout_skip_spl_init_args_and_runtime_lifecycle() {
        let exit_reqs = MainShimRequirements {
            has_runtime: false,
            needs_args: false,
            needs_runtime_init: false,
            needs_runtime_shutdown: false,
            needs_module_init: false,
        };
        let exit_shim = generate_main_shim_source(exit_reqs, false, TargetOS::Linux, true, false);
        assert!(exit_shim.contains("int main(void)"));
        assert!(!exit_shim.contains("spl_init_args"));
        assert!(!exit_shim.contains("__simple_runtime_init"));
        assert!(!exit_shim.contains("__simple_runtime_shutdown"));
        assert!(!exit_shim.contains("__module_init"));

        let hello_reqs = MainShimRequirements {
            has_runtime: true,
            needs_args: false,
            needs_runtime_init: false,
            needs_runtime_shutdown: false,
            needs_module_init: false,
        };
        let hello_shim = generate_main_shim_source(hello_reqs, false, TargetOS::Linux, true, false);
        assert!(hello_shim.contains("int main(void)"));
        assert!(!hello_shim.contains("spl_init_args"));
        assert!(!hello_shim.contains("__simple_runtime_init"));
        assert!(!hello_shim.contains("__simple_runtime_shutdown"));
    }

    #[test]
    fn cli_args_consumer_wires_spl_init_args_and_optional_lifecycle() {
        let args_reqs = MainShimRequirements {
            has_runtime: true,
            needs_args: true,
            needs_runtime_init: false,
            needs_runtime_shutdown: false,
            needs_module_init: false,
        };
        let args_shim = generate_main_shim_source(args_reqs, false, TargetOS::Linux, true, false);
        assert!(args_shim.contains("int main(int argc, char** argv)"));
        assert!(args_shim.contains("spl_init_args(argc, argv);"));
        assert!(!args_shim.contains("__simple_runtime_init"));
        assert!(!args_shim.contains("__simple_runtime_shutdown"));

        let full_reqs = MainShimRequirements {
            has_runtime: true,
            needs_args: true,
            needs_runtime_init: true,
            needs_runtime_shutdown: true,
            needs_module_init: true,
        };
        let full_shim = generate_main_shim_source(full_reqs, false, TargetOS::Linux, true, false);
        assert!(full_shim.contains("spl_init_args(argc, argv);"));
        assert!(full_shim.contains("if (__simple_runtime_init) __simple_runtime_init();"));
        assert!(full_shim.contains("if (__module_init) __module_init();"));
        assert!(full_shim.contains("if (__simple_runtime_shutdown) __simple_runtime_shutdown();"));
    }

    #[test]
    fn cli_args_symbol_classifier_covers_all_runtime_entry_points() {
        for sym in [
            "spl_init_args",
            "spl_arg_count",
            "spl_get_arg",
            "rt_get_args",
            "rt_get_argc",
            "sys_get_args",
            "rt_cli_get_args",
            "rt_cli_arg_count",
            "rt_cli_arg_at",
            "rt_set_args",
        ] {
            assert!(is_cli_args_symbol(sym), "{sym} should require argv wiring");
        }
        for sym in ["rt_println_value", "rt_string_new_literal", "rt_file_read_text_rv"] {
            assert!(!is_cli_args_symbol(sym), "{sym} should not require argv wiring");
        }
    }

    #[test]
    fn gen_stub_code_refuses_unallowlisted_non_rt_weak_zero_stubs() {
        let mut syms = std::collections::BTreeSet::new();
        syms.insert("_totally_bogus_non_rt_extern_xyz".to_string());
        syms.insert("rt_bogus_unregistered_xyz".to_string());
        syms.insert("rt_hostname".to_string()); // in RT_KEEP
        syms.insert("GLOBAL_TEST_SLOT".to_string());
        let code = gen_stub_code(&syms, false, TargetOS::Linux, "ret");
        assert!(
            !code.contains("_totally_bogus_non_rt_extern_xyz"),
            "unregistered non-rt_ extern must not receive a weak return-0 stub: {code}"
        );
        assert!(
            !code.contains("rt_bogus_unregistered_xyz"),
            "unregistered rt_ extern must not receive a weak return-0 stub: {code}"
        );
        assert!(code.contains("rt_hostname"), "RT_KEEP placeholder remains stubbable");
        assert!(code.contains("GLOBAL_TEST_SLOT"), "GLOBAL_* slot remains stubbable");
    }

    #[test]
    fn check_no_fake_rt_stubs_fails_closed_when_runtime_uninspectable() {
        use simple_common::target::Target;

        let empty_dir = tempfile::tempdir().unwrap();
        // Write a corrupt/non-archive file so even if selected it yields no symbols,
        // and target a synthetic triple with no prebuilt runtime in search paths.
        std::fs::write(empty_dir.path().join("libsimple_runtime.a"), b"not-an-archive").unwrap();
        let mut opts = NativeBinaryOptions::default().target(Target::new(TargetArch::Riscv64, TargetOS::Linux));
        opts.library_paths = vec![empty_dir.path().to_path_buf()];
        let builder = NativeBinaryBuilder::new(Vec::new()).options(opts);
        assert!(builder.real_runtime_defined_symbols().is_none());

        let mut syms = std::collections::BTreeSet::new();
        syms.insert("rt_bogus_unbacked_probe_1428".to_string());
        let err = builder
            .check_no_fake_rt_stubs(&syms)
            .expect_err("must fail closed when runtime cannot be inspected");
        assert!(
            err.to_string().contains("rt_bogus_unbacked_probe_1428"),
            "error should name the unverified rt_* symbol: {err}"
        );
    }

    #[test]
    fn hosted_non_bootstrap_mode_refuses_extra_keep_and_rt_keep_function_stubs() {
        let mut syms = std::collections::BTreeSet::new();
        for name in [
            "new",
            "create",
            "parse",
            "sffi_regex_find",
            "native_tcp_connect",
            "rt_hostname",
            "rt_io_file_write",
            "user_unregistered_extern_c3a",
            "my_GLOBAL_fn",
            "foo.SCOPE_bar",
            "SCOPE_LEVELS.contains_key",
            "GLOBAL_MODULE_SLOT",
        ] {
            syms.insert(name.to_string());
        }

        for (os, use_strong) in [(TargetOS::Linux, false), (TargetOS::FreeBSD, true)] {
            let code = gen_stub_code_for_mode(&syms, use_strong, os, "ret", false);
            for refused in [
                "new(",
                "create(",
                "parse(",
                "sffi_regex_find",
                "native_tcp_connect",
                "rt_hostname",
                "rt_io_file_write",
                "user_unregistered_extern_c3a",
                "my_GLOBAL_fn",
                "foo.SCOPE_bar",
                "SCOPE_LEVELS.contains_key",
                "__asm__",
            ] {
                assert!(
                    !code.contains(refused),
                    "hosted non-bootstrap stub code for {os:?} must refuse {refused}: {code}"
                );
            }
            assert!(
                code.contains("GLOBAL_MODULE_SLOT"),
                "compiler-emitted GLOBAL_* data slot remains permitted: {code}"
            );
        }
    }

    #[test]
    fn hosted_check_no_fake_rt_stubs_verifies_rt_keep_and_empty_archive_fails_closed() {
        use object::write::{Object as Writer, Symbol, SymbolSection};
        use object::{Architecture, BinaryFormat, Endianness, SymbolFlags, SymbolKind, SymbolScope};
        use simple_common::target::Target;

        let empty_archive_dir = tempfile::tempdir().unwrap();
        // Valid empty GNU ar archive header (`!<arch>\n`) with zero defined symbols.
        std::fs::write(empty_archive_dir.path().join("libsimple_runtime.a"), b"!<arch>\n").unwrap();
        let mut opts = NativeBinaryOptions::default().target(Target::new(TargetArch::Riscv64, TargetOS::FreeBSD));
        opts.library_paths = vec![empty_archive_dir.path().to_path_buf()];
        let builder = NativeBinaryBuilder::new(Vec::new()).options(opts);
        assert!(
            builder.real_runtime_defined_symbols().is_none(),
            "zero-symbol runtime archive must not be accepted as a valid runtime symbol set"
        );

        // Even an RT_KEEP symbol (`rt_hostname`) must fail closed on hosted non-bootstrap builds
        // when the runtime archive cannot verify it.
        let mut syms = std::collections::BTreeSet::new();
        syms.insert("rt_hostname".to_string());
        let err = builder
            .check_no_fake_rt_stubs(&syms)
            .expect_err("hosted non-bootstrap build must verify RT_KEEP against real runtime");
        assert!(err.to_string().contains("rt_hostname"), "unexpected error: {err}");

        // Also verify in-process undefined-symbol extraction on ELF objects without invoking nm.
        let mut obj = Writer::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
        obj.add_symbol(Symbol {
            name: b"rt_missing_c3a_probe".to_vec(),
            value: 0,
            size: 0,
            kind: SymbolKind::Text,
            scope: SymbolScope::Dynamic,
            weak: false,
            section: SymbolSection::Undefined,
            flags: SymbolFlags::None,
        });
        let obj_path = empty_archive_dir.path().join("undef_probe.o");
        std::fs::write(&obj_path, obj.write().unwrap()).unwrap();
        let extracted = builder.extract_undefined_symbols(&obj_path).unwrap();
        assert!(extracted.contains("rt_missing_c3a_probe"));
    }
}
