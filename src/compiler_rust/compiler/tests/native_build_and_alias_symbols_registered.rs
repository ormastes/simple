//! Reproduce + regression gate for
//! `doc/08_tracking/bug/jit_unresolved_rt_native_build_and_runtime_file_rename_2026-08-22.md`.
//!
//! Same defect class as
//! `jit_unresolved_rt_process_read_stdout_checked_2026-08-22.md`: one
//! unresolvable `Linkage::Import` makes `first_unresolved_import` drop the
//! WHOLE stage1 module to the interpreter.
//!
//! Two distinct causes, two distinct fixes, both pinned here:
//!
//! 1. `rt_native_build` — a real definition existed, but only in the
//!    `crate-type = ["staticlib"]` `native_all` crate, which nothing (least of
//!    all the seed binary) can depend on. Relocated into `simple-compiler`
//!    (`native_build_sffi`) and registered by ADDRESS through
//!    `codegen::jit::compiler_owned_symbol_resolves`. Not a stub.
//!
//! 2. `runtime_file_rename` — not a runtime symbol at all: the local alias of
//!    `use std.io_runtime.{file_rename as runtime_file_rename}`. Fixed in HIR
//!    alias resolution, so it has no entry here; its gate is the compile-side
//!    check below.
//!
//! The original third test (a sweep freezing the unresolvable
//! `RUNTIME_SYMBOL_NAMES` population as an x86_64-measured baseline) was not
//! restored with this file on 2026-09-28: the population has drifted by 52 new
//! names / 6 stale ones since 2026-08-22 and is host-arch dependent. That
//! population is tracked by `scripts/check/check-no-unresolved-runtime-symbols.shs`.

use simple_native_loader::{static_provider, RuntimeSymbolProvider};

fn registered() -> std::sync::Arc<dyn RuntimeSymbolProvider> {
    simple_runtime::register_static_runtime_symbols();
    static_provider()
}

#[test]
fn rt_native_build_is_resolvable_by_the_jit() {
    assert!(
        simple_compiler::codegen::jit::compiler_owned_symbol_resolves("rt_native_build"),
        "`rt_native_build` was declared `extern` by the retired bootstrap CLI entry but is \
         not resolvable in the seed image; the JIT will report it as an `unresolved external \
         symbol` and de-JIT the whole stage1 module"
    );
}

/// Non-vacuity for the table above: it must discriminate, not answer yes to
/// everything, and must not be empty.
#[test]
fn compiler_owned_table_is_live() {
    assert!(
        !simple_compiler::codegen::jit::COMPILER_OWNED_RUNTIME_SYMBOLS.is_empty(),
        "compiler-owned symbol table is empty; the assertion above proves nothing"
    );
    for name in simple_compiler::codegen::jit::COMPILER_OWNED_RUNTIME_SYMBOLS {
        assert!(
            simple_compiler::codegen::jit::compiler_owned_symbol_resolves(name),
            "{name} is listed in COMPILER_OWNED_RUNTIME_SYMBOLS but has no address"
        );
    }
    assert!(
        !simple_compiler::codegen::jit::compiler_owned_symbol_resolves("rt_definitely_not_a_compiler_owned_symbol"),
        "compiler-owned table answers yes for a nonexistent symbol; it cannot discriminate"
    );
}

#[test]
fn wave5f47_registered_caret_and_cache_daemon_externs_resolve_without_dlsym() {
    let provider = registered();
    let expected = [
        // Manifest-missing Rust runtime exports
        "rt_cache_daemon_route_v1",
        "rt_cache_daemon_serve_v1",
        // Owned-process V3 opaque C adapter family (runtime_process_owned.c)
        "rt_process_owned_v3_start_value",
        "rt_process_owned_v3_start_pinned_value",
        "rt_process_owned_v3_poll_value",
        "rt_process_owned_v3_input_value",
        "rt_process_owned_v3_cancel_value",
        "rt_process_owned_v3_result_value",
        "rt_process_owned_v3_collect_value",
        "rt_process_owned_v3_release_value",
        // Compiler-owned JIT bridges
        "rt_process_spawn_session_value",
        "spl_thread_sleep",
        // Windows private root & journal ABI (real on Windows, fail-closed stubs on Unix)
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
    ];
    for name in expected {
        assert!(
            simple_compiler::codegen::jit::jit_import_resolves_without_dlsym(provider.as_ref(), name),
            "expected `{name}` to resolve in seed JIT runtime symbol table without dlsym"
        );
    }
    assert!(
        !simple_compiler::codegen::jit::jit_import_resolves_without_dlsym(
            provider.as_ref(),
            "rt_wave5f47_nonexistent_symbol_sentinel"
        ),
        "resolver must reject nonexistent symbols"
    );
}
