use std::env;
use std::fs;
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "src/runtime_export_scan.rs"]
mod runtime_export_scan;
#[path = "src/runtime_manifest_scan.rs"]
mod runtime_manifest_scan;
#[path = "src/runtime_signature_scan.rs"]
mod runtime_signature_scan;

#[cfg(not(test))]
fn main() {
    emit_cdylib_soname();
    println!("cargo:rerun-if-changed=../common/src/runtime_symbols.rs");
    println!("cargo:rerun-if-changed=src/runtime_export_scan.rs");
    println!("cargo:rerun-if-changed=src/runtime_manifest_scan.rs");
    println!("cargo:rerun-if-changed=src/runtime_signature_scan.rs");
    println!("cargo:rerun-if-changed=../compiler/src/codegen/runtime_sffi.rs");
    println!("cargo:rerun-if-changed=src");
    // The C/H compile list is discovered dynamically from ../../runtime, so a
    // per-file rerun-if-changed list can never be complete: runtime_native.c
    // (2026-10-22) had no row, an edit to it was silently absent from every
    // rebuild candidate, and the stage2 sanity panic it fixed persisted across
    // "rebuilds". Watch the whole tree; the explicit rows below stay as
    // documentation of the load-bearing inputs.
    println!("cargo:rerun-if-changed=../../runtime");
    println!("cargo:rerun-if-changed=../../runtime/runtime_alloc_observer.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_alloc_observer.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_memory.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_object_scope_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_backend_plugin.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_process_owned.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_process_tree.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_process_tree.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_sosix_darwin_snapshot_v1_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_sosix_darwin_process_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_sosix_darwin_image_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_process_owned_cwd_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_process_owned_darwin_bundle_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_process_owned_sha256_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_process_owned_windows_async_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_file_view.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_memory_headroom.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_dynload.c");
    println!("cargo:rerun-if-changed=../../runtime/simple_gpu_provider_abi_v1.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_fd_stat_rust_bridge.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_secure_staging.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_shared_parse_cell_private.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_bootstrap_linux_provider.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_bootstrap_process_bridge_unavailable.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_memory_guard.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_time.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_timestamp.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_pool.c");
    println!("cargo:rerun-if-changed=../../runtime/rt_pool_core.h");
    println!("cargo:rerun-if-changed=../../runtime/rt_pool_closure_result_abi_v1.h");
    println!("cargo:rerun-if-changed=../../runtime/struct_alloc_registry_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_file_exists_probe_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_file_stat_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_file_fsync_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_file_slurp_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_file_copy_publish_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_crash_handler_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_hosted_backend_stubs_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_dynload_snapshot_private.h");
    println!("cargo:rerun-if-changed=../../runtime/scilib/scilib_bits_common.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_framebuffer.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_image.c");
    println!("cargo:rerun-if-changed=../../runtime/startup/common/runtime_log_hosted.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_socket_nonblock.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_directx_core.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_d3d12_core.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_rocm.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_hosted_signal.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_hosted_fs.c");
    println!("cargo:rerun-if-changed=../../runtime/platform/runtime_windows_private_atomic.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_font.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_value.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_db.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_memtrack.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_collection_capture.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_collection_capture_impl.h");
    println!("cargo:rerun-if-changed=../../runtime/runtime_sdl2.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_sdl2_rust_provider.c");
    println!("cargo:rerun-if-changed=../../runtime/runtime_simd_dispatch.c");
    println!("cargo:rerun-if-changed=../../runtime/hosted_win32.c");
    println!("cargo:rerun-if-changed=../../runtime/hosted_cocoa.c");
    println!("cargo:rerun-if-env-changed=CARGO_FEATURE_DRIVER_HOOKS");
    println!("cargo:rerun-if-env-changed=CARGO_FEATURE_NATIVE_ALL_PROVIDER");
    println!("cargo:rerun-if-env-changed=CARGO_FEATURE_RUNTIME_SYMBOL_TABLE");
    println!("cargo:rerun-if-env-changed=CARGO_FEATURE_RUNTIME_TLS");

    compile_c_runtime_sources();

    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let source = manifest_dir.join("../common/src/runtime_symbols.rs");
    let content = fs::read_to_string(&source).expect("read runtime_symbols.rs");
    let signature_source = fs::read_to_string(manifest_dir.join("../compiler/src/codegen/runtime_sffi.rs"))
        .expect("read compiler runtime SFFI signatures");
    let canonical_signatures =
        runtime_signature_scan::runtime_signatures(&signature_source).expect("parse compiler runtime SFFI signatures");
    let runtime_src = manifest_dir.join("src");
    let runtime_c_dir = manifest_dir.join("../../runtime");
    let runtime_symbol_table = env::var_os("CARGO_FEATURE_RUNTIME_SYMBOL_TABLE").is_some();
    let runtime_regex = env::var_os("CARGO_FEATURE_RUNTIME_REGEX").is_some();
    let runtime_tls = env::var_os("CARGO_FEATURE_RUNTIME_TLS").is_some();

    // Symbols provided by simple-native-all when driver-hooks is active.
    let driver_hooks = env::var_os("CARGO_FEATURE_DRIVER_HOOKS").is_some();
    const DRIVER_HOOK_SYMBOLS: &[&str] = &["rt_cli_run_file"];

    let symbols = runtime_manifest_scan::runtime_manifest_symbols(&content);

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let mut generated = String::new();
    generated.push_str("use simple_runtime_abi::RuntimeSymbolEntry;\n\n");

    if !runtime_symbol_table {
        generated.push_str("pub static RUNTIME_SYMBOL_ENTRIES: &[RuntimeSymbolEntry] = &[];\n");
        fs::write(out_dir.join("runtime_symbol_entries.rs"), generated).expect("write runtime symbol entries");
        return;
    }

    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let defined_symbols =
        collect_defined_runtime_symbols(&runtime_src, &runtime_c_dir, runtime_regex, runtime_tls, &target_os);

    generated.push_str("#[allow(clashing_extern_declarations)]\n");
    generated.push_str("mod exported_symbols {\n");
    generated.push_str("    #[allow(clashing_extern_declarations)]\n");
    generated.push_str("    unsafe extern \"C\" {\n");
    for symbol in &symbols {
        if defined_symbols.contains(symbol) {
            if driver_hooks && DRIVER_HOOK_SYMBOLS.contains(&symbol.as_str()) {
                continue;
            }
            let alias = runtime_symbol_alias(symbol);
            generated.push_str(&format!("        #[link_name = \"{symbol}\"]\n"));
            generated.push_str("        ");
            generated.push_str(&runtime_symbol_declaration(
                symbol,
                &alias,
                canonical_signatures.get(symbol),
            ));
            generated.push('\n');
        }
    }
    generated.push_str("    }\n");
    generated.push_str("}\n\n");
    generated.push_str("pub static RUNTIME_SYMBOL_ENTRIES: &[RuntimeSymbolEntry] = &[\n");
    for symbol in &symbols {
        if defined_symbols.contains(symbol) {
            if driver_hooks && DRIVER_HOOK_SYMBOLS.contains(&symbol.as_str()) {
                continue;
            }
            let alias = runtime_symbol_alias(symbol);
            generated.push_str(&format!(
                "    RuntimeSymbolEntry::new(\"{symbol}\", exported_symbols::{alias} as *const u8),\n"
            ));
        }
    }
    generated.push_str("];\n");

    fs::write(out_dir.join("runtime_symbol_entries.rs"), generated).expect("write runtime symbol entries");
}

/// Give the `cdylib` a real shared-library identity instead of leaving it a
/// build by-product.
///
/// Without a SONAME an ELF consumer records the *path it was linked against*
/// in `DT_NEEDED`, so the library cannot be installed, versioned, or resolved
/// by `ld.so` from a system directory. `rustc-cdylib-link-arg` is the right
/// lever because it applies ONLY to the cdylib link step: the `rlib` and
/// `staticlib` outputs of this same crate are unaffected, which is what keeps
/// the freestanding/static lane (`libsimple_runtime.a`, and the
/// `simple-native-all` archive that Stage 4 actually links) byte-for-byte
/// unchanged. Putting `-soname` in `.cargo/config.toml` rustflags would
/// instead stamp it onto every crate in the workspace, including binaries.
///
/// The version is taken from `CARGO_PKG_VERSION_MAJOR` so the SONAME tracks a
/// deliberate ABI break rather than every patch release.
fn emit_cdylib_soname() {
    println!("cargo:rerun-if-env-changed=CARGO_CFG_TARGET_OS");
    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let major = env::var("CARGO_PKG_VERSION_MAJOR").unwrap_or_else(|_| "0".to_string());
    match target_os.as_str() {
        // ELF platforms: DT_SONAME.
        "linux" | "android" | "freebsd" | "netbsd" | "openbsd" | "dragonfly" => {
            println!(
                "cargo:rustc-cdylib-link-arg=-Wl,-soname,libsimple_runtime.so.{major}"
            );
        }
        // Mach-O: the install name is the SONAME equivalent. `@rpath` keeps the
        // dylib relocatable so a consumer picks it up via its own LC_RPATH.
        "macos" | "ios" => {
            println!(
                "cargo:rustc-cdylib-link-arg=-Wl,-install_name,@rpath/libsimple_runtime.{major}.dylib"
            );
        }
        // PE/COFF has no SONAME concept: the DLL name is embedded in the import
        // library that rustc emits alongside the DLL. Nothing to do.
        _ => {}
    }
}

/// Emit the canonical callable ABI for symbols that are also declared by the
/// Rust runtime. A mismatched declaration is undefined behavior if it is ever
/// called and triggers `clashing_extern_declarations` even when used only as a
/// linker anchor. Symbols not yet migrated retain the legacy address-anchor
/// form and are tracked by the SFFI contract inventory.
fn runtime_symbol_declaration(
    symbol: &str,
    alias: &str,
    canonical: Option<&runtime_signature_scan::RuntimeSignature>,
) -> String {
    let signature = match symbol {
        "rt_alloc" | "rt_struct_alloc" => "(size: i64) -> *mut u8",
        "rt_struct_alloc_typed" => "(size: i64, type_id: i64) -> *mut u8",
        "rt_free" => "(ptr: *mut u8)",
        // The SFFI machine lane is I64, but the C owner returns a borrowed
        // pointer. Keep this linker declaration identical to linked_registry.
        "rt_gpu_provider_path" => "(backend_bit: i64) -> *const std::ffi::c_char",
        "rt_ptr_read_i64" => "(addr: i64, offset: i64) -> i64",
        "rt_ptr_read_u8" => "(addr: i64, offset: i64) -> i64",
        "rt_ptr_read_i32" => "(addr: i64, offset: i64) -> i32",
        "rt_ptr_write_u8" => "(addr: i64, offset: i64, value: i64)",
        "rt_ptr_write_i32" => "(addr: i64, offset: i64, value: i32)",
        "rt_ptr_write_i64" => "(addr: i64, offset: i64, value: i64)",
        "rt_ptr_write_bytes_raw" => "(addr: i64, offset: i64, src: *const u8, len: i64) -> i64",
        "rt_memset" => "(dst: *mut u8, val: i8, n: i64) -> *mut u8",
        "rt_memcpy" => "(dst: *mut u8, src: *const u8, n: i64) -> *mut u8",
        "rt_atomic_compare_exchange" => "(atomic: i64, expected: i64, new_value: i64, result_ptr: *mut i64) -> i64",
        "rt_atomic_bool_new" => "(initial: bool) -> i64",
        "rt_atomic_bool_load" => "(handle: i64) -> bool",
        "rt_atomic_bool_store" => "(handle: i64, value: bool)",
        "rt_atomic_bool_swap" => "(handle: i64, value: bool) -> bool",
        "rt_atomic_bool_compare_exchange" => "(handle: i64, current: bool, new_value: bool) -> bool",
        "rt_atomic_bool_fetch_and" => "(handle: i64, value: bool) -> bool",
        "rt_atomic_bool_fetch_or" => "(handle: i64, value: bool) -> bool",
        "rt_atomic_bool_fetch_not" => "(handle: i64) -> bool",
        // The callable SFFI tier models booleans as I8, but this linker-anchor
        // declaration shares a scope with the Rust wrapper's C `bool` ABI.
        // Keep the declaration identical to the wrapper to avoid two
        // incompatible Rust declarations for one link name.
        "rt_progress_tls_is_initialized" => "() -> bool",
        "rt_atomic_int_compare_exchange" => "(handle: i64, current: i64, new_value: i64) -> bool",
        "rt_atomic_flag_test_and_set" => "(handle: i64) -> bool",
        "rt_atomic_flag_load" => "(handle: i64) -> bool",
        "rt_spin_loop_hint" => "()",
        "rt_file_mmap" => "(addr: *mut u8, length: u64, prot: i32, flags: i32, fd: i32, offset: u64) -> *mut u8",
        "rt_file_munmap" => "(addr: *mut u8, length: u64) -> i32",
        "rt_file_madvise" => "(addr: *mut u8, length: u64, advice: i32) -> i32",
        "rt_file_msync" => "(addr: *mut u8, length: u64, flags: i32) -> i32",
        "rt_file_lock" => "(path_ptr: *const u8, path_len: u64, timeout_secs: i64) -> i64",
        "rt_file_unlock" => "(handle: i64) -> bool",
        "rt_file_read_text_at_checked" => "(path: i64, offset: i64, size: i64) -> i64",
        "rt_time_now_nanos" | "rt_time_now_micros" | "rt_time_now_unix_micros" => "() -> i64",
        _ => return canonical_runtime_symbol_declaration(alias, canonical),
    };
    format!("pub fn {alias}{signature};")
}

#[cfg(test)]
mod declaration_tests {
    // Cargo does not run build-script unit tests. Execute via:
    // sh scripts/check/check-runtime-symbol-declarations.shs
    use super::{
        macos_deployment_target_or_default, runtime_signature_scan, runtime_symbol_alias,
        runtime_symbol_declaration,
    };

    #[test]
    fn struct_allocator_i64_machine_signature_keeps_pointer_return() {
        let canonical = runtime_signature_scan::RuntimeSignature {
            params: vec!["I64".to_string()],
            returns: vec!["I64".to_string()],
        };
        let alias = runtime_symbol_alias("rt_struct_alloc");

        assert_eq!(
            runtime_symbol_declaration("rt_struct_alloc", &alias, Some(&canonical)),
            "pub fn __simple_runtime_symbol_rt_struct_alloc(size: i64) -> *mut u8;"
        );
    }

    #[test]
    fn macos_deployment_target_defaults_to_11_0_and_validates_format() {
        assert_eq!(resolve_macos_deployment_target(None).unwrap(), "11.0");
        assert_eq!(resolve_macos_deployment_target(Some("")).unwrap(), "11.0");
        assert_eq!(resolve_macos_deployment_target(Some("  \t\n ")).unwrap(), "11.0");
        assert_eq!(resolve_macos_deployment_target(Some("15")).unwrap(), "15.0");
        assert_eq!(resolve_macos_deployment_target(Some("15.0")).unwrap(), "15.0");
        assert_eq!(resolve_macos_deployment_target(Some(" 15.0 ")).unwrap(), "15.0");
        assert_eq!(resolve_macos_deployment_target(Some("15.4.1")).unwrap(), "15.4.1");
        assert_eq!(resolve_macos_deployment_target(Some("26.5")).unwrap(), "26.5");
        for bad in ["10.15", "9.0", "100.0", "15.100", "15.0.1.2", "-fobjc-arc", "15.0\n", "15.0\r", "15.0\0"] {
            let err = resolve_macos_deployment_target(Some(bad)).unwrap_err();
            assert!(
                err.contains("MACOSX_DEPLOYMENT_TARGET"),
                "expected error naming MACOSX_DEPLOYMENT_TARGET for {bad:?}, got {err:?}"
            );
        }
        assert!(resolve_macos_deployment_target(Some("15.0\n")).unwrap_err().contains("\\n"));
    }
}

const DEFAULT_MACOS_DEPLOYMENT_TARGET: &str = "11.0";

fn resolve_macos_deployment_target(raw: Option<&str>) -> Result<String, String> {
    let Some(raw_value) = raw else {
        return Ok(DEFAULT_MACOS_DEPLOYMENT_TARGET.to_string());
    };
    let trimmed = raw_value.trim();
    if trimmed.is_empty() {
        return Ok(DEFAULT_MACOS_DEPLOYMENT_TARGET.to_string());
    }
    if raw_value.contains('\n') || raw_value.contains('\r') || raw_value.contains('\0') {
        return Err(format!("invalid MACOSX_DEPLOYMENT_TARGET: {raw_value:?}"));
    }
    let parts = parse_macos_deployment_target_parts(trimmed)
        .ok_or_else(|| format!("invalid MACOSX_DEPLOYMENT_TARGET: {trimmed}"))?;
    if !trimmed.contains('.') {
        Ok(format!("{}.0", parts.0))
    } else {
        Ok(trimmed.to_string())
    }
}

fn parse_macos_deployment_target_parts(version: &str) -> Option<(u8, u8, u8)> {
    let parts: Vec<&str> = version.split('.').collect();
    if !matches!(parts.len(), 1..=3) {
        return None;
    }
    let mut numbers = [0u8; 3];
    for (idx, part) in parts.iter().enumerate() {
        if part.is_empty() || part.len() > 2 || !part.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        numbers[idx] = part.parse::<u8>().ok()?;
    }
    if numbers[0] < 11 {
        return None;
    }
    Some((numbers[0], numbers[1], numbers[2]))
}

fn canonical_runtime_symbol_declaration(
    alias: &str,
    canonical: Option<&runtime_signature_scan::RuntimeSignature>,
) -> String {
    let Some(canonical) = canonical else {
        return format!("pub fn {alias}();");
    };
    let params = canonical
        .params
        .iter()
        .enumerate()
        .map(|(index, ty)| format!("arg{index}: {}", rust_abi_type(ty)))
        .collect::<Vec<_>>()
        .join(", ");
    let result = match canonical.returns.as_slice() {
        [] => String::new(),
        [ty] => format!(" -> {}", rust_abi_type(ty)),
        many => {
            let tuple = many.iter().map(|ty| rust_abi_type(ty)).collect::<Vec<_>>().join(", ");
            return format!("#[allow(improper_ctypes)]\n        pub fn {alias}({params}) -> ({tuple});");
        }
    };
    format!("pub fn {alias}({params}){result};")
}

fn rust_abi_type(ty: &str) -> &'static str {
    match ty {
        "I8" => "i8",
        "I16" => "i16",
        "I32" => "i32",
        "I64" => "i64",
        "F64" => "f64",
        _ => panic!("unsupported runtime ABI type {ty}"),
    }
}

fn configure_runtime_c_build(build: &mut cc::Build, runtime_c_dir: &Path, target_os: &str, linux_uring: bool) {
    let target_env = env::var("CARGO_CFG_TARGET_ENV").unwrap_or_default();
    build.define("SIMPLE_RUNTIME_RUST_COLLECTION_CAPTURE_PROVIDER", None);
    build.opt_level(2).warnings(false).cargo_metadata(false);
    if linux_uring {
        build.include(runtime_c_dir.join("platform"));
        build.include(runtime_c_dir.join("vendor/liburing/include"));
        build.define("SPL_HAS_IO_URING", None);
        build.define("SIMPLE_ASYNC_DRIVER_NO_FLAT_API", None);
        build.define("SIMPLE_ASYNC_DRIVER_NO_EPOLL", None);
    }
    if target_os == "windows" {
        build.include(runtime_c_dir.join("platform"));
        // Rust owns the rt_driver_* flat ABI; C contributes only the vtable.
        build.define("SIMPLE_ASYNC_DRIVER_NO_FLAT_API", None);
    }
    build.define("SIMPLE_RUNTIME_OPENCL_ONLY", None);
    // See the runtime_audio.c comment below: this crate doesn't compile
    // runtime.c, so spl_array_get/spl_as_float are unavailable here.
    build.define("SIMPLE_RUNTIME_AUDIO_STUB_SPLARRAY", None);
    // See the runtime_process_owned.c comment below: rt_free_deep lives in
    // runtime_native.c, which this crate does not compile.
    build.define("SIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE", None);
    // Bootstrap-only compatibility: the seed cannot link the canonical Pure
    // Simple timestamp module. Stage4 never enables this provider.
    build.define("SIMPLE_BOOTSTRAP_TIMESTAMP_COMPAT", None);
    if target_os == "windows"
        && target_env == "gnu"
        && env::var("CARGO_CFG_TARGET_ABI").unwrap_or_default().is_empty()
    {
        build.define("SIMPLE_BOOTSTRAP_TIMESTAMP_COMPAT_STRONG", None);
    }
    // This crate is also a dlopen'ed GPU provider DSO: no initial-exec TLS,
    // or the DSO is DF_STATIC_TLS and dlopen fails (runtime_timestamp.c).
    build.define("SIMPLE_RUNTIME_DYNAMIC_TLS", None);
    // See the runtime_process.c comment below: the Rust runtime crate already
    // defines rt_process_run_timeout / rt_process_run_bounded / rt_process_wait.
    build.define("SIMPLE_RUNTIME_PROCESS_RUST_CORE", None);
    build.define("SIMPLE_RUNTIME_FILE_VIEW_RUST_OWNER", None);
    if target_os == "windows" {
        // runtime_memtrack.c / runtime_simd_dispatch.c weak symbols are strong on
        // Windows MSVC/GNU; Rust owns these counters and AES helpers here.
        build.define("SIMPLE_RUNTIME_RUST_PROVIDES_HEAP_COUNTERS", None);
        build.define("SIMPLE_RUNTIME_RUST_PROVIDES_AES_ROUND_U8X16", None);
    }
    if target_env != "msvc" {
        build.flag_if_supported("-std=gnu11");
    } else {
        build.flag_if_supported("/std:c11");
        build.flag_if_supported("/experimental:c11atomics");
    }
}

// Standalone declaration tests need no C compiler or Cargo build dependencies.
#[cfg(not(test))]
fn compile_c_runtime_sources() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let runtime_c_dir = manifest_dir.join("../../runtime");
    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let native_all_provider = env::var_os("CARGO_FEATURE_NATIVE_ALL_PROVIDER").is_some();
    let mut c_sources = vec![
        "runtime_backend_plugin.c",
        "runtime_memory.c",
        "runtime_alloc_observer.c",
        "runtime_time.c",
        "runtime_timestamp.c",
        "runtime_db.c",
        "runtime_pool.c",
        "runtime_framebuffer.c",
        "runtime_directx_core.c",
        "runtime_d3d12_core.c",
        "runtime_rocm.c",
        "runtime_hosted_signal.c",
        "runtime_hosted_fs.c",
        "runtime_file_view.c",
        "runtime_memory_headroom.c",
        "runtime_fd_stat_rust_bridge.c",
        "runtime_file_lock_owned_v2_rust_bridge.c",
        "runtime_font.c",
        "runtime_memtrack.c",
        // Shared capture state uses this runtime owner's text and builder ABI.
        "runtime_collection_capture.c",
        "runtime_sdl2_rust_provider.c",
        "runtime_simd_dispatch.c",
        // rt_opengl_* / rt_oneapi_* (interpreter_extern_registration_lanes.md,
        // lane R2): both families were entirely absent from this list, so the
        // interpreter/seed binary had no path to the real (stub) C
        // definitions -- the same "source-list-absent" shape the rt_sdl2_*
        // lane found, just against this list instead of the
        // native-product-build list at runtime_compiler.spl (which already
        // carries "runtime_native"). The two families live in
        // runtime_native.c alongside ~470 other symbols, several of which
        // (rt_host_gpu_lane_*, rt_host_gpu_queue_*) already have real
        // definitions in this crate's own host_gpu_lane.rs and duplicate-
        // symbol at link time if the whole translation unit is pulled in.
        // runtime_native_gpu_stub.c includes only the two families' shared
        // bodies (runtime_hosted_backend_stubs_impl.h, also included by
        // runtime_native.c) so this crate can link them without dragging in
        // the rest of runtime_native.c.
        "runtime_native_gpu_stub.c",
        // rt_audio_* (31 names, doc/08_tracking/bug/interpreter_extern_unreachable_names.md
        // bucket (a)): runtime_audio.c was absent from this list entirely, so
        // the interpreter/seed binary had no path to the real (miniaudio-
        // backed) C implementation -- the same "source-list-absent" shape as
        // rt_opengl_*/rt_oneapi_* above. Unlike runtime_native.c, the whole
        // file is safe to compile in directly: it defines only rt_audio_*
        // (checked against this crate's own symbols, including
        // host_gpu_lane.rs, before landing -- no name collision). One
        // function, rt_audio_play_pcm_f32, calls spl_array_get/spl_as_float,
        // which live in runtime.c -- not compiled by this crate (Rust
        // reimplements that layer). SIMPLE_RUNTIME_AUDIO_STUB_SPLARRAY below
        // swaps that one function for a trivial stub so the rest of the file
        // still links; the interpreter refuses that name at the Rust
        // dispatch layer (interpreter_extern/audio.rs) and never calls
        // through, so the stub is unreachable from there. The native product
        // build (runtime_compiler.spl) does not define this macro and keeps
        // the real implementation.
        "runtime_audio.c",
        // Remaining bucket (a) "source-list-absent" names after the
        // rt_audio_* lane above (doc/08_tracking/bug/interpreter_extern_unreachable_names.md):
        // rt_image_* (6 names, stb_image-backed, no dependency on anything
        // this crate doesn't compile -- confirmed no other C source here
        // defines STB_IMAGE_IMPLEMENTATION before landing), the hosted
        // log-lib fallback (5 names -- this is the deliberate hosted
        // counterpart to the baremetal src/runtime/startup/baremetal/runtime_log.c,
        // which is NOT compiled here and never has been, so there is no
        // duplicate-symbol risk. The baremetal counterpart is cross-compiled
        // into the SimpleOS sysroot's libsimple_runtime_native.a instead, by
        // src/os/port/llvm/sysroot.shs, scripts/os/simpleos-sysroot-aarch64.shs
        // and scripts/os/simpleos-sysroot-riscv64.shs. The two definitions are
        // mutually exclusive by ARCHIVE: this host archive never gets the
        // baremetal object and the freestanding sysroot archives never get the
        // hosted one, so neither lane needs -z muldefs. Do NOT add
        // startup/baremetal/runtime_log.c to this list), and the standalone
        // prepare/commit/mask syscall shim used by the canonical Pure-Simple
        // rt_socket_set_nonblocking owner.
        // runtime_framebuffer.c (rt_fb_*, 2 names) already appears above in
        // this same list -- only its interpreter dispatch entry was missing.
        "runtime_image.c",
        "startup/common/runtime_log_hosted.c",
        "runtime_socket_nonblock.c",
        // Pre-existing gap (unrelated to lane F1): counterpart_abi_runtime.c
        // ships rt_counterpart_*/rt_packed_span_v1_* symbols that
        // interpreter_extern/counterpart.rs declares `extern "C"`, but this
        // list never included the source file, so every seed build on this
        // tree fails to LINK (not compile) with undefined-symbol errors.
        "counterpart_abi_runtime.c",
        // Same pre-existing gap: rt_packed_span_v1_* symbols counterpart.rs
        // also declares extern "C" live in runtime_packed_span.c, also never
        // registered here.
        "runtime_packed_span.c",
        // rt_process_run_owned_bounded_value / observed sibling + rt_process_owned_* (Vulkan
        // Engine2D native-JIT blocker, doc/08_tracking/bug/
        // vulkan_engine2d_native_jit_missing_rt_struct_receiver_valid_2026-08-12.md
        // follow-up): the names are in the runtime_symbols.rs manifest and
        // declared by JIT codegen, but this list never included the source
        // file, so the JIT hit "unresolved external symbol
        // 'rt_process_run_owned_bounded_value' (or observed sibling)" and dropped whole modules to
        // the interpreter. Its only cross-file C dependency, rt_free_deep
        // (runtime_native.c, not compiled here), is swapped for the Rust
        // rt_string_free via SIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE below --
        // exact-equivalent since every value it deep-frees is a string.
        // Re-added after the tree-wipe restore ae55a746719 dropped it again.
        "runtime_process_owned.c",
        // Session-owned process trees (rt_process_spawn_session / kill_tree,
        // rt_child_set_pdeathsig, rt_proc_start_time). libc-only TU; the
        // interpreter reaches it through interpreter_extern/bootstrap_runtime.rs
        // and runtime_process_owned.c calls rt_proc_start_time from it.
        "runtime_process_tree.c",
        // Env-gated SIGPROF PC sampler (diagnostic tooling; see the TU header).
        // This list is NOT interpreter-only: the cc archive below is bundled
        // WHOLESALE into this crate's staticlib/cdylib outputs, and the
        // bootstrap stage2/stage3 link selects libsimple_native_all.a -- which
        // embeds those objects -- as its runtime. Without this row the sampler
        // silently vanishes from every bootstrap-produced compiler binary even
        // though the seed-lane (tools.rs) and pure-Simple (runtime_compiler.spl)
        // lists both carry it (measured 2026-09-19: stage2 at 12:47 had zero
        // prof symbols and no SIMPLE_PROF_SAMPLE_FILE string; the archive
        // member only survives the link because native_project/linker.rs
        // forces prof_sample_force_link as a retention root). Zero-cost
        // unless SIMPLE_PROF_SAMPLE_FILE is set; empty TU off Linux
        // x86_64/aarch64; no symbol overlap with this crate's Rust rt_* owners.
        "runtime_prof_sample.c",
        // Narrow Stage2 provider: runtime.c/runtime_native.c cannot be linked
        // into this Rust archive without colliding with Rust-owned rt_* APIs.
        "runtime_secure_staging.c",
    ];
    if target_os != "windows" && !native_all_provider {
        c_sources.push("hosted_win32.c");
    }

    // Linux SOSIX owns a real io_uring provider in the runtime C layer.  Keep
    // the dependency hermetic: the small liburing subset is vendored in this
    // repository, so discovery must never consult system pkg-config or link
    // a host liburing that can disagree with the headers.  The Rust facade
    // below remains the owner of the rt_driver_* ABI; the C layer contributes
    // only the spl_driver vtable and backend implementation.
    // The Rust seed cannot include runtime_native.c/runtime_thread.c: both
    // carry other rt_* owners. Stage 2 still needs these two POSIX calls on
    // every hosted Unix target (Linux and macOS alike).
    if target_os != "windows" {
        c_sources.push("runtime_bootstrap_linux_provider.c");
    }
    let linux_uring = target_os == "linux";
    // runtime_socket_nonblock.c (via runtime_local_unix_transfer_v1.h) and
    // runtime_process_owned.c (via runtime_linux_group_owner_impl.h) call five
    // Linux-only process-bridge symbols owned by runtime_process.c, which this
    // crate cannot compile (Rust-owned rt_process_* collisions). The seed has no
    // piped-process registry, so this TU answers each bridge with the owner's
    // own no-slot/unsupported code. Without it the Linux seed fails to LINK
    // (release.yml run 42457312983, 2026-11-08). Empty TU off Linux.
    if linux_uring {
        c_sources.push("runtime_bootstrap_process_bridge_unavailable.c");
    }
    if linux_uring {
        c_sources.push("platform/async_driver.c");
        c_sources.push("platform/async_linux_uring.c");
        c_sources.push("vendor/liburing/src/queue.c");
        c_sources.push("vendor/liburing/src/register.c");
        c_sources.push("vendor/liburing/src/setup.c");
        c_sources.push("vendor/liburing/src/syscall.c");
    }
    // Windows: the same C layer contributes the IOCP provider (OVERLAPPED
    // ReadFile/WriteFile + GetQueuedCompletionStatusEx), so reads issued by
    // scheduler fibers really overlap with compute. Rust stays the rt_driver_*
    // owner; the software driver remains the explicit "reference" provider.
    if target_os == "windows" {
        c_sources.push("platform/async_driver.c");
        c_sources.push("platform/async_windows.c");
    }

    let mut build = cc::Build::new();
    configure_runtime_c_build(&mut build, &runtime_c_dir, &target_os, linux_uring);
    if native_all_provider {
        // One registry owns authentication and every session/resource lease.
        // Keep the Rust legacy GPU/dynlib APIs; do not create duplicate owners.
        c_sources.push("runtime_dynload.c");
        build.define("SIMPLE_GPU_PROVIDER_REGISTRY_ONLY", None);
    }
    for source in &c_sources {
        // Keep runtime_memory.c in c_sources for runtime-source-list parity
        // checks, but compile it into its own non-whole-archive library so
        // native-all consumers supplying a unified SIMPLE_RUNTIME_MEMORY_OWNER=1
        // bundle do not pull conflicting or untagged runtime_memory objects.
        if *source == "runtime_memory.c" {
            continue;
        }
        let src_path = runtime_c_dir.join(source);
        if src_path.exists() {
            build.file(src_path);
        }
    }
    if !native_all_provider {
        // Expose Windows private root & journal handle ABIs (normally header-
        // included into runtime_native.c) to the seed JIT/cdylib without
        // colliding with runtime_native.c under native-all-provider builds.
        // Non-Windows targets compile the headers' `#else` fail-closed stubs
        // (`-1`/`0`), eliminating cross-platform hybrid-interp-splice demotion.
        let win_priv_stub = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"))
            .join("windows_private_root_provider.c");
        // Match runtime_native.c before the first Windows header: FILE_ID_INFO
        // is hidden when llvm-mingw defaults to a pre-Windows-8 SDK target.
        // Keep a caller's newer target and the existing 128-bit identity ABI.
        let stub_body = concat!(
            "#if defined(_WIN32)\n",
            "#if !defined(_WIN32_WINNT) || _WIN32_WINNT < 0x0602\n",
            "#undef _WIN32_WINNT\n",
            "#define _WIN32_WINNT 0x0602\n",
            "#endif\n",
            "#endif\n",
            "#include \"platform/runtime_windows_private_root.h\"\n",
        );
        if fs::read_to_string(&win_priv_stub).ok().as_deref() != Some(stub_body) {
            fs::write(&win_priv_stub, stub_body).expect("write windows_private_root_provider.c");
        }
        build.include(&runtime_c_dir);
        build.file(win_priv_stub);
    }
    build.define("SIMPLE_RUNTIME_RUST_SDL_PROVIDER", None);
    build.compile("runtime_sffi_c");

    println!("cargo:rerun-if-env-changed=SIMPLE_RUNTIME_MEMORY_OWNER");
    let memory_source = runtime_c_dir.join("runtime_memory.c");
    if memory_source.exists() {
        let mut mem_build = cc::Build::new();
        configure_runtime_c_build(&mut mem_build, &runtime_c_dir, &target_os, linux_uring);
        if env::var("SIMPLE_RUNTIME_MEMORY_OWNER").ok().as_deref() == Some("1") {
            mem_build.define("SIMPLE_RUNTIME_MEMORY_OWNER", Some("1"));
        }
        mem_build.file(memory_source);
        mem_build.compile("runtime_sffi_memory");
    }

    // hosted_cocoa.c is Objective-C behind a .c extension. Keep its symbols
    // private to this Rust crate: cocoa_dynload_owner.rs supplies the public
    // rt_cocoa_* exports from the cdylib. A native-all archive must not carry
    // a second public Cocoa provider.
    println!("cargo:rerun-if-env-changed=MACOSX_DEPLOYMENT_TARGET");
    if env::var("CARGO_CFG_TARGET_OS").unwrap_or_default() == "macos" {
        let cocoa = runtime_c_dir.join("hosted_cocoa.c");
        if cocoa.exists() {
            // LLVM 23 emits objc_msgSendClass$... references for this file;
            // those class dispatch stubs are unresolved when rustc links its
            // macOS cdylib against an older deployment target. Xcode Clang
            // emits the supported dispatch ABI.
            let apple_clang = Command::new("xcrun")
                .args(["--find", "clang"])
                .output()
                .expect("xcrun is required to compile the macOS Cocoa provider");
            assert!(apple_clang.status.success(), "xcrun could not find Xcode Clang");
            let apple_clang = String::from_utf8(apple_clang.stdout)
                .expect("xcrun returned a non-UTF-8 compiler path");
            let apple_clang = apple_clang.trim();
            assert!(!apple_clang.is_empty(), "xcrun returned an empty compiler path");
            let deployment_target = match env::var("MACOSX_DEPLOYMENT_TARGET") {
                Ok(value) => resolve_macos_deployment_target(Some(&value)),
                Err(env::VarError::NotPresent) => resolve_macos_deployment_target(None),
                Err(env::VarError::NotUnicode(value)) => {
                    Err(format!("invalid MACOSX_DEPLOYMENT_TARGET: {value:?}"))
                }
            }
            .unwrap_or_else(|err| panic!("{err}"));
            let mut objc = cc::Build::new();
            objc.opt_level(2).warnings(false).cargo_metadata(false);
            objc.compiler(apple_clang);
            objc.flag(&format!("-mmacosx-version-min={deployment_target}"));
            // New upstream Clang can emit objc_msgSendClass selector stubs
            // that the installed Apple linker cannot synthesize. Use ordinary
            // libobjc calls so the bootstrap's Clang and SDK can differ.
            objc.flag_if_supported("-fno-objc-msgsend-class-selector-stubs");
            objc.flag("-xobjective-c").file(cocoa);
            for name in [
                "window_new", "window_resize", "window_close", "layer_create",
                "layer_fill_rect", "layer_present", "layer_free",
                "layer_read_pixel", "layer_blend_rect", "layer_blur",
                "layer_gradient_v", "event_pump",
            ] {
                objc.define(
                    &format!("rt_cocoa_{name}"),
                    Some(format!("simple_cocoa_impl_{name}").as_str()),
                );
            }
            objc.compile("runtime_sffi_objc");
            println!("cargo:rustc-link-lib=static=runtime_sffi_objc");
            println!("cargo:rustc-link-lib=framework=Cocoa");
        }
    }

    let out_dir = env::var("OUT_DIR").expect("OUT_DIR");
    println!("cargo:rustc-link-search=native={out_dir}");
    if env::var_os("CARGO_FEATURE_RUNTIME_SYMBOL_TABLE").is_some() {
        // A runtime-symbol-table cdylib promises that every registered C
        // provider is dynamically available. Normal selective archive
        // extraction drops providers that are referenced only through the
        // generated table, leaving hosted executables to abort in dyld before
        // backend selection. Whole-archive is intentionally limited to this
        // complete-provider feature; minimal runtime builds stay unchanged.
        println!("cargo:rustc-link-lib=static:+whole-archive=runtime_sffi_c");
    } else {
        println!("cargo:rustc-link-lib=static=runtime_sffi_c");
    }
    // Never force +whole-archive on runtime_sffi_memory so native-all consumers
    // linking their own SIMPLE_RUNTIME_MEMORY_OWNER=1 archive can override or
    // strip runtime_memory cleanly without pulling conflicting definitions.
    println!("cargo:rustc-link-lib=static=runtime_sffi_memory");

    if target_os != "windows" {
        println!("cargo:rustc-link-lib=dylib=m");
    } else {
        // hosted_win32.c real mode: CreateWindowExW + CreateDIBSection + BitBlt.
        println!("cargo:rustc-link-lib=dylib=user32");
        println!("cargo:rustc-link-lib=dylib=gdi32");
        // platform/async_windows.c: AcceptEx/ConnectEx/WSARecv (IOCP provider).
        println!("cargo:rustc-link-lib=dylib=ws2_32");
        println!("cargo:rustc-link-lib=dylib=mswsock");
        println!("cargo:rustc-link-lib=dylib=advapi32");
    }
    // openpty / forkpty live in libutil on Linux and most BSDs.
    // On macOS they are part of libc itself; on Windows the functions don't exist.
    if matches!(target_os.as_str(), "linux" | "freebsd" | "netbsd" | "openbsd") {
        println!("cargo:rustc-link-lib=dylib=util");
    }
}

fn collect_defined_runtime_symbols(
    root: &Path,
    c_root: &Path,
    runtime_regex: bool,
    runtime_tls: bool,
    target_os: &str,
) -> HashSet<String> {
    let mut exported = HashSet::new();
    let mut stack = vec![root.to_path_buf()];

    while let Some(path) = stack.pop() {
        let Ok(entries) = fs::read_dir(&path) else {
            continue;
        };
        for entry in entries.flatten() {
            let entry_path = entry.path();
            if entry.file_type().map(|kind| kind.is_dir()).unwrap_or(false) {
                stack.push(entry_path);
                continue;
            }
            if entry_path.extension().and_then(|ext| ext.to_str()) != Some("rs") {
                continue;
            }
            if !runtime_regex && entry_path.file_name().and_then(|name| name.to_str()) == Some("regex.rs") {
                continue;
            }
            // `net_tls.rs` is compiled only with `runtime-tls`. A textual
            // export scan used to register its no_mangle names even when the
            // module was cfg-disabled, creating table relocations to symbols
            // that could not exist in the archive.
            if !runtime_tls && entry_path.file_name().and_then(|name| name.to_str()) == Some("net_tls.rs") {
                continue;
            }
            if let Ok(file) = fs::read_to_string(&entry_path) {
                collect_rust_file_exports(&file, &mut exported);
            }
        }
    }

    let native_all_provider = env::var_os("CARGO_FEATURE_NATIVE_ALL_PROVIDER").is_some();
    collect_c_runtime_exports(c_root, target_os, native_all_provider, &mut exported);
    exported
}

fn collect_c_runtime_exports(root: &Path, target_os: &str, native_all_provider: bool, exported: &mut HashSet<String>) {
    if native_all_provider {
        let source = fs::read_to_string(root.join("runtime_dynload.c"))
            .expect("read native-all GPU registry owner");
        exported.extend(runtime_export_scan::c_function_definitions(&source)
            .into_iter().filter(|symbol| symbol.starts_with("rt_gpu_provider_")));
    }
    const LINKED_C_SOURCES: &[&str] = &[
        "runtime_memory_headroom.c",
        "runtime_memory.c",
        "runtime_alloc_observer.c",
        "runtime_time.c",
        "runtime_timestamp.c",
        "runtime_db.c",
        "runtime_pool.c",
        "runtime_framebuffer.c",
        "runtime_directx_core.c",
        "runtime_d3d12_core.c",
        "runtime_rocm.c",
        "runtime_hosted_signal.c",
        "runtime_hosted_fs.c",
        "runtime_font.c",
        "runtime_memtrack.c",
        // The narrow provider includes these definitions; export scanning does
        // not preprocess includes, so name its shared implementation directly.
        "runtime_collection_capture_impl.h",
        "runtime_simd_dispatch.c",
        "hosted_win32.c",
        "runtime_bootstrap_linux_provider.c",
        "runtime_process_tree.c",
    ];
    for source in LINKED_C_SOURCES {
        if *source == "hosted_win32.c" && (target_os == "windows" || native_all_provider) {
            continue;
        }
        if *source == "runtime_bootstrap_linux_provider.c" && target_os == "windows" {
            continue;
        }
        let path = root.join(source);
        let Ok(file) = fs::read_to_string(path) else {
            continue;
        };
        if *source == "runtime_simd_dispatch.c" {
            let dispatch_exports = runtime_export_scan::c_function_definitions(&file);
            exported.extend(
                dispatch_exports
                    .into_iter()
                    .filter(|symbol| symbol.starts_with("rt_opencl_")),
            );
        } else {
            exported.extend(runtime_export_scan::c_function_definitions(&file));
        }
    }

    // TUs that are compiled into this archive but deliberately NOT scanned
    // wholesale: most of their exports take `const char*` text or return an
    // owned `SplArray*` the interpreter handler adapts (nil check, free,
    // array -> tuple), so a direct JIT call would not be equivalent. The names
    // below have a scalar-only ABI (or a (ptr, len) text ABI the codegen
    // already expands) and an exact `RuntimeFuncSpec`, so the JIT may link them
    // natively. A name is registered only when its definition is found, and
    // only on Linux, where every listed definition is compiled.
    // doc/08_tracking/bug/jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13.md
    const JIT_SCALAR_C_EXPORTS: &[(&str, &[&str])] = &[
        (
            "runtime_process_owned.c",
            &[
                "rt_process_owned_v3_start_value",
                "rt_process_owned_v3_start_pinned_value",
                "rt_process_owned_v3_poll_value",
                "rt_process_owned_v3_input_value",
                "rt_process_owned_v3_cancel_value",
                "rt_process_owned_v3_result_value",
                "rt_process_owned_v3_collect_value",
                "rt_process_owned_v3_release_value",
            ],
        ),
        (
            "runtime_process_observation_reserved_v4_impl.h",
            &[
                "rt_process_observation_v4_reserve_value",
                "rt_process_observation_v4_reserved_confirm_release_value",
                "rt_process_observation_v4_reserved_matches_value",
                "rt_process_observation_v4_reserved_state_value",
            ],
        ),
        (
            "runtime_linux_group_owner_impl.h",
            &[
                "rt_linux_group_cancel_v1",
                "rt_linux_group_parent_release_v1",
                "rt_linux_group_stream_release_inherited_v2",
            ],
        ),
        ("runtime_process_owned_cwd_private.h", &["rt_process_observation_v4_close_cwd_value"]),
        (
            "runtime_secure_staging.c",
            &[
                "rt_file_create_excl",
                "rt_file_sync",
                "rt_file_publish_noreplace",
                "rt_secure_temp_dir",
                "rt_dir_is_real_no_follow",
                "spl_thread_current_id",
            ],
        ),
        (
            "runtime_secure_temp_split_private.h",
            &[
                "rt_secure_temp_dir_set_parent",
                "rt_secure_temp_dir_set_prefix",
                "rt_secure_temp_dir_make",
            ],
        ),
    ];
    for (source, names) in JIT_SCALAR_C_EXPORTS {
        if *source == "runtime_linux_group_owner_impl.h" && target_os != "linux" {
            continue;
        }
        // On non-Linux hosts (e.g., Windows), the non-Unix fallback stubs for
        // runtime_process_owned_cwd_private.h / runtime_process_observation_reserved_v4_impl.h
        // live directly inside runtime_process_owned.c rather than those headers.
        let scan_path = if target_os == "linux"
            || matches!(*source, "runtime_secure_staging.c" | "runtime_secure_temp_split_private.h")
        {
            root.join(source)
        } else {
            root.join("runtime_process_owned.c")
        };
        let Ok(file) = fs::read_to_string(scan_path) else {
            continue;
        };
        exported.extend(
            runtime_export_scan::c_function_definitions(&file)
                .into_iter()
                .filter(|symbol| names.contains(&symbol.as_str())),
        );
    }

    if !native_all_provider {
        for header in [
            "platform/runtime_windows_private_root.h",
            "platform/runtime_windows_journal_store_v1.h",
            "platform/runtime_windows_private_stage_discard_v2.h",
        ] {
            if let Ok(file) = fs::read_to_string(root.join(header)) {
                exported.extend(
                    runtime_export_scan::c_function_definitions(&file)
                        .into_iter()
                        .filter(|symbol| {
                            symbol.starts_with("rt_windows_private_")
                                || symbol.starts_with("rt_windows_journal_")
                        }),
                );
            }
        }
    }
}

fn collect_rust_file_exports(file: &str, exported: &mut HashSet<String>) {
    let lines: Vec<&str> = file.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if let Some(symbol) = export_name_symbol(trimmed) {
            exported.insert(symbol.to_string());
        }
        if !trimmed.contains("fn ") {
            continue;
        }
        let start = idx.saturating_sub(4);
        if lines[start..idx].iter().any(|prev| prev.trim() == "#[no_mangle]") {
            if let Some(symbol) = rust_function_name(trimmed) {
                exported.insert(symbol.to_string());
            }
        }
    }
}

fn export_name_symbol(line: &str) -> Option<&str> {
    let prefix = "#[export_name = \"";
    let suffix = "\"]";
    line.strip_prefix(prefix)?.strip_suffix(suffix)
}

fn rust_function_name(line: &str) -> Option<&str> {
    let fn_pos = line.find("fn ")?;
    let after_fn = &line[fn_pos + 3..];
    let end = after_fn.find('(')?;
    Some(after_fn[..end].trim())
}

fn runtime_symbol_alias(symbol: &str) -> String {
    format!("__simple_runtime_symbol_{}", symbol.replace('.', "_dot_"))
}
