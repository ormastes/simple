//! Tool detection (C compiler, archive tool, linker detection),
//! runtime library discovery, system symbol identification,
//! and LLVM constructor stripping.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

use super::{effective_target, native_project_rust_trace_enabled, safe_canonicalize, RUNTIME_PATH_OVERRIDE};
use simple_common::CORE_REQUIRED_RUNTIME_SYMBOLS;

fn has_nonempty_archive_payload(path: &Path) -> bool {
    path.is_file() && path.metadata().map(|meta| meta.len() > 0).unwrap_or(false)
}

fn archive_is_fresh_for_runtime_inputs(archive: &Path, runtime_root: &Path, inputs: &[&str]) -> bool {
    let archive_modified = match archive.metadata().and_then(|meta| meta.modified()) {
        Ok(modified) => modified,
        Err(_) => return false,
    };

    inputs.iter().all(|input| {
        let input_modified = runtime_root.join(input).metadata().and_then(|meta| meta.modified());
        matches!(input_modified, Ok(modified) if modified <= archive_modified)
    })
}

pub(crate) struct StaleRuntimeArchive {
    pub(crate) archive_modified: std::time::SystemTime,
    pub(crate) newest_source: PathBuf,
    pub(crate) newest_source_modified: std::time::SystemTime,
}

/// Compare `archive`'s mtime against the newest mtime among every `.c` and `.h`
/// file under `runtime_root` (recursively) plus `CORE_C_OUTSIDE_HEADERS`.
/// Returns `Some` (naming the offending source) when the archive predates a
/// runtime source file it should have been rebuilt from -- i.e. the archive is
/// stale. Returns `None` when the archive is at least as new as every readable
/// source file, or when the archive mtime or runtime directory is unreadable
/// (fail-open only on I/O errors, not on staleness itself).
fn stale_runtime_source_in_root(archive: &Path, runtime_root: &Path) -> Option<StaleRuntimeArchive> {
    let archive_modified = archive.metadata().and_then(|meta| meta.modified()).ok()?;
    let files = collect_core_c_runtime_tree_files(runtime_root)?;

    let mut newest: Option<(PathBuf, std::time::SystemTime)> = None;
    for (_name, path) in files {
        let Ok(modified) = path.metadata().and_then(|meta| meta.modified()) else {
            continue;
        };
        if newest.as_ref().is_none_or(|(_, best)| modified > *best) {
            newest = Some((path, modified));
        }
    }

    let (newest_source, newest_source_modified) = newest?;
    if newest_source_modified > archive_modified {
        Some(StaleRuntimeArchive {
            archive_modified,
            newest_source,
            newest_source_modified,
        })
    } else {
        None
    }
}

fn stale_runtime_source(archive: &Path) -> Option<StaleRuntimeArchive> {
    let runtime_root = find_core_c_runtime_source_root()?;
    stale_runtime_source_in_root(archive, &runtime_root)
}

fn runtime_archive_fingerprint_path(archive: &Path) -> PathBuf {
    let mut path = archive.as_os_str().to_os_string();
    path.push(".inputs.fingerprint");
    PathBuf::from(path)
}

/// Compare the tree digest recorded in `<archive>.inputs.fingerprint` against
/// the live `runtime_tree_fingerprint(runtime_root)`. Returns
/// `Some((recorded_tree, current_tree))` when they differ; returns `None` when
/// the sidecar is unreadable/absent (defer to mtime check), malformed, or
/// matches the current tree.
fn stale_runtime_fingerprint_in_root(archive: &Path, runtime_root: &Path) -> Option<(String, String)> {
    let content = std::fs::read_to_string(runtime_archive_fingerprint_path(archive)).ok()?;
    let first_field = content.trim().split(';').next()?;
    let (_, stored_tree) = first_field.split_once('-')?;
    let current_tree = runtime_tree_fingerprint(runtime_root)?;
    if stored_tree != current_tree {
        Some((stored_tree.to_string(), current_tree))
    } else {
        None
    }
}

fn stale_runtime_fingerprint(archive: &Path) -> Option<(String, String)> {
    let runtime_root = find_core_c_runtime_source_root()?;
    stale_runtime_fingerprint_in_root(archive, &runtime_root)
}

pub(crate) fn runtime_inputs_fingerprint(runtime_root: &Path, inputs: &[&str]) -> Option<String> {
    // Stable FNV-1a is sufficient for cache invalidation and avoids a hashing dependency.
    let mut hash = 0xcbf29ce484222325_u64;
    for input in inputs {
        for byte in input.as_bytes().iter().chain([0].iter()) {
            hash ^= u64::from(*byte);
            hash = hash.wrapping_mul(0x100000001b3);
        }
        let bytes = std::fs::read(runtime_root.join(input))
            .map_err(|e| {
                // A silent None here surfaces far away as "could not build the
                // core-C runtime archive" with no compile ever attempted (seen
                // 2026-08-18: a stale staged compiler listed the since-deleted
                // runtime_mcp_core.c). Name the offending input.
                eprintln!(
                    "native-build: core-C runtime input `{}` unreadable in {}: {e}",
                    input,
                    runtime_root.display()
                );
            })
            .ok()?;
        for byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x100000001b3);
        }
    }
    Some(format!("{hash:016x}-{}", runtime_tree_fingerprint(runtime_root)?))
}

/// Headers outside the runtime directory that core-C sources include by a
/// relative path (`runtime_backend_plugin.c`).
const CORE_C_OUTSIDE_HEADERS: [&str; 2] = [
    "../compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h",
    "../compiler/70.backend/backend_plugin/abi/simple_llvm_ir_object_v1.h",
];

/// Collect every `.c` and `.h` file recursively below `runtime_root` plus
/// `CORE_C_OUTSIDE_HEADERS`, sorted deterministically by relative name.
fn collect_core_c_runtime_tree_files(runtime_root: &Path) -> Option<Vec<(String, PathBuf)>> {
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    let mut pending = vec![(String::new(), runtime_root.to_path_buf())];
    while let Some((prefix, dir)) = pending.pop() {
        let unreadable =
            |e: std::io::Error| eprintln!("native-build: core-C runtime directory {} unreadable: {e}", dir.display());
        for entry in std::fs::read_dir(&dir).map_err(unreadable).ok()? {
            let entry = entry.map_err(unreadable).ok()?;
            let path = entry.path();
            let name = format!("{prefix}{}", entry.file_name().to_string_lossy());
            if path.is_dir() {
                pending.push((format!("{name}/"), path));
            } else if name.ends_with(".c") || name.ends_with(".h") {
                files.push((name, path));
            }
        }
    }
    files.extend(
        CORE_C_OUTSIDE_HEADERS
            .iter()
            .map(|header| (header.to_string(), runtime_root.join(header))),
    );
    files.sort();
    Some(files)
}

/// Digest of every `.c` and `.h` file below `runtime_root`, plus the headers
/// outside it. The listed inputs name what is compiled; what those sources
/// include is not listed, so this is part of `runtime_inputs_fingerprint`.
/// A file that cannot be read (an editor's dangling lock link, a file removed
/// during the walk) is hashed as missing: listed inputs fail in the caller.
fn runtime_tree_fingerprint(runtime_root: &Path) -> Option<String> {
    let files = collect_core_c_runtime_tree_files(runtime_root)?;

    // FNV-1a over eight bytes at a time (the tree is 14 MB, hashed on each
    // build). A multiplication carries a difference only to higher bits, so
    // the high half is folded down after each one; without that, two edits in
    // the last byte of two words could cancel.
    let mut hash = 0xcbf29ce484222325_u64;
    let mut add = |bytes: &[u8]| {
        let mut words = bytes.chunks_exact(8);
        for word in &mut words {
            hash = (hash ^ u64::from_le_bytes(word.try_into().unwrap())).wrapping_mul(0x100000001b3);
            hash ^= hash >> 32;
        }
        for byte in words.remainder() {
            hash = (hash ^ u64::from(*byte)).wrapping_mul(0x100000001b3);
            hash ^= hash >> 32;
        }
    };
    for (name, path) in &files {
        add(name.as_bytes());
        match std::fs::read(path) {
            Ok(bytes) => {
                add(&(bytes.len() as u64).to_le_bytes());
                add(&bytes);
            }
            Err(_) => add(&u64::MAX.to_le_bytes()),
        }
    }
    Some(format!("{hash:016x}"))
}

fn archive_has_exact_runtime_members(archive: &Path, inputs: &[&str]) -> bool {
    let Ok(tool) = find_archive_tool() else {
        return false;
    };
    let output = archive_list_command(&tool, archive).output();
    let Ok(output) = output else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    let mut actual: Vec<String> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(ToOwned::to_owned)
        .collect();
    let mut expected: Vec<String> = inputs
        .iter()
        .copied()
        .filter(|input| input.ends_with(".c"))
        .map(|input| format!("{}.{}", core_c_object_stem(input), host_object_extension()))
        .collect();
    actual.sort();
    expected.sort();
    actual == expected
}

fn archive_from_dir(dir: &Path, stem: &str) -> Option<PathBuf> {
    let deps_lib = dir.join("deps").join(format!("{stem}.a"));
    if has_nonempty_archive_payload(&deps_lib) {
        return Some(deps_lib);
    }
    let lib = dir.join(format!("{stem}.a"));
    if has_nonempty_archive_payload(&lib) {
        return Some(lib);
    }
    #[cfg(target_os = "windows")]
    {
        let win_lib = match stem {
            "libsimple_runtime" => "simple_runtime.lib",
            "libsimple_native_all" => "simple_native_all.lib",
            _ => "",
        };
        if !win_lib.is_empty() {
            let path = dir.join(win_lib);
            if has_nonempty_archive_payload(&path) {
                return Some(path);
            }
        }
    }
    None
}

pub(crate) fn archive_from_path_or_dir(path: &Path, stem: &str) -> Option<PathBuf> {
    if path.is_dir() {
        return archive_from_dir(path, stem);
    }
    if has_nonempty_archive_payload(path) {
        return Some(path.to_path_buf());
    }
    None
}

/// Find a C compiler -- delegates to `simple_common::platform::cc_detect`.
pub(crate) fn find_c_compiler() -> String {
    simple_common::platform::cc_detect::find_c_compiler()
}

/// Error for a required LLVM tool that is not installed. Toolchain policy is
/// clang/LLVM only and fail-fast: GNU binutils (`nm`, `ar`, `objcopy`) and
/// MSVC `lib.exe` are never used as silent substitutes -- a fallback to GNU
/// `nm` is exactly what hid the Windows MAX_PATH object-path bug.
pub(crate) fn missing_llvm_tool_error(tool: &str) -> String {
    format!(
        "required LLVM tool `{tool}` was not found on PATH (clang/LLVM-only toolchain;          GNU binutils and MSVC tools are not used as a fallback).          Install it with: sh scripts/setup/bootstrap-prereqs.shs install"
    )
}

/// File stem of a tool path, splitting on both `/` and `\\` so a Windows
/// path is recognised on any host (`Path` only splits on the host separator).
fn tool_file_stem(tool: &str) -> &str {
    let base = tool.rsplit(['/', '\\']).next().unwrap_or(tool);
    Path::new(base).file_stem().and_then(|stem| stem.to_str()).unwrap_or(base)
}

/// True when `tool` names an LLVM archiver (`llvm-ar[.exe]` / `llvm-lib[.exe]`).
fn is_llvm_archive_tool(tool: &str) -> bool {
    let stem = tool_file_stem(tool);
    stem.eq_ignore_ascii_case("llvm-ar") || stem.eq_ignore_ascii_case("llvm-lib")
}

/// Find the LLVM archive tool. `cc_detect` still probes GNU `ar` / MSVC `lib`
/// for other consumers; the native build accepts only an LLVM archiver.
pub(crate) fn find_archive_tool() -> Result<String, String> {
    let tool = simple_common::platform::cc_detect::find_archive_tool();
    if is_llvm_archive_tool(&tool) {
        Ok(tool)
    } else {
        Err(missing_llvm_tool_error("llvm-ar"))
    }
}

pub(super) use super::archive::{archive_create_command, archive_list_command};

pub(crate) fn find_cxx_compiler() -> String {
    simple_common::platform::cc_detect::find_cxx_compiler()
}

pub(crate) fn hosted_linux_cross_compiler(
    target: simple_common::target::Target,
    needs_cxx: bool,
) -> Option<&'static str> {
    if target.os != simple_common::target::TargetOS::Linux || target.is_host() {
        return None;
    }
    match (target.arch, needs_cxx) {
        (simple_common::target::TargetArch::Aarch64, false) => Some("aarch64-linux-gnu-gcc"),
        (simple_common::target::TargetArch::Aarch64, true) => Some("aarch64-linux-gnu-g++"),
        (simple_common::target::TargetArch::Riscv64, false) => Some("riscv64-linux-gnu-gcc"),
        (simple_common::target::TargetArch::Riscv64, true) => Some("riscv64-linux-gnu-g++"),
        (simple_common::target::TargetArch::Arm, false) => Some("arm-linux-gnueabihf-gcc"),
        (simple_common::target::TargetArch::Arm, true) => Some("arm-linux-gnueabihf-g++"),
        (simple_common::target::TargetArch::X86, false) => Some("i686-linux-gnu-gcc"),
        (simple_common::target::TargetArch::X86, true) => Some("i686-linux-gnu-g++"),
        _ => None,
    }
}

pub(crate) fn target_c_compiler(target: simple_common::target::Target) -> String {
    target_c_compiler_with_env(target, &simple_common::platform::cc_detect::ToolDetectEnv::from_process())
}

pub(crate) fn target_c_compiler_with_env(
    target: simple_common::target::Target,
    env: &simple_common::platform::cc_detect::ToolDetectEnv,
) -> String {
    hosted_linux_cross_compiler(target, false)
        .map(str::to_string)
        .unwrap_or_else(|| simple_common::platform::cc_detect::detect_c_compiler_for_target_with_env(&target, env))
}

pub(crate) fn target_cxx_compiler(target: simple_common::target::Target) -> String {
    target_cxx_compiler_with_env(target, &simple_common::platform::cc_detect::ToolDetectEnv::from_process())
}

pub(crate) fn target_cxx_compiler_with_env(
    target: simple_common::target::Target,
    env: &simple_common::platform::cc_detect::ToolDetectEnv,
) -> String {
    hosted_linux_cross_compiler(target, true)
        .map(str::to_string)
        .unwrap_or_else(|| simple_common::platform::cc_detect::detect_cxx_compiler_for_target_with_env(&target, env))
}

/// Return the linker arguments for terminfo symbols used by hosted LLVM.
pub(crate) fn terminfo_link_args(target: simple_common::target::Target) -> Vec<String> {
    if target.os != simple_common::target::TargetOS::Linux {
        return Vec::new();
    }

    if target.is_host() {
        if let Ok(output) = std::process::Command::new("pkg-config")
            .args(["--libs", "tinfo"])
            .output()
        {
            if output.status.success() {
                let args = String::from_utf8_lossy(&output.stdout)
                    .split_whitespace()
                    .map(ToOwned::to_owned)
                    .collect::<Vec<_>>();
                if !args.is_empty() {
                    return args;
                }
            }
        }
    }

    vec!["-ltinfo".to_string()]
}

fn host_archive_name() -> &'static str {
    #[cfg(target_os = "windows")]
    {
        "simple_runtime.lib"
    }
    #[cfg(not(target_os = "windows"))]
    {
        "libsimple_runtime.a"
    }
}

fn host_object_extension() -> &'static str {
    #[cfg(target_os = "windows")]
    {
        "obj"
    }
    #[cfg(not(target_os = "windows"))]
    {
        "o"
    }
}

/// Build-time pin of the levelled vector provider the bootstrap built for this
/// host (`SIMPLE_VECTOR_PROVIDER_DEFAULT_SHA256`, 64 lowercase hex). Unset or
/// empty => `Ok(None)` (scalar default unchanged); malformed => `Err`, so a pin
/// that can never match is never baked. Mirrors
/// `runtime_vector_provider_pin_from_env_v1` in runtime_compiler.spl.
pub(crate) fn core_c_vector_provider_pin(raw: Option<&str>) -> Result<Option<String>, String> {
    match raw {
        None | Some("") => Ok(None),
        Some(pin) if pin.len() == 64 && pin.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) => {
            Ok(Some(pin.to_string()))
        }
        Some(_) => Err("SIMPLE_VECTOR_PROVIDER_DEFAULT_SHA256 must be 64 lowercase hex digits".to_string()),
    }
}

/// The pin define, emitted only for the TU that owns the provider loader.
pub(crate) fn core_c_vector_provider_pin_define(source: &str, pin: Option<&str>) -> Option<String> {
    match pin {
        Some(pin) if source == "runtime_simd_utf8.c" => Some(format!("-DSIMPLE_VECTOR_PROVIDER_PIN_HEX={pin}")),
        _ => None,
    }
}

/// Archive-reuse fingerprint term: a different or absent pin never reuses.
pub(crate) fn core_c_vector_provider_pin_fingerprint(pin: Option<&str>) -> String {
    format!("vector_pin={}", pin.unwrap_or("none"))
}

pub(crate) fn core_c_target_flags(
    target: simple_common::target::Target,
    compiler: &str,
    source: &str,
    riscv_vector: bool,
) -> Vec<&'static str> {
    let mut flags = Vec::new();
    if let Some(flag) = windows_gnu_target_flag(target, compiler) {
        flags.push(flag);
    }
    if target.arch == simple_common::target::TargetArch::Aarch64 {
        flags.push("-mno-outline-atomics");
    }
    if source == "runtime_simd_dispatch.c" && target.arch == simple_common::target::TargetArch::Riscv64 && riscv_vector
    {
        flags.extend(["-march=rv64gcv", "-mabi=lp64d"]);
    }
    flags
}

/// Compiler + flags for C sources of a hosted Linux cross target (e.g.
/// `--target x86_64-unknown-linux-gnu` on macOS). `Ok(None)`: not a hosted
/// cross build, or its GNU cross driver is installed and owns its sysroot.
/// Otherwise clang is driven with `--target`/`--sysroot`; without a sysroot
/// the build fails up front instead of compiling host headers/sources.
pub(crate) fn hosted_cross_c_setup(
    target: simple_common::target::Target,
) -> Result<Option<(String, Vec<String>)>, String> {
    hosted_cross_c_setup_with(
        target,
        simple_common::platform::cc_detect::command_exists,
        std::env::var("SIMPLE_CROSS_SYSROOT").ok(),
    )
}

pub(crate) fn hosted_cross_c_setup_with(
    target: simple_common::target::Target,
    exists: impl Fn(&str) -> bool,
    sysroot: Option<String>,
) -> Result<Option<(String, Vec<String>)>, String> {
    if target.os != simple_common::target::TargetOS::Linux || target.is_host() {
        return Ok(None);
    }
    let gnu = hosted_linux_cross_compiler(target, false);
    if gnu.is_some_and(|tool| exists(tool)) {
        return Ok(None);
    }
    let Some(triple) = super::linker::generated_c_object_triple(target) else {
        return Ok(None);
    };
    let alternative = gnu.map(|tool| format!("install `{tool}` or ")).unwrap_or_default();
    let sysroot = sysroot.filter(|dir| !dir.trim().is_empty()).ok_or_else(|| {
        format!(
            "cross target {triple} needs a target C sysroot for the runtime: {alternative}set \
             SIMPLE_CROSS_SYSROOT=<dir> (used as clang --target={triple} --sysroot=<dir>)"
        )
    })?;
    if !std::path::Path::new(&sysroot).is_dir() {
        return Err(format!("SIMPLE_CROSS_SYSROOT={sysroot} is not a directory (cross target {triple})"));
    }
    if !exists("clang") {
        return Err(format!("cross target {triple} needs clang on PATH ({alternative}install clang)"));
    }
    Ok(Some(("clang".to_string(), vec![format!("--target={triple}"), format!("--sysroot={sysroot}")])))
}

pub(crate) fn windows_gnu_target_flag(
    target: simple_common::target::Target,
    compiler: &str,
) -> Option<&'static str> {
    let base = compiler.rsplit(['/', '\\']).next().unwrap_or(compiler);
    (target.os == simple_common::target::TargetOS::Windows
        && target.linker_flavor() == simple_common::target::LinkerFlavor::Gnu)
        .then_some(())
        .filter(|_| base.to_ascii_lowercase().contains("clang") && !msvc_style_c_driver(compiler))
        .map(|_| match target.arch {
            simple_common::target::TargetArch::Aarch64 => "--target=aarch64-w64-windows-gnu",
            simple_common::target::TargetArch::Arm => "--target=armv7-w64-windows-gnu",
            simple_common::target::TargetArch::X86 => "--target=i686-w64-windows-gnu",
            _ => "--target=x86_64-w64-windows-gnu",
        })
}

pub(crate) fn compiler_accepts_target_flag(compiler: &str) -> bool {
    compiler.to_ascii_lowercase().contains("clang")
}

/// Whether the compiler accepts CL-style compile and output arguments.
fn msvc_style_c_driver(cc: &str) -> bool {
    let normalized = cc.replace('\\', "/");
    let base = normalized.rsplit('/').next().unwrap_or(cc);
    matches!(base.to_ascii_lowercase().as_str(), "cl" | "cl.exe" | "clang-cl" | "clang-cl.exe")
}

/// Runtime C codegen switches, selected by driver syntax rather than target ABI.
fn core_c_codegen_flags(cc: &str) -> &'static [&'static str] {
    if msvc_style_c_driver(cc) {
        // Windows SEH unwind data is mandatory; GNU PIC/unwind flags do not apply.
        &["-c", "-O1", "-Gy", "-Gw", "-GS-"]
    } else {
        &["-c", "-Os", "-ffunction-sections", "-fdata-sections", "-fno-unwind-tables",
          "-fno-asynchronous-unwind-tables", "-fno-stack-protector", "-fPIC", "-std=gnu11"]
    }
}

/// C11-atomics flags required by the selected C driver.
///
/// Measured 2026-09-06 (cl 19.44.35207, MSVC 2022 14.44): without BOTH
/// `-std:c11` and `-experimental:c11atomics`, cl.exe stops at
/// `fatal error C1189: "C atomics require C11 or later"` inside
/// `<vcruntime_c11_stdatomic.h>` before it ever reaches a runtime source, so
/// `runtime.c` / `runtime_native.c` cannot compile at all. With both, they
/// compile clean. clang-cl needs C11 mode, but reports the cl.exe-only
/// experimental flag as unused, so keep that switch exclusive to cl.exe.
///
/// Gated on the compiler BINARY, not on `LinkerFlavor::Msvc`: that flavor can
/// also resolve to plain `clang` (see `MSVC_C_COMPILERS` in `cc_detect`),
/// whose GNU driver rejects `-std:c11`. Every gcc/clang lane on Linux/macOS
/// gets an empty slice, so their argument vectors stay byte-identical.
fn msvc_c11_atomics_flags(cc: &str) -> &'static [&'static str] {
    let normalized = cc.replace('\\', "/");
    let base = normalized.rsplit('/').next().unwrap_or(cc);
    if matches!(base.to_ascii_lowercase().as_str(), "cl" | "cl.exe") {
        &["-std:c11", "-experimental:c11atomics"]
    } else if msvc_style_c_driver(cc) {
        &["-std:c11"]
    } else {
        &[]
    }
}

pub(crate) fn find_core_c_runtime_source_root() -> Option<PathBuf> {
    let mut candidates = Vec::new();

    if let Ok(cwd) = std::env::current_dir() {
        candidates.push(cwd);
    }

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    candidates.push(manifest_dir);

    for base in candidates {
        for ancestor in base.ancestors() {
            let runtime_root = ancestor.join("src").join("runtime");
            if runtime_root.join("runtime.c").exists() && runtime_root.join("runtime_native.c").exists() {
                return Some(runtime_root);
            }
        }
    }

    None
}

/// Keep child output inherited, while retaining spawn errors and exit status.
/// The core-C builder returns Option for its optional callers; diagnostics must
/// survive that boundary even when native-project tracing is disabled.
fn run_core_c_command(command: &mut std::process::Command) -> Result<(), String> {
    let status = command.status().map_err(|error| {
        format!("core-C command {command:?} could not start: {error}")
    })?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("core-C command {command:?} failed: {status}"))
    }
}

/// Per-OS async driver owners for the core-C composition. Mirrors
/// `runtime_core_c_platform_sources_v1` in
/// src/compiler/70.backend/backend/runtime_compiler.spl: platform/async_driver.c
/// owns the 27 rt_driver_* exports and dispatches to one OS backend (IOCP on
/// Windows). Without them the seed->stage2 bootstrap_main link fails with 27
/// undefined rt_driver_* symbols. macOS and FreeBSD dispatch to kqueue
/// (async_macos.c / async_freebsd.c); the macOS arm64 Stage 2 link failed on
/// 25 undefined rt_driver_* symbols without them
/// (doc/08_tracking/bug/macos_stage2_link_missing_rt_driver_2026-12-16.md).
/// Linux is left unchanged here: its seed Stage 2 link is green today and the
/// Simple twin's Linux list (epoll + uring) is not yet proven on this lane.
pub(crate) fn core_c_platform_sources(
    os: simple_common::target::TargetOS,
) -> &'static [&'static str] {
    use simple_common::target::TargetOS;
    match os {
        TargetOS::Windows => &["platform/async_driver.c", "platform/async_windows.c"],
        TargetOS::MacOS => &["platform/async_driver.c", "platform/async_macos.c"],
        TargetOS::FreeBSD => &["platform/async_driver.c", "platform/async_freebsd.c"],
        _ => &[],
    }
}

/// Flat object/archive-member stem for a core-C source that may live in a
/// subdirectory (`platform/async_driver.c` -> `platform_async_driver`).
pub(crate) fn core_c_object_stem(source: &str) -> String {
    source.trim_end_matches(".c").replace('/', "_")
}

fn build_c_runtime_library(
    build_dir: &Path,
    include_stage4_hosted: bool,
    include_cranelift_stubs: bool,
    no_rust_array_packing: bool,
    piped_observer: &super::piped_observer::PipedObserverSelection,
) -> Option<PathBuf> {
    let archive = build_dir.join(host_archive_name());
    let runtime_root = find_core_c_runtime_source_root().or_else(|| {
        eprintln!("native-build: core-C runtime source root was not found");
        None
    })?;
    let target = effective_target();
    piped_observer.validate(target, &runtime_root).map_err(|error| {
        eprintln!("native-build: invalid observer source authority: {error}");
    }).ok()?;
    let mut runtime_inputs = vec![
        "runtime_native.c",
        "runtime_payload_text.h",
        "runtime_crt_file.h",
        "runtime_env_owned.h",
        "runtime_file_view.c",
        "runtime_disk_headroom.c",
        "runtime_memory_headroom.c",
        "runtime_cache_host_authority_v1.c",
        "runtime_framebuffer.c",
        "runtime_directx_core.c",
        "runtime_d3d12_core.c",
        "runtime_legacy_core.c",
        // Groups F/G/I-rest/J of stage2_windows_unresolved_inventory_2026-08-31:
        // the 12 io/system externs (rt_stdin_read{,_all}, rt_term_{write,flush},
        // rt_file_modified{,_time}, rt_list_dir_recursive, rt_path_normalize,
        // rt_shell, rt_process_output, rt_string_{to,from}_byte_array) had NO
        // native definition anywhere -- Simple-side `extern fn` only. This TU
        // defines exactly those twelve, self-contained, all helpers static
        // (same shape as the group-E TU; adding runtime.c wholesale collides
        // on 53/69 symbols, same class as the disproved runtime_native.c fix).
        "runtime_core_io_exports.c",
        // Time/timestamp/uuid/cpu-count host services. Registered by
        // bb397d8d147; the line was lost in a later merge with main while
        // the .c file itself survived, which silently reintroduced 18
        // LNK2019 unresolved externals at the Stage 2 link.
        "runtime_core_host_services.c",
        // rt_package_chmod sole C owner (shared with the ordinary list).
        "runtime_package_chmod.c",
        "runtime_fork.c",
        "runtime_memtrack.c",
        "runtime_process.c",
        // Session-owned process trees + shared pdeathsig / birth-identity arms.
        // runtime_process.c, runtime_process_owned.c and runtime_fork.c call
        // into it, so every list that carries those must carry this.
        "runtime_process_tree.c",
        // Owned-process receipt ABI (rt_process_run_owned_observed_bounded_value
        // and siblings) and the coverage probe/dump ABI. Both were registered by
        // 97a39131fe3 "fix(runtime): close core tool host providers" and dropped
        // from this list by the 929de773c88 (#150) stale snapshot alongside
        // runtime_core_host_services.c (since restored). The pure-Simple backend
        // list (src/compiler/70.backend/backend/runtime_compiler.spl) has carried
        // runtime_process_owned throughout, so this was a seed-only lane gap of
        // the same never-an-archive-member class as runtime_simd_case.c above.
        // Verified collision-free against every other member (nm, host cc).
        //
        // Restored 2026-09-06: dropped a SECOND time by bcc52735edb, a
        // stale-snapshot "Merge remote-tracking branch 'origin/main' into HEAD"
        // in the PR #261 lineage, which rewound all three of 0e3bf3f535a (#273)
        // hunks in this file while carrying its own forward work. Detected by
        // scripts/check/check-runtime-source-list-parity.shs, which is exactly
        // the dropped-list-entry class that gate exists to catch.
        "runtime_memory.c",
        "runtime_alloc_observer.c",
        // ^ canonical memory provider, compiled WITH -DSIMPLE_RUNTIME_MEMORY_OWNER=1
        // (see the compile flags below).  It shares 16 symbol NAMES with
        // runtime_native.c (rt_alloc, rt_free, rt_realloc, rt_memcpy, rt_memset,
        // rt_struct_alloc, rt_struct_receiver_valid, rt_ptr_*, copy_mem,
        // rt_mem_guard_stats) but those are not duplicate DEFINITIONS:
        // runtime_native.c wraps its entire copy of that family in
        // `#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)` (lines 5893 and 11701), so
        // exactly one owner survives any given build.  The macro is what makes
        // the two mutually exclusive, and the seed lane was setting neither the
        // flag nor the file -- which is why core-C carried NO definition at all
        // of rt_ptr_read_i32, rt_mem_harden_check_native, rt_mem_profile_*,
        // rt_transient_raw_scope_* or spl_i64_is_zero: those live ONLY in
        // runtime_memory.c.  The pure-Simple backend lane already does both
        // (70.backend/backend/runtime_compiler.spl:521,545 push the define, and
        // its `sources` array carries "runtime_memory"), and tests.rs:3145-3150
        // pins that lane's flag -- so this closes a seed-only lane gap rather
        // than changing the design.
        "runtime_process_owned.c",
        "runtime_coverage_core.c",
        // Defines simple_contract_check / simple_contract_check_msg. Migrated
        // Rust -> C by 76371b85c3, then silently dropped from this list by
        // ea30567675 "chore: sync diagnostics and runtime updates" while the .c
        // file stayed -- so the file was never compiled and the Stage4 link
        // failed with undefined _simple_contract_check (2026-07-30).
        "runtime_contracts.c",
        "runtime_font.c",
        // rt_db_* fast in-memory DB: self-contained C, sole definition of these symbols.
        "runtime_db.c",
        // Canonical OS-thread and closure-pool provider. runtime_thread.c owns
        // both rt_thread_* and rt_pool_*; compiling runtime_pool.c beside it
        // would create duplicate pool definitions.
        "runtime_thread.c",
        "runtime_simd_utf8.c",
        // ASCII/case SIMD kernels backing rt_text_is_ascii (std.common.encoding
        // simd_text_ffi). Same never-an-archive-member class as
        // runtime_terminal.c below: the pure-Simple backend's own source list
        // (src/compiler/70.backend/backend/runtime_compiler.spl) has always
        // carried runtime_simd_case, but this seed-side list never did, so a
        // core-C native link of any tool whose closure reaches std text
        // helpers left rt_text_is_ascii undefined -- the tolerated-undefined
        // then NULL-GOT SIGSEGV class of rt_unwrap_or_trap
        // (stage3_native_build_and_compile_segv_on_hello_world_2026-08-18).
        // Compiles with zero symbol collisions against the existing members.
        "runtime_simd_case.c",
        // Core-C provider for rt_simd_str_search, used by the full CLI's
        // string-search closure. It must be an archive member under host-gpu.
        "runtime_simd_search.c",
        // engine2d SIMD row kernels (C/NEON) backing rt_engine2d_simd_*_row_u32;
        // replaces the Rust-seed engine2d_simd_ops backing for native builds.
        "runtime_simd_dispatch.c",
        // SimplePackedSpanV1 C resolve (F2) — the one runtime surface that
        // hands a raw base pointer to Simple code. Kept a separate TU so it
        // stays auditable in isolation.
        "runtime_packed_span.c",
        // Terminal probes (rt_terminal_is_tty / rt_terminal_stdout_is_tty / raw
        // mode / size / rt_stdin_read_byte) backing the std.tui.terminal externs.
        // Was never an archive member, so a core-C native link of anything
        // using std.tui.terminal left rt_terminal_* undefined -- the same
        // tolerated-undefined-then-SIGSEGV class as rt_unwrap_or_trap
        // (stage3_native_build_and_compile_segv_on_hello_world_2026-08-18).
        "runtime_terminal.c",
        // Env-gated SIGPROF PC sampler (diagnostic tooling). Compiles to an
        // empty TU off Linux x86_64/aarch64. When SIMPLE_PROF_SAMPLE_FILE is
        // set, a constructor(101) installs a SIGPROF handler + 100 Hz
        // ITIMER_PROF and appends raw 8-byte PCs to the named file. Zero
        // symbols are referenced by other members, so the archive link would
        // drop this TU; prof_sample_force_link is forced as a retention
        // root by runtime_retention_symbols (native_project/linker.rs).
        // Self-contained: no runtime.h include, zero symbol overlap.
        "runtime_prof_sample.c",
        // Group E of stage2_windows_unresolved_inventory_2026-08-31: the only
        // definitions of rt_mkdir / rt_random_i64 / rt_readdir{,_count,_entry,
        // _free} / rt_shell_output live in runtime.c, which is NOT in this list
        // and cannot be added wholesale (measured: 53 symbol collisions with
        // this archive, 69 with the Rust runtime libs -- same class as the
        // disproved runtime_native.c wholesale fix, 475 collisions). This TU
        // carries exactly those seven, self-contained, all helpers static.
        // Re-verified against THIS list's members 2026-08-31 (nm, 956 defined
        // symbols incl. runtime_native.c: zero overlap). Tagged-text ABI --
        // see the TU header; behavioural tests in
        // src/runtime/test/rt_core_exports_behaviour_selfcheck.c.
        "runtime_core_exports.c",
        // Standalone owner of the intrinsic runtime ABI (__simple_pow and the
        // __simple_intrinsic_* family), selected by the pure-Simple backend's
        // own list (src/compiler/70.backend/backend/runtime_compiler.spl) but
        // never carried here: the only other includer of
        // runtime_core_intrinsics_impl.h is runtime.c ("exactly one selected
        // C provider per runtime composition"), which is deliberately NOT in
        // this list (53/69 collision class). Without this TU the Windows
        // Stage 2 link fails with `undefined symbol: __simple_pow` referenced
        // from compiler__mir__mir_instruction_graph__mir_fold_binop (MIR
        // constant folding, 2026-10-15). Verified collision-free against every
        // existing member (llvm-nm, 2026-10-15): only MSVC CRT COMDAT names
        // overlap, which every clang-cl TU shares.
        "runtime_core_intrinsics.c",
        // Backend-plugin transport (spl_backend_plugin_run_v1), backing
        // compiler.backend.backend_plugin.transport. Same never-an-archive-member
        // class as runtime_terminal.c and runtime_simd_case.c above: the symbol
        // is defined in src/runtime/runtime_backend_plugin.c and declared in
        // runtime.h, but this list never carried the TU, so a core-lane native
        // link of any entry whose closure reaches the backend-plugin transport
        // left it undefined. Surfaced by the Stage4 compiler DRIVER entry on the
        // dynamic-runtime lane, where it was the ONLY unresolved symbol left
        // after the shared runtime and the core-C supplement resolved everything
        // else. Measured before adding: the TU defines exactly one global symbol
        // and has ZERO overlap with the 1,302 symbols defined by the other
        // members of this list.
        "runtime_backend_plugin.c",
        // Local Unix byte-connection owner (18 rt_local_unix_*_v1 leaves) and
        // the retained private-credential owner (6 rt_retained_private_
        // credential_*_v1). Same never-an-archive-member class as
        // runtime_terminal.c above: both TUs define every leaf on every host
        // (Linux/Darwin real, elsewhere an exact unsupported status), but this
        // list never carried them, so the Windows smux_client link stubbed all
        // 24 as abort-on-call (smux_client_native_windows_link_stubs_2026-11-15).
        // Measured collision-free: the only undefined references are the
        // rt_array_*/rt_value_int owners already in runtime_native.c.
        "runtime_socket_nonblock.c",
        "runtime_retained_private_credential_v1.c",
        // Privilege drop and dropping spawn (18 rt_privcred_*_v1 and
        // rt_privspawn_*_v1 functions), self-contained; hosts other than Linux
        // and FreeBSD get an unsupported status.
        "runtime_privdrop_v1.c",
        // The hex pair: weak here, a hosted web server brings its own.
        "runtime_wire_hex.c",
        "runtime_local_unix_v1.h",
        "runtime_local_unix_transfer_v1.h",
        "runtime_local_unix_bridge_v1.h",
        "runtime_process_tree.h",
        "runtime_retained_private_credential_v1.h",
        "runtime_privdrop_v1.h",
        "runtime_workspace_storage_v1.h",
        "runtime_value.h",
        "runtime.h",
        "runtime_aes256_gcm_core_impl.h",
        "runtime_crypto_sffi_v2_impl.h",
        "runtime_core_intrinsics_impl.h",
        "runtime_shared_parse_cell_private.h",
        "runtime_packed_span.h",
        "runtime_fork.h",
        "runtime_memtrack.h",
        "runtime_os_random_private.h",
        "runtime_simd_dispatch.h",
        "runtime_thread.h",
        "platform/platform.h",
        "platform/windows_command_line_private.h",
    ];
    if target.os == simple_common::target::TargetOS::Linux {
        // The portable compositor remains in the full CLI closure on Linux.
        // Reuse its canonical non-target providers so live Cocoa/Win32 calls
        // fail closed instead of becoming generated bootstrap stubs.
        runtime_inputs.extend(["hosted_cocoa.c", "hosted_win32.c"]);
    }
    if std::env::var("SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL").ok().as_deref() == Some("1") {
        runtime_inputs.push("runtime_https_openssl_core.c");
    }
    if include_stage4_hosted {
        runtime_inputs.extend(["runtime_font.c", "runtime_sqlite.c"]);
    } else if include_cranelift_stubs {
        // Cranelift JIT bridge NAMED-TRAP stubs (75 symbols) -- see
        // doc/08_tracking/bug/stage2_link_full_undefined_symbol_census_2026-09-07.md
        // "Bucket 2 deferred: cranelift JIT bridge". Only the core-C-bootstrap
        // lane (this branch, include_stage4_hosted == false) needs these: the
        // real symbols are defined in Rust
        // (compiler/src/codegen/cranelift_sffi.rs) and already exported by
        // libsimple_compiler.so / native_all, which is what
        // build_stage4_c_runtime_library's lane links. Adding them there too
        // would be an immediate "symbol is already defined" break -- keep
        // this in the include_stage4_hosted == false arm only.
        runtime_inputs.push("runtime_cranelift_bridge_stub.c");
    }
    runtime_inputs.extend_from_slice(core_c_platform_sources(target.os));

    let vector_pin = match core_c_vector_provider_pin(
        std::env::var("SIMPLE_VECTOR_PROVIDER_DEFAULT_SHA256").ok().as_deref(),
    ) {
        Ok(pin) => pin,
        Err(error) => {
            eprintln!("native-build: {error}");
            return None;
        }
    };
    let mut fingerprint = format!("{};no_rust_array_packing={no_rust_array_packing};{}",
        runtime_inputs_fingerprint(&runtime_root, &runtime_inputs)?,
        core_c_vector_provider_pin_fingerprint(vector_pin.as_deref()));
    if piped_observer.is_rust() {
        fingerprint.push(';');
        fingerprint.push_str(&piped_observer.fingerprint());
    }
    let fingerprint_path = build_dir.join(format!("{}.inputs.fingerprint", host_archive_name()));

    if has_nonempty_archive_payload(&archive)
        && archive_is_fresh_for_runtime_inputs(&archive, &runtime_root, &runtime_inputs)
        && archive_has_exact_runtime_members(&archive, &runtime_inputs)
        && std::fs::read_to_string(&fingerprint_path).ok().as_deref() == Some(fingerprint.as_str())
    {
        return Some(archive);
    }

    std::fs::create_dir_all(build_dir).map_err(|error| {
        eprintln!("native-build: cannot create core-C build directory {}: {error}", build_dir.display());
    }).ok()?;

    // Level-gated identity capture: records the staging directory's inode before
    // any compile runs so a failure can tell "the directory was replaced" apart
    // from "only the temporary object vanished".
    #[cfg(unix)]
    let build_dir_ino_before: u64 = {
        use std::os::unix::fs::MetadataExt;
        std::fs::metadata(build_dir).map(|m| m.ino()).unwrap_or(0)
    };
    #[cfg(not(unix))]
    let build_dir_ino_before: u64 = 0;

    let mut cc = target_c_compiler(target);
    let cross_flags = match hosted_cross_c_setup(target) {
        Ok(Some((cross_cc, flags))) => {
            cc = cross_cc;
            flags
        }
        Ok(None) => Vec::new(),
        Err(error) => {
            eprintln!("native-build: {error}");
            return None;
        }
    };
    let ar = find_archive_tool().map_err(|error| {
        eprintln!("native-build: core-C archive tool discovery failed: {error}");
    }).ok()?;
    let obj_ext = host_object_extension();
    let mut objects = Vec::new();

    let riscv_vector = std::env::var("SIMPLE_RUNTIME_RISCV64_VECTOR").ok().as_deref() == Some("1");
    // cl.exe understands none of the GNU codegen flags -- it reports each as
    // `warning D9002: ignoring unknown option` -- and, decisively, reads
    // `-o` as its long-deprecated `/o` (`warning D9035`) rather than as
    // "write the object here". Every translation unit then compiles
    // successfully while no .obj appears at the requested path, and the
    // failure surfaces much later and far from its cause, at the archive
    // step: `llvm-ar: runtime_native.obj: no such file or directory`.
    let msvc = msvc_style_c_driver(&cc);
    let sqlite_include = if include_stage4_hosted { stage_windows_sqlite_header_include(build_dir) } else { None };
    // Host C translation units compile independently; run them across the
    // rayon pool (sized by --threads, default = host parallelism) instead of
    // one cc at a time. The serial loop cost OS lanes tens of minutes
    // (hundreds of .c files at seconds each).
    let c_results: Vec<(&str, PathBuf, bool)> = {
        use rayon::prelude::*;
        runtime_inputs
            .iter()
            .copied()
            .filter(|input| input.ends_with(".c"))
            .collect::<Vec<_>>()
            .into_par_iter()
            .map(|source| {
                let object = build_dir.join(format!("{}.{}", core_c_object_stem(source), obj_ext));
                let mut command = std::process::Command::new(&cc);
                if source == "runtime_sqlite.c" {
                    if let Some(include) = &sqlite_include {
                        command.arg(format!("-I{}", include.display()));
                    }
                }
                command.args(core_c_codegen_flags(&cc));
                if let Some(define) = piped_observer.c_define() {
                    command.arg(define);
                }
                if no_rust_array_packing {
                    command.arg("-DSIMPLE_RUNTIME_NO_RUST_ARRAY_PACKING=1");
                }
                command
                    .args(msvc_c11_atomics_flags(&cc))
                    .arg("-DSIMPLE_CORE_C_STANDALONE=1")
                    // Selects runtime_memory.c as THE memory provider and compiles out
                    // runtime_native.c's mutually-exclusive fallback copies of the same
                    // 16 names.  Mirrors runtime_compiler.spl:545 in the pure-Simple lane.
                    .arg("-DSIMPLE_RUNTIME_MEMORY_OWNER=1")
                    // runtime_package_chmod.c is unconditionally compiled in this list;
                    // suppress the weak pre-rc.77 fallback in runtime_core_host_services.c
                    // so core-C archives expose a single definition of rt_package_chmod.
                    .arg("-DSIMPLE_RUNTIME_PACKAGE_CHMOD_OWNER=1")
                    .args(core_c_target_flags(target, &cc, source, riscv_vector))
                    .args(core_c_vector_provider_pin_define(source, vector_pin.as_deref()))
                    .args(&cross_flags)
                    .arg(format!("-I{}", runtime_root.display()))
                    .arg(format!("-I{}", runtime_root.join("platform").display()))
                    .arg(runtime_root.join(source))
                    .args(if msvc {
                        vec![format!("-Fo{}", object.display())]
                    } else {
                        vec!["-o".to_string(), object.display().to_string()]
                    });
                let ok = run_core_c_command(&mut command).map_err(|error| {
                    eprintln!("native-build: compiling core-C source {source}: {error}");
                }).is_ok();
                (source, object, ok)
            })
            .collect()
    };
    let compiled_count = c_results.iter().filter(|(_, _, ok)| *ok).count();
    for (source, object, ok) in &c_results {
        if *ok {
            objects.push(object.clone());
            continue;
        }
        if native_project_rust_trace_enabled() {
                #[cfg(unix)]
                let ino_now: u64 = {
                    use std::os::unix::fs::MetadataExt;
                    std::fs::metadata(build_dir).map(|m| m.ino()).unwrap_or(0)
                };
                #[cfg(not(unix))]
                let ino_now: u64 = 0;
                let staging_entries = build_dir
                    .parent()
                    .and_then(|parent| std::fs::read_dir(parent).ok())
                    .map(|entries| {
                        entries
                            .filter_map(Result::ok)
                            .map(|entry| entry.file_name().to_string_lossy().into_owned())
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_else(|| vec!["<staging read_dir failed>".to_string()]);
                eprintln!(
                    "[core-c-probe] compile failed source={source} object={}\n\
                     [core-c-probe]   build_dir={} exists={} \n\
                     [core-c-probe]   ino_before={build_dir_ino_before} ino_now={ino_now} same={}\n\
                     [core-c-probe]   entries={:?}\n\
                     [core-c-probe]   staging_entries={:?}\n\
                     [core-c-probe]   objects_done={:?}",
                    object.display(),
                    build_dir.display(),
                    build_dir.is_dir(),
                    build_dir_ino_before == ino_now,
                    std::fs::read_dir(build_dir)
                        .map(|entries| entries
                            .filter_map(Result::ok)
                            .map(|entry| entry.file_name().to_string_lossy().into_owned())
                            .collect::<Vec<_>>())
                        .unwrap_or_else(|e| vec![format!("<read_dir failed: {e}>")]),
                    staging_entries,
                    compiled_count,
                );
            }
            return None;
    }

    run_core_c_command(&mut archive_create_command(&ar, &archive, &objects, false, false))
        .map_err(|error| eprintln!("native-build: creating core-C archive: {error}"))
        .ok()?;
    if !has_nonempty_archive_payload(&archive) {
        eprintln!("native-build: core-C archive {} has no nonempty payload after successful archiver exit", archive.display());
        return None;
    }
    std::fs::write(&fingerprint_path, fingerprint).map_err(|error| {
        eprintln!("native-build: cannot write core-C fingerprint {}: {error}", fingerprint_path.display());
    }).ok()?;
    Some(archive)
}

pub(super) fn build_core_c_runtime_with_piped_observer(
    build_dir: &Path, selection: &super::piped_observer::PipedObserverSelection,
) -> Option<PathBuf> {
    build_c_runtime_library(build_dir, false, true, true, selection)
}

pub(crate) fn build_core_c_runtime_library(build_dir: &Path) -> Option<PathBuf> {
    build_c_runtime_library(build_dir, false, true, true, &super::piped_observer::PipedObserverSelection::CoreC)
}

/// C exports supplement a Rust runtime whose lazy arrays must observe C threads.
pub(crate) fn build_core_c_runtime_supplement_library(build_dir: &Path) -> Option<PathBuf> {
    build_c_runtime_library(build_dir, false, true, false, &super::piped_observer::PipedObserverSelection::CoreC)
}

/// Project the dynamic-runtime lane's core-C supplement against the shared
/// runtime that owns the link.
///
/// The raw supplement archive defines ~2.5k runtime globals, most of which the
/// shared runtime also exports: pulling it whole after `-l<runtime>` installs
/// C copies that override the Rust-side bindings process-wide (measured seam:
/// doc/08_tracking/bug/dynamic_runtime_lane_dual_rt_definitions_2026-09-06.md).
/// This is the `build_stage4_rust_runtime_projection_archive` discipline in
/// the opposite direction: retain STRONG only the single-defined archive
/// globals the shared runtime does NOT own (the C-only gap the supplement
/// exists for), and declare every runtime-ABI symbol the shared runtime owns
/// allowed-external, so closure passengers are WEAKENED to owner-overridable
/// fallbacks instead of riding along as strong duplicates. The projector's own
/// oracles reject any strong owner-provided symbol and any root that does not
/// have exactly one archive definition, so the single-owner contract is
/// enforced mechanically rather than by link precedence.
pub(crate) fn project_dynamic_runtime_core_c_supplement(
    supplement_archive: &Path,
    shared_runtime_owned: &HashSet<String>,
    temp_dir: &Path,
) -> Result<PathBuf, String> {
    let (core_defined, _) = archive_global_symbols(supplement_archive).map_err(|err| {
        format!(
            "dynamic-runtime supplement: cannot read defined symbols of {}: {err}",
            supplement_archive.display()
        )
    })?;
    if core_defined.is_empty() {
        return Err(format!(
            "dynamic-runtime supplement {} defines no symbols -- refusing to link with an unknown supplement authority",
            supplement_archive.display()
        ));
    }
    let requested = dynamic_runtime_supplement_gap_symbols(&core_defined, shared_runtime_owned);
    if requested.is_empty() {
        return Err(
            "dynamic-runtime lane: the shared runtime owns every supplement symbol, so the C-only gap the supplement exists to close is empty -- refusing to link on a stale runtime authority"
                .to_string(),
        );
    }
    let allowed_external: Vec<String> = shared_runtime_owned
        .iter()
        .map(|name| canonical_archive_symbol(name).to_string())
        .filter(|name| name.starts_with("rt_") || name.starts_with("spl_"))
        .collect();
    project_stage4_archive_closure(
        &[supplement_archive],
        &requested,
        &allowed_external,
        temp_dir,
        "dynamic_runtime_core_c",
    )
}

/// Archive globals with exactly one defining member that the shared runtime
/// does not own at all: the C-only gap the supplement must still supply.
///
/// Single-member only, because `project_stage4_archive_closure` rejects any
/// root with != 1 archive definitions. No prefix filter: any global the
/// supplement uniquely defines and the shared runtime lacks stays available,
/// matching the lazy extraction semantics of the raw archive this projection
/// replaces. `shared_runtime_owned` is the shared runtime's dynamic EXPORT
/// surface (`read_shared_runtime_export_set`, already Mach-O-underscore-
/// canonical); the supplement side is canonicalized here from raw `nm` names.
fn dynamic_runtime_supplement_gap_symbols(
    core_defined: &BTreeMap<String, usize>,
    shared_runtime_owned: &HashSet<String>,
) -> Vec<String> {
    let owned: HashSet<&str> = shared_runtime_owned.iter().map(String::as_str).collect();
    let mut requested: Vec<String> = core_defined
        .iter()
        .filter(|(_, count)| **count == 1)
        .map(|(raw, _)| canonical_archive_symbol(raw))
        .filter(|name| !owned.contains(name))
        .map(str::to_string)
        .collect();
    requested.sort();
    requested
}

#[cfg(test)]
mod dynamic_runtime_supplement_tests {
    use super::dynamic_runtime_supplement_gap_symbols;
    use std::collections::{BTreeMap, HashSet};

    // nm-raw names: Mach-O prefixes every C symbol with `_`.
    fn raw(name: &str) -> String {
        if cfg!(target_os = "macos") {
            format!("_{name}")
        } else {
            name.to_string()
        }
    }

    fn defined(names: &[(&str, usize)]) -> BTreeMap<String, usize> {
        names.iter().map(|(name, count)| (raw(name), *count)).collect()
    }

    fn owned(names: &[&str]) -> HashSet<String> {
        // read_shared_runtime_export_set output is already Mach-O-canonical.
        names.iter().map(|name| name.to_string()).collect()
    }

    #[test]
    fn gap_keeps_only_single_defined_symbols_the_runtime_lacks() {
        let core = defined(&[
            ("rt_alloc", 1),
            ("rt_array_push", 1),
            ("spl_driver_create_iocp", 1),
            ("__simple_pow", 1),
            ("rt_multi_defined", 2),
        ]);
        let runtime = owned(&["rt_array_push", "rust_eh_personality"]);
        assert_eq!(
            dynamic_runtime_supplement_gap_symbols(&core, &runtime),
            ["__simple_pow", "rt_alloc", "spl_driver_create_iocp"]
        );
    }

    #[test]
    fn prefix_free_gap_globals_stay_available() {
        // Retention roots such as prof_sample_force_link carry no rt_/spl_
        // prefix; excluding them would regress the closure the raw archive
        // serves today, so the gap set is prefix-blind.
        let core = defined(&[("prof_sample_force_link", 1), ("rt_terminal_is_tty", 1)]);
        let runtime = owned(&["rt_terminal_is_tty"]);
        assert_eq!(
            dynamic_runtime_supplement_gap_symbols(&core, &runtime),
            ["prof_sample_force_link"]
        );
    }

    #[test]
    fn fully_owned_supplement_yields_empty_gap() {
        let core = defined(&[("rt_array_push", 1), ("rt_string_concat", 1)]);
        let runtime = owned(&["rt_array_push", "rt_string_concat"]);
        assert!(dynamic_runtime_supplement_gap_symbols(&core, &runtime).is_empty());
    }
}

pub(crate) fn build_stage4_compiler_core_c_runtime_library(build_dir: &Path) -> Option<PathBuf> {
    // The compiler backfill owns the real Cranelift hooks. Keep ordinary
    // bootstrap's named-trap stubs out of this archive to prevent overlap.
    build_c_runtime_library(build_dir, false, false, false, &super::piped_observer::PipedObserverSelection::CoreC)
}

pub(crate) fn build_stage4_c_runtime_library(build_dir: &Path) -> Option<PathBuf> {
    build_c_runtime_library(build_dir, true, false, false, &super::piped_observer::PipedObserverSelection::CoreC)
}

/// Compile ONLY `src/runtime/runtime_sqlite.c` into a standalone object.
///
/// The single-file `compile --native` path links `libsimple_runtime.a` built by
/// `build_core_c_runtime_library` (`include_stage4_hosted = false`), which
/// deliberately omits `runtime_sqlite.c` so that ordinary native binaries do
/// not acquire a hard `libsqlite3` dependency. A source that actually calls
/// `sqlite_*` therefore failed to link with
/// `codegen: undefined symbol: rt_sqlite_open`.
///
/// Rather than widening the shared core archive (which would change its
/// identity fingerprint and put `-lsqlite3` on every link line), this builds
/// the one translation unit on demand. The caller adds it — plus `-lsqlite3` —
/// only when the entry object genuinely references a sqlite runtime symbol.
/// Flags mirror `build_c_runtime_library` exactly so the object is ABI-identical
/// to the archive members it links beside.
pub(crate) fn build_sqlite_runtime_object(build_dir: &Path) -> Option<PathBuf> {
    build_sqlite_runtime_object_with_include(build_dir, None)
}

fn build_sqlite_runtime_object_with_include(build_dir: &Path, sqlite_include: Option<&Path>) -> Option<PathBuf> {
    let runtime_root = find_core_c_runtime_source_root()?;
    let source = "runtime_sqlite.c";
    let source_path = runtime_root.join(source);
    if !source_path.exists() {
        return None;
    }
    let target = effective_target();
    let object = build_dir.join(format!("runtime_sqlite.{}", host_object_extension()));

    // Reuse a previously built object when it is newer than its source.
    if let (Ok(obj_meta), Ok(src_meta)) = (std::fs::metadata(&object), std::fs::metadata(&source_path)) {
        if obj_meta.len() > 0
            && match (obj_meta.modified(), src_meta.modified()) {
                (Ok(o), Ok(s)) => o >= s,
                _ => false,
            }
        {
            return Some(object);
        }
    }

    std::fs::create_dir_all(build_dir).ok()?;
    let cc = target_c_compiler(target);
    let riscv_vector = std::env::var("SIMPLE_RUNTIME_RISCV64_VECTOR").ok().as_deref() == Some("1");
    // cl.exe understands none of the GCC codegen flags -- it reports each as
    // `warning D9002: ignoring unknown option` -- and, worse, reads `-o` as its
    // long-deprecated `/o` (`warning D9035`) rather than as "write the object
    // here". The object therefore never appeared at the requested path and the
    // archive step failed with `llvm-ar: runtime_native.obj: no such file or
    // directory` AFTER every translation unit had compiled successfully. Give
    // MSVC its own spelling of the same intent; the GNU branch is unchanged.
    let msvc = msvc_style_c_driver(&cc);
    let mut command = std::process::Command::new(&cc);
    if let Some(include) = sqlite_include {
        command.arg(format!("-I{}", include.display()));
    }
    command.args(core_c_codegen_flags(&cc));
    let status = command
        .args(msvc_c11_atomics_flags(&cc))
        .arg("-DSIMPLE_CORE_C_STANDALONE=1")
        .args(core_c_target_flags(target, &cc, source, riscv_vector))
        .arg(format!("-I{}", runtime_root.display()))
        .arg(format!("-I{}", runtime_root.join("platform").display()))
        .arg(&source_path)
        .args(if msvc {
            vec![format!("-Fo{}", object.display())]
        } else {
            vec!["-o".to_string(), object.display().to_string()]
        })
        .status()
        .ok()?;
    (status.success() && std::fs::metadata(&object).map(|m| m.len() > 0).unwrap_or(false)).then_some(object)
}

/// Seed-only exception (user decision 2026-11-04): the Rust seed may compile
/// `runtime_sqlite.c` against a real `sqlite3.h`. On Windows/MSVC the header is
/// not on clang-cl's default include path, so stage ONLY `sqlite3.h` from an
/// installed MSYS2 SDK into a private directory (a whole MinGW include tree
/// would select foreign stdint/stdlib headers). Pure-Simple lanes never use this.
#[cfg(target_os = "windows")]
fn stage_windows_sqlite_header_include(build_dir: &Path) -> Option<PathBuf> {
    for prefix in ["C:/msys64/clang64", "C:/msys64/ucrt64", "C:/msys64/mingw64"] {
        let header = Path::new(prefix).join("include/sqlite3.h");
        if !header.is_file() {
            continue;
        }
        let include = build_dir.join("sqlite-sdk-include");
        std::fs::create_dir_all(&include).ok()?;
        std::fs::copy(&header, include.join("sqlite3.h")).ok()?;
        return Some(include);
    }
    None
}

#[cfg(not(target_os = "windows"))]
fn stage_windows_sqlite_header_include(_build_dir: &Path) -> Option<PathBuf> {
    None
}

pub(crate) struct BootstrapToolsSqliteInputs {
    pub object: PathBuf,
    pub library: Option<PathBuf>,
    pub runtime_dll: Option<PathBuf>,
}

#[cfg(all(target_os = "windows", target_env = "msvc"))]
fn prepare_bootstrap_tools_sqlite_sdk(build_dir: &Path) -> Result<(PathBuf, PathBuf, PathBuf), String> {
    // Copy only sqlite3.h: adding a whole MinGW include tree to MSVC would
    // select foreign stdint/stdlib headers. The real COFF import archive is
    // copied byte-for-byte under a suffix understood by clang-cl.
    for prefix in ["C:/msys64/clang64", "C:/msys64/ucrt64", "C:/msys64/mingw64"] {
        let prefix = Path::new(prefix);
        let header = prefix.join("include/sqlite3.h");
        let library = prefix.join("lib/libsqlite3.dll.a");
        let dll = prefix.join("bin/libsqlite3-0.dll");
        if !(header.is_file() && library.is_file() && dll.is_file()) {
            continue;
        }
        let include = build_dir.join("sqlite-sdk-include");
        std::fs::create_dir_all(&include).map_err(|e| format!("create private SQLite include: {e}"))?;
        let copied_library = build_dir.join("sqlite3.lib");
        for (source, destination) in [(&header, include.join("sqlite3.h")), (&library, copied_library.clone())] {
            std::fs::copy(source, &destination).map_err(|e| format!("stage SQLite SDK {}: {e}", source.display()))?;
            let original = std::fs::read(source).map_err(|e| format!("read SQLite SDK input {}: {e}", source.display()))?;
            let copied = std::fs::read(&destination).map_err(|e| format!("read SQLite SDK copy {}: {e}", destination.display()))?;
            if original != copied {
                return Err(format!("SQLite SDK copy differs: {}", destination.display()));
            }
        }
        return Ok((include, copied_library, dll));
    }
    Err("bootstrap-tools requires a complete real Windows SQLite SDK (sqlite3.h, x86-64 COFF import archive, and matching DLL); checked installed MSYS2 clang64/ucrt64/mingw64 SDKs".to_string())
}

pub(crate) fn build_bootstrap_tools_sqlite_runtime(build_dir: &Path) -> Result<BootstrapToolsSqliteInputs, String> {
    #[cfg(all(target_os = "windows", target_env = "msvc"))]
    let (include, library, runtime_dll) = {
        let (include, library, dll) = prepare_bootstrap_tools_sqlite_sdk(build_dir)?;
        (Some(include), Some(library), Some(dll))
    };
    #[cfg(not(all(target_os = "windows", target_env = "msvc")))]
    let (include, library, runtime_dll): (Option<PathBuf>, Option<PathBuf>, Option<PathBuf>) = (None, None, None);
    let object = build_sqlite_runtime_object_with_include(build_dir, include.as_deref())
        .ok_or_else(|| "bootstrap-tools cannot compile the real SQLite provider; install target sqlite3 headers and library".to_string())?;
    Ok(BootstrapToolsSqliteInputs { object, library, runtime_dll })
}

pub(crate) fn stage_sqlite_runtime_dll(dll: &Path, output: &Path) -> Result<(), String> {
    let directory = output.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    let name = dll.file_name().ok_or_else(|| "SQLite DLL has no file name".to_string())?;
    let destination = directory.join(name);
    let bytes = std::fs::read(dll).map_err(|e| format!("read SQLite DLL {}: {e}", dll.display()))?;
    if std::fs::read(&destination).ok().as_deref() != Some(bytes.as_slice()) {
        std::fs::copy(dll, &destination).map_err(|e| format!("place SQLite DLL beside {}: {e}", output.display()))?;
    }
    if std::fs::read(&destination).map_err(|e| format!("verify staged SQLite DLL: {e}"))? != bytes {
        return Err("staged SQLite DLL differs from selected SDK dependency".to_string());
    }
    let hash = ring::digest::digest(&ring::digest::SHA256, &bytes);
    let hash = hash.as_ref().iter().map(|byte| format!("{byte:02x}")).collect::<String>();
    eprintln!("[native-link] SQLite dependency {} sha256={hash}", destination.display());
    Ok(())
}

pub(crate) fn runtime_authority_search_dirs(runtime_path: &Path) -> Vec<PathBuf> {
    let bootstrap_root = if runtime_path.file_name() == Some(OsStr::new("bootstrap")) {
        runtime_path.to_path_buf()
    } else {
        runtime_path.join("bootstrap")
    };
    let mut dirs = Vec::new();
    for dir in [
        runtime_path.to_path_buf(),
        runtime_path.join("deps"),
        bootstrap_root.clone(),
        bootstrap_root.join("deps"),
    ] {
        if !dirs.contains(&dir) {
            dirs.push(dir);
        }
    }
    dirs
}

/// The `rustc version ...` string recorded in an rlib's metadata.
pub(crate) fn rlib_rustc_version(rlib: &Path) -> Option<String> {
    let bytes = std::fs::read(rlib).ok()?;
    let needle = b"rustc version ";
    let start = bytes.windows(needle.len()).position(|w| w == needle)? + needle.len();
    let end = bytes[start..].iter().position(|&b| b == b')')? + start + 1;
    String::from_utf8(bytes[start..end].to_vec()).ok()
}

/// Build the Rust standard library + allocator shim the hosted runtime rlib
/// needs when it is linked into a non-Rust (C / Simple) image.
///
/// A bare `.rlib` carries none of its dependencies, and `std`'s
/// `__rust_alloc` family is only emitted by rustc for a final artifact. Linking
/// `libspl_hosted_runtime-*.rlib` (whose Windows-only `win32` module uses
/// `std::sync::Mutex`, `HashMap`, `eprintln!`, ...) therefore left 28 std/core/
/// alloc internals undefined in the host-gpu full-CLI link. An empty
/// `staticlib` built by the SAME rustc bundles exactly those crates and the
/// shim. The compiler must match the rlib byte-for-byte in version, or the
/// v0-mangled crate hashes differ; a mismatch fails fast.
pub(crate) fn build_rust_std_shim_for_rlib(rlib: &Path, temp_dir: &Path) -> Result<PathBuf, String> {
    let wanted = rlib_rustc_version(rlib)
        .ok_or_else(|| format!("cannot read the rustc version recorded in {}", rlib.display()))?;
    let dir = temp_dir.join("rust_std_shim");
    std::fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    let source = dir.join("spl_std_shim.rs");
    std::fs::write(&source, "#![no_std]\nextern crate std;\n#[doc(hidden)]\npub fn spl_std_shim_anchor() {}\n")
        .map_err(|e| format!("write {}: {e}", source.display()))?;
    let output = dir.join(if cfg!(target_env = "msvc") { "spl_std_shim.lib" } else { "libspl_std_shim.a" });
    let mut candidates: Vec<(String, Vec<String>)> = Vec::new();
    if let Ok(rustc) = std::env::var("RUSTC") {
        candidates.push((rustc, Vec::new()));
    }
    candidates.push(("rustc".to_string(), Vec::new()));
    candidates.push(("rustc".to_string(), vec!["+nightly".to_string()]));
    let mut seen = Vec::new();
    for (program, toolchain) in candidates {
        let Ok(version) = std::process::Command::new(&program).args(&toolchain).arg("--version").output() else {
            continue;
        };
        let version = String::from_utf8_lossy(&version.stdout).trim().to_string();
        let version = version.strip_prefix("rustc ").unwrap_or(&version).to_string();
        if version != wanted {
            seen.push(format!("{program} {} -> {version}", toolchain.join(" ")));
            continue;
        }
        let status = std::process::Command::new(&program)
            .args(&toolchain)
            .args(["--edition", "2021", "--crate-type", "staticlib", "--crate-name", "spl_std_shim"])
            .args(["-C", "opt-level=3", "-C", "panic=abort", "-C", "codegen-units=1"])
            .arg(&source)
            .arg("-o")
            .arg(&output)
            .output()
            .map_err(|e| format!("rustc std shim: {e}"))?;
        if !status.status.success() {
            return Err(format!(
                "failed to build the Rust std shim: {}",
                String::from_utf8_lossy(&status.stderr)
            ));
        }
        return Ok(output);
    }
    Err(format!(
        "no rustc matching the hosted runtime rlib's compiler ({wanted}) was found; tried: {}. \
         The rlib's std/core/alloc references are v0-mangled with that compiler's crate hashes. \
         Install that toolchain or set RUSTC. Install prerequisites with: \
         sh scripts/setup/bootstrap-prereqs.shs install",
        seen.join("; ")
    ))
}

pub(crate) fn find_hosted_runtime_rlib(runtime_path: &Path) -> Option<PathBuf> {
    runtime_authority_search_dirs(runtime_path)
        .into_iter()
        .filter_map(|dir| std::fs::read_dir(dir).ok())
        .flatten()
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("libspl_hosted_runtime-") && name.ends_with(".rlib"))
        })
        .max_by_key(|path| std::fs::metadata(path).and_then(|metadata| metadata.modified()).ok())
}

/// Find the pure-Simple core runtime library.
pub(crate) fn find_simple_core_runtime_library() -> Option<PathBuf> {
    if let Some(dir) = RUNTIME_PATH_OVERRIDE.get() {
        for lane_dir in ["simple-core", "simple_core"] {
            if let Some(path) = archive_from_dir(&dir.join(lane_dir), "libsimple_runtime") {
                return Some(path);
            }
        }
    }

    for env_var in ["SIMPLE_SIMPLE_CORE_PATH", "SIMPLE_CORE_RUNTIME_PATH"] {
        if let Ok(path) = std::env::var(env_var) {
            let p = PathBuf::from(path);
            if let Some(found) = archive_from_path_or_dir(&p, "libsimple_runtime") {
                return Some(found);
            }
        }
    }

    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            for lane_dir in ["simple-core", "simple_core"] {
                if let Some(path) = archive_from_dir(&dir.join(lane_dir), "libsimple_runtime") {
                    return Some(path);
                }
            }
        }
    }

    let candidates = [
        "build/simple-core/deps/libsimple_runtime.a",
        "build/simple-core/libsimple_runtime.a",
        "build/simple_core/deps/libsimple_runtime.a",
        "build/simple_core/libsimple_runtime.a",
    ];

    for candidate in candidates {
        let path = PathBuf::from(candidate);
        if has_nonempty_archive_payload(&path) {
            // This candidate is resolved CWD-relative and was never staleness-checked
            // against src/runtime/*.c|*.h (unlike build_c_runtime_library's
            // archive_is_fresh_for_runtime_inputs path). A stale local archive next to
            // newer runtime sources silently made real C-runtime fixes measure inert.
            // Fail loudly instead of silently linking (or silently substituting) it.
            if let Some(stale) = stale_runtime_source(&path) {
                eprintln!(
                    "error: runtime archive is STALE: {} (mtime {:?}) is older than {} (mtime {:?}). \
                     Rebuild the simple-core runtime archive before linking -- refusing to link a stale archive.",
                    path.display(),
                    stale.archive_modified,
                    stale.newest_source.display(),
                    stale.newest_source_modified,
                );
                continue;
            }
            if let Some((recorded, current)) = stale_runtime_fingerprint(&path) {
                eprintln!(
                    "error: runtime archive fingerprint is STALE: {} recorded tree {recorded}, current tree {current}. \
                     Rebuild the simple-core runtime archive before linking -- refusing to link a stale archive.",
                    path.display(),
                );
                continue;
            }
            return Some(path);
        }
    }

    None
}

#[cfg(test)]
mod stale_runtime_tests {
    use super::{
        runtime_archive_fingerprint_path, runtime_tree_fingerprint, stale_runtime_fingerprint_in_root,
        stale_runtime_source_in_root,
    };
    use std::path::Path;
    use std::time::{Duration, SystemTime};

    fn write_with_mtime(path: &Path, contents: &[u8], mtime: SystemTime) {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(path, contents).unwrap();
        std::fs::OpenOptions::new()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(mtime)
            .unwrap();
    }

    #[test]
    fn stale_runtime_source_detects_newer_top_level_header_and_c_file() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("src/runtime");
        let archive = temp.path().join("libsimple_runtime.a");
        let old = SystemTime::now() - Duration::from_secs(120);
        let new = SystemTime::now() - Duration::from_secs(10);

        write_with_mtime(&archive, b"archive", old);
        let header = runtime_root.join("top.h");
        write_with_mtime(&header, b"int h;\n", new);
        let stale = stale_runtime_source_in_root(&archive, &runtime_root).expect("newer top-level .h must be stale");
        assert_eq!(stale.newest_source, header);

        write_with_mtime(&header, b"int h;\n", old);
        let source = runtime_root.join("top.c");
        write_with_mtime(&source, b"int c;\n", new);
        let stale = stale_runtime_source_in_root(&archive, &runtime_root).expect("newer top-level .c must be stale");
        assert_eq!(stale.newest_source, source);
    }

    #[test]
    fn stale_runtime_source_detects_newer_nested_header() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("src/runtime");
        let archive = temp.path().join("libsimple_runtime.a");
        let old = SystemTime::now() - Duration::from_secs(120);
        let new = SystemTime::now() - Duration::from_secs(10);

        write_with_mtime(&archive, b"archive", old);
        write_with_mtime(&runtime_root.join("top.c"), b"int c;\n", old);
        let nested = runtime_root.join("platform/sub.h");
        write_with_mtime(&nested, b"int sub;\n", new);

        let stale = stale_runtime_source_in_root(&archive, &runtime_root).expect("newer nested header must be stale");
        assert_eq!(stale.newest_source, nested);
    }

    #[test]
    fn stale_runtime_source_detects_newer_outside_header() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("src/runtime");
        let archive = temp.path().join("libsimple_runtime.a");
        let old = SystemTime::now() - Duration::from_secs(120);
        let new = SystemTime::now() - Duration::from_secs(10);

        write_with_mtime(&archive, b"archive", old);
        write_with_mtime(&runtime_root.join("top.c"), b"int c;\n", old);
        let outside = temp
            .path()
            .join("src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h");
        write_with_mtime(&outside, b"struct abi_v1;\n", new);

        let stale = stale_runtime_source_in_root(&archive, &runtime_root).expect("newer outside header must be stale");
        assert_eq!(stale.newest_source.file_name(), outside.file_name());
        assert_eq!(
            std::fs::canonicalize(&stale.newest_source).unwrap(),
            std::fs::canonicalize(&outside).unwrap()
        );
    }

    #[test]
    fn stale_runtime_fingerprint_matches_older_sources_returns_none() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("src/runtime");
        let archive = temp.path().join("libsimple_runtime.a");
        let old = SystemTime::now() - Duration::from_secs(120);
        let new = SystemTime::now() - Duration::from_secs(10);

        write_with_mtime(&runtime_root.join("top.c"), b"int c;\n", old);
        write_with_mtime(&archive, b"archive", new);
        let tree = runtime_tree_fingerprint(&runtime_root).unwrap();
        std::fs::write(
            runtime_archive_fingerprint_path(&archive),
            format!("0123456789abcdef-{tree};no_rust_array_packing=true;vector_pin=none"),
        )
        .unwrap();

        assert!(stale_runtime_source_in_root(&archive, &runtime_root).is_none());
        assert!(stale_runtime_fingerprint_in_root(&archive, &runtime_root).is_none());
    }

    #[test]
    fn stale_runtime_fingerprint_mismatches_older_sources_returns_some() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("src/runtime");
        let archive = temp.path().join("libsimple_runtime.a");
        let old = SystemTime::now() - Duration::from_secs(120);
        let new = SystemTime::now() - Duration::from_secs(10);

        write_with_mtime(&runtime_root.join("top.c"), b"int c;\n", old);
        write_with_mtime(&archive, b"archive", new);
        let current = runtime_tree_fingerprint(&runtime_root).unwrap();
        std::fs::write(
            runtime_archive_fingerprint_path(&archive),
            "0123456789abcdef-deadbeefdeadbeef;no_rust_array_packing=true;vector_pin=none",
        )
        .unwrap();

        assert!(stale_runtime_source_in_root(&archive, &runtime_root).is_none());
        assert_eq!(
            stale_runtime_fingerprint_in_root(&archive, &runtime_root),
            Some(("deadbeefdeadbeef".to_string(), current))
        );
    }
}

/// Spell a path for an external tool's argv. The native-build cache root is
/// Windows verbatim (`\\?\C:\...`, see `win_long_path`), so every path under it
/// inherits that form, but `llvm-nm` rejects it ("invalid argument"). That nm
/// failure made `read_global_symbols` return no symbols, `generate_init_caller`
/// found no `__module_init_*`, and the stage-2 binary ran with every module
/// global null (SEGV in the first registry read). LLVM tools lift MAX_PATH
/// themselves, so the plain absolute form is safe to pass.
pub(crate) fn external_tool_path<P: AsRef<Path>>(path: P) -> PathBuf {
    let path = path.as_ref();
    #[cfg(windows)]
    {
        let raw = path.as_os_str().to_string_lossy();
        if let Some(rest) = raw.strip_prefix(r"\\?\UNC\") {
            return PathBuf::from(format!(r"\\{rest}"));
        }
        if let Some(rest) = raw.strip_prefix(r"\\?\") {
            return PathBuf::from(rest);
        }
    }
    path.to_path_buf()
}

/// Respell every verbatim (`\?\C:\...`) argument of an external tool's command
/// in plain absolute form.
///
/// `external_tool_path` above fixes ONE path at a time, which works when a call
/// site knows which of its arguments is a path. A link line does not: the
/// clang-driver link in `linker.rs` assembles 100+ arguments across a dozen
/// branches (objects, archives, the main stub, the init caller, the runtime
/// supplement, `-o`), and any of them can inherit the verbatim spelling from
/// the native-build cache root.
///
/// GNU `ld` cannot consume that spelling at all. Measured 2026-09-26 on a
/// Windows GNU-ABI Stage 2 link (mingw-winlibs 16.2.0 `ld.exe`), every verbatim
/// argument was truncated to its last component and the whole link failed:
///
/// ```text
/// ld.exe: cannot find \\_main_stub.o: No such file or directory
/// ld.exe: cannot find \\libspl_objects.a: No such file or directory
/// ```
///
/// Passing the plain form is safe for both linkers for the reason
/// `external_tool_path` already gives: LLVM tools lift MAX_PATH themselves, and
/// GNU ld has no other spelling it accepts.
pub(crate) fn respell_args_for_external_tool(
    cmd: &std::process::Command,
) -> std::process::Command {
    let mut rebuilt = std::process::Command::new(cmd.get_program());
    for arg in cmd.get_args() {
        if arg.to_string_lossy().starts_with(r"\\?\") {
            rebuilt.arg(external_tool_path(Path::new(arg)));
        } else {
            rebuilt.arg(arg);
        }
    }
    if let Some(dir) = cmd.get_current_dir() {
        rebuilt.current_dir(dir);
    }
    for (key, value) in cmd.get_envs() {
        match value {
            Some(value) => rebuilt.env(key, value),
            None => rebuilt.env_remove(key),
        };
    }
    rebuilt
}

/// Resolve the `nm`-style symbol-table reader to use for scanning archives and
/// object files.
///
/// Rationale: `std::process::Command::new("nm")` on macOS resolves to Xcode's
/// bundled `nm`, whose LLVM reader generation can lag behind the LLVM IR
/// generation rustc emits into `.rlib`/`.a` members. When that happens, `nm`
/// silently drops the unreadable archive members instead of erroring, so
/// defined-symbol scans under-report and legitimately-defined symbols get
/// misclassified as undefined (spurious stub generation). The same applies to
/// an *older* `llvm-nm` (e.g. the bootstrap script prepends the LLVM 18 keg to
/// `PATH` for the llvm-lib backend, and LLVM 18's reader rejects rustc 1.94's
/// LLVM 21-tagged members), so "any llvm-nm" is not sufficient — pick the
/// NEWEST reader available:
/// 1. `SIMPLE_NM` env override, if set (used verbatim).
/// 2. The highest-LLVM-version `llvm-nm` among: `llvm-nm` on `PATH` and the
///    Homebrew keg-only `llvm*` formulae (which don't symlink `llvm-nm` onto
///    `PATH`): `/opt/homebrew/opt/llvm*/bin/llvm-nm`,
///    `/usr/local/opt/llvm*/bin/llvm-nm`.
/// 3. Fall back to plain `nm`.
pub(super) fn nm_command() -> Result<std::process::Command, String> {
    static NM_TOOL: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    let tool = NM_TOOL.get_or_init(|| {
        if let Ok(path) = std::env::var("SIMPLE_NM") {
            if !path.is_empty() {
                return Some(PathBuf::from(path));
            }
        }

        let mut candidates: Vec<PathBuf> = Vec::new();
        if let Some(path) = which_on_path("llvm-nm") {
            candidates.push(path);
        }
        candidates.extend(homebrew_llvm_nm_candidates());

        let best = candidates
            .into_iter()
            .filter_map(|path| llvm_nm_major_version(&path).map(|version| (version, path)))
            .max_by_key(|(version, _)| *version);
        // No plain-`nm` fallback: see missing_llvm_tool_error.
        best.map(|(_, path)| path)
    });
    match tool {
        Some(path) => Ok(std::process::Command::new(path)),
        None => Err(missing_llvm_tool_error("llvm-nm")),
    }
}

fn which_on_path(tool: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        for name in executable_file_names(tool) {
            let candidate = dir.join(&name);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

/// File names an executable `tool` can have on disk. On Windows a bare
/// `llvm-nm` never exists -- the file is `llvm-nm.exe` -- so probing only the
/// bare name made `nm_command` silently fall back to plain `nm`, which on the
/// bootstrap PATH is MSYS2's GNU nm. GNU nm cannot open paths longer than
/// MAX_PATH ("No such file"), which failed the stage-2 full-CLI link on the
/// deep native-incremental cache; llvm-nm widens long paths itself.
fn executable_file_names(tool: &str) -> Vec<String> {
    if cfg!(windows) && !tool.to_ascii_lowercase().ends_with(".exe") {
        vec![format!("{tool}.exe"), tool.to_string()]
    } else {
        vec![tool.to_string()]
    }
}

#[cfg(test)]
mod core_c_platform_source_tests {
    use super::{core_c_object_stem, core_c_platform_sources};

    #[test]
    fn core_c_platform_sources_by_os() {
        // Parity with runtime_core_c_platform_sources_v1 (runtime_compiler.spl):
        // without these the seed->stage2 link leaves the 14 rt_driver_* externs
        // undefined (stage2_runtime_missing_rt_heap_aux_live_bytes_2026-11-02 sibling).
        use simple_common::target::TargetOS;
        assert_eq!(
            core_c_platform_sources(TargetOS::Windows),
            &["platform/async_driver.c", "platform/async_windows.c"]
        );
        assert_eq!(
            core_c_platform_sources(TargetOS::MacOS),
            &["platform/async_driver.c", "platform/async_macos.c"]
        );
        assert_eq!(
            core_c_platform_sources(TargetOS::FreeBSD),
            &["platform/async_driver.c", "platform/async_freebsd.c"]
        );
        assert!(core_c_platform_sources(TargetOS::Linux).is_empty());
    }

    #[test]
    fn subdir_sources_get_flat_object_stems() {
        assert_eq!(core_c_object_stem("platform/async_driver.c"), "platform_async_driver");
        assert_eq!(core_c_object_stem("runtime_native.c"), "runtime_native");
    }
}

#[cfg(test)]
mod executable_file_name_tests {
    use super::executable_file_names;

    #[test]
    fn windows_probes_the_exe_name_first() {
        let names = executable_file_names("llvm-nm");
        if cfg!(windows) {
            assert_eq!(names, vec!["llvm-nm.exe".to_string(), "llvm-nm".to_string()]);
        } else {
            assert_eq!(names, vec!["llvm-nm".to_string()]);
        }
        assert_eq!(executable_file_names("llvm-nm.exe"), vec!["llvm-nm.exe".to_string()]);
    }
}

fn homebrew_llvm_nm_candidates() -> Vec<PathBuf> {
    let mut found = Vec::new();
    for prefix in ["/opt/homebrew/opt", "/usr/local/opt"] {
        let Ok(entries) = std::fs::read_dir(prefix) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if !name.starts_with("llvm") {
                continue;
            }
            let candidate = entry.path().join("bin/llvm-nm");
            if candidate.is_file() {
                found.push(candidate);
            }
        }
    }
    found
}

/// Parse the LLVM major version out of `llvm-nm --version` output
/// (e.g. "... LLVM version 22.1.2 ..." -> 22). Returns None if the tool
/// can't be run or the output doesn't contain a parsable version.
fn llvm_nm_major_version(path: &Path) -> Option<u32> {
    let output = std::process::Command::new(path).arg("--version").output().ok()?;
    if !output.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let idx = stdout.find("LLVM version ")?;
    let rest = &stdout[idx + "LLVM version ".len()..];
    let major: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    major.parse().ok()
}

pub(super) fn archive_defined_symbols(path: &Path) -> Option<HashSet<String>> {
    let output = nm_command().ok()?.arg("-g").arg("--defined-only").arg(external_tool_path(path)).output();
    let Ok(output) = output else {
        return None;
    };
    if !output.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let symbols = stdout
        .lines()
        .filter_map(|line| line.split_whitespace().last())
        .filter(|token| !token.ends_with(':'))
        .map(|token| token.trim_start_matches('_').to_string())
        .collect::<HashSet<_>>();
    Some(symbols)
}

pub(crate) fn runtime_archive_has_core_required_symbols(path: &Path) -> bool {
    let Some(symbols) = archive_defined_symbols(path) else {
        return false;
    };
    CORE_REQUIRED_RUNTIME_SYMBOLS
        .iter()
        .all(|symbol| symbols.contains(symbol.trim_start_matches('_')))
}

pub(crate) fn find_abi_complete_simple_core_runtime_library() -> Option<PathBuf> {
    find_simple_core_runtime_library().filter(|path| runtime_archive_has_core_required_symbols(path))
}

/// Find the combined native_all library (runtime + compiler with Cranelift SFFI).
pub(crate) fn find_native_all_library() -> Option<PathBuf> {
    None
}

/// Find the Simple runtime library.
pub(crate) fn find_runtime_library() -> Option<PathBuf> {
    if let Some(dir) = RUNTIME_PATH_OVERRIDE.get() {
        for lane_dir in ["core-c-bootstrap", "core_c_bootstrap"] {
            if let Some(path) = archive_from_dir(&dir.join(lane_dir), "libsimple_runtime") {
                return Some(path);
            }
        }
        if let Some(path) = archive_from_dir(dir, "libsimple_runtime") {
            return Some(path);
        }
    }

    if let Ok(path) = std::env::var("SIMPLE_RUNTIME_PATH") {
        let p = PathBuf::from(&path);
        for lane_dir in ["core-c-bootstrap", "core_c_bootstrap"] {
            if let Some(found) = archive_from_dir(&p.join(lane_dir), "libsimple_runtime") {
                return Some(found);
            }
        }
        if let Some(found) = archive_from_path_or_dir(&p, "libsimple_runtime") {
            return Some(found);
        }
    }

    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            for lane_dir in ["core-c-bootstrap", "core_c_bootstrap"] {
                if let Some(path) = archive_from_dir(&dir.join(lane_dir), "libsimple_runtime") {
                    return Some(path);
                }
            }
            if let Some(path) = archive_from_dir(dir, "libsimple_runtime") {
                return Some(path);
            }
        }
    }

    None
}

/// Find the compiler-rt builtins archive for a freestanding target.
///
/// Clang reports this through `-print-libgcc-file-name`; on Apple toolchains
/// the returned RISC-V path is a compiler-rt archive under the clang resource
/// directory, while ELF cross toolchains may report libgcc instead.
pub(crate) fn find_compiler_rt_builtins(triple: &str) -> Option<PathBuf> {
    // Explicit override: a cross builtins archive when the host clang ships none
    // for this triple. Never libgcc.
    if let Ok(p) = std::env::var("SIMPLE_COMPILER_RT_BUILTINS") {
        let path = PathBuf::from(p);
        let is_gcc = path
            .file_name()
            .and_then(|n| n.to_str())
            .map_or(false, |n| n.starts_with("libgcc"));
        if path.is_file() && !is_gcc {
            return Some(path);
        }
    }
    let cc = find_c_compiler();
    let output = std::process::Command::new(&cc)
        .arg(format!("--target={triple}"))
        .arg("-print-libgcc-file-name")
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let raw = String::from_utf8_lossy(&output.stdout).trim().to_string();
    if raw.is_empty() {
        return None;
    }
    let path = PathBuf::from(raw);
    if path.exists() && path.is_file() {
        Some(path)
    } else {
        None
    }
}

/// Find the compiler-rt builtins archive for a HOSTED clang/clang-cl Windows
/// MSVC link (`.lib`, not the freestanding ELF/Mach-O archive
/// `find_compiler_rt_builtins` above resolves).
///
/// GCC-style CPU-dispatch code (`__builtin_cpu_init`/`__builtin_cpu_supports`,
/// used by `src/runtime/runtime_simd_dispatch.c`) lowers to references to
/// `__cpu_model`/`__cpu_indicator_init`. On the GNU/mingw lane these are
/// resolved automatically because g++/gcc always link libgcc; on Linux/macOS
/// clang also links its own compiler-rt/libclang_rt.builtins by default. On
/// Windows MSVC, `--rtlib` is NOT applied by default the same way, so nothing
/// pulls in `clang_rt.builtins-<arch>.lib` and these symbols are genuinely
/// unresolved (LNK2019) -- this was previously masked only because the linker
/// fabricated a stub definition for them (removed in
/// `is_compiler_rt_builtin_symbol`, since that stub collided with the real
/// definition on the GNU lane). Measured 2026-08-31: `clang --target=
/// x86_64-pc-windows-msvc -print-libgcc-file-name` alone reports the bare
/// name `libgcc.a` (not found on disk, MSVC has no libgcc); `-print-file-name=
/// clang_rt.builtins-<arch>.lib` resolves the real path under the clang
/// resource directory (`.../lib/clang/<ver>/lib/windows/`) for both `clang`
/// and `clang-cl`. Only clang-family drivers understand this flag -- a
/// straight `cl.exe` MSVC_C_COMPILERS entry (last resort, behind clang-cl and
/// clang) is skipped, since it never provides these GCC-ABI symbols either
/// and querying it for `-print-file-name` is not meaningful.
pub(crate) fn find_msvc_compiler_rt_builtins(cc: &str, arch_name: &str) -> Option<PathBuf> {
    if !cc.contains("clang") {
        return None;
    }
    let output = std::process::Command::new(cc)
        .arg(format!("-print-file-name=clang_rt.builtins-{arch_name}.lib"))
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let raw = String::from_utf8_lossy(&output.stdout).trim().to_string();
    if raw.is_empty() {
        return None;
    }
    let path = PathBuf::from(raw);
    if path.exists() && path.is_file() {
        Some(path)
    } else {
        None
    }
}

/// Find an objcopy tool that can handle the host object format.
///
/// Prefer the NEWEST llvm-objcopy (same rationale as `nm_command`): LLVM 18's
/// objcopy rejects `--localize-symbols` on Mach-O ("option is not supported
/// for MachO"), which breaks the Stage4 compiler-backfill localization on
/// macOS; current LLVM supports it for both ELF and Mach-O.
pub(crate) fn find_objcopy_tool() -> Option<String> {
    for prefix in &[
        "/opt/homebrew/opt/llvm/bin",
        "/opt/homebrew/opt/llvm@22/bin",
        "/usr/local/opt/llvm/bin",
        "/usr/local/opt/llvm@22/bin",
        "/opt/homebrew/opt/llvm@18/bin",
        "/usr/local/opt/llvm@18/bin",
    ] {
        let path = format!("{prefix}/llvm-objcopy");
        if std::path::Path::new(&path).exists() {
            return Some(path);
        }
    }
    if std::process::Command::new("llvm-objcopy")
        .arg("--version")
        .output()
        .is_ok()
    {
        return Some("llvm-objcopy".to_string());
    }
    // No GNU `objcopy` fallback: see missing_llvm_tool_error.
    None
}

/// Select BFD only for a Windows GNU target's intermediate COFF closure.
fn target_coff_partial_link_command(target: simple_common::target::Target) -> Result<Option<std::process::Command>, String> {
    use simple_common::target::{LinkerFlavor, TargetArch, TargetOS};
    let arch = match target.arch {
        TargetArch::X86_64 => "x86_64",
        TargetArch::X86 => "i686",
        TargetArch::Aarch64 => "aarch64",
        _ => "other",
    };
    super::coff_partial_link::command(
        target.os == TargetOS::Windows && target.linker_flavor() == LinkerFlavor::Gnu,
        arch,
    )
}

/// Select an objcopy that supports symbol localization for the target object
/// format. LLVM 18 rejects non-empty `--localize-symbols` lists for COFF, so
/// Windows GNU projections must use GNU objcopy instead.
fn find_stage4_objcopy_tool(target: simple_common::target::Target) -> Option<String> {
    if target.os == simple_common::target::TargetOS::Windows
        && target.linker_flavor() == simple_common::target::LinkerFlavor::Gnu
    {
        return super::coff_partial_link::gnu_tool(&["x86_64-w64-mingw32-objcopy", "objcopy"], "objcopy");
    }
    find_objcopy_tool()
}

fn find_stage4_nm_tool(target: simple_common::target::Target) -> Option<String> {
    if target.os == simple_common::target::TargetOS::Windows
        && target.linker_flavor() == simple_common::target::LinkerFlavor::Gnu
    {
        return super::coff_partial_link::gnu_tool(&["x86_64-w64-mingw32-nm", "nm"], "nm");
    }
    None
}

/// Repair GNU PE/COFF `ld -r` output for source-level weak definitions.
///
/// GNU ld can reorder the fallback symbol while leaving a WeakExternal aux
/// record's index unchanged.  LLD then follows the stale index (or crashes on
/// an out-of-range one).  Resolve the compiler-generated `.weak.*.default.*`
/// fallback by name and rewrite the aux index before objcopy sees the object.
/// A weak *reference* (`extern __attribute__((weak))` with no definition) has
/// an ABSOLUTE zero fallback and goes stale the same way.
fn repair_coff_weak_fallback_indices(path: &Path) -> Result<(), String> {
    use object::read::coff::{CoffFile, CoffHeader, ImageSymbol};

    let mut bytes = std::fs::read(path)
        .map_err(|err| format!("failed to read COFF closure {}: {err}", path.display()))?;
    let coff: CoffFile<'_> = CoffFile::parse(&*bytes)
        .map_err(|err| format!("failed to parse COFF closure {}: {err}", path.display()))?;
    let table = coff.coff_symbol_table();
    let strings = table.strings();
    let mut named = Vec::new();
    for (index, symbol) in table.iter() {
        if let Ok(name) = symbol.name(strings) {
            if let Ok(name) = std::str::from_utf8(name) {
                named.push((index.0, name.to_string(), symbol.section_number()));
            }
        }
    }
    let mut repairs = Vec::new();
    for (index, symbol) in table.iter() {
        if symbol.storage_class() != object::pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL
            || symbol.number_of_aux_symbols() == 0
            || symbol.section_number() > 0
        {
            continue;
        }
        let Ok(name) = symbol.name(strings) else { continue };
        let Ok(name) = std::str::from_utf8(name) else { continue };
        let prefix = format!(".weak.{name}.default.");
        let candidates = |wanted: fn(i32) -> bool| -> Vec<usize> {
            named
                .iter()
                .filter(|(_, candidate, section)| wanted(*section) && candidate.starts_with(&prefix))
                .map(|(candidate_index, _, _)| *candidate_index)
                .collect()
        };
        // A definition wins over weak references; absolute-zero reference
        // fallbacks are interchangeable, so any one of them will do.
        let mut matches = candidates(|section| section > 0);
        if matches.is_empty() {
            matches = candidates(|section| section == object::pe::IMAGE_SYM_ABSOLUTE);
            matches.truncate(1);
        }
        match matches.as_slice() {
            [fallback] => repairs.push((index.0 + 1, *fallback)),
            [] => {}
            _ => {
                return Err(format!(
                    "ambiguous COFF WeakExternal fallback for `{name}` in {}",
                    path.display()
                ));
            }
        }
    }
    let symbol_offset = coff.coff_header().pointer_to_symbol_table() as usize;
    drop(coff);
    for (aux_index, fallback_index) in repairs {
        let offset = symbol_offset + aux_index * object::pe::IMAGE_SIZEOF_SYMBOL;
        let end = offset + 4;
        if end > bytes.len() {
            return Err(format!("invalid COFF WeakExternal aux index in {}", path.display()));
        }
        bytes[offset..end].copy_from_slice(&(fallback_index as u32).to_le_bytes());
    }
    std::fs::write(path, bytes)
        .map_err(|err| format!("failed to repair COFF closure {}: {err}", path.display()))
}

/// Weak references that nothing in the object defines (absolute-zero
/// fallback). llvm-nm prints them as `W`, but they are not definitions: they
/// must neither be localized nor counted as capsule globals.
fn coff_absent_weak_references(path: &Path) -> Result<BTreeSet<String>, String> {
    use object::read::coff::{CoffFile, CoffHeader, ImageSymbol};

    let bytes = std::fs::read(path)
        .map_err(|err| format!("failed to read COFF object {}: {err}", path.display()))?;
    let coff: CoffFile<'_> = CoffFile::parse(&*bytes)
        .map_err(|err| format!("failed to parse COFF object {}: {err}", path.display()))?;
    let table = coff.coff_symbol_table();
    let strings = table.strings();
    let primary_indices: BTreeSet<usize> = table.iter().map(|(index, _)| index.0).collect();
    let mut absent = BTreeSet::new();
    for (index, symbol) in table.iter() {
        if symbol.storage_class() != object::pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL
            || symbol.section_number() != object::pe::IMAGE_SYM_UNDEFINED
            || symbol.number_of_aux_symbols() == 0
        {
            continue;
        }
        let aux = table
            .get::<object::pe::ImageAuxSymbolWeak>(index, 1)
            .map_err(|err| format!("invalid COFF WeakExternal aux record: {err}"))?;
        let fallback_index = aux.weak_default_sym_index.get(object::LittleEndian) as usize;
        if !primary_indices.contains(&fallback_index) {
            continue; // diagnosed by the weak-alias passes
        }
        let fallback = table
            .symbol(object::SymbolIndex(fallback_index))
            .map_err(|err| format!("invalid COFF WeakExternal fallback: {err}"))?;
        if fallback.section_number() == object::pe::IMAGE_SYM_ABSOLUTE
            && fallback.value.get(object::LittleEndian) == 0
        {
            if let Ok(name) = symbol.name(strings) {
                if let Ok(name) = std::str::from_utf8(name) {
                    absent.insert(name.to_string());
                }
            }
        }
    }
    Ok(absent)
}

fn coff_defined_weak_symbols(path: &Path) -> Result<BTreeSet<String>, String> {
    use object::read::coff::{CoffFile, CoffHeader, ImageSymbol};

    let bytes = std::fs::read(path)
        .map_err(|err| format!("failed to read COFF object {}: {err}", path.display()))?;
    let coff: CoffFile<'_> = CoffFile::parse(&*bytes)
        .map_err(|err| format!("failed to parse COFF object {}: {err}", path.display()))?;
    let table = coff.coff_symbol_table();
    let strings = table.strings();
    let primary_indices: BTreeSet<usize> = table.iter().map(|(index, _)| index.0).collect();
    let section_count = coff.coff_header().number_of_sections() as i32;
    let mut weak = BTreeSet::new();
    for (index, symbol) in table.iter() {
        if symbol.storage_class() != object::pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            continue;
        }
        let defined = if (1..=section_count).contains(&symbol.section_number()) {
            return Err("COFF WeakExternal must be an undefined alias with a fallback auxiliary record".into());
        } else if symbol.number_of_aux_symbols() > 0 {
            let aux = table
                .get::<object::pe::ImageAuxSymbolWeak>(index, 1)
                .map_err(|err| format!("invalid COFF WeakExternal aux record: {err}"))?;
            let fallback_index = aux.weak_default_sym_index.get(object::LittleEndian) as usize;
            if !primary_indices.contains(&fallback_index) {
                return Err(format!(
                    "COFF WeakExternal fallback index {fallback_index} is not a primary symbol"
                ));
            }
            let fallback = table
                .symbol(object::SymbolIndex(fallback_index))
                .map_err(|err| format!("invalid COFF WeakExternal fallback: {err}"))?;
            (1..=section_count).contains(&fallback.section_number())
        } else {
            false
        };
        if defined {
            if let Ok(name) = symbol.name(strings) {
                if let Ok(name) = std::str::from_utf8(name) {
                    weak.insert(name.to_string());
                }
            }
        }
    }
    Ok(weak)
}

fn canonical_archive_symbol(symbol: &str) -> &str {
    #[cfg(target_os = "macos")]
    {
        symbol.strip_prefix('_').unwrap_or(symbol)
    }
    #[cfg(not(target_os = "macos"))]
    {
        symbol
    }
}

/// Global symbols DEFINED WEAK (`nm` kinds `W`/`V`) in an archive or object.
/// A weak definition is overridable by any strong one at the final link, which
/// is how runtime_memtrack.c's rt_heap_* fallbacks yield to the Rust runtime
/// accounting (93e0b028ffb). `archive_global_symbols` counts these as defined.
pub(super) fn archive_weak_global_symbols(path: &Path) -> Result<BTreeSet<String>, String> {
    archive_weak_global_symbols_with_nm(path, None)
}

fn archive_weak_global_symbols_with_nm(path: &Path, nm: Option<&str>) -> Result<BTreeSet<String>, String> {
    // Mach-O weak definitions appear as T in the one-letter nm output. Read
    // their explicit flags; an undefined weak reference is not an owner.
    let macho = cfg!(target_os = "macos");
    let output = {
        let mut cmd = match nm {
            Some(tool) => std::process::Command::new(tool),
            None => nm_command()?,
        };
        cmd.arg("-g").arg(if macho { "-m" } else { "-p" });
        cmd.arg(external_tool_path(path)).output()
    }
    .map_err(|err| format!("failed to inspect archive {}: {err}", path.display()))?;
    if !output.status.success() {
        return Err(format!(
            "failed to inspect archive {}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(parse_archive_weak_global_symbols(&String::from_utf8_lossy(&output.stdout), macho))
}

pub(super) fn parse_archive_weak_global_symbols(output: &str, macho: bool) -> BTreeSet<String> {
    let mut weak = BTreeSet::new();
    for line in output.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if macho {
            // LLVM bitcode definitions use dashes until link. Undefined weak
            // references still carry an explicit (undefined) section.
            let has_address = fields.first().is_some_and(|address| {
                address.bytes().all(|byte| byte.is_ascii_hexdigit())
                    || matches!(*address, "--------" | "----------------")
            });
            if fields.len() < 5
                || !has_address
                || !fields[1].starts_with('(')
                || !fields[1].ends_with(')')
                || fields[1] == "(undefined)"
            {
                continue;
            }
            let mut flags = &fields[2..];
            if flags.starts_with(&["[referenced", "dynamically]"]) {
                flags = &flags[2..];
            }
            if !flags.starts_with(&["weak", "external"]) {
                continue;
            }
            flags = &flags[2..];
            if flags.starts_with(&["automatically", "hidden"]) {
                flags = &flags[2..];
            }
            loop {
                let annotation_len = if flags.starts_with(&["[no", "dead", "strip]"]) {
                    3
                } else if flags.starts_with(&["[symbol", "resolver]"])
                    || flags.starts_with(&["[alt", "entry]"])
                    || flags.starts_with(&["[cold", "func]"])
                {
                    2
                } else if flags.starts_with(&["[Thumb]"]) {
                    1
                } else {
                    break;
                };
                flags = &flags[annotation_len..];
            }
            let name = match flags {
                [name] if !name.starts_with('[') => *name,
                _ => continue,
            };
            weak.insert(name.to_string());
            continue;
        }
        let (kind, name) = match fields.as_slice() {
            [kind, name] if kind.len() == 1 => (*kind, *name),
            [_address, kind, name] if kind.len() == 1 => (*kind, *name),
            _ => continue,
        };
        if matches!(kind, "W" | "V") {
            weak.insert(name.to_string());
        }
    }
    weak
}

pub(super) fn archive_global_symbols(path: &Path) -> Result<(BTreeMap<String, usize>, BTreeSet<String>), String> {
    let output = nm_command()?
        .arg("-g")
        .arg("-p")
        .arg(external_tool_path(path))
        .output()
        .map_err(|err| format!("failed to inspect archive {}: {err}", path.display()))?;
    if !output.status.success() {
        return Err(format!(
            "failed to inspect archive {}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }

    let mut defined = BTreeMap::new();
    let mut undefined = BTreeSet::new();
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let (kind, name) = match fields.as_slice() {
            [kind, name] if kind.len() == 1 => (*kind, *name),
            [_address, kind, name] if kind.len() == 1 => (*kind, *name),
            _ => continue,
        };
        if matches!(kind, "U" | "w" | "v") {
            undefined.insert(name.to_string());
        } else {
            *defined.entry(name.to_string()).or_insert(0) += 1;
        }
    }
    Ok((defined, undefined))
}

fn forbidden_archive_sections(path: &Path) -> Result<Vec<&'static str>, String> {
    let tool = find_objdump_tool().ok_or_else(|| {
        format!(
            "cannot verify constructor removal from {}: no objdump/readelf tool found",
            path.display()
        )
    })?;
    let output = if tool.contains("readelf") {
        std::process::Command::new(&tool).arg("-S").arg(path).output()
    } else {
        std::process::Command::new(&tool).arg("-h").arg(path).output()
    }
    .map_err(|err| format!("failed to inspect sections in {}: {err}", path.display()))?;
    if !output.status.success() {
        return Err(format!(
            "failed to inspect sections in {}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    Ok([
        ".init_array",
        ".ctors",
        ".fini_array",
        ".dtors",
        "__mod_init_func",
        "__mod_term_func",
    ]
    .into_iter()
    .filter(|section| stdout.contains(section))
    .collect())
}

#[derive(Clone, Copy)]
enum Stage4CliCUndefinedPolicy {
    Time,
    Sqlite,
}

struct Stage4CliCProviderSpec {
    source: &'static str,
    archive: &'static str,
    definitions: &'static [&'static str],
    undefined: Stage4CliCUndefinedPolicy,
}

// Stage4's C time provider is a THIN ABI SHIM only: a hosted clock plus the
// bounded thread-local progress slots. Calendar arithmetic and progress policy
// are owned by `std.common.time_utils` in pure Simple (fa170a1350d
// "refactor(runtime): move timestamp policy to Simple"), and the C bodies for
// rt_timestamp_* / rt_progress_{init,reset,get_elapsed_seconds} survive ONLY
// inside `#ifdef SIMPLE_BOOTSTRAP_TIMESTAMP_COMPAT` in
// src/runtime/runtime_timestamp.c -- a macro defined in exactly one place
// (src/compiler_rust/runtime/build.rs) for the Rust seed's cdylib, which cannot
// link Pure Simple modules. Stage4 never defines it, so expecting those 12
// names here asserted a duplicate policy provider that the architecture
// deliberately removed.
//
// fa170a1350d corrected this list to the 6 shim symbols; 929de773c88 (#150,
// "fix(windows): native-build works end to end") reintroduced the pre-refactor
// 14 as a stale-snapshot clobber -- it never touched runtime_timestamp.c and
// added no replacement Windows provider, so this is a revert, not a redesign.
//
// Restored 2026-09-06 after bcc52735edb (a stale "Merge remote-tracking branch
// 'origin/main' into HEAD" in the PR #261 lineage) rewound 0e3bf3f535a (#273)
// and reinstated the pre-refactor 14 for a THIRD time.
const STAGE4_C_TIME_DEFINITIONS: &[&str] = &[
    "rt_progress_clock_now_nanos",
    "rt_progress_tls_clear",
    "rt_progress_tls_is_initialized",
    "rt_progress_tls_start_nanos",
    "rt_progress_tls_store_start_nanos",
    "rt_time_now_seconds_f64",
];

const STAGE4_C_SQLITE_DEFINITIONS: &[&str] = &[
    // The same provider source exports this version probe for the demand-load
    // bridge; retain it in the exact static archive contract as well.
    "spl_sqlite_provider_abi_version_v1",
    "rt_sqlite_begin",
    "rt_sqlite_bind_float",
    "rt_sqlite_bind_int",
    "rt_sqlite_bind_null",
    "rt_sqlite_bind_text",
    "rt_sqlite_changes",
    "rt_sqlite_close",
    "rt_sqlite_column_count",
    "rt_sqlite_column_float",
    "rt_sqlite_column_int",
    "rt_sqlite_column_name",
    "rt_sqlite_column_text",
    "rt_sqlite_column_type",
    "rt_sqlite_commit",
    "rt_sqlite_error_message",
    "rt_sqlite_execute",
    "rt_sqlite_execute_batch",
    "rt_sqlite_finalize",
    "rt_sqlite_last_insert_rowid",
    "rt_sqlite_open",
    "rt_sqlite_open_memory",
    "rt_sqlite_prepare",
    "rt_sqlite_query",
    "rt_sqlite_query_done",
    "rt_sqlite_query_next",
    "rt_sqlite_reset",
    "rt_sqlite_rollback",
];

const STAGE4_C_TIME_UNDEFINED: &[&str] = &["clock_gettime"];

/// Undefined symbols a provider MAY carry without being required to.
///
/// `_tlv_bootstrap` is emitted by clang into any Mach-O object that declares a
/// thread-local — `runtime_timestamp.c:15` defines `RT_TIME_THREAD_LOCAL` as
/// `_Thread_local`, so every macOS build of that provider references it. It is
/// resolved by dyld/libSystem, never by us. It cannot appear in an ELF object,
/// so permitting it unconditionally weakens nothing on Linux while unblocking
/// the Stage-4 link on Apple targets. Membership here only removes a symbol
/// from `unexpected_undefined`; it is never treated as required, so a provider
/// that does not reference it still validates.
const STAGE4_C_PERMITTED_UNDEFINED: &[&str] = &["_tlv_bootstrap"];

const STAGE4_C_SQLITE_UNDEFINED: &[&str] = &[
    // NUL-terminating copies (commit 8d04ee87582) allocate with malloc/free and
    // need the string length; sqlite reads past the end without them.
    "free",
    "malloc",
    "rt_string_data",
    "rt_string_len",
    "rt_string_new",
    "sqlite3_bind_double",
    "sqlite3_bind_int64",
    "sqlite3_bind_null",
    "sqlite3_bind_text",
    "sqlite3_changes",
    "sqlite3_close",
    "sqlite3_column_count",
    "sqlite3_column_double",
    "sqlite3_column_int64",
    "sqlite3_column_name",
    "sqlite3_column_text",
    "sqlite3_column_type",
    "sqlite3_errmsg",
    "sqlite3_exec",
    "sqlite3_finalize",
    "sqlite3_free",
    "sqlite3_last_insert_rowid",
    "sqlite3_open",
    "sqlite3_prepare_v2",
    "sqlite3_reset",
    "sqlite3_step",
];

const STAGE4_C_PROVIDER_SPECS: &[Stage4CliCProviderSpec] = &[
    Stage4CliCProviderSpec {
        source: "runtime_timestamp.c",
        archive: "libsimple_stage4_time.a",
        definitions: STAGE4_C_TIME_DEFINITIONS,
        undefined: Stage4CliCUndefinedPolicy::Time,
    },
    Stage4CliCProviderSpec {
        source: "runtime_sqlite.c",
        archive: "libsimple_stage4_sqlite.a",
        definitions: STAGE4_C_SQLITE_DEFINITIONS,
        undefined: Stage4CliCUndefinedPolicy::Sqlite,
    },
];

fn stage4_cli_c_expected_undefined(policy: Stage4CliCUndefinedPolicy) -> &'static [&'static str] {
    match policy {
        Stage4CliCUndefinedPolicy::Time => STAGE4_C_TIME_UNDEFINED,
        Stage4CliCUndefinedPolicy::Sqlite => STAGE4_C_SQLITE_UNDEFINED,
    }
}

fn stage4_cli_c_provider_spec(source: &str) -> Option<&'static Stage4CliCProviderSpec> {
    STAGE4_C_PROVIDER_SPECS.iter().find(|spec| spec.source == source)
}

fn validate_stage4_cli_c_provider_archive(
    path: &Path,
    spec: &Stage4CliCProviderSpec,
) -> Result<BTreeSet<String>, String> {
    let forbidden_sections = forbidden_archive_sections(path)?;
    if !forbidden_sections.is_empty() {
        return Err(format!(
            "Stage4 C provider {} retained constructor/destructor sections: {}",
            path.display(),
            forbidden_sections.join(", ")
        ));
    }

    let (raw_defined, raw_undefined) = archive_global_symbols(path)?;
    let mut defined = BTreeMap::new();
    for (symbol, count) in raw_defined {
        *defined
            .entry(canonical_archive_symbol(&symbol).to_string())
            .or_insert(0usize) += count;
    }
    let expected: BTreeSet<String> = spec.definitions.iter().map(|symbol| (*symbol).to_string()).collect();
    let actual: BTreeSet<String> = defined.keys().cloned().collect();
    let missing: Vec<&str> = expected.difference(&actual).map(String::as_str).collect();
    let unexpected: Vec<&str> = actual.difference(&expected).map(String::as_str).collect();
    let duplicates: Vec<String> = defined
        .iter()
        .filter(|(_, count)| **count != 1)
        .map(|(symbol, count)| format!("{symbol} ({count})"))
        .collect();
    let actual_undefined: BTreeSet<String> = raw_undefined
        .iter()
        .map(|symbol| canonical_archive_symbol(symbol))
        .map(ToOwned::to_owned)
        .collect();
    let expected_undefined: BTreeSet<String> = stage4_cli_c_expected_undefined(spec.undefined)
        .iter()
        .map(|symbol| (*symbol).to_string())
        .collect();
    let missing_undefined: Vec<&str> = expected_undefined
        .difference(&actual_undefined)
        .map(String::as_str)
        .collect();
    let unexpected_undefined: Vec<&str> = actual_undefined
        .difference(&expected_undefined)
        .map(String::as_str)
        .filter(|symbol| !STAGE4_C_PERMITTED_UNDEFINED.contains(symbol))
        .collect();
    if !missing.is_empty()
        || !unexpected.is_empty()
        || !duplicates.is_empty()
        || !missing_undefined.is_empty()
        || !unexpected_undefined.is_empty()
    {
        return Err(format!(
            "invalid Stage4 C provider {}: missing definitions [{}]; unexpected definitions [{}]; non-single definitions [{}]; missing undefined [{}]; unexpected undefined [{}]",
            path.display(),
            missing.join(", "),
            unexpected.join(", "),
            duplicates.join(", "),
            missing_undefined.join(", "),
            unexpected_undefined.join(", ")
        ));
    }
    Ok(actual)
}

#[cfg(test)]
pub(super) fn validate_stage4_cli_c_provider_archive_contract(path: &Path, source: &str) -> Result<(), String> {
    let spec =
        stage4_cli_c_provider_spec(source).ok_or_else(|| format!("unknown Stage4 C provider source {source}"))?;
    validate_stage4_cli_c_provider_archive(path, spec).map(|_| ())
}

fn archive_definition_owners(archives: &[(&str, &Path)]) -> Result<BTreeMap<String, String>, String> {
    let mut owners = BTreeMap::<String, String>::new();
    // Core-C fallbacks are weak by design (runtime_native.c SPL_CORE_C_WEAK:
    // "Full hosted builds provide stronger implementations"), so a strong
    // provider definition overrides them at link time. Only that pairing is
    // admitted; any other overlap stays fatal.
    let mut weak_core = BTreeSet::<String>::new();
    for (label, archive) in archives {
        // Providers must arrive constructor-free (validate_stage4_cli_c_provider_archive
        // enforces the same on each one). The CORE is different: it is the whole C
        // runtime, and its constructors are DISCARDED by the projection step
        // (`objcopy --remove-section=.init_array/.ctors/...` in
        // project_stage4_archive_closure), whose output is re-checked. Rejecting
        // them here made every capsule build fail on a core that the projection
        // was designed to sanitize (test_stage4_runtime_capsule_keeps_only_requested_globals).
        let forbidden_sections = if *label == "core" {
            Vec::new()
        } else {
            forbidden_archive_sections(archive)?
        };
        if !forbidden_sections.is_empty() {
            return Err(format!(
                "Stage4 archive {label} retained constructor/destructor sections: {}",
                forbidden_sections.join(", ")
            ));
        }
        let (defined, _) = archive_global_symbols(archive)?;
        if defined.is_empty() {
            return Err(format!("Stage4 archive {label} defines no global symbols"));
        }
        let weak = archive_weak_global_symbols(archive)?;
        for (raw_symbol, count) in defined {
            let symbol = canonical_archive_symbol(&raw_symbol).to_string();
            if count != 1 {
                return Err(format!("Stage4 archive {label} defines `{symbol}` {count} times"));
            }
            let is_weak = weak.contains(&raw_symbol);
            if let Some(first_owner) = owners.insert(symbol.clone(), (*label).to_string()) {
                if !is_weak && weak_core.remove(&symbol) {
                    continue;
                }
                return Err(format!(
                    "Stage4 archive overlap: `{symbol}` is defined by both {first_owner} and {label}"
                ));
            }
            if *label == "core" && is_weak {
                weak_core.insert(symbol);
            }
        }
    }
    Ok(owners)
}

fn validate_archive_definition_disjointness(archives: &[(&str, &Path)]) -> Result<(), String> {
    archive_definition_owners(archives).map(|_| ())
}

pub(super) fn validate_requested_symbol_owners(
    archives: &[(&str, &Path)],
    requested_symbols: &[&str],
) -> Result<BTreeMap<String, String>, String> {
    let requested = requested_symbols.iter().copied().collect::<BTreeSet<_>>();
    if requested.is_empty() {
        return Err("Stage4 requested symbol set is empty".to_string());
    }
    let all_owners = archive_definition_owners(archives)?;
    let mut requested_owners = BTreeMap::new();
    let mut missing = Vec::new();
    for symbol in requested {
        if let Some(owner) = all_owners.get(symbol) {
            requested_owners.insert(symbol.to_string(), owner.clone());
        } else {
            missing.push(symbol);
        }
    }
    if !missing.is_empty() {
        return Err(format!(
            "Stage4 requested symbols have no archive owner: {}",
            missing.join(", ")
        ));
    }
    Ok(requested_owners)
}

fn stage4_system_library_path(cc: &str, name: &str) -> Result<PathBuf, String> {
    let output = std::process::Command::new(cc)
        .arg(format!("-print-file-name={name}"))
        .output()
        .map_err(|err| format!("failed to ask target compiler {cc} for {name}: {err}"))?;
    if !output.status.success() {
        return Err(format!(
            "target compiler {cc} failed to resolve {name}: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let path = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    if path.as_os_str().is_empty() || path.as_path() == Path::new(name) || !path.is_file() {
        return Err(format!("target compiler {cc} did not resolve {name}"));
    }
    Ok(path)
}

fn stage4_shared_library_definitions(path: &Path) -> Result<BTreeSet<String>, String> {
    let output = nm_command()?
        .arg("-D")
        .arg("-g")
        .arg("--defined-only")
        .arg(external_tool_path(path))
        .output()
        .map_err(|err| format!("failed to inspect system library {}: {err}", path.display()))?;
    if !output.status.success() {
        return Err(format!(
            "failed to inspect system library {}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let mut definitions = BTreeSet::new();
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() < 2 || fields[fields.len() - 2].len() != 1 {
            continue;
        }
        let symbol = canonical_archive_symbol(fields[fields.len() - 1])
            .split('@')
            .next()
            .unwrap_or_default();
        if !symbol.is_empty() {
            definitions.insert(symbol.to_string());
        }
    }
    if definitions.is_empty() {
        return Err(format!(
            "system library {} exposes no readable definitions",
            path.display()
        ));
    }
    Ok(definitions)
}

fn stage4_static_library_definitions(path: &Path) -> Result<BTreeSet<String>, String> {
    let forbidden_sections = forbidden_archive_sections(path)?;
    if !forbidden_sections.is_empty() {
        return Err(format!(
            "static system library {} retained constructor/destructor sections: {}",
            path.display(),
            forbidden_sections.join(", ")
        ));
    }
    let (raw_defined, _) = archive_global_symbols(path)?;
    let duplicates: Vec<&str> = raw_defined
        .iter()
        .filter(|(_, count)| **count != 1)
        .map(|(symbol, _)| symbol.as_str())
        .collect();
    if !duplicates.is_empty() {
        return Err(format!(
            "static system library {} has duplicate global definitions: {}",
            path.display(),
            duplicates.join(", ")
        ));
    }
    let definitions: BTreeSet<String> = raw_defined
        .keys()
        .map(|symbol| {
            canonical_archive_symbol(symbol)
                .split('@')
                .next()
                .unwrap_or_default()
                .to_string()
        })
        .filter(|symbol| !symbol.is_empty())
        .collect();
    if definitions.is_empty() {
        return Err(format!(
            "static system library {} defines no global symbols",
            path.display()
        ));
    }
    Ok(definitions)
}

fn resolve_stage4_system_library(cc: &str, candidates: &[(&str, bool)]) -> Result<(PathBuf, BTreeSet<String>), String> {
    let mut failures: Vec<String> = Vec::new();
    for (name, shared) in candidates {
        let result = (|| {
            let path = stage4_system_library_path(cc, name)?;
            let definitions = if *shared {
                stage4_shared_library_definitions(&path)?
            } else {
                stage4_static_library_definitions(&path)?
            };
            Ok((path, definitions))
        })();
        match result {
            Ok(library) => return Ok(library),
            Err(error) => failures.push(error),
        }
    }
    Err(format!(
        "cannot resolve a clean Stage4 system library: {}",
        failures.join("; ")
    ))
}

fn validate_stage4_system_library_ownership(
    archive: &Path,
    spec: &Stage4CliCProviderSpec,
    library: &Path,
    library_definitions: &BTreeSet<String>,
) -> Result<(), String> {
    let (_, undefined) = archive_global_symbols(archive)?;
    let system_undefined: Vec<&str> = undefined
        .iter()
        .map(|symbol| canonical_archive_symbol(symbol))
        .filter(|symbol| {
            // libc always links; the rt_* names are the Simple runtime's, so
            // neither is expected to be defined by the system library.
            !matches!(*symbol, "free" | "malloc")
                && !(matches!(spec.undefined, Stage4CliCUndefinedPolicy::Sqlite)
                    && matches!(*symbol, "rt_string_data" | "rt_string_len" | "rt_string_new"))
        })
        .collect();
    let missing: Vec<&str> = system_undefined
        .iter()
        .copied()
        .filter(|symbol| !library_definitions.contains(*symbol))
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "Stage4 C provider {} has undefined symbols not owned by {}: {}",
            spec.source,
            library.display(),
            missing.join(", ")
        ));
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn validate_stage4_macos_system_ownership(archives: &[PathBuf], cc: &str, build_dir: &Path) -> Result<(), String> {
    for (archive, spec) in archives.iter().zip(STAGE4_C_PROVIDER_SPECS) {
        let probe = build_dir.join(format!("{}.system-owner.dylib", spec.source));
        let mut command = std::process::Command::new(cc);
        command
            .arg("-dynamiclib")
            .arg("-Wl,-undefined,error")
            .arg(format!("-Wl,-force_load,{}", archive.display()));
        if matches!(spec.undefined, Stage4CliCUndefinedPolicy::Sqlite) {
            // These three ABI names are deliberately owned by the adjacent
            // core-C capsule; every remaining undefined must resolve through
            // the macOS SDK's SQLite/System libraries in this strict probe.
            // The set must stay in step with STAGE4_C_SQLITE_UNDEFINED and with
            // validate_stage4_system_library_ownership, which both already list
            // all three. `_rt_string_len` was missing here, so `_borrow_string`
            // in runtime_sqlite.o failed this probe on every macOS Stage-4 link.
            command
                .arg("-Wl,-U,_rt_string_data")
                .arg("-Wl,-U,_rt_string_len")
                .arg("-Wl,-U,_rt_string_new")
                .arg("-lsqlite3");
        }
        let output = command.arg("-o").arg(&probe).output().map_err(|err| {
            format!(
                "failed to execute macOS Stage4 system-owner probe for {}: {err}",
                spec.source
            )
        })?;
        let _ = std::fs::remove_file(&probe);
        if !output.status.success() {
            return Err(format!(
                "macOS Stage4 system-owner probe failed for {}: {}",
                spec.source,
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
    }
    Ok(())
}

/// Validate only ABI disjointness for the staged Stage4 C components.
///
/// This deliberately does not select the components or prove that their
/// exports satisfy a complete native-build provider manifest.
pub(crate) fn validate_stage4_cli_c_provider_archive_disjointness(
    core_archive: &Path,
    compiler_archive: &Path,
    provider_archives: &[PathBuf],
) -> Result<(), String> {
    if provider_archives.len() != STAGE4_C_PROVIDER_SPECS.len() {
        return Err(format!(
            "Stage4 C provider disjointness requires exactly {} providers (found {})",
            STAGE4_C_PROVIDER_SPECS.len(),
            provider_archives.len()
        ));
    }
    for (provider, spec) in provider_archives.iter().zip(STAGE4_C_PROVIDER_SPECS) {
        validate_stage4_cli_c_provider_archive(provider, spec)?;
    }
    let (core_defined, _) = archive_global_symbols(core_archive)?;
    for core_symbol in ["rt_string_data", "rt_string_new"] {
        let count: usize = core_defined
            .iter()
            .filter(|(symbol, _)| canonical_archive_symbol(symbol) == core_symbol)
            .map(|(_, count)| *count)
            .sum();
        if count != 1 {
            return Err(format!(
                "Stage4 core must own `{core_symbol}` exactly once for the SQLite provider (found {count})"
            ));
        }
    }
    let mut archives = vec![("core", core_archive), ("compiler", compiler_archive)];
    for (index, provider) in provider_archives.iter().enumerate() {
        archives.push((
            STAGE4_C_PROVIDER_SPECS
                .get(index)
                .map_or("provider", |spec| spec.source),
            provider,
        ));
    }
    validate_archive_definition_disjointness(&archives)
}

/// Build the native host Stage4 C provider components.
///
/// Callers must separately validate requested-owner completeness before these
/// archives may be selected for a link.
pub(crate) fn build_stage4_cli_c_provider_archives(build_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let target = effective_target();
    let native_linux = cfg!(all(target_os = "linux", target_env = "gnu"))
        && target.os == simple_common::target::TargetOS::Linux
        && target.is_host();
    let native_macos =
        cfg!(target_os = "macos") && target.os == simple_common::target::TargetOS::MacOS && target.is_host();
    if !native_linux && !native_macos {
        return Err("Stage4 C provider archives currently require a native GNU/Linux or macOS host target".to_string());
    }
    let runtime_root = find_core_c_runtime_source_root()
        .ok_or_else(|| "cannot locate src/runtime for Stage4 C providers".to_string())?;
    std::fs::create_dir_all(build_dir).map_err(|err| {
        format!(
            "failed to create Stage4 C provider directory {}: {err}",
            build_dir.display()
        )
    })?;
    let cc = target_c_compiler(target);
    let ar = find_archive_tool()?;
    let riscv_vector = std::env::var("SIMPLE_RUNTIME_RISCV64_VECTOR").ok().as_deref() == Some("1");
    let mut archives = Vec::new();

    for spec in STAGE4_C_PROVIDER_SPECS {
        let object = build_dir.join(format!(
            "{}.{}",
            spec.source.trim_end_matches(".c"),
            host_object_extension()
        ));
        let archive = build_dir.join(spec.archive);
        let _ = std::fs::remove_file(&object);
        let _ = std::fs::remove_file(&archive);
        let compile = std::process::Command::new(&cc)
            .arg("-c")
            .arg("-Os")
            .arg("-ffunction-sections")
            .arg("-fdata-sections")
            .arg("-fno-unwind-tables")
            .arg("-fno-asynchronous-unwind-tables")
            .arg("-fno-stack-protector")
            .arg("-fno-builtin")
            .arg("-fPIC")
            .arg("-std=gnu11")
            .args(msvc_c11_atomics_flags(&cc))
            .args(core_c_target_flags(target, &cc, spec.source, riscv_vector))
            .arg(format!("-I{}", runtime_root.display()))
            .arg(format!("-I{}", runtime_root.join("platform").display()))
            .arg(runtime_root.join(spec.source))
            .arg("-o")
            .arg(&object)
            .output()
            .map_err(|err| format!("failed to compile Stage4 C provider {} with {cc}: {err}", spec.source))?;
        if !compile.status.success() {
            return Err(format!(
                "failed to compile Stage4 C provider {}: {}",
                spec.source,
                String::from_utf8_lossy(&compile.stderr).trim()
            ));
        }
        validate_stage4_cli_c_provider_archive(&object, spec)?;

        let archived = archive_create_command(&ar, &archive, std::slice::from_ref(&object), false, true)
            .output()
            .map_err(|err| format!("failed to execute deterministic archive tool {ar}: {err}"))?;
        if !archived.status.success() {
            return Err(format!(
                "failed to create deterministic Stage4 C provider archive {}: {}",
                archive.display(),
                String::from_utf8_lossy(&archived.stderr).trim()
            ));
        }
        let members = archive_list_command(&ar, &archive).output().map_err(|err| {
            format!(
                "failed to inspect Stage4 C provider archive {}: {err}",
                archive.display()
            )
        })?;
        let member_stdout = String::from_utf8_lossy(&members.stdout);
        let actual_members: Vec<&str> = member_stdout
            .lines()
            .map(str::trim)
            .filter(|member| !member.is_empty())
            .collect();
        let expected_member = object.file_name().and_then(|name| name.to_str()).unwrap_or_default();
        if !members.status.success() || actual_members != [expected_member] {
            return Err(format!(
                "Stage4 C provider archive {} must contain exactly {} (found {})",
                archive.display(),
                expected_member,
                actual_members.join(", ")
            ));
        }
        validate_stage4_cli_c_provider_archive(&archive, spec)?;
        archives.push(archive);
    }

    let labeled: Vec<(&str, &Path)> = STAGE4_C_PROVIDER_SPECS
        .iter()
        .zip(archives.iter())
        .map(|(spec, archive)| (spec.source, archive.as_path()))
        .collect();
    validate_archive_definition_disjointness(&labeled)?;

    if native_linux {
        let (libc, libc_definitions) = resolve_stage4_system_library(&cc, &[("libc.so.6", true)])?;
        let (sqlite, sqlite_definitions) =
            resolve_stage4_system_library(&cc, &[("libsqlite3.so", true), ("libsqlite3.a", false)])?;
        validate_stage4_system_library_ownership(&archives[0], &STAGE4_C_PROVIDER_SPECS[0], &libc, &libc_definitions)?;
        validate_stage4_system_library_ownership(
            &archives[1],
            &STAGE4_C_PROVIDER_SPECS[1],
            &sqlite,
            &sqlite_definitions,
        )?;
    }
    #[cfg(target_os = "macos")]
    if native_macos {
        validate_stage4_macos_system_ownership(&archives, &cc, build_dir)?;
    }
    Ok(archives)
}

/// Project the exact Stage-4 runtime/provider closure needed by a CLI entry.
///
/// Requested symbols remain global; every other retained definition is local.
/// The result is a deterministic single-member archive with no runtime ABI
/// dependency left unresolved.
pub(crate) fn build_stage4_runtime_capsule_archive(
    core_archive: &Path,
    provider_archives: &[PathBuf],
    requested_symbols: &[String],
    temp_dir: &Path,
) -> Result<PathBuf, String> {
    if provider_archives.len() != STAGE4_C_PROVIDER_SPECS.len() {
        return Err(format!(
            "Stage4 runtime capsule requires exactly {} C providers (found {})",
            STAGE4_C_PROVIDER_SPECS.len(),
            provider_archives.len()
        ));
    }
    for (provider, spec) in provider_archives.iter().zip(STAGE4_C_PROVIDER_SPECS) {
        validate_stage4_cli_c_provider_archive(provider, spec)?;
    }
    let inputs: Vec<(&str, &Path)> = std::iter::once(("core", core_archive))
        .chain(
            STAGE4_C_PROVIDER_SPECS
                .iter()
                .zip(provider_archives)
                .map(|(spec, archive)| (spec.source, archive.as_path())),
        )
        .collect();
    validate_archive_definition_disjointness(&inputs)?;
    project_stage4_archive_closure(
        &inputs.iter().map(|(_, archive)| *archive).collect::<Vec<_>>(),
        requested_symbols,
        &[],
        temp_dir,
        "stage4_runtime_capsule",
    )
}

/// Project the requested Rust runtime exports without exposing the rlib's
/// remaining global ABI. Allowed runtime externals must be supplied by the
/// adjacent exact Stage-4 capsules.
fn stage4_rust_runtime_projection_roots(
    defined: &BTreeMap<String, usize>,
    requested: &[String],
) -> Result<Vec<String>, String> {
    const THREAD_PACKING_HOOK: &str = "simple_note_user_threads_started";
    let hook_definitions: usize = defined.iter()
        .filter(|(name, _)| canonical_archive_symbol(name) == THREAD_PACKING_HOOK)
        .map(|(_, count)| *count).sum();
    // These two real Rust providers can pack tagged arrays in place. A
    // synthetic projection with no packing providers needs no callback, but
    // an incomplete real provider must fail rather than lose thread safety.
    let packs_arrays = defined.keys().any(|name| matches!(canonical_archive_symbol(name),
        "rt_typed_words_i64_set" | "rt_typed_words_i64_push"));
    if (packs_arrays || hook_definitions != 0) && hook_definitions != 1 {
        return Err(format!("Stage4 Rust array-packing owner requires exactly one {THREAD_PACKING_HOOK} definition; found {hook_definitions}"));
    }
    let mut roots = requested.to_vec();
    if hook_definitions == 1 && !roots.iter().any(|name| name == THREAD_PACKING_HOOK) {
        roots.push(THREAD_PACKING_HOOK.to_string());
    }
    Ok(roots)
}

pub(crate) fn build_stage4_rust_runtime_projection_archive(
    rust_runtime_archive: &Path,
    requested_symbols: &[String],
    allowed_external_runtime_symbols: &[String],
    temp_dir: &Path,
) -> Result<PathBuf, String> {
    // A live entry may need only the compiler backfill and core-C providers.
    // In that case there are no Rust runtime roots to project. Keep an empty
    // archive in the final link so any missed dependency still fails there.
    if requested_symbols.is_empty() {
        if let Some(symbol) = allowed_external_runtime_symbols
            .iter()
            .find(|symbol| !symbol.starts_with("rt_") && !symbol.starts_with("spl_"))
        {
            return Err(format!("Stage4 allowed external `{symbol}` is not a runtime ABI symbol"));
        }
        std::fs::create_dir_all(temp_dir)
            .map_err(|err| format!("create empty Stage4 Rust runtime capsule directory: {err}"))?;
        let output = temp_dir.join("libsimple_stage4_rust_runtime.a");
        let _ = std::fs::remove_file(&output);
        let ar = find_archive_tool()?;
        let created = archive_create_command(&ar, &output, &[], false, true)
            .output()
            .map_err(|err| format!("execute empty Stage4 Rust runtime archive tool {ar}: {err}"))?;
        if !created.status.success() {
            return Err(format!(
                "create empty Stage4 Rust runtime capsule: {}",
                String::from_utf8_lossy(&created.stderr).trim()
            ));
        }
        return Ok(output);
    }
    let (defined, _) = archive_global_symbols(rust_runtime_archive)?;
    // Root the callback, rather than merely exempting it from localization:
    // it must survive archive extraction and the exact-global-set oracle.
    let roots = stage4_rust_runtime_projection_roots(&defined, requested_symbols)?;
    project_stage4_archive_closure(
        &[rust_runtime_archive],
        &roots,
        allowed_external_runtime_symbols,
        temp_dir,
        "stage4_rust_runtime",
    )
}

/// Project the canonical core-C ABI needed by `bootstrap_main`.
///
/// `libsimple_native_all` remains the compiler/native-build owner. Localizing
/// every non-requested core-C definition makes the supplement disjoint instead of
/// relying on the linker's multiple-definition tolerance.
pub(super) fn bootstrap_mutex_runtime_requested_symbols() -> Vec<String> {
    [
        "spl_mutex_create",
        "spl_mutex_lock",
        "spl_mutex_try_lock",
        "spl_mutex_unlock",
        "spl_mutex_destroy",
        "rt_mem_snapshot_open",
        "rt_mem_snapshot_record",
        "rt_mem_snapshot_close",
        "rt_mem_trace_append_bytes",
        "rt_mem_trace_append_array",
        // The MIR progress line (driver_log_helpers.spl, db00168b079) reads
        // VmRSS through this core-C export; without it the Stage 2 link failed
        // with `undefined symbol: rt_process_rss_kib` (aarch64, 2026-10-20).
        "rt_process_rss_kib",
        "rt_file_create_excl",
        "rt_file_sync",
        "rt_dir_sync",
        "rt_simple_abi_version",
        "rt_simple_abi_version_deferred",
        "rt_sosix_directory_pair_check_v1",
        // Cycle-170: the secure_temp_dir split-crossing pair (runtime_native.c)
        // must survive capsule retention -- otherwise the stub generator
        // fabricates weak return-3 stubs for them and SCV snapshot staging
        // refuses every snapshot CREATE under candidate-seednew.
        "rt_secure_temp_dir_set_parent",
        "rt_secure_temp_dir_set_prefix",
        "rt_secure_temp_dir_make",
    ]
    .into_iter()
    .map(str::to_string)
    .collect::<Vec<_>>()
}

pub(crate) fn build_bootstrap_mutex_runtime_capsule_archive(
    core_archive: &Path,
    temp_dir: &Path,
    native_all_archive: Option<&Path>,
) -> Result<PathBuf, String> {
    let requested = bootstrap_mutex_runtime_requested_symbols();
    let mut native_all_owned = [
        "rt_heap_live_bytes",
        "rt_heap_peak_bytes",
        "rt_array_bytes_validate",
        "rt_array_bytes_copy_checked",
    ]
        .into_iter()
        .map(str::to_string)
        .collect::<Vec<_>>();
    let mut requested = requested;
    if let Some(native_all) = native_all_archive {
        if safe_canonicalize(core_archive) == safe_canonicalize(native_all) {
            return Err("bootstrap core-C supplement and native-all authority must differ".to_string());
        }
        // Use the exact selected link archive. Inspection failure is fatal;
        // an empty fallback would silently restore overlapping ownership.
        let (defined, _) = archive_global_symbols(native_all)?;
        let (core_defined, _) = archive_global_symbols(core_archive)?;
        for name in bootstrap_capsule_c_only_exports(&core_defined, &defined) {
            if !requested.contains(&name) {
                requested.push(name);
            }
        }
        (requested, native_all_owned) = bootstrap_capsule_symbol_ownership(&requested, &defined)?;
    }
    project_stage4_archive_closure(
        &[core_archive],
        &requested,
        &native_all_owned,
        temp_dir,
        "bootstrap_mutex_runtime",
    )
}

/// Core-C entry points the selected native-all does not define at all.
///
/// native_all carries no C-only runtime (rt_file_write, rt_eprintln, rt_shell,
/// rt_process_*, __simple_pow, ...). Requesting them here lets the projected
/// capsule supply them with native_all-owned symbols still localized. Before,
/// the Unix stage1 link fabricated them as link-only stubs: 92 on FreeBSD 14.4
/// riscv64 (2026-10-21), so stage1 answered --version but could not compile.
fn bootstrap_capsule_c_only_exports(
    core_defined: &BTreeMap<String, usize>,
    native_defined: &BTreeMap<String, usize>,
) -> Vec<String> {
    let native: BTreeSet<&str> = native_defined.keys().map(|name| canonical_archive_symbol(name)).collect();
    // Exactly one core definition: project_stage4_archive_closure rejects a
    // root defined by several members, which would abort the whole link.
    core_defined
        .iter()
        .filter(|(_, count)| **count == 1)
        .map(|(name, _)| canonical_archive_symbol(name))
        .filter(|name| name.starts_with("rt_") || name.starts_with("spl_") || name.starts_with("__simple_"))
        .filter(|name| !native.contains(name))
        .map(str::to_string)
        .collect()
}

/// Split bootstrap exports against the actual selected native-all authority.
fn bootstrap_capsule_symbol_ownership(
    requested: &[String],
    native_defined: &BTreeMap<String, usize>,
) -> Result<(Vec<String>, Vec<String>), String> {
    let mut canonical = BTreeMap::<String, usize>::new();
    for (name, count) in native_defined {
        let name = canonical_archive_symbol(name);
        if name.starts_with("rt_") || name.starts_with("spl_") {
            *canonical.entry(name.to_string()).or_default() += count;
        }
    }
    let mut supplement = Vec::new();
    for name in requested {
        match canonical.get(name).copied().unwrap_or(0) {
            0 => supplement.push(name.clone()),
            1 => (),
            count => return Err(format!("bootstrap native-all authority `{name}` has {count} definitions")),
        }
    }
    Ok((supplement, canonical.into_keys().collect()))
}

#[cfg(test)]
mod bootstrap_capsule_ownership_tests {
    use super::{bootstrap_capsule_c_only_exports, bootstrap_capsule_symbol_ownership};
    use std::collections::BTreeMap;

    #[test]
    fn capsule_requests_only_core_c_exports_missing_from_native_all() {
        // nm-raw names: Mach-O prefixes every C symbol with `_`.
        let raw = |name: &str| if cfg!(target_os = "macos") { format!("_{name}") } else { name.to_string() };
        let mut core = ["rt_file_write", "rt_eprintln", "rt_array_push", "__simple_pow", "spl_thread_sleep", "helper_static"]
            .into_iter()
            .map(|name| (raw(name), 1))
            .collect::<BTreeMap<_, _>>();
        // Defined by two core members: projecting it would abort the link.
        core.insert(raw("rt_alloc"), 2);
        let native = ["rt_array_push", "spl_thread_sleep"]
            .into_iter()
            .map(|name| (raw(name), 1))
            .collect::<BTreeMap<_, _>>();
        assert_eq!(
            bootstrap_capsule_c_only_exports(&core, &native),
            ["__simple_pow", "rt_eprintln", "rt_file_write"]
        );
    }

    #[test]
    fn mixed_native_all_keeps_its_abi_file_and_snapshot_exports() {
        let owned = ["rt_simple_abi_version", "rt_simple_abi_version_deferred", "rt_file_sync",
            "rt_file_create_excl", "rt_mem_snapshot_open", "rt_mem_snapshot_record", "rt_mem_snapshot_close",
            "rt_mem_trace_append_bytes", "rt_mem_trace_append_array"];
        let mut requested: Vec<String> = owned.iter().map(|name| name.to_string()).collect();
        requested.extend(["spl_mutex_create".to_string(), "rt_sosix_directory_pair_check_v1".to_string()]);
        let defined = owned.into_iter().map(|name| (name.to_string(), 1)).collect::<BTreeMap<_, _>>();
        let (supplement, external) = bootstrap_capsule_symbol_ownership(&requested, &defined).unwrap();
        assert_eq!(supplement, ["spl_mutex_create", "rt_sosix_directory_pair_check_v1"]);
        for name in owned { assert!(external.iter().any(|export| export == name)); }
    }

    #[test]
    fn bootstrap_capsule_requests_the_mir_progress_rss_export() {
        assert!(super::bootstrap_mutex_runtime_requested_symbols()
            .iter()
            .any(|name| name == "rt_process_rss_kib"));
    }

    #[test]
    fn core_only_missing_native_exports_remain_requested() {
        let requested = vec!["rt_simple_abi_version".to_string(), "rt_file_sync".to_string()];
        let (supplement, external) = bootstrap_capsule_symbol_ownership(&requested, &BTreeMap::new()).unwrap();
        assert_eq!(supplement, requested);
        assert!(external.is_empty());
    }

    #[test]
    fn duplicate_native_authority_is_rejected() {
        let requested = vec!["rt_file_sync".to_string()];
        let defined = BTreeMap::from([("rt_file_sync".to_string(), 2)]);
        assert!(bootstrap_capsule_symbol_ownership(&requested, &defined).unwrap_err().contains("has 2 definitions"));
    }

    #[test]
    #[cfg(target_os = "macos")]
    fn macho_underscore_ownership_matches_unprefixed_requested_exports() {
        let requested = vec!["rt_file_sync".to_string(), "spl_mutex_create".to_string()];
        let defined = BTreeMap::from([("_rt_file_sync".to_string(), 1)]);
        let (supplement, external) = bootstrap_capsule_symbol_ownership(&requested, &defined).unwrap();
        assert_eq!(supplement, ["spl_mutex_create"]);
        assert_eq!(external, ["rt_file_sync"]);
    }

    #[test]
    #[cfg(any(all(target_os = "linux", target_env = "gnu"), target_os = "freebsd", target_os = "macos"))]
    fn actual_archives_link_mixed_and_core_only_without_duplicate_ownership() {
        let directory = std::env::temp_dir().join(format!("bootstrap-capsule-ownership-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let owned = ["rt_simple_abi_version", "rt_simple_abi_version_deferred", "rt_file_sync",
            "rt_file_create_excl", "rt_mem_snapshot_open", "rt_mem_snapshot_record", "rt_mem_snapshot_close",
            "rt_mem_trace_append_bytes", "rt_mem_trace_append_array"];
        let compile_archive = |stem: &str, source: &str| {
            let c = directory.join(format!("{stem}.c"));
            let object = directory.join(format!("{stem}.o"));
            let archive = directory.join(format!("lib{stem}.a"));
            std::fs::write(&c, source).unwrap();
            let status = std::process::Command::new(super::find_c_compiler())
                .args(["-c", "-ffunction-sections", "-fdata-sections"]).arg(&c).arg("-o").arg(&object).status().unwrap();
            assert!(status.success());
            let ar = super::find_archive_tool().unwrap();
            let status = super::archive_create_command(&ar, &archive, &[object], false, true).status().unwrap();
            assert!(status.success());
            archive
        };
        let mut core_source = String::new();
        let mut native_source = String::new();
        for name in owned {
            core_source.push_str(&format!("long {name}(void) {{ return 1; }}\n"));
            native_source.push_str(&format!("long {name}(void) {{ return 10; }}\n"));
        }
        core_source.push_str(&format!("long spl_mutex_create(void) {{ return {}; }}\n", owned.iter().map(|name| format!("{name}()")).collect::<Vec<_>>().join(" + ")));
        for name in ["spl_mutex_lock", "spl_mutex_try_lock", "spl_mutex_unlock", "spl_mutex_destroy"] {
            core_source.push_str(&format!("long {name}(void) {{ return 1; }}\n"));
        }
        core_source.push_str("long rt_sosix_directory_pair_check_v1(void) { return 5 + rt_file_sync(); }\n");
        // Every other requested export must exist exactly once in the core
        // archive too (rt_secure_temp_dir_*, rt_process_rss_kib, ...).
        for name in super::bootstrap_mutex_runtime_requested_symbols() {
            if !core_source.contains(&format!("long {name}(void)")) {
                core_source.push_str(&format!("long {name}(void) {{ return 1; }}\n"));
            }
        }
        native_source.push_str("long rt_native_authority_anchor(void) { return 3; }\n");
        let core = compile_archive("core", &core_source);
        let native = compile_archive("native", &native_source);
        for mixed in [false, true] {
            let suffix = if mixed { "mixed" } else { "core-only" };
            let capsule = super::build_bootstrap_mutex_runtime_capsule_archive(
                &core, &directory.join(suffix), if mixed { Some(native.as_path()) } else { None },
            ).unwrap();
            let (defined, _) = super::archive_global_symbols(&capsule).unwrap();
            let weak = super::archive_weak_global_symbols(&capsule).unwrap();
            for name in owned {
                let raw = if cfg!(target_os = "macos") { format!("_{name}") } else { name.to_string() };
                if mixed { assert!(!defined.contains_key(&raw) || weak.contains(&raw)); }
                else { assert_eq!(defined.get(&raw), Some(&1)); }
            }
            let source = directory.join(format!("{suffix}-main.c"));
            let exe = directory.join(format!("{suffix}-probe"));
            // Match native_project's actual native-all-before-supplement order.
            // Explicit overlap retention roots require extraction of the
            // authoritative provider member; no unrelated native anchor.
            let native_check = "";
            let native_condition = "";
            std::fs::write(&source, format!("{native_check} extern long spl_mutex_create(void); extern long rt_sosix_directory_pair_check_v1(void); int main(void) {{ return {native_condition}spl_mutex_create() == {} && rt_sosix_directory_pair_check_v1() == {} ? 0 : 1; }}\n", if mixed { owned.len() * 10 } else { owned.len() }, if mixed { 15 } else { 6 })).unwrap();
            let mut command = std::process::Command::new(super::find_c_compiler());
            command.arg(&source);
            if mixed {
                // No unrelated native-only anchor: the production overlap
                // roots alone must extract the authoritative provider member.
                let (defined, _) = super::archive_global_symbols(&native).unwrap();
                for name in super::bootstrap_mutex_runtime_requested_symbols() {
                    let raw = if cfg!(target_os = "macos") { format!("_{name}") } else { name.clone() };
                    if defined.contains_key(&raw) { command.arg(format!("-Wl,-u,{raw}")); }
                }
                command.arg(&native);
            }
            command.arg(&capsule);
            let result = command.arg("-o").arg(&exe).output().unwrap();
            assert!(result.status.success(), "strict link failed: {}", String::from_utf8_lossy(&result.stderr));
            assert!(std::process::Command::new(&exe).status().unwrap().success());
        }
        assert!(super::build_bootstrap_mutex_runtime_capsule_archive(&core, &directory.join("unreadable"), Some(&directory.join("missing.a"))).unwrap_err().contains("failed to inspect archive"));
        let duplicate_object = directory.join("duplicate.o");
        let duplicate_source = directory.join("duplicate.c");
        std::fs::write(&duplicate_source, "long rt_file_sync(void) { return 20; }\n").unwrap();
        assert!(std::process::Command::new(super::find_c_compiler()).arg("-c").arg(&duplicate_source).arg("-o").arg(&duplicate_object).status().unwrap().success());
        let ar = super::find_archive_tool().unwrap();
        let duplicate = directory.join("duplicate.a");
        assert!(super::archive_create_command(&ar, &duplicate, &[directory.join("native.o"), duplicate_object], false, true).status().unwrap().success());
        assert!(super::build_bootstrap_mutex_runtime_capsule_archive(&core, &directory.join("duplicate-rejected"), Some(&duplicate)).unwrap_err().contains("has 2 definitions"));
        let incomplete = compile_archive("incomplete", "long spl_mutex_create(void) { return 1; }\n");
        assert!(super::build_bootstrap_mutex_runtime_capsule_archive(&incomplete, &directory.join("missing-root"), Some(&native)).unwrap_err().contains("has 0 archive definitions"));
        std::fs::remove_dir_all(&directory).unwrap();
    }

    #[test]
    fn non_runtime_exports_are_not_admitted_as_runtime_dependencies() {
        let defined = BTreeMap::from([("compiler_private".to_string(), 1)]);
        let requested = vec!["rt_file_sync".to_string()];
        let (supplement, external) = bootstrap_capsule_symbol_ownership(&requested, &defined).unwrap();
        assert_eq!(supplement, requested);
        assert!(external.is_empty());
    }
}

/// Whether a `-Wl,--version` banner names mold.
fn linker_banner_is_mold(banner: &str) -> bool {
    banner.trim_start().starts_with("mold ")
}

/// `-Wl,--gc-sections` is safe for a relocatable (`-r`) closure link unless
/// the driver's effective linker is mold. mold (measured 2.42.0) does not
/// garbage-collect sections in `-r` mode -- every `.text.*` of every pulled
/// member survives -- yet it still drops the SHF_MERGE|SHF_STRINGS literal
/// sections (`.rodata.str1.1`) and rewrites each kept reference to them as a
/// symbol-0 relocation with addend -1. The final link then resolves every
/// string literal of the closure to address -1 (the 2026-10-19 Stage 2 SEGV
/// in `rt_secure_temp_dir_make`). Since mold keeps the same `.text.*` sections
/// and defined symbols with or without the flag (pinned by
/// `string_literal_closure_keeps_its_literals`), omitting it under mold
/// changes nothing but the literals.
///
/// A probe that cannot run keeps the previous command line (gc allowed):
/// `reject_partial_link_tombstones` still refuses a closure that lost its
/// literals, so a failed probe cannot ship the defect.
///
/// The Stage4 live projection no longer runs a linker on Linux: it is
/// computed in-process by `live_projection.rs`, because mold (and ld.bfd)
/// also skip `--gc-sections` under `-r` there and doubled its result.
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
fn partial_link_gc_sections_allowed(cc: &str, fuse_ld: Option<&str>) -> bool {
    let mut probe = std::process::Command::new(cc);
    if let Some(linker) = fuse_ld {
        probe.arg(format!("-fuse-ld={linker}"));
    }
    match probe.arg("-Wl,--version").output() {
        Ok(output) if output.status.success() => {
            !linker_banner_is_mold(&String::from_utf8_lossy(&output.stdout))
        }
        _ => true,
    }
}

/// Relocations in allocated sections that a partial link left pointing at no
/// symbol at all (symbol index 0) -- the discarded-section tombstone. A
/// compiler never emits such a relocation (other than R_*_NONE). mold writes
/// addend -1 on aarch64 (the final link resolves the reference to -1) and
/// addend 0 on x86_64 (it resolves into the null page), so the addend is not
/// part of the test.
pub(crate) fn partial_link_tombstone_relocations(path: &Path) -> Result<Vec<String>, String> {
    use object::{Object, ObjectSection, RelocationFlags, RelocationTarget, SectionFlags};
    let bytes = std::fs::read(path).map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    let file = object::File::parse(&*bytes).map_err(|err| format!("failed to parse {}: {err}", path.display()))?;
    let mut found = Vec::new();
    // RISC-V linker-relaxation markers R_RISCV_ALIGN (43) and R_RISCV_RELAX
    // (51) carry symbol index 0 by definition; they are not tombstones.
    let riscv = matches!(
        file.architecture(),
        object::Architecture::Riscv64 | object::Architecture::Riscv32
    );
    for section in file.sections() {
        let allocated = match section.flags() {
            SectionFlags::Elf { sh_flags } => sh_flags & u64::from(object::elf::SHF_ALLOC) != 0,
            _ => false,
        };
        if !allocated {
            continue;
        }
        let name = section.name().unwrap_or("<unnamed>");
        for (offset, relocation) in section.relocations() {
            // r_type 0 is R_<arch>_NONE on every ELF machine.
            let is_none = matches!(relocation.flags(), RelocationFlags::Elf { r_type: 0 });
            let is_relax_marker = riscv && matches!(relocation.flags(), RelocationFlags::Elf { r_type: 43 | 51 });
            if !is_none && !is_relax_marker && relocation.target() == RelocationTarget::Absolute {
                found.push(format!("{name}+{offset:#x}"));
            }
        }
    }
    Ok(found)
}

fn reject_partial_link_tombstones(path: &Path, what: &str) -> Result<(), String> {
    let found = partial_link_tombstone_relocations(path)?;
    if found.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{what} closure link left {} relocation(s) pointing into a discarded section (symbol 0): {}",
        found.len(),
        found.iter().take(16).cloned().collect::<Vec<_>>().join(", ")
    ))
}

#[cfg(test)]
mod partial_link_tombstone_tests {
    use super::{linker_banner_is_mold, partial_link_tombstone_relocations};

    #[test]
    fn mold_banner_is_recognised_and_others_are_not() {
        assert!(linker_banner_is_mold("mold 2.42.0 (441dc1d; compatible with GNU ld)\n"));
        assert!(!linker_banner_is_mold("LLD 23.1.0 (compatible with GNU linkers)"));
        assert!(!linker_banner_is_mold("GNU ld (GNU Binutils for Ubuntu) 2.42"));
    }

    /// Replays the 2026-10-19 Stage 2 shape: a `-r --gc-sections` closure of
    /// function-sectioned members whose string literals live in
    /// `.rodata.str1.1`. Under mold that closure carried symbol-0/addend -1
    /// relocations; the projection must now refuse such a closure and must
    /// not build one in the first place.
    #[test]
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    fn string_literal_closure_keeps_its_literals() {
        let directory = std::env::temp_dir().join(format!("partial-link-tombstone-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let cc = super::find_c_compiler();
        let mut objects = Vec::new();
        for (stem, source) in [
            ("a", "int snprintf(char*, unsigned long, const char*, ...);\nint rt_fix_root(char *b, const char *s) { return snprintf(b, 64, \"%s-root\", s); }\nint rt_fix_other(char *b) { return snprintf(b, 64, \"other %s\", \"x\"); }\n"),
            ("b", "int snprintf(char*, unsigned long, const char*, ...);\nint rt_fix_helper(char *b) { return snprintf(b, 64, \"%s\", \"helper\"); }\nint rt_fix_root2(char *b) { return rt_fix_helper(b) + snprintf(b, 64, \"%s\", \"r2\"); }\n"),
        ] {
            let c = directory.join(format!("{stem}.c"));
            let o = directory.join(format!("{stem}.o"));
            std::fs::write(&c, source).unwrap();
            let status = std::process::Command::new(&cc)
                .args(["-O2", "-c", "-ffunction-sections", "-fdata-sections"]).arg(&c).arg("-o").arg(&o).status().unwrap();
            assert!(status.success());
            objects.push(o);
        }
        let archive = directory.join("libfix.a");
        let ar = super::find_archive_tool().unwrap();
        assert!(super::archive_create_command(&ar, &archive, &objects, false, true).status().unwrap().success());

        let mold_present = std::process::Command::new("mold").arg("--version").output().is_ok_and(|o| o.status.success());
        if mold_present {
            assert!(!super::partial_link_gc_sections_allowed(&cc, Some("mold")));
            let bad = directory.join("mold_gc_closure.o");
            let status = std::process::Command::new(&cc)
                .args(["-fuse-ld=mold", "-nostdlib", "-Wl,-r", "-no-pie", "-Wl,--gc-sections",
                    "-Wl,--undefined=rt_fix_root", "-Wl,--undefined=rt_fix_root2"])
                .arg(&archive).arg("-o").arg(&bad).status().unwrap();
            assert!(status.success());
            let found = partial_link_tombstone_relocations(&bad).unwrap();
            assert!(!found.is_empty(), "mold -r --gc-sections no longer tombstones literals; re-check the probe");
            assert!(found.iter().any(|site| site.starts_with(".text.rt_fix_root")), "{found:?}");

            // Dropping --gc-sections under mold must be lossless: the same
            // .text.* sections and defined symbols either way.
            let kept = directory.join("mold_nogc_closure.o");
            let status = std::process::Command::new(&cc)
                .args(["-fuse-ld=mold", "-nostdlib", "-Wl,-r", "-no-pie",
                    "-Wl,--undefined=rt_fix_root", "-Wl,--undefined=rt_fix_root2"])
                .arg(&archive).arg("-o").arg(&kept).status().unwrap();
            assert!(status.success());
            assert!(partial_link_tombstone_relocations(&kept).unwrap().is_empty());
            let shape = |path: &std::path::Path| {
                use object::{Object, ObjectSection, ObjectSymbol};
                let bytes = std::fs::read(path).unwrap();
                let file = object::File::parse(&*bytes).unwrap();
                let text: std::collections::BTreeSet<String> = file.sections()
                    .filter_map(|section| section.name().ok().map(str::to_string))
                    .filter(|name| name.starts_with(".text"))
                    .collect();
                let defined: std::collections::BTreeSet<String> = file.symbols()
                    .filter(|symbol| symbol.is_global() && !symbol.is_undefined())
                    .filter_map(|symbol| symbol.name().ok().map(str::to_string))
                    .collect();
                (text, defined)
            };
            assert_eq!(shape(&bad), shape(&kept), "mold -r kept different sections/symbols with --gc-sections");

            // The x86_64 shape differs (symbol 0, addend 0 instead of -1); the
            // scan must not depend on the addend.
            let x86_object = directory.join("a_x86_64.o");
            let x86_closure = directory.join("mold_gc_closure_x86_64.o");
            let cross = std::process::Command::new(&cc)
                .args(["--target=x86_64-unknown-linux-gnu", "-O2", "-fPIC", "-c", "-ffunction-sections", "-fdata-sections"])
                .arg(directory.join("a.c")).arg("-o").arg(&x86_object).status().unwrap();
            if cross.success() {
                let status = std::process::Command::new(&cc)
                    .args(["--target=x86_64-unknown-linux-gnu", "-fuse-ld=mold", "-nostdlib", "-Wl,-r", "-no-pie",
                        "-Wl,--gc-sections", "-Wl,--undefined=rt_fix_root"])
                    .arg(&x86_object).arg("-o").arg(&x86_closure).status().unwrap();
                assert!(status.success());
                let found = partial_link_tombstone_relocations(&x86_closure).unwrap();
                assert!(found.iter().any(|site| site.starts_with(".text.rt_fix_root")), "{found:?}");
            } else {
                eprintln!("SKIP x86_64 mold replay: {cc} cannot target x86_64");
            }
        } else {
            eprintln!("SKIP mold replay: mold is not on PATH");
        }

        let roots = ["rt_fix_root".to_string(), "rt_fix_root2".to_string()];
        let capsule = super::project_stage4_archive_closure(&[archive.as_path()], &roots, &[], &directory.join("capsule"), "fixture")
            .expect("projection must succeed without tombstoned literals");
        assert!(capsule.exists());
        let closure = directory.join("capsule").join("fixture_closure.o");
        if closure.exists() {
            assert!(partial_link_tombstone_relocations(&closure).unwrap().is_empty());
        }
        let _ = std::fs::remove_dir_all(&directory);
    }
}

fn project_stage4_archive_closure(
    inputs: &[&Path],
    requested_symbols: &[String],
    allowed_external_runtime_symbols: &[String],
    temp_dir: &Path,
    stem: &str,
) -> Result<PathBuf, String> {
    if !cfg!(any(all(target_os = "linux", target_env = "gnu"), target_os = "freebsd", target_os = "macos")) {
        return Err(
            "Stage4 archive projection currently requires native GNU/Linux, FreeBSD or macOS linker semantics".to_string(),
        );
    }
    let output = temp_dir.join(format!("libsimple_{stem}.a"));
    let closure_object = temp_dir.join(format!("{stem}_closure.o"));
    let localized_object = temp_dir.join(format!("{stem}_local.o"));
    let localize_path = temp_dir.join(format!("{stem}_localize.syms"));
    let weaken_path = temp_dir.join(format!("{stem}_weaken.syms"));
    if inputs.is_empty() {
        return Err("Stage4 archive projection requires at least one input".to_string());
    }
    for input in inputs {
        if safe_canonicalize(input) == safe_canonicalize(&output) {
            return Err("Stage4 projection inputs and output archive must differ".to_string());
        }
    }
    let requested: BTreeSet<String> = requested_symbols.iter().cloned().collect();
    if requested.is_empty() {
        return Err("Stage4 requested symbol set is empty".to_string());
    }
    if requested.len() != requested_symbols.len() {
        return Err("Stage4 requested symbol set contains duplicates".to_string());
    }
    let allowed_external: BTreeSet<String> = allowed_external_runtime_symbols.iter().cloned().collect();
    if let Some(symbol) = allowed_external
        .iter()
        .find(|symbol| !symbol.starts_with("rt_") && !symbol.starts_with("spl_"))
    {
        return Err(format!(
            "Stage4 allowed external `{symbol}` is not a runtime ABI symbol"
        ));
    }

    let _ = std::fs::remove_file(&output);
    let _ = std::fs::remove_file(&closure_object);
    let _ = std::fs::remove_file(&localized_object);
    let _ = std::fs::remove_file(&localize_path);

    let result = (|| {
        let mut root_counts = BTreeMap::<String, usize>::new();
        for input in inputs {
            let (defined, _) = archive_global_symbols(input)?;
            for (raw_symbol, count) in defined {
                let symbol = canonical_archive_symbol(&raw_symbol);
                if requested.contains(symbol) {
                    *root_counts.entry(symbol.to_string()).or_default() += count;
                }
            }
        }
        for symbol in &requested {
            let count = root_counts.get(symbol).copied().unwrap_or_default();
            if count != 1 {
                return Err(format!(
                    "Stage4 projection root `{symbol}` has {count} archive definitions"
                ));
            }
        }

        std::fs::create_dir_all(temp_dir).map_err(|err| {
            format!(
                "failed to create Stage4 runtime capsule directory {}: {err}",
                temp_dir.display()
            )
        })?;
        // The closure contains target objects, so a hosted cross build must
        // select the same C driver and target flag as the runtime producers.
        // Otherwise Clang invokes the host linker on a Windows GNU archive.
        let target = effective_target();
        let cc = target_c_compiler(target);
        let coff_command = target_coff_partial_link_command(target)?;
        let coff_partial = coff_command.is_some();
        let mut closure_cmd = coff_command.unwrap_or_else(|| std::process::Command::new(&cc));
        if !coff_partial {
            if let Some(flag) = windows_gnu_target_flag(target, &cc) {
                closure_cmd.arg(flag);
            }
            // A relocatable closure made by GNU ld can carry misaligned AArch64
            // LDST relocations into an lld final link. Use the selected linker
            // for both steps so the capsule has the same relocation semantics.
            let fuse_ld = super::linker::requested_linker_driver_name()?;
            if let Some(linker) = fuse_ld {
                closure_cmd.arg(format!("-fuse-ld={linker}"));
            }
            closure_cmd.arg("-nostdlib").arg("-Wl,-r");
            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
            {
                closure_cmd.arg("-no-pie");
                if partial_link_gc_sections_allowed(&cc, fuse_ld) {
                    closure_cmd.arg("-Wl,--gc-sections");
                }
            }
        }
        for symbol in &requested {
            if coff_partial {
                closure_cmd.arg(format!("--undefined={symbol}"));
            } else {
                #[cfg(target_os = "macos")]
                closure_cmd.arg(format!("-Wl,-u,_{symbol}"));
                #[cfg(not(target_os = "macos"))]
                closure_cmd.arg(format!("-Wl,--undefined={symbol}"));
            }
        }
        // The current Apple linker ignores `-u`-seeded archive extraction in
        // `-r` mode: members defining the requested roots never load and the
        // roots come out with 0 definitions. Seed the closure with a real
        // reference object instead; its own array symbol is not in `requested`
        // so the localization pass below demotes it like any other non-root.
        #[cfg(target_os = "macos")]
        if !coff_partial {
            let refs_c = temp_dir.join(format!("{stem}_refs.c"));
            let refs_o = temp_dir.join(format!("{stem}_refs.o"));
            let mut source = String::new();
            for symbol in &requested {
                source.push_str(&format!("extern void {symbol}(void);\n"));
            }
            source.push_str("void *__stage4_projection_refs[] = {\n");
            for symbol in &requested {
                source.push_str(&format!("    (void *){symbol},\n"));
            }
            source.push_str("};\n");
            std::fs::write(&refs_c, source)
                .map_err(|err| format!("failed to write Stage4 projection reference source: {err}"))?;
            let refs_status = std::process::Command::new(&cc)
                .arg("-c")
                .arg("-ffunction-sections")
                .arg("-fdata-sections")
                .arg(&refs_c)
                .arg("-o")
                .arg(&refs_o)
                .status()
                .map_err(|err| format!("failed to compile Stage4 projection reference object: {err}"))?;
            if !refs_status.success() {
                return Err("Stage4 projection reference object compilation failed".to_string());
            }
            closure_cmd.arg(&refs_o);
        }
        if coff_partial {
            closure_cmd.arg("--start-group");
        } else {
            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
            closure_cmd.arg("-Wl,--start-group");
        }
        for archive in inputs {
            closure_cmd.arg(archive);
        }
        if coff_partial {
            closure_cmd.arg("--end-group");
        } else {
            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
            closure_cmd.arg("-Wl,--end-group");
        }
        let closure_program = closure_cmd.get_program().to_string_lossy().into_owned();
        let closure = closure_cmd
            .arg("-o")
            .arg(&closure_object)
            .output()
            .map_err(|err| format!("failed to execute Stage4 runtime capsule closure link with {closure_program}: {err}"))?;
        if !closure.status.success() {
            return Err(format!(
                "Stage4 runtime capsule closure link failed: {}",
                String::from_utf8_lossy(&closure.stderr).trim()
            ));
        }

        if target.os == simple_common::target::TargetOS::Windows
            && target.linker_flavor() == simple_common::target::LinkerFlavor::Gnu
        {
            repair_coff_weak_fallback_indices(&closure_object)?;
        }

        reject_partial_link_tombstones(&closure_object, "Stage4 runtime capsule")?;
        let (mut closure_defined, mut closure_undefined) = archive_global_symbols(&closure_object)?;
        let absent_weak = if coff_partial {
            coff_absent_weak_references(&closure_object)?
        } else {
            BTreeSet::new()
        };
        closure_defined.retain(|symbol, _| !absent_weak.contains(symbol));
        // Same classification as ELF `w`: an undefined reference, still gated.
        closure_undefined.extend(absent_weak.iter().cloned());
        for symbol in &requested {
            let count: usize = closure_defined
                .iter()
                .filter(|(raw, _)| canonical_archive_symbol(raw) == symbol)
                .map(|(_, count)| *count)
                .sum();
            if count != 1 {
                return Err(format!(
                    "Stage4 runtime capsule root `{symbol}` has {count} definitions"
                ));
            }
        }
        let unresolved_runtime: Vec<&str> = closure_undefined
            .iter()
            .map(|symbol| canonical_archive_symbol(symbol))
            .filter(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_"))
            .filter(|symbol| !allowed_external.contains(*symbol))
            .collect();
        if !unresolved_runtime.is_empty() {
            return Err(format!(
                "Stage4 runtime capsule has unresolved runtime symbols: {}",
                unresolved_runtime.join(", ")
            ));
        }

        let localize_text = closure_defined
            .keys()
            .filter(|raw| !requested.contains(canonical_archive_symbol(raw)))
            // `ld -r` keeps unwind-info personality references as EXTERNAL
            // relocations, so localizing the std-provided rust_eh_personality
            // leaves the final link undefined (observed run 9, 2026-07-24).
            .filter(|raw| canonical_archive_symbol(raw) != "rust_eh_personality")
            // Allowed-external runtime symbols are OWNED by the outer link (the
            // Rust runtime's rt_heap_* accounting, or -- for the Stage4 Rust
            // runtime projection -- every rt_/spl_ symbol the core-C providers
            // also define). The closure carries them because `ld -r` cannot
            // drop a symbol from an object it otherwise needs (Rust's codegen
            // units bundle many functions per .o, so pulling in one requested
            // root can pull its whole CGU's exports along as passengers, e.g.
            // rt_array_get/rt_string_concat riding in with unrelated roots on
            // aarch64-apple-darwin, 2026-09-07). Keep them global rather than
            // localizing a copy the strong owner could never override.
            .filter(|raw| !allowed_external.contains(canonical_archive_symbol(raw)))
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join("\n");
        // Always newline-terminated: GNU objcopy 2.42 exits 1 with no message
        // on a zero-byte --localize-symbols/--weaken-symbols file, while a
        // lone "\n" is an empty list to both GNU and LLVM objcopy.
        std::fs::write(&localize_path, localize_text.clone() + "\n")
            .map_err(|err| format!("failed to write Stage4 runtime capsule localization list: {err}"))?;

        // Allowed-external symbols that are kept global (above) must yield to
        // the owner at the final link, i.e. be WEAK, not strong. The core-C
        // archive already ships its allowed-external fallbacks
        // (rt_heap_live_bytes/rt_heap_peak_bytes) as source-level
        // `__attribute__((weak))`, so weakening them again here is a no-op.
        // The Rust runtime crate's rt_/spl_ C-ABI exports (rt_array_get,
        // rt_string_concat, ...) have no such attribute available on stable
        // Rust -- `#[no_mangle] pub extern "C" fn` is always STRONG -- so
        // without this step every one of them that rides along in a closure
        // (see above) trips "defines owner-provided runtime symbols STRONGLY"
        // even though nothing about the source is wrong; the property this
        // projection promises (owner-overridable) was previously only
        // ASSUMED true of the input archive instead of being enforced by the
        // tool that makes the promise. `--weaken-symbols` makes it true
        // unconditionally, and the STRONGLY check below still verifies it.
        let weaken_text = closure_defined
            .keys()
            .filter(|raw| allowed_external.contains(canonical_archive_symbol(raw)))
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join("\n");
        std::fs::write(&weaken_path, if coff_partial { "\n".to_string() } else { weaken_text.clone() + "\n" })
            .map_err(|err| format!("failed to write Stage4 runtime capsule weaken list: {err}"))?;

        let objcopy = find_stage4_objcopy_tool(target).ok_or_else(|| {
            if target.os == simple_common::target::TargetOS::Windows
                && target.linker_flavor() == simple_common::target::LinkerFlavor::Gnu
            {
                "no GNU objcopy was found for the Stage4 Windows GNU runtime capsule".to_string()
            } else {
                missing_llvm_tool_error("llvm-objcopy") + " (Stage4 runtime capsule)"
            }
        })?;
        let localized = std::process::Command::new(&objcopy)
            .arg(format!("--localize-symbols={}", localize_path.display()))
            .arg(format!("--weaken-symbols={}", weaken_path.display()))
            .arg("--remove-section=.init_array")
            .arg("--remove-section=.init_array.*")
            .arg("--remove-section=.ctors")
            .arg("--remove-section=.ctors.*")
            .arg("--remove-section=.fini_array")
            .arg("--remove-section=.fini_array.*")
            .arg("--remove-section=.dtors")
            .arg("--remove-section=.dtors.*")
            .arg("--remove-section=__mod_init_func")
            .arg("--remove-section=__mod_term_func")
            .arg("--remove-section=__DATA,__mod_init_func")
            .arg("--remove-section=__DATA,__mod_term_func")
            .arg(&closure_object)
            .arg(&localized_object)
            .output()
            .map_err(|err| format!("failed to execute Stage4 runtime capsule objcopy: {err}"))?;
        if !localized.status.success() {
            return Err(format!(
                "Stage4 runtime capsule objcopy failed ({}): {}",
                localized.status,
                String::from_utf8_lossy(&localized.stderr).trim()
            ));
        }

        if coff_partial {
            let private_names = localize_text.lines().map(str::to_owned).collect();
            super::coff_weak_projection::localize_weak(&localized_object, &private_names)?;
            let weak_names = weaken_text.lines().map(str::to_owned).collect();
            super::coff_weak_projection::project(&localized_object, &weak_names)?;
        }
        let (mut localized_defined, mut localized_undefined) = archive_global_symbols(&localized_object)?;
        localized_defined.retain(|symbol, _| !absent_weak.contains(symbol));
        // Same classification as ELF `w`: an undefined reference, still gated.
        localized_undefined.extend(absent_weak.iter().cloned());
        // LLVM 18 llvm-nm reports GNU objcopy's COFF WeakExternal symbols as
        // strong `T`. Inspect Windows GNU output with the matching GNU reader.
        let stage4_nm = find_stage4_nm_tool(target);
        if target.os == simple_common::target::TargetOS::Windows
            && target.linker_flavor() == simple_common::target::LinkerFlavor::Gnu
            && stage4_nm.is_none()
        {
            return Err("no GNU nm was found for the Stage4 Windows GNU runtime capsule".to_string());
        }
        let mut localized_weak = archive_weak_global_symbols_with_nm(&localized_object, stage4_nm.as_deref())?;
        if target.os == simple_common::target::TargetOS::Windows
            && target.linker_flavor() == simple_common::target::LinkerFlavor::Gnu
        {
            localized_weak.extend(coff_defined_weak_symbols(&localized_object)?);
        }
        let strong_external: Vec<&str> = localized_defined
            .keys()
            .filter(|raw| allowed_external.contains(canonical_archive_symbol(raw)))
            .filter(|raw| !localized_weak.contains(*raw))
            .map(String::as_str)
            .collect();
        if !strong_external.is_empty() {
            return Err(format!(
                "Stage4 runtime capsule defines owner-provided runtime symbols STRONGLY (the outer runtime could not override them): {}",
                strong_external.join(", ")
            ));
        }
        let actual: BTreeMap<String, usize> = localized_defined
            .iter()
            .map(|(symbol, count)| (canonical_archive_symbol(symbol).to_string(), *count))
            // Allowed-external symbols present as WEAK fallbacks are not exports
            // of this capsule; the final link replaces them with the owner's.
            .filter(|(symbol, _)| !allowed_external.contains(symbol.as_str()))
            // rust_eh_personality is deliberately kept global (see the localize
            // filter above): unwind-info personality references stay EXTERNAL
            // through `ld -r`, so demoting it breaks the final link. It is a
            // known non-root export, not an interface drift.
            .filter(|(symbol, _)| symbol != "rust_eh_personality")
            .collect();
        let expected: BTreeMap<String, usize> = requested.iter().map(|symbol| (symbol.clone(), 1)).collect();
        if actual != expected {
            return Err(format!(
                "Stage4 runtime capsule globals differ from requested roots: expected {expected:?}, found {actual:?}"
            ));
        }
        let unresolved_runtime: Vec<&str> = localized_undefined
            .iter()
            .map(|symbol| canonical_archive_symbol(symbol))
            .filter(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_"))
            .filter(|symbol| !allowed_external.contains(*symbol))
            .collect();
        if !unresolved_runtime.is_empty() {
            return Err(format!(
                "Stage4 runtime capsule has unresolved runtime symbols after localization: {}",
                unresolved_runtime.join(", ")
            ));
        }
        let forbidden_sections = forbidden_archive_sections(&localized_object)?;
        if !forbidden_sections.is_empty() {
            return Err(format!(
                "Stage4 runtime capsule retained constructor/destructor sections: {}",
                forbidden_sections.join(", ")
            ));
        }

        let ar = find_archive_tool()?;
        let archived = archive_create_command(&ar, &output, std::slice::from_ref(&localized_object), false, true)
            .output()
            .map_err(|err| format!("failed to execute deterministic archive tool {ar}: {err}"))?;
        if !archived.status.success() {
            return Err(format!(
                "failed to create Stage4 runtime capsule archive: {}",
                String::from_utf8_lossy(&archived.stderr).trim()
            ));
        }
        let members = archive_list_command(&ar, &output)
            .output()
            .map_err(|err| format!("failed to inspect Stage4 runtime capsule archive members: {err}"))?;
        let member_stdout = String::from_utf8_lossy(&members.stdout);
        let member_names: Vec<&str> = member_stdout
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .collect();
        let expected_member = format!("{stem}_local.o");
        if !members.status.success() || member_names != [expected_member.as_str()] {
            return Err(format!(
                "Stage4 projection archive must contain exactly {expected_member} (found {})",
                member_names.join(", ")
            ));
        }
        let (mut output_defined, mut output_undefined) = archive_global_symbols(&output)?;
        output_defined.retain(|symbol, _| !absent_weak.contains(symbol));
        // Same classification as ELF `w`: an undefined reference, still gated.
        output_undefined.extend(absent_weak.iter().cloned());
        if output_defined != localized_defined || output_undefined != localized_undefined {
            return Err("Stage4 runtime capsule symbol table changed while archiving".to_string());
        }
        let output_sections = forbidden_archive_sections(&output)?;
        if !output_sections.is_empty() {
            return Err(format!(
                "Stage4 runtime capsule archive retained constructor/destructor sections: {}",
                output_sections.join(", ")
            ));
        }
        Ok(output.clone())
    })();

    let _ = std::fs::remove_file(&closure_object);
    let _ = std::fs::remove_file(&localized_object);
    let _ = std::fs::remove_file(&localize_path);
    if result.is_err() {
        let _ = std::fs::remove_file(&output);
    }
    result
}

/// Build the Stage-4 compiler hook archive without importing a second runtime.
///
/// The dedicated archive's globally defined `rt_cranelift_*` symbols and the
/// three versioned AOT configuration hooks form the exact export contract.
/// On GNU/Linux, a relocatable link roots those exports
/// and section-GCs everything outside their dependency closure. Surviving
/// non-contract definitions are localized; the result is rejected unless its
/// public ABI is contract-only and disjoint from every provider.
pub(crate) fn build_compiler_backfill_archive(
    compiler_archive: &Path,
    provider_archives: &[PathBuf],
    temp_dir: &Path,
) -> Result<PathBuf, String> {
    if !cfg!(any(target_os = "linux", target_os = "macos")) {
        return Err("compiler backfill closure currently requires GNU/Linux or macOS linker semantics".to_string());
    }

    let output = temp_dir.join("libsimple_compiler_backfill.a");
    if safe_canonicalize(compiler_archive) == safe_canonicalize(&output) {
        return Err("compiler backfill input and output archive must differ".to_string());
    }
    let closure_object = temp_dir.join("compiler_backfill_closure.o");
    let localized_object = temp_dir.join("compiler_backfill_local.o");
    let localize_path = temp_dir.join("compiler_backfill_localize.syms");
    let _ = std::fs::remove_file(&output);
    let _ = std::fs::remove_file(&closure_object);
    let _ = std::fs::remove_file(&localized_object);
    let _ = std::fs::remove_file(&localize_path);

    let result = (|| {
        let (source_defined, source_undefined) = archive_global_symbols(compiler_archive)?;
        if source_defined.is_empty() {
            return Err(format!(
                "compiler archive {} defines no global symbols",
                compiler_archive.display()
            ));
        }

        let mut contract_counts = BTreeMap::new();
        let mut manifest_raw = BTreeSet::new();
        for (symbol, count) in &source_defined {
            let canonical = canonical_archive_symbol(symbol);
            if canonical.starts_with("rt_cranelift_")
                || matches!(
                    canonical,
                    "spl_cranelift_new_aot_module_config_v2"
                        | "spl_cranelift_aot_isa_feature_v2"
                        | "spl_cranelift_aot_opt_level_v2"
                )
            {
                *contract_counts.entry(canonical.to_string()).or_insert(0usize) += *count;
                manifest_raw.insert(symbol.clone());
            }
        }
        if contract_counts.is_empty() {
            return Err(format!(
                "dedicated compiler backfill archive {} defines no rt_cranelift_* exports",
                compiler_archive.display()
            ));
        }
        for (export, count) in &contract_counts {
            if *count != 1 {
                return Err(format!(
                    "derived compiler backfill export `{export}` must be defined exactly once in {} (found {count})",
                    compiler_archive.display()
                ));
            }
        }
        let manifest: BTreeSet<String> = contract_counts.into_keys().collect();

        let forbidden_source_runtime: BTreeSet<&str> = source_defined
            .keys()
            .chain(source_undefined.iter())
            .map(|symbol| canonical_archive_symbol(symbol))
            .filter(|symbol| (symbol.starts_with("rt_") || symbol.starts_with("spl_")) && !manifest.contains(*symbol))
            .collect();
        if !forbidden_source_runtime.is_empty() {
            return Err(format!(
                "compiler backfill source contains runtime/provider ownership outside the manifest: {}",
                forbidden_source_runtime.into_iter().collect::<Vec<_>>().join(", ")
            ));
        }

        std::fs::create_dir_all(temp_dir).map_err(|err| {
            format!(
                "failed to create compiler backfill directory {}: {err}",
                temp_dir.display()
            )
        })?;
        let target = effective_target();
        let cc = find_c_compiler();
        let coff_command = target_coff_partial_link_command(target)?;
        let coff_partial = coff_command.is_some();
        let mut closure_cmd = coff_command.unwrap_or_else(|| std::process::Command::new(&cc));
        if !coff_partial {
            // Match the final linker's relocation handling. GNU ld's partial
            // AArch64 closure can leave misaligned LDST128 relocations that lld
            // rejects when the localized backfill reaches the final link.
            let fuse_ld = super::linker::requested_linker_driver_name()?;
            if let Some(linker) = fuse_ld {
                closure_cmd.arg(format!("-fuse-ld={linker}"));
            }
            closure_cmd.arg("-nostdlib").arg("-Wl,-r");
            #[cfg(target_os = "linux")]
            {
                closure_cmd.arg("-no-pie");
                if partial_link_gc_sections_allowed(&cc, fuse_ld) {
                    closure_cmd.arg("-Wl,--gc-sections");
                }
            }
        }
        for export in &manifest {
            if coff_partial {
                closure_cmd.arg(format!("--undefined={export}"));
            } else {
                #[cfg(target_os = "macos")]
                closure_cmd.arg(format!("-Wl,-u,_{export}"));
                #[cfg(not(target_os = "macos"))]
                closure_cmd.arg(format!("-Wl,--undefined={export}"));
            }
        }
        let closure_program = closure_cmd.get_program().to_string_lossy().into_owned();
        let closure_result = closure_cmd
            .arg("-o")
            .arg(&closure_object)
            .arg(compiler_archive)
            .output()
            .map_err(|err| format!("failed to execute compiler backfill closure link with {closure_program}: {err}"))?;
        if !closure_result.status.success() {
            return Err(format!(
                "compiler backfill closure link failed: {}",
                String::from_utf8_lossy(&closure_result.stderr).trim()
            ));
        }

        if coff_partial {
            repair_coff_weak_fallback_indices(&closure_object)?;
        }
        reject_partial_link_tombstones(&closure_object, "compiler backfill")?;
        let (closure_defined, closure_undefined) = archive_global_symbols(&closure_object)?;
        for export in &manifest {
            let count: usize = closure_defined
                .iter()
                .filter(|(symbol, _)| canonical_archive_symbol(symbol) == export)
                .map(|(_, count)| *count)
                .sum();
            if count != 1 {
                return Err(format!(
                    "compiler backfill closure export `{export}` has {count} definitions"
                ));
            }
        }
        let forbidden_closure_runtime: Vec<&str> = closure_undefined
            .iter()
            .map(|symbol| canonical_archive_symbol(symbol))
            .filter(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_"))
            .collect();
        if !forbidden_closure_runtime.is_empty() {
            return Err(format!(
                "compiler backfill closure has forbidden runtime/provider dependencies: {}",
                forbidden_closure_runtime.join(", ")
            ));
        }

        let localize_symbols: Vec<&String> = closure_defined
            .keys()
            .filter(|symbol| !manifest_raw.contains(*symbol))
            .collect();
        let localize_text = localize_symbols
            .iter()
            .map(|symbol| symbol.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        std::fs::write(
            &localize_path,
            if localize_text.is_empty() {
                String::new()
            } else {
                localize_text + "\n"
            },
        )
        .map_err(|err| format!("failed to write compiler backfill localization list: {err}"))?;

        let objcopy = find_objcopy_tool().ok_or_else(|| missing_llvm_tool_error("llvm-objcopy") + " (compiler backfill)")?;
        let command_output = std::process::Command::new(&objcopy)
            .arg(format!("--localize-symbols={}", localize_path.display()))
            .arg("--remove-section=.init_array")
            .arg("--remove-section=.init_array.*")
            .arg("--remove-section=.ctors")
            .arg("--remove-section=.ctors.*")
            .arg("--remove-section=.fini_array")
            .arg("--remove-section=.fini_array.*")
            .arg("--remove-section=.dtors")
            .arg("--remove-section=.dtors.*")
            .arg("--remove-section=__mod_init_func")
            .arg("--remove-section=__mod_term_func")
            .arg("--remove-section=__DATA,__mod_init_func")
            .arg("--remove-section=__DATA,__mod_term_func")
            .arg(&closure_object)
            .arg(&localized_object)
            .output()
            .map_err(|err| format!("failed to execute compiler backfill objcopy: {err}"))?;
        if !command_output.status.success() {
            return Err(format!(
                "compiler backfill objcopy failed: {}",
                String::from_utf8_lossy(&command_output.stderr).trim()
            ));
        }

        let (localized_defined, localized_undefined) = archive_global_symbols(&localized_object)?;
        for export in &manifest {
            let count: usize = localized_defined
                .iter()
                .filter(|(symbol, _)| canonical_archive_symbol(symbol) == export)
                .map(|(_, count)| *count)
                .sum();
            if count != 1 {
                return Err(format!(
                    "localized compiler backfill export `{export}` has {count} definitions"
                ));
            }
        }
        for symbol in localized_defined.keys() {
            let canonical = canonical_archive_symbol(symbol);
            if !manifest.contains(canonical) {
                return Err(format!(
                    "compiler backfill retained unexpected global export `{canonical}`"
                ));
            }
        }
        let forbidden_undefined: Vec<&str> = localized_undefined
            .iter()
            .map(|symbol| canonical_archive_symbol(symbol))
            .filter(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_"))
            .collect();
        if !forbidden_undefined.is_empty() {
            return Err(format!(
                "compiler backfill has forbidden runtime/provider dependencies: {}",
                forbidden_undefined.join(", ")
            ));
        }

        let output_symbols: BTreeSet<String> = localized_defined
            .keys()
            .map(|symbol| canonical_archive_symbol(symbol).to_string())
            .collect();
        for provider in provider_archives {
            let (provider_defined, _) = archive_global_symbols(provider)?;
            if provider_defined.is_empty() {
                return Err(format!(
                    "provider archive {} defines no global symbols",
                    provider.display()
                ));
            }
            let overlap: Vec<String> = provider_defined
                .keys()
                .map(|symbol| canonical_archive_symbol(symbol))
                .filter(|symbol| output_symbols.contains(*symbol))
                .map(str::to_string)
                .collect();
            if !overlap.is_empty() {
                return Err(format!(
                    "compiler backfill overlaps provider archive {}: {}",
                    provider.display(),
                    overlap.join(", ")
                ));
            }
        }

        let forbidden_sections = forbidden_archive_sections(&localized_object)?;
        if !forbidden_sections.is_empty() {
            return Err(format!(
                "compiler backfill retained constructor/destructor sections: {}",
                forbidden_sections.join(", ")
            ));
        }

        let archive_tool = find_archive_tool()?;
        let archive_result = archive_create_command(
            &archive_tool,
            &output,
            std::slice::from_ref(&localized_object),
            false,
            true,
        )
        .output()
        .map_err(|err| format!("failed to execute deterministic archive tool {archive_tool}: {err}"))?;
        if !archive_result.status.success() {
            return Err(format!(
                "failed to create compiler backfill archive: {}",
                String::from_utf8_lossy(&archive_result.stderr).trim()
            ));
        }
        let members = archive_list_command(&archive_tool, &output)
            .output()
            .map_err(|err| format!("failed to inspect compiler backfill archive members: {err}"))?;
        let member_stdout = String::from_utf8_lossy(&members.stdout);
        let member_names: Vec<&str> = member_stdout.lines().filter(|line| !line.trim().is_empty()).collect();
        if !members.status.success() || member_names != ["compiler_backfill_local.o"] {
            return Err(format!(
                "compiler backfill archive must contain exactly compiler_backfill_local.o (found {})",
                member_names.join(", ")
            ));
        }
        let (output_defined, output_undefined) = archive_global_symbols(&output)?;
        if output_defined != localized_defined || output_undefined != localized_undefined {
            return Err("compiler backfill archive symbol table changed while archiving".to_string());
        }
        let output_sections = forbidden_archive_sections(&output)?;
        if !output_sections.is_empty() {
            return Err(format!(
                "compiler backfill archive retained constructor/destructor sections: {}",
                output_sections.join(", ")
            ));
        }
        Ok(output.clone())
    })();

    let _ = std::fs::remove_file(&closure_object);
    let _ = std::fs::remove_file(&localized_object);
    let _ = std::fs::remove_file(&localize_path);
    if result.is_err() {
        let _ = std::fs::remove_file(&output);
    }
    result
}

/// Error type for LLVM constructor stripping failures (LIM-010).
#[derive(Debug)]
pub(crate) enum StripError {
    ObjcopyNotFound,
    ObjcopyFailed { exit_code: Option<i32>, stderr: String },
    VerificationFailed { sections: Vec<String> },
}

impl std::fmt::Display for StripError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StripError::ObjcopyNotFound => write!(
                f,
                "[LIM-010] no llvm-objcopy was found, so LLVM static constructors could not \
                 be removed from the archive. Linking it unstripped re-registers LLVM's CLI options \
                 twice and segfaults Stage 3 (exit 139). {}",
                missing_llvm_tool_error("llvm-objcopy")
            ),
            StripError::ObjcopyFailed { exit_code, stderr } => write!(
                f,
                "[LIM-010] objcopy failed to remove LLVM static constructors (exit {}): {}",
                match exit_code {
                    Some(code) => code.to_string(),
                    None => "signal/spawn-failure".to_string(),
                },
                stderr.trim()
            ),
            StripError::VerificationFailed { sections } => write!(
                f,
                "[LIM-010] the stripped archive still carries constructor section(s) {}. \
                 Linking it would re-run LLVM's global constructors and segfault Stage 3 (exit 139).",
                sections.join(", ")
            ),
        }
    }
}

/// Result of the LIM-010 post-strip post-condition check.
///
/// `Unverifiable` exists so that "we could not check" is a distinct value from
/// "we checked and it was clean". Collapsing the two is the silent fallback this
/// type was introduced to eliminate: an archive that still carries `.init_array`
/// is exactly what segfaults Stage 3, and reporting it as verified hides that.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum VerifyOutcome {
    /// A section-dump tool ran and confirmed no constructor sections remain.
    Verified,
    /// No usable section-dump tool, so the post-condition was NOT checked.
    Unverifiable(String),
}

/// Find an objdump (or llvm-objdump) tool for archive verification.
fn find_objdump_tool() -> Option<String> {
    for prefix in &[
        // Unversioned brew llvm first: release.yml exports its lib/ in
        // DYLD_LIBRARY_PATH, so llvm@18's llvm-objdump would bind the newer
        // libLLVM.dylib and abort in dyld (run 39383952486, darwin-x86_64).
        "/opt/homebrew/opt/llvm/bin",
        "/usr/local/opt/llvm/bin",
        "/opt/homebrew/opt/llvm@18/bin",
        "/usr/local/opt/llvm@18/bin",
    ] {
        let path = format!("{prefix}/llvm-objdump");
        if std::path::Path::new(&path).exists() {
            return Some(path);
        }
    }
    if std::process::Command::new("llvm-objdump")
        .arg("--version")
        .output()
        .is_ok()
    {
        return Some("llvm-objdump".to_string());
    }
    // Fall back to readelf which is more commonly available on Linux
    if std::process::Command::new("readelf").arg("--version").output().is_ok() {
        return Some("readelf".to_string());
    }
    if std::process::Command::new("objdump").arg("--version").output().is_ok() {
        return Some("objdump".to_string());
    }
    None
}

/// Verify that a stripped archive has no `.init_array` or `.ctors` sections remaining.
pub(crate) fn verify_stripped_archive(archive_path: &Path) -> Result<VerifyOutcome, StripError> {
    let tool = match find_objdump_tool() {
        Some(t) => t,
        // NOT `Ok(())`: with no tool the post-condition is unchecked, not met.
        None => {
            return Ok(VerifyOutcome::Unverifiable(
                "no llvm-objdump, objdump or readelf is available to dump section headers".to_string(),
            ))
        }
    };

    let output = if tool.contains("readelf") {
        std::process::Command::new(&tool).arg("-S").arg(archive_path).output()
    } else {
        std::process::Command::new(&tool).arg("-h").arg(archive_path).output()
    };

    let output = match output {
        Ok(o) => o,
        // NOT `Ok(())`: the tool never produced section headers, so nothing was checked.
        Err(err) => {
            return Ok(VerifyOutcome::Unverifiable(format!(
                "`{tool}` could not be run to dump section headers: {err}"
            )))
        }
    };

    let stdout = String::from_utf8_lossy(&output.stdout);
    let fields: Vec<&str> = stdout.split_whitespace().collect();
    let forbidden = [".init_array", ".ctors", ".fini_array", ".dtors"];
    let remaining: Vec<String> = forbidden
        .iter()
        .filter(|sec| fields.contains(sec))
        .map(|sec| sec.to_string())
        .collect();

    if remaining.is_empty() {
        Ok(VerifyOutcome::Verified)
    } else {
        Err(StripError::VerificationFailed { sections: remaining })
    }
}

/// Strip LLVM static constructors from a static archive to prevent segfaults (LIM-010).
///
/// Uses `llvm-objcopy` directly on the archive file to remove constructor/destructor
/// sections from every member, preserving duplicate-named members (e.g. multiple
/// `Error.cpp.o`) that `ar x` would silently overwrite.
pub(crate) fn strip_llvm_constructors(lib: &Path, temp_dir: &Path) -> Result<PathBuf, StripError> {
    let objcopy = match find_objcopy_tool() {
        Some(cmd) => cmd,
        None => return Err(StripError::ObjcopyNotFound),
    };

    let archive_path = safe_canonicalize(lib);
    let filtered = temp_dir.join("libsimple_native_all_stripped.a");

    let mut cmd = std::process::Command::new(&objcopy);
    // Keep priority-tagged runtime constructors (for example Rust's
    // `.init_array.00099`); they are not LLVM's plain global ctor section.
    cmd.arg("--remove-section=.init_array")
        .arg("--remove-section=.ctors")
        .arg("--remove-section=.fini_array")
        .arg("--remove-section=.dtors");
    // NOTE(2026-04-15): we deliberately do NOT strip __DATA,__mod_init_func /
    // __mod_term_func on macOS even though LIM-010 (LLVM static constructor
    // segfault) used to require it. ObjC class registration also lives in
    // __mod_init_func, and stripping it leaves NSApplication / NSWindow
    // un-registered, so the first AppKit method dispatch goes through the
    // forwarding path and crashes inside dyld with a NULL selector name (see
    // crash analysis in src/runtime/hosted/cocoa.rs comments). LIM-010 only
    // affects the LLVM backend, which is opt-in via `--backend=llvm-lib`.
    cmd.arg(&archive_path).arg(&filtered);

    let output = cmd.output().map_err(|e| StripError::ObjcopyFailed {
        exit_code: None,
        stderr: format!("failed to execute objcopy: {e}"),
    })?;
    if !output.status.success() {
        return Err(StripError::ObjcopyFailed {
            exit_code: output.status.code(),
            stderr: String::from_utf8_lossy(&output.stderr).to_string(),
        });
    }

    // The post-condition may come back "unchecked" rather than "clean". Say so:
    // an unverified archive that still carries .init_array is precisely what
    // segfaults Stage 3, and a stripper that reports unchecked as success is the
    // silent fallback LIM-010 keeps being reintroduced through.
    //
    // Both sinks are deliberate. `tracing::warn!` is the structured record, but
    // the driver's default EnvFilter is `error` (driver/src/log.rs), so on a
    // normal run it emits nothing at all; `eprintln!` is what the user actually
    // sees. Dropping either one makes this diagnostic inert.
    if let VerifyOutcome::Unverifiable(reason) = verify_stripped_archive(&filtered)? {
        eprintln!(
            "warning: [LIM-010] stripped archive {} was NOT verified: {}. \
             Constructor sections may remain; if Stage 3 exits 139, this is why.",
            filtered.display(),
            reason
        );
        tracing::warn!(
            archive = %filtered.display(),
            reason = %reason,
            "[LIM-010] stripped archive post-condition not verified"
        );
    }

    Ok(filtered)
}

/// Check if a mangled symbol name refers to a C standard library / system function.
#[cfg(any(
    target_os = "android",
    target_os = "ios",
    target_os = "macos",
    target_os = "freebsd",
    target_os = "linux",
    target_os = "windows"
))]
pub(crate) fn is_system_symbol(sym: &str) -> bool {
    #[cfg(target_os = "windows")]
    {
        let name = sym.strip_prefix('_').unwrap_or(sym);
        return is_windows_system_name(sym)
            || is_windows_system_name(name)
            || is_windows_system_prefix(sym)
            || is_windows_system_prefix(name);
    }
    #[cfg(not(target_os = "windows"))]
    {
        let name = sym.strip_prefix('_').unwrap_or(sym);
        let versionless = sym.split('@').next().unwrap_or(sym);
        let versionless_name = name.split('@').next().unwrap_or(name);
        if is_known_system_name(sym)
            || is_known_system_name(name)
            || is_known_system_name(versionless)
            || is_known_system_name(versionless_name)
        {
            return true;
        }
        if cfg!(target_os = "macos") {
            return is_macos_system_symbol(sym);
        }
        false
    }
}

pub(crate) fn is_system_symbol_for_target(sym: &str, target: simple_common::target::Target) -> bool {
    if target.os == simple_common::target::TargetOS::Windows {
        let name = sym.strip_prefix('_').unwrap_or(sym);
        // i686 stdcall decoration: `_Name@N` (N = arg bytes).
        let name = match name.rsplit_once('@') {
            Some((base, n)) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => base,
            _ => name,
        };
        return is_windows_system_name(sym)
            || is_windows_system_name(name)
            || is_windows_system_prefix(sym)
            || is_windows_system_prefix(name);
    }
    is_system_symbol(sym)
}

/// Return true for libgcc/compiler-rt low-level helper names.
///
/// Freestanding links must resolve these from compiler-rt/libgcc, not from the
/// weak unresolved-symbol stubs. Stubbing these would make RV32 soft-float
/// programs link while producing incorrect arithmetic at runtime.
pub(crate) fn is_compiler_rt_builtin_symbol(sym: &str) -> bool {
    let name = sym.strip_prefix('_').unwrap_or(sym);
    if !sym.starts_with("__") && !name.starts_with("__") {
        return false;
    }
    // GCC's x86 CPU-feature-dispatch support symbols, defined with real
    // bodies/data in libgcc's `cpuinfo.o` (`__cpu_indicator_init` a function,
    // `__cpu_model`/`__cpu_features2` `.bss` data) and referenced whenever
    // generated code uses `__builtin_cpu_supports`/`__builtin_cpu_init`. An
    // exact-name check (not a prefix) avoids swallowing an unrelated
    // application symbol that merely starts with "__cpu". Weak-stubbing
    // `__cpu_model` here fabricated a *function* returning a nil sentinel
    // under the same name as libgcc's *data* symbol, which collided at final
    // link as "multiple definition of `__cpu_model`" (Windows/MinGW GNU
    // lane, `windows_mingw()` in link_config.rs, whose `system_scan_libs` is
    // empty so this stub generator never sees libgcc's real definition).
    let cpu_dispatch_exact = ["__cpu_model", "__cpu_indicator_init", "__cpu_features2"];
    if cpu_dispatch_exact.contains(&sym) || cpu_dispatch_exact.contains(&name) {
        return true;
    }
    let builtin_prefixes = [
        "__add",
        "__sub",
        "__mul",
        "__div",
        "__mod",
        "__udiv",
        "__umod",
        "__udivmod",
        "__ashl",
        "__ashr",
        "__lshr",
        "__cmp",
        "__ucmp",
        "__neg",
        "__clz",
        "__ctz",
        "__popcount",
        "__parity",
        "__bswap",
        "__fix",
        "__fixuns",
        "__float",
        "__floatun",
        "__extend",
        "__trunc",
        "__eq",
        "__ne",
        "__lt",
        "__le",
        "__gt",
        "__ge",
        "__unord",
        "__powi",
        "__multi3",
    ];
    builtin_prefixes
        .iter()
        .any(|prefix| sym.starts_with(prefix) || name.starts_with(prefix))
}

fn is_windows_system_name(name: &str) -> bool {
    matches!(
        name,
        "malloc"
            | "_GLOBAL_OFFSET_TABLE_"
            | "calloc"
            | "realloc"
            | "free"
            | "aligned_alloc"
            | "posix_memalign"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "memchr"
            | "strlen"
            | "strcmp"
            | "strncmp"
            | "strcpy"
            | "strncpy"
            | "strcat"
            | "strdup"
            | "strerror"
            | "strcasestr"
            | "strstr"
            | "strchr"
            | "strrchr"
            | "wcscmp"
            | "wcscpy"
            | "strtol"
            | "strtoul"
            | "strtod"
            | "printf"
            | "fprintf"
            | "sprintf"
            | "snprintf"
            | "puts"
            | "fputs"
            | "fputc"
            | "fwrite"
            | "fread"
            | "fopen"
            | "fclose"
            | "fflush"
            | "fgetc"
            | "fgets"
            | "fseek"
            | "ftell"
            | "open"
            | "read"
            | "write"
            | "close"
            | "mkdir"
            | "remove"
            | "rename"
            | "rewind"
            // Objective-C runtime / Darwin libc names may appear in
            // cross-platform unresolved-symbol scans; never synthesize stubs
            // for these ABI-owned symbols on non-Darwin hosts.
            | "class_addMethod"
            | "ivar_getName"
            | "method_getImplementation"
            | "protocol_getName"
            | "stat"
            | "strtoll"
            | "_lseeki64"
            | "exit"
            | "_exit"
            | "abort"
            | "raise"
            | "atexit"
            | "getenv"
            | "system"
            | "sqrt"
            | "sqrtf"
            | "sin"
            | "sinf"
            | "cos"
            | "cosf"
            | "tan"
            | "tanf"
            | "acos"
            | "acosf"
            | "asin"
            | "asinf"
            | "atan"
            | "atan2"
            | "atan2f"
            | "atanf"
            | "cbrt"
            | "cbrtf"
            | "cosh"
            | "coshf"
            | "exp"
            | "expf"
            | "fma"
            | "fmaf"
            | "log"
            | "log10"
            | "log10f"
            | "log2"
            | "log2f"
            | "logf"
            | "pow"
            | "powf"
            | "fabs"
            | "fabsf"
            | "ceil"
            | "ceilf"
            | "floor"
            | "floorf"
            | "round"
            | "roundf"
            | "fmod"
            | "fmodf"
            | "sinh"
            | "sinhf"
            | "tanh"
            | "tanhf"
            | "trunc"
            | "truncf"
            | "_hypot"
            | "hypot"
            | "qsort"
            | "bsearch"
            | "abs"
            | "labs"
            | "rand"
            | "srand"
            | "isdigit"
            | "isalpha"
            | "isspace"
            | "tolower"
            | "toupper"
            | "setlocale"
            | "time"
            | "clock"
            | "__security_cookie"
            | "__security_check_cookie"
            | "__GSHandlerCheck"
            | "___chkstk_ms"
            // i686 MinGW stack probe (compiler-rt chkstk2.S); i386 COFF
            // decorates it to `__alloca`. A stub skips guard-page probing.
            | "_alloca"
            | "__main"
            | "__popcountdi2"
            | "__acrt_iob_func"
            | "__stdio_common_vfprintf"
            | "__stdio_common_vsprintf"
            | "clock_gettime"
            | "_CxxThrowException"
            | "__CxxFrameHandler3"
            | "_tls_index"
            | "_tls_used"
            | "AddVectoredExceptionHandler"
            | "AssignProcessToJobObject"
            | "BCryptGenRandom"
            | "CancelIo"
            | "CloseHandle"
            | "CoCreateGuid"
            | "CoTaskMemFree"
            | "CompareStringOrdinal"
            | "CreateFileMappingW"
            | "DeviceIoControl"
            | "DiscardVirtualMemory"
            | "DuplicateHandle"
            | "FlushFileBuffers"
            | "FlushViewOfFile"
            | "FormatMessageW"
            | "FreeEnvironmentStringsW"
            | "GetConsoleMode"
            | "GetCurrentProcess"
            | "GetLogicalProcessorInformation"
            | "GetSystemInfo"
            | "LoadLibraryA"
            | "LoadLibraryExA"
            | "LoadLibraryW"
            | "LockFileEx"
            | "MapViewOfFile"
            | "Module32FirstW"
            | "Module32NextW"
            | "PrefetchVirtualMemory"
            | "QueryPerformanceCounter"
            | "QueryPerformanceFrequency"
            | "ReadFile"
            | "ReadFileEx"
            | "RoOriginateErrorW"
            | "SHGetKnownFolderPath"
            | "SetConsoleMode"
            | "SystemFunction036"
            | "UnmapViewOfFile"
            | "VirtualProtect"
            | "lstrlenW"
            // The MSVC link config has no system symbol scan, so any Win32 or
            // UCRT import missing from this list was fabricated as a return-3
            // stub that shadowed the real kernel32/bcrypt/psapi/d3d11/ucrt
            // definition. The windows-x86_64 release stage1 then SEGV'd on
            // native-build (release.yml run 39348340950, 33 stubs).
            | "AcquireSRWLockExclusive"
            | "AcquireSRWLockShared"
            | "ReleaseSRWLockExclusive"
            | "ReleaseSRWLockShared"
            | "BCryptCloseAlgorithmProvider"
            | "BCryptCreateHash"
            | "BCryptDestroyHash"
            | "BCryptFinishHash"
            | "BCryptHashData"
            | "BCryptOpenAlgorithmProvider"
            | "D3D11CreateDevice"
            | "GlobalMemoryStatusEx"
            | "InitializeProcThreadAttributeList"
            | "UpdateProcThreadAttribute"
            | "K32GetProcessMemoryInfo"
            | "QueryInformationJobObject"
            | "ResumeThread"
            | "Sleep"
            | "TerminateJobObject"
            | "TerminateProcess"
            | "_fstat64i32"
            | "_localtime64_s"
            | "_time64"
            | "ferror"
            | "signal"
            | "wcscat"
            | "wcschr"
            | "wcslen"
            | "wcsncmp"
            | "wcsrchr"
            // Imports of the src/runtime C sources compiled for
            // x86_64-pc-windows-msvc (clang-cl/UCRT headers) that the
            // list above still missed. Measured by compiling every owned
            // src/runtime/*.c for the MSVC target and filtering its undefined
            // symbols through this classifier: each was otherwise stubbed and
            // shadowed its ucrt/vcruntime/msvcrt/oldnames/mswsock definition.
            | "TransmitFile"
            | "__chkstk"
            | "_fltused"
            | "_access"
            | "_aligned_free"
            | "_aligned_malloc"
            | "_chmod"
            | "_chsize_s"
            | "_commit"
            | "_controlfp_s"
            | "_errno"
            | "_fdopen"
            | "_fflush_nolock"
            | "_fileno"
            | "_fstat64"
            | "_ftelli64"
            | "_fullpath"
            | "_get_osfhandle"
            | "_getcwd"
            | "_getpid"
            | "_lock_file"
            | "_pclose"
            | "_popen"
            | "_putenv_s"
            | "_rmdir"
            | "_set_fmode"
            | "_set_thread_local_invalid_parameter_handler"
            | "_setmode"
            | "_spawnvp"
            | "_stat64i32"
            | "_stricmp"
            | "_strnicmp"
            | "_unlink"
            | "_unlock_file"
            | "_wassert"
            | "_wcsicmp"
            | "_wcsnicmp"
            | "_wfopen"
            | "_wfopen_s"
            | "_wmkdir"
            | "_wstat64"
            | "feof"
            | "fopen_s"
            | "getpid"
            | "ldexp"
            | "putchar"
            | "rmdir"
            | "strtok_s"
            | "ungetc"
            | "unlink"
    )
}

fn is_windows_system_prefix(name: &str) -> bool {
    name.starts_with("__imp_")
        || name.starts_with("__mingw_")
        || name.starts_with("__p__")
        || name.starts_with("__std_")
        || name.starts_with("__acrt_")
        || name.starts_with("__stdio_common_")
        || name.starts_with("__security_")
        || name.starts_with("__Cxx")
        || name.starts_with("_Cxx")
        || name.starts_with("_tls_")
        || name.starts_with("_Z")
        || name.starts_with("__Z")
        || name.starts_with("Rtl")
        || name.starts_with("Nt")
        || name.starts_with("Get")
        || name.starts_with("Set")
        || name.starts_with("Create")
        || name.starts_with("Close")
        || name.starts_with("Delete")
        || name.starts_with("Duplicate")
        || name.starts_with("Derive")
        || name.starts_with("Flush")
        || name.starts_with("Map")
        || name.starts_with("Unmap")
        || name.starts_with("Virtual")
        || name.starts_with("Wait")
        || name.starts_with("WideChar")
        || name.starts_with("MultiByte")
        || name.starts_with("Heap")
        || name.starts_with("Local")
        || name.starts_with("Open")
        || name.starts_with("AllocateAnd")
        || name.starts_with("Convert")
        || name.starts_with("FreeSid")
        || name.starts_with("IsValidSid")
        || name.starts_with("EqualSid")
        || name.starts_with("SH")
        || name.starts_with("PropVariant")
        || name.starts_with("Variant")
        || name.starts_with("WSA")
}

fn is_macos_system_symbol(sym: &str) -> bool {
    // macOS ABI-variant suffixes (`realpath$DARWIN_EXTSN`, `fopen$UNIX2003`, ...) alias
    // the plain libc entry point; classify them by their base name.
    let sym = sym.split('$').next().unwrap_or(sym);
    let name = sym.strip_prefix('_').unwrap_or(sym);

    // After stripping the `$`-variant suffix, re-check the shared libc/libm table so
    // ABI-variant aliases (e.g. `realpath$DARWIN_EXTSN`) resolve to their base entry.
    if is_known_system_name(sym) || is_known_system_name(name) {
        return true;
    }

    if matches!(
        name,
        "__stderrp" | "__stdinp" | "__stdoutp" | "_stderrp" | "_stdinp" | "_stdoutp"
    ) {
        return true;
    }

    if name.starts_with("_Z")
        || name.starts_with("__Z")
        || name.starts_with("_ZN")
        || name.starts_with("_ZT")
        || name.starts_with("_ZS")
        || name.starts_with("__cxa_")
        || name.starts_with("__cxx")
    {
        return true;
    }

    if name.starts_with("objc_")
        || name.starts_with("_objc_")
        || name.starts_with("OBJC_")
        || name.starts_with("class_")
        || name.starts_with("ivar_")
        || name.starts_with("method_")
        || name.starts_with("protocol_")
    {
        return true;
    }

    if name.starts_with("CF")
        || name.starts_with("kCF")
        || name.starts_with("CC")
        || name.starts_with("Sec")
        || name.starts_with("kSec")
        || name.starts_with("IORegistr")
        || name.starts_with("IOService")
        || name.starts_with("IOObject")
        || name.starts_with("SCDynamic")
        || name.starts_with("SCNetwork")
        || name.starts_with("kSC")
        || name.starts_with("NSApp")
        || name.starts_with("NSView")
        || name.starts_with("NSWindow")
        || name.starts_with("NSFile")
        || name.starts_with("NSKey")
        || name.starts_with("NSConcrete")
        || name.starts_with("_NSGet")
        || name.starts_with("_NSConcrete")
        || name.starts_with("dispatch_")
        || name.starts_with("_dispatch_")
        || name.starts_with("xpc_")
        || name.starts_with("notify_")
        || name.starts_with("os_log")
        || name.starts_with("Block_")
        || name.starts_with("_Block_")
    {
        return true;
    }

    if matches!(
        name,
        "arc4random"
            | "arc4random_buf"
            | "arc4random_uniform"
            | "__error"
            | "__maskrune"
            | "__tolower"
            | "__toupper"
            | "_NSGetExecutablePath"
            | "proc_listallpids"
            | "proc_pidinfo"
            | "_NSGetEnviron"
            | "_NSGetArgc"
            | "_NSGetArgv"
            | "__NSConcreteStackBlock"
            | "__NSConcreteGlobalBlock"
            | "os_unfair_lock_lock"
            | "os_unfair_lock_unlock"
            | "mach_absolute_time"
            | "mach_timebase_info"
            | "mach_task_self_"
            | "vm_allocate"
            | "vm_deallocate"
            | "kevent"
            | "kqueue"
            | "pipe2"
            | "flock"
            | "ftruncate"
            | "pread"
            | "pwrite"
            | "writev"
            | "readv"
            | "getifaddrs"
            | "freeifaddrs"
            | "if_nametoindex"
            | "sysctl"
            | "sysctlbyname"
            | "proc_pidpath"
            | "issetugid"
            | "sandbox_check"
            | "cfgetispeed"
            | "cfgetospeed"
            | "clock_getres"
            | "clock_settime"
            | "fsetattrlist"
            | "setattrlist"
            | "getegid"
            | "getgid"
            | "getpeereid"
            | "mkfifo"
            | "recvmsg"
            | "sendfile"
            | "sendmsg"
            | "sigaltstack"
            | "sigdelset"
            | "sigismember"
            | "socketpair"
    ) {
        return true;
    }

    if name.starts_with("pthread_") || name.starts_with("dispatch_") || name.starts_with("mach_") {
        return true;
    }

    // Symbols provided by the C libraries linked alongside `libsimple_native_all.a`
    // (see `PlatformLinkConfig::macos()` / `macos_frameworks()`): libffi, libedit,
    // zlib/zstd, libxml2, libncurses/terminfo, libobjc, plus low-level runtime/dyld/
    // TLS/unwind helpers from libSystem. These resolve from the real `-l`/`-framework`
    // flags at link time, so they must not be weak-stubbed (stubbing wins over the real
    // definition and produces a broken binary).
    if name.starts_with("ffi_")          // libffi
        || name.starts_with("el_")       // libedit
        || name.starts_with("history")   // libedit
        || name.starts_with("tok_")      // libedit
        || name.starts_with("xml")       // libxml2
        || name.starts_with("ZSTD_")     // zstd
        || name.starts_with("MTL")       // Metal framework
        || name.starts_with("Unwind_")   // libunwind / libSystem
        || name.starts_with("_Unwind_")
        || name.starts_with("dyld_")     // dyld image introspection
        || name.starts_with("_dyld_")
        || name.starts_with("tlv_")      // thread-local-variable runtime
        || name.starts_with("_tlv_")
    {
        return true;
    }

    // libz (zlib) and libncurses/terminfo entry points (no common prefix).
    if matches!(
        name,
        // zlib
        "compress" | "compress2" | "compressBound" | "uncompress" | "crc32" | "crc32_combine"
            | "adler32" | "adler32_combine" | "deflate" | "deflateInit_" | "deflateInit2_"
            | "deflateEnd" | "deflateBound" | "inflate" | "inflateInit_" | "inflateInit2_"
            | "inflateEnd" | "zlibVersion"
            // libncurses / terminfo (used transitively by libedit)
            | "setupterm" | "del_curterm" | "set_curterm" | "tigetnum" | "tigetstr" | "tigetflag"
            | "tparm" | "tputs"
            // libobjc runtime (also reachable via Foundation framework)
            | "class_getName" | "class_isMetaClass" | "object_getClass" | "sel_getName"
            | "sel_registerName" | "objc_msgSend" | "objc_getClass" | "objc_lookUpClass"
            // libiconv
            | "iconv" | "iconv_open" | "iconv_close"
    ) {
        return true;
    }

    // Additional libc / libm / libSystem entry points referenced by the combined
    // archive that are missing from `is_known_system_name` above. All resolve from
    // `-lSystem` (already in the macOS lib list); they only need to be kept out of the
    // stub set so the real definitions win.
    if matches!(
        name,
        // libm
        "cbrt" | "cbrtf" | "cosh" | "sinh" | "tanh" | "exp2" | "exp2f" | "exp10" | "_exp10"
            | "hypot" | "hypotf" | "ldexp" | "ldexpf" | "log1p" | "log1pf" | "log2f" | "modf"
            | "modff" | "feclearexcept" | "fetestexcept" | "fegetround" | "fesetround"
            | "sincos" | "sincosf" | "_sincos_stret" | "__sincos_stret" | "sincos_stret"
            | "__exp10"
            // libc string / stdio / formatting
            | "atoi" | "atol" | "atoll" | "atof" | "bzero" | "memccpy" | "strcasecmp"
            | "strncasecmp" | "strnlen" | "strpbrk" | "strspn" | "strcspn" | "strsep"
            | "strsignal" | "strerror_r" | "strtof" | "strftime" | "strptime" | "putchar"
            | "fgetc" | "getc" | "ungetc" | "scanf" | "sscanf" | "fscanf" | "vsnprintf"
            | "vfprintf" | "vprintf" | "vsprintf" | "remove" | "uuid_unparse" | "uuid_generate"
            // libc process / fs / signals / misc
            | "alarm" | "pause" | "raise" | "wait" | "wait4" | "waitid" | "execv" | "execvp"
            | "execvpe" | "chmod" | "fchmod" | "chown" | "fchown" | "lchown" | "chroot"
            | "umask" | "link" | "linkat" | "unlinkat" | "openat" | "fstatat" | "statfs"
            | "fstatfs" | "fsync" | "fdatasync" | "futimens" | "utimensat" | "isatty"
            | "openpty" | "ttyname" | "ttyname_r" | "ptsname" | "grantpt" | "unlockpt"
            | "posix_openpt" | "tcgetattr" | "tcsetattr" | "tcdrain" | "tcflush" | "cfmakeraw"
            | "getentropy" | "getrandom" | "getpagesize" | "getrlimit" | "setrlimit"
            | "getrusage" | "getpriority" | "setpriority" | "getsid" | "setsid" | "setpgid"
            | "getpgid" | "setgid" | "setuid" | "setgroups" | "getgroups" | "getpeername"
            | "getsockname" | "shutdown" | "gethostuuid" | "gethostname" | "sethostname"
            | "gai_strerror" | "getnameinfo" | "sigprocmask" | "sigpending" | "sigsuspend"
            | "sigwait" | "longjmp" | "setjmp" | "_setjmp" | "_longjmp" | "siglongjmp"
            | "sigsetjmp" | "gmtime_r" | "localtime_r" | "mktime" | "timegm" | "asctime_r"
            | "ctime_r" | "sched_yield" | "shm_open" | "shm_unlink" | "madvise"
            | "posix_madvise" | "msync" | "mlock" | "munlock" | "backtrace"
            | "backtrace_symbols" | "dladdr" | "dlinfo" | "getpwnam_r" | "getgrnam_r"
            | "getgrgid_r" | "getpwnam" | "uname" | "putenv"
            // Apple-specific copyfile / clonefile / malloc-zone / mach / objc-glue
            | "copyfile" | "fcopyfile" | "copyfile_state_alloc" | "copyfile_state_free"
            | "copyfile_state_get" | "copyfile_state_set" | "clonefile" | "fclonefileat"
            | "clonefileat" | "malloc_default_zone" | "malloc_zone_statistics"
            | "malloc_zone_malloc" | "malloc_size" | "malloc_good_size"
            | "memset_pattern16" | "memset_pattern8" | "memset_pattern4"
            | "sys_icache_invalidate" | "sys_dcache_flush" | "proc_pid_rusage"
            | "task_get_exception_ports" | "task_set_exception_ports"
            // low-level C runtime / EH glue resolved by libSystem / compiler-rt
            | "__assert_rtn" | "_assert_rtn" | "__chkstk_darwin" | "_chkstk_darwin"
            | "__register_frame" | "_register_frame" | "__deregister_frame"
            | "_deregister_frame" | "__dso_handle" | "_dso_handle" | "__memcpy_chk"
            | "_memcpy_chk" | "__memmove_chk" | "__memset_chk" | "__strcpy_chk"
            | "__strcat_chk" | "__snprintf_chk" | "__sprintf_chk" | "__vsnprintf_chk"
            | "__gxx_personality_v0" | "_gxx_personality_v0" | "__DefaultRuneLocale"
            | "_DefaultRuneLocale" | "__Exit" | "_Exit"
    ) {
        return true;
    }

    false
}

fn is_known_system_name(name: &str) -> bool {
    if name.starts_with("_Z") || name.starts_with("__Z") {
        return true;
    }
    matches!(
        name,
        "malloc"
            // POSIX, present in glibc/musl/BSD libc alike. These used to be listed
            // only in is_macos_system_symbol, so on a Linux host they were
            // weak-stub candidates (test_cxx_abi_symbols_are_not_stub_candidates).
            | "clock_getres"
            // Cycle-170: the hosted candidate link's system scan missed these
            // libc entry points, so the stub fabricator gave them 8-byte
            // `return 3` bodies (measured: _mkdtemp = mov x0,#3; ret, which
            // made rt_secure_temp_dir's mkdtemp "succeed" without creating
            // the directory -- chmod then failed with ENOENT). Real libc
            // definitions must win on every hosted link.
            | "mkdtemp"
            | "mkstemp"
            | "wmemchr"
            | "flock"
            | "recvmsg"
            | "sendfile"
            | "sigaltstack"
            | "socketpair"
            | "_GLOBAL_OFFSET_TABLE_"
            | "GLOBAL_OFFSET_TABLE_"
            | "calloc"
            | "realloc"
            | "free"
            | "posix_memalign"
            | "aligned_alloc"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "memchr"
            | "strlen"
            | "strcmp"
            | "strncmp"
            | "strcpy"
            | "strncpy"
            | "strcat"
            | "strdup"
            | "strerror"
            | "strcasestr"
            | "strstr"
            | "strchr"
            | "strrchr"
            | "strtol"
            | "strtoul"
            | "strtod"
            | "strtoll"
            | "strtoull"
            | "printf"
            | "fprintf"
            | "sprintf"
            | "snprintf"
            | "puts"
            | "fputs"
            | "fputc"
            | "fwrite"
            | "fread"
            | "fgets"
            | "fopen"
            | "fclose"
            | "popen"
            | "pclose"
            | "fflush"
            | "fseek"
            | "ftell"
            | "rewind"
            | "feof"
            | "ferror"
            | "perror"
            | "fileno"
            | "fdopen"
            | "freopen"
            | "getline"
            | "getdelim"
            | "stdin"
            | "stdout"
            | "stderr"
            | "sqrt"
            | "sqrtf"
            | "sin"
            | "cos"
            | "tan"
            | "asin"
            | "acos"
            | "atan"
            | "atan2"
            | "exp"
            | "expf"
            | "log"
            | "logf"
            | "log2"
            | "log10"
            | "pow"
            | "powf"
            | "fabs"
            | "fabsf"
            | "ceil"
            | "ceilf"
            | "floor"
            | "floorf"
            | "round"
            | "roundf"
            | "fmod"
            | "fmodf"
            | "fmin"
            | "fmax"
            | "copysign"
            | "nan"
            | "isnan"
            | "isinf"
            | "trunc"
            | "truncf"
            | "exit"
            | "_exit"
            | "abort"
            | "raise"
            | "atexit"
            | "getenv"
            | "setenv"
            | "unsetenv"
            | "system"
            | "fork"
            | "execve"
            | "execvp"
            | "waitpid"
            | "kill"
            | "getpid"
            | "getppid"
            | "signal"
            | "sigaction"
            | "sigemptyset"
            | "sigfillset"
            | "sigaddset"
            | "pthread_create"
            | "pthread_join"
            | "pthread_detach"
            | "pthread_atfork"
            | "pthread_self"
            | "pthread_mutex_init"
            | "pthread_mutex_lock"
            | "pthread_mutex_unlock"
            | "pthread_mutex_destroy"
            | "pthread_rwlock_init"
            | "pthread_rwlock_destroy"
            | "pthread_rwlock_rdlock"
            | "pthread_rwlock_wrlock"
            | "pthread_rwlock_unlock"
            | "pthread_cond_init"
            | "pthread_cond_wait"
            | "pthread_cond_signal"
            | "pthread_cond_broadcast"
            | "pthread_cond_destroy"
            | "dlopen"
            | "dlclose"
            | "dlsym"
            | "dlerror"
            | "open"
            | "close"
            | "read"
            | "write"
            | "lseek"
            | "stat"
            | "fstat"
            | "lstat"
            | "mkdir"
            | "rmdir"
            | "unlink"
            | "rename"
            | "getcwd"
            | "chdir"
            | "access"
            | "realpath"
            | "readlink"
            | "symlink"
            | "opendir"
            | "readdir"
            | "readdir_r"
            | "closedir"
            | "dirfd"
            | "fdopendir"
            | "scandir"
            | "getdirentries64"
            | "socket"
            | "bind"
            | "listen"
            | "accept"
            | "connect"
            | "send"
            | "recv"
            | "sendto"
            | "recvfrom"
            | "setsockopt"
            | "getsockopt"
            | "getaddrinfo"
            | "freeaddrinfo"
            | "inet_ntop"
            | "inet_pton"
            | "htons"
            | "ntohs"
            | "htonl"
            | "time"
            | "clock"
            | "clock_gettime"
            | "gettimeofday"
            | "nanosleep"
            | "usleep"
            | "sleep"
            | "qsort"
            | "bsearch"
            | "abs"
            | "labs"
            | "rand"
            | "srand"
            | "isdigit"
            | "isalpha"
            | "isspace"
            | "tolower"
            | "toupper"
            | "mmap"
            | "munmap"
            | "mprotect"
            | "sysconf"
            | "pipe"
            | "dup"
            | "dup2"
            | "fcntl"
            | "ioctl"
            | "select"
            | "poll"
            | "gnu_get_libc_version"
            | "confstr"
            | "getauxval"
            | "dl_iterate_phdr"
            | "__libc_start_main"
            | "__cxa_atexit"
            | "__cxa_finalize"
            | "__cxa_thread_atexit_impl"
            | "__errno_location"
            | "__riscv_flush_icache" // glibc on riscv64 Linux (libgcc __clear_cache calls it)
            | "__stack_chk_fail"
            | "__stack_chk_guard"
            | "posix_spawn"
            | "posix_spawnattr_init"
            | "posix_spawnattr_setflags"
            | "posix_spawnattr_setsigdefault"
            | "posix_spawnattr_setsigmask"
            | "posix_spawnattr_setpgroup"
            | "posix_spawnattr_destroy"
            | "posix_spawn_file_actions_init"
            | "posix_spawn_file_actions_adddup2"
            | "posix_spawn_file_actions_addopen"
            | "posix_spawn_file_actions_addclose"
            | "posix_spawn_file_actions_destroy"
            | "posix_spawnp"
            | "setlocale"
            | "nl_langinfo"
            | "getpwuid_r"
            | "getuid"
            | "geteuid"
            | "prctl"
            | "sched_getaffinity"
            | "getrandom"
            | "syscall"
            | "__tls_get_addr"
            | "_Unwind_Backtrace"
            | "_Unwind_FindEnclosingFunction"
            | "_Unwind_GetCFA"
            | "_Unwind_GetDataRelBase"
            | "_Unwind_GetIP"
            | "_Unwind_GetIPInfo"
            | "_Unwind_GetLanguageSpecificData"
            | "_Unwind_GetRegionStart"
            | "_Unwind_GetTextRelBase"
            | "_Unwind_Resume"
            | "_Unwind_SetGR"
            | "_Unwind_SetIP"
            | "cfgetispeed"
            | "cfgetospeed"
            | "cfsetispeed"
            | "cfsetospeed"
            | "cfsetspeed"
            | "epoll_create1"
            | "epoll_ctl"
            | "epoll_wait"
            | "eventfd"
            | "futex"
            | "madvise"
            | "mremap"
            | "mincore"
            // glibc/POSIX names that were missing here and therefore became
            // weak-stub candidates on this host. This is the same defect the
            // "clock_getres/recvmsg/..." comment above records, and it is not
            // cosmetic: a fabricated stub returns the tagged-nil sentinel 3, so
            // a stubbed `bcmp` reports "different" for every comparison. On
            // aarch64 clang lowers equality-only memcmp to `bcmp`, so every
            // `text == text` and `starts_with` in a native-built binary
            // silently returned false — which is exactly how the Stage-3
            // admission planner rejected its own valid --bootstrap-reason.
            // A weak definition in the executable also wins over libc's, so
            // the linker never had a chance to fix it.
            | "bcmp"
            | "strncasecmp"
            | "strcasecmp"
            | "strpbrk"
            | "strtok_r"
            | "atoi"
            | "remove"
            | "fgetc"
            | "isatty"
            | "chmod"
            | "fchmod"
            | "fsync"
            | "ftruncate"
            | "pread"
            | "pwrite"
            | "openat"
            | "mkdirat"
            | "unlinkat"
            | "faccessat"
            | "getgid"
            | "getpgid"
            | "setpgid"
            | "gethostname"
            | "getpeername"
            | "getsockname"
            | "shutdown"
            | "setrlimit"
            | "sched_yield"
            | "localtime_r"
            | "dladdr"
            | "wait4"
            | "waitid"
            | "sigismember"
            | "sigpending"
            | "sigwait"
            | "tcgetattr"
            | "tcsetattr"
            | "pthread_once"
            | "pthread_sigmask"
            | "pthread_testcancel"
            | "pthread_setcancelstate"
            | "pthread_mutex_trylock"
            | "pthread_cond_timedwait"
            | "pthread_attr_init"
            | "pthread_attr_destroy"
            | "pthread_attr_setdetachstate"
            | "__pthread_register_cancel"
            | "__pthread_unregister_cancel"
            | "__assert_fail"
            | "__clear_cache"
            | "__sigsetjmp"
            // glibc's locale/ctype tables and its C23 scanf/strtol renames.
            // glibc >= 2.38 emits the `__isoc23_*` spellings, so a host on a
            // newer glibc than this list anticipated stubs them out.
            | "__ctype_b_loc"
            | "__ctype_tolower_loc"
            | "__ctype_toupper_loc"
            | "__isoc99_sscanf"
            | "__isoc23_sscanf"
            | "__isoc23_strtol"
            | "__isoc23_strtoll"
            | "__isoc23_strtoull"
    )
}

#[cfg(test)]
mod llvm_tool_policy_tests {
    use super::{build_rust_std_shim_for_rlib, is_llvm_archive_tool, missing_llvm_tool_error};

    #[test]
    fn core_c_command_reports_spawn_error_and_command() {
        let missing = std::env::temp_dir().join(format!("simple-core-c-missing-tool-{}", std::process::id()));
        assert!(!missing.exists());
        let error = super::run_core_c_command(std::process::Command::new(&missing).arg("runtime_native.c"))
            .expect_err("a missing compiler must fail");
        assert!(error.contains("could not start"), "{error}");
        assert!(error.contains("runtime_native.c"), "{error}");
        // The command is rendered with Debug formatting, which escapes Windows
        // path separators; compare against the same rendering.
        assert!(error.contains(&format!("{missing:?}")), "{error}");
    }

    #[test]
    fn coff_absent_weak_references_never_include_definitions() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("mixed.c");
        let object = directory.path().join("mixed.o");
        std::fs::write(
            &source,
            "extern int absent(void) __attribute__((weak));\n\
             __attribute__((weak)) int owner(void) { return 1; }\n\
             int root(void) { return owner() + (absent ? absent() : 0); }\n",
        )
        .unwrap();
        let compile = std::process::Command::new("clang")
            .args(["--target=x86_64-w64-windows-gnu", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
        let absent = super::coff_absent_weak_references(&object).unwrap();
        let defined = super::coff_defined_weak_symbols(&object).unwrap();
        assert!(absent.contains("absent") && !absent.contains("owner"), "{absent:?}");
        assert!(defined.contains("owner") && !defined.contains("absent"), "{defined:?}");
    }

    #[test]
    fn coff_weak_fallback_repair_distinguishes_defined_and_unresolved_aliases() {
        use object::read::coff::{CoffFile, CoffHeader, ImageSymbol};

        let directory = tempfile::tempdir().unwrap();
        let defined = directory.path().join("defined.c");
        let defined_object = directory.path().join("defined.o");
        std::fs::write(
            &defined,
            "__attribute__((weak)) int owner(void) { return 1; }\nint root(void) { return owner(); }\n",
        )
        .unwrap();
        let compile = std::process::Command::new("clang")
            .args(["--target=x86_64-w64-windows-gnu", "-c"])
            .arg(&defined)
            .arg("-o")
            .arg(&defined_object)
            .output()
            .unwrap();
        assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
        assert!(super::coff_defined_weak_symbols(&defined_object).unwrap().contains("owner"));

        let mut bytes = std::fs::read(&defined_object).unwrap();
        let coff: CoffFile<'_> = CoffFile::parse(&*bytes).unwrap();
        let table = coff.coff_symbol_table();
        let strings = table.strings();
        let weak_index = table
            .iter()
            .find_map(|(index, symbol)| {
                (symbol.storage_class() == object::pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL
                    && symbol.name(strings).ok() == Some(b"owner"))
                .then_some(index.0)
            })
            .unwrap();
        let symbol_offset = coff.coff_header().pointer_to_symbol_table() as usize;
        drop(coff);
        let aux_offset = symbol_offset + (weak_index + 1) * object::pe::IMAGE_SIZEOF_SYMBOL;
        bytes[aux_offset..aux_offset + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        std::fs::write(&defined_object, bytes).unwrap();
        assert!(super::coff_defined_weak_symbols(&defined_object).is_err());
        super::repair_coff_weak_fallback_indices(&defined_object).unwrap();
        assert!(super::coff_defined_weak_symbols(&defined_object).unwrap().contains("owner"));

        let unresolved = directory.path().join("unresolved.c");
        let unresolved_object = directory.path().join("unresolved.o");
        std::fs::write(
            &unresolved,
            "extern int missing(void) __attribute__((weak));\nint root(void) { return missing ? missing() : 0; }\n",
        )
        .unwrap();
        let compile = std::process::Command::new("clang")
            .args(["--target=x86_64-w64-windows-gnu", "-c"])
            .arg(&unresolved)
            .arg("-o")
            .arg(&unresolved_object)
            .output()
            .unwrap();
        assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
        assert!(!super::coff_defined_weak_symbols(&unresolved_object)
            .unwrap()
            .contains("missing"));
        assert!(super::coff_absent_weak_references(&unresolved_object)
            .unwrap()
            .contains("missing"));

        // Regression: `ld -r` leaves this reference's index stale, and its
        // fallback is ABSOLUTE rather than section-defined.
        let mut bytes = std::fs::read(&unresolved_object).unwrap();
        let coff: CoffFile<'_> = CoffFile::parse(&*bytes).unwrap();
        let table = coff.coff_symbol_table();
        let strings = table.strings();
        let weak_index = table
            .iter()
            .find_map(|(index, symbol)| {
                (symbol.storage_class() == object::pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL
                    && symbol.name(strings).ok() == Some(b"missing"))
                .then_some(index.0)
            })
            .unwrap();
        let symbol_offset = coff.coff_header().pointer_to_symbol_table() as usize;
        drop(coff);
        let aux_offset = symbol_offset + (weak_index + 1) * object::pe::IMAGE_SIZEOF_SYMBOL;
        bytes[aux_offset..aux_offset + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        std::fs::write(&unresolved_object, bytes).unwrap();
        assert!(super::coff_defined_weak_symbols(&unresolved_object).is_err());
        super::repair_coff_weak_fallback_indices(&unresolved_object).unwrap();
        assert!(super::coff_absent_weak_references(&unresolved_object)
            .unwrap()
            .contains("missing"));
    }

    #[cfg(unix)]
    #[test]
    fn core_c_command_reports_nonzero_exit_and_arguments() {
        let error = super::run_core_c_command(std::process::Command::new("/bin/sh").args(["-c", "exit 7"]))
            .expect_err("a failing command must fail");
        assert!(error.contains("exit status: 7"), "{error}");
        assert!(error.contains("exit 7"), "{error}");
    }

    #[cfg(unix)]
    #[test]
    fn core_c_command_accepts_successful_exit() {
        assert!(super::run_core_c_command(std::process::Command::new("/bin/sh").args(["-c", "exit 0"])).is_ok());
    }

    #[cfg(target_os = "windows")]
    #[test]
    fn stage4_runtime_sqlite_header_staging_exposes_only_sqlite3_h() {
        let directory = tempfile::tempdir().unwrap();
        let include = super::stage_windows_sqlite_header_include(directory.path())
            .expect("installed MSYS2 SQLite SDK header must be discoverable for the seed stage4 runtime");
        let names: Vec<_> = std::fs::read_dir(&include).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert_eq!(names, vec![std::ffi::OsString::from("sqlite3.h")], "only sqlite3.h may reach MSVC's include path");
    }

    #[cfg(all(target_os = "windows", target_env = "msvc"))]
    #[test]
    fn bootstrap_tools_sqlite_sdk_loads_adjacent_dll_without_sdk_path() {
        let directory = tempfile::tempdir().unwrap();
        let (include, library, dll) = super::prepare_bootstrap_tools_sqlite_sdk(directory.path()).unwrap();
        assert_eq!(std::fs::read_dir(&include).unwrap().count(), 1, "only sqlite3.h may be placed on MSVC's include path");
        let source = directory.path().join("sqlite_sdk_version.c");
        let executable = directory.path().join("sqlite_sdk_version.exe");
        std::fs::write(&source, "#include <sqlite3.h>\n#include <stdio.h>\nint main(void) { int v = sqlite3_libversion_number(); printf(\"SQLite SDK version %d\\n\", v); return v >= 3000000 ? 0 : 1; }\n").unwrap();
        let compiler = super::target_c_compiler(super::effective_target());
        let link = std::process::Command::new(&compiler)
            .arg("-O1").arg("-MD").arg(format!("-I{}", include.display()))
            .arg(&source).arg(&library).arg(format!("-Fe{}", executable.display()))
            .args(["-link", "-OPT:REF"]).output().unwrap();
        assert!(link.status.success(), "real SQLite SDK link failed: {} {}", String::from_utf8_lossy(&link.stdout), String::from_utf8_lossy(&link.stderr));
        super::stage_sqlite_runtime_dll(&dll, &executable).unwrap();
        let system_root = std::env::var_os("SystemRoot").expect("Windows system root");
        let system_path = std::path::Path::new(&system_root).join("System32");
        let run = std::process::Command::new(&executable).env_clear()
            .env("SystemRoot", &system_root).env("PATH", &system_path)
            .env("TEMP", directory.path()).env("TMP", directory.path())
            .current_dir(directory.path()).output().unwrap();
        assert!(run.status.success(), "adjacent real SQLite DLL execution failed: {:?} {}", run.status.code(), String::from_utf8_lossy(&run.stderr));
        assert!(String::from_utf8_lossy(&run.stdout).contains("SQLite SDK version "));
    }

    #[test]
    #[cfg(any(all(target_os = "linux", target_env = "gnu"), target_os = "freebsd"))]
    fn bootstrap_capsule_links_directory_check_without_stealing_array_ownership() {
        let directory = tempfile::tempdir().unwrap();
        let core = super::build_core_c_runtime_library(&directory.path().join("core"))
            .expect("compile the real core runtime");
        let capsule = super::build_bootstrap_mutex_runtime_capsule_archive(
            &core, &directory.path().join("capsule"), None,
        ).expect("project the native bootstrap runtime capsule");
        let (defined, _) = super::archive_global_symbols(&capsule).unwrap();
        let weak = super::archive_weak_global_symbols(&capsule).unwrap();
        assert_eq!(defined.get("rt_sosix_directory_pair_check_v1"), Some(&1));
        for owner in ["rt_array_bytes_validate", "rt_array_bytes_copy_checked"] {
            assert!(!defined.contains_key(owner) || weak.contains(owner),
                "capsule must not replace the outer array owner: {owner}");
        }
        let source = directory.path().join("directory_check.c");
        // Invalid encoded values exercise the actual exported ABI and runtime
        // validation. A success stub would fail both assertions.
        std::fs::write(&source, "#include <stdint.h>\n#include <errno.h>\nextern int64_t rt_sosix_directory_pair_check_v1(int64_t, int64_t);\nint main(void) { if (rt_sosix_directory_pair_check_v1(0, 0) != -EINVAL) return 1; if (rt_sosix_directory_pair_check_v1(1, 0) != -EINVAL) return 2; return 0; }\n").unwrap();
        let executable = directory.path().join("directory_check");
        let link = std::process::Command::new(super::find_c_compiler())
            .arg(&source).arg(&capsule).arg(&core)
            .args(["-pthread", "-lm", "-o"]).arg(&executable)
            .output().unwrap();
        assert!(link.status.success(), "real capsule link: {}", String::from_utf8_lossy(&link.stderr));
        let run = std::process::Command::new(&executable).output().unwrap();
        assert!(run.status.success(), "real directory ABI checks: {:?} {}",
            run.status.code(), String::from_utf8_lossy(&run.stderr));
    }

    #[test]
    fn missing_tool_error_names_the_tool_and_the_install_command() {
        let message = missing_llvm_tool_error("llvm-nm");
        assert!(message.contains("`llvm-nm`"), "{message}");
        assert!(message.contains("sh scripts/setup/bootstrap-prereqs.shs install"), "{message}");
    }

    #[test]
    fn only_llvm_archivers_are_accepted() {
        assert!(is_llvm_archive_tool("llvm-ar"));
        assert!(is_llvm_archive_tool(r"C:\LLVM\bin\llvm-ar.exe"));
        assert!(is_llvm_archive_tool("/usr/lib/llvm-23/bin/llvm-lib"));
        assert!(!is_llvm_archive_tool("ar"));
        assert!(!is_llvm_archive_tool("/usr/bin/ar"));
        assert!(!is_llvm_archive_tool("lib"));
        assert!(!is_llvm_archive_tool(r"C:\msys64\mingw64\bin\ar.exe"));
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn bootstrap_tools_hosted_rlib_links_with_real_matching_std() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("hosted_probe.rs");
        std::fs::write(&source, "#[no_mangle]\npub extern \"C\" fn hosted_probe_env_len() -> i64 { std::env::var(\"SIMPLE_BOOTSTRAP_STD_LINK_PROBE\").map(|text| text.len() as i64).unwrap_or(-1) }\n").unwrap();
        let rlib = directory.path().join("libhosted_probe.rlib");
        let result = std::process::Command::new("rustc")
            .args(["--edition=2021", "--crate-type=rlib", "--crate-name=hosted_probe", "-Cpanic=abort", "-Copt-level=1"])
            .arg(&source).arg("-o").arg(&rlib).output().unwrap();
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        let c_source = directory.path().join("main.c");
        std::fs::write(&c_source, "extern long long hosted_probe_env_len(void); int main(void) { return hosted_probe_env_len() == 7 ? 0 : 1; }\n").unwrap();
        let executable = directory.path().join("probe");
        let no_std = std::process::Command::new("clang").arg(&c_source).arg(&rlib)
            .arg("-o").arg(&executable).output().unwrap();
        assert!(!no_std.status.success(), "a bare hosted rlib must not accidentally resolve from untracked std inputs");
        let shim = build_rust_std_shim_for_rlib(&rlib, directory.path()).unwrap();
        assert_eq!(shim.extension().and_then(|extension| extension.to_str()), Some("a"));
        let link = std::process::Command::new("clang").arg(&c_source).arg(&rlib).arg(&shim)
            .args(["-ldl", "-lpthread", "-lm", "-lrt", "-lutil"])
            .arg("-o").arg(&executable).output().unwrap();
        assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
        let run = std::process::Command::new(&executable)
            .env("SIMPLE_BOOTSTRAP_STD_LINK_PROBE", "ownerok").output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    }
}
