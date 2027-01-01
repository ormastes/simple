//! Linker selection, linking, system symbols, stub generation.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ffi::OsStr;
use std::io::Read;
use std::path::{Path, PathBuf};

use object::{Object, ObjectSymbol};
use simple_common::target::{LinkerFlavor, Target, TargetOS};

use super::{effective_target, inline_asm_emit, safe_canonicalize, ModuleImports, NativeProjectBuilder};
use super::config::runtime_bundle_requests_core_c_bootstrap;
use super::stubs::generate_stub_object_freestanding;
use super::tools::{
    archive_create_command, build_bootstrap_mutex_runtime_capsule_archive, build_compiler_backfill_archive,
    build_bootstrap_tools_sqlite_runtime, stage_sqlite_runtime_dll,
    build_core_c_runtime_supplement_library, build_stage4_c_runtime_library, build_stage4_cli_c_provider_archives,
    build_stage4_runtime_capsule_archive, build_stage4_rust_runtime_projection_archive, find_archive_tool,
    find_c_compiler, find_compiler_rt_builtins, find_cxx_compiler, find_hosted_runtime_rlib,
    external_tool_path, find_msvc_compiler_rt_builtins, find_objcopy_tool, is_system_symbol, missing_llvm_tool_error,
    nm_command,
    strip_llvm_constructors,
    compiler_accepts_target_flag, target_c_compiler, target_cxx_compiler, terminfo_link_args,
    validate_stage4_cli_c_provider_archive_disjointness, windows_gnu_target_flag,
};

fn uses_msvc_flags(flavor: LinkerFlavor) -> bool {
    flavor == LinkerFlavor::Msvc
}

/// Quote one argument for a clang `@response` file. llvm's response-file
/// tokenizer treats backslash as an escape character BOTH inside and outside
/// double quotes (`\\` -> `\`, `\"` -> `"`), so a literal Windows path must
/// double every backslash -- single-quoted posix rsp writers are NOT
/// clang-parseable. Measured 2026-11-12: an unescaped
/// `"/WHOLEARCHIVE:\\?\D:\...\libspl_objects.a"` line came back mangled
/// (clang-cl: "no such file or directory: '/WHOLEARCHIVE:...'"), because
/// every `\x` pair collapsed to `x` and a trailing `\"` swallowed the
/// closing quote, gluing the next line into one token.
fn quote_cl_response_arg(arg: &str) -> String {
    format!("\"{}\"", arg.replace('\\', "\\\\").replace('"', "\\\""))
}

/// Windows CreateProcess rejects command lines over 32 KiB (os error 206). A
/// freestanding kernel link passes ~800 object paths plus defsyms, so spill
/// every argument, in order, into `@rsp` once the joined argv nears the limit.
/// `direct_lld` adds `--rsp-quoting=posix` so ld.lld decodes the escaped
/// backslashes the same way on every host; the clang driver already accepts
/// this quoting (hosted owner-member link, measured 2026-11-13).
const RESPONSE_FILE_ARGV_LIMIT: usize = 24 * 1024;

fn spill_args_to_response_file(
    cmd: &std::process::Command,
    rsp_path: &Path,
    direct_lld: bool,
) -> Result<Option<std::process::Command>, String> {
    let total: usize = cmd.get_args().map(|a| a.len() + 3).sum();
    if total <= RESPONSE_FILE_ARGV_LIMIT {
        return Ok(None);
    }
    let mut body = String::with_capacity(total * 2);
    for arg in cmd.get_args() {
        let arg = arg
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 link argument {:?}", arg))?;
        if arg.contains('\n') {
            return Err(format!("unsupported newline in link argument {:?}", arg));
        }
        body.push_str(&quote_cl_response_arg(arg));
        body.push(' ');
    }
    std::fs::write(rsp_path, body).map_err(|e| format!("write link response file {}: {e}", rsp_path.display()))?;
    let mut spilled = std::process::Command::new(cmd.get_program());
    if let Some(dir) = cmd.get_current_dir() {
        spilled.current_dir(dir);
    }
    for (key, value) in cmd.get_envs() {
        match value {
            Some(v) => spilled.env(key, v),
            None => spilled.env_remove(key),
        };
    }
    if direct_lld {
        spilled.arg("--rsp-quoting=posix");
    }
    spilled.arg(format!("@{}", rsp_path.display()));
    Ok(Some(spilled))
}

fn hosted_elf_link_args(target: Target, exact_stage4: bool) -> &'static [&'static str] {
    match target.os {
        TargetOS::Linux | TargetOS::FreeBSD if exact_stage4 => &["-no-pie"],
        TargetOS::Linux | TargetOS::FreeBSD => &["-no-pie", "-Wl,-z,muldefs"],
        _ => &[],
    }
}

fn is_linux_link_target(target: Target) -> bool {
    target.os == TargetOS::Linux
}

/// Read relocatable ELF globals without spawning `nm` from the large native
/// compiler process. The object reader is already a compiler dependency. Keep
/// archive and non-ELF inputs on their existing tool path.
fn read_elf_relocatable_globals(obj: &Path) -> Result<Option<Vec<(String, bool)>>, String> {
    if !cfg!(any(target_os = "linux", target_os = "freebsd")) {
        return Ok(None);
    }
    let mut file = match std::fs::File::open(obj) {
        Ok(file) => file,
        Err(_) => return Ok(None), // Retain the existing nm error policy.
    };
    let mut magic = [0u8; 4];
    if file.read_exact(&mut magic).is_err() || magic != *b"\x7fELF" {
        return Ok(None);
    }
    let bytes = std::fs::read(obj).map_err(|e| format!("read ELF object {}: {e}", obj.display()))?;
    let parsed = object::File::parse(bytes.as_slice())
        .map_err(|e| format!("parse ELF object {}: {e}", obj.display()))?;
    if parsed.kind() != object::ObjectKind::Relocatable {
        return Ok(None);
    }
    let mut globals = Vec::new();
    for symbol in parsed.symbols().filter(|symbol| symbol.is_global()) {
        let name = symbol
            .name()
            .map_err(|e| format!("read ELF symbol in {}: {e}", obj.display()))?;
        if !name.is_empty() {
            globals.push((name.to_string(), symbol.is_undefined()));
        }
    }
    Ok(Some(globals))
}

/// Read relocatable COFF globals in-process on Windows hosts, mirroring
/// `llvm-nm -g`: every EXTERNAL or WEAK_EXTERNAL symbol, with WEAK_EXTERNAL
/// reported as undefined exactly as nm's `w` class is by
/// `read_undefined_symbol_set`. Measured 2026-10-09 on the Stage 2 link: the
/// hosted init-caller scan spawned `llvm-nm` once per object (1,210 objects,
/// 0.27-0.86 s per spawn on a loaded host), which was the whole 329 s "link".
/// Archives, import objects and every other format keep the nm path.
fn read_coff_relocatable_globals(obj: &Path) -> Result<Option<Vec<(String, bool)>>, String> {
    if !cfg!(target_os = "windows") {
        return Ok(None);
    }
    let mut file = match std::fs::File::open(obj) {
        Ok(file) => file,
        Err(_) => return Ok(None), // Retain the existing nm error policy.
    };
    let mut magic = [0u8; 8];
    if file.read_exact(&mut magic).is_err() || magic.starts_with(b"!<arch>") || magic.starts_with(b"!<thin>") {
        return Ok(None);
    }
    drop(file);
    let bytes = std::fs::read(obj).map_err(|e| format!("read COFF object {}: {e}", obj.display()))?;
    if !matches!(
        object::FileKind::parse(bytes.as_slice()),
        Ok(object::FileKind::Coff) | Ok(object::FileKind::CoffBig)
    ) {
        return Ok(None);
    }
    let parsed = object::File::parse(bytes.as_slice())
        .map_err(|e| format!("parse COFF object {}: {e}", obj.display()))?;
    if parsed.kind() != object::ObjectKind::Relocatable {
        return Ok(None);
    }
    let mut globals = Vec::new();
    for symbol in parsed.symbols().filter(|symbol| symbol.is_global()) {
        let name = symbol
            .name()
            .map_err(|e| format!("read COFF symbol in {}: {e}", obj.display()))?;
        if !name.is_empty() {
            globals.push((name.to_string(), symbol.is_undefined() || symbol.is_weak()));
        }
    }
    Ok(Some(globals))
}

fn read_relocatable_globals_in_process(obj: &Path) -> Result<Option<Vec<(String, bool)>>, String> {
    if let Some(globals) = read_elf_relocatable_globals(obj)? {
        return Ok(Some(globals));
    }
    read_coff_relocatable_globals(obj)
}

// CreateProcessW rejects command lines over 32,767 UTF-16 code units. The
// native object cache uses long absolute paths, so a fixed 200-object archive
// batch can exceed that limit before the archiver is even started. Keep a
// conservative 16K budget for the tool, archive arguments, and object paths.
pub(super) const ARCHIVE_BATCH_ARG_LIMIT: usize = 16 * 1024;

pub(super) fn archive_arg_budget(arg: &OsStr) -> usize {
    // Allow space for Windows quoting and escaped backslashes as well as the
    // separator. This deliberately overestimates ordinary absolute paths.
    arg.to_string_lossy().encode_utf16().count() * 2 + 3
}

pub(super) fn archive_object_batches<'a>(
    tool: &str,
    archive: &Path,
    objects: &'a [PathBuf],
) -> Result<Vec<&'a [PathBuf]>, String> {
    const MAX_OBJECTS_PER_BATCH: usize = 200;
    // Appending repeats the archive path for lib.exe and is the largest form.
    let command = archive_create_command(tool, archive, &[], true, false);
    let base_budget = archive_arg_budget(command.get_program())
        + command.get_args().map(archive_arg_budget).sum::<usize>();
    let mut batches = Vec::new();
    let mut start = 0;
    let mut budget = base_budget;
    for (index, object) in objects.iter().enumerate() {
        let object_budget = archive_arg_budget(object.as_os_str());
        if base_budget + object_budget > ARCHIVE_BATCH_ARG_LIMIT {
            return Err(format!("archive object path exceeds Windows command-line budget: {}", object.display()));
        }
        if index - start == MAX_OBJECTS_PER_BATCH || budget + object_budget > ARCHIVE_BATCH_ARG_LIMIT {
            batches.push(&objects[start..index]);
            start = index;
            budget = base_budget;
        }
        budget += object_budget;
    }
    if start < objects.len() {
        batches.push(&objects[start..]);
    }
    Ok(batches)
}

fn generated_c_source_compiler(target: simple_common::target::Target) -> String {
    if target.os == simple_common::target::TargetOS::Windows {
        return target_c_compiler(target);
    }
    // A hosted Linux cross target defaults to the GNU cross driver
    // (`aarch64-linux-gnu-g++`, ...). When that driver is not installed, a
    // clang on PATH can still emit the generated stubs for the target via
    // `--target=<triple>` (see `generated_c_object_triple`), so prefer it over
    // spawning a driver that does not exist.
    if let Some(gnu) = super::tools::hosted_linux_cross_compiler(target, true) {
        if !simple_common::platform::cc_detect::command_exists(gnu)
            && simple_common::platform::cc_detect::command_exists("clang")
        {
            return "clang".to_string();
        }
    }
    target_cxx_compiler(target)
}

/// Triple the generated C objects (`_main_stub.o`, `_init_all.o`) must be
/// emitted for. `None` means the host: the compiler's default is correct.
/// Without this, a hosted cross build (e.g. `--target x86_64-unknown-linux-gnu`
/// on macOS arm64) emitted the stubs as host Mach-O next to target ELF module
/// objects.
pub(super) fn generated_c_object_triple(target: simple_common::target::Target) -> Option<&'static str> {
    use simple_common::target::{TargetArch, TargetOS};
    if target.is_host() {
        return None;
    }
    if let Some(triple) = NativeProjectBuilder::freestanding_target_triple(target) {
        return Some(triple);
    }
    match (target.arch, target.os) {
        (TargetArch::X86_64, TargetOS::Linux) => Some("x86_64-unknown-linux-gnu"),
        (TargetArch::Aarch64, TargetOS::Linux) => Some("aarch64-unknown-linux-gnu"),
        (TargetArch::Riscv64, TargetOS::Linux) => Some("riscv64-unknown-linux-gnu"),
        (TargetArch::Arm, TargetOS::Linux) => Some("armv7-unknown-linux-gnueabihf"),
        (TargetArch::X86, TargetOS::Linux) => Some("i686-unknown-linux-gnu"),
        _ => None,
    }
}

fn generated_c_target_flag(
    target: simple_common::target::Target,
    compiler: &str,
    fallback_triple: Option<&str>,
) -> Option<String> {
    windows_gnu_target_flag(target, compiler)
        .map(str::to_string)
        .or_else(|| {
            compiler_accepts_target_flag(compiler)
                .then(|| fallback_triple.map(|triple| format!("--target={triple}")))
                .flatten()
        })
}

/// How the C files of a freestanding kernel's boot directory are optimised.
/// They hold the runtime (heap, arrays, texts, collector), so `-O0` made the
/// x86_64 desktop two to four times slower. The code was written against `-O0`:
/// the other flags keep what strict C leaves undefined. The same list is in
/// `simpleos_x86_64_c_flags` (simpleos_native_symbols.spl).
pub(super) fn boot_c_optimisation_flags(arch: simple_common::target::TargetArch) -> &'static [&'static str] {
    match arch {
        simple_common::target::TargetArch::X86_64 => &[
            "-O2",
            "-fno-builtin",
            "-fno-strict-aliasing",
            "-fwrapv",
            "-fno-delete-null-pointer-checks",
        ],
        _ => &[],
    }
}

pub(super) fn is_boot_c_translation_unit(path: &Path) -> bool {
    if path.extension().and_then(|extension| extension.to_str()) != Some("c") {
        return false;
    }
    let name = path.file_name().and_then(|name| name.to_str()).unwrap_or_default();
    // The core has an .inc.c name for historical reasons but is still compiled
    // directly and owns definitions not supplied by any wrapper TU. Keep that
    // exception until a real .c owner includes it.
    // up2_dci_uefi_loader.c is a UEFI program with its own builder
    // (scripts/os/build-up2-dci-uefi-loader.shs), never a kernel object.
    (!name.ends_with(".inc.c") || name == "baremetal_runtime_core.inc.c") && name != "up2_dci_uefi_loader.c"
}

/// Linking without a boot source would let a stub that returns 0 stand in for
/// each of its functions, so the build stops instead.
pub(super) fn refuse_failed_boot_sources(failed: &[PathBuf]) -> Result<(), String> {
    if failed.is_empty() {
        return Ok(());
    }
    let names: Vec<String> = failed.iter().map(|path| path.display().to_string()).collect();
    Err(format!(
        "{} boot source file(s) failed to compile: {}",
        names.len(),
        names.join(", ")
    ))
}

pub(super) fn minimal_boot_source_allowed(stem: &str, ssh_live_boot: bool) -> bool {
    stem == "baremetal_stubs"
        || stem == "freestanding_runtime"
        || stem == "boot_entry"
        || stem == "baremetal_runtime_core.inc"
        || stem == "rv64_display_backend"
        || (ssh_live_boot && stem == "full_networking_runtime")
        || stem == "rv64_kernel_primitives"
        || stem == "curve25519_ring_helper"
        || stem == "ed25519_scalar_helper"
        || stem == "ed25519_sha512_helper"
        || stem == "tls13_aes256_gcm_helper"
        || stem == "tls13_sha256_helper"
        || stem == "ed25519_verify_helper"
}

pub(super) fn minimal_boot_asm_source_allowed(stem: &str) -> bool {
    stem != "multiboot2_elf64_loader" && stem != "up2_dci_uefi_transition"
}

pub(super) fn freestanding_boot_dir(entry: &Path, source_dirs: &[PathBuf]) -> Option<PathBuf> {
    let entry_boot = entry.parent().unwrap_or(Path::new(".")).join("boot");
    if entry_boot.is_dir() {
        return Some(entry_boot);
    }
    source_dirs
        .iter()
        .map(|root| root.join("boot"))
        .find(|path| path.is_dir())
}

fn wrap_elf32_multiboot(output: &Path, objcopy_bin: &str) -> Result<(), String> {
    let file_name = output
        .file_name()
        .ok_or_else(|| format!("ELF32 multiboot output has no file name: {}", output.display()))?;
    let mut intermediate_name = file_name.to_os_string();
    intermediate_name.push(format!(".elf64-wrap.{}", std::process::id()));
    let elf64 = output.with_file_name(intermediate_name);
    if elf64.exists() {
        return Err(format!(
            "ELF32 multiboot intermediate already exists: {}",
            elf64.display()
        ));
    }

    std::fs::rename(output, &elf64)
        .map_err(|e| format!("save ELF64 before requested ELF32 multiboot wrap: {e}"))?;
    let objcopy = std::process::Command::new(objcopy_bin)
        .args(["-O", "elf32-i386"])
        .arg(&elf64)
        .arg(output)
        .output();
    match objcopy {
        Ok(result) if result.status.success() => std::fs::remove_file(&elf64)
            .map_err(|e| format!("remove intermediate ELF64 after ELF32 multiboot wrap: {e}")),
        result => {
            let _ = std::fs::remove_file(output);
            std::fs::rename(&elf64, output).map_err(|e| {
                format!("ELF32 multiboot wrap failed and restoring ELF64 failed: {e}")
            })?;
            let detail = match result {
                Ok(result) => format!("objcopy exited with {}", result.status),
                Err(e) => format!("cannot run objcopy: {e}"),
            };
            Err(format!(
                "requested ELF32 multiboot wrap failed ({detail}); preserved ELF64 at {}",
                output.display()
            ))
        }
    }
}

/// Translate a `SIMPLE_LINKER` value into the pair the C driver needs.
///
/// Returns `(fuse_ld_name, probe_binary)`:
///   * `fuse_ld_name` is what goes after `-fuse-ld=`. It is a NAME, never a
///     path — `ld` in particular must be spelled `bfd`, because that is the
///     spelling both clang and gcc understand.
///   * `probe_binary` is the concrete `ld.*` program the driver will actually
///     search PATH for. Probing that exact spelling matters: on hosts where
///     `ld` is a symlink to mold, a `which ld`-style probe for `bfd` succeeds
///     while `-fuse-ld=bfd` then fails, and a probe for bare `mold` succeeds
///     while a driver too old to accept `-fuse-ld=mold` looks for `ld.mold`.
///
/// The accepted alias set is deliberately identical to `find_requested_linker`
/// in `src/compiler/70.backend/linker/mold.spl` — the Simple-side linker
/// wrapper — so the two link paths cannot disagree about what a given
/// `SIMPLE_LINKER` value means. Pure function: no environment, no process
/// spawn, so it is directly unit-testable.
pub fn linker_alias(name: &str) -> Result<(&'static str, &'static str), String> {
    let requested = name.trim().to_ascii_lowercase();
    if requested.is_empty() {
        return Err("empty SIMPLE_LINKER override".to_string());
    }
    match requested.as_str() {
        "mold" => Ok(("mold", "ld.mold")),
        "lld" | "ld.lld" | "lld-link" => Ok(("lld", "ld.lld")),
        "ld" | "gnu" | "bfd" => Ok(("bfd", "ld.bfd")),
        // No `gold` arm on purpose: the Simple-side table does not accept it,
        // and an alias one path honours and the other rejects is exactly the
        // disagreement this mirroring exists to prevent.
        _ => Err(format!("Unsupported SIMPLE_LINKER value: {name}")),
    }
}

/// Human-readable name of the linker family, for the "requested but not
/// found" diagnostic. Mirrors the wording used by the Simple-side wrapper.
fn linker_family_label(fuse_ld_name: &str) -> &'static str {
    match fuse_ld_name {
        "mold" => "mold",
        "lld" => "LLD",
        _ => "ld",
    }
}

/// Resolve the `SIMPLE_LINKER` preference into a `-fuse-ld=<name>` value.
///
/// * unset  -> `Ok(None)`. No alias lookup, no probe, no process spawn, so the
///   emitted link command is byte-identical to what it was before this
///   function existed. This is the bootstrap's link path; the default must not
///   move.
/// * set    -> resolve the alias and verify the concrete `ld.*` binary is
///   runnable. Fails closed on an unsupported value and on a supported value
///   whose linker is not installed — the previous behaviour was to ignore the
///   variable entirely and silently link with whatever `cc` defaults to, which
///   on hosts where `/usr/bin/ld` is mold meant every bootstrap link
///   front-loaded mold's 8 GiB virtual reservation and died under memory
///   contention.
pub(crate) fn requested_linker_driver_name() -> Result<Option<&'static str>, String> {
    let raw = match std::env::var_os("SIMPLE_LINKER") {
        Some(v) => v,
        None => return Ok(None),
    };
    let raw = raw.to_string_lossy().into_owned();
    let (fuse_ld_name, probe_binary) = linker_alias(&raw)?;
    let available = std::process::Command::new(probe_binary)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !available {
        return Err(format!(
            "SIMPLE_LINKER={raw} requested but {} was not found (looked for `{probe_binary}` on PATH)",
            linker_family_label(fuse_ld_name)
        ));
    }
    Ok(Some(fuse_ld_name))
}

/// The native entry stub initializes argc/argv through the core-C ABI.  These
/// getters must therefore be exported by that same capsule.  Leaving them out
/// of the C roots localizes their weak core-C definitions and lets the Rust
/// staticlib's unrelated process-global argv implementation win the final
/// link.  The setter then populates core-C state while reads observe Rust
/// state, so every command appears to have no arguments.
pub(super) const STAGE4_CORE_C_ARGV_PROVIDER_SYMBOLS: &[&str] = &[
    "spl_init_args",
    "spl_arg_count",
    "spl_get_arg",
    "rt_set_args",
    "rt_get_argc",
    "rt_get_args",
    "sys_get_args",
    "rt_cli_get_args",
    "rt_cli_arg_count",
    "rt_cli_arg_at",
];

/// The whole-archive argument for the **clang-cl** driver, WITHOUT `/link`.
///
/// clang-cl is an MSVC-compatible driver and rejects both GNU spellings.
/// Measured against clang-cl 18.1.8, linking a real archive (with MSYS
/// argument conversion disabled -- Git Bash rewrites `/`-prefixed args and
/// fakes every result otherwise):
///
/// | form | result |
/// |---|---|
/// | `-Xlinker /WHOLEARCHIVE:lib` | FAILS -- flag dropped, value taken as a filename |
/// | `-Wl,/WHOLEARCHIVE:lib` | FAILS -- parsed as a WARNING option, never reaches the linker |
/// | `/WHOLEARCHIVE:lib` (bare) | FAILS -- "no such file or directory" |
/// | `/link /WHOLEARCHIVE:lib` | works |
///
/// `/link` forwards *the remainder of the command line* to the linker, so it
/// must appear EXACTLY ONCE and last. A second `/link` is passed to the linker
/// as an option, which answers `LNK4044: unrecognized option '/link'` and
/// DISCARDS it -- and with it the archive that followed. That is not
/// hypothetical: emitting one `/link` per archive left the runtime archive
/// unlinked and produced `LNK1120: 99 unresolved externals` (72 distinct
/// `rt_*` symbols). Callers therefore accumulate these and emit a single
/// trailing `/link` group; see `msvc_link_args` in `link_objects`.
///
/// The sibling `else if is_msvc` branches keep `-Wl,/WHOLEARCHIVE:`: those run
/// the GNU-style `clang` driver against an MSVC target, where `-Wl,` is right.
fn clang_cl_whole_archive_arg(path: &Path) -> String {
    // Plain spelling, never verbatim `\\?\`: verbatim paths survive a direct
    // command-line spawn but are re-escaped into broken tokens when clang-cl
    // expands a response file and forwards the arg to lld (measured
    // 2026-11-13: lld received doubled backslashes and reported "could not
    // open '\\\\?\\D:\\...'"). Every whole-archive path is a build-tree path
    // well under MAX_PATH, so plain is safe here.
    format!("/WHOLEARCHIVE:{}", external_tool_path(path).display())
}

/// lld-link options for the MSVC stub-fallback lane (SIMPLE_NO_STUB_FALLBACK
/// unset), appended to the single trailing `/link` group.
///
/// Each element must be ONE lld-link option. The previous
/// `/FORCE:MULTIPLE,UNRESOLVED` is not a spelling lld-link knows (its options
/// are `/force`, `/force:multiple`, `/force:unresolved`); an unmatched
/// `/`-prefixed argument is taken as an input path, so every link on this lane
/// died with `lld-link: could not open '/FORCE:MULTIPLE,UNRESOLVED'` (measured
/// with lld-link 23.1.1).
///
/// `/FORCE:UNRESOLVED` is deliberately NOT emitted: it would let the first link
/// succeed with genuinely missing symbols bound to NULL (the rt_unwrap_or_trap
/// SEGV class), pre-empting the stub-parity retry in `link_objects`, which
/// replaces exactly the reported names with loud trap stubs and lists them.
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn msvc_stub_fallback_link_args() -> &'static [&'static str] {
    &["/FORCE:MULTIPLE"]
}

#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn msvc_has_opt_flag(args: &[String]) -> bool {
    args.iter().any(|arg| {
        let upper = arg.replace('"', "").trim().to_ascii_uppercase();
        upper.starts_with("/OPT:") || upper.starts_with("-OPT:")
    })
}

#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn msvc_has_threads_flag(args: &[String]) -> bool {
    args.iter().any(|arg| {
        let upper = arg.replace('"', "").trim().to_ascii_uppercase();
        upper.starts_with("/THREADS:") || upper.starts_with("-THREADS:")
    })
}

#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn is_clang_cl_driver(is_msvc: bool, cc: &str) -> bool {
    if !is_msvc {
        return false;
    }
    let name = cc
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(cc)
        .to_ascii_lowercase();
    name == "clang-cl" || name == "clang-cl.exe"
}

#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn has_lld_link_available_for_cc(cc: &str) -> bool {
    let cc_path = std::path::Path::new(cc);
    if let Some(parent) = cc_path.parent() {
        if !parent.as_os_str().is_empty()
            && (parent.join("lld-link.exe").is_file() || parent.join("lld-link").is_file())
        {
            return true;
        }
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            if dir.join("lld-link.exe").is_file() || dir.join("lld-link").is_file() {
                return true;
            }
        }
    }
    false
}

#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn msvc_clang_cl_uses_lld(
    is_clang_cl: bool,
    requested_linker: Option<&str>,
    cmd_args: impl IntoIterator<Item = String>,
) -> bool {
    is_clang_cl
        && (requested_linker.is_some_and(|name| name.to_ascii_lowercase().contains("lld"))
            || cmd_args
                .into_iter()
                .any(|arg| arg.to_ascii_lowercase().starts_with("-fuse-ld=lld")))
}

/// Pure helper computing MSVC `/OPT:...` and lld-link `/threads:<N>` flags.
///
/// When no explicit `/OPT:` / `-OPT:` flag is already present:
/// - emits `/OPT:REF,NOICF` whenever `low_mem` is true or `tree_cap_kib` is in
///   `1..=10_485_760`, even if `emit_opt` (`--strip`) is false;
/// - otherwise emits `/OPT:REF,ICF` when `emit_opt` is true.
/// Emits `/threads:<N>` only when `is_lld` is true and no explicit `/threads:`
/// / `-threads:` flag is already present.
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn msvc_lld_link_memory_and_thread_flags(
    obj_count: usize,
    is_lld: bool,
    emit_opt: bool,
    explicit_threads: Option<&str>,
    low_mem: bool,
    single_low_mem: bool,
    tree_cap_kib: Option<u64>,
    existing_args: &[String],
) -> (Option<&'static str>, Option<String>) {
    const LOW_MEM_CAP_KIB: u64 = 10_485_760;
    let cap_is_low = matches!(tree_cap_kib, Some(cap) if (1..=LOW_MEM_CAP_KIB).contains(&cap));
    let opt_flag = if !msvc_has_opt_flag(existing_args) {
        if low_mem || cap_is_low {
            Some("/OPT:REF,NOICF")
        } else if emit_opt {
            Some("/OPT:REF,ICF")
        } else {
            None
        }
    } else {
        None
    };

    let threads_flag = if is_lld && !msvc_has_threads_flag(existing_args) {
        let trimmed_explicit = explicit_threads.map(str::trim).filter(|s| !s.is_empty());
        if trimmed_explicit == Some("0") {
            None
        } else {
            let parsed_explicit = trimmed_explicit
                .and_then(|s| s.parse::<u64>().ok())
                .filter(|&n| (1..=64).contains(&n));
            let resolved = if let Some(n) = parsed_explicit {
                Some(n)
            } else if single_low_mem || cap_is_low {
                Some(1)
            } else if obj_count > 8 {
                Some(2)
            } else {
                None
            };
            resolved.map(|n| format!("/threads:{n}"))
        }
    } else {
        None
    };

    (opt_flag, threads_flag)
}

/// Linker stdout+stderr, with source attribution appended for any undefined
/// symbol that HIR lowering produced via the `lenient_types` fallback.
///
/// Without this, such a failure is a bare symbol name with no file, no line and
/// no enclosing function -- the exact shape that made `interp_list` and
/// `animation_time_ms` look unfixable. `lenient_global_diag` recorded where
/// every one of those names came from; this is the point that consults it.
/// Both native link paths (`link_objects` and `link_objects_freestanding`)
/// funnel their failure text through here, so wiring it here covers both.
fn link_failure_output(stdout: &[u8], stderr: &[u8]) -> String {
    let stdout = String::from_utf8_lossy(stdout);
    let stderr = String::from_utf8_lossy(stderr);
    let raw = format!("{}{}", stdout, stderr);
    match crate::hir::lenient_global_diag::explain_link_failure(&raw) {
        Some(attribution) => format!("{raw}\n{attribution}"),
        None => raw,
    }
}

/// Archives for every `-l<name>` on a MinGW link line, plus the libraries the
/// clang driver adds implicitly (`--unwindlib=libunwind`, mingw CRT). Each is
/// looked up in the `-L` dirs first, then via the driver's own sysroot search
/// (`-print-file-name`, i.e. llvm-mingw's x86_64-w64-mingw32/lib).
fn gnu_link_line_libraries(cmd: &std::process::Command, cc: &str, driver_target: Option<&str>) -> Vec<PathBuf> {
    let args: Vec<String> = cmd.get_args().map(|a| a.to_string_lossy().into_owned()).collect();
    let search_dirs: Vec<PathBuf> = args.iter().filter_map(|a| a.strip_prefix("-L")).map(PathBuf::from).collect();
    let mut names: Vec<&str> = args.iter().filter_map(|a| a.strip_prefix("-l")).collect();
    names.extend(["unwind", "mingw32", "mingwex", "msvcrt", "kernel32"]);
    resolve_gnu_link_libraries(&names, &search_dirs, |c| {
        let out = std::process::Command::new(cc)
            .args(driver_target)
            .arg(format!("-print-file-name={c}"))
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        Some(PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()))
    })
}

/// Resolve `lib<name>.a` / `lib<name>.dll.a` for each name: `-L` dirs first,
/// then sysroot dirs the driver already answered with, and only then a driver
/// `-print-file-name` query. Measured 2026-11-18 on an aarch64-pc-windows-gnullvm
/// cross link: one clang spawn per library (27 spawns, ~6 s each on a loaded
/// Windows host, ~170 s of a 470 s "link") because none of the target's libs sit
/// in the x64 `-L` dirs. llvm-mingw keeps every target import/CRT lib in one
/// `<triple>/lib` dir, so the first answer's directory resolves the rest on disk.
/// Names are deduplicated; the driver is asked at most once per candidate file.
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn resolve_gnu_link_libraries(
    names: &[&str],
    search_dirs: &[PathBuf],
    mut ask_driver: impl FnMut(&str) -> Option<PathBuf>,
) -> Vec<PathBuf> {
    let mut learned_dirs: Vec<PathBuf> = Vec::new();
    let mut seen_names: Vec<&str> = Vec::new();
    let mut found = Vec::new();
    for &name in names {
        if seen_names.contains(&name) {
            continue;
        }
        seen_names.push(name);
        let candidates = [format!("lib{name}.a"), format!("lib{name}.dll.a")];
        let on_disk = search_dirs
            .iter()
            .chain(learned_dirs.iter())
            .flat_map(|d| candidates.iter().map(move |c| d.join(c)))
            .find(|p| p.is_file());
        let path = on_disk.or_else(|| {
            candidates.iter().find_map(|c| {
                let p = ask_driver(c)?;
                (p.is_absolute() && p.is_file()).then_some(p)
            })
        });
        if let Some(p) = path {
            if let Some(dir) = p.parent() {
                if !search_dirs.iter().chain(learned_dirs.iter()).any(|d| d == dir) {
                    learned_dirs.push(dir.to_path_buf());
                }
            }
            if !found.contains(&p) {
                found.push(p);
            }
        }
    }
    found
}

#[cfg(target_os = "macos")]
fn verify_macos_llvm_tool(tool: &std::ffi::OsStr, required: &str) -> Result<(), String> {
    let path = Path::new(tool);
    if !path.is_absolute() {
        return Err(format!("pinned macOS LLVM tool must be absolute: {}", path.display()));
    }
    let output = std::process::Command::new(tool).arg("--version").output()
        .map_err(|error| format!("cannot inspect LLVM tool {}: {error}", path.display()))?;
    let text = String::from_utf8_lossy(&output.stdout);
    let version = text.split_whitespace().find(|word|
        word.as_bytes().first().is_some_and(u8::is_ascii_digit));
    if !output.status.success() || version != Some(required) {
        return Err(format!("LLVM tool {} must report {required}; got {}", path.display(), text.trim()));
    }
    Ok(())
}

#[cfg(any(target_os = "macos", test))]
const MACOS_OPTIONAL_WEAK_RUNTIME_HOOKS: [&str; 4] = [
    "_worker_loop_entry",
    "_simple_note_user_threads_started",
    "_spl_immortal_registry_freeze_for_fork_child_v1",
    "_rt_heap_set_external_ptr_checker",
];

#[cfg(any(target_os = "macos", test))]
fn macos_optional_weak_runtime_hook_link_args() -> Vec<String> {
    MACOS_OPTIONAL_WEAK_RUNTIME_HOOKS
        .iter()
        .map(|sym| format!("-Wl,-U,{sym}"))
        .collect()
}

#[cfg(target_os = "macos")]
fn add_macos_base_link_args(cmd: &mut std::process::Command) -> Result<(), String> {
    // Blank means unpinned: the bootstrap passes every macOS tool name, empty
    // when the host has no pin (same rule as cc_detect's nonblank_tool_override).
    if let Some(required) = std::env::var("SIMPLE_LLVM_REQUIRED_VERSION").ok().filter(|v| !v.trim().is_empty()) {
        verify_macos_llvm_tool(cmd.get_program(), &required)?;
        let linker = std::env::var_os("LD")
            .ok_or_else(|| "pinned macOS LLVM link requires explicit LD".to_string())?;
        if Path::new(&linker).file_name() != Some(std::ffi::OsStr::new("ld64.lld")) {
            return Err("pinned macOS LLVM link requires the Mach-O ld64.lld driver".to_string());
        }
        verify_macos_llvm_tool(&linker, &required)?;
        let mut argument = std::ffi::OsString::from("--ld-path=");
        argument.push(linker);
        cmd.arg(argument);
    } else {
        // Preserve the existing Apple linker behavior for unpinned lanes.
        cmd.arg("-Wl,-ld_classic");
    }
    cmd.arg("-Wl,-dead_strip");
    // Mach-O ld64/ld64.lld requires explicit `-U` for optional
    // `__attribute__((weak_import))` / `__attribute__((weak))` C runtime hooks
    // so they resolve to NULL when the Simple or Rust provider is outside the
    // closure (mirrors pure-Simple `native_linking.spl`).
    cmd.args(macos_optional_weak_runtime_hook_link_args());
    Ok(())
}

#[cfg(target_os = "macos")]
fn add_macos_runtime_host_support(cmd: &mut std::process::Command) {
    if let Some(llvm_lib) = simple_common::platform::cc_detect::find_homebrew_llvm_lib() {
        cmd.arg(format!("-L{}", llvm_lib));
        cmd.arg(format!("-Wl,-rpath,{}", llvm_lib));
    }
    cmd.arg("-lc++");
    for framework in simple_common::platform::link_config::PlatformLinkConfig::macos_frameworks() {
        cmd.arg("-framework").arg(framework);
    }
}

fn macos_runtime_host_support_required(selected_runtime: bool, host_gpu_lane: bool, exact_stage4: bool) -> bool {
    // `libsimple_runtime.a` contains the macOS Metal runtime even on the
    // core-c-bootstrap lane. Static archives do not preserve rustc's
    // framework-link directives for their final consumer, so every selected
    // Rust runtime archive needs the same host framework admission.
    selected_runtime || host_gpu_lane || exact_stage4
}

pub(super) fn split_extra_link_objects(value: &OsStr) -> Vec<PathBuf> {
    std::env::split_paths(value)
        .filter(|path| !path.as_os_str().is_empty())
        .collect()
}

pub(super) fn validate_extra_link_objects(paths: Vec<PathBuf>) -> Result<Vec<PathBuf>, String> {
    for path in &paths {
        if !path.is_file() {
            return Err(format!(
                "SIMPLE_LINK_OBJECTS provider is missing or not a file: {}",
                path.display()
            ));
        }
    }
    Ok(paths)
}

fn configured_extra_link_objects() -> Result<Vec<PathBuf>, String> {
    let Some(value) = std::env::var_os("SIMPLE_LINK_OBJECTS") else {
        return Ok(Vec::new());
    };
    validate_extra_link_objects(split_extra_link_objects(&value))
}

pub(super) fn add_extra_link_objects(cmd: &mut std::process::Command, providers: &[PathBuf]) {
    for provider in providers {
        cmd.arg(external_tool_path(provider));
    }
    #[cfg(any(target_os = "macos", target_os = "linux", target_os = "freebsd"))]
    {
        let mut directories = BTreeSet::new();
        for provider in providers {
            if let Some(parent) = provider.parent() {
                directories.insert(parent.to_path_buf());
            }
        }
        for directory in directories {
            cmd.arg(format!("-Wl,-rpath,{}", directory.display()));
        }
    }
}

impl NativeProjectBuilder {
    pub(crate) fn stage4_rust_runtime_staticlib(runtime_path: &Path) -> Result<PathBuf, String> {
        let archive = runtime_path.join("deps/libsimple_runtime.a");
        if !archive.is_file() {
            return Err(format!(
                "Stage4 Rust runtime staticlib is missing: {}",
                archive.display()
            ));
        }
        Ok(archive)
    }

    pub(crate) fn prepare_stage4_compiler_backfill_archive(
        &self,
        selected_runtime: Option<&(PathBuf, bool)>,
        additional_providers: &[PathBuf],
        temp_dir: &Path,
    ) -> Result<Option<PathBuf>, String> {
        let Some(source) = self.selected_stage4_compiler_backfill_archive()? else {
            return Ok(None);
        };
        let mut providers = selected_runtime.map(|(path, _)| vec![path.clone()]).unwrap_or_default();
        providers.extend_from_slice(additional_providers);
        build_compiler_backfill_archive(&source, &providers, temp_dir).map(Some)
    }

    pub(super) fn resolve_freestanding_linker_script(
        explicit: Option<&Path>,
        target: simple_common::target::Target,
        simpleos_sysroot: &Path,
    ) -> Option<PathBuf> {
        explicit.map(Path::to_path_buf).or_else(|| {
            (target.os == simple_common::target::TargetOS::SimpleOS
                && matches!(
                    target.arch,
                    simple_common::target::TargetArch::X86_64 | simple_common::target::TargetArch::Aarch64
                ))
            .then(|| simpleos_sysroot.join("share/simpleos/simpleos.ld"))
        })
    }

    fn freestanding_target_triple(target: simple_common::target::Target) -> Option<&'static str> {
        match (target.arch, target.os) {
            (simple_common::target::TargetArch::Riscv32, simple_common::target::TargetOS::None) => {
                Some("riscv32-unknown-elf")
            }
            (simple_common::target::TargetArch::Riscv64, simple_common::target::TargetOS::None) => {
                Some("riscv64-unknown-elf")
            }
            (simple_common::target::TargetArch::Aarch64, simple_common::target::TargetOS::None) => {
                Some("aarch64-none-elf")
            }
            (simple_common::target::TargetArch::Arm, simple_common::target::TargetOS::None) => {
                Some("armv7-none-eabihf")
            }
            (simple_common::target::TargetArch::X86, simple_common::target::TargetOS::None) => Some("i686-unknown-elf"),
            (simple_common::target::TargetArch::X86_64, simple_common::target::TargetOS::None) => {
                Some("x86_64-unknown-elf")
            }
            (simple_common::target::TargetArch::X86_64, simple_common::target::TargetOS::SimpleOS) => {
                Some("x86_64-unknown-elf")
            }
            (simple_common::target::TargetArch::Aarch64, simple_common::target::TargetOS::SimpleOS) => {
                Some("aarch64-none-elf")
            }
            (simple_common::target::TargetArch::Riscv64, simple_common::target::TargetOS::SimpleOS) => {
                Some("riscv64-unknown-elf")
            }
            (simple_common::target::TargetArch::Riscv32, simple_common::target::TargetOS::SimpleOS) => {
                Some("riscv32-unknown-elf")
            }
            (simple_common::target::TargetArch::X86, simple_common::target::TargetOS::SimpleOS) => {
                Some("i686-unknown-elf")
            }
            (simple_common::target::TargetArch::Arm, simple_common::target::TargetOS::SimpleOS) => {
                Some("armv7-none-eabihf")
            }
            _ => None,
        }
    }

    fn simpleos_sysroot_dir(arch: simple_common::target::TargetArch) -> PathBuf {
        if let Ok(explicit) = std::env::var("SIMPLEOS_SYSROOT") {
            return PathBuf::from(explicit);
        }
        match arch {
            // Per-arch sysroots: x86_64 keeps the historical unsuffixed path.
            simple_common::target::TargetArch::Aarch64 => PathBuf::from("build/os/sysroot-aarch64"),
            _ => PathBuf::from("build/os/sysroot"),
        }
    }

    fn simpleos_user_runtime_paths(cross_target: simple_common::target::Target) -> Option<(PathBuf, PathBuf, PathBuf)> {
        if cross_target.os != simple_common::target::TargetOS::SimpleOS
            || !matches!(
                cross_target.arch,
                simple_common::target::TargetArch::X86_64 | simple_common::target::TargetArch::Aarch64
            )
        {
            return None;
        }
        let sysroot = Self::simpleos_sysroot_dir(cross_target.arch);
        let crt0 = sysroot.join("lib").join("crt0.o");
        let runtime = sysroot.join("lib").join("libsimple_runtime.a");
        let libc = sysroot.join("lib").join("libsimpleos_c.a");
        if crt0.exists() && runtime.exists() && libc.exists() {
            Some((crt0, runtime, libc))
        } else {
            None
        }
    }

    pub(crate) fn read_global_symbol_types(obj: &Path) -> Result<Vec<(String, String)>, String> {
        let output = nm_command()?
            .arg("-g")
            .arg("-p")
            .arg(external_tool_path(obj))
            .output()
            .map_err(|e| format!("nm: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "nm failed on {}: {}",
                obj.display(),
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        let strip_macho_underscore =
            cfg!(target_os = "macos") && effective_target().os == simple_common::target::TargetOS::MacOS;
        let mut symbols = Vec::new();
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let parsed = match parts.as_slice() {
                [sym_type, name] => Some((*sym_type, *name)),
                [_addr, sym_type, name] => Some((*sym_type, *name)),
                _ => None,
            };
            if let Some((sym_type, raw_name)) = parsed {
                let name = if strip_macho_underscore {
                    raw_name.strip_prefix('_').unwrap_or(raw_name).to_string()
                } else {
                    raw_name.to_string()
                };
                symbols.push((sym_type.to_string(), name));
            }
        }
        Ok(symbols)
    }

    pub(crate) fn freestanding_weak_boot_defsyms(
        object_paths: &[PathBuf],
        boot_objects: &[PathBuf],
        imports: &ModuleImports,
    ) -> Result<Vec<(String, String)>, String> {
        let mut boot_weak = HashSet::new();
        for obj in boot_objects {
            for (kind, name) in Self::read_global_symbol_types(obj)? {
                if matches!(kind.as_str(), "W" | "w" | "V" | "v") {
                    boot_weak.insert(name);
                }
            }
        }
        if boot_weak.is_empty() {
            return Ok(Vec::new());
        }

        let mut simple_defined = HashSet::new();
        let mut simple_strong_defined = HashSet::new();
        for obj in object_paths {
            for (kind, name) in Self::read_global_symbol_types(obj)? {
                // Undefined references (`U`, and weak-undefined `w`/`v`) are NOT
                // definitions: aliasing a boot-weak symbol onto an undefined name
                // produces a `--defsym: symbol not found` link error. Only count
                // genuinely defined symbols here.
                if matches!(kind.as_str(), "U" | "w" | "v") {
                    continue;
                }
                if !matches!(kind.as_str(), "W" | "V") {
                    simple_strong_defined.insert(name.clone());
                }
                simple_defined.insert(name);
            }
        }

        let mut aliases = BTreeMap::new();
        for (raw, variants) in imports.all_mangled.iter() {
            if !boot_weak.contains(raw) {
                continue;
            }
            if let Some(target) = variants
                .iter()
                .find(|candidate| *candidate != raw && simple_defined.contains(*candidate))
            {
                aliases.insert(raw.clone(), target.clone());
            }
        }

        for raw in &boot_weak {
            if aliases.contains_key(raw) {
                continue;
            }
            let suffix = format!("__{}", raw);
            if let Some(target) = simple_strong_defined
                .iter()
                .filter(|candidate| *candidate != raw)
                .filter(|candidate| candidate.ends_with(&suffix))
                .min()
            {
                aliases.insert(raw.clone(), target.clone());
            }
        }
        Ok(aliases.into_iter().collect())
    }

    /// Bridge fully module-qualified cross-module references to the bare symbol
    /// names that `@export("C")` and ambiguous-name functions actually emit.
    ///
    /// A caller that imports e.g. `use os.kernel.boot.tcp_baremetal_min` resolves
    /// the call `rt_io_tcp_bind(...)` through the import map to the prefixed symbol
    /// `os__kernel__boot__tcp_baremetal_min__rt_io_tcp_bind`. The *defining* module,
    /// however, emits that function under its bare C-ABI / weak name
    /// (`rt_io_tcp_bind`) because it carries `@export` or because the name is
    /// defined in multiple modules. The result is an undefined-symbol link error.
    ///
    /// For every undefined `PREFIX__SUFFIX` reference for which no object defines
    /// `PREFIX__SUFFIX` but some object *does* define the bare `SUFFIX`, emit a
    /// `--defsym=PREFIX__SUFFIX=SUFFIX` alias. This canonicalizes the reference
    /// onto the definition without changing any definition mangling, so targets
    /// that already link cleanly (no such dangling references) are unaffected.
    pub(crate) fn freestanding_qualified_to_bare_defsyms(
        object_paths: &[PathBuf],
        boot_objects: &[PathBuf],
    ) -> Result<Vec<(String, String)>, String> {
        let mut defined = HashSet::new();
        let mut undefined = HashSet::new();
        for obj in object_paths.iter().chain(boot_objects.iter()) {
            for (kind, name) in Self::read_global_symbol_types(obj)? {
                if matches!(kind.as_str(), "U" | "w" | "v") {
                    undefined.insert(name);
                } else {
                    defined.insert(name);
                }
            }
        }

        let mut aliases = BTreeMap::new();
        for reference in &undefined {
            // Only consider module-qualified references (contain the `__` joiner)
            // that are still undefined after collecting every object's symbols.
            if defined.contains(reference) {
                continue;
            }
            let Some((_, suffix)) = reference.rsplit_once("__") else {
                continue;
            };
            if suffix.is_empty() || suffix == reference.as_str() {
                continue;
            }
            // The bare definition must exist and differ from the reference.
            if suffix != reference.as_str() && defined.contains(suffix) {
                aliases.insert(reference.clone(), suffix.to_string());
            }
        }
        Ok(aliases.into_iter().collect())
    }

    /// Reverse of `freestanding_qualified_to_bare_defsyms`: bridge an undefined
    /// *bare* reference onto a defined *module-qualified* symbol when EXACTLY ONE
    /// qualified definition has that bare name as its `__`-joined suffix. This
    /// covers codegen that emits a bare call (e.g. `char_from_code`) while the
    /// only definition in the closure is the mangled
    /// `lib__common__string_core__char_from_code`. Ambiguous (multiple qualified
    /// definitions with the same suffix) is left alone — auto-aliasing could
    /// route the call to the wrong implementation.
    pub(crate) fn freestanding_bare_to_qualified_defsyms(
        object_paths: &[PathBuf],
        boot_objects: &[PathBuf],
    ) -> Result<Vec<(String, String)>, String> {
        let mut defined = HashSet::new();
        let mut undefined = HashSet::new();
        for obj in object_paths.iter().chain(boot_objects.iter()) {
            for (kind, name) in Self::read_global_symbol_types(obj)? {
                if kind == "U" {
                    undefined.insert(name);
                } else {
                    defined.insert(name);
                }
            }
        }

        // Map each bare suffix -> the set of qualified definitions sharing it.
        let mut suffix_to_qualified: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for def in &defined {
            if let Some((prefix, suffix)) = def.rsplit_once("__") {
                if prefix.is_empty() || suffix.is_empty() || suffix == def.as_str() {
                    continue;
                }
                suffix_to_qualified
                    .entry(suffix.to_string())
                    .or_default()
                    .push(def.clone());
            }
        }

        let mut aliases = BTreeMap::new();
        for reference in &undefined {
            // Only bare references (no `__` joiner) that have no bare definition.
            if reference.contains("__") || defined.contains(reference) {
                continue;
            }
            if let Some(candidates) = suffix_to_qualified.get(reference) {
                // Only auto-alias when there is exactly one qualified definition;
                // ambiguity is investigated by hand, never silently routed.
                if candidates.len() == 1 {
                    aliases.insert(reference.clone(), candidates[0].clone());
                }
            }
        }
        Ok(aliases.into_iter().collect())
    }

    fn read_global_symbols(obj: &Path) -> Result<Vec<String>, String> {
        if let Some(globals) = read_relocatable_globals_in_process(obj)? {
            let mut names: Vec<String> = globals.into_iter().map(|(name, _)| name).collect();
            // `nm -g` sorts by name by default; preserve the selection order
            // used by freestanding main discovery as well as hosted init scans.
            names.sort_unstable();
            return Ok(names);
        }
        let output = nm_command()?
            .arg("-g")
            .arg(external_tool_path(obj))
            .output()
            .map_err(|e| format!("nm: {e}"))?;
        if !output.status.success() {
            // Fail closed: an unreadable object used to yield "no symbols",
            // which silently dropped every `__module_init_*` from the init
            // caller and shipped a binary whose module globals were null.
            return Err(format!(
                "nm failed on {}: {}",
                obj.display(),
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        // The leading-underscore prefix is a Mach-O convention. Only strip it
        // when the *output* objects are Mach-O — for cross-compiled ELF objects
        // (e.g. freestanding `x86_64-unknown-none` kernels) the symbols have no
        // prefix, and stripping would turn `__module_init_X` into
        // `_module_init_X`, breaking module-init discovery.
        let strip_macho_underscore =
            cfg!(target_os = "macos") && effective_target().os == simple_common::target::TargetOS::MacOS;
        Ok(String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|line| line.split_whitespace().last())
            .map(|raw_name| {
                if strip_macho_underscore {
                    raw_name.strip_prefix('_').unwrap_or(raw_name).to_string()
                } else {
                    raw_name.to_string()
                }
            })
            .collect())
    }

    fn read_defined_symbol_set(obj: &Path) -> Result<HashSet<String>, String> {
        Ok(Self::read_global_symbol_types(obj)?
            .into_iter()
            // `w`/`v` are weak UNDEFINED references, not definitions.
            .filter(|(kind, _)| !matches!(kind.as_str(), "U" | "w" | "v"))
            .map(|(_, name)| name)
            .collect())
    }

    /// Defined symbols a shared runtime image actually EXPORTS -- its dynamic
    /// binding surface (ELF .dynsym, Mach-O export trie, PE export directory),
    /// read in-process with the `object` crate.
    ///
    /// Deliberately NOT `nm -g`: the full symtab also lists internal mirrors
    /// the Rust runtime deliberately does not export (doc-era measurement on
    /// this lane: 165 archive `rt_*` names are present in the `.so` but not
    /// exported). Classifying a non-exported mirror as owned would project the
    /// core-C supplement into dropping the only definition the final link can
    /// resolve (`rt_alloc`, `rt_mmap_raw`, ...), failing the link closed.
    fn read_shared_runtime_export_set(obj: &Path) -> Result<HashSet<String>, String> {
        let bytes = std::fs::read(obj)
            .map_err(|e| format!("read shared runtime {}: {e}", obj.display()))?;
        let parsed = object::File::parse(bytes.as_slice())
            .map_err(|e| format!("parse shared runtime {}: {e}", obj.display()))?;
        let mut exports = HashSet::new();
        for export in parsed
            .exports()
            .map_err(|e| format!("read exports of {}: {e}", obj.display()))?
        {
            let name = std::str::from_utf8(export.name())
                .map_err(|e| format!("non-UTF-8 export name in {}: {e}", obj.display()))?;
            // Mach-O export-trie names carry the linker underscore, matching
            // `nm` output; canonicalize like read_global_symbol_types does so
            // both sides of the ownership comparison use plain C names.
            let name = if cfg!(target_os = "macos") {
                name.strip_prefix('_').unwrap_or(name)
            } else {
                name
            };
            if !name.is_empty() {
                exports.insert(name.to_string());
            }
        }
        Ok(exports)
    }

    fn read_undefined_symbol_set(obj: &Path) -> Result<HashSet<String>, String> {
        if let Some(globals) = read_relocatable_globals_in_process(obj)? {
            return Ok(globals
                .into_iter()
                .filter_map(|(name, undefined)| undefined.then_some(name))
                .collect());
        }
        let output = nm_command()?
            .arg("-g")
            .arg("-p")
            .arg(external_tool_path(obj))
            .output()
            .map_err(|e| format!("nm undefined: {e}"))?;
        if !output.status.success() {
            return Ok(HashSet::new());
        }
        let mut symbols = HashSet::new();
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let raw_name = match parts.as_slice() {
                [sym_type, name] if matches!(*sym_type, "U" | "w" | "v") => Some(*name),
                [_addr, sym_type, name] if matches!(*sym_type, "U" | "w" | "v") => Some(*name),
                _ => None,
            };
            if let Some(raw_name) = raw_name {
                let name = if cfg!(target_os = "macos") {
                    raw_name.strip_prefix('_').unwrap_or(raw_name).to_string()
                } else {
                    raw_name.to_string()
                };
                symbols.insert(name);
            }
        }
        Ok(symbols)
    }

    fn is_openssl_runtime_symbol(sym: &str) -> bool {
        matches!(sym, "rt_net_https_openssl_local_probe")
    }

    fn is_sqlite_runtime_symbol(sym: &str) -> bool {
        sym.starts_with("rt_sqlite_") || sym.starts_with("sqlite3_")
    }

    fn is_zstd_runtime_symbol(sym: &str) -> bool {
        sym.starts_with("ZSTD_") || sym.starts_with("_ZSTD_")
    }

    fn should_omit_platform_library(lib: &str, omit_unwind: bool, omit_sqlite: bool, omit_zstd: bool) -> bool {
        (omit_unwind && lib == "unwind") || (omit_sqlite && lib == "sqlite3") || (omit_zstd && lib == "zstd")
    }

    fn macos_homebrew_prefix_from_llvm_path(raw: &str) -> Option<PathBuf> {
        if raw.is_empty() || !raw.starts_with('/') {
            return None;
        }
        let segments: Vec<&str> = raw.split('/').collect();
        for idx in 1..segments.len().saturating_sub(1) {
            let seg = segments[idx];
            let next = segments[idx + 1];
            let is_llvm_opt = seg == "opt" && (next == "llvm" || next.starts_with("llvm@"));
            let is_llvm_cellar = seg == "Cellar" && (next == "llvm" || next.starts_with("llvm@"));
            if is_llvm_opt || is_llvm_cellar {
                if idx <= 1 {
                    return None;
                }
                let mut prefix = String::new();
                for part in &segments[1..idx] {
                    if !part.is_empty() {
                        prefix.push('/');
                        prefix.push_str(part);
                    }
                }
                if !prefix.is_empty() {
                    return Some(PathBuf::from(prefix));
                }
                return None;
            }
        }
        None
    }

    fn macos_homebrew_library_search_paths(
        homebrew_prefix: Option<&OsStr>,
        llvm_sys_prefix: Option<&OsStr>,
        simple_llvm_root: Option<&OsStr>,
        simple_llvm_path: Option<&OsStr>,
        path_env: Option<&OsStr>,
    ) -> Vec<PathBuf> {
        let mut out = Vec::new();
        let mut push_unique_dir = |dir: PathBuf| {
            if dir.is_dir() && !out.contains(&dir) {
                out.push(dir);
            }
        };
        if let Some(prefix) = homebrew_prefix.filter(|p| !p.is_empty()) {
            push_unique_dir(PathBuf::from(prefix).join("lib"));
        }
        for raw in [llvm_sys_prefix, simple_llvm_root, simple_llvm_path].into_iter().flatten() {
            if let Some(raw_str) = raw.to_str() {
                if let Some(prefix) = Self::macos_homebrew_prefix_from_llvm_path(raw_str) {
                    push_unique_dir(prefix.join("lib"));
                }
            }
        }
        if let Some(paths) = path_env {
            let entries: Vec<PathBuf> = std::env::split_paths(paths).collect();
            // Pass 1: prefer Homebrew prefixes derived from LLVM PATH entries
            // (e.g. `<brew>/Cellar/llvm/<ver>/bin` or `<brew>/opt/llvm/bin`)
            // ahead of generic `/bin` scans so Stage 3 `env -i` finds the
            // active Homebrew prefix even without `<brew>/bin` in `PATH` and
            // does not pick up a stale x86_64 `/usr/local` on arm64.
            for entry in &entries {
                if let Some(entry_str) = entry.to_str() {
                    if let Some(prefix) = Self::macos_homebrew_prefix_from_llvm_path(entry_str) {
                        let lib_dir = prefix.join("lib");
                        if lib_dir.join("libzstd.dylib").exists() || lib_dir.join("libzstd.a").exists() {
                            push_unique_dir(lib_dir);
                        }
                    }
                }
            }
            // Pass 2: generic `<prefix>/{bin,sbin}` -> `<prefix>/lib` probe,
            // explicitly rejecting system roots `/` and `/usr`.
            for entry in &entries {
                let is_bin = entry
                    .file_name()
                    .and_then(OsStr::to_str)
                    .is_some_and(|name| name == "bin" || name == "sbin");
                if !is_bin {
                    continue;
                }
                if let Some(parent) = entry.parent() {
                    if parent == Path::new("/") || parent == Path::new("/usr") {
                        continue;
                    }
                    let lib_dir = parent.join("lib");
                    if lib_dir.join("libzstd.dylib").exists() || lib_dir.join("libzstd.a").exists() {
                        push_unique_dir(lib_dir);
                    }
                }
            }
        }
        out
    }

    fn entry_objects_require_zstd(object_paths: &[PathBuf]) -> Result<bool, String> {
        for input in object_paths {
            if Self::read_undefined_symbol_set(input)?
                .iter()
                .any(|sym| Self::is_zstd_runtime_symbol(sym))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn entry_objects_require_openssl(object_paths: &[PathBuf]) -> Result<bool, String> {
        for input in object_paths {
            if Self::read_undefined_symbol_set(input)?
                .iter()
                .any(|sym| Self::is_openssl_runtime_symbol(sym))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn entry_objects_require_sqlite(object_paths: &[PathBuf]) -> Result<bool, String> {
        for input in object_paths {
            if Self::read_undefined_symbol_set(input)?
                .iter()
                .any(|sym| Self::is_sqlite_runtime_symbol(sym))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// True when an object/archive on the link line leaves a real `sqlite3_*`
    /// symbol undefined, i.e. only the external libsqlite3 could satisfy it.
    /// `rt_sqlite_*` is the embedded-engine mimic and never counts. An input
    /// that cannot be inspected counts as a reference (keep the library).
    fn link_inputs_reference_external_sqlite(inputs: &[PathBuf]) -> bool {
        let mut undefined = BTreeSet::new();
        let mut defined = HashSet::new();
        for input in inputs {
            match Self::sqlite3_symbols_of_link_input(input) {
                Some((u, d)) => {
                    undefined.extend(u);
                    defined.extend(d);
                }
                None => return true,
            }
        }
        undefined.retain(|sym| !defined.contains(sym));
        !undefined.is_empty()
    }

    /// `(undefined, defined)` `sqlite3_*` globals of one link input, or `None`
    /// when it cannot be inspected. Unlike `read_undefined_symbol_set`, a
    /// failed nm (non-zero exit: truncated/corrupt archive, killed by a signal)
    /// is `None`, never an empty set, so the caller keeps -lsqlite3 (fail closed).
    fn sqlite3_symbols_of_link_input(input: &Path) -> Option<(Vec<String>, Vec<String>)> {
        let is_sqlite = |name: &str| name.starts_with("sqlite3_");
        if let Some(globals) = read_relocatable_globals_in_process(input).ok()? {
            let (undefined, defined): (Vec<_>, Vec<_>) = globals.into_iter().partition(|(_, undef)| *undef);
            return Some((
                undefined.into_iter().map(|(n, _)| n).filter(|n| is_sqlite(n)).collect(),
                defined.into_iter().map(|(n, _)| n).filter(|n| is_sqlite(n)).collect(),
            ));
        }
        let output = nm_command().ok()?.arg("-g").arg("-p").arg(external_tool_path(input)).output().ok()?;
        if !output.status.success() {
            return None;
        }
        let (mut undefined, mut defined) = (Vec::new(), Vec::new());
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let (sym_type, name) = match parts.as_slice() {
                [t, n] | [_, t, n] => (*t, *n),
                _ => continue,
            };
            if !is_sqlite(name) {
                continue;
            }
            if matches!(sym_type, "U" | "w" | "v") {
                undefined.push(name.to_string());
            } else {
                defined.push(name.to_string());
            }
        }
        Some((undefined, defined))
    }

    pub(crate) fn runtime_retention_symbols(
        _object_paths: &[PathBuf],
        _main_o: &Path,
        init_o: Option<&PathBuf>,
        runtime_lib: &Path,
        _imports: &ModuleImports,
    ) -> Result<Vec<String>, String> {
        let runtime_defined = Self::read_defined_symbol_set(runtime_lib)?;
        let mut required = BTreeSet::new();

        // Strong runtime references in live function sections extract their own
        // archive members. Rooting every object relocation here defeats
        // --gc-sections by retaining optional backends referenced only by dead
        // functions. Keep only weak or indirect runtime entry points.
        for root in [
            "__simple_runtime_init",
            "__simple_runtime_shutdown",
            "rt_set_args",
            "rt_function_not_found",
            "rt_string_bytes",
            // Archive-retention anchor for src/runtime/runtime_prof_sample.c:
            // that TU is referenced by nothing (its sampler activates via an
            // env-gated constructor), so without a forced root the lazy
            // archive link would drop it and the PC sampler would silently
            // vanish from produced binaries. Guarded by runtime_defined, so
            // archives predating the TU simply skip this root.
            "prof_sample_force_link",
        ] {
            if runtime_defined.contains(root) {
                required.insert(root.to_string());
            }
        }
        let security_loader = "rt_security_load_registry_sdn";
        if let Some(init) = init_o {
            if Self::read_undefined_symbol_set(init)?.contains(security_loader)
                && runtime_defined.contains(security_loader)
            {
                required.insert(security_loader.to_string());
            }
        }

        let roots: Vec<String> = required.into_iter().collect();
        if std::env::var("SIMPLE_TRACE_RUNTIME_ROOTS").is_ok() {
            eprintln!(
                "Runtime retention source: {} defined={}",
                runtime_lib.display(),
                runtime_defined.len()
            );
            eprintln!(
                "Runtime retention roots ({}): {}",
                roots.len(),
                roots.iter().take(120).cloned().collect::<Vec<_>>().join(", ")
            );
        }
        Ok(roots)
    }

    /// True when a linked object calls the SMF host symbol lookup, that is,
    /// when the binary contains the loader. Read from the symbol tables, as
    /// `native_objects_reference_smf_host_table_v1` in native_linking.spl does.
    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    pub(crate) fn objects_reference_smf_host_table(object_paths: &[PathBuf]) -> Result<bool, String> {
        for obj in object_paths {
            if Self::read_undefined_symbol_set(obj)?.contains("spl_host_symbol_address_v1") {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Names the archive references weakly somewhere and defines somewhere.
    /// The host symbol table holds weak references, which do not extract the
    /// defining member; rooting these names does.
    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    pub(crate) fn weakly_referenced_archive_definitions(runtime_lib: &Path) -> Result<Vec<String>, String> {
        let mut weak = BTreeSet::new();
        let mut defined = HashSet::new();
        for (kind, name) in Self::read_global_symbol_types(runtime_lib)? {
            match kind.as_str() {
                "w" | "v" => {
                    weak.insert(name);
                }
                "U" => {}
                _ => {
                    defined.insert(name);
                }
            }
        }
        weak.retain(|name| defined.contains(name));
        Ok(weak.into_iter().collect())
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    pub(crate) fn add_elf_undefined_roots(cmd: &mut std::process::Command, symbols: &[String]) {
        for sym in symbols {
            cmd.arg(format!("-Wl,-u,{sym}"));
        }
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos"))]
    fn quote_linker_response_path(path: &Path) -> String {
        super::archive::quote_posix_response_path(path)
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos"))]
    fn write_linker_object_response_file(temp_dir: &Path, object_paths: &[PathBuf]) -> Result<PathBuf, String> {
        let rsp_path = temp_dir.join("spl_objects.rsp");
        super::archive::write_object_response_file(&rsp_path, object_paths, false)?;
        Ok(rsp_path)
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn stage4_live_runtime_requests(
        temp_dir: &Path,
        object_paths: &[PathBuf],
        main_o: &Path,
        init_o: Option<&PathBuf>,
        alias_stub: &Path,
    ) -> Result<Vec<String>, String> {
        let mut inputs = Vec::with_capacity(object_paths.len() + 3);
        inputs.push(main_o.to_path_buf());
        if let Some(init) = init_o {
            inputs.push(init.clone());
        }
        inputs.extend_from_slice(object_paths);
        inputs.push(alias_stub.to_path_buf());
        let mut requested: Vec<String> = Self::stage4_live_undefined_symbols(temp_dir, &inputs)?
            .into_iter()
            .filter(|symbol| {
                symbol.starts_with("rt_")
                    || symbol.starts_with("spl_")
                    || matches!(
                        symbol.as_str(),
                        "panic"
                            | "stderr_write"
                            | "stderr_flush"
                            // Legacy Text.from_char_code import emitted by
                            // the native backend; core-C owns its exact ABI.
                            | "text_dot_from_char_code"
                            | "__simple_runtime_init"
                            | "__simple_runtime_shutdown"
                            | "__simple_call_module_inits"
                    )
            })
            .collect();
        requested.sort();
        if requested.is_empty() {
            return Err("Stage4 live entry projection produced no runtime requests".to_string());
        }
        Ok(requested)
    }

    /// Undefined globals left once everything unreachable from `main` /
    /// `spl_main` is collected. Computed in-process: `-r --gc-sections` is
    /// honoured only by LLD (mold and ld.bfd accept it and keep every
    /// section), so a linker-driven projection made the result depend on the
    /// host's default `ld`. See `live_projection.rs`.
    #[cfg(target_os = "linux")]
    fn stage4_live_undefined_symbols(_temp_dir: &Path, inputs: &[PathBuf]) -> Result<HashSet<String>, String> {
        Ok(super::live_projection::live_undefined_symbols(inputs, &["main", "spl_main"])?
            .into_iter()
            .collect())
    }

    #[cfg(target_os = "macos")]
    fn stage4_live_undefined_symbols(temp_dir: &Path, inputs: &[PathBuf]) -> Result<HashSet<String>, String> {
        let projection_dir = temp_dir.join("stage4_live");
        std::fs::create_dir_all(&projection_dir)
            .map_err(|err| format!("create Stage4 live projection directory: {err}"))?;
        let response = Self::write_linker_object_response_file(&projection_dir, inputs)?;
        let live = temp_dir.join("stage4_live_entry.o");
        let cc = target_c_compiler(effective_target());
        let mut command = std::process::Command::new(&cc);
        // The trial link below is a real linker invocation, so it must honour the
        // same SIMPLE_LINKER preference as the final link — otherwise a run
        // that asked for lld still spawns the default linker here. The caller
        // (`link_objects`) already resolved and validated the value, so this
        // lookup cannot introduce a new failure mode; it only re-reads it.
        if let Some(name) = requested_linker_driver_name()? {
            command.arg(format!("-fuse-ld={name}"));
        }
        // ld64 rejects `-r` together with `-dead_strip`, and a non-stripped
        // relocatable projection keeps runtime references from unreachable
        // closure code (kernel port I/O, virtio, baremetal intrinsics) that no
        // hosted provider can ever own. Use a dead-stripped trial link that
        // tolerates dangling references instead; its undefined imports are
        // exactly the live runtime requests.
        #[cfg(target_os = "macos")]
        command
            .arg("-Wl,-dead_strip")
            .arg("-Wl,-undefined,dynamic_lookup")
            .arg("-Wl,-u,_main")
            .arg("-Wl,-u,_spl_main");
        let output = command
            .arg(format!("@{}", response.display()))
            .arg("-o")
            .arg(&live)
            .output()
            .map_err(|err| format!("execute Stage4 live entry projection with {cc}: {err}"))?;
        if !output.status.success() {
            return Err(format!(
                "Stage4 live entry projection failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        Self::read_undefined_symbol_set(&live)
    }

    fn cached_global_symbols<'a>(
        cache: &'a mut HashMap<PathBuf, Vec<String>>,
        obj: &Path,
    ) -> Result<&'a Vec<String>, String> {
        let key = safe_canonicalize(obj);
        if !cache.contains_key(&key) {
            let symbols = Self::read_global_symbols(obj)?;
            cache.insert(key.clone(), symbols);
        }
        cache
            .get(&key)
            .ok_or_else(|| format!("missing symbol cache entry for {}", obj.display()))
    }

    pub(crate) fn freestanding_simple_main_entry_symbol(
        object_paths: &[PathBuf],
        symbol_cache: &mut HashMap<PathBuf, Vec<String>>,
    ) -> Result<Option<String>, String> {
        let mut qualified_candidate: Option<String> = None;
        for obj in object_paths {
            for sym in Self::cached_global_symbols(symbol_cache, obj)? {
                if sym == "spl_main" {
                    return Ok(Some("spl_main".to_string()));
                }
                if sym.ends_with("__spl_main") && qualified_candidate.is_none() {
                    qualified_candidate = Some(sym.to_string());
                }
            }
        }
        Ok(qualified_candidate)
    }

    pub(super) fn main_stub_c_source(target: Target) -> &'static str {
        if uses_msvc_flags(target.linker_flavor()) {
            r#"
#include <wchar.h>

#ifdef __cplusplus
extern "C" {
#endif
    int spl_main(void);
    void rt_set_args_wide(int argc, const wchar_t** argv);
    void __simple_runtime_init(void);
    void __simple_runtime_shutdown(void);
    // generate_init_caller() ALWAYS emits a concrete (non-weak) definition
    // of this symbol -- even when init_names is empty -- so it is safe to
    // declare and call directly here with no /ALTERNATENAME fallback,
    // exactly like the non-MSVC `main()` stub below does (guarded there by
    // a weak-symbol null check instead, since MSVC/clang-cl has no
    // __attribute__((weak))). Omitting this call was the actual bug: every
    // module-level global that needs a heap-boxed initializer
    // (codegen/llvm/backend_core.rs, `__module_init[_<prefix>]`) never ran
    // its initializer on Windows, leaving the global's storage at its
    // PE-loader-zeroed BSS default (null) -- see
    // doc/08_tracking/bug/windows_msvc_module_init_alternatename_link_order_2026-08-31.md.
    void __simple_call_module_inits(void);
#pragma comment(linker, "/ALTERNATENAME:spl_main=_spl_main_stub")
#pragma comment(linker, "/ALTERNATENAME:__simple_runtime_init=___simple_runtime_init_stub")
#pragma comment(linker, "/ALTERNATENAME:__simple_runtime_shutdown=___simple_runtime_shutdown_stub")
int _spl_main_stub(void) { return 0; }
void ___simple_runtime_init_stub(void) {}
void ___simple_runtime_shutdown_stub(void) {}
#ifdef __cplusplus
}
#endif
int wmain(int argc, wchar_t** argv) {
    __simple_runtime_init();
    __simple_call_module_inits();
    rt_set_args_wide(argc, (const wchar_t**)argv);
    int r = spl_main();
    __simple_runtime_shutdown();
    return r;
}
"#
        } else if target.os == TargetOS::Windows {
            // PE/COFF weak externals bind `.weak.<sym>.default.<caller>` to
            // absolute zero instead of extracting archive members. Keep the
            // entry point, init caller, and argv setter strong so lazy COFF
            // archive links pull them without forcing unused host modules.
            r#"
#ifdef __cplusplus
extern "C" {
#endif
    int spl_main(void);
    void __simple_call_module_inits(void);
    void rt_set_args(int argc, char** argv);
    void __attribute__((weak)) __simple_runtime_init(void);
    void __attribute__((weak)) __simple_runtime_shutdown(void);
#ifdef __cplusplus
}
#endif
int main(int argc, char** argv) {
    if (__simple_runtime_init) __simple_runtime_init();
    __simple_call_module_inits();
    rt_set_args(argc, argv);
    int r = spl_main();
    if (__simple_runtime_shutdown) __simple_runtime_shutdown();
    return r;
}
"#
        } else {
            r#"
#if defined(__APPLE__)
#ifdef __cplusplus
extern "C" {
#endif
    int __attribute__((weak)) spl_main(void) { return 0; }
    void rt_set_args(int, char**);
    void __attribute__((weak)) __simple_runtime_init(void) {}
    void __attribute__((weak)) __simple_runtime_shutdown(void) {}
    void __attribute__((weak)) __simple_call_module_inits(void) {}
#ifdef __cplusplus
}
#endif
#else
#ifdef __cplusplus
extern "C" {
#endif
    int __attribute__((weak)) spl_main(void);
    void __attribute__((weak)) __simple_call_module_inits(void);
    void rt_set_args(int argc, char** argv);
    void __attribute__((weak)) __simple_runtime_init(void);
    void __attribute__((weak)) __simple_runtime_shutdown(void);
#ifdef __cplusplus
}
#endif
#endif
int main(int argc, char** argv) {
    if (__simple_runtime_init) __simple_runtime_init();
    if (__simple_call_module_inits) __simple_call_module_inits();
    rt_set_args(argc, argv);
    int r = spl_main ? spl_main() : 0;
    if (__simple_runtime_shutdown) __simple_runtime_shutdown();
    return r;
}
"#
        }
    }

    /// Compile the C main stub to an object file.
    pub(crate) fn compile_main_stub(&self, temp_dir: &Path) -> Result<PathBuf, String> {
        let main_c = temp_dir.join("_main_stub.c");
        let target = effective_target();
        let cc = generated_c_source_compiler(target);
        let is_msvc = uses_msvc_flags(target.linker_flavor());
        let stub_code = Self::main_stub_c_source(target);

        std::fs::write(&main_c, stub_code).map_err(|e| format!("write main stub: {e}"))?;

        let main_o = temp_dir.join("_main_stub.o");
        let clang_cl_args: Vec<String> = vec![
            "/c".to_string(),
            format!("/Fo{}", main_o.display()),
            "/Gy".to_string(),
            main_c.display().to_string(),
        ];
        let other_args: Vec<String> = vec![
            "-c".to_string(),
            "-Os".to_string(),
            "-ffunction-sections".to_string(),
            "-fdata-sections".to_string(),
            "-fno-asynchronous-unwind-tables".to_string(),
            "-fno-unwind-tables".to_string(),
            "-fno-stack-protector".to_string(),
            "-o".to_string(),
            main_o.display().to_string(),
            main_c.display().to_string(),
        ];
        let argv: &[String] = if is_msvc { &clang_cl_args } else { &other_args };
        let mut cmd = std::process::Command::new(&cc);
        cmd.args(argv);
        if !is_msvc {
            if let Some(flag) = generated_c_target_flag(target, &cc, generated_c_object_triple(target)) {
                cmd.arg(flag);
            }
        }
        let output = cmd
            .output()
            .map_err(|e| format!("compile main stub: failed to spawn `{} {}`: {e}", cc, argv.join(" ")))?;
        if !output.status.success() {
            // clang-cl (like cl.exe) writes diagnostics to STDOUT, not stderr --
            // capturing only stderr here previously produced a message ending
            // in ": " with nothing after it. Capture both streams plus the
            // exact argv invoked so the failure is diagnosable without a
            // manual reproduction.
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "Failed to compile main stub ({} {}): exit={:?} stdout=[{}] stderr=[{}]",
                cc,
                argv.join(" "),
                output.status.code(),
                stdout.trim(),
                stderr.trim()
            ));
        }
        Ok(main_o)
    }

    /// Deduplicate module initializers (skipping `__module_init_dynamic` and any
    /// `__module_init_*_dynamic` already called by its object's owner
    /// `__module_init[_<prefix>]`) and order them topologically so dependencies
    /// run before dependents, breaking ties and cycles deterministically by name.
    /// Bug: seed_native_module_initializers_run_twice_2026-12-25
    pub(crate) fn order_module_init_symbols(object_symbols: &[Vec<(String, bool)>]) -> Vec<String> {
        use std::collections::{BTreeSet, HashMap, HashSet};

        struct InitUnit {
            inits: Vec<String>,
            primary: String,
            undefs: Vec<String>,
        }

        let mut units: Vec<InitUnit> = Vec::new();
        let mut unique_def_owner: HashMap<String, Option<usize>> = HashMap::new();

        for globals in object_symbols {
            let mut inits: Vec<String> = Vec::new();
            for (name, is_undef) in globals {
                if *is_undef || !name.starts_with("__module_init_") {
                    continue;
                }
                let normalized = name.replace('.', "_dot_");
                inits.push(normalized);
            }
            let inits_set: HashSet<String> = inits.iter().cloned().collect();
            let has_non_dynamic_owner = inits
                .iter()
                .any(|init| !init.ends_with("_dynamic") && !init.contains("_dynamic_optional_"));
            inits.retain(|name| {
                if name == "__module_init_dynamic" {
                    return false;
                }
                if let Some(owner) = name.strip_suffix("_dynamic") {
                    if has_non_dynamic_owner || inits_set.contains(owner) {
                        return false;
                    }
                }
                true
            });
            inits.sort();
            inits.dedup();
            if inits.is_empty() {
                continue;
            }
            let unit_idx = units.len();
            let mut undefs = Vec::new();
            for (name, is_undef) in globals {
                if *is_undef {
                    undefs.push(name.clone());
                } else {
                    unique_def_owner
                        .entry(name.clone())
                        .and_modify(|owner| *owner = None)
                        .or_insert(Some(unit_idx));
                }
            }
            let primary = inits[0].clone();
            units.push(InitUnit {
                inits,
                primary,
                undefs,
            });
        }

        let n = units.len();
        let mut deps: Vec<HashSet<usize>> = vec![HashSet::new(); n];
        let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut in_degree: Vec<usize> = vec![0; n];

        for (unit_idx, unit) in units.iter().enumerate() {
            for sym in &unit.undefs {
                if let Some(Some(provider)) = unique_def_owner.get(sym) {
                    if *provider != unit_idx && deps[unit_idx].insert(*provider) {
                        dependents[*provider].push(unit_idx);
                        in_degree[unit_idx] += 1;
                    }
                }
            }
        }

        let mut ready: BTreeSet<(String, usize)> = BTreeSet::new();
        for (idx, deg) in in_degree.iter().enumerate() {
            if *deg == 0 {
                ready.insert((units[idx].primary.clone(), idx));
            }
        }

        let mut done = vec![false; n];
        let mut ordered_names = Vec::new();
        let mut seen_names = HashSet::new();
        let mut remaining = n;

        while remaining > 0 {
            let next = if let Some(item) = ready.pop_first() {
                item.1
            } else {
                // Break cycles deterministically by sorted primary init name.
                let (fallback_idx, _) = units
                    .iter()
                    .enumerate()
                    .filter(|(idx, _)| !done[*idx])
                    .min_by(|(ia, a), (ib, b)| a.primary.cmp(&b.primary).then_with(|| ia.cmp(ib)))
                    .expect("remaining > 0 implies an unvisited unit");
                fallback_idx
            };
            if done[next] {
                continue;
            }
            done[next] = true;
            remaining -= 1;
            for name in &units[next].inits {
                if seen_names.insert(name.clone()) {
                    ordered_names.push(name.clone());
                }
            }
            for &dep in &dependents[next] {
                if done[dep] {
                    continue;
                }
                in_degree[dep] = in_degree[dep].saturating_sub(1);
                if in_degree[dep] == 0 {
                    ready.insert((units[dep].primary.clone(), dep));
                }
            }
        }
        ordered_names
    }

    /// Generate a constructor function that calls all __module_init_* functions.
    pub(crate) fn generate_init_caller(
        &self,
        temp_dir: &Path,
        object_paths: &[PathBuf],
        _symbol_cache: Option<&mut HashMap<PathBuf, Vec<String>>>,
    ) -> Result<(Option<PathBuf>, Vec<String>), String> {
        let mut object_symbols: Vec<Vec<(String, bool)>> = Vec::with_capacity(object_paths.len());
        for obj in object_paths {
            if let Some(globals) = read_relocatable_globals_in_process(obj)? {
                object_symbols.push(globals);
            } else {
                let typed = Self::read_global_symbol_types(obj)?;
                let converted = typed
                    .into_iter()
                    .map(|(kind, name)| {
                        let is_undef = matches!(kind.as_str(), "U" | "w" | "v");
                        (name, is_undef)
                    })
                    .collect();
                object_symbols.push(converted);
            }
        }
        // Always emit the caller, even when this entry has no module init
        // functions. The generated main stub references
        // `__simple_call_module_inits`; ELF accepts that weak undefined symbol,
        // but Darwin's classic linker rejects it. An empty concrete owner keeps
        // the hosted link contract identical on every Unix platform.
        let init_names = Self::order_module_init_symbols(&object_symbols);

        let cross_target = effective_target();
        let cc = generated_c_source_compiler(cross_target);
        let is_msvc = uses_msvc_flags(cross_target.linker_flavor());
        let use_llvm_backend = self.config.backend == "llvm";
        let init_target_triple = generated_c_object_triple(cross_target);

        let mut code = String::from("// Auto-generated: calls all __module_init_* functions\n");
        code.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n");
        if is_msvc {
            for name in &init_names {
                code.push_str(&format!("    void {}(void);\n", name));
            }
            for name in &init_names {
                let stub = format!("_{}_stub", name);
                code.push_str(&format!(
                    "#pragma comment(linker, \"/ALTERNATENAME:{}={}\")\n\
                     void {}(void) {{}}\n",
                    name, stub, stub
                ));
            }
            code.push_str("void __simple_call_module_inits(void) {\n");
            for name in &init_names {
                code.push_str(&format!("    {}();\n", name));
            }
            code.push_str("}\n");
        } else if cross_target.os == simple_common::target::TargetOS::Windows {
            // Every name was scanned from a real definition. Strong references
            // let GNU COFF lazily extract those members without zero weak aliases.
            for name in &init_names {
                code.push_str(&format!("    void {}(void);\n", name));
            }
            code.push_str("void __simple_call_module_inits(void) {\n");
            for name in &init_names {
                code.push_str(&format!("    {}();\n", name));
            }
            code.push_str("}\n");
        } else {
            for name in &init_names {
                code.push_str(&format!("    void __attribute__((weak)) {}(void);\n", name));
            }
            code.push_str("void __simple_call_module_inits(void) {\n");
            for name in &init_names {
                code.push_str(&format!("    if ({}) {}();\n", name, name));
            }
            code.push_str("}\n");
        }
        code.push_str("#ifdef __cplusplus\n}\n#endif\n");

        let init_c = temp_dir.join("_init_all.c");
        std::fs::write(&init_c, &code).map_err(|e| format!("write init_all: {e}"))?;

        let init_o = temp_dir.join("_init_all.o");
        // `is_msvc`: clang-cl shares the MSVC driver CLI, and
        // taking the GNU branch made it read `-o` as its deprecated `/o`, so the
        // object was written to the CWD as `_init_all.obj` instead of to
        // `temp_dir`. The link then failed with `LNK1181: cannot open input file
        // ..._init_all.o`. The sibling main-stub compile above already gates on
        // `is_msvc`, which is why only this object went missing.
        let status = if is_msvc {
            let mut cmd = std::process::Command::new(&cc);
            cmd.arg("/c")
                .arg("/O2")
                .arg("/Gy")
                .arg(format!("/Fo{}", init_o.display()));
            if let Some(flag) = generated_c_target_flag(cross_target, &cc, init_target_triple) {
                cmd.arg(flag);
            }
            match cross_target.arch {
                simple_common::target::TargetArch::Riscv64 if use_llvm_backend => {
                    cmd.arg("-march=rv64imac").arg("-mabi=lp64");
                }
                simple_common::target::TargetArch::Riscv64 => {
                    cmd.arg("-march=rv64gc").arg("-mabi=lp64d");
                }
                simple_common::target::TargetArch::Riscv32 => {
                    cmd.arg("-march=rv32imac").arg("-mabi=ilp32");
                }
                _ => {}
            }
            // Freestanding RISC-V kernels load high (e.g. 0x80200000); the init
            // caller takes the address of each __module_init_* via HI20/LO12, so
            // it must use the same medany code model as the kernel objects, or
            // those relocations overflow medlow's ±2GB-from-zero window.
            if matches!(
                cross_target.arch,
                simple_common::target::TargetArch::Riscv64 | simple_common::target::TargetArch::Riscv32
            ) {
                cmd.arg("-mcmodel=medany");
            }
            cmd.arg(&init_c)
                .status()
                .map_err(|e| format!("compile init_all: {e}"))?
        } else {
            let mut cmd = std::process::Command::new(&cc);
            cmd.arg("-c")
                .arg("-Os")
                .arg("-ffunction-sections")
                .arg("-fdata-sections")
                .arg("-fno-asynchronous-unwind-tables")
                .arg("-fno-unwind-tables")
                .arg("-fno-stack-protector");
            if let Some(flag) = generated_c_target_flag(cross_target, &cc, init_target_triple) {
                cmd.arg(flag);
            }
            match cross_target.arch {
                simple_common::target::TargetArch::Riscv64 if use_llvm_backend => {
                    cmd.arg("-march=rv64imac").arg("-mabi=lp64");
                }
                simple_common::target::TargetArch::Riscv64 => {
                    cmd.arg("-march=rv64gc").arg("-mabi=lp64d");
                }
                simple_common::target::TargetArch::Riscv32 => {
                    cmd.arg("-march=rv32imac").arg("-mabi=ilp32");
                }
                _ => {}
            }
            // Match the kernel objects' medany code model (see HI20-overflow note
            // in the clang-cl arm above) so high-loaded freestanding RISC-V links.
            if matches!(
                cross_target.arch,
                simple_common::target::TargetArch::Riscv64 | simple_common::target::TargetArch::Riscv32
            ) {
                cmd.arg("-mcmodel=medany");
            }
            cmd.arg(&init_c)
                .arg("-o")
                .arg(&init_o)
                .status()
                .map_err(|e| format!("compile init_all: {e}"))?
        };
        if !status.success() {
            return Err(format!("compile init_all.c failed ({})", cc));
        }
        Ok((Some(init_o), init_names))
    }

    /// Compile C runtime sources to object files (currently disabled).
    pub(crate) fn compile_c_runtime(&self, _temp_dir: &Path) -> Result<Vec<PathBuf>, String> {
        Ok(Vec::new())
    }

    /// Link object files into a native binary using LinkerBuilder.
    pub(crate) fn link_objects(
        &self,
        temp_dir: &Path,
        object_paths: &[PathBuf],
        imports: &ModuleImports,
    ) -> Result<(), String> {
        self.validate_piped_observer_lane()?;
        // Resolve the `SIMPLE_LINKER` preference FIRST, before any archive is
        // built or any object is projected: an unsupported or uninstallable
        // value is a configuration error, and reporting it after several
        // minutes of runtime-capsule work would be indistinguishable from the
        // silent-ignore behaviour this replaces.
        let requested_linker = requested_linker_driver_name()?;

        let cross_target = effective_target();
        let is_elf_target = matches!(cross_target.os, TargetOS::Linux | TargetOS::FreeBSD);
        let is_linux_target = is_linux_link_target(cross_target);
        // Use the OS component of the resolved target to decide freestanding routing.
        // `self.config.target.is_some()` was previously used here but is incorrect:
        // it routes any --target (including hosted cross-compiles like
        // x86_64-unknown-linux-gnu) to the freestanding path, which emits
        // -nostdlib/-ffreestanding and skips the C runtime archive. Since
        // set_target_override() is always called alongside config.target, the
        // effective_target() OS already reflects the right value.
        let is_freestanding = cross_target.os == simple_common::target::TargetOS::None
            || cross_target.os == simple_common::target::TargetOS::SimpleOS;
        if is_freestanding {
            return self.link_objects_freestanding(object_paths, temp_dir, imports);
        }

        let inline_asm_o = inline_asm_emit::compile_inline_asm_c(temp_dir, None)?;
        let mut link_object_paths: Vec<PathBuf> = object_paths.to_vec();
        if let Some(obj) = inline_asm_o {
            link_object_paths.push(obj);
        }
        let object_paths = link_object_paths.as_slice();

        let main_o = self.compile_main_stub(temp_dir)?;
        let (init_o, init_names) = self.generate_init_caller(temp_dir, object_paths, None)?;
        let mut extra_link_objects = configured_extra_link_objects()?;
        if let Some(observer) = self.piped_observer.archive() {
            extra_link_objects.push(observer.to_path_buf());
        }
        let bootstrap_tools_authority = if self.resolve_runtime_lane() == super::NativeRuntimeLane::BootstrapTools {
            Some(self.bootstrap_tools_authority()?)
        } else {
            None
        };
        let selected_runtime = if let Some(authority) = bootstrap_tools_authority.as_ref() {
            Some((authority.native_all.clone(), true))
        } else {
            self.selected_runtime_library(temp_dir)?
        };
        self.reject_unexpected_native_all(selected_runtime.as_ref())?;
        if self.piped_observer.is_rust() {
            let core = &selected_runtime.as_ref().ok_or("observer C owner absent")?.0;
            let mut providers = object_paths.to_vec();
            providers.push(main_o.clone());
            if let Some(init) = init_o.as_ref() { providers.push(init.clone()); }
            providers.extend(extra_link_objects.iter().cloned());
            self.piped_observer.verify_link_inputs(core, &providers)?;
        }
        // SQLite's provider borrows the selected runtime owner's bounded string
        // ABI. It does not bring in the incompatible core-C value/array owner.
        let bootstrap_tools_sqlite = if bootstrap_tools_authority.is_some()
            && Self::entry_objects_require_sqlite(object_paths)?
        {
            Some(build_bootstrap_tools_sqlite_runtime(&temp_dir.join("bootstrap_tools_sqlite"))?)
        } else {
            None
        };
        let bootstrap_mutex_runtime = if super::config::is_bootstrap_main_entry(&self.entry_file)
            && selected_runtime
                .as_ref()
                .is_some_and(|(_, is_native_all)| *is_native_all)
            // Native FreeBSD uses the same ELF closure and LLVM objcopy
            // semantics as GNU/Linux. Keep Rust's array providers authoritative
            // when supplying the C-only bootstrap runtime exports.
            && cfg!(any(all(target_os = "linux", target_env = "gnu"), target_os = "freebsd", target_os = "macos"))
        {
            let core = build_core_c_runtime_supplement_library(&temp_dir.join("bootstrap_mutex_core_c_runtime"))
                .ok_or_else(|| "failed to build the bootstrap mutex core-C authority".to_string())?;
            Some(build_bootstrap_mutex_runtime_capsule_archive(
                &core,
                &temp_dir.join("bootstrap_mutex_runtime_capsule"),
                Some(&selected_runtime.as_ref().expect("selected native-all authority").0),
            )?)
        } else {
            None
        };
        let host_gpu_lane = self.resolve_runtime_lane() == super::NativeRuntimeLane::HostGpu;
        // host-gpu-native-all: the vulkan native_all archive is the primary
        // runtime (linked first, so one owner holds the argv family); this
        // supplement follows it for the C-only names. No hosted rlib: the
        // archive already carries spl_hosted_runtime.
        let host_gpu_native_all_lane =
            self.resolve_runtime_lane() == super::NativeRuntimeLane::HostGpuNativeAll;
        let host_gpu_core_runtime = if host_gpu_lane || host_gpu_native_all_lane {
            Some(
                build_core_c_runtime_supplement_library(&temp_dir.join("host_gpu_core_c_runtime"))
                    .ok_or_else(|| "failed to build the host-gpu core-C runtime supplement".to_string())?,
            )
        } else {
            None
        };
        let host_gpu_hosted_runtime = if let Some(authority) = bootstrap_tools_authority.as_ref() {
            Some(authority.hosted_runtime.clone())
        } else if host_gpu_lane {
            let runtime_path = self
                .config
                .runtime_path
                .as_deref()
                .ok_or_else(|| "host-gpu requires an explicit runtime path".to_string())?;
            Some(find_hosted_runtime_rlib(runtime_path).ok_or_else(|| {
                format!(
                    "host-gpu canonical hosted runtime rlib is missing under `{}`",
                    runtime_path.display()
                )
            })?)
        } else {
            None
        };
        #[cfg(any(target_os = "linux", target_os = "freebsd"))]
        let selected_runtime = match selected_runtime {
            // Constructor removal exists only for the diagnostic legacy mode
            // that force-loads every native-all member.  Selective archive
            // extraction must retain LLVM's non-registration constructors;
            // removing them corrupts module creation in the packaged compiler.
            Some((runtime_lib, true)) if std::env::var("SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE").as_deref() == Ok("1") => {
                let filtered = strip_llvm_constructors(&runtime_lib, temp_dir).map_err(|err| {
                    // Display, not `{:?}`: StripError's Display carries the LIM-010
                    // tag and the remediation. The debug form printed bare variant
                    // names and told the user nothing about the Stage 3 segfault.
                    format!(
                        "failed to strip LLVM constructors from {}: {}",
                        runtime_lib.display(),
                        err
                    )
                })?;
                Some((filtered, true))
            }
            other => other,
        };
        // The dynamic lane bypasses the whole exact-provider profile below.
        // That profile exists to make a set of STATIC archives link without
        // duplicate or missing definitions: it projects the Rust runtime into a
        // capsule, localizes everything outside the requested ABI, and audits
        // disjointness between the core-C, compiler-backfill and provider
        // archives. A shared object needs none of it -- the dynamic linker
        // resolves at load time, and a definition in the executable simply
        // takes precedence over the library's, so there is no collision class
        // to project away.
        let dynamic_runtime_lane = selected_runtime
            .as_ref()
            .is_some_and(|(path, _)| super::config::is_shared_runtime_library(path));
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let stage4_c_providers = if self.is_authorized_stage4_compiler_entry() && !dynamic_runtime_lane {
            build_stage4_cli_c_provider_archives(&temp_dir.join("stage4_c_providers"))?
        } else {
            Vec::new()
        };
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let stage4_c_providers: Vec<PathBuf> = Vec::new();
        let exact_stage4 = !stage4_c_providers.is_empty();
        if exact_stage4 && std::env::var("SIMPLE_NO_STUB_FALLBACK").as_deref() != Ok("1") {
            return Err("Stage4 exact provider profile requires SIMPLE_NO_STUB_FALLBACK=1".to_string());
        }
        // The vulkan native_all closure carries ~36 dead pre-GC references
        // (rt_metal_*, rt_oneapi_*, ...) that the nm preflight cannot tell from
        // live ones, and stub fallback would weak-stub names the ICD needs. Only
        // the strict, GC-aware final link is authoritative for this lane.
        if host_gpu_native_all_lane && std::env::var("SIMPLE_NO_STUB_FALLBACK").as_deref() != Ok("1") {
            return Err(
                "host-gpu-native-all requires SIMPLE_NO_STUB_FALLBACK=1 (strict final link: no stubs, \
                 every live undefined symbol fails the link)"
                    .to_string(),
            );
        }
        let stage4_rust_runtime = if exact_stage4 {
            let runtime_path = self
                .config
                .runtime_path
                .as_ref()
                .ok_or_else(|| "Stage4 requires an explicit Rust runtime path".to_string())?;
            // Project from the staticlib, not the bare rlib. The staticlib
            // carries the Rust std/alloc and crate dependency closure needed
            // by retained runtime exports while the capsule localizes every
            // definition outside the requested ABI.
            Some(Self::stage4_rust_runtime_staticlib(runtime_path)?)
        } else {
            None
        };
        let mut backfill_providers = stage4_c_providers.clone();
        if let Some(rust_runtime) = stage4_rust_runtime.as_ref() {
            backfill_providers.push(rust_runtime.clone());
        }
        let compiler_backfill = if dynamic_runtime_lane {
            // Take the backfill archive as it is. Projecting it against a
            // shared object would be meaningless: an archive member and a
            // dynamic definition never collide (the executable's own
            // definition wins), so there is nothing to localize, and the
            // projection helpers read archive members, not ELF dynamic tables.
            // Measured on this host, the backfill's 76 `rt_*` definitions
            // (all `rt_cranelift_*`) are disjoint from the shared runtime's
            // 1,646 exported `rt_*` -- the two compose rather than overlap.
            self.selected_stage4_compiler_backfill_archive()?
        } else {
            self.prepare_stage4_compiler_backfill_archive(selected_runtime.as_ref(), &backfill_providers, temp_dir)?
        };
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let stage4_profile = if exact_stage4 {
            let (core, is_native_all) = selected_runtime
                .as_ref()
                .ok_or_else(|| "Stage4 requires the fresh core-C runtime".to_string())?;
            if *is_native_all {
                return Err("Stage4 exact provider profile forbids native_all".to_string());
            }
            let compiler = compiler_backfill
                .as_ref()
                .ok_or_else(|| "Stage4 requires the dedicated compiler backfill".to_string())?;
            validate_stage4_cli_c_provider_archive_disjointness(core, compiler, &stage4_c_providers)?;

            let rust_runtime = stage4_rust_runtime.as_ref().expect("validated Stage4 Rust runtime");
            let mut provider_paths = vec![compiler.as_path(), core.as_path(), rust_runtime.as_path()];
            provider_paths.extend(stage4_c_providers.iter().map(PathBuf::as_path));
            let alias_stub = super::stubs::generate_stub_object_with_policy(
                temp_dir, object_paths, &main_o, &provider_paths, imports, &[], self.piped_observer.is_rust())?;
            let requested =
                Self::stage4_live_runtime_requests(temp_dir, object_paths, &main_o, init_o.as_ref(), &alias_stub)?;

            let compiler_defined = Self::read_defined_symbol_set(compiler)?;
            let mut c_defined = Self::read_defined_symbol_set(core)?;
            for provider in &stage4_c_providers {
                c_defined.extend(Self::read_defined_symbol_set(provider)?);
            }
            let rust_defined = Self::read_defined_symbol_set(rust_runtime)?;
            let mut c_requested = Vec::new();
            let mut rust_requested = Vec::new();
            let mut missing = Vec::new();
            for symbol in requested {
                if compiler_defined.contains(&symbol) {
                    continue;
                }
                if c_defined.contains(&symbol) {
                    c_requested.push(symbol);
                } else if rust_defined.contains(&symbol) {
                    rust_requested.push(symbol);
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
            let mut allowed_c_runtime: Vec<String> = c_defined
                .iter()
                .filter(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_"))
                .cloned()
                .collect();
            allowed_c_runtime.sort();
            let rust_capsule = build_stage4_rust_runtime_projection_archive(
                rust_runtime,
                &rust_requested,
                &allowed_c_runtime,
                &temp_dir.join("stage4_rust_runtime"),
            )?;
            for dependency in Self::read_undefined_symbol_set(&rust_capsule)? {
                if c_defined.contains(&dependency) && !c_requested.contains(&dependency) {
                    c_requested.push(dependency);
                }
            }
            // The generated main stub declares the runtime-control surface as
            // WEAK no-op DEFINITIONS (not undefined references), so liveness
            // never requests these and the capsule localizes them — the weak
            // no-ops then win the final link: argv is never captured (every
            // CLI invocation fell through to the empty-args REPL path,
            // 2026-07-25) and runtime init/shutdown never run. Keep every
            // stub-contract symbol the core C runtime actually defines global.
            // Keep the complete argv family with `rt_set_args`, rather than
            // merely keeping the setter.  The adjacent Rust projection has
            // strong argv exports; any getter localized from this C capsule
            // would otherwise resolve to that foreign state.  The core-C
            // setter and getters are one initialized provider contract.
            for contract in STAGE4_CORE_C_ARGV_PROVIDER_SYMBOLS.iter().copied().chain([
                "__simple_runtime_init",
                "__simple_runtime_shutdown",
                "__simple_call_module_inits",
            ]) {
                if c_defined.contains(contract) && !c_requested.iter().any(|s| s == contract) {
                    c_requested.push(contract.to_string());
                }
            }
            c_requested.sort();
            let c_capsule = build_stage4_runtime_capsule_archive(
                core,
                &stage4_c_providers,
                &c_requested,
                &temp_dir.join("stage4_runtime_capsule"),
            )?;
            Some((alias_stub, rust_capsule, c_capsule))
        } else {
            None
        };
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let stage4_profile: Option<(PathBuf, PathBuf, PathBuf)> = None;
        let has_native_all = selected_runtime
            .as_ref()
            .is_some_and(|(_, is_native_all)| *is_native_all);

        let cc = if cross_target.os == simple_common::target::TargetOS::Windows {
            target_c_compiler(cross_target)
        } else if has_native_all || host_gpu_lane {
            target_cxx_compiler(cross_target)
        } else {
            target_c_compiler(cross_target)
        };
        // Fail fast with the install hint instead of a bare spawn error: the
        // detector reports a clang name even when none is installed.
        simple_common::platform::cc_detect::require_compiler(&cc)?;
        let is_msvc = uses_msvc_flags(cross_target.linker_flavor());
        let is_clang_cl = is_clang_cl_driver(is_msvc, &cc);
        let mut cmd = std::process::Command::new(&cc);
        if is_msvc {
            if let Ok(cl) = std::env::var("CL") {
                super::linker_env::configure_msvc_link_cl(&mut cmd, &cl);
            }
        }
        if let Some(flag) = windows_gnu_target_flag(cross_target, &cc) {
            cmd.arg(flag);
            // Clang + LLD only on this lane -- never GNU ld. Without this the
            // mingw driver links with whatever bare `ld` PATH offers. Measured
            // 2026-09-27: that was mingw-winlibs ld.exe, which (a) cannot
            // consume the verbatim cache-root paths at all (see
            // tools::respell_args_for_external_tool) and (b) left
            // `clock_gettime64` undefined for runtime_native.obj. ld.lld
            // handles both. Emitted BEFORE any SIMPLE_LINKER override below so
            // an explicit request still wins (clang takes the last -fuse-ld).
            cmd.arg("-fuse-ld=lld");
            // LLVM runtime, never libgcc/libgcc_eh: llvm-mingw ships compiler-rt
            // builtins + libunwind (+ libc++), not GCC's runtime.
            cmd.arg("--rtlib=compiler-rt");
            cmd.arg("--unwindlib=libunwind");
        }
        // Honour SIMPLE_LINKER. `-fuse-ld=<name>` is used rather than invoking
        // the linker binary directly because this is the HOSTED link: the C
        // driver contributes crt1/crti/crtn, the libc and libgcc search paths,
        // and the sysroot for a cross target. Selecting the linker program
        // ourselves would mean reconstructing all of that by hand, which is
        // exactly the kind of change that breaks a bootstrap. One extra
        // argument, emitted only when the variable is set, keeps the default
        // command byte-identical.
        //
        // Skipped for a real MSVC driver (`cl.exe` has no `-fuse-ld`);
        // clang-cl does accept it, so it stays enabled there.
        if let Some(name) = requested_linker {
            if !is_msvc || is_clang_cl {
                cmd.arg(format!("-fuse-ld={name}"));
            }
        } else if is_clang_cl && has_lld_link_available_for_cc(&cc) {
            // Default Windows MSVC builds leave SIMPLE_LINKER unset; pass
            // -fuse-ld=lld explicitly when lld-link is available so clang-cl
            // uses LLD per toolchain policy and thread bounding activates.
            cmd.arg("-fuse-ld=lld");
        }
        if !is_msvc {
            cmd.arg("-fPIC");
        }

        #[cfg(target_os = "macos")]
        add_macos_base_link_args(&mut cmd)?;

        cmd.args(hosted_elf_link_args(cross_target, exact_stage4));

        if let Some(ref ls) = self.config.linker_script {
            cmd.arg(format!("-T{}", ls.display()));
        }

        // M4 (LLVM mem-infra lane): link the ASan runtime (`libclang_rt.asan`)
        // when `--sanitize`/`--mem-infra=asan` requested it. The CLI already
        // rejects this combination on any backend but llvm (see
        // `driver/src/cli/native_build.rs`), so the backend check here is a
        // second, cheap guard against a config built some other way (e.g. a
        // future direct `NativeProjectBuilder` caller) silently asking the
        // linker for a runtime whose IR was never actually instrumented —
        // `codegen/llvm/backend_core.rs::llvm_asan_enabled` is what runs the
        // `asan` module pass, and it is gated on the LLVM backend only.
        if self.config.sanitize && self.config.backend == "llvm" {
            cmd.arg("-fsanitize=address");
        }

        // M4 (LLVM mem-infra lane): link the MemProfiler runtime
        // (`libclang_rt.memprof`) when `--memprof`/`--mem-infra=memprof`
        // requested it. Same backend-only second guard as `sanitize` above —
        // `codegen/llvm/backend_core.rs::llvm_memprof_enabled` is what runs
        // the `memprof`/`memprof-module` passes, gated on the LLVM backend
        // only. `-fmemory-profile` on the driver is confirmed (via `clang
        // -fmemory-profile ... -###`) to be the flag that makes the C/C++
        // driver itself add `--whole-archive libclang_rt.memprof-<arch>.a
        // --no-whole-archive` — same one-flag-does-both shape as
        // `-fsanitize=address`.
        if self.config.memprof && self.config.backend == "llvm" {
            cmd.arg("-fmemory-profile");
        }

        // clang-cl linker arguments are accumulated and emitted ONCE, after
        // every compiler argument, because `/link` consumes the rest of the
        // command line (see clang_cl_whole_archive_arg).
        // Accumulates arguments destined for the trailing `/link` group. Named for
        // the MSVC *driver* convention, not for clang-cl specifically: cl.exe
        // and clang-cl share this CLI exactly. Routing real cl.exe through the
        // GNU `-Wl,` spelling instead was the Stage 2 link failure -- cl parses
        // `-Wl,...` as its `/W` warning-level option and rejects the remainder
        // with `D8021: invalid numeric argument`.
        let mut msvc_link_args: Vec<String> = Vec::new();

        if is_msvc {
            cmd.arg(&main_o);
            if let Some(ref init) = init_o {
                cmd.arg(init);
            }
            cmd.arg(format!("/Fe:{}", self.output.display()));
        } else {
            cmd.arg("-o")
                .arg(external_tool_path(&self.output))
                .arg(external_tool_path(&main_o));
            if let Some(ref init) = init_o {
                cmd.arg(external_tool_path(init));
            }
        }

        if object_paths.len() > 100 {
            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
            {
                let rsp_path = Self::write_linker_object_response_file(temp_dir, object_paths)?;
                cmd.arg(format!("@{}", rsp_path.display()));
            }
            #[cfg(not(any(target_os = "linux", target_os = "freebsd")))]
            {
                let archive_path = temp_dir.join("libspl_objects.a");
                let ar_tool = find_archive_tool()?;

                let batches = archive_object_batches(&ar_tool, &archive_path, object_paths)?;
                let mut ar_ok = true;
                for (i, &chunk) in batches.iter().enumerate() {
                    let status = archive_create_command(&ar_tool, &archive_path, chunk, i > 0, false)
                        .status()
                        .map_err(|e| format!("archive batch {i}: {e}"))?;
                    if !status.success() {
                        ar_ok = false;
                        break;
                    }
                }

                if !ar_ok {
                    #[cfg(target_os = "macos")]
                    {
                        let mut sub_archives = Vec::new();
                        for (i, &chunk) in batches.iter().enumerate() {
                            let sub = temp_dir.join(format!("_batch_{}.a", i));
                            let s = std::process::Command::new("libtool")
                                .arg("-static")
                                .arg("-o")
                                .arg(&sub)
                                .args(chunk)
                                .status()
                                .map_err(|e| format!("libtool batch {i}: {e}"))?;
                            if !s.success() {
                                return Err(format!("libtool failed on batch {i}"));
                            }
                            sub_archives.push(sub);
                        }
                        let s = std::process::Command::new("libtool")
                            .arg("-static")
                            .arg("-o")
                            .arg(&archive_path)
                            .args(&sub_archives)
                            .status()
                            .map_err(|e| format!("libtool merge: {e}"))?;
                        if !s.success() {
                            return Err("libtool merge failed".to_string());
                        }
                    }
                    #[cfg(not(target_os = "macos"))]
                    return Err("ar failed to create archive".to_string());
                }
                #[cfg(target_os = "macos")]
                {
                    cmd.arg("-Wl,-force_load").arg(&archive_path);
                    cmd.arg("-Wl,-no_deduplicate");
                }
                #[cfg(target_os = "windows")]
                {
                    // MSVC's `/ALTERNATENAME` (emitted by `generate_init_caller`
                    // for every `__module_init_*` name, to emulate ELF/Mach-O
                    // weak symbols) does not behave as a fallback-if-still-
                    // undefined the way `__attribute__((weak))` does: link.exe
                    // substitutes the alternate at the point the referencing
                    // object (`_init_all.o`) is processed, which happens BEFORE
                    // this archive -- appended after `_init_all.o` in the
                    // deferred `/link` group for clang-cl, or immediately after
                    // it here for plain MSVC -- is even scanned for its real
                    // definitions. The archive member holding the true
                    // `__module_init_<prefix>` then never gets pulled in, the
                    // empty stub silently wins, and module init never runs
                    // (doc/08_tracking/bug/windows_msvc_module_init_alternatename_link_order_2026-08-31.md).
                    //
                    // Force resolution the same way `runtime_retention_symbols`
                    // already does for the runtime archive: `/INCLUDE:<name>`
                    // pulls the archive member with that DEFINED symbol into the
                    // link's root set regardless of ALTERNATENAME's rewrite.
                    // Every name in `init_names` was scanned as a global symbol
                    // out of exactly the object files this archive is built
                    // from, so each one is guaranteed to have a real definition
                    // here -- `/INCLUDE` on a name with no definition anywhere
                    // is a hard unresolved-external link error, which is why
                    // this is safe only because of that provenance.
                    if is_msvc {
                        for name in &init_names {
                            msvc_link_args.push(format!("/INCLUDE:{name}"));
                        }
                        msvc_link_args.push(clang_cl_whole_archive_arg(&archive_path));
                    } else if cross_target.os == simple_common::target::TargetOS::Windows {
                        // Entry/init callers use strong GNU COFF references.
                        // Pull only members needed by those and actual calls;
                        // forcing optional host wrappers imports other platforms.
                        cmd.arg(external_tool_path(&archive_path));
                    } else {
                        // This cfg is the Windows host, not necessarily its
                        // target. Preserve other cross-target retention policy.
                        cmd.arg("-Wl,--whole-archive")
                            .arg(external_tool_path(&archive_path))
                            .arg("-Wl,--no-whole-archive");
                    }
                }
            }
        } else {
            for obj in object_paths {
                cmd.arg(external_tool_path(obj));
            }
        }
        add_extra_link_objects(&mut cmd, &extra_link_objects);
        let observer_roots = self.piped_observer.link_roots(is_msvc);
        if is_msvc { msvc_link_args.extend(observer_roots); }
        else { cmd.args(observer_roots); }

        #[cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos"))]
        if exact_stage4 {
            let (stubs_o, rust_capsule, c_capsule) = stage4_profile.as_ref().expect("validated Stage4 profile");
            let backfill = compiler_backfill.as_ref().expect("validated Stage4 compiler backfill");
            let mut roots =
                Self::runtime_retention_symbols(object_paths, &main_o, init_o.as_ref(), rust_capsule, imports)?;
            roots.extend(Self::runtime_retention_symbols(
                object_paths,
                &main_o,
                init_o.as_ref(),
                c_capsule,
                imports,
            )?);
            roots.sort();
            roots.dedup();
            #[cfg(target_os = "macos")]
            for root in &roots {
                cmd.arg(format!("-Wl,-u,_{root}"));
            }
            #[cfg(not(target_os = "macos"))]
            Self::add_elf_undefined_roots(&mut cmd, &roots);
            cmd.arg(stubs_o);
            #[cfg(target_os = "macos")]
            cmd.arg(backfill).arg(rust_capsule).arg(c_capsule);
            #[cfg(not(target_os = "macos"))]
            cmd.arg("-Wl,--start-group")
                .arg(backfill)
                .arg(rust_capsule)
                .arg(c_capsule)
                .arg("-Wl,--end-group");
        }

        if !exact_stage4 {
            if let Some(backfill) = compiler_backfill.as_ref() {
                cmd.arg(backfill);
            }
        }

        if !exact_stage4 {
            if let Some(sqlite) = bootstrap_tools_sqlite.as_ref() {
                // Before the owner archive: newly introduced rt_string_* roots
                // must participate in ordinary static archive extraction.
                cmd.arg(external_tool_path(&sqlite.object));
            }
            if let Some((runtime_lib, is_native_all)) = selected_runtime.as_ref() {
                if super::config::is_shared_runtime_library(runtime_lib) {
                    // Dynamic runtime lane. The `-lunwind` entry resolves nothing
                    // here (libunwind.so.8 defines 0 `_Unwind_*`; libgcc_s.so.1
                    // defines 18), which is why chasing those symbols was a dead
                    // end. `omit_unwind` above already drops it on this lane shape.
                    //
                    // `-L<dir> -l<stem>` rather than the bare path: the shared
                    // object carries no SONAME, and with a path argument the
                    // linker records that PATH verbatim as DT_NEEDED, which
                    // bakes a build directory into the produced compiler.
                    // Passing it via -l records the plain file name instead,
                    // which is what RUNPATH is then able to resolve.
                    let dir = runtime_lib
                        .parent()
                        .ok_or_else(|| format!("shared runtime `{}` has no parent dir", runtime_lib.display()))?;
                    let stem = runtime_lib
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .and_then(|s| s.strip_prefix("lib"))
                        .ok_or_else(|| {
                            format!("shared runtime `{}` is not a lib<name>.so", runtime_lib.display())
                        })?;
                    cmd.arg(format!("-L{}", dir.display()));
                    // --no-as-needed keeps the DT_NEEDED entry even for a link
                    // where --gc-sections later drops the referencing section;
                    // the runtime is loaded for its initializers too, not only
                    // for symbols the linker can see being used.
                    if is_elf_target {
                        cmd.arg("-Wl,--no-as-needed");
                    }
                    cmd.arg(format!("-l{stem}"));
                    if is_elf_target {
                        cmd.arg("-Wl,--as-needed");
                    }
                    // RUNPATH, not LD_LIBRARY_PATH: a binary that only runs
                    // with the right env var set is a trap the bootstrap would
                    // fall into. `$ORIGIN` only -- deliberately NOT the build
                    // directory. An absolute rpath would let a failed
                    // copy-beside still look like it worked, and would bake a
                    // build path into a shipped compiler. The copy below is the
                    // single mechanism, and it is fail-closed.
                    if is_elf_target {
                        cmd.arg("-Wl,-rpath,$ORIGIN");
                        cmd.arg("-Wl,-rpath,$ORIGIN/../lib");
                    }
                    #[cfg(target_os = "macos")]
                    cmd.arg("-Wl,-rpath,@loader_path");

                    // Core-C supplement, appended AFTER the shared runtime --
                    // PROJECTED so it contributes only the C-only gap and never
                    // a second definition of a symbol the shared runtime owns.
                    //
                    // The shared runtime is the Rust runtime crate built as a
                    // cdylib; it is not a superset of the static
                    // `libsimple_runtime.a`. Measured on this host: the archive
                    // defines 2,043 `rt_*`, the `.so` exports 1,646, and the
                    // 397-symbol difference splits into 165 that are present in
                    // the `.so` but not exported and 232 that are absent from it
                    // entirely (audio/GPU providers feature-gated out of the
                    // cdylib). Of the symbols the Stage4 object closure actually
                    // demands, 122 fall in that gap, and 121 of them are the
                    // C-only entry points -- `rt_iocp_*`, `rt_kqueue_*`,
                    // `rt_event_ports_*`, `rt_alloc`, `rt_mmap_raw` and friends
                    // -- which live in `runtime_native.c` and the
                    // `platform/*.h` bodies it includes, i.e. exactly the
                    // archive this lane is replacing as the PRIMARY runtime.
                    //
                    // So the composition is additive, not a swap: the `.so`
                    // supplies the 1,646 Rust-side symbols the core-C archive
                    // never had (the cause of the 167 unresolved symbols), and
                    // the archive still supplies the C-only remainder. But the
                    // remainder is ALL the archive may contribute. Pulled whole,
                    // its members also define ~509 names the `.so` exports, and
                    // a static definition never COLLIDES with a shared-object
                    // one -- the executable's copy simply wins for the whole
                    // process, including calls made from inside the Rust
                    // runtime. That is the measured ABI seam of
                    // doc/08_tracking/bug/dynamic_runtime_lane_dual_rt_definitions_2026-09-06.md,
                    // and link precedence can never catch it, so the supplement
                    // is projected instead: retain STRONG only the single-
                    // defined archive globals the `.so` does not export (the
                    // C-only gap above), and weaken every `.so`-owned closure
                    // passenger to an owner-overridable fallback -- the same
                    // discipline `build_stage4_rust_runtime_projection_archive`
                    // applies to the Rust runtime archive, in the opposite
                    // direction. The projection refuses to link on an unreadable
                    // owner export set or a multi-defined root, so the single
                    // owner is enforced mechanically rather than by ordering.
                    let core_c = build_core_c_runtime_supplement_library(&temp_dir.join("dynamic_runtime_core_c_supplement"))
                        .ok_or_else(|| {
                            "failed to build the core-C supplement for the dynamic-runtime lane".to_string()
                        })?;
                    // read_shared_runtime_export_set FAILS CLOSED (Err when the
                    // image cannot be parsed), and an empty export set would
                    // make the projection retain the WHOLE archive, silently
                    // restoring the seam. Refuse, the same discipline the
                    // native_all + core-c-bootstrap layering applies below.
                    let exported = Self::read_shared_runtime_export_set(runtime_lib)?;
                    if exported.is_empty() {
                        return Err(format!(
                            "dynamic-runtime: {} exports no symbols -- refusing to link with an unknown runtime owner",
                            runtime_lib.display()
                        ));
                    }
                    let core_c = super::tools::project_dynamic_runtime_core_c_supplement(
                        &core_c,
                        &exported,
                        &temp_dir.join("dynamic_runtime_core_c_projected"),
                    )?;
                    cmd.arg(core_c);
                } else if *is_native_all {
                    #[cfg(target_os = "macos")]
                    {
                        cmd.arg("-Wl,-force_load").arg(runtime_lib);
                    }
                    #[cfg(target_os = "windows")]
                    {
                        // Windows used to whole-archive this unconditionally,
                        // which is why the link failed with LNK2005 on
                        // __IMPORT_DESCRIPTOR_kernel32: the archive bundles
                        // rustc-synthesized raw-dylib import libraries (measured:
                        // 4,606 members, 582 named kernel32.dll, the descriptor
                        // defined 4x) and whole-archive forces every one in.
                        // Lazy resolution pulls exactly one.
                        //
                        // Linux has never done this -- it uses retention roots
                        // and gates whole-archive behind
                        // SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE. This mirrors that,
                        // including the escape hatch, so the two platforms now
                        // agree.
                        if std::env::var("SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE").as_deref() == Ok("1") {
                            if is_msvc {
                                msvc_link_args.push(clang_cl_whole_archive_arg(runtime_lib));
                            } else {
                                cmd.arg("-Wl,--whole-archive");
                                cmd.arg(external_tool_path(runtime_lib));
                                cmd.arg("-Wl,--no-whole-archive");
                            }
                        } else {
                            let mut roots = Self::runtime_retention_symbols(
                                object_paths,
                                &main_o,
                                init_o.as_ref(),
                                runtime_lib,
                                imports,
                            )?;
                            // read_defined_symbol_set FAILS OPEN: it returns an
                            // empty set when `nm` cannot be run, which would
                            // silently yield zero roots and drop the whole
                            // archive. On this host llvm-nm dies rc=127 under
                            // DLL shadowing, so that is a live hazard, not a
                            // theoretical one. Refuse rather than emit a binary
                            // missing its runtime.
                            if roots.is_empty() {
                                return Err(format!(
                                    "no runtime retention roots resolved from {} -- refusing to link                                      without whole-archive, since that would drop the runtime silently.                                      Check that nm is runnable (SIMPLE_TRACE_RUNTIME_ROOTS=1 to trace),                                      or set SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE=1 to restore the old behaviour.",
                                    runtime_lib.display()
                                ));
                            }
                            // core-c-bootstrap layering: native_all first, the
                            // core-C supplement second, `--allow-multiple-definition`
                            // (below). "First definition wins" is decided by
                            // member EXTRACTION order, not archive order: a
                            // shared rt_* symbol first needed after
                            // runtime_native.obj is pulled (for a C-only
                            // rt_iocp_*/rt_process_* root) resolves to the C
                            // copy, whose rt_core_as_array/as_string registry
                            // rejects every Rust-owned handle. Measured
                            // 2026-11-12: the Windows Stage 2 compiler printed
                            // "rejected invalid array handle before dereference"
                            // at startup and spun to the sanity timeout; 774 of
                            // its referenced rt_* symbols were defined by both
                            // archives, 26 of them array-registry readers.
                            // Root every symbol BOTH archives define so the
                            // native_all members are extracted before the
                            // supplement is scanned -- the same discipline the
                            // Linux capsule branch applies ("force the actual
                            // native-all member before weak fallback definitions
                            // arrive in the supplement").
                            if runtime_bundle_requests_core_c_bootstrap(&self.config.runtime_bundle) {
                                let supplement = build_core_c_runtime_supplement_library(
                                    &temp_dir.join("core_c_bootstrap_supplement"),
                                )
                                .ok_or_else(|| "failed to build the core-c-bootstrap runtime supplement".to_string())?;
                                let owned = Self::read_defined_symbol_set(runtime_lib)?;
                                let supplied = Self::read_defined_symbol_set(&supplement)?;
                                if owned.is_empty() || supplied.is_empty() {
                                    return Err(format!(
                                        "core-c-bootstrap: could not read the defined symbol set of {} / {} -- refusing to link with an unknown runtime owner",
                                        runtime_lib.display(),
                                        supplement.display()
                                    ));
                                }
                                let mut shared: Vec<String> = supplied
                                    .iter()
                                    .filter(|symbol| owned.contains(*symbol) && !roots.contains(*symbol))
                                    .cloned()
                                    .collect();
                                shared.sort();
                                // `-u`/`/include` roots are NOT enough on COFF: lld
                                // handles them after the input-file resolution
                                // loop, so by then runtime_native.obj (fetched for
                                // a C-only reference) has already supplied the
                                // first definition of every shared symbol it
                                // carries. Measured 2026-11-12 on the rooted Stage 2
                                // link: 181 shared symbols still resolved into the
                                // supplement, rt_utf8_validate among them. Plain
                                // OBJECTS are defined the moment they are read, so
                                // extract the native_all members that define a
                                // shared symbol and list them ahead of both archives.
                                let shared_set: HashSet<&String> = shared.iter().collect();
                                // `nm -A` echoes the archive argument verbatim as
                                // "<archive-arg>:<member>: ..."; the prefix must be
                                // the exact string passed to nm so member names
                                // that themselves carry ':' (Windows drive letters
                                // baked into vendored CI objects, e.g.
                                // "C:\a\rust\rust\build\...") survive the parse.
                                let nm_archive_arg = external_tool_path(runtime_lib);
                                let nm_archive_prefix = format!("{}:", nm_archive_arg.display());
                                let listing = nm_command()?
                                    .arg("-A")
                                    .arg("-g")
                                    .arg("-p")
                                    .arg("--defined-only")
                                    .arg(&nm_archive_arg)
                                    .output()
                                    .map_err(|e| format!("nm -A {}: {e}", runtime_lib.display()))?;
                                if !listing.status.success() {
                                    return Err(format!("nm -A {} failed", runtime_lib.display()));
                                }
                                let mut members: Vec<String> = Vec::new();
                                for line in String::from_utf8_lossy(&listing.stdout).lines() {
                                    let parts: Vec<&str> = line.split_whitespace().collect();
                                    if parts.len() < 3 {
                                        continue;
                                    }
                                    let name = parts[parts.len() - 1].to_string();
                                    if !shared_set.contains(&name) {
                                        continue;
                                    }
                                    // Strip the KNOWN "<archive-arg>:" prefix; the
                                    // old last-colon split truncated members
                                    // containing a drive letter ("C:\a\...").
                                    let member = parts[0]
                                        .strip_prefix(nm_archive_prefix.as_str())
                                        .map(|rest| rest.trim_end_matches(':'))
                                        .unwrap_or_else(|| {
                                            parts[0].trim_end_matches(':').rsplit(':').next().unwrap_or("")
                                        });
                                    if !member.is_empty() && !members.iter().any(|m| m == member) {
                                        members.push(member.to_string());
                                    }
                                }
                                if members.is_empty() {
                                    return Err(format!(
                                        "core-c-bootstrap: no native_all member defines any of the {} shared rt_* symbols ({})",
                                        shared.len(),
                                        runtime_lib.display()
                                    ));
                                }
                                let extract_dir = temp_dir.join("native_all_owner_members");
                                std::fs::create_dir_all(&extract_dir)
                                    .map_err(|e| format!("create {}: {e}", extract_dir.display()))?;
                                let archive_abs = if runtime_lib.is_absolute() {
                                    runtime_lib.to_path_buf()
                                } else {
                                    std::env::current_dir().map_err(|e| e.to_string())?.join(runtime_lib)
                                };
                                let ar = super::tools::find_archive_tool()?;
                                let status = std::process::Command::new(&ar)
                                    .current_dir(&extract_dir)
                                    .arg("x")
                                    .arg(external_tool_path(&archive_abs))
                                    .args(&members)
                                    .status()
                                    .map_err(|e| format!("{ar} x: {e}"))?;
                                if !status.success() {
                                    return Err(format!("{ar} x {} failed extracting {} owner member(s)", archive_abs.display(), members.len()));
                                }
                                // Hundreds of owner members on deep worktrees
                                // bust two Windows limits at once: each
                                // verbatim path can exceed MAX_PATH, and the
                                // joined command line exceeds CreateProcess's
                                // 32 KiB (os error 206 observed 2026-11-12).
                                // Stuff the verbatim spellings into a clang
                                // response file: clang-cl/lld-link lift
                                // MAX_PATH for "\\?\" paths, the @file keeps
                                // the args off the command line, and @file
                                // expands inline so link ORDER is unchanged.
                                // clang-cl's response-file tokenizer does NOT
                                // split tokens on newlines: an interior '\n'
                                // is attached to the token (measured
                                // 2026-11-13 with clang-cl 23.1.1:
                                // newline-separated `/WHOLEARCHIVE:...`
                                // lines die with "no such file or
                                // directory: '/WHOLEARCHIVE:...'", while the
                                // identical space-separated single line
                                // links fine). Space-join the whole rsp.
                                let mut owner_rsp_body = String::new();
                                for (index, member) in members.iter().enumerate() {
                                    let obj = extract_dir.join(member);
                                    // llvm-ar cannot materialize a member whose
                                    // baked-in name is not a relative path (the
                                    // CI-built compiler_builtins "C:\a\rust\..."
                                    // objects): it sanitizes to the basename.
                                    let obj = if obj.is_file() {
                                        obj
                                    } else {
                                        let base = member.rsplit(['/', '\\']).next().unwrap_or(member);
                                        let alt = extract_dir.join(base);
                                        if alt.is_file() { alt } else { obj }
                                    };
                                    if !obj.is_file() {
                                        return Err(format!("owner member {} was not extracted from {}", member, archive_abs.display()));
                                    }
                                    // Flat hard link under a short plain name.
                                    // Verbatim `\\?\` spellings and deep member
                                    // relpaths both break inside a clang
                                    // response file: clang re-escapes verbatim
                                    // paths when forwarding to lld (measured
                                    // 2026-11-13), and plain member relpaths
                                    // can exceed MAX_PATH on deep worktrees.
                                    // owner_NNNN.o under extract_dir is short
                                    // and plain; hard-linking stays on volume.
                                    let flat = extract_dir.join(format!("owner_{index:04}.o"));
                                    std::fs::hard_link(&obj, &flat).map_err(|e| {
                                        format!("hard link {} -> {}: {e}", obj.display(), flat.display())
                                    })?;
                                    owner_rsp_body.push_str(&quote_cl_response_arg(
                                        &external_tool_path(&flat).display().to_string(),
                                    ));
                                    owner_rsp_body.push(' ');
                                }
                                owner_rsp_body.push('\n');
                                let owners_rsp = temp_dir.join("native_all_owner_members.rsp");
                                std::fs::write(&owners_rsp, owner_rsp_body)
                                    .map_err(|e| format!("write {}: {e}", owners_rsp.display()))?;
                                cmd.arg(format!("@{}", external_tool_path(&owners_rsp).display()));
                                roots.extend(shared);
                            }
                            // x64 `extern "C"` names are undecorated -- measured
                            // with nm on the real archive (`T rt_api_surface_extract`,
                            // `I __IMPORT_DESCRIPTOR_kernel32`, both bare).
                            // Hundreds of roots exceed CreateProcess's 32 KiB
                            // command line; clang expands `@file`.
                            if is_msvc {
                                for root in &roots {
                                    msvc_link_args.push(format!("/INCLUDE:{root}"));
                                }
                            } else {
                                let rsp_path = temp_dir.join("native_all_roots.rsp");
                                let body: String = roots.iter().map(|root| format!("-Wl,-u,{root}\n")).collect();
                                std::fs::write(&rsp_path, body)
                                    .map_err(|e| format!("write {}: {e}", rsp_path.display()))?;
                                cmd.arg(format!("@{}", rsp_path.display()));
                            }
                            cmd.arg(external_tool_path(runtime_lib));
                        }
                    }
                    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                    {
                        if std::env::var("SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE").as_deref() == Ok("1") {
                            cmd.arg("-Wl,--whole-archive");
                            cmd.arg(runtime_lib);
                            cmd.arg("-Wl,--no-whole-archive");
                        } else {
                            let mut roots = Self::runtime_retention_symbols(
                                object_paths,
                                &main_o,
                                init_o.as_ref(),
                                runtime_lib,
                                imports,
                            )?;
                            if bootstrap_mutex_runtime.is_some() {
                                // Pull Rust-owned providers before the
                                // projected core-C supplement: fd-stat is
                                // private there, and SOSIX path checks must
                                // use the Rust `[u8]` array representation.
                                let owned = Self::read_defined_symbol_set(runtime_lib)?;
                                // Force the actual native-all member before weak
                                // fallback definitions arrive in the supplement.
                                // Without these roots, weak copies can satisfy
                                // references and prevent authoritative extraction.
                                // Root every native-all-owned symbol the capsule
                                // retains, not only the requested ones: the
                                // C-only exports pull members that also carry
                                // weakened rt_string_*/rt_array_* copies.
                                let capsule = bootstrap_mutex_runtime.as_ref().expect("checked above");
                                let mut retained: Vec<String> = Self::read_defined_symbol_set(capsule)?
                                    .into_iter()
                                    .filter(|symbol| owned.contains(symbol))
                                    .collect();
                                retained.sort();
                                roots.extend(retained);
                                for symbol in [
                                    "rt_fd_stat_snapshot_v1",
                                    "rt_array_bytes_validate",
                                    "rt_array_bytes_copy_checked",
                                ] {
                                    if !owned.contains(symbol) {
                                        return Err(format!(
                                            "bootstrap native-all runtime lacks array owner `{symbol}`"
                                        ));
                                    }
                                    roots.push(symbol.to_string());
                                }
                            }
                            // Exact roots, not --whole-archive: forcing every
                            // native-all member in also takes LLVM's
                            // registration constructors (see the
                            // SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE case above).
                            if is_elf_target && Self::objects_reference_smf_host_table(object_paths)? {
                                roots.extend(Self::weakly_referenced_archive_definitions(runtime_lib)?);
                            }
                            Self::add_elf_undefined_roots(&mut cmd, &roots);
                            cmd.arg(runtime_lib);
                        }
                    }
                    if std::env::var("SIMPLE_BOOTSTRAP_STAGE4").as_deref() == Ok("1") {
                        let core_c_runtime = build_stage4_c_runtime_library(&temp_dir.join("stage4_core_c_runtime"))
                            .ok_or_else(|| "failed to build Stage 4 core-C runtime supplement".to_string())?;
                        cmd.arg(external_tool_path(core_c_runtime));
                    } else if cfg!(target_os = "windows")
                        && runtime_bundle_requests_core_c_bootstrap(&self.config.runtime_bundle)
                    {
                        // WINDOWS ONLY. Without this guard the branch ran on
                        // Linux, macOS and FreeBSD too, because the sanctioned
                        // bootstrap invokes Stage 2/3 with exactly
                        // `--entry bootstrap_main.spl --runtime-bundle
                        // core-c-bootstrap` on every platform. Three regressions
                        // followed, none of them theoretical:
                        //   * macOS: the else-arm emits
                        //     `-Wl,--allow-multiple-definition`, which Apple ld
                        //     does not have (native_all/src/lib.rs:1550 says so
                        //     outright) -- a hard link failure.
                        //   * Linux/FreeBSD: that flag disables duplicate-symbol
                        //     detection for the WHOLE link, permanently masking
                        //     the ~475-symbol collision class instead of
                        //     surfacing it.
                        //   * any platform: build_core_c_runtime_supplement_library
                        //     returning None now aborts a previously-working
                        //     build.
                        // The Windows lane needs this supplement because
                        // native_all there lacks the C-only rt_* entry points;
                        // Unix does not have that gap and must keep its
                        // existing link semantics untouched.
                        // Stage 2 asks for --runtime-bundle core-c-bootstrap, but
                        // the bootstrap_main entry short-circuits lane selection
                        // (config.rs:357) and pins the runtime to native_all,
                        // which does NOT define the C-only entry points.
                        // Measured on simple_native_all.lib (354 MB):
                        //   rt_io_udp_bind        1
                        //   rt_iocp_create        0
                        //   rt_event_ports_create 0
                        //   rt_cpu_count          0
                        // leaving 103 distinct rt_* undefined at the Stage 2 link.
                        //
                        // Those live in runtime_native.c, which the core-C
                        // archive compiles and nothing else in this build does.
                        // Supply it as an ADDITIONAL archive, exactly like the
                        // Stage 4 supplement above, rather than replacing
                        // native_all -- bootstrap_main needs rt_native_build
                        // from native_all, so swapping would just trade one
                        // undefined set for another.
                        //
                        // Safe against duplicate definitions BECAUSE the branch
                        // above no longer whole-archives: with lazy resolution a
                        // member is pulled only to satisfy a still-undefined
                        // symbol, so the ~560 symbols defined in both archives
                        // resolve from native_all (listed first) and the core-C
                        // copies are never pulled. This is also why
                        // 8ca87866c6's "just add runtime_native.c to the Rust
                        // build" attempt failed with 475 collisions: compiling
                        // it INTO the crate gives the linker no such choice.
                        let core_c_runtime =
                            build_core_c_runtime_supplement_library(&temp_dir.join("core_c_bootstrap_supplement"))
                                .ok_or_else(|| "failed to build the core-c-bootstrap runtime supplement".to_string())?;
                        cmd.arg(external_tool_path(core_c_runtime));
                        // TODO: [driver][P2] Establish which runtime actually wins a hosted link: native_all and the core-C supplement both define the ~514 overlapping rt_* symbols counted below and archive order alone decides, but no nm dump over a produced link artifact has ever been inspected -- that dump is the missing evidence, and until it exists the precedence claimed here is asserted, not measured
                        // Archive members resolve at OBJECT granularity, not
                        // symbol granularity: pulling runtime_native.obj to
                        // satisfy rt_iocp_create also drags in every other
                        // symbol it defines, ~514 of which native_all defines
                        // too (measured -- the same class 8ca87866c6 recorded
                        // as 475 collisions). Lazy resolution alone therefore
                        // does NOT avoid the duplicates.
                        //
                        // /FORCE:MULTIPLE takes the first definition, so
                        // native_all (listed first) wins for every shared
                        // symbol and the core-C copies are ignored -- exactly
                        // the precedence the two-archive layering intends.
                        //
                        // Deliberately NOT /FORCE:MULTIPLE,UNRESOLVED: the
                        // UNRESOLVED half would launder genuinely missing
                        // symbols into NULL calls at runtime, which is the
                        // repo's known rt_unwrap_or_trap SEGV class. Undefined
                        // symbols must still fail the link, and they do --
                        // LNK1120 still fires.
                        if is_msvc {
                            msvc_link_args.push("/FORCE:MULTIPLE".to_string());
                        } else {
                            cmd.arg("-Wl,--allow-multiple-definition");
                        }
                    }
                } else {
                    #[cfg(target_os = "macos")]
                    {
                        cmd.arg("-Wl,-force_load").arg(runtime_lib);
                    }
                    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                    {
                        let roots = Self::runtime_retention_symbols(
                            object_paths,
                            &main_o,
                            init_o.as_ref(),
                            runtime_lib,
                            imports,
                        )?;
                        Self::add_elf_undefined_roots(&mut cmd, &roots);
                        // The loader's name table refers to the runtime weakly,
                        // so lazy extraction would leave listed names without an
                        // address. --gc-sections still drops what nothing keeps.
                        if is_elf_target && Self::objects_reference_smf_host_table(object_paths)? {
                            cmd.arg("-Wl,--whole-archive");
                            cmd.arg(runtime_lib);
                            cmd.arg("-Wl,--no-whole-archive");
                        } else {
                            cmd.arg(runtime_lib);
                        }
                    }
                    #[cfg(all(not(target_os = "macos"), not(target_os = "linux"), not(target_os = "freebsd")))]
                    cmd.arg(external_tool_path(runtime_lib));
                }
            }
            if let Some(hosted_runtime) = host_gpu_hosted_runtime.as_ref() {
                cmd.arg(external_tool_path(hosted_runtime));
                // The rlib's std/core/alloc and allocator-shim references must
                // resolve from the matching std (never from stubs) on Windows,
                // where its `win32` module is compiled in.
                if cfg!(target_os = "windows") || bootstrap_tools_authority.is_some() {
                    cmd.arg(external_tool_path(
                        super::tools::build_rust_std_shim_for_rlib(hosted_runtime, temp_dir)?,
                    ));
                }
            }
            if let Some(core_runtime) = host_gpu_core_runtime.as_ref() {
                cmd.arg(external_tool_path(core_runtime));
            }
            if let Some(mutex_runtime) = bootstrap_mutex_runtime.as_ref() {
                cmd.arg(external_tool_path(mutex_runtime));
            }
        }

        #[cfg(any(target_os = "linux", target_os = "freebsd"))]
        if !is_clang_cl && !is_msvc {
            cmd.arg("-Wl,--gc-sections");
        }
        let link_config = {
            if cross_target.os == TargetOS::Windows && !is_clang_cl && !is_msvc {
                simple_common::platform::link_config::PlatformLinkConfig::windows_mingw()
            } else {
                simple_common::platform::link_config::PlatformLinkConfig::for_target(&cross_target)
            }
        };
        if let Some(sqlite) = bootstrap_tools_sqlite.as_ref() {
            if let Some(library) = sqlite.library.as_ref() {
                cmd.arg(external_tool_path(library));
            } else if !link_config.libraries.contains(&"sqlite3") {
                cmd.arg(if is_msvc { "sqlite3.lib" } else { "-lsqlite3" });
            }
        }
        let mut added_search_paths: Vec<PathBuf> = Vec::new();
        if cross_target.os == TargetOS::MacOS && cfg!(target_os = "macos") {
            let macos_homebrew_libs = Self::macos_homebrew_library_search_paths(
                std::env::var_os("HOMEBREW_PREFIX").as_deref(),
                std::env::var_os("LLVM_SYS_231_PREFIX").as_deref(),
                std::env::var_os("SIMPLE_LLVM_ROOT").as_deref(),
                std::env::var_os("SIMPLE_LLVM_PATH").as_deref(),
                std::env::var_os("PATH").as_deref(),
            );
            for path in macos_homebrew_libs {
                if !added_search_paths.contains(&path) {
                    cmd.arg(format!("-L{}", path.display()));
                    added_search_paths.push(path);
                }
            }
        }
        for path in &link_config.library_search_paths {
            let path_buf = PathBuf::from(path);
            if cross_target.os == TargetOS::MacOS && (!cfg!(target_os = "macos") || !path_buf.is_dir()) {
                continue;
            }
            if !added_search_paths.contains(&path_buf) {
                cmd.arg(format!("-L{}", path));
                added_search_paths.push(path_buf);
            }
        }
        // Extra search paths for cross links whose target sysroot lacks the
        // platform libraries (e.g. riscv64 sqlite3/z/zstd/tinfo fetched
        // rootless into a local deb root). The platform config above is
        // hardcoded and the cross gcc driver ignores LIBRARY_PATH, so this
        // explicit knob is the only rootless injection point.
        if let Some(extra_paths) = std::env::var_os("SIMPLE_LINK_LIBRARY_PATHS") {
            for path in std::env::split_paths(&extra_paths) {
                cmd.arg(format!("-L{}", path.display()));
            }
        }
        let omit_unwind = is_linux_target
            && selected_runtime
                .as_ref()
                .is_some_and(|(_, is_native_all)| !is_native_all)
            && self.runtime_bundle_prefers_core_lane();
        let require_openssl = is_linux_target && Self::entry_objects_require_openssl(object_paths)?;
        // On macOS, libzstd is only referenced by `libsimple_native_all.a`
        // (LLVM compression) and does not ship in the Apple SDK. Core-C
        // bootstrap links (`!has_native_all`) never reference ZSTD_* unless an
        // entry object or extra link object explicitly calls it, so omitting
        // `-lzstd` keeps Stage 2 independent of Homebrew zstd and avoids
        // unused Homebrew dylib loads.
        let omit_zstd = cross_target.os == TargetOS::MacOS
            && !has_native_all
            && !Self::entry_objects_require_zstd(object_paths)?
            && !Self::entry_objects_require_zstd(&extra_link_objects)?;
        // host-gpu-native-all never puts the external libsqlite3 on the line
        // (CLAUDE.md "No external SQLite") unless the entry itself asks for it.
        // A plain native-all link drops it too when no object or archive on
        // the line leaves a `sqlite3_*` symbol undefined: `-lsqlite3` is
        // resolved by the driver even under --as-needed, so an unused flag
        // fails the link on a host without the library (bootstrap Stage 2,
        // Linux aarch64).
        let omit_sqlite = is_linux_target
            && !Self::entry_objects_require_sqlite(object_paths)?
            && (host_gpu_native_all_lane
                || selected_runtime
                    .as_ref()
                    .is_some_and(|(_, is_native_all)| !is_native_all)
                || (has_native_all && {
                    let inputs: Vec<PathBuf> = cmd
                        .get_args()
                        .map(PathBuf::from)
                        .filter(|arg| {
                            matches!(arg.extension().and_then(OsStr::to_str), Some("a" | "o" | "rlib")) && arg.is_file()
                        })
                        .collect();
                    !Self::link_inputs_reference_external_sqlite(&inputs)
                }));
        if is_msvc {
            for lib in &link_config.libraries {
                if Self::should_omit_platform_library(lib, omit_unwind, omit_sqlite, omit_zstd) {
                    continue;
                }
                cmd.arg(format!("{}.lib", lib));
            }
        } else {
            if is_linux_target {
                cmd.arg("-Wl,--as-needed");
            }
            for lib in &link_config.libraries {
                if Self::should_omit_platform_library(lib, omit_unwind, omit_sqlite, omit_zstd) {
                    continue;
                }
                cmd.arg(format!("-l{}", lib));
            }
            #[cfg(target_os = "macos")]
            if exact_stage4 {
                cmd.arg("-lsqlite3");
            }
            if require_openssl {
                cmd.arg("-lssl").arg("-lcrypto");
            }
            if has_native_all {
                cmd.args(terminfo_link_args(cross_target));
            }
            if is_linux_target {
                cmd.arg("-Wl,--no-as-needed");
            }
        }
        #[cfg(target_os = "windows")]
        if is_msvc {
            // __builtin_cpu_init/__builtin_cpu_supports (runtime_simd_dispatch.c)
            // lower to references to __cpu_model/__cpu_indicator_init, owned by
            // the compiler runtime -- never fabricated as stubs (see
            // is_compiler_rt_builtin_symbol). The GNU/mingw lane gets these for
            // free because g++/gcc always link libgcc; the MSVC lane does not
            // link compiler-rt by default, so they were genuinely unresolved
            // (LNK2019) the moment stub fabrication for them was correctly
            // removed. Link clang's own builtins archive explicitly.
            if let Some(builtins) = find_msvc_compiler_rt_builtins(&cc, cross_target.arch.name()) {
                cmd.arg(&builtins);
            }
            // On Windows the seed's inkwell is `llvm23-1-force-dynamic`
            // (compiler/Cargo.toml), so `simple_native_all.lib` -- a Rust
            // staticlib -- carries unresolved LLVM* references and no LLVM
            // objects. Name the import library from the same prefix llvm-sys
            // built against; without it the Stage 2 link fails with undefined
            // LLVMBuildLoad2/LLVMAddGlobal/....
            if has_native_all {
                if let Some(prefix) = std::env::var_os("LLVM_SYS_231_PREFIX") {
                    let llvm_c = PathBuf::from(prefix).join("lib").join("LLVM-C.lib");
                    if llvm_c.is_file() {
                        cmd.arg(&llvm_c);
                    }
                }
            }
        }
        // MinGW (gnu) lane: same dynamic LLVM-C dependency, satisfied by the
        // MinGW-ABI import lib of MSYS2 CLANG64's libLLVM-23.dll, which
        // platform-detect.shs exports as LLVM_SYS_231_PREFIX on that lane.
        #[cfg(target_os = "windows")]
        let gnu_llvm_import_lib = std::env::var_os("LLVM_SYS_231_PREFIX")
            .map(|prefix| PathBuf::from(prefix).join("lib").join("libLLVM-23.dll.a"))
            .filter(|lib| !is_msvc && has_native_all && lib.is_file());
        #[cfg(target_os = "windows")]
        if let Some(import_lib) = gnu_llvm_import_lib.as_ref() {
            cmd.arg(import_lib);
        }
        #[cfg(target_os = "macos")]
        if macos_runtime_host_support_required(selected_runtime.is_some(), host_gpu_lane, exact_stage4) {
            add_macos_runtime_host_support(&mut cmd);
        }

        #[cfg(not(target_os = "windows"))]
        {
            if !exact_stage4 {
                let mut provider_paths = Vec::new();
                if let Some(backfill) = compiler_backfill.as_ref() {
                    provider_paths.push(backfill.as_path());
                }
                if let Some((runtime, _)) = selected_runtime.as_ref() {
                    provider_paths.push(runtime.as_path());
                }
                if let Some(hosted_runtime) = host_gpu_hosted_runtime.as_ref() {
                    provider_paths.push(hosted_runtime.as_path());
                }
                if let Some(core_runtime) = host_gpu_core_runtime.as_ref() {
                    provider_paths.push(core_runtime.as_path());
                }
                // Cycle-170: the bootstrap mutex core-C capsule carries fresh
                // C-runtime exports (the rt_secure_temp_dir split pair) that
                // are absent from the authority archives. Without this scan
                // the stub generator never sees them in `defined`, fabricates
                // weak return-3 stubs, and the real definitions never bind
                // (measured: set_parent returned 3 with the argument
                // crossing intact).
                if let Some(mutex_runtime) = bootstrap_mutex_runtime.as_ref() {
                    provider_paths.push(mutex_runtime.as_path());
                }
                provider_paths.extend(extra_link_objects.iter().map(PathBuf::as_path));
                // Provider ownership follows the output target, not the build
                // host. A Linux -> Windows link must scan the same MinGW
                // import archives as a native Windows link before generating
                // bootstrap shims (in particular the ToolHelp process APIs).
                let system_libs = if cross_target.os == TargetOS::Windows && !is_msvc && !is_clang_cl {
                    gnu_link_line_libraries(
                        &cmd,
                        &cc,
                        windows_gnu_target_flag(cross_target, &cc),
                    )
                } else {
                    Vec::new()
                };
                let stubs_o = super::stubs::generate_stub_object_with_policy(
                    temp_dir, object_paths, &main_o, &provider_paths, imports, &system_libs, self.piped_observer.is_rust())?;
                cmd.arg(&stubs_o);
                #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                if let Some((runtime_lib, _)) = selected_runtime.as_ref() {
                    // ponytail: ELF archives resolve left-to-right; stubs may reference runtime helpers.
                    //
                    // A shared object is deliberately NOT repeated here. Unlike
                    // an archive it is not consumed left-to-right -- every
                    // DT_NEEDED library is searched for every remaining
                    // undefined symbol -- so the earlier `-L`/`-l` already
                    // covers the stub object. Appending the bare path would
                    // additionally record that PATH as a second DT_NEEDED entry
                    // (the runtime carries no SONAME), baking a build directory
                    // into the produced compiler.
                    if !super::config::is_shared_runtime_library(runtime_lib) {
                        cmd.arg(runtime_lib);
                    }
                }
            }
        }
        #[cfg(target_os = "windows")]
        if !is_msvc && !is_clang_cl {
            let mut provider_paths = Vec::new();
            if let Some(backfill) = compiler_backfill.as_ref() {
                provider_paths.push(backfill.as_path());
            }
            if let Some((runtime, _)) = selected_runtime.as_ref() {
                provider_paths.push(runtime.as_path());
            }
            provider_paths.extend(extra_link_objects.iter().map(PathBuf::as_path));
            // LLVM-C comes from the import lib; never fabricate trap stubs for it.
            provider_paths.extend(gnu_llvm_import_lib.as_deref());
            // System libraries named by `-l` (plus the driver's implicit
            // mingw/unwind libs) are real providers: never trap-stub their
            // imports (WriteFile, sockets, _Unwind_*).
            let system_libs = gnu_link_line_libraries(
                &cmd,
                &cc,
                windows_gnu_target_flag(cross_target, &cc),
            );
            let stubs_o = super::stubs::generate_stub_object_with_policy(
                temp_dir,
                object_paths,
                &main_o,
                &provider_paths,
                &imports,
                &system_libs,
                self.piped_observer.is_rust(),
            )?;
            cmd.arg(external_tool_path(&stubs_o));
        }
        let strict_no_stub_fallback = self.piped_observer.is_rust()
            || std::env::var("SIMPLE_NO_STUB_FALLBACK").as_deref() == Ok("1");
        if !strict_no_stub_fallback {
            for flag in &link_config.unresolved_symbol_flags {
                cmd.arg(flag);
            }
        }
        #[cfg(target_os = "windows")]
        if is_msvc && !strict_no_stub_fallback {
            // Into the accumulator, NOT its own `/link`: `/link` consumes the
            // rest of the command line, so a second group is handed to the
            // linker as an option, answered with `LNK4044: unrecognized option
            // '/link'`, and DISCARDED together with everything after it -- here
            // that would silently drop the trailing group's whole-archive
            // arguments and `/OPT:REF,ICF`. Measured; see
            // clang_cl_whole_archive_arg.
            //
            // Only reachable when stub fallback is permitted; the bootstrap
            // sets SIMPLE_NO_STUB_FALLBACK=1, which is why the two-group bug
            // has been latent rather than fatal.
            //
            // REMOVED 2026-09-06 (patch item 3 of
            // doc/08_tracking/bug/windows_whole_archive_duplicate_import_descriptors_2026-08-30.md):
            // the bare `/WHOLEARCHIVE` had no `:lib` argument, so it
            // whole-archived EVERY input archive, which is what multiplies
            // duplicate import descriptors such as __IMPORT_DESCRIPTOR_kernel32
            // (measured 4x in simple_native_all.lib). Nothing depends on it:
            // the runtime archive's retention roots are emitted unconditionally
            // on the non-force path above, and SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE=1
            // remains the escape hatch. Duplicate definitions are tolerated
            // here; unresolved symbols are NOT -- they fail this link and are
            // handled by the trap-stub retry below (see
            // msvc_stub_fallback_link_args).
            msvc_link_args.extend(msvc_stub_fallback_link_args().iter().map(|s| s.to_string()));
        }

        let emit_strip_opt = self.config.strip && !self.piped_observer.is_rust();
        if emit_strip_opt {
            #[cfg(target_os = "macos")]
            cmd.arg("-Wl,-S");
            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
            cmd.arg("-Wl,-s");
            #[cfg(target_os = "windows")]
            if is_msvc {
                msvc_link_args.push("/DEBUG:NONE".to_string());
            } else {
                cmd.arg("-Wl,--gc-sections").arg("-Wl,-s");
            }
        }
        #[cfg(target_os = "windows")]
        if is_msvc {
            let is_lld_selected = msvc_clang_cl_uses_lld(
                is_clang_cl,
                requested_linker,
                cmd.get_args().map(|arg| arg.to_string_lossy().into_owned()),
            );
            let explicit_threads = std::env::var("SIMPLE_LINK_THREADS").ok();
            let low_mem = self.config.low_memory
                || std::env::var("SIMPLE_LINK_LOW_MEMORY").as_deref() == Ok("1");
            let single_low_mem =
                std::env::var("SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY").as_deref() == Ok("1");
            let tree_cap_kib = std::env::var("SIMPLE_PROCESS_TREE_RSS_CAP_KIB")
                .ok()
                .and_then(|v| v.trim().parse::<u64>().ok());
            let (opt_flag, threads_flag) = msvc_lld_link_memory_and_thread_flags(
                object_paths.len(),
                is_lld_selected,
                emit_strip_opt,
                explicit_threads.as_deref(),
                low_mem,
                single_low_mem,
                tree_cap_kib,
                &msvc_link_args,
            );
            if !self.piped_observer.is_rust() {
                if let Some(opt) = opt_flag {
                    msvc_link_args.push(opt.to_string());
                }
            }
            if let Some(threads) = threads_flag {
                msvc_link_args.push(threads);
            }
        }

        // Report every unresolved symbol, not lld-link's default first 20: the
        // Windows stub-parity retry below needs the complete set.
        #[cfg(target_os = "windows")]
        if is_msvc {
            msvc_link_args.push("/errorlimit:0".to_string());
        } else if !strict_no_stub_fallback {
            // ld.lld (mingw flavor) resolves before section GC exactly like
            // lld-link; the parity retry below needs its complete list too.
            cmd.arg("-Wl,--error-limit=0");
        }

        // Single `/link` group, last: everything after it belongs to the
        // linker, so this must follow every compiler argument above.
        if is_msvc && !msvc_link_args.is_empty() {
            cmd.arg("/link");
            cmd.args(&msvc_link_args);
        }

        if self.config.verbose {
            eprintln!("Link command: {:?}", cmd);
        }

        // Windows: CreateProcess caps the command line at 32,767 chars and
        // fails the spawn with os error 206 (ERROR_FILENAME_EXCED_RANGE) --
        // measured 2026-11-12 on the Stage 2 MSVC link, whose hundreds of
        // /INCLUDE roots and long paths overflow the cap even after the
        // owner-member objects moved into their own response file.
        // clang-cl expands `@file` inline before option processing (the same
        // mechanism the GNU roots rsp relies on), so when the assembled line
        // approaches the cap, swap the WHOLE argument vector -- /link group
        // included -- into one double-quoted response file. Single-quote
        // posix rsp writers are NOT usable here: clang's tokenizer only
        // honors double quotes.
        #[cfg(target_os = "windows")]
        let cmd = {
            let mut final_cmd = cmd;
            let args: Vec<std::ffi::OsString> =
                final_cmd.get_args().map(|arg| arg.to_os_string()).collect();
            let assembled: usize = args
                .iter()
                .map(|arg| arg.to_string_lossy().len() + 3)
                .sum::<usize>()
                + final_cmd.get_program().to_string_lossy().len();
            const COMMAND_LINE_CHAR_CAP: usize = 28_000;
            if is_msvc && assembled > COMMAND_LINE_CHAR_CAP {
                eprintln!(
                    "[link] command line {assembled} chars exceeds {COMMAND_LINE_CHAR_CAP}; using clang response file"
                );
                let rsp_path = temp_dir.join("clang_cl_link_full.rsp");
                let mut body = String::new();
                for arg in &args {
                    // Plain-spell every arg: verbatim `\\?\` paths are
                    // re-escaped into broken tokens when clang-cl expands a
                    // response file and forwards to lld (measured
                    // 2026-11-13). Link inputs and /WHOLEARCHIVE archives
                    // are build-tree paths well under MAX_PATH once the
                    // verbatim prefix is stripped.
                    let plain = external_tool_path(std::path::Path::new(arg));
                    body.push_str(&quote_cl_response_arg(&plain.to_string_lossy()));
                    body.push(' ');
                }
                body.push('\n');
                std::fs::write(&rsp_path, body)
                    .map_err(|e| format!("write {}: {e}", rsp_path.display()))?;
                let mut short_cmd = std::process::Command::new(final_cmd.get_program());
                short_cmd.arg(format!("@{}", external_tool_path(&rsp_path).display()));
                if let Some(dir) = final_cmd.get_current_dir() {
                    short_cmd.current_dir(dir);
                }
                for (key, value) in final_cmd.get_envs() {
                    match value {
                        Some(value) => {
                            short_cmd.env(key, value);
                        }
                        None => {
                            short_cmd.env_remove(key);
                        }
                    };
                }
                final_cmd = short_cmd;
            }
            final_cmd
        };
        #[cfg(not(target_os = "windows"))]
        let cmd = cmd;

        // GNU ld truncates a Windows verbatim path to its last component; see
        // tools::respell_args_for_external_tool.
        let mut cmd = super::tools::respell_args_for_external_tool(&cmd);

        #[allow(unused_mut)]
        let mut output_result = cmd.output().map_err(|e| format!("link ({cc}): {e}"))?;

        // Windows undefined-symbol stub parity (see stubs.rs). ELF resolves
        // undefined symbols after `--gc-sections`, so references made only by
        // unreachable code vanish; lld-link resolves before `/OPT:REF` and
        // rejects them. Retry once with loud trap stubs for exactly the
        // reported names (Rust std internals are never stubbed), print the
        // count and write the list beside the binary.
        //
        // Both COFF lanes: ld.lld `-m i386pep` (llvm-mingw) has the same
        // resolve-before-GC order as lld-link, so the gnu lane needs the same
        // retry -- with stubs built by the gnu clang, never clang-cl (an MSVC
        // object drags /DEFAULTLIB:libcmt and __security_check_cookie into a
        // mingw link). Stage2 on windows-gnu: 112 dead-code rt_* references.
        #[cfg(target_os = "windows")]
        if !output_result.status.success() && !strict_no_stub_fallback {
            let diagnostics = link_failure_output(&output_result.stdout, &output_result.stderr);
            let undefined = super::stubs::lld_link_undefined_symbols(&diagnostics);
            if !undefined.is_empty() {
                let (rust_internal, stubbable): (Vec<String>, Vec<String>) = undefined
                    .into_iter()
                    .partition(|name| super::stubs::is_rust_internal_symbol(name));
                if !rust_internal.is_empty() {
                    return Err(format!(
                        "link failed: {} Rust std/alloc internal symbol(s) are unresolved and are never \
                         stubbed (link the matching std): {}\n{}",
                        rust_internal.len(),
                        rust_internal.join(", "),
                        diagnostics
                    ));
                }
                let toolchain = if is_msvc {
                    super::stubs::CoffStubToolchain::Msvc
                } else {
                    super::stubs::CoffStubToolchain::Gnu
                };
                let stubs_o = super::stubs::compile_coff_gc_parity_stubs(temp_dir, &stubbable, toolchain)?;
                if is_msvc {
                    if msvc_link_args.is_empty() {
                        cmd.arg("/link");
                    }
                    cmd.arg(&stubs_o);
                } else {
                    cmd.arg(external_tool_path(&stubs_o));
                }
                output_result = cmd.output().map_err(|e| format!("link ({cc}): {e}"))?;
                if output_result.status.success() {
                    let list_path = PathBuf::from(format!("{}.stubbed_symbols.txt", self.output.display()));
                    let mut list = stubbable.join("\n");
                    list.push('\n');
                    std::fs::write(&list_path, list)
                        .map_err(|e| format!("write {}: {e}", list_path.display()))?;
                    eprintln!(
                        "[native-link] stubbed {} unresolved symbol(s) (Windows parity with the ELF \
                         --gc-sections link; each stub prints its name and aborts if called); list: {}",
                        stubbable.len(),
                        list_path.display()
                    );
                }
            }
        }

        if output_result.status.success() {
            self.validate_piped_observer_lane()?;
            self.piped_observer.verify_image(&self.output)?;
            if self.config.strip && self.piped_observer.is_rust() {
                let objcopy = find_objcopy_tool().ok_or_else(|| missing_llvm_tool_error("llvm-objcopy"))?;
                let status = std::process::Command::new(objcopy).arg("--strip-all").arg(&self.output)
                    .status().map_err(|e| format!("strip selected observer image: {e}"))?;
                if !status.success() { return Err("strip selected observer image failed".into()); }
            }
            if let Some(dll) = bootstrap_tools_sqlite.as_ref().and_then(|sqlite| sqlite.runtime_dll.as_ref()) {
                stage_sqlite_runtime_dll(dll, &self.output)?;
            }
            // Dynamic lane: place the runtime beside the binary so the
            // `$ORIGIN` RUNPATH resolves without LD_LIBRARY_PATH. A compiler
            // that only runs with the right env var set is a trap the bootstrap
            // would fall into, so this is part of producing the artifact, not
            // an optional convenience.
            if let Some((runtime_lib, _)) = selected_runtime.as_ref() {
                if super::config::is_shared_runtime_library(runtime_lib) {
                    if let (Some(out_dir), Some(name)) = (self.output.parent(), runtime_lib.file_name()) {
                        let beside = out_dir.join(name);
                        if beside != *runtime_lib {
                            // Write to a temp name and rename: a direct copy
                            // over a shared object another process has mapped
                            // fails with ETXTBSY.
                            let staged = out_dir.join(format!(".{}.new", name.to_string_lossy()));
                            std::fs::copy(runtime_lib, &staged)
                                .and_then(|_| std::fs::rename(&staged, &beside))
                                .map_err(|e| {
                                    format!(
                                        "failed to place the shared runtime beside {}: {e}",
                                        self.output.display()
                                    )
                                })?;
                        }
                    }
                }
            }
            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
            if self.config.strip {
                {
                    let objcopy = find_objcopy_tool().ok_or_else(|| missing_llvm_tool_error("llvm-objcopy"))?;
                    let _ = std::process::Command::new(objcopy)
                        .arg("--remove-section=.comment")
                        .arg(&self.output)
                        .status();
                }
            }
            #[cfg(target_os = "windows")]
            if self.config.strip {
                normalize_windows_pe_metadata(&self.output)?;
            }
            if let Ok(meta) = std::fs::metadata(&self.output) {
                eprintln!("Linked: {} ({} KB) via {cc}", self.output.display(), meta.len() / 1024);
            }
            Ok(())
        } else {
            let diagnostics = link_failure_output(&output_result.stdout, &output_result.stderr);
            // Diagnosability (2026-10-11): the bootstrap links with
            // SIMPLE_NO_STUB_FALLBACK=1, so the parity-stub retry above is off
            // and an undefined symbol is (correctly) fatal. lld-link prints it
            // AFTER hundreds of /FORCE:MULTIPLE duplicate warnings, so name the
            // undefined set first and say why only this lane sees it. See
            // doc/08_tracking/bug/stage2_link_undefined_diag_externs_2026-10-11.md.
            #[cfg(target_os = "windows")]
            let diagnostics = {
                let undefined = super::stubs::lld_link_undefined_symbols(&diagnostics);
                if strict_no_stub_fallback && !undefined.is_empty() {
                    format!(
                        "{} undefined symbol(s) with SIMPLE_NO_STUB_FALLBACK=1: {}\n\
note: on Windows the module archive is whole-archived and the COFF linker (lld-link / ld.lld) resolves before section GC, so an \
extern declared by ANY module in the closure must be defined even if nothing calls it (ELF/Mach-O drop \
the dead section first). Define the symbol in the runtime lane this link uses, or keep the declaring \
module out of the closure.\n{}",
                        undefined.len(),
                        undefined.join(", "),
                        diagnostics
                    )
                } else {
                    diagnostics
                }
            };
            if selected_runtime
                .as_ref()
                .is_some_and(|(_, is_native_all)| !is_native_all)
                && self.runtime_bundle_prefers_core_lane()
            {
                Err(format!(
                    "link failed: {}\
\nnote: the selected core lane (`{}`) is intentionally limited to the Simple/C core ABI. \
If this entry needs a symbol outside that ABI, add it to simple-core/core-c-bootstrap or \
select a supported specialized lane; removed rust-hosted/hosted/all bundles are not fallback options.",
                    diagnostics,
                    self.resolve_runtime_lane().display_name()
                ))
            } else {
                Err(format!("link failed: {}", diagnostics))
            }
        }
    }

    /// Link object files for a freestanding target (no OS, no libc).
    pub(crate) fn link_objects_freestanding(
        &self,
        object_paths: &[PathBuf],
        temp_dir: &Path,
        imports: &ModuleImports,
    ) -> Result<(), String> {
        let cross_target = effective_target();
        let triple = Self::freestanding_target_triple(cross_target)
            .ok_or_else(|| "unsupported freestanding target architecture".to_string())?;

        let use_llvm = self.config.backend == "llvm";
        let riscv32_march_override = std::env::var("SIMPLE_RISCV32_MARCH").ok();
        let riscv32_mabi_override = std::env::var("SIMPLE_RISCV32_MABI").ok();
        let (march, mabi) = match cross_target.arch {
            simple_common::target::TargetArch::Riscv64 if use_llvm => ("-march=rv64imac", "-mabi=lp64"),
            simple_common::target::TargetArch::Riscv64 => ("-march=rv64gc", "-mabi=lp64d"),
            simple_common::target::TargetArch::Riscv32 => (
                riscv32_march_override.as_deref().unwrap_or("-march=rv32imac"),
                riscv32_mabi_override.as_deref().unwrap_or("-mabi=ilp32"),
            ),
            _ => ("", ""),
        };
        let inline_asm_o = inline_asm_emit::compile_inline_asm_c(temp_dir, Some((triple, march, mabi)))?;
        let mut link_object_paths: Vec<PathBuf> = object_paths.to_vec();
        if let Some(obj) = inline_asm_o {
            link_object_paths.push(obj);
        }
        let object_paths = link_object_paths.as_slice();
        let mut symbol_cache = HashMap::new();
        let (init_o, _init_names) = self.generate_init_caller(temp_dir, object_paths, Some(&mut symbol_cache))?;
        let cc = find_c_compiler();

        let compiler_rt_builtins = find_compiler_rt_builtins(triple);
        let simpleos_user_runtime = Self::simpleos_user_runtime_paths(cross_target);
        // `--runtime-bundle` used to be honored only by the hosted linker.
        // Bare-metal SimpleOS kernels use an `*-unknown-none` target, so they
        // do not satisfy `simpleos_user_runtime_paths()` even when the caller
        // explicitly selected an ABI-complete target simple-core archive.
        // The result was especially misleading: native-build admitted the
        // archive during configuration, compiled the entire closure, and then
        // omitted that archive from the final ld.lld command. Keep the
        // SimpleOS sysroot tuple authoritative when present, but otherwise put
        // the selected runtime bundle on the freestanding link line too.
        let selected_freestanding_runtime = if simpleos_user_runtime.is_none() {
            self.selected_runtime_library(temp_dir)?
        } else {
            None
        };
        self.reject_unexpected_native_all(selected_freestanding_runtime.as_ref())?;
        // Fail closed: a SimpleOS user target whose crt0/libc/runtime could not be
        // resolved must NOT silently link with none of them -- that is exactly the
        // defect tracked in
        // `doc/08_tracking/bug/simpleos_target_build_link_omits_simple_core_archive_2026-08-24.md`,
        // where the archive was resolved and echoed and then never reached the link
        // line, and the only symptom was ~1000 undefined `rt_*` references.
        if simpleos_user_runtime.is_none()
            && cross_target.os == simple_common::target::TargetOS::SimpleOS
            && matches!(
                cross_target.arch,
                simple_common::target::TargetArch::X86_64
                    | simple_common::target::TargetArch::Aarch64
                    | simple_common::target::TargetArch::Riscv64
            )
        {
            let sysroot = Self::simpleos_sysroot_dir(cross_target.arch);
            return Err(format!(
                "SimpleOS target {:?} link inputs are incomplete: need {}/lib/crt0.o, \
                 {}/lib/libsimpleos_all.a (or libsimpleos_c.a), and a simple-core runtime \
                 archive via SIMPLE_SIMPLE_CORE_PATH (file or directory) or \
                 {}/lib/libsimple_runtime.a. Build them with \
                 scripts/os/simpleos-core-archive.shs --target <triple> --backend cranelift \
                 and scripts/os/simpleos-sysroot-<arch>.shs. Refusing to link without a runtime.",
                cross_target.arch,
                sysroot.display(),
                sysroot.display(),
                sysroot.display(),
            ));
        }
        let effective_linker_script = Self::resolve_freestanding_linker_script(
            self.config.linker_script.as_deref(),
            cross_target,
            &Self::simpleos_sysroot_dir(cross_target.arch),
        );
        if let Some(ref script) = effective_linker_script {
            if !script.is_file() {
                return Err(format!("missing linker script: {}", script.display()));
            }
        }

        let mut boot_objects: Vec<PathBuf> = Vec::new();
        let mut failed_boot_sources: Vec<PathBuf> = Vec::new();
        if let Some(ref entry) = self.entry_file {
            let skip_boot_autodiscovery = cross_target.arch == simple_common::target::TargetArch::Riscv64
                && entry
                    .file_name()
                    .and_then(|name| name.to_str())
                    .map(|name| name.starts_with("ghdl_boot_info"))
                    .unwrap_or(false);
            let rv64_desktop_service_boot = cross_target.arch == simple_common::target::TargetArch::Riscv64
                && entry
                    .file_name()
                    .and_then(|name| name.to_str())
                    .map(|name| name == "desktop_service_entry.spl")
                    .unwrap_or(false);
            let boot_dir = freestanding_boot_dir(entry, &self.source_dirs);
            let minimal_boot = std::env::var("SIMPLE_BOOT_MINIMAL").is_ok();
            let debug_boot_sources = self.config.verbose || std::env::var("SIMPLE_LINKER_DEBUG").is_ok();
            if skip_boot_autodiscovery && debug_boot_sources {
                eprintln!("  Boot autodiscovery skipped for {}", entry.display());
            }
            let proof_runtime_stem = "ghdl_boot_info_runtime";
            if let Some(boot_dir) = boot_dir {
                if debug_boot_sources {
                    eprintln!("  Boot directory: {}", boot_dir.display());
                }
                let asm_compilers: Vec<String> = {
                    let mut v = vec![];
                    #[cfg(target_os = "macos")]
                    for p in [
                        "/opt/homebrew/opt/llvm/bin/clang",
                        "/opt/homebrew/opt/llvm@18/bin/clang",
                        "/usr/local/opt/llvm/bin/clang",
                    ] {
                        if std::path::Path::new(p).exists() && !v.contains(&p.to_string()) {
                            v.push(p.to_string());
                        }
                    }
                    if !v.contains(&cc) {
                        v.push(cc.clone());
                    }
                    v
                };
                for ext in &["S", "s"] {
                    if let Ok(entries) = std::fs::read_dir(&boot_dir) {
                        for de in entries.flatten() {
                            let path = de.path();
                            if path.extension().and_then(|e| e.to_str()) == Some(ext) {
                                if skip_boot_autodiscovery {
                                    continue;
                                }
                                let stem = path.file_stem().unwrap_or_default().to_string_lossy();
                                if minimal_boot && !minimal_boot_asm_source_allowed(&stem) {
                                    continue;
                                }
                                let out = temp_dir.join(format!("_boot_{}.o", stem));
                                let mut assembled = false;
                                let mut last_stderr = String::new();
                                let mut last_code: Option<i32> = None;
                                for asm_cc in &asm_compilers {
                                    let mut asm_cmd = std::process::Command::new(asm_cc);
                                    asm_cmd
                                        .args(["-c", "-o"])
                                        .arg(&out)
                                        .arg(&path)
                                        .arg(format!("--target={}", triple));
                                    if !march.is_empty() {
                                        asm_cmd.arg(march);
                                    }
                                    if !mabi.is_empty() {
                                        asm_cmd.arg(mabi);
                                    }
                                    match asm_cmd.output() {
                                        Ok(r) => {
                                            if r.status.success() {
                                                boot_objects.push(out.clone());
                                                if debug_boot_sources {
                                                    eprintln!("  Boot ASM source: {}", path.display());
                                                }
                                                assembled = true;
                                                break;
                                            } else {
                                                last_code = r.status.code();
                                                last_stderr = String::from_utf8_lossy(&r.stderr).into_owned();
                                            }
                                        }
                                        Err(e) => {
                                            last_stderr = format!("spawn error: {}", e);
                                        }
                                    }
                                }
                                if !assembled {
                                    failed_boot_sources.push(path.clone());
                                    let tail: String = last_stderr
                                        .lines()
                                        .rev()
                                        .take(20)
                                        .collect::<Vec<_>>()
                                        .into_iter()
                                        .rev()
                                        .collect::<Vec<_>>()
                                        .join("\n");
                                    eprintln!(
                                        "  ERROR: failed to assemble {} (exit={:?})\n--- stderr tail ---\n{}\n--- end stderr ---",
                                        path.display(),
                                        last_code,
                                        tail
                                    );
                                }
                            }
                        }
                    }
                }
                if let Ok(entries) = std::fs::read_dir(&boot_dir) {
                    for de in entries.flatten() {
                        let path = de.path();
                        if is_boot_c_translation_unit(&path) {
                            let stem = path.file_stem().unwrap_or_default().to_string_lossy();
                            if skip_boot_autodiscovery && stem != proof_runtime_stem {
                                continue;
                            }
                            let ssh_live_boot = std::env::var("SIMPLE_SSH_LIVE_BUILD_MARKER").is_ok();
                            if rv64_desktop_service_boot
                                && stem != "full_networking_runtime"
                                && stem != "curve25519_ring_helper"
                                && stem != "ed25519_scalar_helper"
                                && stem != "ed25519_sha512_helper"
                                && stem != "tls13_aes256_gcm_helper"
                                && stem != "tls13_sha256_helper"
                                && stem != "ed25519_verify_helper"
                            {
                                continue;
                            }
                            if ssh_live_boot && stem == "baremetal_stubs" {
                                continue;
                            }
                            if minimal_boot
                                && !skip_boot_autodiscovery
                                && !minimal_boot_source_allowed(&stem, ssh_live_boot)
                            {
                                continue;
                            }
                            let out = temp_dir.join(format!("_boot_{}.o", stem));
                            let mut compiled = false;
                            let mut last_stderr = String::new();
                            let mut last_code: Option<i32> = None;
                            for c_cc in &asm_compilers {
                                let mut c_cmd = std::process::Command::new(c_cc);
                                c_cmd
                                    .args([
                                        "-c",
                                        // `cc` is also the final link driver and may
                                        // therefore be clang++. Boot `.c` owners are
                                        // C ABI translation units; force their language
                                        // so exported runtime names are never mangled.
                                        "-x",
                                        "c",
                                        "-ffreestanding",
                                        "-nostdlib",
                                        "-fno-pie",
                                        "-ffunction-sections",
                                        "-fdata-sections",
                                    ])
                                    .args(boot_c_optimisation_flags(cross_target.arch))
                                    .arg("-o")
                                    .arg(&out)
                                    .arg(&path)
                                    .arg(format!("--target={}", triple));
                                if stem == "curve25519_ring_helper"
                                    || stem == "ed25519_scalar_helper"
                                    || stem == "ed25519_verify_helper"
                                    || triple.contains("x86_64")
                                {
                                    let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
                                    let ring_include = cwd.join("src/compiler_rust/vendor/ring/include");
                                    let ring_root = cwd.join("src/compiler_rust/vendor/ring");
                                    let ring_pregenerated = cwd.join("src/compiler_rust/vendor/ring/pregenerated");
                                    c_cmd
                                        .arg("-DOPENSSL_NO_ASM")
                                        .arg("-DRING_CORE_NOSTDLIBINC")
                                        .arg("-I")
                                        .arg(ring_include)
                                        .arg("-I")
                                        .arg(ring_root)
                                        .arg("-I")
                                        .arg(ring_pregenerated);
                                    if triple.contains("x86_64") {
                                        c_cmd.arg("-mno-red-zone");
                                    }
                                }
                                if !march.is_empty() {
                                    c_cmd.args([march, mabi, "-mcmodel=medany"]);
                                }
                                match c_cmd.output() {
                                    Ok(r) => {
                                        if r.status.success() {
                                            boot_objects.push(out.clone());
                                            if debug_boot_sources {
                                                eprintln!("  Boot C source: {}", path.display());
                                            }
                                            compiled = true;
                                            break;
                                        }
                                        last_code = r.status.code();
                                        last_stderr = String::from_utf8_lossy(&r.stderr).into_owned();
                                    }
                                    Err(e) => {
                                        last_stderr = format!("spawn error: {}", e);
                                    }
                                }
                            }
                            if !compiled {
                                failed_boot_sources.push(path.clone());
                                let tail: String = last_stderr
                                    .lines()
                                    .rev()
                                    .take(20)
                                    .collect::<Vec<_>>()
                                    .into_iter()
                                    .rev()
                                    .collect::<Vec<_>>()
                                    .join("\n");
                                eprintln!(
                                    "  ERROR: failed to compile {} (exit={:?})\n--- stderr tail ---\n{}\n--- end stderr ---",
                                    path.display(),
                                    last_code,
                                    tail
                                );
                            }
                        }
                    }
                }
                refuse_failed_boot_sources(&failed_boot_sources)?;
                if debug_boot_sources {
                    eprintln!("  Boot objects: {} files", boot_objects.len());
                }
            }
        }

        let arch_filters: &[&str] = match cross_target.arch {
            simple_common::target::TargetArch::Riscv64 => &["__riscv__", "__riscv64__"],
            simple_common::target::TargetArch::Riscv32 => &["__riscv32__"],
            simple_common::target::TargetArch::Aarch64 => &["__arm64__", "__aarch64__", "__arm__"],
            simple_common::target::TargetArch::Arm => &["__arm__", "__arm32__"],
            simple_common::target::TargetArch::X86_64 => &["__x86_64__", "__x86__"],
            simple_common::target::TargetArch::X86 => &["__x86__", "__x86_32__"],
            _ => &[],
        };
        let arch_neg_filters: &[&str] = match cross_target.arch {
            simple_common::target::TargetArch::Riscv64 => &["__riscv32__"],
            simple_common::target::TargetArch::X86_64 => &["__x86_32__"],
            _ => &[],
        };

        #[cfg(any(target_os = "macos", target_os = "linux", target_os = "freebsd"))]
        let use_direct_lld = {
            ["ld.lld", "/opt/homebrew/bin/ld.lld", "/usr/local/bin/ld.lld"]
                .iter()
                .find(|p| {
                    std::process::Command::new(p)
                        .arg("--version")
                        .output()
                        .is_ok_and(|o| o.status.success())
                })
                .map(|s| s.to_string())
        };
        #[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "freebsd")))]
        let use_direct_lld: Option<String> = None;

        let ordered_objects = {
            let mut start_obj_idx: Option<usize> = None;
            for (i, obj) in object_paths.iter().enumerate() {
                if Self::cached_global_symbols(&mut symbol_cache, obj)?.iter().any(|sym| {
                    (sym.ends_with("___start") || sym.ends_with("__spl_start"))
                        && sym != "_start"
                        && sym != "spl_start"
                        && !sym.contains("_starts_with")
                        && arch_filters.iter().any(|f| sym.contains(f))
                        && !arch_neg_filters.iter().any(|f| sym.contains(f))
                }) {
                    start_obj_idx = Some(i);
                    break;
                }
            }
            let mut ordered: Vec<&PathBuf> = Vec::with_capacity(object_paths.len());
            if let Some(idx) = start_obj_idx {
                ordered.push(&object_paths[idx]);
                for (i, obj) in object_paths.iter().enumerate() {
                    if i != idx {
                        ordered.push(obj);
                    }
                }
            } else {
                ordered.extend(object_paths.iter());
            }
            ordered
        };

        let freestanding_stub_obj = generate_stub_object_freestanding(
            temp_dir,
            object_paths,
            &boot_objects,
            triple,
            march,
            mabi,
            &self.project_root,
            &self.output,
        )?;
        let weak_boot_defsyms = Self::freestanding_weak_boot_defsyms(object_paths, &boot_objects, imports)?;
        if !weak_boot_defsyms.is_empty() {
            eprintln!(
                "Freestanding weak boot alias override: {} symbol(s)",
                weak_boot_defsyms.len()
            );
        }
        // Bridge module-qualified cross-module references onto the bare symbol
        // names that `@export`/ambiguous definitions actually emit.
        let qualified_bare_defsyms = Self::freestanding_qualified_to_bare_defsyms(object_paths, &boot_objects)?;
        if !qualified_bare_defsyms.is_empty() {
            eprintln!(
                "Freestanding qualified->bare alias bridge: {} symbol(s)",
                qualified_bare_defsyms.len()
            );
        }
        // Reverse bridge: an undefined bare reference onto a unique qualified
        // definition sharing its suffix (e.g. `char_from_code` ->
        // `lib__common__string_core__char_from_code`).
        let bare_qualified_defsyms = Self::freestanding_bare_to_qualified_defsyms(object_paths, &boot_objects)?;
        if !bare_qualified_defsyms.is_empty() {
            eprintln!(
                "Freestanding bare->qualified alias bridge: {} symbol(s)",
                bare_qualified_defsyms.len()
            );
        }

        let mut cmd = if let Some(ref lld_path) = use_direct_lld {
            let mut c = std::process::Command::new(lld_path);
            c.arg("--gc-sections");
            // Report EVERY undefined symbol, not lld's default first 20. This
            // only ever emits MORE diagnostics -- it never relaxes what is an
            // error -- and without it a freestanding link with a long tail of
            // missing runtime symbols reports "too many errors emitted,
            // stopping now" and hides the rest, forcing a link-patch-link loop.
            c.arg("--error-limit=0");
            if let Some(ref ls) = effective_linker_script {
                c.arg(format!("-T{}", ls.display()));
            }
            for (raw, target) in &weak_boot_defsyms {
                c.arg(format!("--defsym={}={}", raw, target));
            }
            for (raw, target) in &qualified_bare_defsyms {
                c.arg(format!("--defsym={}={}", raw, target));
            }
            for (raw, target) in &bare_qualified_defsyms {
                c.arg(format!("--defsym={}={}", raw, target));
            }
            c.arg("-o").arg(&self.output);
            if let Some((ref crt0, _, _)) = simpleos_user_runtime {
                c.arg(crt0);
            }
            for boot_obj in &boot_objects {
                c.arg(boot_obj);
            }
            for obj in &ordered_objects {
                c.arg(obj.as_os_str());
            }
            if let Some(ref init) = init_o {
                c.arg(init);
            }
            if let Some(ref builtins) = compiler_rt_builtins {
                c.arg(builtins);
            }
            if let Some(ref stub_o) = freestanding_stub_obj {
                c.arg(stub_o);
            }
            if let Some((_, ref runtime, ref libc)) = simpleos_user_runtime {
                c.arg(runtime);
                c.arg(libc);
            } else if let Some((ref runtime, _)) = selected_freestanding_runtime {
                c.arg(runtime);
            }
            c
        } else {
            let mut c = std::process::Command::new(&cc);
            c.arg(format!("--target={}", triple));
            c.arg("-nostdlib");
            c.arg("-ffreestanding");
            c.arg("-static");
            c.arg("-fno-pic");
            c.arg("-fno-pie");
            c.arg("-fuse-ld=lld");
            c.arg("-Wl,--gc-sections");
            if let Some(ref ls) = effective_linker_script {
                c.arg(format!("-T{}", ls.display()));
            }
            for (raw, target) in &weak_boot_defsyms {
                c.arg(format!("-Wl,--defsym={}={}", raw, target));
            }
            for (raw, target) in &qualified_bare_defsyms {
                c.arg(format!("-Wl,--defsym={}={}", raw, target));
            }
            for (raw, target) in &bare_qualified_defsyms {
                c.arg(format!("-Wl,--defsym={}={}", raw, target));
            }
            c.arg("-o").arg(&self.output);
            if let Some((ref crt0, _, _)) = simpleos_user_runtime {
                c.arg(crt0);
            }
            for boot_obj in &boot_objects {
                c.arg(boot_obj);
            }
            for obj in &ordered_objects {
                c.arg(obj.as_os_str());
            }
            if let Some(ref init) = init_o {
                c.arg(init);
            }
            if let Some(ref builtins) = compiler_rt_builtins {
                c.arg(builtins);
            }
            if let Some(ref stub_o) = freestanding_stub_obj {
                c.arg(stub_o);
            }
            if let Some((_, ref runtime, ref libc)) = simpleos_user_runtime {
                c.arg(runtime);
                c.arg(libc);
            } else if let Some((ref runtime, _)) = selected_freestanding_runtime {
                c.arg(runtime);
            }
            c
        };

        let has_boot_entry32 = if !boot_objects.is_empty() {
            boot_objects.iter().any(|obj| {
                Self::cached_global_symbols(&mut symbol_cache, obj)
                    .map(|symbols| symbols.iter().any(|sym| sym == "_entry32"))
                    .unwrap_or(false)
            })
        } else {
            false
        };
        if has_boot_entry32 {
            let entry_flag = if use_direct_lld.is_some() {
                "--entry=_entry32"
            } else {
                "-Wl,--entry=_entry32"
            };
            cmd.arg(entry_flag);
        }

        let has_explicit_start = !has_boot_entry32
            && object_paths.iter().any(|obj| {
                Self::cached_global_symbols(&mut symbol_cache, obj)
                    .map(|symbols| symbols.iter().any(|sym| sym == "_start" || sym.ends_with("___start")))
                    .unwrap_or(false)
            });
        if has_explicit_start {
            let entry_flag = if use_direct_lld.is_some() {
                "--entry=_start"
            } else {
                "-Wl,--entry=_start"
            };
            cmd.arg(entry_flag);
        }

        // Scan for mangled entry symbols -> create defsym aliases.
        {
            let has_boot = !boot_objects.is_empty();
            let mut best_raw_start: Option<String> = None;
            let mut fallback_raw_start: Option<String> = None;
            let mut best_spl_start: Option<String> = None;
            let mut fallback_spl_start: Option<String> = None;

            if let Some(ref entry) = self.entry_file {
                let entry_str = entry.to_string_lossy();
                let stem = entry_str.trim_start_matches('/').trim_end_matches(".spl");
                let mangled_stem = stem.replace('/', "__");
                let raw_start_candidate = format!("{}___start", mangled_stem);
                let spl_start_candidate = format!("{}__spl_start", mangled_stem);
                'entry_search: for obj in object_paths {
                    for sym in Self::cached_global_symbols(&mut symbol_cache, obj)? {
                        if *sym == raw_start_candidate {
                            best_raw_start = Some(sym.to_string());
                        } else if *sym == spl_start_candidate {
                            best_spl_start = Some(sym.to_string());
                        }
                        if best_raw_start.is_some() && best_spl_start.is_some() {
                            break 'entry_search;
                        }
                    }
                }
            }

            if best_raw_start.is_none() || best_spl_start.is_none() {
                for obj in object_paths {
                    for sym in Self::cached_global_symbols(&mut symbol_cache, obj)? {
                        if sym.ends_with("___start") && sym != "_start" && sym != "spl_start" {
                            let neg_match = arch_neg_filters.iter().any(|f| sym.contains(f));
                            if neg_match {
                                continue;
                            }
                            let pos_match = arch_filters.iter().any(|f| sym.contains(f));
                            if pos_match {
                                if best_raw_start.is_none() {
                                    best_raw_start = Some(sym.to_string());
                                }
                            } else if fallback_raw_start.is_none() {
                                fallback_raw_start = Some(sym.to_string());
                            }
                        } else if sym.ends_with("__spl_start") && sym != "_start" && sym != "spl_start" {
                            let neg_match = arch_neg_filters.iter().any(|f| sym.contains(f));
                            if neg_match {
                                continue;
                            }
                            let pos_match = arch_filters.iter().any(|f| sym.contains(f));
                            if pos_match {
                                if best_spl_start.is_none() {
                                    best_spl_start = Some(sym.to_string());
                                }
                            } else if fallback_spl_start.is_none() {
                                fallback_spl_start = Some(sym.to_string());
                            }
                        }
                    }
                }
            }
            let raw_start_alias = best_raw_start.clone().or(fallback_raw_start.clone());
            let spl_start_alias = best_spl_start.clone().or(fallback_spl_start.clone());
            let simple_main_alias = if !has_boot_entry32 && raw_start_alias.is_none() && spl_start_alias.is_none() {
                Self::freestanding_simple_main_entry_symbol(object_paths, &mut symbol_cache)?
            } else {
                None
            };
            let primary_entry_alias = raw_start_alias.clone().or(simple_main_alias.clone());
            let has_simpleos_crt0 = simpleos_user_runtime.is_some();

            if !has_boot_entry32 {
                if let Some(sym) = primary_entry_alias.clone() {
                    if has_simpleos_crt0 {
                        if use_direct_lld.is_some() {
                            cmd.arg(format!("--defsym=main={}", sym));
                            cmd.arg("--entry=_start");
                        } else {
                            cmd.arg(format!("-Wl,--defsym=main={}", sym));
                            cmd.arg("-Wl,--entry=_start");
                        }
                    } else if use_direct_lld.is_some() {
                        cmd.arg(format!("--defsym=_start={}", sym));
                        cmd.arg("--entry=_start");
                    } else {
                        cmd.arg(format!("-Wl,--defsym=_start={}", sym));
                        cmd.arg("-Wl,--entry=_start");
                    }
                }
            }
            if let Some(sym) = primary_entry_alias.clone().or(spl_start_alias.clone()) {
                if use_direct_lld.is_some() {
                    cmd.arg(format!("--defsym=__simple_entry_start={}", sym));
                } else {
                    cmd.arg(format!("-Wl,--defsym=__simple_entry_start={}", sym));
                }
            }
            if let Some(sym) = spl_start_alias {
                if use_direct_lld.is_some() {
                    cmd.arg(format!("--defsym=spl_start={}", sym));
                } else {
                    cmd.arg(format!("-Wl,--defsym=spl_start={}", sym));
                }
            } else if !has_boot {
                // No boot support object depends on raw spl_start in this case.
                // Leave the alias unset when only _start is needed.
            } else if let Some(sym) = raw_start_alias {
                if use_direct_lld.is_some() {
                    cmd.arg(format!("--defsym=spl_start={}", sym));
                } else {
                    cmd.arg(format!("-Wl,--defsym=spl_start={}", sym));
                }
            }
        }

        if use_direct_lld.is_some() {
            cmd.arg("-z").arg("muldefs");
            if std::env::var("SIMPLE_ALLOW_FREESTANDING_STUBS").as_deref() == Ok("1") {
                cmd.arg("--unresolved-symbols=ignore-all");
            }
            if self.config.strip {
                cmd.arg("-s");
            }
        } else {
            cmd.arg("-Wl,-z,muldefs");
            if std::env::var("SIMPLE_ALLOW_FREESTANDING_STUBS").as_deref() == Ok("1") {
                cmd.arg("-Wl,--unresolved-symbols=ignore-all");
            }
            if self.config.strip {
                cmd.arg("-Wl,-s");
            }
        }

        if self.config.verbose {
            eprintln!("Freestanding link command: {:?}", cmd);
        }

        let mut cmd = super::tools::respell_args_for_external_tool(&cmd);
        if let Some(spilled) =
            spill_args_to_response_file(&cmd, &temp_dir.join("freestanding_link.rsp"), use_direct_lld.is_some())?
        {
            cmd = spilled;
        }
        let output_result = cmd.output().map_err(|e| format!("link ({cc}): {e}"))?;

        if output_result.status.success() {
            // Multiboot1-over-BIOS/legacy QEMU `-kernel` boot chains (e.g. the
            // SimpleOS-WM fullscreen showcase harness,
            // check-simpleos-wm-fullscreen-evidence.shs) require a 32-bit
            // ELF/EM_386 multiboot image — see
            // doc/08_tracking/bug/simpleos_x86_64_kernel_links_as_elf32_em386_2026-07-25.md.
            // The OVMF-pflash + GRUB-EFI + multiboot1 board-proxy chain (the
            // default, board-runnable path — see .claude/rules/board-runnable.md)
            // needs the OPPOSITE: GRUB-EFI's multiboot module accepts ELF64
            // natively and check-simpleos-x86-kernel-elf.shs enforces ELF64 for
            // it. This downgrade must therefore be opt-in, not automatic on
            // "x86_64 + has boot objects" (every x86_64 freestanding kernel has
            // boot objects via crt0.s, so that heuristic silently broke every
            // OVMF/GRUB-EFI kernel once a working objcopy landed on PATH).
            let want_elf32_multiboot_wrap =
                std::env::var("SIMPLE_FREESTANDING_ELF32_MULTIBOOT_WRAP").as_deref() == Ok("1");
            if want_elf32_multiboot_wrap
                && (triple.contains("x86_64") || triple.contains("i686"))
                && !boot_objects.is_empty()
            {
                let objcopy_bin = find_objcopy_tool().ok_or_else(|| missing_llvm_tool_error("llvm-objcopy"))?;
                wrap_elf32_multiboot(&self.output, &objcopy_bin)?;
            }
            if let Ok(meta) = std::fs::metadata(&self.output) {
                eprintln!(
                    "Linked (freestanding): {} ({} KB) via {cc} --target={}",
                    self.output.display(),
                    meta.len() / 1024,
                    triple
                );
            }
            Ok(())
        } else {
            Err(format!(
                "link failed: {}",
                link_failure_output(&output_result.stdout, &output_result.stderr)
            ))
        }
    }
}

#[cfg(target_os = "windows")]
pub(crate) fn normalize_windows_pe_metadata(path: &Path) -> Result<(), String> {
    use std::io::{Read, Seek, SeekFrom, Write};

    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .map_err(|e| format!("open PE for metadata normalization {}: {e}", path.display()))?;

    let len = file
        .metadata()
        .map_err(|e| format!("metadata for PE {}: {e}", path.display()))?
        .len();
    if len < 0x100 {
        return Err(format!("PE too small for metadata normalization: {}", path.display()));
    }

    file.seek(SeekFrom::Start(0x3c))
        .map_err(|e| format!("seek PE header pointer: {e}"))?;
    let mut pe_offset_bytes = [0u8; 4];
    file.read_exact(&mut pe_offset_bytes)
        .map_err(|e| format!("read PE header pointer: {e}"))?;
    let pe_offset = u32::from_le_bytes(pe_offset_bytes) as u64;
    if pe_offset + 24 + 68 > len {
        return Err(format!("invalid PE header offset in {}", path.display()));
    }

    file.seek(SeekFrom::Start(pe_offset))
        .map_err(|e| format!("seek PE signature: {e}"))?;
    let mut sig = [0u8; 4];
    file.read_exact(&mut sig)
        .map_err(|e| format!("read PE signature: {e}"))?;
    if sig != *b"PE\0\0" {
        return Err(format!("missing PE signature in {}", path.display()));
    }

    // COFF TimeDateStamp and PE OptionalHeader.CheckSum are generated by the
    // linker and vary between otherwise identical stripped Windows binaries.
    file.seek(SeekFrom::Start(pe_offset + 8))
        .map_err(|e| format!("seek COFF timestamp: {e}"))?;
    file.write_all(&[0, 0, 0, 0])
        .map_err(|e| format!("zero COFF timestamp: {e}"))?;

    file.seek(SeekFrom::Start(pe_offset + 24 + 64))
        .map_err(|e| format!("seek PE checksum: {e}"))?;
    file.write_all(&[0, 0, 0, 0])
        .map_err(|e| format!("zero PE checksum: {e}"))?;

    Ok(())
}

#[cfg(test)]
mod linker_tests {
    use super::*;

    // Bug: doc/08_tracking/bug/windows_seed_freestanding_link_cmdline_too_long_2026-11-19.md
    #[test]
    fn freestanding_link_spills_long_argv_into_response_file() {
        let temp = tempfile::tempdir().unwrap();
        let mut cmd = std::process::Command::new("ld.lld");
        cmd.arg("--gc-sections");
        let long_dir = "C:\\dev\\wt\\deep\\worktree\\.simple\\native-objects-XXXXXX";
        for i in 0..800 {
            cmd.arg(format!("{long_dir}\\mod_{i:04}.o"));
        }
        cmd.arg("with space.o");
        let rsp = temp.path().join("freestanding_link.rsp");
        let spilled = spill_args_to_response_file(&cmd, &rsp, true).unwrap().expect("argv over limit must spill");
        let args: Vec<String> = spilled.get_args().map(|a| a.to_string_lossy().into_owned()).collect();
        assert_eq!(args, vec!["--rsp-quoting=posix".to_string(), format!("@{}", rsp.display())]);
        assert_eq!(spilled.get_program(), "ld.lld");
        let body = std::fs::read_to_string(&rsp).unwrap();
        // Order preserved, every arg quoted, backslashes escaped for posix quoting.
        assert!(body.starts_with("\"--gc-sections\" \"C:\\\\dev\\\\wt"));
        assert!(body.trim_end().ends_with("\"with space.o\""));
        assert_eq!(body.matches(".o\"").count(), 801);
    }

    #[test]
    fn freestanding_link_keeps_short_argv_inline() {
        let temp = tempfile::tempdir().unwrap();
        let mut cmd = std::process::Command::new("clang");
        cmd.arg("-o").arg("k.elf").arg("a.o");
        let rsp = temp.path().join("freestanding_link.rsp");
        assert!(spill_args_to_response_file(&cmd, &rsp, false).unwrap().is_none());
        assert!(!rsp.exists());
    }

    #[test]
    fn freestanding_link_clang_spill_has_no_lld_quoting_flag() {
        let temp = tempfile::tempdir().unwrap();
        let mut cmd = std::process::Command::new("clang");
        for i in 0..2000 {
            cmd.arg(format!("obj_with_a_reasonably_long_name_{i:05}.o"));
        }
        let rsp = temp.path().join("freestanding_link.rsp");
        let spilled = spill_args_to_response_file(&cmd, &rsp, false).unwrap().unwrap();
        let args: Vec<String> = spilled.get_args().map(|a| a.to_string_lossy().into_owned()).collect();
        assert_eq!(args, vec![format!("@{}", rsp.display())]);
    }

    use crate::pipeline::native_project::tools::hosted_linux_cross_compiler;
    use simple_common::target::{Target, TargetArch, TargetOS};

    /// Fake llvm-mingw sysroot: every lib in one `<triple>/lib` dir, plus one
    /// lib only reachable through a second driver dir.
    fn fake_mingw_sysroot() -> (tempfile::TempDir, PathBuf, PathBuf) {
        let root = tempfile::tempdir().unwrap();
        let lib = root.path().join("aarch64-w64-mingw32").join("lib");
        let other = root.path().join("resource").join("lib");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::create_dir_all(&other).unwrap();
        for name in ["kernel32", "ws2_32", "ole32", "unwind", "mingw32", "mingwex", "msvcrt"] {
            std::fs::write(lib.join(format!("lib{name}.a")), b"!<arch>\n").unwrap();
        }
        std::fs::write(other.join("libspecial.a"), b"!<arch>\n").unwrap();
        (root, lib, other)
    }

    // Repro (2026-11-18, aarch64-pc-windows-gnullvm cross link): one driver
    // `-print-file-name` spawn per library made the link ~170 s slower.
    #[test]
    fn gnu_link_libraries_ask_driver_once_per_sysroot_dir() {
        let (_root, lib, other) = fake_mingw_sysroot();
        let mut calls = 0usize;
        let names = ["kernel32", "ws2_32", "ole32", "unwind", "mingw32", "mingwex", "msvcrt", "kernel32", "msvcrt"];
        let found = resolve_gnu_link_libraries(&names, &[], |file| {
            calls += 1;
            [lib.join(file), other.join(file)].into_iter().find(|p| p.is_file())
        });
        assert_eq!(calls, 1, "driver must be asked once, not once per library");
        let expected: Vec<PathBuf> = ["kernel32", "ws2_32", "ole32", "unwind", "mingw32", "mingwex", "msvcrt"]
            .iter()
            .map(|n| lib.join(format!("lib{n}.a")))
            .collect();
        assert_eq!(found, expected);
    }

    // Similar pattern: a lib outside the learned dir still reaches the driver,
    // and `-L` dirs keep precedence over driver-learned dirs.
    #[test]
    fn gnu_link_libraries_keep_l_dir_precedence_and_fall_back_to_driver() {
        let (_root, lib, other) = fake_mingw_sysroot();
        let user = tempfile::tempdir().unwrap();
        std::fs::write(user.path().join("libws2_32.a"), b"!<arch>\n").unwrap();
        let mut asked: Vec<String> = Vec::new();
        let found = resolve_gnu_link_libraries(
            &["kernel32", "ws2_32", "special", "missing"],
            &[user.path().to_path_buf()],
            |file| {
                asked.push(file.to_string());
                [lib.join(file), other.join(file)].into_iter().find(|p| p.is_file())
            },
        );
        assert_eq!(
            found,
            vec![lib.join("libkernel32.a"), user.path().join("libws2_32.a"), other.join("libspecial.a")]
        );
        assert_eq!(
            asked,
            vec!["libkernel32.a", "libspecial.a", "libmissing.a", "libmissing.dll.a"]
        );
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    #[test]
    fn in_process_elf_globals_match_nm_including_weak_undefined() {
        let dir = tempfile::tempdir().unwrap();
        let source = dir.path().join("symbols.c");
        let object = dir.path().join("symbols.o");
        std::fs::write(
            &source,
            "extern int required_missing(void);\n\
             extern int weak_missing(void) __attribute__((weak));\n\
             static int local_hidden(void) { return 3; }\n\
             int __module_init_fixture(void) { return local_hidden() + required_missing() +\n\
                 (weak_missing ? weak_missing() : 0); }\n",
        )
        .unwrap();
        assert!(std::process::Command::new("cc")
            .arg("-c")
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .status()
            .unwrap()
            .success());

        let output = nm_command().unwrap().arg("-g").arg(&object).output().unwrap();
        assert!(output.status.success());
        let nm_names: Vec<String> = String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|line| line.split_whitespace().last().map(str::to_string))
            .collect();
        let actual = NativeProjectBuilder::read_global_symbols(&object).unwrap();
        assert_eq!(actual, nm_names);
        assert!(actual.contains(&"__module_init_fixture".to_string()));
        assert!(!actual.contains(&"local_hidden".to_string()));

        let undefined = NativeProjectBuilder::read_undefined_symbol_set(&object).unwrap();
        assert!(undefined.contains("required_missing"));
        assert!(undefined.contains("weak_missing"));
        assert!(!undefined.contains("__module_init_fixture"));
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    #[test]
    fn defined_symbol_set_excludes_weak_undefined_references() {
        let dir = tempfile::tempdir().unwrap();
        let source = dir.path().join("weakref.c");
        let object = dir.path().join("weakref.o");
        std::fs::write(
            &source,
            "extern int weak_missing(void) __attribute__((weak));\n\
             extern int weak_data_missing __attribute__((weak));\n\
             int weak_defined(void) __attribute__((weak));\n\
             int weak_defined(void) { return 1; }\n\
             int strong_defined(void) { return weak_missing ? weak_missing() : weak_data_missing; }\n",
        )
        .unwrap();
        assert!(std::process::Command::new("cc")
            .arg("-c")
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .status()
            .unwrap()
            .success());
        let defined = NativeProjectBuilder::read_defined_symbol_set(&object).unwrap();
        assert!(defined.contains("strong_defined"));
        assert!(defined.contains("weak_defined"));
        // A weak undefined reference (nm `w`/`v`) is not a definition: counting
        // it made Stage4 request `__pthread_unwind_next` from the C capsule.
        assert!(!defined.contains("weak_missing"));
        assert!(!defined.contains("weak_data_missing"));
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    #[test]
    fn in_process_elf_reader_rejects_corruption_and_skips_archives() {
        let dir = tempfile::tempdir().unwrap();
        let corrupt = dir.path().join("corrupt.o");
        std::fs::write(&corrupt, b"\x7fELF\x02bad").unwrap();
        assert!(NativeProjectBuilder::read_global_symbols(&corrupt).is_err());
        assert!(NativeProjectBuilder::read_undefined_symbol_set(&corrupt).is_err());

        let archive = dir.path().join("runtime.a");
        std::fs::write(&archive, b"!<arch>\n").unwrap();
        assert!(read_elf_relocatable_globals(&archive).unwrap().is_none());
    }

    #[cfg(target_os = "windows")]
    #[test]
    fn in_process_coff_globals_match_nm_including_weak_external() {
        let dir = tempfile::tempdir().unwrap();
        let source = dir.path().join("symbols.c");
        let object = dir.path().join("symbols.o");
        std::fs::write(
            &source,
            "extern int required_missing(void);\n\
             extern int weak_missing(void) __attribute__((weak));\n\
             static int local_hidden(void) { return 3; }\n\
             int __module_init_fixture(void) { return local_hidden() + required_missing() +\n\
                 (weak_missing ? weak_missing() : 0); }\n",
        )
        .unwrap();
        let cc = std::env::var("CC").unwrap_or_else(|_| "clang-cl".to_string());
        let cc_norm = cc.replace('\\', "/");
        let cc_base = cc_norm.rsplit('/').next().unwrap_or(&cc).to_ascii_lowercase();
        let msvc_driver = matches!(cc_base.as_str(), "cl" | "cl.exe" | "clang-cl" | "clang-cl.exe");
        let mut cmd = std::process::Command::new(&cc);
        cmd.arg("-c").arg(&source);
        if msvc_driver {
            cmd.arg(format!("-Fo{}", object.display()));
        } else {
            cmd.arg("-o").arg(&object);
        }
        assert!(cmd.status().unwrap().success());
        assert!(read_coff_relocatable_globals(&object).unwrap().is_some());

        let output = nm_command().unwrap().arg("-g").arg(&object).output().unwrap();
        assert!(output.status.success());
        let nm_names: Vec<String> = String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|line| line.split_whitespace().last().map(str::to_string))
            .collect();
        let actual = NativeProjectBuilder::read_global_symbols(&object).unwrap();
        assert_eq!(actual, nm_names);
        assert!(actual.contains(&"__module_init_fixture".to_string()));
        assert!(!actual.contains(&"local_hidden".to_string()));

        let undefined = NativeProjectBuilder::read_undefined_symbol_set(&object).unwrap();
        assert!(undefined.contains("required_missing"));
        assert!(undefined.contains("weak_missing"));
        assert!(!undefined.contains("__module_init_fixture"));

        let archive = dir.path().join("runtime.lib");
        std::fs::write(&archive, b"!<arch>\n").unwrap();
        assert!(read_coff_relocatable_globals(&archive).unwrap().is_none());
    }

    #[cfg(unix)]
    #[test]
    fn failed_elf32_wrap_preserves_elf64_bytes_when_output_has_elf64_extension() {
        use std::os::unix::fs::PermissionsExt;

        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("kernel.elf64");
        let failing_objcopy = temp.path().join("objcopy-fail");
        let original = b"original-elf64-bytes\0\x7fELF";
        std::fs::write(&output, original).unwrap();
        std::fs::write(&failing_objcopy, "#!/bin/sh\nexit 9\n").unwrap();
        let mut permissions = std::fs::metadata(&failing_objcopy).unwrap().permissions();
        permissions.set_mode(0o700);
        std::fs::set_permissions(&failing_objcopy, permissions).unwrap();

        let error = wrap_elf32_multiboot(&output, failing_objcopy.to_str().unwrap()).unwrap_err();

        assert!(error.contains("objcopy exited with exit status: 9"));
        assert!(error.contains("preserved ELF64"));
        assert_eq!(std::fs::read(&output).unwrap(), original);
        let leftovers = std::fs::read_dir(temp.path())
            .unwrap()
            .filter_map(Result::ok)
            .filter(|entry| entry.file_name().to_string_lossy().contains(".elf64-wrap."))
            .count();
        assert_eq!(leftovers, 0);
    }

    #[test]
    fn linker_failure_diagnostics_preserve_both_streams() {
        let diagnostics = link_failure_output(
            b"fake.obj : error LNK2019: unresolved external symbol missing_provider\n",
            b"clang-cl: error: linker command failed\n",
        );
        assert!(diagnostics.contains("LNK2019: unresolved external symbol missing_provider"));
        assert!(diagnostics.contains("clang-cl: error: linker command failed"));
    }

    #[test]
    fn linker_flags_follow_target_flavor_not_compiler_probe() {
        assert!(simple_common::platform::cc_detect::is_msvc_target("clang-cl"));
        assert!(!uses_msvc_flags(LinkerFlavor::Gnu));
        assert!(uses_msvc_flags(LinkerFlavor::Msvc));
    }

    #[test]
    fn hosted_link_args_follow_cross_target_os() {
        let mingw = Target::parse("x86_64-pc-windows-gnu").unwrap();
        assert_eq!(mingw.os, TargetOS::Windows);
        assert!(hosted_elf_link_args(mingw, false).is_empty());
        assert!(!is_linux_link_target(mingw));

        let mingw_config = simple_common::platform::link_config::PlatformLinkConfig::for_target(&mingw);
        assert!(mingw_config.libraries.contains(&"ws2_32"));
        assert!(!mingw_config
            .unresolved_symbol_flags
            .contains(&"-Wl,--unresolved-symbols=ignore-all"));
        assert_eq!(
            generated_c_target_flag(mingw, "clang", None).as_deref(),
            Some("--target=x86_64-w64-windows-gnu")
        );
        let mingw32 = Target::parse("i686-pc-windows-gnu").unwrap();
        assert_eq!(
            generated_c_target_flag(mingw32, "clang", None).as_deref(),
            Some("--target=i686-w64-windows-gnu")
        );

        let linux = Target::parse("x86_64-unknown-linux-gnu").unwrap();
        assert_eq!(
            hosted_elf_link_args(linux, false),
            &["-no-pie", "-Wl,-z,muldefs"]
        );
        assert!(is_linux_link_target(linux));
        assert_eq!(
            generated_c_target_flag(linux, "clang", Some("riscv64-unknown-elf")).as_deref(),
            Some("--target=riscv64-unknown-elf")
        );
        assert_eq!(
            generated_c_target_flag(linux, "gcc", Some("riscv64-unknown-elf")),
            None
        );
    }

    #[test]
    fn clang_cl_retains_each_required_archive() {
        assert_eq!(
            clang_cl_whole_archive_arg(Path::new("simple_native_all.lib")),
            "/WHOLEARCHIVE:simple_native_all.lib"
        );
    }

    #[test]
    fn msvc_stub_fallback_link_args_are_single_lld_link_options() {
        let args = msvc_stub_fallback_link_args();
        assert_eq!(args, &["/FORCE:MULTIPLE"]);
        for arg in args {
            // lld-link reads a comma-joined /FORCE value as an input path.
            assert!(!arg.contains(','), "{arg} is not a single lld-link option");
            assert!(!arg.eq_ignore_ascii_case("/FORCE:UNRESOLVED"));
            assert!(!arg.eq_ignore_ascii_case("/FORCE"));
        }

        // The MSVC platform config contributes nothing before `/link`; the
        // GNU/MinGW/ELF/Mach-O spellings stay as they were.
        let msvc = Target::parse("x86_64-pc-windows-msvc").unwrap();
        let msvc_config = simple_common::platform::link_config::PlatformLinkConfig::for_target(&msvc);
        assert!(msvc_config.unresolved_symbol_flags.is_empty());
        let mingw_config = simple_common::platform::link_config::PlatformLinkConfig::windows_mingw();
        assert!(mingw_config
            .unresolved_symbol_flags
            .iter()
            .all(|flag| flag.starts_with("-Wl,")));
        let linux = Target::parse("x86_64-unknown-linux-gnu").unwrap();
        assert_eq!(
            simple_common::platform::link_config::PlatformLinkConfig::for_target(&linux).unresolved_symbol_flags,
            vec!["-Wl,--allow-multiple-definition", "-Wl,--unresolved-symbols=ignore-all"]
        );
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_native_all_link_args_dead_strip_and_retain_metal_support() {
        let mut command = std::process::Command::new(find_cxx_compiler());
        add_macos_base_link_args(&mut command).unwrap();
        add_macos_runtime_host_support(&mut command);
        let args = command
            .get_args()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect::<Vec<_>>();

        assert!(args.iter().any(|arg| arg == "-Wl,-dead_strip"));
        for flag in macos_optional_weak_runtime_hook_link_args() {
            assert!(args.iter().any(|arg| arg == &flag), "missing {flag}");
        }
        assert!(args.iter().any(|arg| arg == "-lc++"));
        for framework in ["Metal", "CoreVideo", "Carbon"] {
            assert!(args.windows(2).any(|pair| pair == ["-framework", framework]));
        }
    }

    #[test]
    fn macos_optional_weak_runtime_hooks_emit_macho_dynamic_lookup_flags() {
        assert_eq!(
            macos_optional_weak_runtime_hook_link_args(),
            vec![
                "-Wl,-U,_worker_loop_entry",
                "-Wl,-U,_simple_note_user_threads_started",
                "-Wl,-U,_spl_immortal_registry_freeze_for_fork_child_v1",
                "-Wl,-U,_rt_heap_set_external_ptr_checker",
            ]
        );
    }

    #[test]
    fn macos_core_runtime_archive_requires_host_framework_support() {
        assert!(macos_runtime_host_support_required(true, false, false));
        assert!(macos_runtime_host_support_required(false, true, false));
        assert!(macos_runtime_host_support_required(false, false, true));
        assert!(!macos_runtime_host_support_required(false, false, false));
    }

    #[test]
    fn hosted_linux_cross_compilers_select_gnu_toolchains() {
        // A target equal to the host is not a cross target and must yield
        // None (see `..._leave_host_and_freestanding_alone`); the expected
        // GNU toolchain applies only when the test host differs.
        let expect = |arch: TargetArch, cxx: bool, cross: &'static str| {
            let target = Target::new(arch, TargetOS::Linux);
            let want = if target.is_host() { None } else { Some(cross) };
            assert_eq!(hosted_linux_cross_compiler(target, cxx), want, "{arch:?} cxx={cxx}");
        };
        expect(TargetArch::Aarch64, false, "aarch64-linux-gnu-gcc");
        expect(TargetArch::Aarch64, true, "aarch64-linux-gnu-g++");
        expect(TargetArch::Riscv64, false, "riscv64-linux-gnu-gcc");
        expect(TargetArch::Riscv64, true, "riscv64-linux-gnu-g++");
        expect(TargetArch::Arm, false, "arm-linux-gnueabihf-gcc");
        expect(TargetArch::X86, false, "i686-linux-gnu-gcc");
    }

    #[test]
    fn hosted_linux_cross_compilers_leave_host_and_freestanding_alone() {
        assert_eq!(hosted_linux_cross_compiler(Target::host(), false), None);
        assert_eq!(
            hosted_linux_cross_compiler(Target::new(TargetArch::Aarch64, TargetOS::None), false),
            None
        );
    }

    #[test]
    fn generated_c_objects_target_hosted_cross_triples() {
        let x86_linux = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let arm_linux = Target::new(TargetArch::Aarch64, TargetOS::Linux);
        for (target, triple) in [(x86_linux, "x86_64-unknown-linux-gnu"), (arm_linux, "aarch64-unknown-linux-gnu")] {
            if target.is_host() {
                assert_eq!(generated_c_object_triple(target), None);
                continue;
            }
            assert_eq!(generated_c_object_triple(target), Some(triple));
            assert_eq!(
                generated_c_target_flag(target, "clang", generated_c_object_triple(target)),
                Some(format!("--target={triple}"))
            );
        }
        assert_eq!(
            generated_c_object_triple(Target::new(TargetArch::Riscv64, TargetOS::None)),
            Some("riscv64-unknown-elf")
        );
    }

    #[test]
    fn hosted_cross_runtime_requires_sysroot_or_gnu_driver() {
        use super::super::tools::hosted_cross_c_setup_with;
        let target = if Target::new(TargetArch::X86_64, TargetOS::Linux).is_host() {
            Target::new(TargetArch::Aarch64, TargetOS::Linux)
        } else {
            Target::new(TargetArch::X86_64, TargetOS::Linux)
        };
        let triple = generated_c_object_triple(target).unwrap();
        let err = hosted_cross_c_setup_with(target, |_| false, None).unwrap_err();
        assert!(err.contains("SIMPLE_CROSS_SYSROOT") && err.contains(triple), "{err}");
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().display().to_string();
        let (cc, flags) = hosted_cross_c_setup_with(target, |tool| tool == "clang", Some(root.clone()))
            .unwrap()
            .unwrap();
        assert_eq!(cc, "clang");
        assert_eq!(flags, vec![format!("--target={triple}"), format!("--sysroot={root}")]);
        if let Some(gnu) = super::super::tools::hosted_linux_cross_compiler(target, false) {
            assert!(hosted_cross_c_setup_with(target, |tool| tool == gnu, None).unwrap().is_none());
        }
    }

    #[test]
    fn freestanding_target_triple_keeps_none_and_simpleos_mappings() {
        assert_eq!(
            NativeProjectBuilder::freestanding_target_triple(Target::new(TargetArch::Riscv64, TargetOS::None)),
            Some("riscv64-unknown-elf")
        );
        assert_eq!(
            NativeProjectBuilder::freestanding_target_triple(Target::new(TargetArch::Aarch64, TargetOS::SimpleOS)),
            Some("aarch64-none-elf")
        );
        assert_eq!(
            NativeProjectBuilder::freestanding_target_triple(Target::new(TargetArch::Aarch64, TargetOS::Linux)),
            None
        );
    }

    #[cfg(target_os = "windows")]
    #[test]
    fn normalize_windows_pe_metadata_zeroes_timestamp_and_checksum() {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("test.exe");
        let mut bytes = vec![0u8; 512];
        bytes[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
        bytes[0x80..0x84].copy_from_slice(b"PE\0\0");
        bytes[0x88..0x8c].copy_from_slice(&0x12345678u32.to_le_bytes());
        bytes[0x80 + 24 + 64..0x80 + 24 + 68].copy_from_slice(&0x87654321u32.to_le_bytes());
        std::fs::write(&path, bytes).unwrap();

        normalize_windows_pe_metadata(&path).unwrap();

        let normalized = std::fs::read(&path).unwrap();
        assert_eq!(&normalized[0x88..0x8c], &[0, 0, 0, 0]);
        assert_eq!(&normalized[0x80 + 24 + 64..0x80 + 24 + 68], &[0, 0, 0, 0]);
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    #[test]
    fn write_linker_object_response_file_quotes_each_object_path() {
        let temp = tempfile::tempdir().unwrap();
        let object_paths = vec![
            temp.path().join("plain.o"),
            temp.path().join("with space.o"),
            temp.path().join("quote\"slash\\name.o"),
        ];

        let rsp_path = NativeProjectBuilder::write_linker_object_response_file(temp.path(), &object_paths).unwrap();
        let contents = std::fs::read_to_string(rsp_path).unwrap();

        assert_eq!(contents.lines().count(), object_paths.len());
        assert!(contents
            .lines()
            .all(|line| line.starts_with('"') && line.ends_with('"')));
        assert!(contents.contains(&NativeProjectBuilder::quote_linker_response_path(&object_paths[1])));
        assert!(contents.contains(&NativeProjectBuilder::quote_linker_response_path(&object_paths[2])));
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    #[test]
    fn write_linker_object_response_file_rejects_newlines() {
        let temp = tempfile::tempdir().unwrap();
        let object_paths = vec![PathBuf::from("bad\nname.o")];

        let err = NativeProjectBuilder::write_linker_object_response_file(temp.path(), &object_paths).unwrap_err();

        assert!(err.contains("unsupported newline"));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn core_lane_keeps_platform_libm() {
        assert!(simple_common::platform::link_config::PlatformLinkConfig::for_host()
            .libraries
            .contains(&"m"));
        assert!(!NativeProjectBuilder::should_omit_platform_library(
            "m", true, true, true
        ));
        assert!(NativeProjectBuilder::should_omit_platform_library(
            "unwind", true, false, false
        ));
        assert!(NativeProjectBuilder::should_omit_platform_library(
            "sqlite3", false, true, false
        ));
    }

    #[test]
    fn macos_core_lane_omits_zstd_when_not_required() {
        assert!(NativeProjectBuilder::should_omit_platform_library(
            "zstd", false, false, true
        ));
        assert!(!NativeProjectBuilder::should_omit_platform_library(
            "zstd", false, false, false
        ));
        assert!(!NativeProjectBuilder::should_omit_platform_library(
            "z", false, false, true
        ));
        assert!(NativeProjectBuilder::is_zstd_runtime_symbol("ZSTD_compress2"));
        assert!(NativeProjectBuilder::is_zstd_runtime_symbol("_ZSTD_decompress"));
        assert!(!NativeProjectBuilder::is_zstd_runtime_symbol("deflateInit_"));
    }

    #[test]
    fn macos_homebrew_prefix_resolves_from_llvm_and_env() {
        assert_eq!(
            NativeProjectBuilder::macos_homebrew_prefix_from_llvm_path("/Users/yoon/h/opt/llvm"),
            Some(PathBuf::from("/Users/yoon/h"))
        );
        assert_eq!(
            NativeProjectBuilder::macos_homebrew_prefix_from_llvm_path("/Users/yoon/h/opt/llvm@23/bin"),
            Some(PathBuf::from("/Users/yoon/h"))
        );
        assert_eq!(
            NativeProjectBuilder::macos_homebrew_prefix_from_llvm_path(
                "/Users/yoon/h/Cellar/llvm/23.1.8/lib/libLLVM.dylib"
            ),
            Some(PathBuf::from("/Users/yoon/h"))
        );
        assert_eq!(
            NativeProjectBuilder::macos_homebrew_prefix_from_llvm_path("/opt/llvm"),
            None
        );
        assert_eq!(
            NativeProjectBuilder::macos_homebrew_prefix_from_llvm_path("/Users/yoon/h/opt/llvm_custom"),
            None
        );
        assert_eq!(
            NativeProjectBuilder::macos_homebrew_prefix_from_llvm_path("relative/opt/llvm"),
            None
        );

        #[cfg(unix)]
        {
            let temp = tempfile::tempdir().unwrap();
            let brew = temp.path().join("h");
            let brew_lib = brew.join("lib");
            let brew_bin = brew.join("bin");
            let brew_llvm = brew.join("opt").join("llvm");
            let brew_cellar_bin = brew.join("Cellar").join("llvm").join("23.1.8").join("bin");
            std::fs::create_dir_all(&brew_lib).unwrap();
            std::fs::create_dir_all(&brew_bin).unwrap();
            std::fs::create_dir_all(&brew_llvm).unwrap();
            std::fs::create_dir_all(&brew_cellar_bin).unwrap();
            std::fs::write(brew_lib.join("libzstd.dylib"), b"").unwrap();

            let other = temp.path().join("other_prefix");
            let other_lib = other.join("lib");
            let other_bin = other.join("bin");
            std::fs::create_dir_all(&other_lib).unwrap();
            std::fs::create_dir_all(&other_bin).unwrap();
            std::fs::write(other_lib.join("libzstd.dylib"), b"").unwrap();

            let from_llvm = NativeProjectBuilder::macos_homebrew_library_search_paths(
                None,
                Some(brew_llvm.as_os_str()),
                None,
                None,
                None,
            );
            assert_eq!(from_llvm, vec![brew_lib.clone()]);

            let from_path = NativeProjectBuilder::macos_homebrew_library_search_paths(
                None,
                None,
                None,
                None,
                Some(brew_bin.as_os_str()),
            );
            assert_eq!(from_path, vec![brew_lib.clone()]);

            // Stage 3 `env -i` may pass only `<brew>/Cellar/llvm/<ver>/bin` in PATH
            // without `<brew>/bin`; Pass 1 must find `<brew>/lib` ahead of any
            // generic `<other>/bin` entry.
            let cellar_and_other = std::env::join_paths([&other_bin, &brew_cellar_bin]).unwrap();
            let from_cellar_path = NativeProjectBuilder::macos_homebrew_library_search_paths(
                None,
                None,
                None,
                None,
                Some(cellar_and_other.as_os_str()),
            );
            assert_eq!(from_cellar_path, vec![brew_lib.clone(), other_lib]);

            // Reject `/` and `/usr` parents even when `/bin` or `/usr/bin` is in PATH.
            let sys_paths = std::env::join_paths([Path::new("/bin"), Path::new("/usr/bin")]).unwrap();
            let from_sys_path = NativeProjectBuilder::macos_homebrew_library_search_paths(
                None,
                None,
                None,
                None,
                Some(sys_paths.as_os_str()),
            );
            assert!(!from_sys_path.contains(&PathBuf::from("/lib")));
            assert!(!from_sys_path.contains(&PathBuf::from("/usr/lib")));

            let deduped = NativeProjectBuilder::macos_homebrew_library_search_paths(
                Some(brew.as_os_str()),
                Some(brew_llvm.as_os_str()),
                None,
                None,
                Some(brew_bin.as_os_str()),
            );
            assert_eq!(deduped, vec![brew_lib]);
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn link_inputs_require_openssl_detects_https_probe_only_when_referenced() {
        let temp = tempfile::tempdir().unwrap();
        let plain_c = temp.path().join("plain.c");
        let https_c = temp.path().join("https.c");
        let plain_o = temp.path().join("plain.o");
        let https_o = temp.path().join("https.o");

        std::fs::write(&plain_c, "int plain(void) { return 1; }\n").unwrap();
        std::fs::write(
            &https_c,
            "extern long long rt_net_https_openssl_local_probe(void); long long httpsy(void) { return rt_net_https_openssl_local_probe(); }\n",
        )
        .unwrap();

        let plain_status = std::process::Command::new("cc")
            .args(["-c", "-O0"])
            .arg(&plain_c)
            .arg("-o")
            .arg(&plain_o)
            .status()
            .unwrap();
        assert!(plain_status.success());

        let https_status = std::process::Command::new("cc")
            .args(["-c", "-O0"])
            .arg(&https_c)
            .arg("-o")
            .arg(&https_o)
            .status()
            .unwrap();
        assert!(https_status.success());

        assert!(!NativeProjectBuilder::entry_objects_require_openssl(&[plain_o]).unwrap());
        assert!(NativeProjectBuilder::entry_objects_require_openssl(&[https_o]).unwrap());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn link_inputs_require_sqlite_detects_sqlite_runtime_symbols_only_when_referenced() {
        let temp = tempfile::tempdir().unwrap();
        let plain_c = temp.path().join("plain.c");
        let sqlite_c = temp.path().join("sqlite.c");
        let plain_o = temp.path().join("plain.o");
        let sqlite_o = temp.path().join("sqlite.o");

        std::fs::write(&plain_c, "int plain(void) { return 1; }\n").unwrap();
        std::fs::write(
            &sqlite_c,
            "extern long long rt_sqlite_open(void); long long db(void) { return rt_sqlite_open(); }\n",
        )
        .unwrap();

        let plain_status = std::process::Command::new("cc")
            .args(["-c", "-O0"])
            .arg(&plain_c)
            .arg("-o")
            .arg(&plain_o)
            .status()
            .unwrap();
        assert!(plain_status.success());

        let sqlite_status = std::process::Command::new("cc")
            .args(["-c", "-O0"])
            .arg(&sqlite_c)
            .arg("-o")
            .arg(&sqlite_o)
            .status()
            .unwrap();
        assert!(sqlite_status.success());

        assert!(!NativeProjectBuilder::entry_objects_require_sqlite(&[plain_o]).unwrap());
        assert!(NativeProjectBuilder::entry_objects_require_sqlite(&[sqlite_o]).unwrap());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn native_all_link_keeps_sqlite_library_only_for_unresolved_sqlite3_symbols() {
        let temp = tempfile::tempdir().unwrap();
        let compile = |name: &str, source: &str| {
            let c = temp.path().join(format!("{name}.c"));
            let o = temp.path().join(format!("{name}.o"));
            std::fs::write(&c, source).unwrap();
            let status = std::process::Command::new("clang")
                .args(["-c", "-O0"])
                .arg(&c)
                .arg("-o")
                .arg(&o)
                .status()
                .unwrap();
            assert!(status.success());
            o
        };
        // The embedded-engine mimic: rt_sqlite_* defined, no sqlite3_* at all.
        let mimic = compile(
            "mimic",
            "long long rt_sqlite_open(void) { return 1; }\nextern long long rt_sqlite_close(void); long long c(void) { return rt_sqlite_close(); }\n",
        );
        let external = compile(
            "external",
            "extern int sqlite3_open(void); long long rt_sqlite_open(void) { return sqlite3_open(); }\n",
        );
        let bundled = compile("bundled", "int sqlite3_open(void) { return 0; }\n");
        let archive = temp.path().join("libruntime.a");
        let status = std::process::Command::new("ar")
            .arg("rcs")
            .arg(&archive)
            .arg(&external)
            .status()
            .unwrap();
        assert!(status.success());

        assert!(!NativeProjectBuilder::link_inputs_reference_external_sqlite(&[mimic.clone()]));
        assert!(NativeProjectBuilder::link_inputs_reference_external_sqlite(&[mimic.clone(), external.clone()]));
        assert!(NativeProjectBuilder::link_inputs_reference_external_sqlite(&[mimic.clone(), archive.clone()]));
        // An input nm cannot read (truncated archive: nm exits non-zero) keeps
        // the library instead of reading as "no sqlite3_* references".
        let corrupt = temp.path().join("libcorrupt.a");
        std::fs::write(&corrupt, b"!<arch>\ntruncated").unwrap();
        assert!(NativeProjectBuilder::link_inputs_reference_external_sqlite(&[mimic.clone(), corrupt]));
        assert!(!NativeProjectBuilder::link_inputs_reference_external_sqlite(&[archive, bundled, mimic]));
    }

    #[test]
    fn main_stub_c_source_selects_strong_coff_entry_and_init_for_windows_gnu() {
        for triple in ["x86_64-pc-windows-gnu", "aarch64-pc-windows-gnullvm"] {
            let target = Target::parse(triple).unwrap();
            let code = NativeProjectBuilder::main_stub_c_source(target);
            assert!(code.contains("int spl_main(void);"), "{triple}: {code}");
            assert!(code.contains("void __simple_call_module_inits(void);"), "{triple}: {code}");
            assert!(code.contains("int r = spl_main();"), "{triple}: {code}");
            assert!(code.contains("__simple_call_module_inits();"), "{triple}: {code}");
            assert!(!code.contains("__attribute__((weak)) spl_main"), "{triple}: {code}");
            assert!(
                !code.contains("__attribute__((weak)) __simple_call_module_inits"),
                "{triple}: {code}"
            );
            assert!(!code.contains("/ALTERNATENAME:"), "{triple}: {code}");
        }

        let msvc = Target::parse("x86_64-pc-windows-msvc").unwrap();
        let msvc_code = NativeProjectBuilder::main_stub_c_source(msvc);
        assert!(msvc_code.contains("int wmain("));
        assert!(msvc_code.contains("/ALTERNATENAME:spl_main="));

        let linux = Target::parse("x86_64-unknown-linux-gnu").unwrap();
        let linux_code = NativeProjectBuilder::main_stub_c_source(linux);
        assert!(linux_code.contains("__attribute__((weak)) spl_main"));
        assert!(linux_code.contains("__attribute__((weak)) __simple_call_module_inits"));
        assert!(!linux_code.contains("_WIN32"));
    }

    #[test]
    fn windows_gnu_main_stub_extracts_entry_and_init_without_pulling_unused_host_members() {
        let clang_ok = std::process::Command::new("clang")
            .arg("--version")
            .output()
            .is_ok_and(|out| out.status.success());
        let lld_ok = std::process::Command::new("lld")
            .args(["-flavor", "gnu", "--version"])
            .output()
            .is_ok_and(|out| out.status.success());
        let Ok(ar_tool) = find_archive_tool() else {
            return;
        };
        if !clang_ok || !lld_ok || nm_command().is_err() {
            return;
        }

        let temp = tempfile::tempdir().unwrap();
        let target = Target::parse("x86_64-pc-windows-gnu").unwrap();
        let target_flag = windows_gnu_target_flag(target, "clang").unwrap();

        let main_c = temp.path().join("_main_stub.c");
        let main_o = temp.path().join("_main_stub.o");
        let init_c = temp.path().join("_init_all.c");
        let init_o = temp.path().join("_init_all.o");
        let entry_c = temp.path().join("entry.c");
        let entry_o = temp.path().join("entry.o");
        let host_c = temp.path().join("unused_host.c");
        let host_o = temp.path().join("unused_host.o");
        let rt_c = temp.path().join("rt.c");
        let rt_o = temp.path().join("rt.o");
        let objects_a = temp.path().join("libspl_objects.a");
        let exe = temp.path().join("probe.exe");

        std::fs::write(&main_c, NativeProjectBuilder::main_stub_c_source(target)).unwrap();
        std::fs::write(
            &init_c,
            "extern void __module_init_entry(void);\nvoid __simple_call_module_inits(void) { __module_init_entry(); }\n",
        )
        .unwrap();
        std::fs::write(
            &entry_c,
            "static int initialized = 0;\nvoid __module_init_entry(void) { initialized = 7; }\nint spl_main(void) { return initialized; }\n",
        )
        .unwrap();
        std::fs::write(
            &host_c,
            "extern int rt_host_only_missing(void);\nint unused_host_wrapper(void) { return rt_host_only_missing(); }\n",
        )
        .unwrap();
        std::fs::write(
            &rt_c,
            "void __main(void) {}\nvoid rt_set_args(int argc, char** argv) { (void)argc; (void)argv; }\nvoid __simple_runtime_init(void) {}\nvoid __simple_runtime_shutdown(void) {}\n",
        )
        .unwrap();

        for (src, obj) in [
            (&main_c, &main_o),
            (&init_c, &init_o),
            (&entry_c, &entry_o),
            (&host_c, &host_o),
            (&rt_c, &rt_o),
        ] {
            let status = std::process::Command::new("clang")
                .args([target_flag, "-c", "-Os", "-ffunction-sections", "-fdata-sections"])
                .arg(src)
                .arg("-o")
                .arg(obj)
                .status()
                .unwrap();
            assert!(status.success(), "clang failed for {}", src.display());
        }

        let ar_status = archive_create_command(&ar_tool, &objects_a, &[entry_o, host_o], false, false)
            .status()
            .unwrap();
        assert!(ar_status.success(), "archive creation failed");

        let link_status = std::process::Command::new("lld")
            .args(["-flavor", "gnu", "-m", "i386pep", "-e", "main"])
            .arg(&main_o)
            .arg(&init_o)
            .arg(&objects_a)
            .arg(&rt_o)
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap();
        assert!(
            link_status.success(),
            "lazy COFF link must extract spl_main and __module_init_entry without pulling unused_host"
        );

        let nm_out = nm_command().unwrap().arg("-g").arg(&exe).output().unwrap();
        assert!(nm_out.status.success());
        let symbols = String::from_utf8_lossy(&nm_out.stdout);
        assert!(
            symbols.lines().any(|line| line.contains(" T spl_main")),
            "spl_main must be linked as code, not zero weak fallback:\n{symbols}"
        );
        assert!(
            symbols.lines().any(|line| line.contains(" T __module_init_entry")),
            "__module_init_entry must be linked as code:\n{symbols}"
        );
        assert!(
            !symbols.contains("unused_host_wrapper"),
            "unused host archive member must not be extracted:\n{symbols}"
        );
    }

    #[test]
    fn order_module_init_symbols_skips_owned_dynamic_and_sorts_topologically() {
        let objects = vec![
            // Module `aaa` reads `zzz_val` defined in module `zzz`, and has its
            // own owner init + dynamic init (dynamic init must NOT be called
            // directly as well).
            vec![
                ("__module_init_aaa".to_string(), false),
                ("__module_init_aaa_dynamic".to_string(), false),
                ("__module_init_dynamic".to_string(), false),
                ("zzz_val".to_string(), true),
            ],
            // Module `zzz` defines `zzz_val` and has an optional declaration
            // init which is NOT called by `__module_init_zzz`.
            vec![
                ("__module_init_zzz".to_string(), false),
                ("__module_init_zzz_dynamic".to_string(), false),
                ("__module_init_zzz_dynamic_optional_00000001".to_string(), false),
                ("zzz_val".to_string(), false),
            ],
            // Standalone freestanding dynamic init with no owner init stays.
            vec![("__module_init_standalone_dynamic".to_string(), false)],
        ];
        let ordered = NativeProjectBuilder::order_module_init_symbols(&objects);
        assert_eq!(
            ordered,
            vec![
                "__module_init_standalone_dynamic",
                "__module_init_zzz",
                "__module_init_zzz_dynamic_optional_00000001",
                "__module_init_aaa",
            ]
        );
    }

    #[test]
    fn order_module_init_symbols_handles_cycles_deterministically() {
        let objects = vec![
            vec![
                ("__module_init_b".to_string(), false),
                ("sym_b".to_string(), false),
                ("sym_a".to_string(), true),
            ],
            vec![
                ("__module_init_a".to_string(), false),
                ("sym_a".to_string(), false),
                ("sym_b".to_string(), true),
            ],
        ];
        let ordered = NativeProjectBuilder::order_module_init_symbols(&objects);
        assert_eq!(ordered, vec!["__module_init_a", "__module_init_b"]);
    }

    #[test]
    fn order_module_init_symbols_preserves_dynamic_named_module_owner() {
        let objects = vec![
            // Module `doc_coverage_dynamic.spl` has an owner init ending in
            // `_dynamic` and its own inner `_dynamic_dynamic` initializer.
            vec![
                ("__module_init_doc_coverage_dynamic".to_string(), false),
                ("__module_init_doc_coverage_dynamic_dynamic".to_string(), false),
                ("__module_init_dynamic".to_string(), false),
            ],
            // Standalone `foo_dynamic.spl` with only its owner init stays.
            vec![("__module_init_foo_dynamic".to_string(), false)],
        ];
        let ordered = NativeProjectBuilder::order_module_init_symbols(&objects);
        assert_eq!(
            ordered,
            vec!["__module_init_doc_coverage_dynamic", "__module_init_foo_dynamic"]
        );
    }

    #[test]
    fn msvc_lld_link_flags_explicit_threads_and_bounds() {
        let (opt, threads) =
            msvc_lld_link_memory_and_thread_flags(2, true, true, Some("4"), false, false, None, &[]);
        assert_eq!(opt, Some("/OPT:REF,ICF"));
        assert_eq!(threads.as_deref(), Some("/threads:4"));

        // Explicit "0" opts out of thread capping (matches PR #21809 contract).
        let (_, threads_zero) =
            msvc_lld_link_memory_and_thread_flags(12, true, false, Some("0"), true, true, Some(8_388_608), &[]);
        assert_eq!(threads_zero, None);
        // Invalid values (>64, non-numeric) are ignored and fall back to defaults.
        let (_, threads_high) =
            msvc_lld_link_memory_and_thread_flags(4, true, false, Some("65"), false, false, None, &[]);
        assert_eq!(threads_high, None);
        let (_, threads_bad) =
            msvc_lld_link_memory_and_thread_flags(12, true, false, Some("abc"), false, false, None, &[]);
        assert_eq!(threads_bad.as_deref(), Some("/threads:2"));
    }

    #[test]
    fn msvc_lld_link_flags_low_mem_and_defaults() {
        // Low-memory single-worker or RSS cap <= 10 GiB defaults threads=1 and NOICF.
        let (opt_low, threads_low) = msvc_lld_link_memory_and_thread_flags(
            20,
            true,
            true,
            None,
            true,
            true,
            None,
            &[],
        );
        assert_eq!(opt_low, Some("/OPT:REF,NOICF"));
        assert_eq!(threads_low.as_deref(), Some("/threads:1"));

        let (opt_cap, threads_cap) = msvc_lld_link_memory_and_thread_flags(
            4,
            true,
            true,
            None,
            false,
            false,
            Some(10_485_760),
            &[],
        );
        assert_eq!(opt_cap, Some("/OPT:REF,NOICF"));
        assert_eq!(threads_cap.as_deref(), Some("/threads:1"));

        // Above 10 GiB cap: large link defaults to 2 threads with ICF, tiny link omits /threads:.
        let (opt_big, threads_big) = msvc_lld_link_memory_and_thread_flags(
            9,
            true,
            true,
            None,
            false,
            false,
            Some(10_485_761),
            &[],
        );
        assert_eq!(opt_big, Some("/OPT:REF,ICF"));
        assert_eq!(threads_big.as_deref(), Some("/threads:2"));

        let (opt_tiny, threads_tiny) = msvc_lld_link_memory_and_thread_flags(
            8,
            true,
            true,
            None,
            false,
            false,
            None,
            &[],
        );
        assert_eq!(opt_tiny, Some("/OPT:REF,ICF"));
        assert_eq!(threads_tiny, None);

        // Never emit /threads: when linker is not LLD (MSVC link.exe rejects /threads:).
        let (opt_link_exe, threads_link_exe) = msvc_lld_link_memory_and_thread_flags(
            20,
            false,
            true,
            Some("4"),
            false,
            false,
            None,
            &[],
        );
        assert_eq!(opt_link_exe, Some("/OPT:REF,ICF"));
        assert_eq!(threads_link_exe, None);
    }

    #[test]
    fn msvc_lld_link_flags_preserve_explicit_overrides() {
        let existing = vec![
            "\"/opt:noref\"".to_string(),
            "-THREADS:8".to_string(),
        ];
        let (opt, threads) = msvc_lld_link_memory_and_thread_flags(
            20,
            true,
            true,
            Some("2"),
            true,
            true,
            Some(8_388_608),
            &existing,
        );
        assert_eq!(opt, None);
        assert_eq!(threads, None);
    }

    #[test]
    fn msvc_lld_link_flags_low_mem_without_strip_emits_noicf() {
        let (opt, threads) = msvc_lld_link_memory_and_thread_flags(
            12,
            true,
            false,
            None,
            true,
            false,
            None,
            &[],
        );
        assert_eq!(opt, Some("/OPT:REF,NOICF"));
        assert_eq!(threads.as_deref(), Some("/threads:2"));

        let (opt_normal, _) = msvc_lld_link_memory_and_thread_flags(
            12,
            true,
            false,
            None,
            false,
            false,
            None,
            &[],
        );
        assert_eq!(opt_normal, None);
    }

    #[test]
    fn msvc_lld_link_default_clang_cl_detection_case_insensitive() {
        assert!(is_clang_cl_driver(true, "C:\\LLVM\\bin\\CLANG-CL.EXE"));
        assert!(is_clang_cl_driver(true, "C:/llvm/bin/clang-cl"));
        assert!(!is_clang_cl_driver(true, "C:\\clang-cl-dir\\cl.exe"));
        assert!(!is_clang_cl_driver(true, "C:\\VS\\bin\\cl.exe"));
        assert!(!is_clang_cl_driver(false, "clang-cl"));

        let is_lld_default = msvc_clang_cl_uses_lld(
            is_clang_cl_driver(true, "CLANG-CL.EXE"),
            None,
            vec!["-fuse-ld=lld".to_string()],
        );
        assert!(is_lld_default);
        let (_, threads) = msvc_lld_link_memory_and_thread_flags(
            12,
            is_lld_default,
            false,
            None,
            false,
            false,
            None,
            &[],
        );
        assert_eq!(threads.as_deref(), Some("/threads:2"));
    }
}
