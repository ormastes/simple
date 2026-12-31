//! Native project builder: compile all .spl files -> .o -> linked binary.
//!
//! Orchestrates the full native build pipeline:
//! 1. Discover .spl files in source directories
//! 2. Compile each file in parallel (Parse -> Mono -> HIR -> MIR -> Cranelift -> .o)
//! 3. Link all .o files into a native binary
//!
//! Supports incremental compilation via content-hash keyed .o cache,
//! and auto-detected linker selection via `LinkerBuilder`.

mod aggregate_layout;
mod archive;
mod config;
mod piped_observer;
mod compiler;
mod discovery;
pub(super) use discovery::{walk_ast_nodes, AstVisitor};
pub(crate) mod inline_asm_emit;
mod linker;
// Only the Linux Stage 4 link calls it; the tests run on every host.
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
mod live_projection;
mod linker_env;
/// Re-exported so `tests/simple_linker_preference.rs` can pin the
/// `SIMPLE_LINKER` alias contract. The crate's `--lib` test target does not
/// compile at present (three pre-existing errors in
/// `interpreter_extern/wsffi.rs`, `interpreter_extern/mod.rs` and
/// `native_project/tests.rs`), so a `#[cfg(test)]` module here would be a
/// check that can never run. An integration test builds the crate without
/// `cfg(test)` and therefore does run.
pub use linker::linker_alias;
mod imports;
mod mangle;
mod module_global_init;
mod stubs;
mod tools;
mod coff_partial_link;
mod coff_weak_projection;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod entry_closure_global_init_tests;
#[cfg(test)]
mod coalesce_array_tests;
#[cfg(test)]
mod object_cache_slice_tests;
#[cfg(test)]
mod cross_module_value_tests;

pub use config::*;
pub use compiler::*;
pub use linker::*;
pub use imports::*;
pub use tools::*;

use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use object::{Architecture, BinaryFormat, Object, ObjectKind};
use simple_parser::Parser;

use crate::optimizations::NativeOptimizationLevel;
use crate::security::build_security_inventory;
use crate::stdlib_variant::active_simd_tier_name;

/// Lift the Windows 260-character `MAX_PATH` limit for a filesystem path.
///
/// The native-incremental object cache nests several content-hash segments
/// (`compiler-tools/<phase>/<64-hex snapshot>/<64-hex runtime-identity>/
/// full-cli/objects/<16-hex>.o`), and a caller-supplied `--cache-dir` under a
/// long checkout root routinely pushes the final object path past 260
/// characters. Every ordinary Win32 file API (and `std::fs` on top of it)
/// enforces that limit unless the path uses the "verbatim" / extended-length
/// form `\\?\C:\...`, which also disables `.`/`..` and short-name
/// normalization — safe here because every path built under a cache
/// directory is already absolute and made only of literal hash/name
/// segments. Idempotent; a relative path is first resolved against the
/// current directory; a no-op on non-Windows targets, where the limit does
/// not exist.
///
/// See `doc/08_tracking/bug/windows_native_incremental_cache_persist_path_too_long_2026-09-24.md`.
#[cfg(windows)]
pub(crate) fn win_long_path(path: &Path) -> PathBuf {
    if path.as_os_str().to_string_lossy().starts_with(r"\\?\") {
        return path.to_path_buf();
    }
    // A verbatim prefix is only valid on a fully qualified path; `\\?\` in
    // front of a relative (`.simple\...`) or drive-relative (`\x`) path names
    // nothing. Resolve such input against the current directory first
    // (GetFullPathNameW) and leave it untouched if that fails.
    let absolute;
    let path = if path.is_absolute() {
        path
    } else {
        match std::path::absolute(path) {
            Ok(resolved) => {
                absolute = resolved;
                absolute.as_path()
            }
            Err(_) => return path.to_path_buf(),
        }
    };
    let raw = path.as_os_str().to_string_lossy();
    // The verbatim form is NOT normalized by Win32 the way an ordinary path
    // is: a forward slash inside it is a literal (invalid) filename
    // character, not a separator, and the API rejects the whole path
    // (ERROR_INVALID_NAME) instead of coping. Mixed separators are common
    // here even though every segment we join is backslash-joined, because
    // the base can arrive with forward slashes already baked in as literal
    // bytes of one component — a `--cache-dir` argument built by a shell
    // script (`D:/wk.../cache`), or this crate's own default
    // `project_root.join(".simple/native_cache")`, whose `.join` call adds
    // one real separator but does not rewrite the `/` already inside the
    // literal `".simple/native_cache"` argument. Normalize before deciding
    // whether the path is absolute or UNC, and before prefixing it.
    let raw = raw.replace('/', r"\");
    if let Some(rest) = raw.strip_prefix(r"\\") {
        // UNC path: `\\server\share\...` -> `\\?\UNC\server\share\...`.
        return PathBuf::from(format!(r"\\?\UNC\{rest}"));
    }
    PathBuf::from(format!(r"\\?\{raw}"))
}

#[cfg(not(windows))]
pub(crate) fn win_long_path(path: &Path) -> PathBuf {
    path.to_path_buf()
}

#[cfg(test)]
mod win_long_path_tests {
    use super::*;

    #[cfg(windows)]
    #[test]
    fn prefixes_a_long_absolute_drive_path() {
        let long = PathBuf::from(r"D:\wk\.simple\storage\build\bootstrap\compiler-tools\objects\deadbeefcafef00d.o");
        let out = win_long_path(&long);
        assert_eq!(out, PathBuf::from(format!(r"\\?\{}", long.display())));
    }

    #[cfg(windows)]
    #[test]
    fn is_idempotent_on_an_already_verbatim_path() {
        let verbatim = PathBuf::from(r"\\?\D:\wk\objects\abc.o");
        assert_eq!(win_long_path(&verbatim), verbatim);
    }

    #[cfg(windows)]
    #[test]
    fn prefixes_unc_paths_with_the_verbatim_unc_form() {
        let unc = PathBuf::from(r"\\build-server\share\objects\abc.o");
        assert_eq!(win_long_path(&unc), PathBuf::from(r"\\?\UNC\build-server\share\objects\abc.o"));
    }

    #[cfg(windows)]
    #[test]
    fn absolutizes_a_relative_path_before_prefixing() {
        // Never `\\?\` + a relative path: that names nothing to any Win32 API.
        let relative = PathBuf::from(".simple/storage/objects/abc.o");
        let expected = std::env::current_dir().unwrap().join(r".simple\storage\objects\abc.o");
        let out = win_long_path(&relative);
        assert_eq!(out, PathBuf::from(format!(r"\\?\{}", expected.display())));
        assert!(!out.to_string_lossy().starts_with(r"\\?\."));
    }

    #[cfg(windows)]
    #[test]
    fn external_tool_path_undoes_the_verbatim_prefix() {
        // llvm-nm rejects `\\?\` paths; tools must get the plain spelling.
        use super::tools::external_tool_path;
        let plain = PathBuf::from(r"D:\wk\cache\objects\abc.o");
        assert_eq!(external_tool_path(win_long_path(&plain)), plain);
        let unc = PathBuf::from(r"\\build-server\share\objects\abc.o");
        assert_eq!(external_tool_path(win_long_path(&unc)), unc);
        assert_eq!(external_tool_path(&plain), plain);
    }

    #[cfg(windows)]
    #[test]
    fn normalizes_embedded_forward_slashes_before_prefixing() {
        // Reproduces this crate's own default cache base: `project_root.join(
        // ".simple/native_cache")` leaves the literal `/` inside the joined
        // component untouched, so the resulting path mixes separators
        // (`C:\repo\.simple/native_cache`). A verbatim path containing `/` is
        // rejected outright by Win32 (ERROR_INVALID_NAME) instead of being
        // normalized, so this must come out all-backslash.
        let mixed = PathBuf::from("C:/repo").join(".simple/native_cache");
        assert_eq!(mixed.display().to_string(), r"C:/repo\.simple/native_cache");
        let out = win_long_path(&mixed);
        assert_eq!(out, PathBuf::from(r"\\?\C:\repo\.simple\native_cache"));
        assert!(
            !out.to_string_lossy().contains('/'),
            "verbatim path must not contain a forward slash: {}",
            out.display()
        );
    }

    #[cfg(not(windows))]
    #[test]
    fn is_a_no_op_off_windows() {
        let any = PathBuf::from("/tmp/wk/.simple/storage/build/bootstrap/compiler-tools/objects/deadbeefcafef00d.o");
        assert_eq!(win_long_path(&any), any);
    }
}

pub(crate) fn native_project_rust_trace_enabled() -> bool {
    matches!(
        std::env::var("SIMPLE_NATIVE_BUILD_RUST_TRACE").as_deref(),
        Ok("1") | Ok("true") | Ok("yes") | Ok("on")
    )
}

fn native_object_staging_dir(cache_base_dir: &Path, cache_dir: &Path) -> Result<tempfile::TempDir, String> {
    let staging_parent = cache_base_dir
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    std::fs::create_dir_all(staging_parent)
        .map_err(|e| format!("create native object staging parent {}: {e}", staging_parent.display()))?;
    std::fs::create_dir_all(cache_dir)
        .map_err(|e| format!("create native object cache {}: {e}", cache_dir.display()))?;
    cleanup_stale_native_object_staging_dirs(staging_parent, Duration::from_secs(24 * 60 * 60));
    tempfile::Builder::new()
        .prefix("native-objects-")
        .tempdir_in(staging_parent)
        .map_err(|e| format!("create native object staging in {}: {e}", staging_parent.display()))
}

fn cleanup_stale_native_object_staging_dirs(staging_parent: &Path, max_age: Duration) {
    let Ok(entries) = std::fs::read_dir(staging_parent) else {
        return;
    };
    let now = std::time::SystemTime::now();
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !name.starts_with("native-objects-") {
            continue;
        }
        let Ok(meta) = entry.metadata() else {
            continue;
        };
        if !meta.is_dir() {
            continue;
        }
        let Ok(modified) = meta.modified() else {
            continue;
        };
        if now.duration_since(modified).is_ok_and(|age| age > max_age) {
            let _ = std::fs::remove_dir_all(&path);
        }
    }
}

/// Read a cache entry only when it is a parseable relocatable object.
///
/// The key identifies build inputs; it does not make arbitrary payload bytes
/// trustworthy. Require the expected relocatable format and architecture.
/// Invalid entries are left in place: another builder may have atomically
/// published a valid object after our read, so unlinking here would race it.
fn expected_cached_object_identity() -> (Architecture, BinaryFormat) {
    object_identity_for_target(effective_target())
}

fn object_identity_for_target(target: simple_common::target::Target) -> (Architecture, BinaryFormat) {
    use simple_common::target::{TargetArch, TargetOS};
    let architecture = match target.arch {
        TargetArch::X86_64 => Architecture::X86_64,
        TargetArch::Aarch64 => Architecture::Aarch64,
        TargetArch::X86 => Architecture::I386,
        TargetArch::Arm => Architecture::Arm,
        TargetArch::Riscv64 => Architecture::Riscv64,
        TargetArch::Riscv32 => Architecture::Riscv32,
        TargetArch::Wasm32 => Architecture::Wasm32,
        TargetArch::Wasm64 => Architecture::Wasm64,
    };
    let format = match target.os {
        TargetOS::Windows => BinaryFormat::Coff,
        TargetOS::MacOS => BinaryFormat::MachO,
        TargetOS::Any if matches!(target.arch, TargetArch::Wasm32 | TargetArch::Wasm64) => BinaryFormat::Wasm,
        TargetOS::Any | TargetOS::Linux | TargetOS::FreeBSD | TargetOS::SimpleOS | TargetOS::None => BinaryFormat::Elf,
    };
    (architecture, format)
}

fn is_usable_cached_object_bytes(bytes: &[u8]) -> bool {
    let (expected_arch, expected_format) = expected_cached_object_identity();
    object::File::parse(bytes)
        .map(|object| {
            object.kind() == ObjectKind::Relocatable
                && object.architecture() == expected_arch
                && object.format() == expected_format
        })
        .unwrap_or(false)
}

#[cfg_attr(not(test), allow(dead_code))]
fn read_usable_cached_object(path: &Path) -> Option<Vec<u8>> {
    let Ok(bytes) = std::fs::read(path) else {
        return None;
    };
    is_usable_cached_object_bytes(bytes.as_slice()).then_some(bytes)
}

fn is_usable_cached_object(path: &Path) -> bool {
    let Ok(bytes) = std::fs::read(path) else {
        return false;
    };
    is_usable_cached_object_bytes(bytes.as_slice())
}

/// Initialize the rayon global thread pool with appropriate stack size and
/// thread count for compilation workloads.
///
/// Compilation threads need large stacks (16 MiB) because HIR lowering
/// and codegen can produce deep call stacks. Without this,
/// rayon's default 2 MiB stacks can overflow on complex modules.
///
/// The pool is initialized exactly once per process via `std::sync::Once`.
/// Subsequent calls are no-ops (safe for tests and repeated builds).
///
/// Thread count resolution order:
/// 1. `--low-memory` forces a single worker, full stop (highest priority: an
///    explicit memory-safety request must never be silently overridden).
/// 2. Explicit `num_threads` from `NativeBuildConfig` (`--threads`)
/// 3. `SIMPLE_BOOTSTRAP_THREADS` environment variable
/// 4. Backend-aware default: `available_parallelism()` (all cores) for
///    Cranelift, but clamped for LLVM (see `LLVM_DEFAULT_MAX_THREADS` below).
///
/// # Why LLVM gets a lower default
/// Each rayon worker that compiles with `--backend llvm` builds its own
/// independent `inkwell::Context` + `LlvmBackend` (see
/// `compile_file_to_object` in `codegen`-adjacent `compiler.rs`), which spins
/// up a full LLVM optimization pipeline per translation unit. LLVM's
/// per-translation-unit peak memory is routinely GB-scale for large/complex
/// modules, vs. Cranelift's much leaner tens-of-MB footprint for the same
/// input. Before this clamp, `num_threads` defaulted to
/// `available_parallelism()` (all host cores) for BOTH backends equally, so
/// on a 32-core box, 32 concurrent LLVM workers each peaking around 1.5-2 GB
/// multiplied straight into the 50-64 GB earlyoom kills observed on
/// `--backend llvm --mode one-binary` builds -- while the identical source
/// tree under `--backend cranelift --mode dynload` peaked around 1 GB,
/// because Cranelift's per-worker footprint stayed small even at full
/// parallelism. This is not a leak; it is unbounded worker-count x
/// per-worker-peak with no backend-aware ceiling.
const LLVM_DEFAULT_MAX_THREADS: usize = 4;

/// Pure thread-count resolution, factored out of `init_rayon_pool` so the
/// backend-aware clamp can be unit tested without touching the process-global
/// rayon pool (which can only be initialized once per test process).
///
/// `bootstrap_threads_env` is passed in (rather than read from the process
/// environment directly) so tests can exercise the `SIMPLE_BOOTSTRAP_THREADS`
/// branch deterministically.
pub(crate) fn resolve_num_threads(
    config: &NativeBuildConfig,
    available_cores: usize,
    bootstrap_threads_env: Option<usize>,
) -> usize {
    if config.low_memory {
        return 1;
    }
    if let Some(n) = config.num_threads {
        return n;
    }
    if let Some(n) = bootstrap_threads_env.filter(|&n| n > 0) {
        return n;
    }
    if config.backend == "llvm" {
        available_cores.min(LLVM_DEFAULT_MAX_THREADS)
    } else {
        available_cores
    }
}

fn init_rayon_pool(config: &NativeBuildConfig) {
    use std::sync::Once;
    static POOL_INIT: Once = Once::new();

    let available_cores = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let bootstrap_threads_env = std::env::var("SIMPLE_BOOTSTRAP_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok());
    let num_threads = resolve_num_threads(config, available_cores, bootstrap_threads_env);

    if config.verbose || std::env::var("SIMPLE_NATIVE_BUILD_TRACE").is_ok() {
        eprintln!(
            "[native-build] parallelism: {num_threads} worker(s) (backend={}, low_memory={})",
            config.backend, config.low_memory
        );
    }

    let stack_size = config.stack_size;

    POOL_INIT.call_once(|| {
        let result = rayon::ThreadPoolBuilder::new()
            .num_threads(num_threads)
            .stack_size(stack_size)
            .thread_name(|idx| format!("spl-compile-{}", idx))
            .build_global();
        if let Err(e) = result {
            // Pool was already initialized (e.g., by a test or library user).
            // This is not fatal — we just use whatever pool exists.
            eprintln!("[rayon] pool already initialized, using existing: {e}");
        }
    });
}

/// Safe canonicalize that avoids `libc::realpath` which segfaults in
/// self-hosted Cranelift-compiled binaries.  Falls back to manual
/// absolute-path resolution when the stdlib call fails or when running
/// in a self-hosted context.
pub(crate) fn safe_canonicalize(path: &Path) -> PathBuf {
    // Do NOT call std::fs::canonicalize -- it uses libc::realpath which
    // segfaults in self-hosted Cranelift-compiled binaries.
    // Manual absolute-path resolution instead:
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().unwrap_or_default().join(path)
    };
    // Resolve . and .. and symlinks
    let mut out = PathBuf::new();
    for comp in abs.components() {
        match comp {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            c => {
                out.push(c);
                if out.is_symlink() {
                    if let Ok(target) = std::fs::read_link(&out) {
                        let target = normalize_unix_style_target(target);
                        if target.is_absolute() {
                            out = target;
                        } else {
                            out.pop();
                            out.push(&target);
                        }
                    }
                }
            }
        }
    }
    out
}

/// Git-Bash/MSYS/Cygwin `ln -s` writes symlink targets in Unix form
/// (`/c/Users/...` or `/cygdrive/c/Users/...`). Windows `Path::is_absolute`
/// rejects those (no drive prefix), so safe_canonicalize used to push them as
/// relative components and produced a nonexistent path — which made
/// `deduplicate_for_compilation` keep every aliased source file twice (e.g.
/// `src/compiler/frontend` and `src/compiler/10.frontend`), and HIR then
/// rejected the dual-loaded modules with "invalid export origin". Translate
/// the leading `/X/` (or `/cygdrive/X/`) into `X:/` so dedup keys match.
#[cfg(windows)]
fn normalize_unix_style_target(target: PathBuf) -> PathBuf {
    let s = target.to_string_lossy().replace('\\', "/");
    let mut rest: Option<&str> = None;
    let mut drive: Option<char> = None;
    if let Some(tail) = s.strip_prefix("/cygdrive/") {
        let mut chars = tail.chars();
        if let Some(d) = chars.next() {
            if chars.next() == Some('/') {
                drive = Some(d);
                rest = Some(chars.as_str());
            }
        }
    } else if let Some(tail) = s.strip_prefix('/') {
        let mut chars = tail.chars();
        if let Some(d) = chars.next() {
            if chars.next() == Some('/') {
                drive = Some(d);
                rest = Some(chars.as_str());
            }
        }
    }
    match (drive, rest) {
        (Some(d), Some(r)) if d.is_ascii_alphabetic() => {
            PathBuf::from(format!("{}:/{}", d.to_ascii_uppercase(), r))
        }
        _ => target,
    }
}

#[cfg(not(windows))]
fn normalize_unix_style_target(target: PathBuf) -> PathBuf {
    target
}

/// CLI-provided runtime library directory override.
/// Set before building; read by `find_native_all_library()` and `find_runtime_library()`.
pub(crate) static RUNTIME_PATH_OVERRIDE: OnceLock<PathBuf> = OnceLock::new();

/// Set the runtime path override (called from CLI arg parsing).
pub fn set_runtime_path_override(path: PathBuf) {
    let _set_result = RUNTIME_PATH_OVERRIDE.set(path);
}

/// CLI-provided cross-compilation target override.
/// Set before building; read by `compile_file_to_object()` to select the right backend target.
static TARGET_OVERRIDE: OnceLock<simple_common::target::Target> = OnceLock::new();

/// Set the cross-compilation target override (called from CLI arg parsing).
///
/// Also exports `SIMPLE_NATIVE_BUILD_TARGET` for this process and every
/// worker child it spawns -- the same contract the pure-Simple native-build
/// CLI honours -- so the lexer's `@when` evaluation
/// (`simple_parser::cond_compile::default_target`) and every text-level strip
/// path select the `--target` branches, never the host's.
pub fn set_target_override(target: simple_common::target::Target) {
    if TARGET_OVERRIDE.set(target).is_err() {
        // First call wins (OnceLock). A long-lived host that asks for a
        // different target later must not end up with one target in the
        // backend and another in the lexer's environment.
        if TARGET_OVERRIDE.get() != Some(&target) {
            eprintln!(
                "warning: --target `{target}` ignored: this process already compiles for `{}`",
                TARGET_OVERRIDE.get().map(|t| t.to_string()).unwrap_or_default()
            );
        }
        return;
    }
    // Same names on every parse path of this process (lexer, text strip)...
    simple_parser::cond_compile::set_explicit_target(target.os.name(), target.arch.name());
    // ...and the triple for worker children, which re-derive the names.
    std::env::set_var("SIMPLE_NATIVE_BUILD_TARGET", target.to_string());
}

/// Get the effective compilation target: the `--target` override, else the
/// environment-driven default the lexer's `@when` evaluation uses
/// (`SIMPLE_TARGET_OS`/`SIMPLE_TARGET_ARCH` > `SIMPLE_NATIVE_BUILD_TARGET` >
/// host, see `simple_parser::cond_compile::default_target`), so the text-level
/// strip paths (discovery, import loader, parsed-source cache) select the same
/// branches as the lexer.
pub(crate) fn effective_target() -> simple_common::target::Target {
    TARGET_OVERRIDE.get().copied().unwrap_or_else(env_default_target)
}

fn env_default_target() -> simple_common::target::Target {
    use simple_common::target::{Target, TargetOS};
    let host = Target::host();
    let (os, arch) = simple_parser::cond_compile::default_target();
    let os = match os {
        "windows" => TargetOS::Windows,
        "linux" => TargetOS::Linux,
        "macos" => TargetOS::MacOS,
        "freebsd" => TargetOS::FreeBSD,
        "simpleos" => TargetOS::SimpleOS,
        "none" => TargetOS::None,
        other => {
            // `@when` selection itself is unaffected: it evaluates the
            // NAMES (`cfg_strip::cfg_target`). Only `Target`-typed consumers
            // (backend, `@cfg(<arch>)` strip) have to fall back, and say so.
            warn_unrepresentable("OS", other, host.os.name());
            host.os
        }
    };
    let arch = arch.parse().unwrap_or_else(|_| {
        warn_unrepresentable("architecture", arch, host.arch.name());
        host.arch
    });
    Target::new(arch, os)
}

fn warn_unrepresentable(kind: &str, requested: &str, fallback: &str) {
    static WARNED: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
    let key = format!("{kind}:{requested}");
    let mut warned = WARNED.lock().unwrap_or_else(|e| e.into_inner());
    if !warned.contains(&key) {
        warned.push(key);
        eprintln!(
            "warning: target {kind} `{requested}` (from SIMPLE_TARGET_*/SIMPLE_NATIVE_BUILD_TARGET) has no seed \
             backend target; `@when` still selects `{requested}` branches, but backend/`@cfg(arch)` \
             selection falls back to the host `{fallback}`"
        );
    }
}

/// Grouped duplicate struct definitions: bare type name → list of field-lists.
type DuplicateStructDefs = std::sync::Arc<std::collections::HashMap<String, Vec<Vec<(String, simple_parser::Type)>>>>;
/// Enum definitions: enum name → list of (variant name, optional payload types).
type EnumDefs = std::sync::Arc<std::collections::HashMap<String, Vec<(String, Option<Vec<simple_parser::Type>>)>>>;

/// Cross-module import resolution data shared across compilation units.
///
/// Groups the four `Arc`-wrapped maps that are always passed together during
/// parallel and sequential compilation of native projects.
#[derive(Clone)]
pub(crate) struct ModuleImports {
    /// Mangled symbols of inherited trait-default rows (`inherit_trait_defaults`).
    /// The HIR import loader registers a default's signature only for a
    /// `Type.method` this module binds to one of them.
    pub inherited_default_symbols: std::sync::Arc<std::collections::HashSet<String>>,
    /// Map from unmangled function name to its unique mangled name.
    pub import_map: std::sync::Arc<std::collections::HashMap<String, String>>,
    /// Set of function names that have multiple definitions (ambiguous).
    pub ambiguous_names: std::sync::Arc<std::collections::HashSet<String>>,
    /// Map from unmangled name to all mangled variants.
    pub runtime_shadow_exports: std::sync::Arc<std::collections::HashSet<String>>,
    pub all_mangled: std::sync::Arc<std::collections::HashMap<String, Vec<String>>>,
    /// Per-module re-export maps.
    pub re_exports: std::sync::Arc<std::collections::HashMap<String, std::collections::HashMap<String, String>>>,
    /// Project-wide trait implementations used to validate virtual dispatch.
    pub trait_impls: std::sync::Arc<std::collections::HashMap<String, Vec<String>>>,
    /// Every method name declared by any trait in the closure. A bare call to
    /// one of these that no linked object defines is an unresolved trait
    /// dispatch, never a nil stub.
    pub trait_method_names: std::sync::Arc<std::collections::HashSet<String>>,
    /// Collision-free `module_prefix__Type` owners that carry a vtable header.
    pub vtable_type_owners: std::sync::Arc<std::collections::HashSet<String>>,
    /// Qualified owner → externally linkable primary vtable symbol.
    pub vtable_symbols: std::sync::Arc<std::collections::HashMap<String, String>>,
    /// Trait-qualified vtable redirects across compilation units.
    pub vtable_trait_redirects: std::sync::Arc<std::collections::BTreeMap<String, Vec<(String, String)>>>,
    /// Canonical `module_prefix__Type` -> declared field layout.  This is the
    /// authoritative cross-module nominal-layout registry.
    pub struct_defs: std::sync::Arc<std::collections::HashMap<String, Vec<(String, simple_parser::Type)>>>,
    /// Bare type name -> canonical owner, only for names unique in this
    /// compilation closure.  Colliding bare names have no entry.
    pub unique_struct_owners: std::sync::Arc<std::collections::HashMap<String, String>>,
    /// Resolved declaration path -> canonical module-prefix owner.
    pub struct_module_owners: std::sync::Arc<std::collections::HashMap<std::path::PathBuf, String>>,
    /// Duplicate global struct/class definitions grouped by bare type name.
    /// Used only for bounded field-name disambiguation when `struct_defs`
    /// lost information due to same-name collisions across modules.
    pub duplicate_struct_defs: DuplicateStructDefs,
    /// Global enum definitions with payload field types.
    /// Shared across all compilation units. The HIR lowerer consumes this in
    /// `compile_file_to_object` to eagerly seed `module.types.name_to_id` and
    /// `globals` with real enum TypeIds for cross-module enum receivers
    /// (W15-H follow-up to W13-F: 29 stage4 sites where
    /// `expr/access.rs::lower_field_access` was emitting `Global(EnumName)`
    /// with `ty=ANY` because the enum reached the file via re-export but
    /// not via a direct `use` chain that triggered `preregister_imported_type_names`).
    pub enum_defs: EnumDefs,
    /// Bare enum names declared by several modules (merged `enum_defs` rows).
    pub duplicate_enum_names: std::sync::Arc<std::collections::HashSet<String>>,
    /// Mangled enum owner to stable dotted runtime identity.
    pub enum_runtime_names: std::sync::Arc<std::collections::HashMap<String, String>>,
    /// Set of mangled names that correspond to module-level data (`val`/`var`/
    /// `const`/`static`) rather than functions. Consulted by the cranelift
    /// backend so cross-module imported data constants are declared as
    /// `Linkage::Import` DATA (load value from memory) instead of being
    /// misrouted through the function-import fast path (which would return
    /// the symbol's address as the "value").
    pub data_exports: std::sync::Arc<std::collections::HashSet<String>>,
    /// Mangled symbols of module-level data globals (`ItemSummary::Data` only,
    /// excluding class/struct/enum type metadata).
    pub global_data_symbols: std::sync::Arc<std::collections::HashSet<String>>,
    /// Mangled symbols of free functions (`fn` and `extern fn`).
    pub free_fn_symbols: std::sync::Arc<std::collections::HashSet<String>>,
    /// Mangled symbols of `pub` free functions (`pub fn` / `pub extern fn`).
    pub public_fn_symbols: std::sync::Arc<std::collections::HashSet<String>>,
    /// Mangled function name → declared parameter count for cross-module free
    /// functions. Used to strip spurious nil receivers from module-qualified
    /// calls (see `ImportMapResult::fn_arities`).
    pub fn_arities: std::sync::Arc<std::collections::HashMap<String, usize>>,
    pub fn_return_types: std::sync::Arc<std::collections::HashMap<String, simple_parser::Type>>,
    pub borrowed_params: std::sync::Arc<crate::hir::lower::BorrowedParams>,
    pub readonly_params: std::sync::Arc<std::collections::HashMap<String, Vec<bool>>>,
    pub method_param_defaults: std::sync::Arc<std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>>>,
    /// When true, pass `struct_defs` to the HIR lowerer so cross-module field
    /// accesses (e.g. `fb_info.addr.addr`) can resolve to real FieldGet instructions
    /// instead of falling through to dynamic MethodCall (which becomes
    /// `rt_function_not_found`). Safe only when the compiled file set is small
    /// enough that the "most fields wins" ambiguity heuristic in
    /// `get_field_info` is unlikely to mis-resolve — currently set only for
    /// `--entry-closure` builds.
    /// Canonical `module_prefix__Type` -> declared field `= default` exprs
    /// (same owner keys as `struct_defs`).
    pub struct_field_defaults: std::sync::Arc<std::collections::HashMap<String, std::collections::HashMap<String, simple_parser::ast::Expr>>>,
    pub populate_global_struct_defs: bool,
    /// When true, pass `enum_defs` to the HIR lowerer so cross-module enum
    /// receivers (`TypeKind.Inferred`, `TokenKind.KwPub`, etc.) resolve via
    /// the enum-variant early-return in `expr/access.rs::lower_field_access`
    /// instead of falling through to the field-access fallback that emits
    /// `Cannot infer field type` (W13-F class 1, fixed in W15-H).
    /// Always-on for both bootstrap and non-bootstrap builds — populating
    /// this map only adds enum names to the type registry of files that
    /// don't already have them; existing local definitions (registered in
    /// Pass 0 of `module_pass.rs::lower_module`) take precedence.
    pub populate_global_enum_defs: bool,
}

/// Configuration for native project builds.
#[derive(Debug, Clone)]
pub struct NativeBuildConfig {
    /// Per-file compilation timeout in seconds.
    pub file_timeout: u64,
    /// Stack size per compilation thread (also applied to rayon pool workers).
    /// Monomorphization and HIR lowering can produce deep call stacks,
    /// requiring 16 MiB or more per thread.
    pub stack_size: usize,
    /// Whether to use parallel compilation.
    pub parallel: bool,
    /// Strip symbols from output binary.
    pub strip: bool,
    /// Verbose output.
    pub verbose: bool,
    /// Number of threads (None = all available).
    pub num_threads: Option<usize>,
    /// Enable incremental compilation (default: true).
    pub incremental: bool,
    /// Cache directory for incremental builds (default: .simple/native_cache).
    pub cache_dir: Option<PathBuf>,
    /// Force clean rebuild (delete cache before building).
    pub clean: bool,
    /// Disable name mangling for cross-module resolution (default: false = mangling enabled).
    pub no_mangle: bool,
    /// Codegen backend: "cranelift" (default) or "llvm".
    /// LLVM produces correct cross-module struct field access; Cranelift has
    /// a known FieldGet offset bug for fields at byte_offset > 0.
    pub backend: String,
    /// Explicit runtime library directory (overrides env var and auto-discovery).
    pub runtime_path: Option<PathBuf>,
    /// Runtime bundle selection: "auto", "simple-core", the bootstrap
    /// fallback "core-c-bootstrap" (legacy aliases: "runtime"/"core"/"core_c"),
    /// or the explicit hosted lane ("hosted"/"rust-hosted"/"all" aliases).
    pub runtime_bundle: String,
    /// Discover files from the explicit entrypoint's reachable import closure.
    pub entry_closure: bool,
    /// Cross-compilation target (e.g. "riscv32-unknown-none"). None = host.
    pub target: Option<simple_common::target::Target>,
    /// Linker script path for freestanding/OS targets.
    pub linker_script: Option<PathBuf>,
    /// Optimization profile for native executable builds.
    pub opt_level: NativeOptimizationLevel,
    /// Emit a static archive from compiled Simple objects instead of linking
    /// an executable.
    pub emit_archive: bool,
    /// Opt-in safe incremental object reuse (SIMPLE_NATIVE_INCREMENTAL=1).
    ///
    /// When set, every per-module object cache key additionally folds in a
    /// `global_build_fingerprint` (opt-level, entry-closure flag, target triple,
    /// linker-script content, and an order-independent hash of ALL cross-module
    /// codegen inputs — struct/enum layouts, trait impls, import map, exported
    /// signatures). This closes the stale-hit hazard where entry-closure /
    /// global-def population makes one module's object bytes depend on another
    /// module's type layout: a struct change in module A then invalidates the
    /// whole per-module cache instead of silently reusing a stale object for
    /// module B. Default false preserves the legacy content-only key.
    pub incremental_hardening: bool,
    /// M4 (LLVM mem-infra lane): enable AddressSanitizer instrumentation.
    /// `--sanitize` / `--mem-infra=asan` on the CLI. Only takes effect on
    /// `backend == "llvm"` (the capability matrix's own scoping —
    /// `src/lib/common/mem_infra/config.spl`); exported as `SIMPLE_MEM_ASAN=1`
    /// for the LLVM backend (`codegen/llvm/backend_core.rs::llvm_asan_enabled`)
    /// and threaded to the linker (`linker.rs::link_objects`) to link
    /// `libclang_rt.asan`. See
    /// `doc/05_design/compiler/backend/m4_llvm_mem_infra_design.md`.
    pub sanitize: bool,
    /// M4 (LLVM mem-infra lane): enable MemProfiler heap-allocation-profiling
    /// instrumentation. `--memprof` / `--mem-infra=memprof` on the CLI. Only
    /// takes effect on `backend == "llvm"` (the capability matrix's own
    /// scoping — `src/lib/common/mem_infra/config.spl`); exported as
    /// `SIMPLE_MEM_MEMPROF=1` for the LLVM backend
    /// (`codegen/llvm/backend_core.rs::llvm_memprof_enabled`) and threaded to
    /// the linker (`linker.rs::link_objects`) to link the memprof runtime via
    /// `-fmemory-profile`. Unlike `sanitize`, this has no `--sanitize`-style
    /// alias — memprof is a profiler, not a "sanitize" in clang's sense. See
    /// `doc/05_design/compiler/backend/m4_llvm_mem_infra_design.md`.
    pub memprof: bool,
    /// Force conservative (memory-safe) compilation parallelism regardless of
    /// backend or host core count. Overrides the LLVM default-parallelism
    /// clamp below with an even tighter single-worker bound. See
    /// `init_rayon_pool` for why this exists: each parallel worker owns an
    /// independent LLVM `Context` + optimization pipeline, whose peak memory
    /// is far larger than Cranelift's, so unclamped `available_parallelism()`
    /// (the previous default) multiplies that peak by the host core count —
    /// this is what produced the 50-64 GB earlyoom kills on a 32-core box.
    pub low_memory: bool,
}

/// Per-file budget shared by every native-build entrypoint.
///
/// Export-heavy compiler facades are deliberately compiled before parallel
/// fanout, but still need more than 60 seconds when their cache entry is cold.
pub const DEFAULT_NATIVE_FILE_TIMEOUT_SECS: u64 = 300;

impl Default for NativeBuildConfig {
    fn default() -> Self {
        Self {
            // Large legitimate files (3000+-line controllers, big re-export hubs)
            // need more than 60s for full parse->lowering->codegen; they compile
            // fine, just slowly. Raised to avoid spurious bootstrap aborts.
            file_timeout: DEFAULT_NATIVE_FILE_TIMEOUT_SECS,
            stack_size: 16 * 1024 * 1024,
            parallel: true,
            strip: false,
            verbose: false,
            num_threads: None,
            incremental: true,
            cache_dir: None,
            clean: false,
            no_mangle: false,
            // Cranelift owns the qualified native object/vtable ABI. LLVM
            // remains explicit until it implements equivalent layout and
            // external-vtable relocation support.
            backend: "cranelift".to_string(),
            runtime_path: None,
            runtime_bundle: "auto".to_string(),
            entry_closure: false,
            target: None,
            linker_script: None,
            opt_level: NativeOptimizationLevel::default_for_native_executable(),
            emit_archive: false,
            incremental_hardening: false,
            sanitize: false,
            memprof: false,
            low_memory: false,
        }
    }
}

/// Result of a native build.
#[derive(Debug)]
pub struct NativeBuildResult {
    /// Output binary path.
    pub output: PathBuf,
    /// Number of files compiled successfully.
    pub compiled: usize,
    /// Number of files that failed.
    pub failed: usize,
    /// Number of files served from cache.
    pub cached: usize,
    /// Total compilation time.
    pub compile_time: Duration,
    /// Link time.
    pub link_time: Duration,
    /// Output binary size in bytes.
    pub binary_size: u64,
    /// Files that failed with their error messages.
    pub failures: Vec<(PathBuf, String)>,
}

/// Builder for compiling a Simple project to a native binary.
pub struct NativeProjectBuilder {
    /// Source directories to scan for .spl files.
    pub(crate) source_dirs: Vec<PathBuf>,
    /// Project root directory.
    pub(crate) project_root: PathBuf,
    /// Source root for module prefix computation (typically project_root/src).
    pub(crate) source_root: PathBuf,
    /// Output binary path.
    pub(crate) output: PathBuf,
    /// Build configuration.
    pub(crate) config: NativeBuildConfig,
    /// Entry file whose `main` becomes `spl_main` (the program entry point).
    pub(crate) entry_file: Option<PathBuf>,
    piped_observer: piped_observer::PipedObserverSelection,
}

impl NativeProjectBuilder {
    /// Create a new builder.
    #[must_use]
    pub fn new(project_root: PathBuf, output: PathBuf) -> Self {
        // Skip canonicalize -- it segfaults in self-hosted binaries (Cranelift/libc interaction)
        let project_root = if project_root.is_absolute() {
            project_root
        } else {
            std::env::current_dir().unwrap_or_default().join(&project_root)
        };
        let source_root = project_root.join("src");
        Self {
            source_dirs: vec![],
            project_root,
            source_root,
            output,
            config: NativeBuildConfig::default(),
            entry_file: None,
            piped_observer: piped_observer::PipedObserverSelection::CoreC,
        }
    }

    /// Add a source directory to scan.
    /// Preserves the logical path so symlinked source roots keep their module prefix.
    #[must_use]
    pub fn source_dir(mut self, dir: PathBuf) -> Self {
        let absolute = if dir.is_absolute() {
            dir
        } else {
            self.project_root.join(dir)
        };
        self.source_dirs.push(absolute);
        self
    }

    /// Set build configuration.
    #[must_use]
    pub fn config(mut self, config: NativeBuildConfig) -> Self {
        self.config = config;
        self
    }

    /// Set verbose mode.
    #[must_use]
    pub fn verbose(mut self, v: bool) -> Self {
        self.config.verbose = v;
        self
    }

    /// Set strip mode.
    #[must_use]
    pub fn strip(mut self, s: bool) -> Self {
        self.config.strip = s;
        self
    }

    /// Set number of threads.
    #[must_use]
    pub fn threads(mut self, n: usize) -> Self {
        self.config.num_threads = Some(n);
        self
    }

    /// Set per-file timeout.
    #[must_use]
    pub fn timeout(mut self, secs: u64) -> Self {
        self.config.file_timeout = secs;
        self
    }

    /// Set the entry file whose `main` function becomes the program entry point (`spl_main`).
    #[must_use]
    pub fn entry_file(mut self, path: PathBuf) -> Self {
        self.entry_file = Some(safe_canonicalize(&path));
        self
    }

    /// Resolve the configured cache root before target isolation.
    pub(crate) fn cache_base_dir(&self) -> PathBuf {
        let base = self
            .config
            .cache_dir
            .clone()
            .unwrap_or_else(|| self.project_root.join(".simple/native_cache"));
        // Applied at the root of the cache path, not at each join site, so
        // every path built from it (objects dir, per-module cache files, the
        // incremental manifest, the staging tempdir) inherits the
        // extended-length form automatically.
        win_long_path(&base)
    }

    /// Resolve the effective cache directory, including a cross-target triple.
    pub(crate) fn cache_dir(&self) -> PathBuf {
        let base = self.cache_base_dir();
        let target = effective_target();
        let targeted = if target.is_host() {
            base
        } else {
            base.join(target.triple_str())
        };
        // Per-lane private cache: entries are reachable only inside their own
        // (compiler identity, lane) scope, so a phase-2 lane's objects can never
        // be named — let alone hit — by a phase-3 lane sharing --cache-dir.
        let scoped = targeted.join(cache_scope_segment());
        write_cache_scope_marker(&scoped);
        scoped
    }

    pub(crate) fn effective_source_root_for(&self, path: &Path) -> PathBuf {
        let canonical_path = safe_canonicalize(path);
        let mut best: Option<PathBuf> = None;
        let mut best_depth = 0usize;
        let mut valid_dirs: Vec<PathBuf> = Vec::new();
        for dir in &self.source_dirs {
            let canonical_dir = safe_canonicalize(dir);
            if !canonical_dir.is_dir() {
                continue;
            }
            valid_dirs.push(canonical_dir.clone());
            if canonical_path.starts_with(&canonical_dir) {
                let depth = canonical_dir.components().count();
                if depth > best_depth {
                    best_depth = depth;
                    best = Some(canonical_dir);
                }
            }
        }
        // Multiple sibling `--source` roots (e.g. `src/app` + `src/compiler`) must not
        // each relativize a file against itself: that discards the very segment
        // (`app` vs `compiler`) that distinguishes them, so `src/app/__init__.spl`
        // and `src/compiler/__init__.spl` both sanitize to the same `__init__`
        // module name. When more than one configured source dir is real, relativize
        // against their common ancestor instead, so that distinguishing segment
        // survives. Single-root configurations are unaffected (valid_dirs.len() <= 1
        // always keeps the prior per-file "deepest match" behavior).
        if best.is_some() && valid_dirs.len() > 1 {
            if let Some(ancestor) = common_ancestor_of_dirs(&valid_dirs) {
                return ancestor;
            }
        }
        best.unwrap_or_else(|| self.source_root.clone())
    }

    pub(crate) fn effective_source_root(&self) -> PathBuf {
        if let Some(entry_file) = &self.entry_file {
            return self.effective_source_root_for(entry_file);
        }
        self.source_dirs
            .first()
            .map(|dir| safe_canonicalize(dir))
            .unwrap_or_else(|| self.source_root.clone())
    }

    /// Build the project.
    ///
    /// # Errors
    ///
    /// Returns an error when file discovery, source loading, incremental cache
    /// setup, compilation, or linking fails.
    pub fn build(mut self) -> Result<NativeBuildResult, String> {
        self.validate_piped_observer_lane()?;
        if let Ok(backend) = std::env::var("SIMPLE_BACKEND") {
            if !matches!(backend.as_str(), "llvm" | "cranelift") {
                return Err(format!(
                    "invalid SIMPLE_BACKEND '{}', expected llvm or cranelift",
                    backend
                ));
            }
            self.config.backend = backend;
        }
        #[cfg(not(feature = "llvm"))]
        if self.config.backend == "llvm" {
            // Fail once, up front, with an actionable message. Without this the
            // same "'llvm' feature not enabled" error is reported once per
            // source file (1,366 identical lines on a bootstrap stage build).
            return Err(
                "LLVM backend requested but this binary was built without the 'llvm' cargo feature; \
                 rebuild it with --features llvm, or pass --backend=cranelift"
                    .to_string(),
            );
        }
        if self
            .config
            .target
            .is_some_and(|target| target.os == simple_common::target::TargetOS::FreeBSD && !target.is_host())
        {
            return Err("cross-target FreeBSD executable and archive builds are unsupported without a FreeBSD toolchain and sysroot; build on FreeBSD or emit an object instead".to_string());
        }

        crate::codegen::inline_asm::clear_inline_asm_blocks();

        let rust_trace = native_project_rust_trace_enabled();
        if rust_trace {
            eprintln!("[native-rust-trace] builder start:");
            eprintln!("  project_root={}", self.project_root.display());
            eprintln!("  source_root={}", self.source_root.display());
            eprintln!(
                "  source_dirs={}",
                self.source_dirs
                    .iter()
                    .map(|p| p.display().to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            eprintln!(
                "  entry_file={}",
                self.entry_file
                    .as_ref()
                    .map_or("<none>".to_string(), |p| p.display().to_string())
            );
            eprintln!("  entry_closure={}", self.config.entry_closure);
            eprintln!("  cache_dir={}", self.cache_dir().display());
        }

        // 0. Initialize rayon thread pool with compilation-appropriate stack
        //    size and thread count. This must happen before any par_iter usage.
        if self.config.parallel {
            init_rayon_pool(&self.config);
        }

        // 1. Discover files
        let step_start = Instant::now();
        let (files, file_sources) = if self.config.entry_closure {
            let entry_file = self
                .entry_file
                .as_ref()
                .ok_or_else(|| "entry-closure requires --entry".to_string())?;
            let file_sources = self.discover_reachable_files_with_sources(entry_file)?;
            let files = file_sources.iter().map(|(path, _)| path.clone()).collect();
            (files, file_sources)
        } else {
            let files = self.discover_files()?;
            let mut file_sources = Vec::with_capacity(files.len());
            for path in &files {
                let mut source = std::fs::read_to_string(path)
                    .map_err(|e| (path.clone(), format!("read: {e}")))
                    .map_err(|(p, m)| format!("{}: {}", p.display(), m))?;
                // Normalize CRLF -> LF for cross-platform compatibility
                if source.contains('\r') {
                    source = source.replace('\r', "");
                }
                file_sources.push((path.clone(), source));
            }
            (files, file_sources)
        };
        if files.is_empty() {
            return Err("No .spl files found in source directories".to_string());
        }

        // Reject normalized-name collisions before clean/cache/staging can mutate state.
        let compile_indices: std::collections::HashSet<usize> = if self.config.entry_closure {
            (0..files.len()).collect()
        } else {
            Self::deduplicate_for_compilation(&files).into_iter().collect()
        };
        let mut module_paths: std::collections::HashMap<String, PathBuf> = std::collections::HashMap::new();
        for (i, (path, _)) in file_sources.iter().enumerate() {
            if !compile_indices.contains(&i) {
                continue;
            }
            let root = self.effective_source_root_for(path);
            let prefix = crate::codegen::common_backend::module_prefix_from_path(path, &root);
            let canonical_path = safe_canonicalize(path);
            if let Some(first) = module_paths.get(&prefix) {
                if first != &canonical_path {
                    return Err(format!(
                        "native module name collision after path sanitization: '{}' and '{}' both map to '{}'; rename one file or directory",
                        first.display(),
                        canonical_path.display(),
                        prefix
                    ));
                }
            } else {
                module_paths.insert(prefix, canonical_path);
            }
        }

        if rust_trace {
            eprintln!(
                "[native-rust-trace] step 1 discover: {} file(s) in {:.3}s",
                files.len(),
                step_start.elapsed().as_secs_f64()
            );
            for (idx, path) in files.iter().take(12).enumerate() {
                eprintln!("  discovered[{idx}]={}", path.display());
            }
            if files.len() > 12 {
                eprintln!("  discovered_more={}", files.len() - 12);
            }
        }
        if let Ok(list_path) = std::env::var("SIMPLE_DEBUG_DISCOVERY_LIST") {
            // Full ordered discovery list, one path per line: discovery order
            // feeds cache keys and link order, so this is the artifact to diff
            // when touching the discovery walk.
            let listing: String = files.iter().map(|p| format!("{}\n", p.display())).collect();
            if let Err(e) = std::fs::write(&list_path, listing) {
                eprintln!("warning: could not write SIMPLE_DEBUG_DISCOVERY_LIST {list_path}: {e}");
            }
        }
        if self.config.verbose {
            eprintln!("Found {0} .spl files", files.len());
        }

        // 2. Set up incremental state
        let step_start = Instant::now();
        let cache_base_dir = self.cache_base_dir();
        let cache_dir = self.cache_dir();
        let objects_dir = cache_dir.join("objects");

        if self.config.clean {
            if self.config.verbose {
                eprintln!(
                    "Clean build: removing cache at {cache_dir_display}",
                    cache_dir_display = cache_dir.display()
                );
            }
            let _remove_cache_result = std::fs::remove_dir_all(&cache_dir);
        }

        let use_incremental = self.config.incremental && !self.config.clean;
        if use_incremental {
            std::fs::create_dir_all(&objects_dir).map_err(|e| format!("create cache dir: {e}"))?;
        }

        if rust_trace {
            eprintln!(
                "[native-rust-trace] step 2 incremental state: {:.3}s",
                step_start.elapsed().as_secs_f64()
            );
        }

        // 3. Stage .o files beside the cache so system-temp and cache cleanup cannot remove them.
        let step_start = Instant::now();
        let mut temp_dir = Some(native_object_staging_dir(&cache_base_dir, &cache_dir)?);
        let temp_dir_path = temp_dir
            .as_ref()
            .map(|dir| dir.path().to_path_buf())
            .ok_or_else(|| "tempdir unexpectedly missing".to_string())?;

        if rust_trace {
            eprintln!(
                "[native-rust-trace] step 3 stage dir: {:.3}s",
                step_start.elapsed().as_secs_f64()
            );
        }

        // 4. Read all source files and determine dirty set
        let step_start = Instant::now();
        // 4b. Discovery phase (hoisted above the dirty-set determination so the
        // opt-in safe-incremental object cache key can fold in every cross-module
        // codegen input): build the import map for cross-module function
        // resolution, and, when the safe-incremental path is active, fingerprint
        // the closure's global type layout / signatures from the same result.
        let incr_hardening = incremental_hardening_requested(self.config.incremental_hardening);
        let mut layout_fp: u64 = 0;
        // Per-module dependency slices over the same import-map result; `None`
        // (digest 0) when the cache is off or no cross-module state is injected.
        let mut slice_index: Option<InterfaceSliceIndex> = None;
        let result = build_import_map(&file_sources, &self.source_dirs, &self.source_root);
        if rust_trace {
            eprintln!(
                "[native-rust-trace] step 4b build_import_map: {:.3}s",
                step_start.elapsed().as_secs_f64()
            );
        }
        // The parse above ran on the rayon workers and `parsed` was dropped on
        // this thread, so every closure AST is now a cross-thread free parked
        // on an idle worker's pages (~1.1 GB resident for a 1598-module
        // closure, tracked live heap 67 MB). Collect on every worker and here
        // before the per-file compile phase builds on top of it.
        rayon::broadcast(|_| crate::mem_trace::release_thread_heap());
        crate::mem_trace::release_thread_heap();
        crate::mem_trace::snapshot("native-build: after build_import_map");
        if let Some(collision) = &result.enum_runtime_collision {
            return Err(collision.clone());
        }
        let imports = if !self.config.no_mangle {
            // Always fingerprinted when the object cache is live: a module's object
            // bytes depend on OTHER modules' declarations, so the cross-module
            // digest is a CORRECTNESS input to the cache key, not an opt-in extra.
            if use_incremental {
                layout_fp = cross_module_layout_fingerprint(&result);
                slice_index = Some(InterfaceSliceIndex::build(&result));
                if std::env::var("SIMPLE_DEBUG_LAYOUT_FP").is_ok() {
                    eprintln!(
                        "[layout-fp] fp={:016x} map={} all_mangled={} struct_defs={} enum_defs={} fn_arities={} fn_return_types={} data_exports={} trait_impls={}",
                        layout_fp,
                        result.map.len(),
                        result.all_mangled.len(),
                        result.struct_defs.len(),
                        result.enum_defs.len(),
                        result.fn_arities.len(),
                        result.fn_return_types.len(),
                        result.data_exports.len(),
                        result.trait_impls.len(),
                    );
                }
            }
            if self.config.verbose {
                eprintln!(
                    "Import map: {} unique, {} ambiguous function entries, {} modules with re-exports",
                    result.map.len(),
                    result.ambiguous.len(),
                    result.re_exports.len()
                );
                if let Ok(symbol) = std::env::var("SIMPLE_DEBUG_IMPORT_SYMBOL") {
                    if let Some(candidates) = result.all_mangled.get(&symbol) {
                        eprintln!("Import candidates for {symbol}:");
                        for candidate in candidates {
                            eprintln!("  {candidate}");
                        }
                    } else {
                        eprintln!("Import candidates for {symbol}: <none>");
                    }
                }
            }
            ModuleImports {
                inherited_default_symbols: std::sync::Arc::new(result.inherited_default_symbols),
                import_map: std::sync::Arc::new(result.map),
                ambiguous_names: std::sync::Arc::new(result.ambiguous),
                runtime_shadow_exports: std::sync::Arc::new(result.runtime_shadow_exports),
                all_mangled: std::sync::Arc::new(result.all_mangled),
                re_exports: std::sync::Arc::new(result.re_exports),
                trait_impls: std::sync::Arc::new(result.trait_impls),
                trait_method_names: std::sync::Arc::new(result.trait_method_names),
                vtable_type_owners: std::sync::Arc::new(result.vtable_type_owners),
                vtable_symbols: std::sync::Arc::new(result.vtable_symbols),
                vtable_trait_redirects: std::sync::Arc::new(result.vtable_trait_redirects),
                struct_defs: std::sync::Arc::new(result.struct_defs),
                unique_struct_owners: std::sync::Arc::new(result.unique_struct_owners),
                struct_module_owners: std::sync::Arc::new(result.struct_module_owners),
                duplicate_struct_defs: std::sync::Arc::new(result.duplicate_struct_defs),
                enum_defs: std::sync::Arc::new(result.enum_defs),
                duplicate_enum_names: std::sync::Arc::new(result.duplicate_enum_names),
                enum_runtime_names: std::sync::Arc::new(result.enum_runtime_names),
                data_exports: std::sync::Arc::new(result.data_exports),
                global_data_symbols: std::sync::Arc::new(result.global_data_symbols),
                free_fn_symbols: std::sync::Arc::new(result.free_fn_symbols),
                public_fn_symbols: std::sync::Arc::new(result.public_fn_symbols),
                fn_arities: std::sync::Arc::new(result.fn_arities),
                fn_return_types: std::sync::Arc::new(result.fn_return_types),
                borrowed_params: std::sync::Arc::new(result.borrowed_params),
                readonly_params: std::sync::Arc::new(result.readonly_params),
                method_param_defaults: std::sync::Arc::new(result.method_param_defaults),
                struct_field_defaults: std::sync::Arc::new(result.struct_field_defaults),
                populate_global_struct_defs: true,
                populate_global_enum_defs: true,
            }
        } else {
            ModuleImports {
                inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
                import_map: std::sync::Arc::new(std::collections::HashMap::new()),
                ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
                runtime_shadow_exports: Default::default(),
                all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
                re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
                trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
                trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
                vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
                vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
                vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
                struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
                unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
                struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
                duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
                enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
                duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
                enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
                data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
                global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
                free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
                public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
                fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
                fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
                borrowed_params: Default::default(),
                readonly_params: Default::default(),
                method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
                struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
                populate_global_struct_defs: false,
                populate_global_enum_defs: false,
            }
        };

        // Global build fingerprint: folded into every per-module object cache key
        // whenever the object cache is live. Any change to opt-level, the
        // entry-closure flag, the target, the linker script or instrumentation
        // invalidates the ENTIRE per-module cache — each of those changes every
        // module's bytes. The closure's cross-module interfaces are NOT in it:
        // they enter each key as that module's own slice (`InterfaceSliceIndex`,
        // below), so an interface change rebuilds the modules that can observe
        // it and nothing else. `layout` stays in the manifest as a diagnostic.
        //
        // This is deliberately NOT gated on `incr_hardening`. The dependency-blind
        // content-only key reuses a module object after a dependency it was
        // compiled against changed, which produces a WRONG BINARY; an env var must
        // not be able to select that. `incr_hardening` now only controls the
        // per-build `[native-incremental]` receipt.
        let global_fp: Option<GlobalBuildFingerprint> = if use_incremental {
            let ls_hash = self
                .config
                .linker_script
                .as_ref()
                .and_then(|p| std::fs::read(p).ok())
                .map(|bytes| hash_one(&bytes))
                .unwrap_or(0);
            let triple = effective_target().triple_str().to_string();
            Some(GlobalBuildFingerprint {
                producer: compiler_fingerprint(),
                opt_level: hash_one(&self.config.opt_level.as_str()),
                entry_closure: hash_one(&self.config.entry_closure),
                // Target identity includes the explicit CPU tier and feature overlay.
                target: hash_one(&(
                    &triple,
                    native_cpu_policy_cache_identity(),
                )),
                linker_script: ls_hash,
                layout: layout_fp,
                instrumentation: hash_one(&(
                    self.config.backend == "llvm" && self.config.sanitize,
                    self.config.backend == "llvm" && self.config.memprof,
                )),
            })
        } else {
            None
        };
        let global_fp_combined: u64 = global_fp.as_ref().map(GlobalBuildFingerprint::combined).unwrap_or(0);
        if rust_trace {
            eprintln!(
                "[native-rust-trace] step 4b import map + fingerprint: {:.3}s",
                step_start.elapsed().as_secs_f64()
            );
        }
        let step_start = Instant::now();

        let effective_backend = self.config.backend.as_str();

        // Determine which files need recompilation via content hash
        // `Arc<str>` so the dirty-set shares source text instead of cloning.
        // Evaluate slice digests and cache checks in parallel across workers, and
        // point directly to validated cache objects instead of duplicating `.o`
        // bytes into `temp_dir`.
        let mut to_compile: Vec<(usize, PathBuf, std::sync::Arc<str>, Option<PathBuf>)> = Vec::new();
        let mut cached_objects: Vec<(usize, PathBuf)> = Vec::new();

        enum DirtyEntry {
            Skip,
            Cached(usize, PathBuf),
            Compile(usize, PathBuf, std::sync::Arc<str>, Option<PathBuf>),
        }

        if use_incremental {
            use rayon::prelude::*;
            let canon_entry_for_cache: Option<PathBuf> = self.entry_file.as_ref().map(|p| safe_canonicalize(p));
            let entries: Vec<DirtyEntry> = file_sources
                .par_iter()
                .enumerate()
                .map(|(i, (path, source))| {
                    if !compile_indices.contains(&i) {
                        return DirtyEntry::Skip;
                    }
                    let is_entry = is_entry_file(path, &canon_entry_for_cache);
                    let cache_eligible = object_cache_eligible(source);
                    let mut immediate_cache = None;
                    if cache_eligible {
                        let per_file_root = self.effective_source_root_for(path);
                        let module_prefix = crate::codegen::common_backend::module_prefix_from_path(path, &per_file_root);
                        let base_hash = object_cache_key(
                            source,
                            is_entry,
                            effective_backend,
                            self.config.no_mangle,
                            &module_prefix,
                            self.config.opt_level,
                        );
                        let slice_digest = slice_index
                            .as_ref()
                            .map(|index| index.digest_for_source(source))
                            .unwrap_or(0);
                        let hash = hash_one(&(base_hash, global_fp_combined, slice_digest));
                        let cached_o = objects_dir.join(format!("{:016x}.o", hash));
                        if is_usable_cached_object(&cached_o) {
                            return DirtyEntry::Cached(i, cached_o);
                        }
                        immediate_cache = Some(cached_o);
                    }
                    DirtyEntry::Compile(i, path.clone(), std::sync::Arc::from(source.as_str()), immediate_cache)
                })
                .collect();
            for entry in entries {
                match entry {
                    DirtyEntry::Skip => {}
                    DirtyEntry::Cached(i, path) => cached_objects.push((i, path)),
                    DirtyEntry::Compile(i, path, src, cache) => to_compile.push((i, path, src, cache)),
                }
            }
        } else {
            for (i, (path, source)) in file_sources.iter().enumerate() {
                // Skip symlink aliases -- only compile each physical file once
                if !compile_indices.contains(&i) {
                    continue;
                }
                to_compile.push((i, path.clone(), std::sync::Arc::from(source.as_str()), None));
            }
        }

        let cached_count = cached_objects.len();
        // `slice_index` is only needed to compute dirty-set cache keys above;
        // release the closure-wide interface graph before compilation starts.
        drop(slice_index);
        if rust_trace {
            eprintln!(
                "[native-rust-trace] step 4 dirty set: cached={} to_compile={} use_incremental={} in {:.3}s",
                cached_count,
                to_compile.len(),
                use_incremental,
                step_start.elapsed().as_secs_f64()
            );
            if let Some(ref gfp) = global_fp {
                let prev = std::fs::read_to_string(cache_dir.join("incremental_manifest.txt"))
                    .ok()
                    .and_then(|line| GlobalBuildFingerprint::from_manifest_line(&line));
                eprintln!(
                    "[native-rust-trace] step 4 global fingerprint: {} (dirty {}/{})",
                    gfp.describe_change(prev.as_ref()),
                    to_compile.len(),
                    to_compile.len() + cached_count
                );
            }
            for (idx, path, _, _) in to_compile.iter().take(12) {
                eprintln!("  compile[{idx}]={}", path.display());
            }
        }
        if self.config.verbose && use_incremental {
            eprintln!("Incremental: {cached_count} cached, {} to compile", to_compile.len());
        }

        // Canonicalize the entry file path for comparison during compilation
        let canonical_entry: Option<PathBuf> = self.entry_file.as_ref().map(|p| safe_canonicalize(p));
        if self.config.verbose {
            match &canonical_entry {
                Some(p) => eprintln!("Canonical entry: {entry_display}", entry_display = p.display()),
                None => eprintln!("Canonical entry: <none>"),
            }
        }

        // (Import map + global build fingerprint are hoisted above the dirty-set
        //  determination -- see section 4b -- so the incremental object cache key
        //  can fold in the closure's cross-module codegen inputs before deciding
        //  which modules are dirty.)

        // 5. Compile dirty files
        let compile_start = Instant::now();
        crate::mem_trace::snapshot("native-build: before compile");
        let results = if self.config.parallel {
            self.compile_entries_parallel(&to_compile, &temp_dir_path, &canonical_entry, &imports)
        } else {
            self.compile_entries_sequential(&to_compile, &temp_dir_path, &canonical_entry, &imports)
        };
        drop(to_compile);
        if self.config.parallel {
            rayon::broadcast(|_| {
                compiler::clear_thread_local_compile_worker();
                compiler::clear_thread_local_compile_caches();
            });
        }
        compiler::clear_thread_local_compile_worker();
        compiler::clear_thread_local_compile_caches();
        crate::mem_trace::snapshot("native-build: after compile");
        let compile_time = compile_start.elapsed();
        if rust_trace {
            eprintln!("[native-rust-trace] step 5 compile: {:.3}s", compile_time.as_secs_f64());
        }

        // Collect results
        let mut object_paths_with_indices: Vec<(usize, PathBuf)> = cached_objects;
        let mut failures = Vec::new();
        let mut freshly_compiled: Vec<(usize, PathBuf)> = Vec::new();

        for result in results {
            match result {
                Ok((idx, path)) => {
                    freshly_compiled.push((idx, path.clone()));
                    object_paths_with_indices.push((idx, path));
                }
                Err((path, msg)) => failures.push((path, msg)),
            }
        }

        object_paths_with_indices.sort_by_key(|(idx, _)| *idx);
        let mut object_paths: Vec<PathBuf> = object_paths_with_indices.into_iter().map(|(_, path)| path).collect();

        let compiled = object_paths.len();
        let failed = failures.len();

        // Always print compiled/reused/failed counts, unconditionally and on
        // BOTH the success and failure paths — previously this only appeared
        // with SIMPLE_NATIVE_INCREMENTAL=1 and after the failure early-return
        // below, so a failed build never showed counts (see rebuild_separation
        // measurement, gap G3). Print-only; no logic change.
        // `compiled` (object_paths.len()) is cached ∪ freshly-compiled, so the
        // "compiled" field here is freshly_compiled.len() specifically —
        // reused=cached_count, compiled=freshly_compiled.len() do not overlap.
        // `scope=` names the seed-keyed cache directory (cache_scope_segment())
        // so the bootstrap script can tell which scope a run actually used,
        // without recomputing the hash itself.
        let native_build_scope_name = cache_dir
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("unknown");
        eprintln!(
            "[native-build] compiled={} reused={cached_count} failed={failed} scope={native_build_scope_name}",
            freshly_compiled.len()
        );

        // Always log individual failures when present (bootstrap visibility).
        if failed > 0 {
            eprintln!("\nFAILED FILES ({failed}):");
            for (path, msg) in &failures {
                eprintln!("  - {} => {}", path.display(), msg);
            }
            eprintln!(); // spacer
            let summary = failures
                .iter()
                .map(|(path, msg)| format!("{}: {}", path.display(), msg))
                .collect::<Vec<_>>()
                .join("\n");
            return Err(format!(
                "native-build aborted: {failed} file(s) failed to compile\n{summary}"
            ));
        }

        if self.config.verbose {
            eprintln!(
                "Compiled: {}/{} ({} cached, {} fresh, {} failed) in {:.1}s",
                compiled,
                files.len(),
                cached_count,
                freshly_compiled.len(),
                failed,
                compile_time.as_secs_f64()
            );
        }

        if object_paths.is_empty() {
            return Err(format!("All {0} files failed to compile", files.len()));
        }

        if let Some(security_registry_o) = self.generate_security_registry_init_object(&temp_dir_path, &file_sources)? {
            object_paths.push(security_registry_o);
        }
        drop(file_sources);

        // 6. Cache writes happen atomically per successful module in the compile
        // workers. This intentionally leaves useful keyed objects behind when a
        // sibling module fails or the process is interrupted before link.

        // 6b. Safe-incremental cache summary + manifest (one line per build).
        // Names the changed component when a global input forced a full rebuild,
        // so a wide rebuild is never mistaken for a broken cache.
        if let Some(ref gfp) = global_fp {
            let manifest_path = cache_dir.join("incremental_manifest.txt");
            let reason: Option<&'static str> = std::fs::read_to_string(&manifest_path)
                .ok()
                .and_then(|line| GlobalBuildFingerprint::from_manifest_line(&line))
                .and_then(|prev| gfp.changed_reason(&prev));
            let rebuilt = freshly_compiled.len();
            // The receipt itself stays opt-in (`SIMPLE_NATIVE_INCREMENTAL=1`) so
            // default build output is unchanged; the KEY above is unconditional.
            if incr_hardening {
                match reason {
                    Some(why) => eprintln!(
                        "[native-incremental] {cached_count} reused / {rebuilt} rebuilt (full rebuild: {why})"
                    ),
                    None => eprintln!("[native-incremental] {cached_count} reused / {rebuilt} rebuilt"),
                }
            }
            let _ = std::fs::write(&manifest_path, gfp.to_manifest_line());
        }

        // 7. Link or archive
        let link_start = Instant::now();
        let mut final_object_paths = object_paths;
        if self.config.emit_archive {
            let (init_o, _init_names) = self.generate_init_caller(&temp_dir_path, &final_object_paths, None)?;
            if let Some(init_o) = init_o {
                final_object_paths.push(init_o);
            }
        }
        let link_result = if self.config.emit_archive {
            self.archive_objects(&final_object_paths)
        } else {
            self.link_objects(&temp_dir_path, &final_object_paths, &imports)
        };
        let link_time = link_start.elapsed();

        // On link failure, optionally keep objects for debugging
        if let Err(e) = link_result {
            if let Some(dir) = temp_dir.take() {
                let path = dir.keep();
                eprintln!(
                    "Link failed. Objects kept at: {path_display}",
                    path_display = path.display()
                );
            }
            return Err(e);
        }

        // Optionally keep the temporary object directory for debugging.
        if std::env::var("SIMPLE_KEEP_NATIVE_OBJS").is_ok() {
            if let Some(dir) = temp_dir.take() {
                let path = dir.keep();
                eprintln!(
                    "Keeping native object files in {path_display}",
                    path_display = path.display()
                );
            }
        }

        let binary_size = std::fs::metadata(&self.output).map(|m| m.len()).unwrap_or(0);

        if self.config.verbose {
            eprintln!(
                "{}: {} ({} KB) in {:.1}s",
                if self.config.emit_archive { "Archived" } else { "Linked" },
                self.output.display(),
                binary_size / 1024,
                link_time.as_secs_f64()
            );
        }

        Ok(NativeBuildResult {
            output: self.output,
            compiled: freshly_compiled.len(),
            failed,
            cached: cached_count,
            compile_time,
            link_time,
            binary_size,
            failures,
        })
    }

    fn archive_objects(&self, object_paths: &[PathBuf]) -> Result<(), String> {
        if let Some(parent) = self.output.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("create archive output dir: {e}"))?;
        }
        if self.output.exists() {
            std::fs::remove_file(&self.output)
                .map_err(|e| format!("remove existing archive {}: {e}", self.output.display()))?;
        }
        let ar = find_archive_tool()?;
        let response_dir = tempfile::tempdir().map_err(|e| format!("create archive response dir: {e}"))?;
        let output = archive::create_archive(&ar, &self.output, object_paths, response_dir.path())?;
        if output.status.success() {
            Ok(())
        } else {
            let stderr = String::from_utf8_lossy(&output.stderr);
            Err(format!("archive failed ({}): {}", ar, stderr))
        }
    }

    fn generate_security_registry_init_object(
        &self,
        temp_dir: &Path,
        file_sources: &[(PathBuf, String)],
    ) -> Result<Option<PathBuf>, String> {
        if !effective_target().is_host() {
            return Ok(None);
        }
        let Some(registry_sdn) = security_registry_sdn_from_sources(file_sources, Some(&self.project_root))? else {
            return Ok(None);
        };

        let target = effective_target();
        let compiler = security_registry_c_source_compiler(target);
        let is_clang_cl = compiler.contains("clang-cl");
        let escaped = c_string_literal(&registry_sdn);
        let loader_decl = if is_clang_cl {
            r#"extern unsigned long long rt_security_load_registry_sdn(const unsigned char*, unsigned long long);"#
        } else {
            r#"extern unsigned long long rt_security_load_registry_sdn(const unsigned char*, unsigned long long) __attribute__((weak));"#
        };
        let source = format!(
            r#"
#ifdef __cplusplus
extern "C" {{
#endif
{loader_decl}
static const unsigned char SIMPLE_SECURITY_REGISTRY_SDN[] = "{escaped}";
void __module_init_security_registry(void) {{
    if (rt_security_load_registry_sdn) {{
        rt_security_load_registry_sdn(SIMPLE_SECURITY_REGISTRY_SDN, sizeof(SIMPLE_SECURITY_REGISTRY_SDN) - 1);
    }}
}}
#ifdef __cplusplus
}}
#endif
"#
        );
        let source_path = temp_dir.join("_security_registry_init.c");
        std::fs::write(&source_path, source).map_err(|e| format!("write security registry init: {e}"))?;

        let object_path = temp_dir.join("_security_registry_init.o");
        let status = if is_clang_cl {
            std::process::Command::new(&compiler)
                .arg("/c")
                .arg("/O2")
                .arg("/Gy")
                .arg(format!("/Fo{}", object_path.display()))
                .arg(&source_path)
                .status()
                .map_err(|e| format!("compile security registry init: {e}"))?
        } else {
            let mut cmd = std::process::Command::new(&compiler);
            cmd.args(["-c", "-O2", "-ffunction-sections", "-fdata-sections"]);
            if let Some(flag) = tools::windows_gnu_target_flag(target, &compiler) {
                cmd.arg(flag);
            }
            cmd.arg("-o")
                .arg(&object_path)
                .arg(&source_path)
                .status()
                .map_err(|e| format!("compile security registry init: {e}"))?
        };
        if !status.success() {
            return Err(format!("compile security registry init failed ({})", compiler));
        }
        Ok(Some(object_path))
    }
}

fn security_registry_sdn_from_sources(
    file_sources: &[(PathBuf, String)],
    project_hint: Option<&Path>,
) -> Result<Option<String>, String> {
    let mut registry_sdn = String::new();
    for (path, source) in file_sources {
        if !source_may_declare_security(source) {
            continue;
        }
        let filtered_source =
            crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(source, effective_target().arch);
        let mut parser = Parser::new(&filtered_source);
        let mut ast = parser
            .parse()
            .map_err(|err| format!("parse security registry source {}: {}", path.display(), err))?;
        crate::pipeline::cfg_strip::strip_inactive_cfg_arch_fns(&mut ast, effective_target().arch);
        // Single-file lenient lowering here has no cross-module type resolution
        // (ModuleResolver::single_file_with_project_hint), unlike the main
        // whole-program lowering pass. A file that matched source_may_declare_security
        // can still reference a cross-module type (e.g. a Result<T, E> return type
        // defined in another file) that this isolated pass cannot resolve, which
        // collapses the field type to ANY and hard-fails lowering with
        // "cannot infer field type while lowering ... struct 'ANY' field '...'"
        // even though the main pass lowers the same file fine. This auxiliary scan
        // only needs require_policy:/enter_sandbox:/lowered_backend: markers, not
        // full type-soundness on unrelated fields, so skip (rather than hard-fail
        // the whole native-build) a file this isolated pass can't lower. See
        // doc/08_tracking/bug/wm_production_fullscreen_evidence_security_registry_any_field_infer_2026-08-09.md
        let module = match crate::hir::lower_with_context_lenient_and_project_hint(&ast, path, project_hint) {
            Ok(module) => module,
            Err(_) => continue,
        };
        let inventory = build_security_inventory(&module);
        if inventory.security_aop_sdn.contains("require_policy:")
            || inventory.security_aop_sdn.contains("enter_sandbox:")
            || inventory.sandbox_lowering_sdn.contains("lowered_backend:")
        {
            registry_sdn.push_str("# source: ");
            registry_sdn.push_str(&path.display().to_string());
            registry_sdn.push('\n');
            registry_sdn.push_str(&inventory.security_aop_sdn);
            registry_sdn.push('\n');
            registry_sdn.push_str(&inventory.sandbox_lowering_sdn);
            registry_sdn.push('\n');
        }
    }
    if registry_sdn.trim().is_empty() {
        Ok(None)
    } else {
        Ok(Some(registry_sdn))
    }
}

fn source_may_emit_inline_asm_sidecar(source: &str) -> bool {
    source.lines().any(|line| {
        let trimmed = line.trim_start();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            return false;
        }
        trimmed == "asm"
            || trimmed.starts_with("asm ")
            || trimmed.starts_with("asm{")
            || trimmed.starts_with("asm {")
            || trimmed.starts_with("asm(")
            || trimmed.starts_with("asm:")
    })
}

/// Whether a module's object may be stored in and served from the object
/// cache. The entry module is eligible: its `main` -> `spl_main` rename is
/// keyed by the `is_entry` input of `object_cache_key`, so excluding it made
/// every rebuild of an entry-only program recompile all of it
/// (`native_cache_misses_identical_second_build_2026-09-13`). Inline-asm
/// modules stay excluded because their sidecar is not cached with the object.
fn object_cache_eligible(source: &str) -> bool {
    !source_may_emit_inline_asm_sidecar(source)
}

fn source_may_declare_security(source: &str) -> bool {
    source.lines().any(|line| {
        let trimmed = line.trim_start();
        ["security", "sandbox", "capability"].iter().any(|keyword| {
            let Some(rest) = trimmed.strip_prefix(keyword) else {
                return false;
            };
            if rest.starts_with(':') {
                return true;
            }
            if !rest.chars().next().is_some_and(|ch| ch.is_ascii_whitespace()) {
                return false;
            }
            let rest = rest.trim_start();
            let Some((head, _)) = rest.split_once(':') else {
                return false;
            };
            !head.is_empty()
                && head
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_' || ch == '-' || ch.is_ascii_whitespace())
        })
    })
}

fn c_string_literal(value: &str) -> String {
    value
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\r', "\\r")
        .replace('\n', "\\n\"\n\"")
}

fn security_registry_c_source_compiler(target: simple_common::target::Target) -> String {
    if target.os == simple_common::target::TargetOS::Windows {
        tools::target_c_compiler(target)
    } else {
        tools::find_cxx_compiler()
    }
}

/// Check if a file path matches the canonical entry file path.
pub(crate) fn is_entry_file(file_path: &Path, canonical_entry: &Option<PathBuf>) -> bool {
    match canonical_entry {
        Some(entry) => {
            let p = safe_canonicalize(file_path);
            let is_entry = p == *entry;
            if is_entry {
                return true;
            }
            if std::env::var("SIMPLE_DEBUG_ENTRY").is_ok() {
                eprintln!("[entry-debug] no match: {} vs {}", p.display(), entry.display());
            }
            false
        }
        None => false,
    }
}

pub(crate) fn same_file_path(a: &Path, b: &Path) -> bool {
    let canon_a = safe_canonicalize(a);
    let canon_b = safe_canonicalize(b);
    canon_a == canon_b
}

/// Compute a content hash for a source string (same algorithm as SourceInfo).
pub(crate) fn content_hash(content: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    content.hash(&mut hasher);
    hasher.finish()
}

/// Fingerprint of the currently running compiler executable.
///
/// Computed once per process (via `OnceLock`) and mixed into every object
/// cache key. The `.simple/native_cache/objects` cache keys on source content
/// only, so when the *compiler itself* changes (a codegen fix to the seed),
/// the generated object for identical source text can silently differ from
/// what's already cached under the old key — but the cache never notices,
/// because nothing about the compiler binary was ever part of the key. That
/// forced every agent to pass `--clean` after any seed rebuild.
///
/// This hashes the full bytes of `std::env::current_exe()`, so it changes
/// deterministically whenever the compiler binary changes and stays stable
/// (and cache hits keep working) across repeated builds with the same
/// binary. Falls back to mtime+size if the exe can't be read (e.g. sandboxed
/// environments), and to a constant if neither is available.
fn compiler_fingerprint() -> u64 {
    static FINGERPRINT: OnceLock<u64> = OnceLock::new();
    *FINGERPRINT.get_or_init(|| {
        use std::hash::{Hash, Hasher};
        use std::io::Read;
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        match std::env::current_exe() {
            Ok(exe) => match std::fs::File::open(&exe) {
                Ok(mut file) => {
                    if let Ok(meta) = file.metadata() {
                        meta.len().hash(&mut hasher);
                    }
                    let mut buf = [0u8; 64 * 1024];
                    loop {
                        match file.read(&mut buf) {
                            Ok(0) => break,
                            Ok(n) => hasher.write(&buf[..n]),
                            Err(_) => break,
                        }
                    }
                }
                Err(_) => {
                    if let Ok(meta) = std::fs::metadata(&exe) {
                        meta.len().hash(&mut hasher);
                        if let Ok(modified) = meta.modified() {
                            modified.hash(&mut hasher);
                        }
                    }
                }
            },
            Err(_) => {
                "unknown-compiler-exe".hash(&mut hasher);
            }
        }
        hasher.finish()
    })
}

/// Declared private-cache lane for this process (`SIMPLE_CACHE_SCOPE`).
///
/// Concurrent bootstrap lanes (phase-1 seed, phase-2 stage, phase-3 self-host,
/// phase-4 full CLI, census, tool builds) may run DIFFERENT compiler binaries
/// over the SAME source tree while sharing one `--cache-dir`. `compiler_fingerprint`
/// separates different binaries, but two lanes can legitimately share a binary
/// and still must not share entries — and a lane must be able to DECLARE its
/// cache private rather than depend on a fingerprint a mid-run redeploy changes
/// underneath it.
///
/// Unset means `default`, which reproduces the previous single-lane behaviour.
/// See `doc/05_design/compiler/incremental_build/per_lane_private_caches.md`.
pub fn cache_lane() -> String {
    match std::env::var("SIMPLE_CACHE_SCOPE") {
        Ok(name) if !name.trim().is_empty() => name.trim().to_string(),
        _ => "default".to_string(),
    }
}

/// Directory segment that makes a cache entry reachable ONLY within its own
/// (compiler identity, lane) scope. Cross-scope lookups cannot name an
/// out-of-scope entry at all, so the MISS is structural, not a hash comparison.
pub fn cache_scope_segment() -> String {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    cache_lane().hash(&mut hasher);
    compiler_fingerprint().hash(&mut hasher);
    format!("scope-{:016x}", hasher.finish())
}

/// Record the lane that owns a cache directory so a SCRIPT can check ownership
/// without running a compiler (`scripts/check/check-cache-scope-ownership.shs`).
fn write_cache_scope_marker(dir: &Path) {
    let _ = std::fs::create_dir_all(dir);
    let _ = std::fs::write(dir.join(".cache_scope"), format!("lane={}\n", cache_lane()));
}

/// Compute the object cache key for a module.
///
/// The generated object is not determined by source text alone: entry modules
/// rename `main` to `spl_main`, backend choice changes codegen, and
/// no-mangle mode changes symbol emission. All of that must be part of the
/// cache key or an object from a previous build can be linked under the wrong
/// role.
///
/// The `module_prefix` is also part of the key: two files with identical
/// content but different paths (e.g. `src/app/mcp/startup_log.spl` and
/// `src/app/simple_lsp_mcp/startup_log.spl`) produce different mangled
/// symbol names, so their cached objects cannot be shared. Without this,
/// building one app after the other would reuse the other app's object and
/// leave all cross-module calls unresolved (linked as stubs returning nil).
///
/// CPU profile also affects object code. A freestanding x86_64 build for
/// QEMU's baseline CPU must not reuse cached host-feature objects that contain
/// BMI/AVX instructions.
///
/// The running compiler's own fingerprint (see `compiler_fingerprint`) is
/// also mixed in: identical source compiled by two different compiler
/// binaries (e.g. before/after a seed codegen fix) must not collide on the
/// same cached `.o`, or codegen changes get silently masked by stale cache
/// hits.
///
/// NOTE: this is only the per-module BASE key. It intentionally does not know
/// about the module's dependencies; callers MUST fold in
/// `GlobalBuildFingerprint::combined()` (whole-build inputs) AND the module's
/// `InterfaceSliceIndex::digest_for_source` (the cross-module rows it can
/// observe) before using the result as a cache filename. Using this value alone
/// reuses an object after a dependency changed and ships a wrong binary.
pub(crate) fn object_cache_key(
    content: &str,
    is_entry: bool,
    backend: &str,
    no_mangle: bool,
    module_prefix: &str,
    opt_level: NativeOptimizationLevel,
) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    content.hash(&mut hasher);
    is_entry.hash(&mut hasher);
    backend.hash(&mut hasher);
    no_mangle.hash(&mut hasher);
    module_prefix.hash(&mut hasher);
    opt_level.as_str().hash(&mut hasher);
    native_cpu_policy_cache_identity().hash(&mut hasher);
    active_simd_tier_name().hash(&mut hasher);
    compiler_fingerprint().hash(&mut hasher);
    // Belt-and-braces with the scope DIRECTORY partition: even a cache dir
    // hand-pointed at by two lanes yields different keys per lane.
    cache_lane().hash(&mut hasher);
    hasher.finish()
}

/// True when the per-build `[native-incremental] N reused / M rebuilt` receipt
/// is printed.
///
/// Gated by `SIMPLE_NATIVE_INCREMENTAL=1` (default off) OR the equivalent
/// `NativeBuildConfig::incremental_hardening` flag (used by tests to avoid
/// racing the process-global env var).
///
/// This no longer gates cache-key CORRECTNESS: the dependency-aware key
/// (cross-module layout/signature digest + target + opt-level + linker script)
/// is now unconditional, because the legacy content-only key could reuse an
/// object after a dependency changed and produce a wrong binary.
pub(crate) fn incremental_hardening_requested(config_flag: bool) -> bool {
    config_flag || std::env::var("SIMPLE_NATIVE_INCREMENTAL").as_deref() == Ok("1")
}

/// Hash a single hashable value to a `u64`.
// Cranelift overlays explicit features on the selected CPU tier. Cache keys
// and the global target receipt both bind the exact requested policy; changing
// or clearing a tuning override cannot reuse a differently tuned object.
fn native_cpu_policy_cache_identity() -> u64 {
    native_cpu_policy_cache_identity_for_inputs(
        &std::env::var("SIMPLE_NATIVE_CPU").unwrap_or_default(),
        &std::env::var("SIMPLE_CPU_FEATURES").unwrap_or_default(),
    )
}

fn native_cpu_policy_cache_identity_for_inputs(cpu: &str, features: &str) -> u64 {
    hash_one(&(cpu, features))
}

fn hash_one<T: std::hash::Hash>(value: &T) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// Commutatively fold a per-entry hash into an accumulator so the (unordered)
/// iteration order of `HashMap`/`HashSet` does not affect the final digest.
fn fold_unordered(acc: u64, item: u64) -> u64 {
    // wrapping add of a mixed item -> order-independent (addition is commutative)
    acc.wrapping_add(item.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(31))
}

/// Fingerprint of EVERY cross-module input the compiler feeds into a module's
/// HIR lowering + codegen when name mangling / global-def population is active.
///
/// Under `--entry-closure` (and any `!no_mangle` build), each module is lowered
/// with the whole closure's `struct_defs`/`enum_defs` injected into its type
/// registry and its cross-module calls resolved through the shared import map.
/// That means a module's object *bytes* depend on OTHER modules' declarations
/// (field offsets, enum tags, mangled call targets). The legacy per-module key
/// hashes only that module's own source, so a struct change in module A leaves
/// module B's source hash unchanged and B silently reuses an object built
/// against A's OLD layout — a stale, wrong binary.
///
/// This digest folds in all such inputs. It is DIAGNOSTIC only: recorded in the
/// per-build manifest (`layout=`) and `[layout-fp]` so a wide rebuild can be
/// attributed to an interface change. It is no longer part of any object key —
/// folding it in made every interface change, and every change to the closure's
/// file set, rebuild every module. Per-module keys use `InterfaceSliceIndex`.
/// It is intentionally order-independent so nondeterministic map iteration
/// order does not make two identical builds disagree.
pub(crate) fn cross_module_layout_fingerprint(result: &imports::ImportMapResult) -> u64 {
    let mut fp: u64 = 0;
    for (k, v) in result.map.iter() {
        fp = fold_unordered(fp, hash_one(&(k, v)));
    }
    for k in result.ambiguous.iter() {
        fp = fold_unordered(fp, hash_one(&("amb", k)));
    }
    for (k, v) in result.all_mangled.iter() {
        fp = fold_unordered(fp, hash_one(&(k, v)));
    }
    for (k, inner) in result.re_exports.iter() {
        let mut inner_fp: u64 = 0;
        for (ik, iv) in inner.iter() {
            inner_fp = fold_unordered(inner_fp, hash_one(&(ik, iv)));
        }
        fp = fold_unordered(fp, hash_one(&(k, inner_fp)));
    }
    for (k, v) in result.trait_impls.iter() {
        fp = fold_unordered(fp, hash_one(&(k, v)));
    }
    for owner in result.vtable_type_owners.iter() {
        fp = fold_unordered(fp, hash_one(&("vtable-owner", owner)));
    }
    for (owner, symbol) in result.vtable_symbols.iter() {
        fp = fold_unordered(fp, hash_one(&("vtable-symbol", owner, symbol)));
    }
    for (trait_name, pairs) in result.vtable_trait_redirects.iter() {
        fp = fold_unordered(fp, hash_one(&("vtable-redirect", trait_name, pairs)));
    }
    for (k, v) in result.struct_defs.iter() {
        fp = fold_unordered(fp, hash_one(&(k, format!("{v:?}"))));
    }
    for (k, v) in result.duplicate_struct_defs.iter() {
        fp = fold_unordered(fp, hash_one(&(k, format!("{v:?}"))));
    }
    for (k, v) in result.enum_defs.iter() {
        fp = fold_unordered(fp, hash_one(&(k, format!("{v:?}"))));
    }
    for (k, v) in result.enum_runtime_names.iter() {
        fp = fold_unordered(fp, hash_one(&(k, v)));
    }
    for k in result.data_exports.iter() {
        fp = fold_unordered(fp, hash_one(&("data", k)));
    }
    for (k, v) in result.fn_arities.iter() {
        fp = fold_unordered(fp, hash_one(&(k, v)));
    }
    // A default expression changes caller code even when arity/layout is unchanged.
    for (k, v) in result.method_param_defaults.iter() {
        fp = fold_unordered(fp, hash_one(&("method-default", k, format!("{v:?}"))));
    }
    for (k, v) in result.fn_return_types.iter() {
        fp = fold_unordered(fp, hash_one(&(k, format!("{v:?}"))));
    }
    for (k, v) in result.borrowed_params.functions.iter() {
        fp = fold_unordered(fp, hash_one(&("borrowed", k, v)));
        // The kind of a borrowed type decides who stores the new value.
        for name in v.iter().flatten().filter_map(|p| match p {
            crate::hir::lower::BorrowedParam::Named(name) => Some(name),
            _ => None,
        }) {
            fp = fold_unordered(fp, hash_one(&("borrowed-kind", name, result.borrowed_params.value_kinds.get(name))));
        }
    }
    for (k, v) in result.borrowed_params.methods.iter() {
        fp = fold_unordered(fp, hash_one(&("borrowed-method", k, v)));
    }
    for (k, v) in result.readonly_params.iter() {
        fp = fold_unordered(fp, hash_one(&("readonly", k, v)));
    }
    fp
}

/// Identifier tokens of a module's source text: maximal `[A-Za-z0-9_]+` runs
/// that do not start with a digit. Comments and string literals are NOT
/// stripped — every extra token can only widen the dependency slice, never
/// narrow it, so the cheap over-approximation is the safe one.
pub(crate) fn source_identifier_tokens(source: &str) -> std::collections::HashSet<String> {
    let mut tokens = std::collections::HashSet::new();
    for run in source.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
        if run.is_empty() || run.as_bytes()[0].is_ascii_digit() {
            continue;
        }
        tokens.insert(run.to_string());
    }
    tokens
}

/// The identifier(s) a cross-module table entry is LOOKED UP BY. Mangled
/// symbols are `module__prefix__Name` or `module__prefix__Type_dot_method`
/// (`sanitize_mangled` turns `.` into `_dot_`); raw keys are `Name` or
/// `Type.method`. The module-prefix segments are deliberately dropped: a module
/// addresses an entry by its name, never by the owner's path, and keeping
/// common path words (`app`, `lib`, `compiler`) in the slice would drag most of
/// the closure into every module's key.
///
/// The owner prefix is not parsed: names may themselves contain `__`
/// (`__init__`, `__test__`) or non-identifier characters (`empty?`), so a
/// "tail after the last `__`" rule indexes `Foo_dot___init__` under nothing and
/// that row would never enter any slice. Instead every suffix that follows a
/// `__` (plus the whole key) is a candidate, split at `.`/`_dot_`, and each
/// candidate contributes its identifier tokens. A suffix that still contains a
/// path (`mcp__main__helper`) stays ONE token that no source spells, so path
/// words do not leak in; only the real name segments match. Extra candidates
/// can only widen a slice.
pub(crate) fn key_name_parts(key: &str) -> Vec<String> {
    let mut parts: Vec<String> = Vec::new();
    let mut push_candidate = |candidate: &str| {
        let dotted = candidate.replace("_dot_", ".");
        for text in [candidate, dotted.as_str()] {
            for piece in text.split('.') {
                let mut tokens: Vec<String> = source_identifier_tokens(piece).into_iter().collect();
                tokens.sort();
                for token in tokens {
                    if !parts.contains(&token) {
                        parts.push(token);
                    }
                }
            }
        }
        // `Type.method` is also reached through the joined spellings
        // `resolve_name_variants` tries (`type_method`, `typemethod`); the
        // source side emits the same forms (`source_dotted_pair_tokens`).
        let segments: Vec<&str> = dotted.split('.').filter(|s| !s.is_empty()).collect();
        if segments.len() >= 2 {
            let owner = segments[segments.len() - 2];
            let member = segments[segments.len() - 1];
            for joined in [format!("{}_{}", owner.to_lowercase(), member), fuzzy_norm(&format!("{owner}{member}"))] {
                if !joined.is_empty() && !parts.contains(&joined) {
                    parts.push(joined);
                }
            }
        }
    };
    push_candidate(key);
    let bytes = key.as_bytes();
    for i in 0..bytes.len().saturating_sub(1) {
        if bytes[i] == b'_' && bytes[i + 1] == b'_' {
            // `_` is ASCII, so `i + 2` is a char boundary.
            push_candidate(&key[i + 2..]);
        }
    }
    parts
}

/// `format!("{value:?}")` with every `Span { .. }` group removed. Parser types
/// and default-parameter expressions carry source spans, so the raw Debug text
/// of a declaration changes when a BODY edit above it shifts a line; hashing
/// that would turn body-only edits into interface changes.
pub(crate) fn span_free_debug<T: std::fmt::Debug>(value: &T) -> String {
    let raw = format!("{value:?}");
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw.as_str();
    while let Some(start) = rest.find("Span {") {
        out.push_str(&rest[..start]);
        let after = &rest[start..];
        let mut depth = 0usize;
        let mut end = after.len();
        for (idx, ch) in after.char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = idx + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        rest = &after[end..];
    }
    out.push_str(rest);
    out
}

/// Identifiers a module uses as MEMBERS: `[A-Za-z0-9_]+` runs immediately
/// preceded by `.` (`p.y`, `Mode.Fast`, `x.len()`). Field-name rows of the
/// slice match only these: a struct's field name reaches a module's codegen
/// solely through a `.field` access (receiver-blind `resolve_global_field_info`
/// and the `ambiguous_field_names` set), never through a local or parameter
/// that happens to share the name.
pub(crate) fn source_member_tokens(source: &str) -> std::collections::HashSet<String> {
    // Same identifier alphabet as `source_identifier_tokens`, so a member
    // token is always also an `all` token (the `member_only` filter compares
    // the two). Whitespace between `.` and the name (`x.\n    y`) still counts.
    let is_ident = |c: char| c.is_alphanumeric() || c == '_';
    let mut tokens = std::collections::HashSet::new();
    let mut after_dot = false;
    let mut current = String::new();
    let mut current_is_member = false;
    for ch in source.chars().chain(std::iter::once(' ')) {
        if is_ident(ch) {
            if current.is_empty() {
                current_is_member = after_dot;
            }
            current.push(ch);
            continue;
        }
        if !current.is_empty() {
            if current_is_member && !current.as_bytes()[0].is_ascii_digit() {
                tokens.insert(std::mem::take(&mut current));
            } else {
                current.clear();
            }
            after_dot = false;
        }
        if ch == '.' {
            after_dot = true;
        } else if !ch.is_whitespace() {
            after_dot = false;
        }
    }
    tokens
}

/// Source-derived token sets of one module, the input to a slice digest.
pub(crate) struct ModuleTokens {
    pub all: std::collections::HashSet<String>,
    pub members: std::collections::HashSet<String>,
}

impl ModuleTokens {
    pub(crate) fn of_source(source: &str) -> Self {
        let mut all = expand_fuzzy_tokens(source_identifier_tokens(source));
        all.extend(source_dotted_pair_tokens(source));
        // `with` lowers to `__enter__` / `__exit__` calls the source never spells.
        if all.contains("with") {
            all.insert("__enter__".to_string());
            all.insert("__exit__".to_string());
        }
        ModuleTokens {
            all,
            members: {
                let mut members = source_member_tokens(source);
                members.extend(source_label_tokens(source));
                expand_fuzzy_tokens(members)
            },
        }
    }
}

/// Identifiers followed by a single `:` INSIDE parentheses (`Pt(x: 1)`,
/// `case Pt(x:)`): named arguments and pattern fields name a struct field
/// without a `.`. Treated as member tokens so field-name rows match them.
/// Parameter declarations (`fn f(k: i64)`) match too, which only widens the
/// slice; top-level `val p: Pt` / field declarations do not.
pub(crate) fn source_label_tokens(source: &str) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let mut depth: usize = 0;
    if source.is_ascii() {
        let bytes = source.as_bytes();
        let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
        let mut i = 0;
        while i < bytes.len() {
            if is_ident(bytes[i]) {
                let start = i;
                while i < bytes.len() && is_ident(bytes[i]) {
                    i += 1;
                }
                if depth == 0 {
                    continue;
                }
                let mut j = i;
                while j < bytes.len() && (bytes[j] == b' ' || bytes[j] == b'\t') {
                    j += 1;
                }
                let single_colon = j < bytes.len() && bytes[j] == b':' && bytes.get(j + 1) != Some(&b':');
                if single_colon && !bytes[start].is_ascii_digit() {
                    out.insert(source[start..i].to_string());
                }
            } else {
                match bytes[i] {
                    b'(' => depth += 1,
                    b')' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                i += 1;
            }
        }
        return out;
    }
    let is_ident = |c: char| c.is_alphanumeric() || c == '_';
    let chars: Vec<char> = source.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if is_ident(chars[i]) {
            let start = i;
            while i < chars.len() && is_ident(chars[i]) {
                i += 1;
            }
            if depth == 0 {
                continue;
            }
            let mut j = i;
            while j < chars.len() && (chars[j] == ' ' || chars[j] == '\t') {
                j += 1;
            }
            let single_colon = j < chars.len() && chars[j] == ':' && chars.get(j + 1) != Some(&':');
            if single_colon && !chars[start].is_ascii_digit() {
                out.insert(chars[start..i].iter().collect());
            }
        } else {
            match chars[i] {
                '(' => depth += 1,
                ')' => depth = depth.saturating_sub(1),
                _ => {}
            }
            i += 1;
        }
    }
    out
}

/// `name.to_lowercase()` with every `_` removed: the form the import map's
/// fuzzy fallbacks compare (`imports.rs` `resolve_name_variants`
/// `lower_no_sep`, and the enum-variant matcher's
/// `to_lowercase().replace("_", "")`).
pub(crate) fn fuzzy_norm(name: &str) -> String {
    name.to_lowercase().replace('_', "")
}

/// Add the spellings the import map's FUZZY resolution derives from a source
/// name: every tail after a `_` (`resolve_by_suffix` and the enum-variant
/// matcher cut `foo_bar` at each `_` and look up `bar`) and the
/// lowercase / underscore-free form. Without these, adding a function `bar`
/// elsewhere could rebind an unresolved `foo_bar` while no slice changed.
pub(crate) fn expand_fuzzy_tokens(tokens: std::collections::HashSet<String>) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::with_capacity(tokens.len() * 2);
    for token in tokens {
        for (i, _) in token.match_indices('_') {
            let tail = &token[i + 1..];
            if !tail.is_empty() && !tail.as_bytes()[0].is_ascii_digit() {
                out.insert(tail.to_string());
            }
        }
        let norm = fuzzy_norm(&token);
        if !norm.is_empty() {
            out.insert(norm);
        }
        out.insert(token);
    }
    out
}

/// For every `Type.member` adjacency in the source, the joined forms
/// `resolve_name_variants` looks up: `type_member` (type lowercased) and the
/// fully normalized `typemember`.
pub(crate) fn source_dotted_pair_tokens(source: &str) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    if source.is_ascii() {
        let bytes = source.as_bytes();
        let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
        let mut i = 0;
        let mut prev: Option<&str> = None;
        while i < bytes.len() {
            if is_ident(bytes[i]) {
                let start = i;
                while i < bytes.len() && is_ident(bytes[i]) {
                    i += 1;
                }
                let run = &source[start..i];
                if let Some(owner) = prev.take() {
                    out.insert(format!("{}_{}", owner.to_lowercase(), run));
                    out.insert(fuzzy_norm(&format!("{owner}{run}")));
                }
                if i < bytes.len() && bytes[i] == b'.' {
                    prev = Some(run);
                    i += 1;
                }
            } else {
                prev = None;
                i += 1;
            }
        }
        return out;
    }
    let is_ident = |c: char| c.is_alphanumeric() || c == '_';
    let chars: Vec<char> = source.chars().collect();
    let mut i = 0;
    let mut prev: Option<String> = None;
    while i < chars.len() {
        if is_ident(chars[i]) {
            let start = i;
            while i < chars.len() && is_ident(chars[i]) {
                i += 1;
            }
            let run: String = chars[start..i].iter().collect();
            if let Some(owner) = prev.take() {
                out.insert(format!("{}_{}", owner.to_lowercase(), run));
                out.insert(fuzzy_norm(&format!("{owner}{run}")));
            }
            if i < chars.len() && chars[i] == '.' {
                prev = Some(run);
                i += 1;
            }
        } else {
            prev = None;
            i += 1;
        }
    }
    out
}

/// One cross-module table row, indexed under every identifier it is addressed
/// by. `extra_tokens` are the identifiers inside its payload (field types,
/// enum payload types, return types, default expressions): when a module
/// depends on this row it transitively depends on the rows THOSE name, e.g. a
/// struct field of struct type whose own layout the module never names.
/// `member_only` rows (indexed under a FIELD name) match member tokens only.
struct InterfaceSliceEntry {
    digest: u64,
    extra_tokens: Vec<String>,
    member_only: bool,
}

/// Per-build index over `ImportMapResult`, from which each module's
/// dependency digest is sliced by the identifiers that module mentions.
///
/// Why slicing by NAME is the sound granule here (and slicing by `use`-imported
/// module is not): the lowerer resolves calls through the global import map
/// with no `use` at all (`compiler.rs` "Pass 0.5c"), `resolve_global_field_info`
/// scans EVERY struct in the closure for a field name, codegen answers method
/// calls on erased receivers from a suffix index over `all_mangled`, and the
/// `ambiguous_field_names` set is computed over all struct defs. Each of those
/// is keyed by an identifier that necessarily appears in the module's source
/// text, so "every row addressed by a token of this module, plus the rows those
/// rows' payloads name" is a superset of what the module's object can observe.
///
/// `struct_module_owners` (declaration path -> owner prefix) is intentionally
/// not indexed: its only consumer re-keys into `struct_defs` as
/// `{owner}__{Type}`, and that row — including the owner prefix — is already
/// in the slice under `Type`. Adding a module to the closure must not touch
/// modules that never name anything in it.
pub(crate) struct InterfaceSliceIndex {
    by_name: std::collections::HashMap<String, Vec<InterfaceSliceEntry>>,
    /// Seeds added to EVERY module's token set: the names of every enum in
    /// the closure. `Lowerer::register_global_enums` (compiler.rs, W15-H)
    /// registers the whole project enum table into each module's type
    /// registry and globals whether or not the module names it, and codegen
    /// then declares each one as an import (measured: adding `enum Mode` in
    /// an unrelated module adds an `UND extra__Mode` symbol to every other
    /// module's object). Seeding the names pulls each enum row and its
    /// payload closure into every slice, so an enum add / remove / payload
    /// change rebuilds every module; body edits and non-enum interface
    /// changes stay granular. Drop this only once that registration is
    /// limited to the enums a module names.
    universal_tokens: Vec<String>,
    /// Precomputed transitive closure of `universal_tokens` over
    /// non-`member_only` edges. Every module's slice starts from this identical
    /// baseline, avoiding O(N_modules * |universal_closure|) repeated BFS work.
    universal_seen: std::collections::HashSet<String>,
    universal_matched: Vec<u64>,
    universal_member_only: std::collections::HashSet<String>,
}

impl InterfaceSliceIndex {
    pub(crate) fn build(result: &imports::ImportMapResult) -> Self {
        let mut index = InterfaceSliceIndex {
            by_name: std::collections::HashMap::new(),
            universal_tokens: Vec::new(),
            universal_seen: std::collections::HashSet::new(),
            universal_matched: Vec::new(),
            universal_member_only: std::collections::HashSet::new(),
        };
        let sorted = |items: &[String]| {
            let mut v = items.to_vec();
            v.sort();
            v
        };
        // An alias row (`use prov.{provide as pv}` + `export pv`) is the only
        // row a caller that spells `pv` reaches, but the caller's codegen reads
        // the TARGET's rows (signature, defaults, arity). So a `map` or
        // re-export row whose spelling differs from its target names the
        // module-qualified target symbol as a payload token, and the closure
        // follows it across any number of hops. Only `__`-qualified runs are
        // used (the bare owner/member words would widen the slice to every
        // same-named row), and a row spelled like its target needs nothing:
        // the caller's own token already reaches the target's rows.
        let alias_target_tokens = |key: &str, target: &str| -> Vec<String> {
            if key_name_parts(target).iter().any(|part| part == key) {
                return Vec::new();
            }
            let mut out: Vec<String> = source_identifier_tokens(target).into_iter().filter(|t| t.contains("__")).collect();
            out.sort();
            out
        };
        for (k, v) in result.map.iter() {
            index.add(&key_name_parts(k), hash_one(&("map", k, v)), alias_target_tokens(k, v), false);
        }
        for k in result.ambiguous.iter() {
            index.add(&key_name_parts(k), hash_one(&("amb", k)), Vec::new(), false);
        }
        for (k, v) in result.all_mangled.iter() {
            index.add(&key_name_parts(k), hash_one(&("all", k, sorted(v))), Vec::new(), false);
        }
        for (prefix, inner) in result.re_exports.iter() {
            for (ik, iv) in inner.iter() {
                index.add(&key_name_parts(ik), hash_one(&("reexp", prefix, ik, iv)), alias_target_tokens(ik, iv), false);
            }
        }
        for (trait_name, impls) in result.trait_impls.iter() {
            let mut names = key_name_parts(trait_name);
            for impl_name in impls {
                names.extend(key_name_parts(impl_name));
            }
            // Dependency injection (`mir/lower/lowering_di.rs`) emits calls to
            // `{Impl}.new` for implementers the source never names, so a module
            // that reaches this row depends on every implementer's own rows.
            let mut implementers: Vec<String> = impls.iter().flat_map(|i| key_name_parts(i)).collect();
            implementers.sort();
            implementers.dedup();
            index.add(&names, hash_one(&("trait", trait_name, sorted(impls))), implementers, false);
        }
        for owner in result.vtable_type_owners.iter() {
            index.add(&key_name_parts(owner), hash_one(&("vto", owner)), Vec::new(), false);
        }
        for (owner, symbol) in result.vtable_symbols.iter() {
            index.add(&key_name_parts(owner), hash_one(&("vts", owner, symbol)), Vec::new(), false);
        }
        for (trait_name, pairs) in result.vtable_trait_redirects.iter() {
            index.add(
                &key_name_parts(trait_name),
                hash_one(&("vtr", trait_name, pairs)),
                Vec::new(),
                false,
            );
        }
        for (k, fields) in result.struct_defs.iter() {
            let payload = span_free_debug(fields);
            let digest = hash_one(&("struct", k, &payload));
            let extra = payload_tokens(&payload);
            index.add(&key_name_parts(k), digest, extra.clone(), false);
            let field_names: Vec<String> = fields.iter().map(|(f, _)| f.clone()).collect();
            index.add(&field_names, digest, extra, true);
        }
        for (bare, owner) in result.unique_struct_owners.iter() {
            index.add(std::slice::from_ref(bare), hash_one(&("uso", bare, owner)), Vec::new(), false);
        }
        for (bare, variants) in result.duplicate_struct_defs.iter() {
            let payload = span_free_debug(variants);
            let digest = hash_one(&("dup", bare, &payload));
            let extra = payload_tokens(&payload);
            index.add(std::slice::from_ref(bare), digest, extra.clone(), false);
            let field_names: Vec<String> = variants.iter().flatten().map(|(f, _)| f.clone()).collect();
            index.add(&field_names, digest, extra, true);
        }
        for k in result.enum_defs.keys() {
            index.universal_tokens.extend(key_name_parts(k));
        }
        index.universal_tokens.sort();
        index.universal_tokens.dedup();
        for (k, variants) in result.enum_defs.iter() {
            let payload = span_free_debug(variants);
            let mut names = key_name_parts(k);
            names.extend(variants.iter().map(|(v, _)| v.clone()));
            index.add(&names, hash_one(&("enum", k, &payload)), payload_tokens(&payload), false);
        }
        for (owner, runtime_name) in result.enum_runtime_names.iter() {
            index.add(&key_name_parts(owner), hash_one(&("ern", owner, runtime_name)), Vec::new(), false);
        }
        for m in result.data_exports.iter() {
            // A literal global is inlined wherever a default names it, so its
            // value is part of the row (a literal-only edit reaches callers).
            let row = match result.data_literals.get(m) {
                Some(literal) => hash_one(&("data", m, &span_free_debug(literal))),
                None => hash_one(&("data", m)),
            };
            index.add(&key_name_parts(m), row, Vec::new(), false);
        }
        for (m, arity) in result.fn_arities.iter() {
            index.add(&key_name_parts(m), hash_one(&("arity", m, arity)), Vec::new(), false);
        }
        for (m, ro) in result.readonly_params.iter() {
            index.add(&key_name_parts(m), hash_one(&("readonly", m, ro)), Vec::new(), false);
        }
        for (k, ty) in result.fn_return_types.iter() {
            let payload = span_free_debug(ty);
            index.add(&key_name_parts(k), hash_one(&("ret", k, &payload)), payload_tokens(&payload), false);
        }
        for (m, defaults) in result.method_param_defaults.iter() {
            let payload = span_free_debug(defaults);
            index.add(&key_name_parts(m), hash_one(&("mdef", m, &payload)), payload_tokens(&payload), false);
        }
        for (m, defaults) in result.interface_param_defaults.iter() {
            let payload = span_free_debug(defaults);
            index.add(&key_name_parts(m), hash_one(&("pdef", m, &payload)), payload_tokens(&payload), false);
        }
        for row in result.interface_decls.iter() {
            index.add(&key_name_parts(&row.key), row.digest, row.tokens.clone(), false);
        }
        // `codegen/instr/closures_structs.rs` routes a static method call to
        // the inline ctype lowering when ANY import-map entry mentioning
        // `ctype` merely ends with the method name -- a substring match no
        // token can express. Those rows enter every slice.
        for (k, v) in result.map.iter() {
            if k.contains("ctype") || v.contains("ctype") {
                index.universal_tokens.extend(key_name_parts(k));
            }
        }
        index.universal_tokens.sort();
        index.universal_tokens.dedup();
        index.precompute_universal_closure();
        index
    }

    fn precompute_universal_closure(&mut self) {
        let mut seen: std::collections::HashSet<String> = self.universal_tokens.iter().cloned().collect();
        let mut queue: Vec<String> = self.universal_tokens.clone();
        let mut matched: Vec<u64> = Vec::new();
        let mut member_only_hits = std::collections::HashSet::new();
        while let Some(token) = queue.pop() {
            let Some(entries) = self.by_name.get(&token) else {
                continue;
            };
            for entry in entries {
                if entry.member_only {
                    member_only_hits.insert(token.clone());
                    continue;
                }
                matched.push(hash_one(&(&token, entry.digest)));
                for extra in &entry.extra_tokens {
                    if seen.insert(extra.clone()) {
                        queue.push(extra.clone());
                    }
                }
            }
        }
        matched.sort_unstable();
        matched.dedup();
        self.universal_seen = seen;
        self.universal_matched = matched;
        self.universal_member_only = member_only_hits;
    }

    fn add(&mut self, names: &[String], digest: u64, extra_tokens: Vec<String>, member_only: bool) {
        let mut seen = std::collections::HashSet::new();
        let mut keyed: Vec<String> = names.to_vec();
        keyed.extend(names.iter().map(|n| fuzzy_norm(n)).filter(|n| !n.is_empty()));
        for name in &keyed {
            if !seen.insert(name.as_str()) {
                continue;
            }
            self.by_name.entry(name.clone()).or_default().push(InterfaceSliceEntry {
                digest,
                extra_tokens: extra_tokens.clone(),
                member_only,
            });
        }
    }

    /// Digest of every indexed row addressed by the module's tokens, closed
    /// over the identifiers inside matched payloads. Order-independent: the
    /// matched (name, row) digests are sorted before hashing, so HashMap
    /// iteration order cannot perturb the result. Absence is observable too — a
    /// row that appears or disappears under a module's token changes the digest.
    pub(crate) fn digest_for_tokens(&self, tokens: &ModuleTokens) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut matched = self.universal_matched.clone();
        let mut local_seen: std::collections::HashSet<&str> = std::collections::HashSet::with_capacity(tokens.all.len());
        let mut queue: Vec<&str> = Vec::with_capacity(tokens.all.len());
        for token in &tokens.all {
            let s = token.as_str();
            if !self.universal_seen.contains(s) && local_seen.insert(s) {
                queue.push(s);
            }
        }
        for token in &tokens.members {
            let s = token.as_str();
            if self.universal_member_only.contains(s) {
                if let Some(entries) = self.by_name.get(s) {
                    for entry in entries {
                        if entry.member_only {
                            matched.push(hash_one(&(s, entry.digest)));
                            for extra in &entry.extra_tokens {
                                let es = extra.as_str();
                                if !self.universal_seen.contains(es) && local_seen.insert(es) {
                                    queue.push(es);
                                }
                            }
                        }
                    }
                }
            }
        }
        while let Some(token) = queue.pop() {
            let Some(entries) = self.by_name.get(token) else {
                continue;
            };
            let is_member = tokens.members.contains(token);
            for entry in entries {
                if entry.member_only && !is_member {
                    continue;
                }
                matched.push(hash_one(&(token, entry.digest)));
                for extra in &entry.extra_tokens {
                    let es = extra.as_str();
                    if !self.universal_seen.contains(es) && local_seen.insert(es) {
                        queue.push(es);
                    }
                }
            }
        }
        matched.sort_unstable();
        matched.dedup();
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        matched.len().hash(&mut hasher);
        for digest in matched {
            digest.hash(&mut hasher);
        }
        hasher.finish()
    }

    /// Dependency digest for one module given its source text.
    pub(crate) fn digest_for_source(&self, source: &str) -> u64 {
        self.digest_for_tokens(&ModuleTokens::of_source(source))
    }
}

/// Identifiers inside a span-free Debug payload (type names, field names,
/// variant names, expression atoms), used as the transitive seeds of a slice.
fn payload_tokens(payload: &str) -> Vec<String> {
    let mut tokens: Vec<String> = source_identifier_tokens(payload).into_iter().collect();
    tokens.sort();
    tokens
}

/// Identifiers inside the QUOTED strings of a Debug payload only. Every name a
/// declaration header refers to (type names, generic arguments, a default's
/// identifiers) is a `String` in the AST and so Debug-prints quoted, while the
/// AST's own variant and field names (`Simple`, `Some`, `name`, `args`, ...)
/// print bare. Seeding the closure with those bare words would pull every
/// user row that happens to share one (a fn named `name`) into every slice.
fn quoted_payload_tokens(payload: &str) -> Vec<String> {
    let mut tokens = std::collections::HashSet::new();
    let mut rest = payload;
    while let Some(open) = rest.find('"') {
        let after = &rest[open + 1..];
        let mut end = after.len();
        let mut escaped = false;
        for (idx, ch) in after.char_indices() {
            match ch {
                '\\' if !escaped => escaped = true,
                '"' if !escaped => {
                    end = idx;
                    break;
                }
                _ => escaped = false,
            }
        }
        tokens.extend(source_identifier_tokens(&after[..end]));
        rest = if end < after.len() { &after[end + 1..] } else { "" };
    }
    let mut out: Vec<String> = tokens.into_iter().collect();
    out.sort();
    out
}

/// The component hashes of the global build fingerprint. Stored in the
/// per-build manifest so a full-rebuild reason can name WHICH input changed.
///
/// `layout` is the whole-closure interface digest. It is recorded for the
/// manifest / `[layout-fp]` diagnostics only and is NOT part of `combined()`:
/// folding it into every object key made any interface change anywhere — or
/// any change to the closure's file set — invalidate every module
/// (`compiled=1367 reused=0` on a two-file edit). Each module's object now
/// keys on its own interface slice (`InterfaceSliceIndex`) instead.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct GlobalBuildFingerprint {
    pub producer: u64,
    pub opt_level: u64,
    pub entry_closure: u64,
    pub target: u64,
    pub linker_script: u64,
    pub layout: u64,
    pub instrumentation: u64,
}

impl GlobalBuildFingerprint {
    /// Collapse the whole-build components into a single digest folded into
    /// each object key. Every component here is one that changes the bytes of
    /// EVERY module's object; `layout` is deliberately excluded (see the struct
    /// doc) because it is per-module in nature.
    pub(crate) fn combined(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.producer.hash(&mut hasher);
        self.opt_level.hash(&mut hasher);
        self.entry_closure.hash(&mut hasher);
        self.target.hash(&mut hasher);
        self.linker_script.hash(&mut hasher);
        self.instrumentation.hash(&mut hasher);
        hasher.finish()
    }

    /// Human-readable name of the first component that differs from `prev`
    /// (used to explain a full rebuild). Returns None when unchanged. A
    /// `layout` difference is not a full-rebuild reason: it means SOME
    /// interface changed, and only the modules whose slice covers it rebuild.
    pub(crate) fn changed_reason(&self, prev: &GlobalBuildFingerprint) -> Option<&'static str> {
        if self.producer != prev.producer {
            Some("compiler producer changed")
        } else if self.opt_level != prev.opt_level {
            Some("opt-level changed")
        } else if self.entry_closure != prev.entry_closure {
            Some("entry-closure flag changed")
        } else if self.target != prev.target {
            Some("target changed")
        } else if self.linker_script != prev.linker_script {
            Some("linker script changed")
        } else if self.instrumentation != prev.instrumentation {
            Some("codegen instrumentation changed")
        } else {
            None
        }
    }

    /// One-line, pre-compile description of how this build's global inputs
    /// differ from the previous build's manifest (`None` = no manifest yet).
    /// Names the changed whole-build component, or states that only the
    /// per-module interface slices can invalidate objects. Diagnostic only: it
    /// never influences a cache key.
    pub(crate) fn describe_change(&self, prev: Option<&GlobalBuildFingerprint>) -> String {
        match prev {
            None => "no previous manifest (first build in this cache scope)".to_string(),
            Some(prev) => match self.changed_reason(prev) {
                Some(why) => format!("full rebuild expected: {why}"),
                None if self.layout != prev.layout => {
                    "interface layout changed; only modules whose interface slice covers it rebuild".to_string()
                }
                None => "global inputs unchanged".to_string(),
            },
        }
    }

    /// Serialize to the manifest line format used beside cached objects.
    pub(crate) fn to_manifest_line(&self) -> String {
        format!(
            "producer={:016x};opt={:016x};ec={:016x};t={:016x};ls={:016x};layout={:016x};instr={:016x}",
            self.producer,
            self.opt_level,
            self.entry_closure,
            self.target,
            self.linker_script,
            self.layout,
            self.instrumentation
        )
    }

    /// Parse a manifest line produced by `to_manifest_line`.
    pub(crate) fn from_manifest_line(line: &str) -> Option<GlobalBuildFingerprint> {
        let mut fp = GlobalBuildFingerprint {
            producer: 0,
            opt_level: 0,
            entry_closure: 0,
            target: 0,
            linker_script: 0,
            layout: 0,
            instrumentation: 0,
        };
        let mut seen = 0;
        for part in line.trim().split(';') {
            let (key, val) = part.split_once('=')?;
            let n = u64::from_str_radix(val.trim(), 16).ok()?;
            match key.trim() {
                "producer" => fp.producer = n,
                "opt" => fp.opt_level = n,
                "ec" => fp.entry_closure = n,
                "t" => fp.target = n,
                "ls" => fp.linker_script = n,
                "layout" => fp.layout = n,
                "instr" => fp.instrumentation = n,
                _ => continue,
            }
            seen += 1;
        }
        if seen == 7 {
            Some(fp)
        } else {
            None
        }
    }
}

/// Recursively collect .spl files from a directory.
/// Skips broken symlinks and non-regular files.
pub(crate) fn collect_spl_files_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        let ft = match entry.file_type() {
            Ok(ft) => ft,
            Err(_) => continue,
        };
        if ft.is_dir() {
            collect_spl_files_recursive(&path, out);
        } else if ft.is_symlink() {
            if path.is_file() && path.extension().is_some_and(|e| e == "spl") {
                out.push(path);
            }
        } else if path.extension().is_some_and(|e| e == "spl") {
            if path.is_file() {
                out.push(path);
            }
        }
    }
}

/// Find the best source root for a given file from a list of source directories.
/// Returns the most specific (deepest) source dir that contains the file,
/// or falls back to the fallback root.
///
/// When more than one configured source dir is a real directory, this mirrors
/// `NativeProjectBuilder::effective_source_root_for`: it relativizes against the
/// *common ancestor* of all the valid source dirs rather than the single deepest
/// match, so sibling `--source` roots (e.g. `src/app` + `src/compiler`) keep the
/// segment that distinguishes them instead of both collapsing to the same
/// sanitized module name. Single-root configurations are unaffected.
pub(crate) fn source_root_for_file(file_path: &Path, source_dirs: &[PathBuf], fallback: &Path) -> PathBuf {
    let canonical_path = safe_canonicalize(file_path);
    let mut best: Option<PathBuf> = None;
    let mut best_depth = 0usize;
    let mut valid_dirs: Vec<PathBuf> = Vec::new();
    for dir in source_dirs {
        let canonical_dir = safe_canonicalize(dir);
        if !canonical_dir.is_dir() {
            continue;
        }
        valid_dirs.push(canonical_dir.clone());
        if canonical_path.starts_with(&canonical_dir) {
            let depth = canonical_dir.components().count();
            if depth > best_depth {
                best_depth = depth;
                best = Some(canonical_dir);
            }
        }
    }
    if best.is_some() && valid_dirs.len() > 1 {
        if let Some(ancestor) = common_ancestor_of_dirs(&valid_dirs) {
            return ancestor;
        }
    }
    best.unwrap_or_else(|| fallback.to_path_buf())
}

/// Longest common path-component ancestor of `dirs`, or `None` if `dirs` is
/// empty or the paths share no component (e.g. different filesystem roots on
/// Windows). Used to relativize a file against the shared root of several
/// sibling `--source` directories instead of the one directory that happens to
/// contain it, which would otherwise discard the segment that makes sibling
/// roots distinguishable (see `effective_source_root_for` / `source_root_for_file`).
fn common_ancestor_of_dirs(dirs: &[PathBuf]) -> Option<PathBuf> {
    let mut iter = dirs.iter();
    let first = iter.next()?;
    let mut common: Vec<std::path::Component> = first.components().collect();
    for dir in iter {
        let comps: Vec<std::path::Component> = dir.components().collect();
        let shared = common.iter().zip(comps.iter()).take_while(|(a, b)| a == b).count();
        common.truncate(shared);
        if common.is_empty() {
            return None;
        }
    }
    if common.is_empty() {
        None
    } else {
        Some(common.into_iter().collect())
    }
}
