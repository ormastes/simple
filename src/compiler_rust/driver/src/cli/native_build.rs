//! CLI handler for `simple native-build`: compile a Simple project to a native binary.
//!
//! Usage:
//!   simple native-build [options]
//!
//! Options:
//!   --source <dir>      Source directory (can be repeated; default: src/compiler, src/app, src/lib)
//!   -o <path>           Output binary path (default: bin/simple_native)
//!   --entry <file>      Entry file whose main() becomes the program entry point
//!                        (default: src/app/cli/main.spl if it exists)
//!   --verbose           Verbose output
//!   --strip             Strip symbols from output
//!   --threads <n>       Number of compilation threads (default: all CPUs for
//!                        cranelift, clamped to 4 for llvm -- see LLVM_DEFAULT_MAX_THREADS
//!                        in pipeline/native_project/mod.rs)
//!   --low-memory        Force single-worker compilation regardless of backend/--threads
//!   --timeout <secs>    Per-file compilation timeout (default: 300)
//!   --no-incremental    Disable incremental compilation
//!   --clean             Force clean rebuild (delete cache)
//!   --cache-dir <dir>   Cache directory for incremental builds
//!   --no-mangle         Disable name mangling (enabled by default for symbol collision avoidance)
//!   --backend <name>    Compilation backend (cranelift, llvm)
//!   --cpu <name>        CPU profile: default, native, x86-64-v1..v4
//!   --runtime-bundle <mode> Runtime lane to link (auto, simple-core, core-c-bootstrap)
//!   --mode <name>       Pure-Simple build mode name accepted for bootstrap compatibility:
//!                        one-binary (default) or dynload. The Rust seed NEVER builds
//!                        dynload -- it always emits a single native artifact -- so an
//!                        explicit `--mode dynload` is SKIPPED with a named notice
//!                        (E-SEED-NATIVE-BUILD-MODE-DYNLOAD-UNSUPPORTED) rather than
//!                        silently ignored. See `seed_build_mode_notice`.
//!   --emit-archive      Emit a static archive from Simple objects instead of linking an executable
//!   --entry-closure     Compile only modules reachable from --entry
//!   --help              Show help

use std::path::PathBuf;

use simple_compiler::optimizations::{format_optimization_guide, NativeOptimizationLevel};
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::is_native_codegen_backend_available;
use simple_common::target::{NativeCodegenBackend, TargetCpu};

/// Default `--mode` for the Rust seed.
///
/// The seed is bootstrap-only tooling and does not implement the dynload build
/// mode: `build_mode` is parsed and validated here and then consumed by nothing
/// -- every seed native-build emits a single native artifact. The default is
/// therefore `one-binary`, which names what the seed actually does. Optional
/// features are not built by the seed unless explicitly requested.
pub(crate) const SEED_DEFAULT_BUILD_MODE: &str = "one-binary";

/// Named skip notice for a build mode the Rust seed cannot honour.
///
/// Policy: an unimplemented optional path is disabled *visibly*, never silently
/// half-working and never deleted. An explicit `--mode dynload` is accepted for
/// bootstrap-script compatibility but is a no-op in the seed, so it emits a
/// named code instead of passing unremarked.
///
/// TODO(seed-dynload): if phase 2 ever genuinely needs the seed to produce
/// dynload artifacts, implement it here and drop this notice. Until then the
/// dynload lane belongs to the pure-Simple compiler only.
pub(crate) fn seed_build_mode_notice(mode: &str) -> Option<String> {
    if mode == "dynload" {
        Some(format!(
            "note: E-SEED-NATIVE-BUILD-MODE-DYNLOAD-UNSUPPORTED: --mode '{}' is not \
             implemented by the Rust seed and is SKIPPED; emitting a single native \
             artifact (--mode {}) instead",
            mode, SEED_DEFAULT_BUILD_MODE
        ))
    } else {
        None
    }
}

fn is_valid_runtime_bundle(value: &str) -> bool {
    matches!(
        value,
        "auto"
            | "simple-core"
            | "simple_core"
            | "core-c-bootstrap"
            | "core_c_bootstrap"
            | "runtime"
            | "core"
            | "core-c"
            | "core_c"
            | "host-gpu"
            | "host_gpu"
            | "gpu"
            // Explicit vulkan native_all lane for ordinary GPU entries (Blocker 8).
            | "host-gpu-native-all"
            | "host_gpu_native_all"
            // Link the SHARED runtime (libsimple_runtime.so) rather than a
            // static archive. Accepted only for the Stage4 compiler entry --
            // `selected_runtime_library` refuses it for anything else -- so
            // naming it here widens the CLI vocabulary, not the set of entries
            // whose link changes.
            | "dynamic-runtime"
            | "dynamic_runtime"
            | "dynamic"
            | "shared-runtime"
            | "shared_runtime"
    )
}

fn is_removed_runtime_bundle(value: &str) -> bool {
    matches!(
        value,
        "hosted" | "rust-hosted" | "rust_hosted" | "hosted-runtime" | "rust-runtime" | "all"
    )
}

fn is_allowed_runtime_bundle(value: &str, bootstrap: bool) -> bool {
    is_valid_runtime_bundle(value) || (bootstrap && value == "rust-hosted")
}

fn normalize_backend(value: &str) -> Result<String, String> {
    let normalized = match value.trim().to_ascii_lowercase().as_str() {
        "llvm-lib" | "llvmlib" => "llvm".to_string(),
        other => other.to_string(),
    };
    let backend = normalized
        .parse::<NativeCodegenBackend>()
        .map_err(|_| format!("invalid --backend value '{}'. Expected one of: llvm, cranelift", value))?;
    if !is_native_codegen_backend_available(backend) {
        return Err(format!(
            "native backend '{}' is not available in this build; rebuild the Rust driver with --features llvm or use --backend cranelift",
            backend
        ));
    }
    Ok(backend.to_string())
}

pub(crate) fn seed_phased_route_debug_gate(
    args: &[String],
    file_workers_env: &str,
    hir_sharding_env: &str,
    mir_sharding_env: &str,
    mir_shard_count_env: &str,
    _allow_phased_debug_env: &str,
) -> Result<(), String> {
    let fw_raw = file_workers_env.trim();
    let fw = if fw_raw.is_empty() { "1" } else { fw_raw };
    if fw != "1" && fw != "0" {
        return Err(format!(
            "refused: SIMPLE_FILE_WORKERS={} is invalid (boolean flag: 1=file -> obj only); use --threads or SIMPLE_NATIVE_BUILD_THREADS for worker count",
            fw
        ));
    }
    let mut i = 1usize; // skip "native-build"
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--" {
            break;
        }
        if arg == "--build-mode" {
            if args.get(i + 1).map(|s| s.as_str()) == Some("phased") {
                return Err("refused: --build-mode=phased (phased HIR/MIR/OBJ) is permanently disabled; only file -> obj builds are supported".to_string());
            }
            i += 2;
            continue;
        }
        if arg == "--compile-mode" {
            if let Some(mode) = args.get(i + 1).map(|s| s.as_str()) {
                if matches!(mode, "shard" | "phase") {
                    return Err(format!(
                        "refused: --compile-mode={} (phased HIR/MIR/OBJ) is permanently disabled; only file -> obj builds are supported",
                        mode
                    ));
                }
            }
            i += 2;
            continue;
        }
        if arg == "--build-mode=phased"
            || arg == "--compile-mode=shard"
            || arg == "--compile-mode=phase"
            || arg == "--no-file-workers"
            || arg == "--hir-shards"
            || arg.starts_with("--hir-shards=")
            || arg == "--mir-parallel"
            || arg.starts_with("--mir-parallel=")
            || arg == "--parse-shards"
            || arg.starts_with("--parse-shards=")
            || arg == "--parse-sharding"
            || arg == "--parse-sharding=1"
            || arg == "--parse-sharding=true"
        {
            return Err(format!(
                "refused: {} (phased HIR/MIR/OBJ) is permanently disabled; only file -> obj builds are supported",
                arg
            ));
        }
        if arg == "--source"
            || arg == "--entry"
            || arg == "-o"
            || arg == "--output"
            || arg == "--target"
            || arg == "--backend"
            || arg == "--cpu"
            || arg == "--threads"
            || arg == "--timeout"
            || arg == "--cache-dir"
            || arg == "--runtime-path"
            || arg == "--runtime-bundle"
            || arg == "--linker-script"
            || arg == "--opt-level"
            || arg == "--mode"
        {
            i += 2;
            continue;
        }
        i += 1;
    }
    let msc = mir_shard_count_env.trim();
    if !msc.is_empty() && msc != "0" {
        return Err(format!(
            "refused: SIMPLE_MIR_SHARD_COUNT={} selects phased MIR sharding, which is permanently disabled; only file -> obj builds are supported",
            msc
        ));
    }
    let hir = hir_sharding_env.trim();
    let mir = mir_sharding_env.trim();
    if hir == "1" || mir == "1" {
        return Err("refused: SIMPLE_HIR_SHARDING=1/SIMPLE_MIR_SHARDING=1 selects phased HIR/MIR/OBJ, which is permanently disabled; only file -> obj builds are supported".to_string());
    }
    if fw == "0" && (hir != "0" || mir != "0") {
        return Err("refused: SIMPLE_FILE_WORKERS=0 requires both SIMPLE_HIR_SHARDING=0 and SIMPLE_MIR_SHARDING=0 for isolated single-unit builds (phased HIR/MIR/OBJ is permanently disabled; only file -> obj builds are supported)".to_string());
    }
    if mir == "0" && hir != "0" {
        return Err("refused: SIMPLE_MIR_SHARDING=0 without SIMPLE_HIR_SHARDING=0 is permanently disabled; only file -> obj builds are supported".to_string());
    }
    Ok(())
}

pub fn handle_native_build(args: &[String]) -> i32 {
    // Enforce SIMPLE_MEMORY_LIMIT_MB: native compilation never polls the
    // interpreter watchdog flag, so a runaway must be killed by the guard.
    simple_compiler::watchdog::start_memory_guard("native-build");
    if let Err(msg) = seed_phased_route_debug_gate(
        args,
        &std::env::var("SIMPLE_FILE_WORKERS").unwrap_or_default(),
        &std::env::var("SIMPLE_HIR_SHARDING").unwrap_or_default(),
        &std::env::var("SIMPLE_MIR_SHARDING").unwrap_or_default(),
        &std::env::var("SIMPLE_MIR_SHARD_COUNT").unwrap_or_default(),
        &std::env::var("SIMPLE_ALLOW_PHASED_DEBUG_BUILD").unwrap_or_default(),
    ) {
        eprintln!("error: {}", msg);
        return 1;
    }
    let mut source_dirs: Vec<PathBuf> = Vec::new();
    let mut output: Option<PathBuf> = None;
    let mut entry_file: Option<PathBuf> = None;
    let mut verbose = false;
    let mut strip = false;
    let mut threads: Option<usize> = None;
    let mut low_memory = false;
    // Large legitimate files need >60s; raised to avoid spurious bootstrap aborts.
    let mut timeout = simple_compiler::pipeline::native_project::DEFAULT_NATIVE_FILE_TIMEOUT_SECS;
    let mut incremental = true;
    let mut clean = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut no_mangle = false;
    let mut backend = String::new();
    let mut cpu: Option<TargetCpu> = None;
    let mut runtime_path: Option<PathBuf> = None;
    let mut runtime_bundle = String::from("auto");
    let mut entry_closure = false;
    let mut entry_closure_explicit = false;
    let mut emit_archive = false;
    let mut target_triple: Option<String> = None;
    let mut linker_script: Option<PathBuf> = None;
    let mut opt_level = NativeOptimizationLevel::default_for_native_executable();
    let mut build_mode = String::from(SEED_DEFAULT_BUILD_MODE);
    // M4 (LLVM mem-infra lane): `--sanitize` and `--mem-infra=asan` are two
    // spellings of the same request; both fold into one bool. See
    // `NativeBuildConfig::sanitize` and `doc/05_design/compiler/backend/m4_llvm_mem_infra_design.md`.
    let mut sanitize = false;
    // M4: `--memprof` and `--mem-infra=memprof` are two spellings of the same
    // request, mirroring `sanitize` above. See `NativeBuildConfig::memprof`.
    let mut memprof = false;

    // Parse arguments
    let mut i = 1; // Skip "native-build"
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => {
                print_help();
                return 0;
            }
            "--list-optimizations" => {
                println!("{}", format_optimization_guide());
                return 0;
            }
            "--source" => {
                if i + 1 < args.len() {
                    source_dirs.push(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("error: --source requires a directory path");
                    return 1;
                }
            }
            "-o" | "--output" => {
                if i + 1 < args.len() {
                    output = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("error: -o requires an output path");
                    return 1;
                }
            }
            "--entry" => {
                if i + 1 < args.len() {
                    entry_file = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("error: --entry requires a file path");
                    return 1;
                }
            }
            "--verbose" | "-v" => {
                verbose = true;
                i += 1;
            }
            "--strip" => {
                strip = true;
                i += 1;
            }
            "--threads" => {
                if i + 1 < args.len() {
                    match args[i + 1].parse() {
                        Ok(n) => threads = Some(n),
                        Err(_) => {
                            eprintln!("error: --threads requires a number");
                            return 1;
                        }
                    }
                    i += 2;
                } else {
                    eprintln!("error: --threads requires a number");
                    return 1;
                }
            }
            "--low-memory" => {
                // Forces single-worker compilation regardless of backend or
                // host core count. Previously this flag was UNRECOGNIZED here
                // and silently fell through to the `other => source_dirs.push(..)`
                // catch-all below -- i.e. it was pushed as a (nonexistent)
                // source directory and did nothing whatsoever to bound
                // memory. Every caller that passed `--low-memory` believing
                // it throttled parallelism (e.g.
                // scripts/bootstrap/bootstrap-from-scratch.sh) was getting a
                // no-op. See NativeBuildConfig::low_memory / init_rayon_pool
                // in pipeline/native_project/mod.rs for the actual effect.
                low_memory = true;
                i += 1;
            }
            "--timeout" => {
                if i + 1 < args.len() {
                    match args[i + 1].parse() {
                        Ok(t) => timeout = t,
                        Err(_) => {
                            eprintln!("error: --timeout requires a number");
                            return 1;
                        }
                    }
                    i += 2;
                } else {
                    eprintln!("error: --timeout requires a number");
                    return 1;
                }
            }
            "--no-incremental" => {
                incremental = false;
                i += 1;
            }
            "--clean" => {
                clean = true;
                i += 1;
            }
            "--cache-dir" => {
                if i + 1 < args.len() {
                    cache_dir = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("error: --cache-dir requires a directory path");
                    return 1;
                }
            }
            // Declare this lane's private cache scope. Entries produced under one
            // scope are unreachable from another, so concurrent bootstrap lanes
            // sharing a --cache-dir cannot poison each other.
            // doc/05_design/compiler/incremental_build/per_lane_private_caches.md
            "--cache-scope" => {
                if i + 1 < args.len() {
                    std::env::set_var("SIMPLE_CACHE_SCOPE", &args[i + 1]);
                    i += 2;
                } else {
                    eprintln!("error: --cache-scope requires a scope name");
                    return 1;
                }
            }
            "--no-mangle" => {
                no_mangle = true;
                i += 1;
            }
            "--backend" => {
                if i + 1 < args.len() {
                    backend = args[i + 1].clone();
                    i += 2;
                } else {
                    eprintln!("error: --backend requires a value (cranelift or llvm)");
                    return 1;
                }
            }
            other if other.starts_with("--backend=") => {
                backend = other.strip_prefix("--backend=").unwrap_or("").to_string();
                i += 1;
            }
            "--sanitize" => {
                sanitize = true;
                i += 1;
            }
            "--memprof" => {
                memprof = true;
                i += 1;
            }
            other if other.starts_with("--mem-infra=") => {
                let requested = other.strip_prefix("--mem-infra=").unwrap_or("");
                // Deliberately NOT expanding "auto" here: that expansion is
                // backend-conditional (`mem_infra_auto_rows` in
                // `src/lib/common/mem_infra/config.spl`) and CLI args parse
                // in one left-to-right pass, so `--mem-infra=auto` could
                // precede `--backend=`. Only the explicit "asan"/"memprof"
                // rows are safe to act on order-independently.
                if requested.split(',').any(|row| row == "asan") {
                    sanitize = true;
                }
                if requested.split(',').any(|row| row == "memprof") {
                    memprof = true;
                }
                i += 1;
            }
            "--cpu" => {
                if i + 1 < args.len() {
                    match args[i + 1].parse::<TargetCpu>() {
                        Ok(value) => cpu = Some(value),
                        Err(err) => {
                            eprintln!("error: invalid --cpu value '{}': {}", args[i + 1], err);
                            return 1;
                        }
                    }
                    i += 2;
                } else {
                    eprintln!("error: --cpu requires a value (default, native, x86-64-v1..v4)");
                    return 1;
                }
            }
            other if other.starts_with("--cpu=") => {
                let value = other.strip_prefix("--cpu=").unwrap_or("");
                match value.parse::<TargetCpu>() {
                    Ok(parsed) => cpu = Some(parsed),
                    Err(err) => {
                        eprintln!("error: invalid --cpu value '{}': {}", value, err);
                        return 1;
                    }
                }
                i += 1;
            }
            "--runtime-path" => {
                if i + 1 < args.len() {
                    runtime_path = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("error: --runtime-path requires a directory path");
                    return 1;
                }
            }
            other if other.starts_with("--runtime-path=") => {
                runtime_path = Some(PathBuf::from(other.strip_prefix("--runtime-path=").unwrap_or("")));
                i += 1;
            }
            "--runtime-bundle" => {
                if i + 1 < args.len() {
                    runtime_bundle = args[i + 1].clone();
                    i += 2;
                } else {
                    eprintln!(
                        "error: --runtime-bundle requires a value (auto, simple-core, core-c-bootstrap, host-gpu, host-gpu-native-all, dynamic-runtime)"
                    );
                    return 1;
                }
            }
            other if other.starts_with("--runtime-bundle=") => {
                runtime_bundle = other.strip_prefix("--runtime-bundle=").unwrap_or("auto").to_string();
                i += 1;
            }
            // Debug-info flags reach here now that the driver no longer strips
            // `--debug` after `native-build`; this lane has no debug-info knob.
            "--debug" | "-g" => {
                i += 1;
            }
            "--mode" | "--build-mode" => {
                if i + 1 < args.len() {
                    build_mode = args[i + 1].clone();
                    i += 2;
                } else {
                    eprintln!("error: --mode requires dynload or one-binary");
                    return 1;
                }
            }
            other if other.starts_with("--mode=") => {
                let value = other.strip_prefix("--mode=").unwrap_or("");
                build_mode = if value.is_empty() {
                    SEED_DEFAULT_BUILD_MODE.to_string()
                } else {
                    value.to_string()
                };
                i += 1;
            }
            other if other.starts_with("--build-mode=") => {
                let value = other.strip_prefix("--build-mode=").unwrap_or("");
                build_mode = if value.is_empty() {
                    SEED_DEFAULT_BUILD_MODE.to_string()
                } else {
                    value.to_string()
                };
                i += 1;
            }
            "--entry-closure" => {
                entry_closure = true;
                entry_closure_explicit = true;
                i += 1;
            }
            "--no-entry-closure" => {
                entry_closure = false;
                entry_closure_explicit = true;
                i += 1;
            }
            "--emit-archive" => {
                emit_archive = true;
                i += 1;
            }
            "--target" => {
                if i + 1 < args.len() {
                    target_triple = Some(args[i + 1].clone());
                    i += 2;
                } else {
                    eprintln!("error: --target requires a target triple (e.g. riscv32-unknown-none)");
                    return 1;
                }
            }
            other if other.starts_with("--target=") => {
                target_triple = Some(other.strip_prefix("--target=").unwrap_or("").to_string());
                i += 1;
            }
            "--linker-script" => {
                if i + 1 < args.len() {
                    linker_script = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("error: --linker-script requires a file path");
                    return 1;
                }
            }
            other if other.starts_with("--linker-script=") => {
                linker_script = Some(PathBuf::from(other.strip_prefix("--linker-script=").unwrap_or("")));
                i += 1;
            }
            "--opt-level" => {
                if i + 1 < args.len() {
                    match NativeOptimizationLevel::parse(&args[i + 1]) {
                        Ok(level) => opt_level = level,
                        Err(err) => {
                            eprintln!("error: {}", err);
                            return 1;
                        }
                    }
                    i += 2;
                } else {
                    eprintln!("error: --opt-level requires a value");
                    return 1;
                }
            }
            other if other.starts_with("--opt-level=") => {
                match NativeOptimizationLevel::parse(other.strip_prefix("--opt-level=").unwrap_or("")) {
                    Ok(level) => opt_level = level,
                    Err(err) => {
                        eprintln!("error: {}", err);
                        return 1;
                    }
                }
                i += 1;
            }
            other => {
                // A positional FILE is the ENTRY POINT, not a source directory.
                //
                // Treating a `.spl` file as a source dir made it contribute
                // nothing to discovery (nothing walks a non-directory), and
                // `entry_file` then fell through to its silent default of
                // `src/app/cli/main.spl` below -- so `native-build <fixture>.spl`
                // built the entire compiler CLI closure instead of the fixture.
                // Measured: a 12-line fixture emitted 422 object files and had
                // not finished after 300s, while the identical build with
                // `--entry <same file>` takes 2.4s and compiles 2 modules.
                //
                // Only the FIRST positional file becomes the entry; a later one
                // is still pushed as a source path rather than silently
                // overriding it, and an explicit `--entry` always wins because
                // this only fills an empty slot.
                let candidate = PathBuf::from(other);
                if entry_file.is_none() && candidate.is_file() {
                    entry_file = Some(candidate);
                } else {
                    source_dirs.push(candidate);
                }
                i += 1;
            }
        }
    }

    if build_mode != "dynload" && build_mode != "one-binary" {
        eprintln!("error: invalid --mode '{}'. Expected dynload or one-binary", build_mode);
        return 1;
    }
    if let Some(notice) = seed_build_mode_notice(&build_mode) {
        eprintln!("{}", notice);
    }

    let bootstrap = std::env::var("SIMPLE_BOOTSTRAP").as_deref() == Ok("1");
    if !is_allowed_runtime_bundle(&runtime_bundle, bootstrap) {
        if is_removed_runtime_bundle(&runtime_bundle) {
            eprintln!(
                "error: runtime bundle '{}' was removed; use simple-core or core-c-bootstrap",
                runtime_bundle
            );
            return 1;
        }
        eprintln!(
            "error: invalid --runtime-bundle value '{}'. Expected one of: auto, simple-core, core-c-bootstrap, host-gpu, host-gpu-native-all, dynamic-runtime, runtime",
            runtime_bundle
        );
        return 1;
    }

    // Defaults
    let project_root = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    if source_dirs.is_empty() {
        source_dirs.push(project_root.join("src/compiler"));
        source_dirs.push(project_root.join("src/app"));
        source_dirs.push(project_root.join("src/lib"));
    }
    let output = output.unwrap_or_else(|| project_root.join("bin/simple_native"));

    // Auto-default entry file: if not specified and src/app/cli/main.spl exists, use it
    let entry_file = entry_file.or_else(|| {
        let default_entry = project_root.join("src/app/cli/main.spl");
        if default_entry.exists() {
            Some(default_entry)
        } else {
            None
        }
    });

    // When --entry is provided, default to entry-closure discovery so only
    // reachable modules are compiled. This avoids pulling in wrong-arch code
    // (e.g. RISC-V baremetal asm on x86_64) from broad --source dirs like src/lib.
    // Callers can still pass --no-entry-closure to force full-scan if needed.
    if entry_file.is_some() && !entry_closure && !entry_closure_explicit {
        entry_closure = true;
    }

    // Ensure output directory exists
    if let Some(parent) = output.parent() {
        if !parent.exists() {
            if let Err(e) = std::fs::create_dir_all(parent) {
                eprintln!("error: cannot create output directory: {}", e);
                return 1;
            }
        }
    }

    if verbose {
        eprintln!("Simple Native Build");
        eprintln!("  Source dirs: {:?}", source_dirs);
        eprintln!("  Output: {}", output.display());
        eprintln!(
            "  Entry: {}",
            entry_file
                .as_ref()
                .map_or("(none)".to_string(), |p| p.display().to_string())
        );
        eprintln!("  Threads: {}", threads.map_or("auto".to_string(), |n| n.to_string()));
        eprintln!("  Low memory: {}", low_memory);
        eprintln!("  Timeout: {}s", timeout);
        eprintln!("  Incremental: {}", incremental);
        eprintln!("  Mangle: {}", !no_mangle);
        if !backend.is_empty() {
            eprintln!("  Backend: {}", backend);
        }
        if let Some(ref selected_cpu) = cpu {
            eprintln!("  CPU: {}", selected_cpu);
        }
        if let Some(ref rp) = runtime_path {
            eprintln!("  Runtime path: {}", rp.display());
        }
        eprintln!("  Runtime bundle: {}", runtime_bundle);
        eprintln!("  Entry closure: {}", entry_closure);
        eprintln!("  Emit archive: {}", emit_archive);
        eprintln!("  Opt level: {}", opt_level.as_str());
    }

    // Set runtime path override before building
    if let Some(ref rp) = runtime_path {
        simple_compiler::pipeline::native_project::set_runtime_path_override(rp.clone());
        // Also set env vars in-process as fallback
        unsafe {
            std::env::set_var("SIMPLE_RUNTIME_PATH", rp);
        }
    }

    // Set target override before building (used by compile_file_to_object)
    // Parse target triple if provided
    let target = if let Some(ref triple) = target_triple {
        match simple_common::target::Target::parse(triple) {
            Ok(t) => Some(t),
            Err(e) => {
                eprintln!("error: invalid target triple '{}': {}", triple, e);
                return 1;
            }
        }
    } else {
        None
    };

    let mut config = NativeBuildConfig {
        file_timeout: timeout,
        verbose,
        strip,
        num_threads: threads,
        incremental,
        clean,
        cache_dir,
        no_mangle,
        runtime_path,
        runtime_bundle,
        entry_closure,
        target,
        linker_script,
        opt_level,
        emit_archive,
        // SIMPLE_NATIVE_INCREMENTAL=1 no longer gates cache-key correctness (the
        // hardened per-module key is unconditional whenever the object cache is
        // live, see native_project/mod.rs:836-841); it only enables the
        // `[native-incremental] N reused / M rebuilt` receipt line. Also note this
        // Rust handler is reached only via SIMPLE_NATIVE_BUILD_RUST=1 or a
        // cross-target executable build (see dispatch_command in driver/src/main.rs)
        // -- plain `bin/simple native-build` runs the pure-Simple driver instead
        // (src/compiler/80.driver/driver_aot_native_output.spl), whose receipt is
        // `[NATIVE] cache hit: <module>` and which this flag does not affect at all.
        incremental_hardening: std::env::var("SIMPLE_NATIVE_INCREMENTAL").as_deref() == Ok("1"),
        sanitize,
        memprof,
        low_memory,
        ..Default::default()
    };
    // cranelift has no rv32 codegen backend; default rv32 targets to LLVM when the
    // user did not pass an explicit --backend (explicit --backend still wins above).
    if backend.is_empty() && config.target.as_ref().map(|t| t.arch) == Some(simple_common::target::TargetArch::Riscv32)
    {
        backend = "llvm".to_string();
    }
    if !backend.is_empty() {
        let normalized = match normalize_backend(&backend) {
            Ok(value) => value,
            Err(err) => {
                eprintln!("error: {}", err);
                return 1;
            }
        };
        config.backend = normalized.clone();
        // Set env var so compile_file_to_object can select backend.
        std::env::set_var("SIMPLE_BACKEND", &normalized);
    }
    if let Some(selected_cpu) = cpu {
        std::env::set_var("SIMPLE_NATIVE_CPU", selected_cpu.as_str());
    }
    if config.sanitize {
        // M4: asan is LLVM-only per the capability matrix
        // (`src/lib/common/mem_infra/config.spl` — `MemInfraRow(name: "asan",
        // ..., cranelift: false, llvm: true)`). A cranelift/default request
        // is a silent no-op unless we say so: no fallback exists (unlike
        // `strict`, which degrades to `harden` on cranelift), so error loudly
        // rather than pretend coverage that doesn't exist.
        if config.backend != "llvm" {
            eprintln!(
                "error: --sanitize/--mem-infra=asan requires --backend=llvm (got '{}') — asan has no cranelift fallback",
                config.backend
            );
            return 1;
        }
        std::env::set_var("SIMPLE_MEM_ASAN", "1");
    }
    if config.memprof {
        // M4: memprof is LLVM-only per the capability matrix
        // (`src/lib/common/mem_infra/config.spl` — `MemInfraRow(name:
        // "memprof", ..., cranelift: false, llvm: true)`). Same loud-error
        // policy as `sanitize` above: no fallback exists, so a
        // cranelift/default request errors rather than silently no-op'ing.
        if config.backend != "llvm" {
            eprintln!(
                "error: --memprof/--mem-infra=memprof requires --backend=llvm (got '{}') — memprof has no cranelift fallback",
                config.backend
            );
            return 1;
        }
        std::env::set_var("SIMPLE_MEM_MEMPROF", "1");
    }

    // Set target override for compile_file_to_object (thread-safe global)
    if let Some(ref t) = config.target {
        simple_compiler::pipeline::native_project::set_target_override(*t);
    }

    let planned_output = output.clone();
    let mut builder = NativeProjectBuilder::new(project_root, output).config(config);
    if let Some(entry) = entry_file {
        builder = builder.entry_file(entry);
    }
    for dir in source_dirs {
        builder = builder.source_dir(dir);
    }

    let absent_output = AbsentOutputProof::capture(&planned_output);
    let build_start = std::time::SystemTime::now();
    match builder.build() {
        Ok(result) => {
            let build_finish = std::time::SystemTime::now();
            println!(
                "Build complete: {} compiled, {} cached, {} failed",
                result.compiled, result.cached, result.failed
            );
            println!(
                "  {}: {} ({} KB)",
                if result.output.extension().and_then(|ext| ext.to_str()) == Some("a") {
                    "Archive"
                } else {
                    "Binary"
                },
                result.output.display(),
                result.binary_size / 1024
            );
            println!(
                "  Time: {:.1}s compile + {:.1}s link = {:.1}s total",
                result.compile_time.as_secs_f64(),
                result.link_time.as_secs_f64(),
                (result.compile_time + result.link_time).as_secs_f64()
            );

            if !result.failures.is_empty() && verbose {
                eprintln!("\nFailed files:");
                for (path, msg) in &result.failures {
                    eprintln!("  {}: {}", path.display(), msg);
                }
            }

            // Fail closed. Three independent conditions, every one of which
            // used to be reported as SUCCESS by the unconditional `0` below:
            //   1. one or more files failed to compile;
            //   2. the declared artifact is missing, empty, or carries no code;
            //   3. a link step ran but the artifact on disk is stale.
            if result.failed > 0 {
                eprintln!(
                    "\nerror: {} file(s) failed to compile -- build did NOT succeed",
                    result.failed
                );
                return 1;
            }
            if let ArtifactVerdict::Reject(why) = verify_build_artifact(
                &result.output,
                absent_output,
                build_start,
                build_finish,
                result.link_time > std::time::Duration::ZERO,
            )
            {
                eprintln!("\nerror: native-build reported success but {}", why);
                return 1;
            }

            0
        }
        Err(e) => {
            eprintln!("Build failed: {}", e);
            1
        }
    }
}

/// Verdict from the emitted-artifact gate.
///
/// `native-build` used to return 0 on any `Ok(result)` from the builder, so a
/// link that produced a function-less ELF (294 `FILE` symbols, 0 `FUNC`) was
/// still reported as `Build complete`. A false green is worse than a failure:
/// it destroys the evidence that something went wrong. See
/// `doc/08_tracking/bug/native_build_reports_success_for_functionless_artifact_2026-08-10.md`.
///
/// This gate NEVER fabricates anything to make a check pass -- it only reads
/// what was actually emitted and refuses to call an empty artifact a success.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ArtifactVerdict {
    /// Artifact exists and carries real content.
    Ok,
    /// Artifact is missing, empty, or contains no code.
    Reject(String),
}

fn rd_u16(b: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(off..off + 2)?.try_into().ok()?))
}
fn rd_u32(b: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(off..off + 4)?.try_into().ok()?))
}
fn rd_u64(b: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(off..off + 8)?.try_into().ok()?))
}

/// Same verdict inputs as `elf64_code_census`, read from disk without loading
/// the whole image: only the header, section table, .shstrtab and symbol
/// tables are read (bounded chunks). A 207 MB debug-info kernel ELF failed
/// `fs::read` under an 8 GB ulimit. The symbol scan stops at the first defined
/// FUNC, so `funcs` is only meaningful as `> 0`; text bytes and saw_symtab are
/// exact. `Ok(None)` = not an ELF64 LE image we can parse (bounds problems
/// included; caller treats as non-ELF). `Err` = an I/O error while reading,
/// which the caller rejects (fail closed, as the old whole-file read did).
fn elf64_code_census_file(path: &std::path::Path) -> std::io::Result<Option<(usize, u64, bool)>> {
    use std::io::{Read, Seek, SeekFrom};
    let mut f = std::fs::File::open(path)?;
    let file_len = f.metadata()?.len();
    let mut read_at = |off: u64, len: u64| -> std::io::Result<Option<Vec<u8>>> {
        match off.checked_add(len) {
            Some(end) if end <= file_len => {}
            _ => return Ok(None),
        }
        let Ok(n) = usize::try_from(len) else { return Ok(None) };
        f.seek(SeekFrom::Start(off))?;
        let mut v = vec![0u8; n];
        f.read_exact(&mut v)?;
        Ok(Some(v))
    };
    macro_rules! some_or_none {
        ($e:expr) => {
            match $e {
                Some(v) => v,
                None => return Ok(None),
            }
        };
    }
    let hdr = some_or_none!(read_at(0, 64)?);
    if &hdr[0..4] != b"\x7fELF" || hdr[4] != 2 || hdr[5] != 1 {
        return Ok(None);
    }
    let e_shoff = some_or_none!(rd_u64(&hdr, 0x28));
    let e_shentsize = some_or_none!(rd_u16(&hdr, 0x3a)) as u64;
    let e_shnum = some_or_none!(rd_u16(&hdr, 0x3c)) as u64;
    let e_shstrndx = some_or_none!(rd_u16(&hdr, 0x3e)) as u64;
    if e_shoff == 0 || e_shnum == 0 || e_shentsize < 64 || e_shstrndx >= e_shnum {
        return Ok(None);
    }
    let shdrs = some_or_none!(read_at(e_shoff, e_shnum * e_shentsize)?);
    let sh = |i: u64| -> Option<(u32, u32, u64, u64, u64)> {
        let o = (i * e_shentsize) as usize;
        Some((
            rd_u32(&shdrs, o)?,
            rd_u32(&shdrs, o + 4)?,
            rd_u64(&shdrs, o + 0x18)?,
            rd_u64(&shdrs, o + 0x20)?,
            rd_u64(&shdrs, o + 0x38)?,
        ))
    };
    const SHSTR_CAP: u64 = 16 << 20;
    let (_, _, shstr_off, shstr_size, _) = some_or_none!(sh(e_shstrndx));
    if shstr_size > SHSTR_CAP {
        return Ok(None);
    }
    let shstr = some_or_none!(read_at(shstr_off, shstr_size)?);
    let name_at = |n: u32| -> &str {
        match shstr.get(n as usize..) {
            Some(rest) => {
                let end = rest.iter().position(|&c| c == 0).unwrap_or(rest.len());
                std::str::from_utf8(&rest[..end]).unwrap_or("")
            }
            None => "",
        }
    };
    let mut text_bytes: u64 = 0;
    let mut func_syms: usize = 0;
    let mut saw_symtab = false;
    let mut symtabs = Vec::new();
    for i in 0..e_shnum {
        let Some((nm, sh_type, off, size, entsize)) = sh(i) else { continue };
        let name = name_at(nm);
        if name == ".text" || name.starts_with(".text.") {
            text_bytes = text_bytes.saturating_add(size);
        }
        if sh_type == 2 || sh_type == 11 {
            if sh_type == 2 {
                saw_symtab = true;
            }
            if entsize >= 24 {
                symtabs.push((off, size, entsize));
            }
        }
    }
    // Symbol scan in bounded chunks of whole entries; stop at the first FUNC.
    // A table running past EOF is clamped to the entries that exist, like the
    // buffer census, which scanned until `buf.get` ran out.
    const CHUNK_ENTRIES: u64 = 4096;
    'tables: for (off, size, entsize) in symtabs {
        if off >= file_len {
            continue;
        }
        let count = size.min(file_len - off) / entsize;
        let mut k = 0u64;
        while k < count {
            let n = CHUNK_ENTRIES.min(count - k);
            let chunk = some_or_none!(read_at(off + k * entsize, n * entsize)?);
            for j in 0..n as usize {
                let so = j * entsize as usize;
                if (chunk[so + 4] & 0xf) == 2 && u16::from_le_bytes([chunk[so + 6], chunk[so + 7]]) != 0 {
                    func_syms += 1;
                    break 'tables;
                }
            }
            k += n;
        }
    }
    Ok(Some((func_syms, text_bytes, saw_symtab)))
}

/// Counts (defined FUNC symbols, total .text bytes) in an ELF64 LE image.
/// Returns `None` when the image is not an ELF64 LE we can parse.
#[cfg(test)]
fn elf64_code_census(buf: &[u8]) -> Option<(usize, u64, bool)> {
    if buf.len() < 64 || &buf[0..4] != b"\x7fELF" {
        return None;
    }
    // EI_CLASS == ELFCLASS64, EI_DATA == ELFDATA2LSB
    if buf[4] != 2 || buf[5] != 1 {
        return None;
    }
    let e_shoff = rd_u64(buf, 0x28)? as usize;
    let e_shentsize = rd_u16(buf, 0x3a)? as usize;
    let e_shnum = rd_u16(buf, 0x3c)? as usize;
    let e_shstrndx = rd_u16(buf, 0x3e)? as usize;
    if e_shoff == 0 || e_shnum == 0 || e_shentsize < 64 || e_shstrndx >= e_shnum {
        return None;
    }
    let sh = |i: usize| -> Option<(u32, u32, u64, u64, u64)> {
        let o = e_shoff.checked_add(i.checked_mul(e_shentsize)?)?;
        Some((
            rd_u32(buf, o)?,          // sh_name
            rd_u32(buf, o + 4)?,      // sh_type
            rd_u64(buf, o + 0x18)?,   // sh_offset
            rd_u64(buf, o + 0x20)?,   // sh_size
            rd_u64(buf, o + 0x38)?,   // sh_entsize
        ))
    };
    let (_, _, shstr_off, shstr_size, _) = sh(e_shstrndx)?;
    let shstr = buf.get(shstr_off as usize..(shstr_off + shstr_size) as usize)?;
    let name_at = |n: u32| -> &str {
        let s = n as usize;
        match shstr.get(s..) {
            Some(rest) => {
                let end = rest.iter().position(|&c| c == 0).unwrap_or(rest.len());
                std::str::from_utf8(&rest[..end]).unwrap_or("")
            }
            None => "",
        }
    };

    let mut text_bytes: u64 = 0;
    let mut func_syms: usize = 0;
    let mut saw_symtab = false;
    for i in 0..e_shnum {
        let (nm, sh_type, off, size, entsize) = match sh(i) {
            Some(v) => v,
            None => continue,
        };
        let name = name_at(nm);
        // SHT_PROGBITS(1) with SHF_EXECINSTR is code; keep it simple and look
        // at the canonical text sections the linker emits.
        if name == ".text" || name.starts_with(".text.") {
            text_bytes = text_bytes.saturating_add(size);
        }
        // SHT_SYMTAB == 2, SHT_DYNSYM == 11
        if sh_type == 2 || sh_type == 11 {
            if sh_type == 2 {
                saw_symtab = true;
            }
            if entsize < 24 {
                continue;
            }
            let count = (size / entsize) as usize;
            for k in 0..count {
                let so = off as usize + k * entsize as usize;
                let st_info = match buf.get(so + 4) {
                    Some(v) => *v,
                    None => break,
                };
                let st_shndx = match rd_u16(buf, so + 6) {
                    Some(v) => v,
                    None => break,
                };
                // STT_FUNC == 2, defined means st_shndx != SHN_UNDEF(0)
                if (st_info & 0xf) == 2 && st_shndx != 0 {
                    func_syms += 1;
                }
            }
        }
    }
    Some((func_syms, text_bytes, saw_symtab))
}

/// One-use evidence that this exact planned output did not exist before build.
/// Metadata errors and dangling symlinks are never treated as absence.
struct AbsentOutputProof {
    path: std::path::PathBuf,
}

impl AbsentOutputProof {
    fn capture(path: &std::path::Path) -> Option<Self> {
        let resolved = resolve_emitted_output_path(path);
        let path = absolute_output_path(&resolved)?;
        match std::fs::symlink_metadata(&path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Some(Self { path }),
            _ => None,
        }
    }
}

/// A Windows GNU link given `-o <path>` without `.exe` writes `<path>.exe`.
/// An existing bare path always wins; when neither exists yet, keep the bare
/// path so the absence proof stays anchored to the requested spelling.
/// Mirrors `native_noop_built_output_v1` in `src/compiler/80.driver/cache/native_noop_admission.spl`.
fn resolve_emitted_output_path(path: &std::path::Path) -> std::path::PathBuf {
    resolve_emitted_output_path_for_os(path, cfg!(windows))
}

fn resolve_emitted_output_path_for_os(path: &std::path::Path, is_windows: bool) -> std::path::PathBuf {
    if !is_windows {
        return path.to_owned();
    }
    if path
        .extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("exe"))
    {
        return path.to_owned();
    }
    if std::fs::symlink_metadata(path).is_ok() {
        return path.to_owned();
    }
    let mut exe_name = path.as_os_str().to_owned();
    exe_name.push(".exe");
    let exe_path = std::path::PathBuf::from(exe_name);
    if std::fs::symlink_metadata(&exe_path).is_ok() {
        return exe_path;
    }
    path.to_owned()
}

fn absolute_output_path(path: &std::path::Path) -> Option<std::path::PathBuf> {
    let absolute = if path.is_absolute() {
        path.to_owned()
    } else {
        std::env::current_dir().ok()?.join(path)
    };
    absolute.is_absolute().then_some(absolute)
}

/// A backwards wall clock cannot order a newly created output against start.
/// Only a consumed absence proof for this exact path may waive that comparison;
/// all existence, size and code-content checks remain in the artifact owner.
fn verify_build_artifact(
    path: &std::path::Path,
    absent: Option<AbsentOutputProof>,
    started: std::time::SystemTime,
    finished: std::time::SystemTime,
    link_ran: bool,
) -> ArtifactVerdict {
    let resolved = resolve_emitted_output_path(path);
    match absolute_output_path(&resolved) {
        Some(actual_path) => {
            verify_anchored_build_artifact(actual_path, absent, started, finished, link_ran)
        }
        // An anchor failure can never waive the original freshness floor.
        None => verify_emitted_artifact(&resolved, if link_ran { Some(started) } else { None }),
    }
}

/// Compare proof and validate metadata/content through the SAME anchored path.
/// No relative path survives this boundary, even if another thread changes CWD.
fn verify_anchored_build_artifact(
    actual_path: std::path::PathBuf,
    absent: Option<AbsentOutputProof>,
    started: std::time::SystemTime,
    finished: std::time::SystemTime,
    link_ran: bool,
) -> ArtifactVerdict {
    let new_output_after_rollback =
        link_ran && finished < started && absent.is_some_and(|proof| proof.path == actual_path);
    let floor = if link_ran && !new_output_after_rollback {
        Some(started)
    } else {
        None
    };
    verify_emitted_artifact(&actual_path, floor)
}

/// Fail-closed check that a declared build artifact actually exists and is
/// non-trivial. Never mutates or creates the artifact.
/// `not_older_than`: when `Some(t)`, the artifact must have been written at
/// or after `t`. Callers pass the build start time ONLY when a link step
/// actually ran -- a link that ran must have rewritten its output, so an older
/// mtime means the file on disk is a STALE artifact left by a previous run and
/// an existence check on it is a false green. Cached, no-link builds pass
/// `None` so they cannot be failed for not rewriting a file they never touched.
pub(crate) fn verify_emitted_artifact(
    path: &std::path::Path,
    not_older_than: Option<std::time::SystemTime>,
) -> ArtifactVerdict {
    let meta = match std::fs::metadata(path) {
        Ok(m) => m,
        Err(e) => {
            return ArtifactVerdict::Reject(format!(
                "declared output '{}' does not exist ({})",
                path.display(),
                e
            ))
        }
    };
    if meta.len() == 0 {
        return ArtifactVerdict::Reject(format!("declared output '{}' is empty", path.display()));
    }
    if let Some(floor) = not_older_than {
        match meta.modified() {
            Ok(mtime) => {
                // 2s slack for coarse filesystem timestamp granularity.
                let floor = floor
                    .checked_sub(std::time::Duration::from_secs(2))
                    .unwrap_or(floor);
                if mtime < floor {
                    return ArtifactVerdict::Reject(format!(
                        "declared output '{}' is STALE -- a link step ran but the file on disk predates this build",
                        path.display()
                    ));
                }
            }
            Err(e) => {
                return ArtifactVerdict::Reject(format!(
                    "declared output '{}' has no readable mtime, cannot prove it is fresh ({})",
                    path.display(),
                    e
                ))
            }
        }
    }
    let census = match elf64_code_census_file(path) {
        Ok(c) => c,
        Err(e) => {
            return ArtifactVerdict::Reject(format!(
                "declared output '{}' is unreadable ({})",
                path.display(),
                e
            ))
        }
    };
    match census {
        // Not an ELF64 LE image (archive, wasm, mach-o, ELF32): the only claim
        // we can make is non-emptiness, already established above.
        None => ArtifactVerdict::Ok,
        Some((funcs, text_bytes, saw_symtab)) => {
            if funcs > 0 {
                return ArtifactVerdict::Ok;
            }
            if !saw_symtab {
                // Stripped image: fall back to "there is executable content".
                if text_bytes > 0 {
                    return ArtifactVerdict::Ok;
                }
                return ArtifactVerdict::Reject(format!(
                    "declared output '{}' is a stripped ELF with an empty .text -- no code was emitted",
                    path.display()
                ));
            }
            ArtifactVerdict::Reject(format!(
                "declared output '{}' has a symbol table with zero defined FUNC symbols (.text = {} bytes) -- no function was emitted",
                path.display(),
                text_bytes
            ))
        }
    }
}


#[cfg(test)]
mod tests {
    use super::{
        elf64_code_census, elf64_code_census_file, is_allowed_runtime_bundle, normalize_backend,
        seed_build_mode_notice, verify_emitted_artifact,
        ArtifactVerdict, SEED_DEFAULT_BUILD_MODE,
    };

    #[test]
    fn seed_default_build_mode_is_not_dynload() {
        assert_eq!(SEED_DEFAULT_BUILD_MODE, "one-binary");
        assert_ne!(SEED_DEFAULT_BUILD_MODE, "dynload");
        assert!(seed_build_mode_notice(SEED_DEFAULT_BUILD_MODE).is_none());
    }

    #[test]
    fn explicit_dynload_is_skipped_with_named_notice() {
        let notice = seed_build_mode_notice("dynload").expect("dynload must emit a named notice");
        assert!(
            notice.contains("E-SEED-NATIVE-BUILD-MODE-DYNLOAD-UNSUPPORTED"),
            "{}",
            notice
        );
        assert!(notice.contains("SKIPPED"), "{}", notice);
    }

    /// Regression pins for
    /// `doc/08_tracking/bug/native_build_reports_success_for_functionless_artifact_2026-08-10.md`.
    /// Fixtures are real ELF images -- no stub or empty object is ever
    /// fabricated to make a check pass.
    fn fixture_dir() -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("nb_gate_{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn rejects_missing_and_empty_artifacts() {
        let d = fixture_dir();
        let missing = d.join("no_such_file.out");
        let _ = std::fs::remove_file(&missing);
        assert!(matches!(
            verify_emitted_artifact(&missing, None),
            ArtifactVerdict::Reject(_)
        ));

        let empty = d.join("empty.out");
        std::fs::write(&empty, b"").unwrap();
        assert!(matches!(
            verify_emitted_artifact(&empty, None),
            ArtifactVerdict::Reject(_)
        ));
        let _ = std::fs::remove_file(&empty);
    }

    #[test]
    fn accepts_real_binary_and_rejects_functionless_elf() {
        let d = fixture_dir();
        // Positive control: the test binary itself is a real ELF with
        // functions, so no toolchain invocation is needed for this half.
        let me = std::env::current_exe().unwrap();
        assert_eq!(verify_emitted_artifact(&me, None), ArtifactVerdict::Ok);

        // Negative control: an ELF64 with a symtab and zero defined FUNC
        // symbols -- the shape the incident produced.
        let asm = d.join("nofunc.s");
        std::fs::write(&asm, ".section .data\n.globl datum\ndatum: .quad 42\n").unwrap();
        let obj = d.join("nofunc.o");
        let cc = std::process::Command::new("cc")
            .arg("-c")
            .arg(&asm)
            .arg("-o")
            .arg(&obj)
            .status();
        if !matches!(cc, Ok(st) if st.success()) {
            eprintln!("SKIP: no working `cc` to build the 0-FUNC fixture");
            return;
        }
        let out = d.join("nofunc.out");
        let ld = std::process::Command::new("ld")
            .arg(&obj)
            .arg("-o")
            .arg(&out)
            .status();
        if !matches!(ld, Ok(st) if st.success()) {
            eprintln!("SKIP: no working `ld` to link the 0-FUNC fixture");
            return;
        }
        match verify_emitted_artifact(&out, None) {
            ArtifactVerdict::Reject(why) => {
                assert!(why.contains("FUNC"), "unexpected reason: {}", why)
            }
            ArtifactVerdict::Ok => panic!("0-FUNC ELF was accepted -- the false green is back"),
        }
    }

    #[test]
    fn verifies_huge_elf_without_reading_it_whole() {
        // Repro: a 207 MB riscv64 kernel ELF was rejected as "unreadable (out
        // of memory)" under an 8 GB ulimit because the census fs::read the
        // whole file. A real ELF padded to a 64 GiB sparse file must verify
        // from its header, section table and symtab alone.
        let d = fixture_dir();
        let me = std::env::current_exe().unwrap();
        let huge = d.join("huge.out");
        std::fs::copy(&me, &huge).unwrap();
        let f = std::fs::OpenOptions::new().write(true).open(&huge).unwrap();
        if f.set_len(64 << 30).is_err() {
            eprintln!("SKIP: filesystem cannot hold a 64 GiB sparse fixture");
            return;
        }
        drop(f);
        assert_eq!(verify_emitted_artifact(&huge, None), ArtifactVerdict::Ok);
        let _ = std::fs::remove_file(&huge);
    }

    #[test]
    fn rejects_artifact_whose_read_fails_after_open() {
        // A directory opens on Unix but read_exact fails (EISDIR): an I/O
        // error after open must Reject, never fall through to the non-ELF Ok.
        let d = fixture_dir();
        let dir_artifact = d.join("dir_artifact");
        std::fs::create_dir_all(&dir_artifact).unwrap();
        match verify_emitted_artifact(&dir_artifact, None) {
            ArtifactVerdict::Reject(_) => {}
            ArtifactVerdict::Ok => panic!("an unreadable artifact was accepted"),
        }
    }

    #[test]
    fn streamed_census_matches_buffer_census() {
        let me = std::env::current_exe().unwrap();
        let buf = std::fs::read(&me).unwrap();
        let full = elf64_code_census(&buf).map(|(f, t, s)| (f > 0, t, s));
        let streamed = elf64_code_census_file(&me).unwrap().map(|(f, t, s)| (f > 0, t, s));
        assert_eq!(full, streamed);
    }

    #[test]
    fn rejects_stale_artifact_left_by_a_previous_run() {
        let d = fixture_dir();
        // A valid binary from a PREVIOUS run: it exists, is non-empty, and has
        // functions, so an existence check passes it. Only the freshness floor
        // catches that this build did not produce it.
        let stale = d.join("stale.out");
        std::fs::copy(std::env::current_exe().unwrap(), &stale).unwrap();
        let floor = std::time::SystemTime::now() + std::time::Duration::from_secs(3600);
        match verify_emitted_artifact(&stale, Some(floor)) {
            ArtifactVerdict::Reject(why) => {
                assert!(why.contains("STALE"), "unexpected reason: {}", why)
            }
            ArtifactVerdict::Ok => panic!("a stale artifact was accepted as a fresh build product"),
        }
        // Same file, no freshness claim (cached build, no link ran) -> accepted.
        assert_eq!(verify_emitted_artifact(&stale, None), ArtifactVerdict::Ok);
        let _ = std::fs::remove_file(&stale);
    }


    #[test]
    fn permits_rust_hosted_only_for_bootstrap() {
        assert!(is_allowed_runtime_bundle("rust-hosted", true));
        assert!(!is_allowed_runtime_bundle("rust-hosted", false));
        assert!(is_allowed_runtime_bundle("simple-core", false));
    }

    #[test]
    fn normalizes_llvm_aliases() {
        let expected = if cfg!(feature = "llvm") {
            Ok("llvm".to_string())
        } else {
            Err("not available in this build")
        };
        match (normalize_backend("llvm-lib"), expected) {
            (Ok(actual), Ok(expected)) => assert_eq!(actual, expected),
            (Err(actual), Err(expected)) => assert!(actual.contains(expected)),
            (actual, expected) => panic!("unexpected result: {:?}, expected {:?}", actual, expected),
        }
    }

    #[test]
    fn accepts_cranelift_backend() {
        assert_eq!(normalize_backend("cranelift").unwrap(), "cranelift");
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn accepts_llvm_when_feature_enabled() {
        assert_eq!(normalize_backend("llvm").unwrap(), "llvm");
    }

    #[cfg(not(feature = "llvm"))]
    #[test]
    fn rejects_llvm_when_feature_disabled() {
        let err = normalize_backend("llvm").unwrap_err();
        assert!(err.contains("not available in this build"));
        assert!(err.contains("--features llvm"));
    }

    #[test]
    fn rejects_unknown_backend() {
        let err = normalize_backend("c").unwrap_err();
        assert!(err.contains("invalid --backend value"));
    }
}

fn print_help() {
    println!("Simple Native Build - Compile Simple project to native binary");
    println!();
    println!("Usage: simple native-build [options] [source-dirs...]");
    println!();
    println!("Options:");
    println!("  --source <dir>      Source directory to compile (repeatable)");
    println!("  -o <path>           Output binary path (default: bin/simple_native)");
    println!("  --entry <file>      Entry file whose main() becomes the program entry point");
    println!("                       (default: src/app/cli/main.spl if it exists)");
    println!("  --verbose, -v       Verbose output");
    println!("  --strip             Strip symbols from output");
    println!("  --threads <n>       Number of compilation threads (default: all CPUs; llvm backend defaults to at most 4 -- each worker owns a full LLVM Context/optimizer, so unclamped parallelism balloons memory)");
    println!("  --low-memory        Force single-worker compilation (overrides --threads); use when even the llvm default (4 workers) is too much for the host");
    println!(
        "  --timeout <secs>    Per-file timeout in seconds (default: {})",
        simple_compiler::pipeline::native_project::DEFAULT_NATIVE_FILE_TIMEOUT_SECS
    );
    println!("  --no-incremental    Disable incremental compilation");
    println!("  --clean             Force clean rebuild (delete cache)");
    println!("  --cache-dir <dir>   Cache directory for incremental builds");
    println!("  --cache-scope <name> Private cache lane (env: SIMPLE_CACHE_SCOPE, default: default)");
    println!("  --no-mangle         Disable name mangling (enabled by default)");
    println!("  --backend <name>    Codegen backend: llvm (default when available) or cranelift");
    println!("  --opt-level=<level> Optimization level: none, basic, standard, aggressive");
    println!("  --list-optimizations Print implemented optimization groups and levels");
    println!("  --runtime-bundle <mode> Runtime lane to link (auto, simple-core, core-c-bootstrap)");
    println!("  --mode <name>       Pure-Simple build mode: one-binary (default) or dynload");
    println!("                       (dynload is not implemented by the Rust seed and is skipped)");
    println!("  --emit-archive     Emit a static archive from Simple objects instead of linking an executable");
    println!("  --entry-closure     Compile only modules reachable from --entry");
    println!("  --help, -h          Show this help");
    println!();
    println!("Examples:");
    println!("  simple native-build");
    println!("  simple native-build --source src/compiler --source src/app -o bin/simple_native");
    println!("  simple native-build --entry src/app/cli/main.spl --verbose");
    println!("  simple native-build --verbose --threads 4");
    println!("  simple native-build --clean --verbose");
    println!("  simple native-build --no-incremental");
}

#[cfg(test)]
mod clock_freshness_contracts {
    use super::*;
    use std::{
        path::{Path, PathBuf},
        sync::atomic::{AtomicUsize, Ordering},
        time::{Duration, SystemTime},
    };
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            let p = std::env::temp_dir().join(format!(
                "simple-clock-proof-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir(&p).unwrap();
            Self(p)
        }
        fn path(&self, n: &str) -> PathBuf {
            self.0.join(n)
        }
        fn binary(&self, n: &str) -> PathBuf {
            let p = self.path(n);
            std::fs::copy(std::env::current_exe().unwrap(), &p).unwrap();
            p
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            for e in std::fs::read_dir(&self.0).unwrap() {
                let p = e.unwrap().path();
                let _ = std::fs::remove_file(p);
            }
            let _ = std::fs::remove_dir(&self.0);
        }
    }
    fn times(p: &Path) -> (SystemTime, SystemTime) {
        let t = std::fs::metadata(p).unwrap().modified().unwrap();
        (t + Duration::from_secs(3600), t - Duration::from_secs(3600))
    }
    fn rejected(v: ArtifactVerdict, reason: &str) {
        match v {
            ArtifactVerdict::Reject(s) => assert!(s.contains(reason), "{s}"),
            ArtifactVerdict::Ok => panic!("expected rejection: {reason}"),
        }
    }
    #[test]
    fn new_exact_output_survives_observed_rollback_without_touching_mtime() {
        let f = Fixture::new();
        let p = f.path("fresh.exe");
        let proof = AbsentOutputProof::capture(&p);
        assert!(proof.is_some());
        f.binary("fresh.exe");
        let before = std::fs::metadata(&p).unwrap().modified().unwrap();
        let (start, end) = times(&p);
        assert_eq!(
            verify_build_artifact(&p, proof, start, end, true),
            ArtifactVerdict::Ok
        );
        assert_eq!(std::fs::metadata(&p).unwrap().modified().unwrap(), before);
    }
    #[test]
    fn preexisting_valid_output_is_still_stale_during_rollback() {
        let f = Fixture::new();
        let p = f.binary("old.exe");
        let proof = AbsentOutputProof::capture(&p);
        assert!(proof.is_none());
        let (start, end) = times(&p);
        rejected(verify_build_artifact(&p, proof, start, end, true), "STALE");
    }
    #[test]
    fn wrong_output_cannot_spend_another_paths_absence() {
        let f = Fixture::new();
        let proof = AbsentOutputProof::capture(&f.path("planned.exe"));
        let p = f.binary("other.exe");
        let (start, end) = times(&p);
        rejected(verify_build_artifact(&p, proof, start, end, true), "STALE");
    }
    #[test]
    fn normal_clock_preserves_mtime_floor_even_for_absent_output() {
        let f = Fixture::new();
        let p = f.path("new.exe");
        let proof = AbsentOutputProof::capture(&p);
        f.binary("new.exe");
        let (start, _) = times(&p);
        rejected(
            verify_build_artifact(&p, proof, start, start + Duration::from_secs(1), true),
            "STALE",
        );
    }
    #[test]
    fn cached_no_link_keeps_existing_no_freshness_claim() {
        let f = Fixture::new();
        let p = f.binary("cached.exe");
        let (start, end) = times(&p);
        assert_eq!(
            verify_build_artifact(&p, None, start, end, false),
            ArtifactVerdict::Ok
        );
    }
    #[test]
    fn windows_exe_fallback_resolves_only_existing_exe_and_prefers_bare() {
        let f = Fixture::new();
        let bare = f.path("plain_out");
        let exe = f.path("plain_out.exe");
        assert_eq!(
            resolve_emitted_output_path_for_os(&bare, false),
            bare,
            "non-Windows targets never rewrite the output spelling"
        );
        assert_eq!(
            resolve_emitted_output_path_for_os(&bare, true),
            bare,
            "neither spelling exists yet: keep the bare path"
        );
        f.binary("plain_out.exe");
        assert_eq!(resolve_emitted_output_path_for_os(&bare, true), exe);
        f.binary("plain_out");
        assert_eq!(
            resolve_emitted_output_path_for_os(&bare, true),
            bare,
            "an existing bare output always wins"
        );
        assert_eq!(resolve_emitted_output_path_for_os(&exe, true), exe);
    }
    #[test]
    fn windows_preexisting_exe_is_not_absent_for_its_bare_spelling() {
        let f = Fixture::new();
        let bare = f.path("old_out");
        let exe = f.binary("old_out.exe");
        if cfg!(windows) {
            assert!(
                AbsentOutputProof::capture(&bare).is_none(),
                "an existing <path>.exe is not an absent output"
            );
            let (start, end) = times(&exe);
            rejected(verify_build_artifact(&bare, None, start, end, true), "STALE");
        } else {
            assert!(AbsentOutputProof::capture(&bare).is_some());
        }
    }
    #[test]
    #[cfg(windows)]
    fn windows_bare_output_verifies_fresh_exe_written_by_gnu_link() {
        let f = Fixture::new();
        let bare = f.path("fresh_plain_out");
        let proof = AbsentOutputProof::capture(&bare);
        assert!(proof.is_some());
        f.binary("fresh_plain_out.exe");
        let started = SystemTime::now() - Duration::from_secs(60);
        let finished = SystemTime::now() + Duration::from_secs(60);
        assert_eq!(
            verify_build_artifact(&bare, proof, started, finished, true),
            ArtifactVerdict::Ok
        );
    }
    #[test]
    fn absent_output_and_rollback_do_not_accept_missing_file() {
        let f = Fixture::new();
        let p = f.path("missing.exe");
        let proof = AbsentOutputProof::capture(&p);
        let t = SystemTime::now();
        rejected(
            verify_build_artifact(&p, proof, t, t - Duration::from_secs(1), true),
            "does not exist",
        );
    }
    #[test]
    fn absent_output_and_rollback_do_not_accept_empty_file() {
        let f = Fixture::new();
        let p = f.path("empty.exe");
        let proof = AbsentOutputProof::capture(&p);
        std::fs::write(&p, []).unwrap();
        let (start, end) = times(&p);
        rejected(verify_build_artifact(&p, proof, start, end, true), "empty");
    }
    #[test]
    fn metadata_error_is_not_an_absence_proof() {
        let path = Path::new("\0invalid-output");
        let err = std::fs::symlink_metadata(path).unwrap_err();
        assert_ne!(err.kind(), std::io::ErrorKind::NotFound);
        assert!(AbsentOutputProof::capture(path).is_none());
    }
    #[test]
    fn relative_absence_is_anchored_to_current_absolute_directory() {
        let name = format!(
            "simple-absent-proof-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        );
        let rel = Path::new(&name);
        let proof = AbsentOutputProof::capture(rel).expect("unique absent relative path");
        assert!(proof.path.is_absolute());
        assert_eq!(proof.path, std::env::current_dir().unwrap().join(rel));
    }
    #[test]
    fn rollback_does_not_bypass_real_functionless_elf_census() {
        let f = Fixture::new();
        let p = f.path("no-functions.elf");
        let proof = AbsentOutputProof::capture(&p);
        let mut b = vec![0u8; 192];
        b[..6].copy_from_slice(b"\x7fELF\x02\x01");
        b[0x28..0x30].copy_from_slice(&64u64.to_le_bytes());
        b[0x3a..0x3c].copy_from_slice(&64u16.to_le_bytes());
        b[0x3c..0x3e].copy_from_slice(&2u16.to_le_bytes());
        b[128 + 4..128 + 8].copy_from_slice(&2u32.to_le_bytes());
        std::fs::write(&p, b).unwrap();
        let (start, end) = times(&p);
        rejected(verify_build_artifact(&p, proof, start, end, true), "FUNC");
    }
    #[test]
    fn anchored_validation_does_not_follow_a_cwd_change_to_another_output() {
        struct RestoreCwdAndFiles {
            original: PathBuf,
            directories: [PathBuf; 2],
        }
        impl Drop for RestoreCwdAndFiles {
            fn drop(&mut self) {
                let _ = std::env::set_current_dir(&self.original);
                for dir in &self.directories {
                    let _ = std::fs::remove_file(dir.join("output.exe"));
                    let _ = std::fs::remove_dir(dir);
                }
            }
        }
        let fixture = Fixture::new();
        let original = std::env::current_dir().unwrap();
        let first = fixture.path("first");
        let second = fixture.path("second");
        std::fs::create_dir(&first).unwrap();
        std::fs::create_dir(&second).unwrap();
        let restore = RestoreCwdAndFiles {
            original: original.clone(),
            directories: [first.clone(), second.clone()],
        };
        std::env::set_current_dir(&first).unwrap();
        let relative = Path::new("output.exe");
        let proof = AbsentOutputProof::capture(relative);
        assert!(proof.is_some());
        let actual_path = absolute_output_path(relative).unwrap();
        assert!(actual_path.is_absolute());
        // The pinned output is empty; a different CWD holds a valid executable.
        std::fs::write(&actual_path, []).unwrap();
        let other = second.join("output.exe");
        std::fs::copy(std::env::current_exe().unwrap(), &other).unwrap();
        let (started, finished) = times(&other);
        std::env::set_current_dir(&second).unwrap();
        // Real verifier negative control: a relative lookup would accept OTHER.
        assert_eq!(verify_emitted_artifact(relative, None), ArtifactVerdict::Ok);
        let verdict = verify_anchored_build_artifact(actual_path, proof, started, finished, true);
        drop(restore);
        assert_eq!(std::env::current_dir().unwrap(), original);
        rejected(verdict, "empty");
    }

    #[test]
    fn seed_phased_route_gate_enforces_file_to_obj_by_default() {
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl", "-o", "app"]), "", "", "", "", "").is_ok());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "1", "", "", "", "").is_ok());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "0", "0", "0", "", "").is_ok());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "--build-mode=phased"]), "", "", "", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "--compile-mode", "shard"]), "", "", "", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "--parse-sharding=1"]), "", "", "", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "--hir-shards=4"]), "", "", "", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "1", "1", "", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "1", "", "1", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "1", "", "", "8", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "0", "", "", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "1", "", "0", "", "").is_err());
        // Phased/shard routes remain unconditionally refused even with SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1.
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "--build-mode=phased"]), "", "", "", "", "1").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "--compile-mode", "phase"]), "", "", "", "", "1").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "0", "", "", "", "1").is_err());
        // Non-boolean SIMPLE_FILE_WORKERS is always rejected (even with opt-in).
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "2", "", "", "", "").is_err());
        assert!(seed_phased_route_debug_gate(&s(&["native-build", "app.spl"]), "2", "", "", "", "1").is_err());
    }
}
