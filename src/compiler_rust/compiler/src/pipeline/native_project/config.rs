//! Build configuration: runtime bundle selection, runtime library discovery.

use std::path::{Path, PathBuf};

use simple_common::target::LinkerFlavor;

use super::tools::{
    archive_defined_symbols, build_core_c_runtime_library, build_core_c_runtime_supplement_library, build_stage4_compiler_core_c_runtime_library,
    find_abi_complete_simple_core_runtime_library,
    find_core_c_runtime_source_root, find_runtime_library, find_simple_core_runtime_library,
    runtime_archive_has_core_required_symbols, runtime_authority_search_dirs,
};

use super::NativeProjectBuilder;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NativeRuntimeLane {
    SimpleCore,
    CoreCBootstrap,
    HostGpu,
    /// Ordinary GPU entries that call the synchronous Vulkan runtime
    /// (`rt_vulkan_*`, `rt_engine2d_*`) and the GPU provider registry
    /// (`rt_gpu_provider_*`): a `--features vulkan` `libsimple_native_all.a`
    /// from `--runtime-path`, then the core-C supplement for the C-only names.
    ///
    /// EXPLICIT OPT-IN ONLY (`--runtime-bundle host-gpu-native-all`); never
    /// inferred. `host-gpu` keeps its core-C loader composition: the Vulkan
    /// provider DSO path (`runtime_dynload.c`, `SIMPLE_VULKAN_PROVIDER_PATH`)
    /// covers only part of the surface these entries call. Blocker 8 of
    /// doc/08_tracking/bug/linux_gb10_n2_qualification_executable_blockers_2026-11-18.md.
    HostGpuNativeAll,
    /// Canonical bootstrap verification tools, bound to an admitted compiler capsule.
    BootstrapTools,
    /// Link the Stage4 compiler entry against the SHARED runtime
    /// (`libsimple_runtime.so` / `.dylib`) instead of a static archive.
    ///
    /// Simple does not unwind, so the compiler binary has no reason to be
    /// forced onto the static core-C archive: that archive carries only the
    /// bootstrap C ABI subset, and the missing remainder is what produced the
    /// 167 unresolved `rt_*` symbols at the Stage4 link. The shared runtime
    /// exports the full surface and resolves at load time, which is why this
    /// lane needs none of the capsule/projection machinery the archive lanes
    /// require (see `linker.rs`, `dynamic_runtime_lane`).
    ///
    /// EXPLICIT OPT-IN ONLY. `resolve_runtime_lane` never infers it, so no
    /// existing entry, script, or bootstrap stage changes behaviour unless it
    /// asks for `--runtime-bundle dynamic-runtime` by name.
    DynamicRuntime,
}

impl NativeRuntimeLane {
    pub(crate) fn display_name(self) -> &'static str {
        match self {
            Self::SimpleCore => "simple-core",
            Self::CoreCBootstrap => "core-c-bootstrap",
            Self::HostGpu => "host-gpu",
            Self::HostGpuNativeAll => "host-gpu-native-all",
            Self::BootstrapTools => "bootstrap-tools",
            Self::DynamicRuntime => "dynamic-runtime",
        }
    }
}

fn runtime_bundle_requests_simple_core(value: &str) -> bool {
    matches!(value, "simple-core" | "simple_core")
}

pub(super) fn runtime_bundle_requests_core_c_bootstrap(value: &str) -> bool {
    matches!(
        value,
        "core-c-bootstrap" | "core_c_bootstrap" | "runtime" | "core" | "core-c" | "core_c"
    )
}

fn runtime_bundle_requests_host_gpu(value: &str) -> bool {
    matches!(value, "host-gpu" | "host_gpu" | "gpu")
}

fn runtime_bundle_requests_host_gpu_native_all(value: &str) -> bool {
    matches!(value, "host-gpu-native-all" | "host_gpu_native_all")
}

/// Symbols a `host-gpu-native-all` archive must define: the Vulkan runtime
/// and the C provider registry (compiled in only under `native-all-provider`).
const HOST_GPU_NATIVE_ALL_REQUIRED: &[&str] = &["rt_vulkan_init", "rt_gpu_provider_loaded"];

fn runtime_bundle_requests_bootstrap_tools(value: &str) -> bool {
    value == "bootstrap-tools"
}

fn is_bootstrap_tool_entry(project_root: &Path, entry: Option<&Path>) -> bool {
    let Some(entry) = entry else { return false };
    let entry = super::safe_canonicalize(entry);
    [
        "src/app/cli/_CliMain/main_and_help.spl",
        "src/app/test_runner_new/main.spl",
        "src/app/mcp/main.spl",
        "src/app/simple_lsp_mcp/main.spl",
    ]
    .iter()
    .any(|relative| entry == super::safe_canonicalize(&project_root.join(relative)))
}

pub(super) struct BootstrapToolsAuthority {
    pub native_all: PathBuf,
    pub hosted_runtime: PathBuf,
}

fn read_bootstrap_tools_receipt(path: &Path) -> Result<std::collections::BTreeMap<String, String>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|error| format!("bootstrap-tools cannot read {}: {error}", path.display()))?;
    let mut fields = std::collections::BTreeMap::new();
    for line in text.lines().filter(|line| !line.is_empty()) {
        let (key, value) = line.split_once('=')
            .ok_or_else(|| format!("bootstrap-tools malformed receipt {}", path.display()))?;
        if fields.insert(key.to_string(), value.to_string()).is_some() {
            return Err(format!("bootstrap-tools duplicate receipt field `{key}`"));
        }
    }
    Ok(fields)
}

pub(super) fn bootstrap_tools_file_sha256(path: &Path) -> Result<String, String> {
    use std::io::Read;
    let mut file = std::fs::File::open(path)
        .map_err(|error| format!("bootstrap-tools cannot open {}: {error}", path.display()))?;
    let mut digest = ring::digest::Context::new(&ring::digest::SHA256);
    let mut buffer = [0u8; 65536];
    loop {
        let count = file.read(&mut buffer)
            .map_err(|error| format!("bootstrap-tools cannot hash {}: {error}", path.display()))?;
        if count == 0 { break; }
        digest.update(&buffer[..count]);
    }
    Ok(digest.finish().as_ref().iter().map(|byte| format!("{byte:02x}")).collect())
}

fn validate_bootstrap_tools_hash(
    receipt: &std::collections::BTreeMap<String, String>, key: &str, path: &Path,
) -> Result<(), String> {
    let wanted = receipt.get(key).ok_or_else(|| format!("bootstrap-tools missing `{key}`"))?;
    if wanted.len() != 64 || !wanted.bytes().all(|byte| byte.is_ascii_hexdigit())
        || bootstrap_tools_file_sha256(path)? != *wanted
    {
        return Err(format!("bootstrap-tools `{key}` mismatch for {}", path.display()));
    }
    Ok(())
}

fn admitted_bootstrap_tools_authority(
    runtime_path: &Path, compiler: &Path, native_all_name: &str,
) -> Result<BootstrapToolsAuthority, String> {
    let capsule = read_bootstrap_tools_receipt(&runtime_path.join("phase2-runtime-capsule.env"))?;
    if capsule.get("schema").map(String::as_str) != Some("simple-phase2-runtime-capsule-v2")
        || capsule.get("status").map(String::as_str) != Some("frozen")
    {
        return Err("bootstrap-tools requires a frozen phase2 runtime capsule v2".to_string());
    }
    validate_bootstrap_tools_hash(&capsule, "compiler_sha256", compiler)?;
    let native_all = runtime_path.join(native_all_name);
    validate_bootstrap_tools_hash(&capsule, "native_all_sha256", &native_all)?;
    let receipt_path = runtime_path.join("hosted-runtime.env");
    validate_bootstrap_tools_hash(&capsule, "hosted_authority_receipt_sha256", &receipt_path)?;
    let hosted = read_bootstrap_tools_receipt(&receipt_path)?;
    if hosted.get("schema").map(String::as_str) != Some("simple-bootstrap-hosted-runtime-authority-v1")
        || hosted.get("status").map(String::as_str) != Some("frozen")
    {
        return Err("bootstrap-tools requires a frozen hosted runtime authority v1".to_string());
    }
    let relative = hosted.get("relative_path").ok_or("bootstrap-tools missing hosted relative_path")?;
    let relative = Path::new(relative);
    if relative.components().any(|part| !matches!(part, std::path::Component::Normal(_)))
        || relative.extension().and_then(|ext| ext.to_str()) != Some("rlib")
    {
        return Err("bootstrap-tools hosted authority must name a relative rlib inside the capsule".to_string());
    }
    let hosted_runtime = runtime_path.join(relative);
    let root = std::fs::canonicalize(runtime_path).map_err(|error| error.to_string())?;
    if !std::fs::canonicalize(&hosted_runtime).map_err(|error| error.to_string())?.starts_with(&root) {
        return Err("bootstrap-tools hosted authority escapes its capsule".to_string());
    }
    validate_bootstrap_tools_hash(&hosted, "sha256", &hosted_runtime)?;
    Ok(BootstrapToolsAuthority { native_all, hosted_runtime })
}

pub(super) fn runtime_bundle_requests_dynamic_runtime(value: &str) -> bool {
    matches!(
        value,
        "dynamic-runtime" | "dynamic_runtime" | "dynamic" | "shared-runtime" | "shared_runtime"
    )
}

/// File name of the shared runtime for this host's linker flavor.
fn shared_runtime_library_name() -> &'static str {
    if cfg!(target_os = "macos") {
        "libsimple_runtime.dylib"
    } else if cfg!(target_os = "windows") {
        "simple_runtime.dll"
    } else {
        "libsimple_runtime.so"
    }
}

/// True when `path` is a shared object rather than a static archive.
///
/// Used by the linker to pick `-L`/`-l`/`-rpath` emission over the archive
/// retention-root machinery, which only has meaning for `.a` members.
pub(crate) fn is_shared_runtime_library(path: &Path) -> bool {
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
    name.ends_with(".so") || name.ends_with(".dylib") || name.ends_with(".dll") || name.contains(".so.")
}

/// Locate `libsimple_runtime.so` for the dynamic lane.
///
/// Every root is an EXPLICIT authority, deliberately mirroring
/// `bootstrap_hosted_native_all_runtime`: the operator's `--runtime-path`, the
/// process-wide runtime path override, `SIMPLE_RUNTIME_PATH`, and the running
/// compiler's own runtime authority search dirs. There is no cwd-relative scan.
fn find_dynamic_runtime_library(runtime_path: Option<&Path>) -> Option<PathBuf> {
    let name = shared_runtime_library_name();
    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(rp) = runtime_path {
        roots.push(rp.to_path_buf());
    }
    if let Some(dir) = super::RUNTIME_PATH_OVERRIDE.get() {
        roots.push(dir.clone());
    }
    if let Ok(env_path) = std::env::var("SIMPLE_RUNTIME_PATH") {
        if !env_path.is_empty() {
            roots.push(PathBuf::from(env_path));
        }
    }
    // Widen each explicit root with the runtime-authority layout (bootstrap/,
    // per-triple subdirs) that the staged bootstrap trees actually use.
    let explicit: Vec<PathBuf> = roots.clone();
    for root in &explicit {
        roots.extend(runtime_authority_search_dirs(root));
    }

    for root in roots {
        for candidate in [root.join(name), root.join("deps").join(name)] {
            if matches!(std::fs::metadata(&candidate), Ok(meta) if meta.is_file() && meta.len() > 0) {
                return Some(candidate);
            }
        }
    }
    None
}

fn runtime_bundle_requests_hosted(value: &str) -> bool {
    matches!(
        value,
        "all" | "hosted" | "rust-hosted" | "hosted-runtime" | "rust-runtime"
    )
}

fn runtime_archive_names(flavor: LinkerFlavor) -> (&'static str, &'static str) {
    match flavor {
        LinkerFlavor::Msvc => ("simple_native_all.lib", "simple_runtime.lib"),
        LinkerFlavor::Gnu | LinkerFlavor::WasmLd => ("libsimple_native_all.a", "libsimple_runtime.a"),
    }
}

fn is_compiler_like_entry(path: &Path) -> bool {
    let p = path.to_string_lossy().replace('\\', "/");
    p.contains("/src/compiler/")
        || p.ends_with("/src/compiler")
        || p.contains("/src/app/cli/")
        || p.ends_with("/src/app/cli")
}

pub(super) fn is_bootstrap_main_entry(path: &Option<PathBuf>) -> bool {
    if std::env::var("SIMPLE_BOOTSTRAP").as_deref() != Ok("1") {
        return false;
    }
    // Stage 4 builds `src/app/cli/main.spl` through `is_authorized_stage4_compiler_entry()`
    // on the core-C + dedicated compiler backfill lane, never the Stage 2 hosted native_all lane.
    if std::env::var("SIMPLE_BOOTSTRAP_STAGE4").as_deref() == Ok("1") {
        return false;
    }
    let Some(p) = path.as_ref() else {
        return false;
    };
    if p.file_name().and_then(|name| name.to_str()) == Some("bootstrap_main.spl") {
        // Legacy spelling: pre-retirement fixtures and transcripts still name it.
        return true;
    }
    p.to_string_lossy().replace('\\', "/").ends_with("src/app/cli/main.spl")
}

/// Provision the hosted `libsimple_native_all.a` authority for the bootstrap
/// CLI entry.
///
/// The retired bootstrap CLI entry declared `extern fn rt_native_build` (the entry is now `src/app/cli/main.spl`), and
/// the ONLY implementation of that symbol in the tree is the hosted Rust
/// `simple-native-all` crate (`src/compiler_rust/native_all/src/lib.rs:143`).
/// There is no C body and there cannot be one -- it IS the native-build driver.
/// So this is a runtime-lane SELECTION requirement, never a reason to widen the
/// Simple/C core ABI with a symbol the core lane cannot implement.
///
/// `selected_runtime_library` already authorised the hosted archive for exactly
/// this entry (`is_bootstrap_main_entry`), but the branch was reachable only
/// when an explicit `--runtime-path` was supplied. The bare `build bootstrap`
/// stage driver never supplies one, so Stage 1 fell through to the
/// core-c-bootstrap lane and died with `undefined reference to rt_native_build`.
/// This resolves the authority rather than leaving it unset.
///
/// Deliberately NOT a cwd-relative scan of `src/compiler_rust/target` --
/// `find_native_all_library` returns `None` on purpose and a test pins that.
/// Every source here is an EXPLICIT authority (operator-supplied path, env
/// override, the running seed's own install dir) or an archive this function
/// builds itself from the crate that owns the symbol.
fn bootstrap_hosted_native_all_runtime(
    runtime_path: Option<&Path>,
    native_all_name: &str,
    temp_dir: &Path,
) -> Result<Option<PathBuf>, String> {
    let runtime_source_root = find_core_c_runtime_source_root();
    bootstrap_hosted_native_all_runtime_with(
        runtime_path,
        native_all_name,
        temp_dir,
        std::ffi::OsStr::new("cargo"),
        runtime_source_root.as_deref(),
    )
}

fn bootstrap_hosted_native_all_runtime_with(
    runtime_path: Option<&Path>,
    native_all_name: &str,
    temp_dir: &Path,
    cargo_program: &std::ffi::OsStr,
    runtime_source_root: Option<&Path>,
) -> Result<Option<PathBuf>, String> {
    fn usable(path: PathBuf) -> Option<PathBuf> {
        // Provider-only supplements can be nonempty archives too. Admitting one
        // here bypasses the complete runtime and leaves the entire core ABI
        // unresolved. Require both the hosted driver and its runtime owners.
        let symbols = archive_defined_symbols(&path)?;
        bootstrap_native_all_has_runtime_owners(&symbols).then_some(path)
    }

    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(rp) = runtime_path {
        roots.push(rp.to_path_buf());
    }
    if let Some(dir) = super::RUNTIME_PATH_OVERRIDE.get() {
        roots.push(dir.clone());
    }
    if let Ok(env_path) = std::env::var("SIMPLE_RUNTIME_PATH") {
        if !env_path.is_empty() {
            roots.push(PathBuf::from(env_path));
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            roots.push(dir.to_path_buf());
            roots.push(dir.join("runtime-authority"));
        }
    }

    for root in &roots {
        for dir in runtime_authority_search_dirs(root) {
            if let Some(found) = usable(dir.join(native_all_name)) {
                return Ok(Some(found));
            }
        }
    }

    let build_result = build_bootstrap_hosted_native_all_archive_with(
        cargo_program,
        runtime_source_root,
        native_all_name,
        temp_dir,
    )
    .and_then(|built| {
        usable(built.clone()).ok_or_else(|| {
            format!(
                "hosted `cargo build --release -p simple-native-all` produced `{}`, \
                 but the archive is missing required runtime owner symbols \
                 (`rt_native_build` / core runtime owners); refusing to fall back to \
                 core-c-bootstrap (which would link Cranelift trap stubs such as \
                 `spl_cranelift_new_aot_module_config_v2`).",
                built.display()
            )
        })
    });
    resolve_bootstrap_native_all_build_result(
        build_result,
        std::env::var("SIMPLE_NO_STUB_FALLBACK").as_deref() == Ok("1"),
        std::env::var("SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK").as_deref() == Ok("1"),
    )
}

pub(super) fn bootstrap_native_all_has_runtime_owners(symbols: &std::collections::HashSet<String>) -> bool {
    ["rt_native_build", "rt_set_args", "rt_alloc", "rt_free",
     "rt_string_new", "rt_string_free", "rt_array_new", "rt_string_new_literal"]
        .iter().all(|symbol| symbols.contains(*symbol))
}

/// Last resort for `bootstrap_hosted_native_all_runtime`: build the hosted
/// archive from the crate that defines `rt_native_build`, into a build dir of
/// our own. Mirrors `build_core_c_runtime_library`'s "provision it yourself"
/// contract for the core lane, one level up.
#[allow(dead_code)]
fn build_bootstrap_hosted_native_all_archive(native_all_name: &str, temp_dir: &Path) -> Result<PathBuf, String> {
    let runtime_source_root = find_core_c_runtime_source_root();
    build_bootstrap_hosted_native_all_archive_with(
        std::ffi::OsStr::new("cargo"),
        runtime_source_root.as_deref(),
        native_all_name,
        temp_dir,
    )
}

fn build_bootstrap_hosted_native_all_archive_with(
    cargo_program: &std::ffi::OsStr,
    runtime_source_root: Option<&Path>,
    native_all_name: &str,
    temp_dir: &Path,
) -> Result<PathBuf, String> {
    let repo_root = runtime_source_root
        .and_then(|root| root.parent())
        .and_then(|src_dir| src_dir.parent())
        .ok_or_else(|| {
            format!(
                "cannot locate repository root to run `cargo build --release -p simple-native-all` \
                 for `{native_all_name}`; refusing to fall back to core-c-bootstrap (which would link \
                 Cranelift trap stubs such as `spl_cranelift_new_aot_module_config_v2`). \
                 Pass a directory containing `{native_all_name}` via --runtime-path or SIMPLE_RUNTIME_PATH."
            )
        })?;
    let manifest = repo_root.join("src").join("compiler_rust").join("Cargo.toml");
    if !manifest.is_file() {
        return Err(format!(
            "cannot run `cargo build --release -p simple-native-all` because manifest `{}` does not exist; \
             refusing to fall back to core-c-bootstrap (which would link Cranelift trap stubs such as \
             `spl_cranelift_new_aot_module_config_v2`). Pass a directory containing `{native_all_name}` \
             via --runtime-path or SIMPLE_RUNTIME_PATH.",
            manifest.display()
        ));
    }
    let target_dir = temp_dir.join("hosted_native_all");
    // Preserve caller-relative cache paths when changing only the child's cwd.
    let target_dir = if target_dir.is_absolute() {
        target_dir
    } else {
        std::env::current_dir()
            .map_err(|err| {
                format!(
                    "cannot resolve current working directory for hosted `cargo build --release -p simple-native-all` \
                     target dir `{}`: {err}; refusing to fall back to core-c-bootstrap (which would link \
                     Cranelift trap stubs such as `spl_cranelift_new_aot_module_config_v2`).",
                    target_dir.display()
                )
            })?
            .join(target_dir)
    };
    let manifest_dir = manifest.parent().ok_or_else(|| {
        format!(
            "hosted `simple-native-all` manifest `{}` has no parent directory",
            manifest.display()
        )
    })?;
    let status = std::process::Command::new(cargo_program)
        // --manifest-path does not change Cargo's .cargo/config.toml discovery root.
        .current_dir(manifest_dir)
        .arg("build")
        .arg("--release")
        .arg("--manifest-path")
        .arg(&manifest)
        .arg("-p")
        .arg("simple-native-all")
        .env("CARGO_TARGET_DIR", &target_dir)
        .status()
        .map_err(|err| {
            format!(
                "failed to spawn `cargo build --release -p simple-native-all` (program `{}`) \
                 for manifest `{}` in target dir `{}`: {err}; refusing to fall back to \
                 core-c-bootstrap (which would link Cranelift trap stubs such as \
                 `spl_cranelift_new_aot_module_config_v2`).",
                Path::new(cargo_program).display(),
                manifest.display(),
                target_dir.display()
            )
        })?;
    if let Some(message) = hosted_native_all_cargo_failure(status.success(), status.code(), &target_dir) {
        return Err(message);
    }
    let built = target_dir.join("release").join(native_all_name);
    if built.is_file() {
        Ok(built)
    } else {
        Err(format!(
            "hosted `cargo build --release -p simple-native-all` exited 0 in `{}` \
             but did not produce expected archive `{}`; refusing to fall back to \
             core-c-bootstrap (which would link Cranelift trap stubs such as \
             `spl_cranelift_new_aot_module_config_v2`).",
            target_dir.display(),
            built.display()
        ))
    }
}

/// Fail-closed diagnosis for the last-resort hosted `simple-native-all` build.
///
/// A failed cargo build used to be swallowed (`None`), letting native-build fall
/// through to the core-c-bootstrap lane and link Cranelift trap stubs
/// (`spl_cranelift_new_aot_module_config_v2`) while the log still ended
/// "0 failed".
fn hosted_native_all_cargo_failure(success: bool, code: Option<i32>, target_dir: &Path) -> Option<String> {
    if success {
        return None;
    }
    let code = code.map_or_else(|| "terminated by signal".to_string(), |c| format!("exit code {c}"));
    Some(format!(
        "hosted `cargo build --release -p simple-native-all` failed ({code}) in `{}`; \
         refusing to fall back to core-c-bootstrap, which would link Cranelift trap stubs \
         (`spl_cranelift_new_aot_module_config_v2`). Fix the cargo error above, or pre-build \
         `simple-native-all` in a short target dir and pass its release dir via --runtime-path \
         or SIMPLE_RUNTIME_PATH.",
        target_dir.display()
    ))
}

fn resolve_bootstrap_native_all_build_result(
    build_result: Result<PathBuf, String>,
    no_stub_fallback: bool,
    allow_core_c_fallback: bool,
) -> Result<Option<PathBuf>, String> {
    match build_result {
        Ok(path) => Ok(Some(path)),
        Err(err) if !no_stub_fallback && allow_core_c_fallback => {
            eprintln!(
                "WARNING: {err}\n\
                 WARNING: SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK=1 is set (and SIMPLE_NO_STUB_FALLBACK!=1); \
                 explicitly falling back to core-c-bootstrap for bootstrap_main, which links \
                 Cranelift trap stubs (spl_cranelift_new_aot_module_config_v2 / \
                 runtime_cranelift_bridge_stub.c)."
            );
            Ok(None)
        }
        Err(err) if no_stub_fallback && allow_core_c_fallback => Err(format!(
            "{err} (SIMPLE_NO_STUB_FALLBACK=1 forbids SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK=1)"
        )),
        Err(err) => Err(err),
    }
}

fn runtime_path_has_abi_complete_simple_core(runtime_path: Option<&Path>) -> bool {
    runtime_path.is_some_and(|path| {
        ["simple-core", "simple_core"].iter().any(|lane_dir| {
            let dir = path.join(lane_dir);
            [
                dir.join("deps").join("libsimple_runtime.a"),
                dir.join("libsimple_runtime.a"),
            ]
            .iter()
            .any(|candidate| candidate.exists() && runtime_archive_has_core_required_symbols(candidate))
        })
    })
}

pub(crate) fn runtime_archive_has_bootstrap_cli_symbols(path: &Path) -> bool {
    let Some(symbols) = archive_defined_symbols(path) else {
        return false;
    };
    [
        "rt_get_args",
        "rt_cli_get_args",
        "rt_array_len",
        "rt_array_get",
        "rt_array_get_text",
        "rt_string_len",
        "rt_string_data",
        "rt_file_read_text",
        "rt_process_run",
    ]
    .iter()
    .all(|symbol| symbols.contains(symbol.trim_start_matches('_')))
}

impl NativeProjectBuilder {
    pub(crate) fn is_authorized_stage4_compiler_entry(&self) -> bool {
        if !cfg!(any(target_os = "linux", target_os = "macos")) {
            return false;
        }
        let Some(entry) = self.entry_file.as_ref().map(|entry| super::safe_canonicalize(entry)) else {
            return false;
        };
        if std::env::var("SIMPLE_COMPILER_ENTRY_STAGE4").as_deref() == Ok("1")
            && entry == super::safe_canonicalize(&self.project_root.join("src/compiler/80.driver/main.spl"))
        {
            return true;
        }
        if std::env::var("SIMPLE_BOOTSTRAP").as_deref() != Ok("1")
            || std::env::var("SIMPLE_BOOTSTRAP_STAGE4").as_deref() != Ok("1")
        {
            return false;
        }
        [
            "src/app/cli/main.spl",
            "src/app/cli/native_build_main.spl",
            "src/app/os/main.spl",
        ]
        .iter()
        .any(|expected| entry == super::safe_canonicalize(&self.project_root.join(expected)))
    }

    pub(crate) fn selected_stage4_compiler_backfill_archive(&self) -> Result<Option<PathBuf>, String> {
        if !self.is_authorized_stage4_compiler_entry() {
            return Ok(None);
        }
        let runtime_path = self
            .config
            .runtime_path
            .as_ref()
            .ok_or_else(|| "Stage4 compiler entry requires an explicit runtime path".to_string())?;
        let archive = runtime_path.join("libsimple_compiler_backfill.a");
        if !archive.is_file() {
            return Err(format!(
                "Stage4 compiler backfill archive is missing: {}",
                archive.display()
            ));
        }
        Ok(Some(archive))
    }

    pub(crate) fn runtime_bundle_prefers_core_lane(&self) -> bool {
        true
    }

    pub(crate) fn resolve_runtime_lane(&self) -> NativeRuntimeLane {
        match self.config.runtime_bundle.as_str() {
            value if runtime_bundle_requests_simple_core(value) => return NativeRuntimeLane::SimpleCore,
            value if runtime_bundle_requests_core_c_bootstrap(value) => return NativeRuntimeLane::CoreCBootstrap,
            value if runtime_bundle_requests_host_gpu(value) => return NativeRuntimeLane::HostGpu,
            value if runtime_bundle_requests_host_gpu_native_all(value) => {
                return NativeRuntimeLane::HostGpuNativeAll
            }
            value if runtime_bundle_requests_bootstrap_tools(value) => return NativeRuntimeLane::BootstrapTools,
            value if runtime_bundle_requests_dynamic_runtime(value) => return NativeRuntimeLane::DynamicRuntime,
            _ => {}
        }
        if std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
            .ok()
            .as_deref()
            .is_some_and(runtime_bundle_requests_dynamic_runtime)
        {
            return NativeRuntimeLane::DynamicRuntime;
        }
        if std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
            .ok()
            .as_deref()
            .is_some_and(runtime_bundle_requests_host_gpu_native_all)
        {
            return NativeRuntimeLane::HostGpuNativeAll;
        }
        if std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
            .ok()
            .as_deref()
            .is_some_and(runtime_bundle_requests_simple_core)
        {
            return NativeRuntimeLane::SimpleCore;
        }
        if std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
            .ok()
            .as_deref()
            .is_some_and(runtime_bundle_requests_core_c_bootstrap)
        {
            return NativeRuntimeLane::CoreCBootstrap;
        }
        if let Some(runtime_path) = self.config.runtime_path.as_deref() {
            return if runtime_path_has_abi_complete_simple_core(Some(runtime_path)) {
                NativeRuntimeLane::SimpleCore
            } else {
                NativeRuntimeLane::CoreCBootstrap
            };
        }
        if find_abi_complete_simple_core_runtime_library().is_some() {
            NativeRuntimeLane::SimpleCore
        } else {
            NativeRuntimeLane::CoreCBootstrap
        }
    }

    pub(crate) fn runtime_bundle_requests_removed_hosted(&self) -> bool {
        if runtime_bundle_requests_hosted(&self.config.runtime_bundle) {
            return true;
        }
        std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
            .ok()
            .as_deref()
            .is_some_and(runtime_bundle_requests_hosted)
    }

    pub(crate) fn runtime_bundle_is_explicit_simple_core(&self) -> bool {
        if runtime_bundle_requests_simple_core(&self.config.runtime_bundle) {
            return true;
        }
        std::env::var("SIMPLE_NATIVE_RUNTIME_BUNDLE")
            .ok()
            .as_deref()
            .is_some_and(runtime_bundle_requests_simple_core)
    }

    pub(crate) fn reject_unexpected_native_all(
        &self,
        selected_runtime: Option<&(PathBuf, bool)>,
    ) -> Result<(), String> {
        if let Some((runtime_lib, true)) = selected_runtime {
            if is_bootstrap_main_entry(&self.entry_file)
                || matches!(
                    self.resolve_runtime_lane(),
                    NativeRuntimeLane::HostGpu | NativeRuntimeLane::HostGpuNativeAll | NativeRuntimeLane::BootstrapTools
                )
            {
                return Ok(());
            }
            let entry = self
                .entry_file
                .as_ref()
                .map(|path| path.display().to_string())
                .unwrap_or_else(|| "<none>".to_string());
            return Err(format!(
                "native-build refused hosted native_all runtime for `{}` on the `{}` lane: selected `{}`. Use `--runtime-bundle simple-core` with an ABI-complete pure Simple archive or `--runtime-bundle core-c-bootstrap` for the C bootstrap runtime.",
                entry,
                self.resolve_runtime_lane().display_name(),
                runtime_lib.display()
            ));
        }
        Ok(())
    }

    pub(super) fn bootstrap_tools_authority(&self) -> Result<BootstrapToolsAuthority, String> {
        if !is_bootstrap_tool_entry(&self.project_root, self.entry_file.as_deref()) {
            return Err("bootstrap-tools is restricted to canonical bootstrap verification tool entries".to_string());
        }
        let runtime_path = self.config.runtime_path.as_deref()
            .ok_or("bootstrap-tools requires an explicit admitted runtime capsule path")?;
        let compiler = std::env::current_exe().map_err(|error| error.to_string())?;
        let (native_all_name, _) = runtime_archive_names(super::effective_target().linker_flavor());
        admitted_bootstrap_tools_authority(runtime_path, &compiler, native_all_name)
    }

    /// The `host-gpu-native-all` archive: `<runtime-path>/libsimple_native_all.a`
    /// (or `deps/`), admitted only when it defines the Vulkan runtime and the
    /// provider registry. A default-feature archive fails closed here instead
    /// of failing the link with hundreds of undefined `rt_vulkan_*`.
    fn host_gpu_native_all_runtime(&self) -> Result<PathBuf, String> {
        let runtime_path = self.config.runtime_path.as_deref().ok_or(
            "the host-gpu-native-all lane requires --runtime-path <cargo target dir> holding a \
             `cargo build --release -p simple-native-all --features vulkan` archive",
        )?;
        let (native_all_name, _) = runtime_archive_names(super::effective_target().linker_flavor());
        let archive = [runtime_path.join(native_all_name), runtime_path.join("deps").join(native_all_name)]
            .into_iter()
            .find(|path| path.is_file())
            .ok_or_else(|| format!("host-gpu-native-all: no {native_all_name} under {}", runtime_path.display()))?;
        let defined = archive_defined_symbols(&archive)
            .ok_or_else(|| format!("host-gpu-native-all: cannot read symbols of {}", archive.display()))?;
        let missing: Vec<&str> =
            HOST_GPU_NATIVE_ALL_REQUIRED.iter().copied().filter(|name| !defined.contains(*name)).collect();
        if !missing.is_empty() {
            return Err(format!(
                "host-gpu-native-all: {} does not define {}; rebuild it with \
                 `cargo build --release -p simple-native-all --features vulkan`",
                archive.display(),
                missing.join(", ")
            ));
        }
        Ok(archive)
    }

    pub(crate) fn selected_runtime_library(&self, temp_dir: &Path) -> Result<Option<(PathBuf, bool)>, String> {
        self.validate_piped_observer_lane()?;
        if self.piped_observer.is_rust() {
            let core = super::tools::build_core_c_runtime_with_piped_observer(
                &temp_dir.join("core_c_runtime"), &self.piped_observer)
                .ok_or("failed to build the selected observer's core-C owner")?;
            return Ok(Some((core, false)));
        }
        // Only the bootstrap CLI entry may still ask for the Rust-hosted bundle.
        // A Stage4 compiler entry must build on the core-C lane or fail closed
        // (doc/04_architecture/runtime/default_native_runtime_shift_to_c_core_abi.md);
        // it used to be let past this check and then have its explicit `hosted`
        // request silently re-routed to core-C by resolve_runtime_lane.
        // CROSS BARE-METAL: never inject the core-C runtime archive.
        //
        // build_c_runtime_library() compiles src/runtime/*.c with
        // target_c_compiler(), which resolves to the plain host `cc` when no
        // hosted-Linux cross compiler matches — and it passes no `--target=`.
        // For a bare-metal CROSS target that silently produces HOST-arch
        // objects, and the freestanding link then dies with dozens of
        //   ld.lld: error: .../libsimple_runtime.a(runtime_memory.o) is
        //   incompatible with .../_boot_freestanding_runtime.o
        // (verified 2026-08-31 on aarch64-unknown-none-elf: the boot object was
        // ARM aarch64 while every core_c_runtime member was x86-64). This is why
        // scripts/os/build-simpleos-aarch64-limine-kernel.shs cannot be
        // reproduced from source with a freshly built seed.
        //
        // The core-C archive is also wrong on the merits here, not merely
        // mis-targeted: it carries runtime_process.c, runtime_fork.c,
        // runtime_thread.c, runtime_terminal.c and friends, which assume a
        // hosted libc that a bare-metal image does not have. A freestanding
        // build supplies its own runtime through the boot-object autodiscovery
        // path (the `boot/freestanding_runtime.c` sibling of the --entry file),
        // which is exactly the substitute for this archive.
        //
        // Deliberately scoped to NON-HOST bare-metal so the x86_64-on-x86_64
        // SimpleOS lanes — where host == target and the archive links fine —
        // keep their current behaviour byte for byte. Cross bare-metal is
        // 100% broken today, so this cannot regress a working configuration.
        {
            let t = super::effective_target();
            if t.os == simple_common::target::TargetOS::None && !t.is_host() {
                return Ok(None);
            }
        }
        let bootstrap_hosted = is_bootstrap_main_entry(&self.entry_file);
        if self.runtime_bundle_requests_removed_hosted() && !bootstrap_hosted {
            return Err(
                "native-build removed Rust-hosted runtime bundles; use simple-core or core-c-bootstrap".to_string(),
            );
        }
        let lane = self.resolve_runtime_lane();
        if lane == NativeRuntimeLane::BootstrapTools {
            return self.bootstrap_tools_authority().map(|authority| Some((authority.native_all, true)));
        }
        if self.is_authorized_stage4_compiler_entry() {
            // The rejection below is the SAME intent 6c97e5709ad landed: a
            // Stage4 compiler entry that asks for a lane it will not get must
            // be told so, never silently re-routed to core-C. `DynamicRuntime`
            // honours that intent rather than overriding it -- it is an
            // explicit, named request that is answered with exactly the runtime
            // it asked for, and it is the only lane added here.
            match lane {
                NativeRuntimeLane::CoreCBootstrap => {
                    let core_dir = temp_dir.join("core_c_runtime");
                    let core = build_stage4_compiler_core_c_runtime_library(&core_dir)
                        .ok_or_else(|| "failed to build the Stage4 core-C runtime archive".to_string())?;
                    return Ok(Some((core, false)));
                }
                NativeRuntimeLane::DynamicRuntime => {
                    let shared = find_dynamic_runtime_library(self.config.runtime_path.as_deref()).ok_or_else(|| {
                        format!(
                            "native-build could not find `{}` for the dynamic-runtime lane; pass --runtime-path or set SIMPLE_RUNTIME_PATH to the directory holding it",
                            shared_runtime_library_name()
                        )
                    })?;
                    return Ok(Some((shared, false)));
                }
                _ => {
                    return Err(format!(
                        "Stage4 compiler entry requires the core-c-bootstrap or dynamic-runtime runtime lane (asked for `{}`)",
                        lane.display_name()
                    ))
                }
            }
        }
        // The dynamic lane is scoped to the Stage4 compiler entry on purpose.
        // Every other entry keeps whatever archive it links today; widening the
        // lane is a separate, reviewable change, not a side effect of this one.
        if lane == NativeRuntimeLane::DynamicRuntime {
            let entry = self
                .entry_file
                .as_ref()
                .map(|path| path.display().to_string())
                .unwrap_or_else(|| "<none>".to_string());
            return Err(format!(
                "the dynamic-runtime lane is available only to the Stage4 compiler entry; `{entry}` is not one"
            ));
        }
        if lane == NativeRuntimeLane::HostGpuNativeAll {
            return self.host_gpu_native_all_runtime().map(|archive| Some((archive, true)));
        }
        let mut candidates: Vec<(PathBuf, bool)> = Vec::new();
        let (native_all_name, runtime_name) = runtime_archive_names(super::effective_target().linker_flavor());

        if is_bootstrap_main_entry(&self.entry_file) {
            if let Some(native_all) =
                bootstrap_hosted_native_all_runtime(self.config.runtime_path.as_deref(), native_all_name, temp_dir)?
            {
                return Ok(Some((native_all, true)));
            }
        }

        if runtime_bundle_requests_host_gpu(&self.config.runtime_bundle) {
            // `host-gpu` now selects the core-C loader only. CUDA, Vulkan, and
            // Metal implementations are provider DSOs admitted at runtime;
            // selecting a feature-built Rust archive here would install strong
            // symbols that bypass the loader's weak trampolines.
            // The final host-GPU link also includes the hosted Rust rlib
            // (linker.rs). Its packing callback must observe C thread starts.
            let core_dir = temp_dir.join("host_gpu_core_c_runtime");
            let core = build_core_c_runtime_supplement_library(&core_dir)
                .ok_or_else(|| "failed to build the host-gpu core-C provider loader".to_string())?;
            return Ok(Some((core, false)));
        }

        // A source checkout is authoritative for the explicit core-C lane.
        // A runtime path beside a staged compiler may contain the Rust hosted
        // `libsimple_runtime.a`; its small bootstrap-CLI symbol prefix is not
        // proof that it provides mutex, thread, or piped-process entry points
        // required by an arbitrary application closure. Build the complete
        // core-C archive from the checked-out sources before considering a
        // prebuilt fallback. Deployed compilers without `src/runtime` retain
        // the fallback path below.
        if lane == NativeRuntimeLane::CoreCBootstrap && find_core_c_runtime_source_root().is_some() {
            let core_c_dir = temp_dir.join("core_c_runtime");
            let runtime = build_core_c_runtime_library(&core_c_dir).ok_or_else(|| {
                format!(
                    "native-build could not build the core-C runtime archive in {}",
                    core_c_dir.display()
                )
            })?;
            return Ok(Some((runtime, false)));
        }

        let mut saw_core_c_runtime_path_archive = false;
        let mut push_runtime_candidates = |dir: &Path| {
            let runtime_deps = dir.join("deps").join(runtime_name);
            let runtime = dir.join(runtime_name);
            match lane {
                NativeRuntimeLane::CoreCBootstrap => {
                    if runtime_deps.exists() {
                        saw_core_c_runtime_path_archive = true;
                        if runtime_archive_has_bootstrap_cli_symbols(&runtime_deps) {
                            candidates.push((runtime_deps, false));
                        }
                    }
                    if runtime.exists() {
                        saw_core_c_runtime_path_archive = true;
                        if runtime_archive_has_bootstrap_cli_symbols(&runtime) {
                            candidates.push((runtime, false));
                        }
                    }
                }
                NativeRuntimeLane::SimpleCore => {
                    for lane_dir in ["simple-core", "simple_core"] {
                        let candidate_dir = dir.join(lane_dir);
                        let lane_runtime_deps = candidate_dir.join("deps").join(runtime_name);
                        let lane_runtime = candidate_dir.join(runtime_name);
                        if lane_runtime_deps.exists() {
                            candidates.push((lane_runtime_deps, false));
                        }
                        if lane_runtime.exists() {
                            candidates.push((lane_runtime, false));
                        }
                    }
                }
                NativeRuntimeLane::HostGpu | NativeRuntimeLane::HostGpuNativeAll | NativeRuntimeLane::BootstrapTools => {}
                // Unreachable: the dynamic lane returns above.
                NativeRuntimeLane::DynamicRuntime => {}
            }
        };

        if let Some(ref rp) = self.config.runtime_path {
            push_runtime_candidates(rp);
        } else {
            match lane {
                NativeRuntimeLane::SimpleCore => {
                    if let Some(runtime) = find_abi_complete_simple_core_runtime_library() {
                        candidates.push((runtime, false));
                    }
                }
                NativeRuntimeLane::CoreCBootstrap => {
                    // When the core-C archive fails to build we still link whatever
                    // find_runtime_library() turns up -- a generic runtime roughly 28x
                    // larger. Say so here; otherwise the only symptom is a binary-size
                    // assertion far away from the real cause.
                    let core_c_dir = temp_dir.join("core_c_runtime");
                    match build_core_c_runtime_library(&core_c_dir) {
                        Some(runtime) => candidates.push((runtime, false)),
                        // In a source checkout the core-C archive MUST build; a failure
                        // there is a toolchain defect, not a supported configuration.
                        // Falling through to find_runtime_library() links a generic
                        // archive ~28x larger and only surfaces as a distant
                        // binary-size assertion. A deployed compiler ships a prebuilt
                        // core-c-bootstrap archive and has no src/runtime, so it
                        // legitimately keeps the fallback.
                        None if find_core_c_runtime_source_root().is_some() => {
                            return Err(format!(
                                "native-build could not build the core-C runtime archive in {}. \
                                 core-C runtime sources are present, so this is a toolchain \
                                 failure rather than a missing prebuilt runtime. Re-run with \
                                 SIMPLE_NATIVE_BUILD_RUST_TRACE=1 to see the failing compile.",
                                core_c_dir.display()
                            ));
                        }
                        None => eprintln!(
                            "warning: no core-C runtime sources found; falling back to a \
                             prebuilt runtime from find_runtime_library() (expect a much \
                             larger binary if it is not the core-c-bootstrap lane)"
                        ),
                    }
                    if let Some(runtime) = find_runtime_library() {
                        if !candidates.iter().any(|(p, _)| p == &runtime) {
                            candidates.push((runtime, false));
                        }
                    }
                }
                NativeRuntimeLane::HostGpu | NativeRuntimeLane::HostGpuNativeAll | NativeRuntimeLane::BootstrapTools => {}
                // Unreachable: the dynamic lane returns above.
                NativeRuntimeLane::DynamicRuntime => {}
            }
        }

        if lane == NativeRuntimeLane::CoreCBootstrap
            && candidates.is_empty()
            && (self.config.runtime_path.is_none() || saw_core_c_runtime_path_archive)
        {
            if let Some(runtime) = build_core_c_runtime_library(&temp_dir.join("core_c_runtime")) {
                candidates.push((runtime, false));
            }
            if let Some(runtime) = find_runtime_library() {
                if runtime_archive_has_bootstrap_cli_symbols(&runtime) && !candidates.iter().any(|(p, _)| p == &runtime)
                {
                    candidates.push((runtime, false));
                }
            }
        }

        if let Some(selected) = candidates.into_iter().next() {
            return Ok(Some(selected));
        }

        if self.runtime_bundle_is_explicit_simple_core() {
            let entry = self
                .entry_file
                .as_ref()
                .map(|path| path.display().to_string())
                .unwrap_or_else(|| "<none>".to_string());
            return Err(format!(
                "native-build requested `simple-core` for `{}` but no simple-core runtime archive was found. Provide SIMPLE_SIMPLE_CORE_PATH/SIMPLE_CORE_RUNTIME_PATH or use `--runtime-bundle core-c-bootstrap` while the pure-Simple lane is still being ported.",
                entry
            ));
        }

        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtime_archive_names_follow_linker_flavor() {
        assert_eq!(
            runtime_archive_names(LinkerFlavor::Gnu),
            ("libsimple_native_all.a", "libsimple_runtime.a")
        );
        assert_eq!(
            runtime_archive_names(LinkerFlavor::Msvc),
            ("simple_native_all.lib", "simple_runtime.lib")
        );
    }

    fn bootstrap_tools_fixture() -> (tempfile::TempDir, PathBuf) {
        let root = tempfile::tempdir().unwrap();
        let compiler = root.path().join("compiler");
        std::fs::write(&compiler, b"admitted compiler bytes").unwrap();
        std::fs::write(root.path().join("libsimple_native_all.a"), b"native owner archive bytes").unwrap();
        std::fs::create_dir(root.path().join("deps")).unwrap();
        std::fs::write(root.path().join("deps/libspl_hosted_runtime-owner.rlib"), b"hosted owner bytes").unwrap();
        bootstrap_tools_fixture_receipts(root.path(), &compiler, "deps/libspl_hosted_runtime-owner.rlib");
        (root, compiler)
    }

    fn bootstrap_tools_fixture_receipts(root: &Path, compiler: &Path, hosted_relative: &str) {
        let hash = |path: &Path| bootstrap_tools_file_sha256(path).unwrap();
        let hosted = format!(
            "schema=simple-bootstrap-hosted-runtime-authority-v1\nstatus=frozen\nrelative_path={hosted_relative}\nsha256={}\n",
            hash(&root.join(hosted_relative)),
        );
        std::fs::write(root.join("hosted-runtime.env"), hosted).unwrap();
        let capsule = format!(
            "schema=simple-phase2-runtime-capsule-v2\nstatus=frozen\ncompiler_sha256={}\nnative_all_sha256={}\nhosted_authority_receipt_sha256={}\n",
            hash(compiler), hash(&root.join("libsimple_native_all.a")), hash(&root.join("hosted-runtime.env")),
        );
        std::fs::write(root.join("phase2-runtime-capsule.env"), capsule).unwrap();
    }

    #[test]
    fn bootstrap_tools_lane_has_explicit_name_and_exact_entry_allowlist() {
        assert!(runtime_bundle_requests_bootstrap_tools("bootstrap-tools"));
        // The native-build command parser must forward this exact lane name to
        // the authority gate; accepted internal config alone is insufficient.
        assert!(crate::native_build_sffi::is_valid_runtime_bundle("bootstrap-tools"));
        for name in ["hosted", "all", "host-gpu", "bootstrap_tools", "auto"] {
            assert!(!runtime_bundle_requests_bootstrap_tools(name));
        }
        for name in ["hosted", "all", "rust-hosted", "bootstrap_tools"] {
            assert!(!crate::native_build_sffi::is_valid_runtime_bundle(name));
        }
        let root = tempfile::tempdir().unwrap();
        for entry in ["src/app/cli/_CliMain/main_and_help.spl", "src/app/test_runner_new/main.spl",
            "src/app/mcp/main.spl", "src/app/simple_lsp_mcp/main.spl"] {
            assert!(is_bootstrap_tool_entry(root.path(), Some(&root.path().join(entry))));
        }
        for entry in ["src/app/cli/main.spl", "src/app/unrelated/main.spl", "src/compiler/80.driver/main.spl",
            "other/src/app/mcp/main.spl"] {
            assert!(!is_bootstrap_tool_entry(root.path(), Some(&root.path().join(entry))));
        }
        assert!(!is_bootstrap_tool_entry(root.path(), None));
    }

    #[test]
    fn bootstrap_tools_authority_selects_receipt_owned_archives() {
        let (root, compiler) = bootstrap_tools_fixture();
        // A different rlib cannot win through discovery order or modification time.
        std::fs::write(root.path().join("deps/libspl_hosted_runtime-newer.rlib"), b"unadmitted").unwrap();
        let authority = admitted_bootstrap_tools_authority(root.path(), &compiler, "libsimple_native_all.a").unwrap();
        assert_eq!(authority.native_all, root.path().join("libsimple_native_all.a"));
        assert_eq!(authority.hosted_runtime, root.path().join("deps/libspl_hosted_runtime-owner.rlib"));
    }

    #[test]
    fn bootstrap_tools_authority_rejects_changed_bound_inputs() {
        for relative in ["compiler", "libsimple_native_all.a", "hosted-runtime.env", "deps/libspl_hosted_runtime-owner.rlib"] {
            let (root, compiler) = bootstrap_tools_fixture();
            std::fs::write(root.path().join(relative), b"changed").unwrap();
            assert!(admitted_bootstrap_tools_authority(root.path(), &compiler, "libsimple_native_all.a").is_err(), "{relative}");
        }
    }

    #[test]
    fn bootstrap_tools_authority_rejects_missing_or_nonfrozen_capsule() {
        let (root, compiler) = bootstrap_tools_fixture();
        let path = root.path().join("phase2-runtime-capsule.env");
        let valid = std::fs::read_to_string(&path).unwrap();
        std::fs::write(&path, valid.replace("status=frozen", "status=unadmitted")).unwrap();
        assert!(admitted_bootstrap_tools_authority(root.path(), &compiler, "libsimple_native_all.a").is_err());
        std::fs::remove_file(path).unwrap();
        assert!(admitted_bootstrap_tools_authority(root.path(), &compiler, "libsimple_native_all.a").is_err());
    }

    #[test]
    fn bootstrap_tools_authority_rejects_escaped_hosted_path_and_duplicate_fields() {
        let (root, compiler) = bootstrap_tools_fixture();
        // Even hash-bound traversal is not an in-capsule authority.
        bootstrap_tools_fixture_receipts(root.path(), &compiler, "deps/../deps/libspl_hosted_runtime-owner.rlib");
        assert!(admitted_bootstrap_tools_authority(root.path(), &compiler, "libsimple_native_all.a").is_err());
        let path = root.path().join("phase2-runtime-capsule.env");
        let mut text = std::fs::read_to_string(&path).unwrap();
        text.push_str("status=frozen\n");
        std::fs::write(path, text).unwrap();
        assert!(admitted_bootstrap_tools_authority(root.path(), &compiler, "libsimple_native_all.a").is_err());
    }

    #[test]
    fn hosted_native_all_cargo_failure_fails_closed() {
        let dir = Path::new("target-dir");
        assert!(hosted_native_all_cargo_failure(true, Some(0), dir).is_none());
        let message = hosted_native_all_cargo_failure(false, Some(101), dir)
            .expect("failed cargo build must return an error");
        assert!(message.contains("simple-native-all"));
        assert!(message.contains("exit code 101"));
        assert!(message.contains("spl_cranelift_new_aot_module_config_v2"));
        assert!(message.contains("core-c-bootstrap"));
        let signal = hosted_native_all_cargo_failure(false, None, dir)
            .expect("signal termination must return an error");
        assert!(signal.contains("terminated by signal"));
    }

    #[test]
    fn build_bootstrap_hosted_native_all_archive_fails_closed_on_spawn_and_nonzero_exit() {
        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("src").join("runtime");
        let manifest_dir = temp.path().join("src").join("compiler_rust");
        std::fs::create_dir_all(&runtime_root).unwrap();
        std::fs::create_dir_all(&manifest_dir).unwrap();
        std::fs::write(manifest_dir.join("Cargo.toml"), "[package]\nname = \"dummy\"\nversion = \"0.1.0\"\n")
            .unwrap();
        let out_temp = temp.path().join("build-temp");
        std::fs::create_dir_all(&out_temp).unwrap();

        let missing_cargo = temp.path().join("definitely-missing-cargo-binary");
        let spawn_err = build_bootstrap_hosted_native_all_archive_with(
            missing_cargo.as_os_str(),
            Some(&runtime_root),
            "libsimple_native_all.a",
            &out_temp,
        )
        .unwrap_err();
        assert!(spawn_err.contains("failed to spawn"), "{spawn_err}");
        assert!(spawn_err.contains("simple-native-all"), "{spawn_err}");
        assert!(spawn_err.contains("spl_cranelift_new_aot_module_config_v2"), "{spawn_err}");

        // `rustc` is present in the cargo test environment and immediately exits
        // nonzero when handed cargo's `build --release ...` arguments.
        let exit_err = build_bootstrap_hosted_native_all_archive_with(
            std::ffi::OsStr::new("rustc"),
            Some(&runtime_root),
            "libsimple_native_all.a",
            &out_temp,
        )
        .unwrap_err();
        assert!(exit_err.contains("simple-native-all"), "{exit_err}");
        assert!(exit_err.contains("failed (exit code"), "{exit_err}");
        assert!(exit_err.contains("hosted_native_all"), "{exit_err}");
        assert!(exit_err.contains("spl_cranelift_new_aot_module_config_v2"), "{exit_err}");

        let missing_root_err = build_bootstrap_hosted_native_all_archive_with(
            std::ffi::OsStr::new("cargo"),
            None,
            "libsimple_native_all.a",
            &out_temp,
        )
        .unwrap_err();
        assert!(missing_root_err.contains("simple-native-all"), "{missing_root_err}");
    }

    #[test]
    fn bootstrap_native_all_fallback_respects_no_stub_fallback_and_explicit_opt_in() {
        let _guard = crate::pipeline::execution::runtime_bundle_env_lock_for_tests()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let old_runtime_path = std::env::var_os("SIMPLE_RUNTIME_PATH");
        let old_no_stub = std::env::var_os("SIMPLE_NO_STUB_FALLBACK");
        let old_allow_core_c = std::env::var_os("SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK");

        let ok_path = PathBuf::from("libsimple_native_all.a");
        assert_eq!(
            resolve_bootstrap_native_all_build_result(Ok(ok_path.clone()), true, false).unwrap(),
            Some(ok_path)
        );
        // Default fails closed even when SIMPLE_NO_STUB_FALLBACK is unset.
        let err_default = resolve_bootstrap_native_all_build_result(
            Err("cargo failed".to_string()),
            false,
            false,
        )
        .unwrap_err();
        assert!(err_default.contains("cargo failed"), "{err_default}");

        // SIMPLE_NO_STUB_FALLBACK=1 must reject even when explicit opt-in is set.
        let err_strict = resolve_bootstrap_native_all_build_result(
            Err("cargo failed".to_string()),
            true,
            true,
        )
        .unwrap_err();
        assert!(err_strict.contains("SIMPLE_NO_STUB_FALLBACK=1"), "{err_strict}");

        // Explicit opt-in without SIMPLE_NO_STUB_FALLBACK=1 allows core-c fallback.
        assert_eq!(
            resolve_bootstrap_native_all_build_result(Err("cargo failed".to_string()), false, true).unwrap(),
            None
        );

        let temp = tempfile::tempdir().unwrap();
        let runtime_root = temp.path().join("src").join("runtime");
        let manifest_dir = temp.path().join("src").join("compiler_rust");
        std::fs::create_dir_all(&runtime_root).unwrap();
        std::fs::create_dir_all(&manifest_dir).unwrap();
        std::fs::write(manifest_dir.join("Cargo.toml"), "[package]\nname = \"dummy\"\nversion = \"0.1.0\"\n")
            .unwrap();
        let empty_runtime_path = temp.path().join("empty-runtime");
        let out_temp = temp.path().join("build-temp");
        std::fs::create_dir_all(&empty_runtime_path).unwrap();
        std::fs::create_dir_all(&out_temp).unwrap();

        unsafe {
            std::env::remove_var("SIMPLE_RUNTIME_PATH");
            std::env::remove_var("SIMPLE_NO_STUB_FALLBACK");
            std::env::remove_var("SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK");
        }
        let default_err = bootstrap_hosted_native_all_runtime_with(
            Some(&empty_runtime_path),
            "libsimple_native_all.a",
            &out_temp,
            std::ffi::OsStr::new("rustc"),
            Some(&runtime_root),
        )
        .unwrap_err();
        assert!(default_err.contains("simple-native-all"), "{default_err}");

        unsafe {
            std::env::set_var("SIMPLE_NO_STUB_FALLBACK", "1");
            std::env::set_var("SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK", "1");
        }
        let strict_err = bootstrap_hosted_native_all_runtime_with(
            Some(&empty_runtime_path),
            "libsimple_native_all.a",
            &out_temp,
            std::ffi::OsStr::new("rustc"),
            Some(&runtime_root),
        )
        .unwrap_err();
        assert!(strict_err.contains("SIMPLE_NO_STUB_FALLBACK=1"), "{strict_err}");

        unsafe {
            std::env::remove_var("SIMPLE_NO_STUB_FALLBACK");
            std::env::set_var("SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK", "1");
        }
        assert_eq!(
            bootstrap_hosted_native_all_runtime_with(
                Some(&empty_runtime_path),
                "libsimple_native_all.a",
                &out_temp,
                std::ffi::OsStr::new("rustc"),
                Some(&runtime_root),
            )
            .unwrap(),
            None
        );

        match old_runtime_path {
            Some(v) => unsafe { std::env::set_var("SIMPLE_RUNTIME_PATH", v) },
            None => unsafe { std::env::remove_var("SIMPLE_RUNTIME_PATH") },
        }
        match old_no_stub {
            Some(v) => unsafe { std::env::set_var("SIMPLE_NO_STUB_FALLBACK", v) },
            None => unsafe { std::env::remove_var("SIMPLE_NO_STUB_FALLBACK") },
        }
        match old_allow_core_c {
            Some(v) => unsafe { std::env::set_var("SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK", v) },
            None => unsafe { std::env::remove_var("SIMPLE_ALLOW_BOOTSTRAP_CORE_C_FALLBACK") },
        }
    }
}
