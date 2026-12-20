use std::path::{Path, PathBuf};
use std::process::Command;

use simple_common::target::{LinkerFlavor, NativeCodegenBackend, Target, TargetArch, TargetCpu, TargetOS};

use crate::default_native_codegen_backend;
use crate::linker::native::NativeLinker;
use crate::optimizations::NativeOptimizationLevel;

pub(super) fn asm_ret_instruction(target: &Target) -> &'static str {
    simple_common::platform::asm_helpers::asm_ret_instruction(target)
}

pub(super) fn detect_c_compiler(target: &Target) -> String {
    simple_common::platform::cc_detect::detect_c_compiler_for_target(target)
}

pub(super) fn compile_c_args(cc: &str, output: &Path, input: &Path) -> Vec<String> {
    if is_msvc_compiler(cc) {
        vec![
            "/c".to_string(),
            format!("/Fo{}", output.display()),
            input.display().to_string(),
        ]
    } else {
        vec![
            "-O3".to_string(),
            "-c".to_string(),
            "-o".to_string(),
            output.display().to_string(),
            input.display().to_string(),
        ]
    }
}

pub(super) fn is_msvc_compiler(cc: &str) -> bool {
    let base = std::path::Path::new(cc)
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or(cc);
    base.eq_ignore_ascii_case("cl") || base.eq_ignore_ascii_case("cl.exe")
}

pub(super) fn detect_nm_command(target: &Target) -> (String, Vec<String>) {
    if target.os == TargetOS::Windows {
        if Command::new("dumpbin")
            .arg("/?")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
        {
            return ("dumpbin".to_string(), vec!["/SYMBOLS".to_string()]);
        }
        if Command::new("llvm-nm")
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
        {
            return ("llvm-nm".to_string(), vec!["-u".to_string()]);
        }
    }
    ("nm".to_string(), vec!["-u".to_string()])
}

/// Options for native binary compilation.
#[derive(Debug, Clone)]
pub struct NativeBinaryOptions {
    pub output: PathBuf,
    pub target: Target,
    pub opt_level: NativeOptimizationLevel,
    pub backend: Option<NativeCodegenBackend>,
    pub cpu: TargetCpu,
    cpu_explicit: bool,
    pub(crate) capsule: Option<std::sync::Arc<super::capsule::NativeCapsule>>,
    pub layout_optimize: bool,
    pub layout_profile: Option<PathBuf>,
    pub strip: bool,
    pub pie: bool,
    pub shared: bool,
    pub libraries: Vec<String>,
    pub library_paths: Vec<PathBuf>,
    pub linker: Option<NativeLinker>,
    pub generate_map: bool,
    pub verbose: bool,
}

impl Default for NativeBinaryOptions {
    fn default() -> Self {
        let target = Target::host();
        let library_paths = Self::default_library_paths_for_target(&target);
        let libraries = Self::default_libraries_for_target(&target);

        Self {
            output: PathBuf::from("a.out"),
            target,
            opt_level: NativeOptimizationLevel::Standard,
            backend: None,
            cpu: TargetCpu::portable_artifact_default_for_arch(target.arch),
            cpu_explicit: false,
            capsule: None,
            layout_optimize: false,
            layout_profile: None,
            strip: true,
            pie: true,
            shared: false,
            libraries,
            library_paths,
            linker: None,
            generate_map: false,
            verbose: false,
        }
    }
}

impl NativeBinaryOptions {
    /// Select a verified archive for the uncached, single-file native executable pipeline.
    pub fn select_core_c_capsule(&mut self, dir: &Path) -> Result<(), String> {
        if self.target != Target::host() || !cfg!(target_os = "linux") || self.shared {
            return Err("core-C capsule selection requires a host Linux executable".into());
        }
        self.capsule = Some(std::sync::Arc::new(super::capsule::NativeCapsule::open(dir)?));
        Ok(())
    }

    pub(super) fn detect_system_library_paths() -> Vec<PathBuf> {
        Self::detect_library_paths_for_target(&Target::host())
    }

    fn push_front_unique(paths: &mut Vec<PathBuf>, path: PathBuf) {
        if !paths.contains(&path) {
            paths.insert(0, path);
        }
    }

    fn extend_unique<T: PartialEq>(items: &mut Vec<T>, extra: impl IntoIterator<Item = T>) {
        for item in extra {
            if !items.contains(&item) {
                items.push(item);
            }
        }
    }

    fn default_library_paths_for_target(target: &Target) -> Vec<PathBuf> {
        let mut library_paths = Self::detect_library_paths_for_target(target);

        if target.uses_host_runtime_abi() {
            if let Some(compiler_path) = Self::find_compiler_library_path() {
                Self::push_front_unique(&mut library_paths, compiler_path);
            }
        }

        if let Some(runtime_path) = Self::find_runtime_library_path_for_target(target) {
            Self::push_front_unique(&mut library_paths, runtime_path);
        } else if target.uses_host_runtime_abi() {
            let cwd_debug = std::env::current_dir().ok().map(|p| p.join("target/debug"));
            if let Some(path) = cwd_debug.filter(|path| Self::runtime_lib_exists(path)) {
                Self::push_front_unique(&mut library_paths, path);
            }
        }

        library_paths
    }

    pub fn default_libraries_for_target(target: &Target) -> Vec<String> {
        simple_common::platform::link_config::default_libraries_for_target(target)
    }

    pub fn detect_library_paths_for_target(target: &Target) -> Vec<PathBuf> {
        let mut paths = Vec::new();

        match target.os {
            TargetOS::Linux => {
                let arch_dirs: &[&str] = match target.arch {
                    TargetArch::X86_64 => &[
                        "/lib/x86_64-linux-gnu",
                        "/usr/lib/x86_64-linux-gnu",
                        "/lib64",
                        "/usr/lib64",
                    ],
                    TargetArch::Aarch64 => &[
                        "/lib/aarch64-linux-gnu",
                        "/usr/lib/aarch64-linux-gnu",
                        "/usr/aarch64-linux-gnu/lib",
                    ],
                    TargetArch::Riscv64 => &[
                        "/lib/riscv64-linux-gnu",
                        "/usr/lib/riscv64-linux-gnu",
                        "/usr/riscv64-linux-gnu/lib",
                    ],
                    _ => &[],
                };
                let gcc_roots: &[&str] = match target.arch {
                    TargetArch::X86_64 => &["/usr/lib/gcc/x86_64-linux-gnu", "/usr/lib/gcc-cross/x86_64-linux-gnu"],
                    TargetArch::Aarch64 => &["/usr/lib/gcc/aarch64-linux-gnu", "/usr/lib/gcc-cross/aarch64-linux-gnu"],
                    TargetArch::Riscv64 => &["/usr/lib/gcc/riscv64-linux-gnu", "/usr/lib/gcc-cross/riscv64-linux-gnu"],
                    _ => &[],
                };

                for path in arch_dirs {
                    let p = PathBuf::from(path);
                    if p.exists() {
                        paths.push(p);
                    }
                }

                for root in gcc_roots {
                    if let Ok(entries) = std::fs::read_dir(root) {
                        for entry in entries.flatten() {
                            let path = entry.path();
                            if path.is_dir() {
                                paths.push(path);
                            }
                        }
                    }
                }

                for path in ["/lib", "/usr/lib"] {
                    let p = PathBuf::from(path);
                    if p.exists() {
                        paths.push(p);
                    }
                }
            }
            TargetOS::MacOS => {
                if let Ok(output) = std::process::Command::new("xcrun").args(["--show-sdk-path"]).output() {
                    if output.status.success() {
                        let sdk = String::from_utf8_lossy(&output.stdout).trim().to_string();
                        let sdk_lib = PathBuf::from(&sdk).join("usr/lib");
                        if sdk_lib.exists() {
                            paths.push(sdk_lib);
                        }
                    }
                }
                for path in ["/usr/lib", "/usr/local/lib"] {
                    let p = PathBuf::from(path);
                    if p.exists() {
                        paths.push(p);
                    }
                }
            }
            TargetOS::FreeBSD => {
                for path in ["/usr/lib", "/usr/local/lib"] {
                    let p = PathBuf::from(path);
                    if p.exists() {
                        paths.push(p);
                    }
                }
            }
            TargetOS::Windows => {
                let arch_subdir = match target.arch {
                    TargetArch::X86_64 => "x64",
                    TargetArch::Aarch64 => "arm64",
                    TargetArch::X86 => "x86",
                    TargetArch::Arm => "arm",
                    _ => "x64",
                };

                for env_var in ["UniversalCRTSdkDir", "WindowsSdkDir"] {
                    if let Ok(sdk_dir) = std::env::var(env_var) {
                        if let Ok(version) = std::env::var("WindowsSDKVersion") {
                            let version = version.trim_end_matches('\\');
                            for subdir in ["um", "ucrt"] {
                                let p = PathBuf::from(&sdk_dir)
                                    .join("Lib")
                                    .join(version)
                                    .join(subdir)
                                    .join(arch_subdir);
                                if p.exists() {
                                    paths.push(p);
                                }
                            }
                        }
                    }
                }

                for env_var in ["VCToolsInstallDir", "VCINSTALLDIR"] {
                    if let Ok(vc_dir) = std::env::var(env_var) {
                        let p = PathBuf::from(&vc_dir).join("lib").join(arch_subdir);
                        if p.exists() {
                            paths.push(p);
                        }
                    }
                }
            }
            _ => {}
        }

        paths
    }

    pub fn static_lib_name(base: &str, target: &Target) -> String {
        match target.linker_flavor() {
            LinkerFlavor::Msvc => format!("{}.lib", base),
            _ => format!("lib{}.a", base),
        }
    }

    fn runtime_lib_exists(dir: &Path) -> bool {
        dir.join("libsimple_runtime.a").exists() || dir.join("simple_runtime.lib").exists()
    }

    fn current_exe_is_release_shim(exe_dir: &Path) -> bool {
        let mut dir = Some(exe_dir);
        while let Some(path) = dir {
            if path.file_name().and_then(|n| n.to_str()) == Some("release")
                && path.parent().and_then(|p| p.file_name()).and_then(|n| n.to_str()) == Some("bin")
            {
                return true;
            }
            dir = path.parent();
        }
        false
    }

    fn repo_release_artifact_path_from_dir(exe_dir: &Path, exists: fn(&Path) -> bool) -> Option<PathBuf> {
        if !Self::current_exe_is_release_shim(exe_dir) {
            return None;
        }

        let mut dir = Some(exe_dir);
        while let Some(path) = dir {
            let candidate = path.join("src/compiler_rust/target/release");
            if exists(&candidate) {
                return candidate.canonicalize().ok();
            }
            // Pure-Simple self-hosted deploys (`bin/release/<triple>/simple`)
            // ship their runtime static lib under `build/simple-core`, not a
            // cargo `target/release` dir (no release cargo profile is built
            // by the default self-hosted bootstrap). Check it too so a
            // deployed self-hosted binary can auto-discover rt_alloc et al.
            // without requiring an explicit SIMPLE_RUNTIME_PATH override.
            let simple_core_candidate = path.join("build/simple-core");
            if exists(&simple_core_candidate) {
                return simple_core_candidate.canonicalize().ok();
            }
            dir = path.parent();
        }
        None
    }

    fn repo_release_artifact_path_from_exe(exists: fn(&Path) -> bool) -> Option<PathBuf> {
        let exe = std::env::current_exe().ok()?;
        let exe_dir = exe.parent()?;
        Self::repo_release_artifact_path_from_dir(exe_dir, exists)
    }

    pub fn find_runtime_library_path() -> Option<PathBuf> {
        Self::find_runtime_library_path_for_target(&Target::host())
    }

    pub fn find_runtime_library_path_for_target(target: &Target) -> Option<PathBuf> {
        if let Ok(path) = std::env::var("SIMPLE_RUNTIME_PATH") {
            let p = PathBuf::from(&path);
            if p.exists() {
                return Some(p);
            }
        }

        if let Some(path) = option_env!("SIMPLE_RUNTIME_PATH") {
            let p = PathBuf::from(path);
            if p.exists() {
                return Some(p);
            }
        }

        if !target.uses_host_runtime_abi() {
            return None;
        }

        if let Ok(exe_path) = std::env::current_exe() {
            if let Some(exe_dir) = exe_path.parent() {
                let deps_dir = exe_dir.join("deps");
                if Self::runtime_lib_exists(&deps_dir) {
                    return deps_dir.canonicalize().ok();
                }

                let lib_dir = exe_dir.join("../lib");
                if Self::runtime_lib_exists(&lib_dir) {
                    return lib_dir.canonicalize().ok();
                }

                if Self::runtime_lib_exists(exe_dir) {
                    return Some(exe_dir.to_path_buf());
                }
            }
        }

        if let Some(path) = Self::repo_release_artifact_path_from_exe(Self::runtime_lib_exists) {
            return Some(path);
        }

        let cargo_target_paths = [
            "build/simple-core",
            "target/debug",
            "target/debug/deps",
            "target/release",
            "target/release/deps",
            "target/bootstrap/deps",
            "target/bootstrap",
            "src/compiler_rust/target/debug",
            "src/compiler_rust/target/debug/deps",
            "src/compiler_rust/target/release",
            "src/compiler_rust/target/release/deps",
            "src/compiler_rust/target/bootstrap/deps",
            "src/compiler_rust/target/bootstrap",
            "../target/debug",
            "../target/debug/deps",
            "../target/release",
            "../target/release/deps",
            "../target/bootstrap/deps",
            "../target/bootstrap",
            "../../target/debug",
            "../../target/debug/deps",
            "../../target/release",
            "../../target/release/deps",
            "../../target/bootstrap/deps",
            "../../target/bootstrap",
        ];

        for path in cargo_target_paths {
            let p = PathBuf::from(path);
            if Self::runtime_lib_exists(&p) {
                return p.canonicalize().ok();
            }
        }

        if let Ok(manifest_dir) = std::env::var("CARGO_MANIFEST_DIR") {
            let workspace_root = PathBuf::from(&manifest_dir).ancestors().nth(1).map(|p| p.to_path_buf());

            if let Some(root) = workspace_root {
                for profile in ["release", "debug", "bootstrap"] {
                    let lib_path = root.join("target").join(profile);
                    let deps_path = lib_path.join("deps");
                    if Self::runtime_lib_exists(&deps_path) {
                        return Some(deps_path);
                    }
                    if Self::runtime_lib_exists(&lib_path) {
                        return Some(lib_path);
                    }
                }
            }
        }

        None
    }

    fn compiler_lib_exists(dir: &Path) -> bool {
        dir.join("libsimple_compiler.a").exists() || dir.join("simple_compiler.lib").exists()
    }

    pub fn find_compiler_library_path() -> Option<PathBuf> {
        if let Ok(path) = std::env::var("SIMPLE_COMPILER_PATH") {
            let p = PathBuf::from(&path);
            if p.exists() {
                return Some(p);
            }
        }

        if let Ok(exe_path) = std::env::current_exe() {
            if let Some(exe_dir) = exe_path.parent() {
                let lib_dir = exe_dir.join("../lib");
                if Self::compiler_lib_exists(&lib_dir) {
                    return lib_dir.canonicalize().ok();
                }
                if Self::compiler_lib_exists(exe_dir) {
                    return Some(exe_dir.to_path_buf());
                }
            }
        }

        if let Some(path) = Self::repo_release_artifact_path_from_exe(Self::compiler_lib_exists) {
            return Some(path);
        }

        let cargo_target_paths = [
            "target/release",
            "target/debug",
            "../target/release",
            "../target/debug",
            "../../target/release",
            "../../target/debug",
        ];

        for path in cargo_target_paths {
            let p = PathBuf::from(path);
            if Self::compiler_lib_exists(&p) {
                return p.canonicalize().ok();
            }
        }

        if let Ok(manifest_dir) = std::env::var("CARGO_MANIFEST_DIR") {
            let workspace_root = PathBuf::from(&manifest_dir).ancestors().nth(1).map(|p| p.to_path_buf());

            if let Some(root) = workspace_root {
                for profile in ["release", "debug"] {
                    let lib_path = root.join("target").join(profile);
                    if Self::compiler_lib_exists(&lib_path) {
                        return Some(lib_path);
                    }
                }
            }
        }

        None
    }

    pub fn new() -> Self {
        Self::default()
    }

    pub fn for_native_executable() -> Self {
        let opt_level = NativeOptimizationLevel::default_for_native_executable();
        Self::default()
            .opt_level(opt_level)
            .backend(default_native_codegen_backend())
            .layout_optimize(opt_level.enables_layout_optimize())
    }

    pub fn output(mut self, path: impl Into<PathBuf>) -> Self {
        self.output = path.into();
        self
    }

    pub fn opt_level(mut self, level: NativeOptimizationLevel) -> Self {
        self.opt_level = level;
        self
    }

    pub fn backend(mut self, backend: NativeCodegenBackend) -> Self {
        self.backend = Some(backend);
        self
    }

    pub fn cpu(mut self, cpu: TargetCpu) -> Self {
        self.cpu_explicit = cpu != TargetCpu::Default;
        self.cpu = if self.cpu_explicit {
            cpu
        } else {
            TargetCpu::portable_artifact_default_for_arch(self.target.arch)
        };
        self
    }

    pub fn target(mut self, target: Target) -> Self {
        let old_target = self.target;
        let old_default_libraries = Self::default_libraries_for_target(&old_target);
        let old_default_library_paths = Self::default_library_paths_for_target(&old_target);
        let custom_libraries = self
            .libraries
            .into_iter()
            .filter(|library| !old_default_libraries.contains(library))
            .collect::<Vec<_>>();
        let custom_library_paths = self
            .library_paths
            .into_iter()
            .filter(|path| !old_default_library_paths.contains(path))
            .collect::<Vec<_>>();
        // Explicit selection remains an override even when equal to the old default.
        let cpu_was_builtin_default = !self.cpu_explicit
            && self.cpu == TargetCpu::portable_artifact_default_for_arch(old_target.arch);

        self.target = target;
        self.libraries = Self::default_libraries_for_target(&target);
        Self::extend_unique(&mut self.libraries, custom_libraries);
        self.library_paths = Self::default_library_paths_for_target(&target);
        Self::extend_unique(&mut self.library_paths, custom_library_paths);
        if cpu_was_builtin_default {
            self.cpu = TargetCpu::portable_artifact_default_for_arch(target.arch);
        }
        self
    }

    impl_layout_methods!(direct);
    impl_bool_flag_methods!(direct);
    impl_linker_builder_methods!(direct);
    impl_linker_method!(direct);
}

#[cfg(test)]
mod tests {
    #[test]
    #[cfg(all(windows, target_env = "gnu"))]
    #[ignore = "requires SIMPLE_HOST_RUNTIME_TEST_CWD with real target/bootstrap/deps runtime; run serially"]
    fn explicit_windows_host_abi_discovers_published_runtime() {
        use simple_common::target::{LinkerFlavor, Target, TargetArch};
        assert!(std::env::var_os("SIMPLE_RUNTIME_PATH").is_none());
        let fixture = std::path::PathBuf::from(std::env::var_os("SIMPLE_HOST_RUNTIME_TEST_CWD").unwrap());
        let expected = fixture.join("target/bootstrap/deps").canonicalize().unwrap();
        assert!(expected.join("libsimple_runtime.a").is_file());
        let original = std::env::current_dir().unwrap();
        std::env::set_current_dir(&fixture).unwrap();
        let host = Target::host();
        let explicit = Target { linker_flavor_hint: Some(LinkerFlavor::Gnu), ..host };
        let implicit_path = NativeBinaryOptions::find_runtime_library_path_for_target(&host);
        let explicit_path = NativeBinaryOptions::find_runtime_library_path_for_target(&explicit);
        let incompatible = NativeBinaryOptions::find_runtime_library_path_for_target(
            &Target { linker_flavor_hint: Some(LinkerFlavor::Msvc), ..host });
        let cross = NativeBinaryOptions::find_runtime_library_path_for_target(&Target {
            arch: if host.arch == TargetArch::X86_64 { TargetArch::Aarch64 } else { TargetArch::X86_64 }, ..explicit });
        std::env::set_current_dir(original).unwrap();
        assert_eq!(implicit_path, Some(expected.clone()));
        assert_eq!(explicit_path, Some(expected));
        assert!(incompatible.is_none());
        assert!(cross.is_none());
    }
    use super::NativeBinaryOptions;
    use std::fs;
    use std::path::PathBuf;

    fn unique_test_root(name: &str) -> PathBuf {
        std::env::temp_dir().join(format!("simple-native-binary-options-{}-{}", name, std::process::id()))
    }

    #[test]
    fn release_shim_prefers_repo_release_runtime_artifacts() {
        let root = unique_test_root("runtime");
        let exe_dir = root.join("bin/release/x86_64-unknown-linux-gnu");
        let release_dir = root.join("src/compiler_rust/target/release");
        fs::create_dir_all(&exe_dir).unwrap();
        fs::create_dir_all(&release_dir).unwrap();
        fs::write(release_dir.join("libsimple_runtime.a"), b"").unwrap();
        fs::write(release_dir.join("libsimple_native_all.a"), b"").unwrap();

        let found =
            NativeBinaryOptions::repo_release_artifact_path_from_dir(&exe_dir, NativeBinaryOptions::runtime_lib_exists)
                .unwrap();

        assert_eq!(found, release_dir.canonicalize().unwrap());
        fs::remove_dir_all(root).ok();
    }

    #[test]
    fn release_shim_prefers_repo_release_compiler_artifacts() {
        let root = unique_test_root("compiler");
        let exe_dir = root.join("bin/release/x86_64-unknown-linux-gnu");
        let release_dir = root.join("src/compiler_rust/target/release");
        fs::create_dir_all(&exe_dir).unwrap();
        fs::create_dir_all(&release_dir).unwrap();
        fs::write(release_dir.join("libsimple_compiler.a"), b"").unwrap();

        let found = NativeBinaryOptions::repo_release_artifact_path_from_dir(
            &exe_dir,
            NativeBinaryOptions::compiler_lib_exists,
        )
        .unwrap();

        assert_eq!(found, release_dir.canonicalize().unwrap());
        fs::remove_dir_all(root).ok();
    }

    #[test]
    fn non_release_shim_does_not_use_repo_release_artifacts() {
        let root = unique_test_root("non-shim");
        let exe_dir = root.join("build/release/x86_64-unknown-linux-gnu");
        let release_dir = root.join("src/compiler_rust/target/release");
        fs::create_dir_all(&exe_dir).unwrap();
        fs::create_dir_all(&release_dir).unwrap();
        fs::write(release_dir.join("libsimple_runtime.a"), b"").unwrap();
        fs::write(release_dir.join("libsimple_native_all.a"), b"").unwrap();

        let found =
            NativeBinaryOptions::repo_release_artifact_path_from_dir(&exe_dir, NativeBinaryOptions::runtime_lib_exists);

        assert!(found.is_none());
        fs::remove_dir_all(root).ok();
    }
}
