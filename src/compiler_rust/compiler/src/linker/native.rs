//! Native linker abstraction with mold/lld/ld support.
//!
//! This module provides a high-level interface for native linking,
//! with automatic detection of the best available linker.
//!
//! # Linker Selection Priority
//!
//! 1. **Mold** (Linux/FreeBSD): Fastest linker, 4x faster than lld
//! 2. **LLD**: LLVM's linker, cross-platform, fast
//! 3. **GNU ld**: Fallback, always available on Unix systems
//!
//! # Environment Variables
//!
//! - `SIMPLE_LINKER`: Override linker selection (mold, lld, ld)
//! - `SIMPLE_LINKER_THREADS`: Number of threads for parallel linking
//! - `SIMPLE_LINKER_DEBUG`: Enable verbose linker output

use std::path::{Path, PathBuf};
use std::process::Command;

use simple_common::target::{LinkerFlavor, Target, TargetArch, TargetOS};

use super::error::{LinkerError, LinkerResult};

/// Native linker variant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativeLinker {
    /// Mold: Modern, fast linker (Linux/FreeBSD)
    /// See: https://github.com/rui314/mold
    Mold,
    /// LLD: LLVM's linker (cross-platform)
    Lld,
    /// GNU ld: Traditional linker (fallback)
    Ld,
    /// MSVC link.exe: Microsoft Visual C++ linker (Windows)
    Msvc,
}

impl NativeLinker {
    /// Detect the best available linker on the system.
    ///
    /// Checks for linkers in order of preference:
    /// 1. Mold (Linux/FreeBSD)
    /// 2. LLD
    /// 3. GNU ld
    ///
    /// Returns `None` if no linker is found.
    pub fn detect() -> Option<Self> {
        // Check environment variable first
        if let Ok(linker) = std::env::var("SIMPLE_LINKER") {
            return Self::from_name(&linker);
        }

        // Mold is available on Linux and FreeBSD
        #[cfg(any(target_os = "linux", target_os = "freebsd"))]
        if Self::is_available(Self::Mold) {
            return Some(Self::Mold);
        }

        // Try LLD next (cross-platform)
        if Self::is_available(Self::Lld) {
            return Some(Self::Lld);
        }

        // Fall back to GNU ld
        #[cfg(unix)]
        if Self::is_available(Self::Ld) {
            return Some(Self::Ld);
        }

        // On Windows, check for lld-link (MSVC-compatible LLD variant), then MSVC link.exe
        #[cfg(target_os = "windows")]
        {
            if Command::new("lld-link")
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
            {
                return Some(Self::Lld);
            }
            if Self::is_available(Self::Msvc) {
                return Some(Self::Msvc);
            }
        }

        None
    }

    /// Detect the best linker for a specific target.
    ///
    /// Uses the target's linker flavor to choose the appropriate linker:
    /// - GNU targets: mold > lld > ld
    /// - MSVC targets: lld-link > link.exe
    /// - WASM targets: wasm-ld
    pub fn detect_for_target(target: &Target) -> Option<Self> {
        // Check environment variable first
        if let Ok(linker) = std::env::var("SIMPLE_LINKER") {
            return Self::from_name(&linker);
        }

        // Mach-O must use the Apple linker frontend.  `ld.lld` is the ELF
        // frontend even on macOS, so selecting it for an Apple target rejects
        // Mach-O objects as "unknown file type" and cannot resolve -lSystem.
        // Do not silently fall through to an incompatible linker when Apple ld
        // is unavailable; an explicit SIMPLE_LINKER override remains possible.
        if target.os == TargetOS::MacOS {
            return Self::is_available(Self::Ld).then_some(Self::Ld);
        }

        match target.linker_flavor() {
            LinkerFlavor::Msvc => {
                // Prefer lld-link over link.exe
                if Command::new("lld-link")
                    .arg("--version")
                    .output()
                    .map(|o| o.status.success())
                    .unwrap_or(false)
                {
                    return Some(Self::Lld);
                }
                if Self::is_available(Self::Msvc) {
                    return Some(Self::Msvc);
                }
                None
            }
            LinkerFlavor::Gnu => {
                // Standard detection order: mold > lld > ld
                if matches!(target.os, TargetOS::Linux | TargetOS::FreeBSD) && Self::is_available(Self::Mold) {
                    return Some(Self::Mold);
                }
                if Self::is_available(Self::Lld) {
                    return Some(Self::Lld);
                }
                if Self::is_available(Self::Ld) {
                    return Some(Self::Ld);
                }
                None
            }
            LinkerFlavor::WasmLd => {
                // WASM targets use lld's wasm-ld
                if Self::is_available(Self::Lld) {
                    Some(Self::Lld)
                } else {
                    None
                }
            }
        }
    }

    /// Parse linker name from string.
    pub fn from_name(name: &str) -> Option<Self> {
        match name.to_lowercase().as_str() {
            "mold" => Some(Self::Mold),
            "lld" | "ld.lld" | "lld-link" => Some(Self::Lld),
            "ld" | "gnu" | "bfd" => Some(Self::Ld),
            "msvc" | "link" | "link.exe" => Some(Self::Msvc),
            _ => None,
        }
    }

    /// Get the linker command name.
    pub fn command(&self) -> &'static str {
        match self {
            Self::Mold => "mold",
            Self::Lld => {
                // On Windows targets, LLD uses the lld-link frontend
                #[cfg(target_os = "windows")]
                {
                    "lld-link"
                }
                #[cfg(not(target_os = "windows"))]
                {
                    "ld.lld"
                }
            }
            Self::Ld => "ld",
            Self::Msvc => "link.exe",
        }
    }

    /// Get the linker command name for a specific target.
    pub fn command_for_target(&self, target: &Target) -> &'static str {
        match self {
            Self::Lld => match target.linker_flavor() {
                LinkerFlavor::Msvc => "lld-link",
                LinkerFlavor::WasmLd => "wasm-ld",
                // Windows does not append .exe to an executable name that already has a suffix.
                LinkerFlavor::Gnu if cfg!(windows) => "ld.lld.exe",
                LinkerFlavor::Gnu => "ld.lld",
            },
            _ => self.command(),
        }
    }

    /// Get a human-readable name for the linker.
    pub fn name(&self) -> &'static str {
        match self {
            Self::Mold => "mold",
            Self::Lld => "lld",
            Self::Ld => "GNU ld",
            Self::Msvc => "MSVC link.exe",
        }
    }

    /// Check if this linker is available on the system.
    pub fn is_available(linker: Self) -> bool {
        match linker {
            // MSVC link.exe uses /NOLOGO, not --version
            Self::Msvc => Command::new(linker.command())
                .arg("/NOLOGO")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false),
            // Apple's ld doesn't support --version (exits 1). Use -v instead.
            #[cfg(target_os = "macos")]
            Self::Ld => Command::new(linker.command())
                .arg("-v")
                .output()
                .map(|o| o.status.success() || !o.stderr.is_empty())
                .unwrap_or(false),
            _ => Command::new(linker.command())
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false),
        }
    }

    /// Get the version of this linker, if available.
    pub fn version(&self) -> Option<String> {
        let (cmd, arg) = match self {
            Self::Msvc => (self.command(), "/NOLOGO"),
            // Apple's ld prints version info to stderr with -v
            #[cfg(target_os = "macos")]
            Self::Ld => (self.command(), "-v"),
            _ => (self.command(), "--version"),
        };
        Command::new(cmd).arg(arg).output().ok().and_then(|o| {
            if o.status.success() {
                String::from_utf8(o.stdout).ok().map(|s| {
                    // Extract first line as version
                    s.lines().next().unwrap_or("").to_string()
                })
            } else {
                // Apple ld may exit non-zero with -v but still print version to stderr
                #[cfg(target_os = "macos")]
                if matches!(self, Self::Ld) {
                    return String::from_utf8(o.stderr)
                        .ok()
                        .and_then(|s| s.lines().next().map(|l| l.to_string()));
                }
                None
            }
        })
    }

    /// Check if this linker supports the given target triple.
    pub fn supports_target(&self, _target: &str) -> bool {
        // For now, assume all linkers support the host target
        // In the future, we can add target-specific checks
        true
    }

    /// Link object files into an executable or shared library.
    ///
    /// # Arguments
    ///
    /// * `objects` - List of object files to link
    /// * `output` - Output file path
    /// * `options` - Additional linker options
    ///
    /// # Returns
    ///
    /// Returns `Ok(())` on success, or a `LinkerError` on failure.
    pub fn link(&self, objects: &[PathBuf], output: &Path, options: &LinkOptions) -> LinkerResult<()> {
        self.link_with_target(objects, output, options, None)
    }

    /// Link using the target's frontend and option dialect, independently of the host.
    pub fn link_for_target(
        &self,
        objects: &[PathBuf],
        output: &Path,
        options: &LinkOptions,
        target: &Target,
    ) -> LinkerResult<()> {
        self.link_with_target(objects, output, options, Some(target))
    }

    fn link_with_target(
        &self,
        objects: &[PathBuf],
        output: &Path,
        options: &LinkOptions,
        target: Option<&Target>,
    ) -> LinkerResult<()> {
        // Verify all input files exist
        for obj in objects {
            if !obj.exists() {
                return Err(LinkerError::ObjectNotFound(obj.clone()));
            }
        }

        let program = target.map_or_else(|| self.command(), |target| self.command_for_target(target));
        if matches!(self, Self::Msvc)
            || (matches!(self, Self::Lld) && target.is_some_and(|target| target.linker_flavor() == LinkerFlavor::Msvc))
        {
            return self.link_msvc(objects, output, options, program);
        }

        let gnu_pe =
            target.is_some_and(|target| target.os == TargetOS::Windows && target.linker_flavor() == LinkerFlavor::Gnu);
        if gnu_pe
            && options
                .extra_flags
                .iter()
                .any(|flag| flag.starts_with("--unresolved-symbols="))
        {
            return Err(LinkerError::InvalidConfig(
                "GNU PE does not support --unresolved-symbols; unresolved-symbol probing cannot be silently accepted"
                    .into(),
            ));
        }
        // Hosted GNU Windows executables need the selected C driver's sysroot
        // and CRT startup graph. Raw ld cannot discover these from import names.
        // Explicit-entry links retain their existing low-level path. Shared
        // links (DLLs) also go through the driver: raw ld.lld has no sysroot, so
        // the mingw system import libraries (-lkernel32, ...) were never found.
        if gnu_pe && options.entry_point.is_none() && matches!(self, Self::Lld | Self::Ld) {
            return self.link_gnu_pe_hosted(objects, output, options, target.unwrap());
        }
        let mut cmd = Command::new(program);
        if gnu_pe && matches!(self, Self::Lld | Self::Ld) {
            let emulation = match target.unwrap().arch {
                TargetArch::X86_64 => "i386pep",
                TargetArch::X86 => "i386pe",
                TargetArch::Aarch64 => "arm64pe",
                TargetArch::Arm => "thumb2pe",
                _ => return Err(LinkerError::UnsupportedTarget("GNU PE architecture".into())),
            };
            cmd.arg("-m").arg(emulation);
        }

        // Add output file
        cmd.arg("-o").arg(output);

        // macOS Apple ld requires several flags when invoked directly
        // (syslibroot, arch, platform_version) that clang normally provides.
        #[cfg(target_os = "macos")]
        if matches!(self, Self::Ld) {
            let mut sdk_version = String::from("15.0");
            if let Ok(output_sdk) = Command::new("xcrun").args(["--show-sdk-path"]).output() {
                if output_sdk.status.success() {
                    let sdk = String::from_utf8_lossy(&output_sdk.stdout).trim().to_string();
                    cmd.arg("-syslibroot").arg(&sdk);
                }
            }
            if let Ok(output_ver) = Command::new("xcrun").args(["--show-sdk-version"]).output() {
                if output_ver.status.success() {
                    sdk_version = String::from_utf8_lossy(&output_ver.stdout).trim().to_string();
                }
            }
            // Apple ld requires explicit -arch
            #[cfg(target_arch = "aarch64")]
            cmd.arg("-arch").arg("arm64");
            #[cfg(target_arch = "x86_64")]
            cmd.arg("-arch").arg("x86_64");
            // Apple ld requires -platform_version: platform min_version sdk_version
            let min_version = match std::env::var("MACOSX_DEPLOYMENT_TARGET") {
                Ok(value) => resolve_macos_deployment_target(Some(&value))?,
                Err(std::env::VarError::NotPresent) => resolve_macos_deployment_target(None)?,
                Err(std::env::VarError::NotUnicode(value)) => {
                    return Err(LinkerError::InvalidConfig(format!(
                        "invalid MACOSX_DEPLOYMENT_TARGET: {value:?}"
                    )));
                }
            };
            let sdk_version = clamp_macos_sdk_version(&sdk_version, &min_version);
            cmd.arg("-platform_version")
                .arg("macos")
                .arg(&min_version)
                .arg(&sdk_version);
        }

        // Add linker-specific flags
        if gnu_pe {
            self.add_gnu_pe_flags(&mut cmd, options);
        } else {
            self.add_common_flags(&mut cmd, options);
            self.add_elf_minimal_strip_flags(&mut cmd, options, target);
        }

        // Add object files
        for obj in objects {
            cmd.arg(obj);
        }

        // SIMPLE_LINK_OBJECTS: extra object/archive files to link (colon-separated)
        if let Some(extra) = std::env::var_os("SIMPLE_LINK_OBJECTS") {
            if options.require_explicit_objects && !extra.is_empty() {
                return Err(LinkerError::LinkFailed(
                    "SIMPLE_LINK_OBJECTS conflicts with verified core-C capsule binding".into(),
                ));
            }
            let extra = extra.into_string().unwrap_or_default();
            for path in extra.split(':') {
                let p = path.trim();
                if !p.is_empty() {
                    cmd.arg(p);
                }
            }
        }

        // Add library search paths (before libraries so -L paths are available for -l)
        for path in &options.library_paths {
            cmd.arg("-L").arg(path);
        }

        // Add libraries, forcing simple_runtime to link statically. GNU-style
        // linkers resolve archives left-to-right, so Simple static runtime
        // archives must appear before libc/pthread/dl/m. Otherwise symbols
        // introduced by the Rust runtime archive, such as `__tls_get_addr`, can
        // fail with "DSO missing from command line" on minimal container
        // toolchains.
        // The runtime dir may contain both libsimple_runtime.a and .so;
        // the .so has weak __libc_start_main stubs that break the binary.
        let has_static_runtime_lib = options.libraries.iter().any(|l| l.starts_with("simple_"));
        let elf_as_needed = !gnu_pe
            && (target.is_some_and(|t| matches!(t.os, TargetOS::Linux | TargetOS::FreeBSD))
                || (target.is_none() && cfg!(any(target_os = "linux", target_os = "freebsd"))));
        let mut in_as_needed_group = false;
        for lib in ordered_libraries_for_static_runtime(&options.libraries) {
            if lib.starts_with("simple_") {
                if in_as_needed_group {
                    cmd.arg("--no-as-needed");
                    in_as_needed_group = false;
                }
                // Force static linking for Simple runtime libraries
                if !matches!(self, Self::Ld) || !cfg!(target_os = "macos") {
                    cmd.arg("-Bstatic");
                }
                cmd.arg(format!("-l{}", lib));
                if !matches!(self, Self::Ld) || !cfg!(target_os = "macos") {
                    cmd.arg("-Bdynamic");
                }
            } else {
                if elf_as_needed && !in_as_needed_group {
                    cmd.arg("--as-needed");
                    in_as_needed_group = true;
                }
                cmd.arg(format!("-l{}", lib));
            }
        }
        if in_as_needed_group {
            cmd.arg("--no-as-needed");
        }

        // Add rpath for runtime library loading — skip paths that only
        // contain Simple runtime libraries (they are statically linked).
        #[cfg(target_os = "macos")]
        for path in &options.library_paths {
            if !gnu_pe
                && !Self::is_system_library_path(path)
                && (!has_static_runtime_lib || !Self::is_simple_runtime_only_path(path))
            {
                cmd.arg("-rpath").arg(path);
            }
        }
        #[cfg(any(target_os = "linux", target_os = "freebsd"))]
        for path in &options.library_paths {
            if !gnu_pe
                && !Self::is_system_library_path(path)
                && (!has_static_runtime_lib || !Self::is_simple_runtime_only_path(path))
            {
                cmd.arg(format!("--rpath={}", path.display()));
            }
        }

        // Add extra flags
        for flag in &options.extra_flags {
            cmd.arg(flag);
        }

        if options.preserve_function_addresses && matches!(self, Self::Mold | Self::Lld) {
            cmd.arg("--icf=none");
        }

        // Entry point
        if let Some(entry) = &options.entry_point {
            cmd.arg("-e").arg(entry);
        }

        // Debug: emit full command when SIMPLE_LINKER_DEBUG is set
        if std::env::var("SIMPLE_LINKER_DEBUG").is_ok() || options.verbose {
            eprintln!("Link command: {:?}", cmd);
        }

        // Execute linker
        let output_result = cmd.output()?;

        if output_result.status.success() {
            Ok(())
        } else {
            let stderr = String::from_utf8_lossy(&output_result.stderr).to_string();
            let exit_code = output_result.status.code().unwrap_or(-1);
            self.classify_link_error(exit_code, &stderr)
        }
    }

    /// Check if a library path contains only Simple runtime libraries
    /// (and therefore doesn't need an rpath entry when statically linked).
    fn is_simple_runtime_only_path(path: &Path) -> bool {
        // If the path contains "compiler_rust/target" or "target/release" etc.
        // and has libsimple_runtime.a, it's a Simple-only runtime path.
        let path_str = path.to_string_lossy();
        (path_str.contains("compiler_rust/target") || path_str.contains("target/bootstrap"))
            && path.join("libsimple_runtime.a").exists()
    }

    fn is_system_library_path(path: &Path) -> bool {
        let Ok(path) = path.canonicalize() else {
            return false;
        };
        ["/lib", "/lib64", "/usr/lib", "/usr/lib64"]
            .iter()
            .any(|prefix| path.starts_with(prefix))
    }

    fn link_gnu_pe_hosted(
        &self,
        objects: &[PathBuf],
        output: &Path,
        options: &LinkOptions,
        target: &Target,
    ) -> LinkerResult<()> {
        // This owner is reached only after GNU PE dispatch. Pin that selected
        // ABI before asking the const triple mapper: an implicit host target
        // has no hint, whose Windows triple otherwise defaults to MSVC.
        let target = Target { linker_flavor_hint: Some(LinkerFlavor::Gnu), ..*target };
        let cc = simple_common::platform::cc_detect::detect_c_compiler_for_target(&target);
        let mut cmd = Command::new(cc);
        cmd.arg(format!("--target={}", target.triple_str()))
            .arg(if matches!(self, Self::Lld) { "-fuse-ld=lld" } else { "-fuse-ld=bfd" })
            .arg("-o").arg(output)
            .args(objects);
        if options.shared {
            // A DLL plus an import library next to it, so consumers can link
            // `-l<name>` without naming the DLL (no ELF soname/rpath analogue).
            cmd.arg("-shared");
            cmd.arg(format!("-Wl,--out-implib,{}", gnu_pe_import_library_path(output).display()));
        }
        if let Some(extra) = std::env::var_os("SIMPLE_LINK_OBJECTS") {
            cmd.args(std::env::split_paths(&extra));
        }
        for path in &options.library_paths {
            cmd.arg("-L").arg(path);
        }
        for lib in ordered_libraries_for_static_runtime(&options.libraries) {
            if lib.starts_with("simple_") { cmd.args(["-Xlinker", "-Bstatic"]); }
            cmd.arg(format!("-l{lib}"));
            if lib.starts_with("simple_") { cmd.args(["-Xlinker", "-Bdynamic"]); }
        }
        let mut flags = Command::new("unused");
        self.add_gnu_pe_flags(&mut flags, options);
        for flag in flags.get_args().chain(options.extra_flags.iter().map(std::ffi::OsStr::new)) {
            cmd.arg("-Xlinker").arg(flag);
        }
        if std::env::var("SIMPLE_LINKER_DEBUG").is_ok() || options.verbose {
            eprintln!("Link command: {:?}", cmd);
        }
        let result = cmd.output()?;
        if result.status.success() {
            Ok(())
        } else {
            self.classify_link_error(result.status.code().unwrap_or(-1), &String::from_utf8_lossy(&result.stderr))
        }
    }

    /// MSVC-specific link invocation using /OUT:, /LIBPATH:, etc.
    fn link_msvc(&self, objects: &[PathBuf], output: &Path, options: &LinkOptions, program: &str) -> LinkerResult<()> {
        let mut cmd = Command::new(program);

        // MSVC uses /OUT: for output
        cmd.arg(format!("/OUT:{}", output.display()));

        // Add MSVC-specific flags
        Self::Msvc.add_common_flags(&mut cmd, options);

        // Add object files
        for obj in objects {
            cmd.arg(obj);
        }

        // Add libraries (MSVC uses name.lib, no -l prefix)
        for lib in &options.libraries {
            cmd.arg(format!("{}.lib", lib));
        }

        // Add library search paths (MSVC uses /LIBPATH:)
        for path in &options.library_paths {
            cmd.arg(format!("/LIBPATH:{}", path.display()));
        }

        // No rpath on Windows (PE uses PATH for DLL resolution)

        // Add extra flags
        for flag in &options.extra_flags {
            cmd.arg(flag);
        }

        // Entry point (MSVC uses /ENTRY:)
        if let Some(entry) = &options.entry_point {
            cmd.arg(format!("/ENTRY:{}", entry));
        }

        // Debug: emit full command when SIMPLE_LINKER_DEBUG is set
        if std::env::var("SIMPLE_LINKER_DEBUG").is_ok() || options.verbose {
            eprintln!("Link command: {:?}", cmd);
        }

        // Execute linker
        let output_result = cmd.output()?;

        if output_result.status.success() {
            Ok(())
        } else {
            let stderr = String::from_utf8_lossy(&output_result.stderr).to_string();
            let exit_code = output_result.status.code().unwrap_or(-1);
            self.classify_link_error(exit_code, &stderr)
        }
    }

    /// Classify linker error output into specific error variants.
    fn classify_link_error(&self, exit_code: i32, stderr: &str) -> LinkerResult<()> {
        // Check for undefined symbol patterns (GNU/LLD and MSVC)
        if stderr.contains("undefined reference")
            || stderr.contains("undefined symbol")
            || stderr.contains("unresolved external symbol")
        {
            if let Some(sym) = Self::extract_undefined_symbol(stderr) {
                return Err(LinkerError::UndefinedSymbol(sym));
            }
        }

        // Check for multiple definition patterns (GNU/LLD and MSVC)
        if stderr.contains("multiple definition") || stderr.contains("already defined in") {
            if let Some(sym) = Self::extract_multiple_definition(stderr) {
                return Err(LinkerError::MultipleDefinition(sym));
            }
        }

        Err(LinkerError::LinkerFailed {
            exit_code,
            message: format!("{} failed", self.name()),
            stderr: stderr.to_string(),
        })
    }

    fn add_elf_minimal_strip_flags(&self, cmd: &mut Command, options: &LinkOptions, target: Option<&Target>) {
        let elf_target = target.map_or(cfg!(any(target_os = "linux", target_os = "freebsd")), |t| {
            matches!(t.os, TargetOS::Linux | TargetOS::FreeBSD)
        });
        if options.strip
            && elf_target
            && !options.extra_flags.iter().any(|f| f.contains("build-id"))
        {
            match self {
                Self::Mold | Self::Lld | Self::Ld => {
                    cmd.arg("--build-id=none");
                }
                Self::Msvc => {}
            }
        }
    }

    /// GNU PE uses dynamic-base ASLR, not the ELF -pie option.
    fn add_gnu_pe_flags(&self, cmd: &mut Command, options: &LinkOptions) {
        if matches!(self, Self::Lld) {
            if let Some(threads) = options
                .threads
                .or_else(|| std::env::var("SIMPLE_LINKER_THREADS").ok()?.parse().ok())
            {
                cmd.arg(format!("--threads={threads}"));
            }
            cmd.arg("--icf=all");
        }
        if let Some(path) = options.map_file.as_ref().filter(|_| options.generate_map) {
            cmd.arg(format!("--Map={}", path.display()));
        }
        if options.strip {
            cmd.arg("--strip-all");
        }
        if options.shared {
            cmd.arg("--shared");
        }
        if options.pie {
            cmd.arg("--dynamicbase");
        }
        cmd.arg("--gc-sections");
        if options.verbose || std::env::var("SIMPLE_LINKER_DEBUG").is_ok() {
            cmd.arg("-v");
        }
    }

    /// Add common flags based on linker type and options.
    fn add_common_flags(&self, cmd: &mut Command, options: &LinkOptions) {
        // Thread count for parallel linking
        let threads = options
            .threads
            .or_else(|| std::env::var("SIMPLE_LINKER_THREADS").ok()?.parse().ok());

        match self {
            Self::Mold => {
                if let Some(t) = threads {
                    cmd.arg(format!("--threads={}", t));
                }
                if options.generate_map {
                    if let Some(ref path) = options.map_file {
                        cmd.arg("-Map").arg(path);
                    }
                }
                if options.strip {
                    cmd.arg("-s");
                }
                if options.shared {
                    cmd.arg("-shared");
                }
                if options.pie {
                    cmd.arg("-pie");
                }
                cmd.arg("--gc-sections");
                // Fold byte-identical functions (safe for non-fn-pointer-compared code)
                cmd.arg("--icf=all");
            }
            Self::Lld => {
                if let Some(t) = threads {
                    cmd.arg(format!("--threads={}", t));
                }
                if options.generate_map {
                    if let Some(ref path) = options.map_file {
                        cmd.arg(format!("-Map={}", path.display()));
                    }
                }
                if options.strip {
                    cmd.arg("--strip-all");
                }
                if options.shared {
                    cmd.arg("-shared");
                }
                if options.pie {
                    cmd.arg("-pie");
                }
                cmd.arg("--gc-sections");
                // Fold byte-identical functions (safe for non-fn-pointer-compared code)
                cmd.arg("--icf=all");
            }
            Self::Ld => {
                #[cfg(target_os = "macos")]
                {
                    // Apple ld: PIE is default (skip -pie), no -Map=, use -S for debug strip
                    if options.strip {
                        cmd.arg("-S"); // Strip debug symbols (Apple ld)
                    }
                    if options.shared {
                        cmd.arg("-dylib"); // Apple ld uses -dylib, not -shared
                        // Simple SFFI plugins are loaded into a host that owns
                        // the runtime ABI.  Match ELF shared-object semantics:
                        // leave those host-provided symbols for dyld to bind at
                        // load time instead of requiring a second runtime copy.
                        cmd.arg("-undefined").arg("dynamic_lookup");
                    }
                    // -dead_strip is Apple ld's equivalent of --gc-sections
                    cmd.arg("-dead_strip");
                }
                #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                {
                    if options.generate_map {
                        if let Some(ref path) = options.map_file {
                            cmd.arg(format!("-Map={}", path.display()));
                        }
                    }
                    if options.strip {
                        cmd.arg("-s");
                    }
                    if options.shared {
                        cmd.arg("-shared");
                    }
                    if options.pie {
                        cmd.arg("-pie");
                    }
                    cmd.arg("--gc-sections");
                }
            }
            Self::Msvc => {
                if options.generate_map {
                    if let Some(ref path) = options.map_file {
                        cmd.arg(format!("/MAP:{}", path.display()));
                    }
                }
                if options.strip {
                    cmd.arg("/DEBUG:NONE");
                    // Remove unreferenced functions/data and fold identical COMDATs
                    cmd.arg("/OPT:REF,ICF");
                }
                if options.shared {
                    cmd.arg("/DLL");
                }
                // MSVC doesn't have a PIE flag (ASLR is enabled by default)
            }
            _ => {}
        }

        // Debug output
        if std::env::var("SIMPLE_LINKER_DEBUG").is_ok() || options.verbose {
            match self {
                Self::Msvc => {
                    cmd.arg("/VERBOSE");
                }
                _ => {
                    cmd.arg("-v");
                }
            }
        }
    }

    /// Extract undefined symbol name from linker error message.
    fn extract_undefined_symbol(stderr: &str) -> Option<String> {
        // Common patterns:
        // GNU:  "undefined reference to `symbol'"
        // LLD:  "undefined symbol: symbol"
        // MSVC: "unresolved external symbol _symbol referenced in function _main"
        for line in stderr.lines() {
            if let Some(start) = line.find("undefined reference to `") {
                let rest = &line[start + 24..];
                if let Some(end) = rest.find('\'') {
                    return Some(rest[..end].to_string());
                }
            }
            if let Some(start) = line.find("undefined symbol: ") {
                let mut rest = &line[start + 18..];
                if let Some(stripped) = rest.strip_prefix("__declspec(dllimport) ") {
                    rest = stripped;
                }
                let end = rest.find(|c: char| c.is_whitespace()).unwrap_or(rest.len());
                return Some(rest[..end].to_string());
            }
            if let Some(start) = line.find("unresolved external symbol ") {
                let rest = &line[start + 27..];
                let end = rest
                    .find(" referenced in")
                    .or_else(|| rest.find(|c: char| c.is_whitespace()))
                    .unwrap_or(rest.len());
                return Some(rest[..end].to_string());
            }
        }
        None
    }

    /// Extract multiply-defined symbol name from linker error message.
    fn extract_multiple_definition(stderr: &str) -> Option<String> {
        // Common patterns:
        // GNU:  "multiple definition of `symbol'"
        // LLD:  "duplicate symbol: symbol"
        // MSVC: "symbol already defined in file.obj"
        for line in stderr.lines() {
            if let Some(start) = line.find("multiple definition of `") {
                let rest = &line[start + 24..];
                if let Some(end) = rest.find('\'') {
                    return Some(rest[..end].to_string());
                }
            }
            if let Some(start) = line.find("duplicate symbol: ") {
                let rest = &line[start + 18..];
                let end = rest.find(|c: char| c.is_whitespace()).unwrap_or(rest.len());
                return Some(rest[..end].to_string());
            }
            // MSVC: "foo.obj : error LNK2005: _symbol already defined in bar.obj"
            if let Some(start) = line.find("already defined in") {
                // Symbol is before "already defined in", after the last space before it
                let prefix = &line[..start].trim_end();
                if let Some(sym_start) = prefix.rfind(' ') {
                    let sym = &prefix[sym_start + 1..];
                    if !sym.is_empty() {
                        return Some(sym.to_string());
                    }
                }
            }
        }
        None
    }
}

fn ordered_libraries_for_static_runtime(libraries: &[String]) -> Vec<&String> {
    libraries
        .iter()
        .filter(|lib| lib.starts_with("simple_"))
        .chain(libraries.iter().filter(|lib| !lib.starts_with("simple_")))
        .collect()
}

impl std::fmt::Display for NativeLinker {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.name())
    }
}

/// Options for native linking.
#[derive(Debug, Clone, Default)]
pub struct LinkOptions {
    /// Reject environment-supplied objects when the caller pins the archive inputs.
    pub require_explicit_objects: bool,
    /// The object uses private function addresses as dispatch authority.
    pub preserve_function_addresses: bool,
    /// Libraries to link against (without -l prefix).
    pub libraries: Vec<String>,
    /// Library search paths.
    pub library_paths: Vec<PathBuf>,
    /// Custom entry point symbol (None = linker default/_start).
    pub entry_point: Option<String>,
    /// Generate a linker map file.
    pub generate_map: bool,
    /// Path for map file (if generate_map is true).
    pub map_file: Option<PathBuf>,
    /// Strip symbols from output.
    pub strip: bool,
    /// Create a shared library instead of executable.
    pub shared: bool,
    /// Create a position-independent executable.
    pub pie: bool,
    /// Number of threads for parallel linking.
    pub threads: Option<usize>,
    /// Verbose output.
    pub verbose: bool,
    /// Additional flags to pass to the linker.
    pub extra_flags: Vec<String>,
}

impl LinkOptions {
    /// Create new link options with defaults.
    pub fn new() -> Self {
        Self::default()
    }

    /// Add a library to link against.
    pub fn library(mut self, name: impl Into<String>) -> Self {
        self.libraries.push(name.into());
        self
    }

    /// Add a library search path.
    pub fn library_path(mut self, path: impl Into<PathBuf>) -> Self {
        self.library_paths.push(path.into());
        self
    }

    /// Enable map file generation.
    pub fn with_map(mut self, path: impl Into<PathBuf>) -> Self {
        self.generate_map = true;
        self.map_file = Some(path.into());
        self
    }

    /// Enable symbol stripping.
    pub fn strip_symbols(mut self) -> Self {
        self.strip = true;
        self
    }

    /// Build as shared library.
    pub fn as_shared(mut self) -> Self {
        self.shared = true;
        self
    }

    /// Build as position-independent executable.
    pub fn as_pie(mut self) -> Self {
        self.pie = true;
        self
    }

    /// Set thread count for parallel linking.
    pub fn with_threads(mut self, threads: usize) -> Self {
        self.threads = Some(threads);
        self
    }

    /// Enable verbose output.
    pub fn verbose(mut self) -> Self {
        self.verbose = true;
        self
    }

    /// Add an extra linker flag.
    pub fn flag(mut self, flag: impl Into<String>) -> Self {
        self.extra_flags.push(flag.into());
        self
    }

    /// Set entry point symbol.
    pub fn entry(mut self, sym: impl Into<String>) -> Self {
        self.entry_point = Some(sym.into());
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gnu_pe_rejects_elf_unresolved_symbol_policy() {
        let temp = tempfile::tempdir().unwrap();
        let object = temp.path().join("input.obj");
        std::fs::write(&object, b"not reached: policy rejected before linker launch").unwrap();
        let target = Target::parse("x86_64-pc-windows-gnu").unwrap();
        let mut options = LinkOptions::new();
        options.extra_flags.push("--unresolved-symbols=ignore-all".into());
        let output = temp.path().join("must-not-exist.exe");
        let result = NativeLinker::Lld.link_for_target(&[object], &output, &options, &target);
        assert!(matches!(result, Err(LinkerError::InvalidConfig(message)) if message.contains("GNU PE")));
        assert!(!output.exists());
    }

    #[test]
    #[cfg(windows)]
    #[ignore = "requires a selected GNU clang driver and ld.lld; executes a real PE"]
    fn test_gnu_pe_hosted_main_discovers_crt_and_imports() {
        let temp = tempfile::tempdir().unwrap();
        let target = Target::parse("x86_64-pc-windows-gnu").unwrap();
        let cc = simple_common::platform::cc_detect::detect_c_compiler_for_target(&target);
        let source = temp.path().join("main.c");
        let object = temp.path().join("main.o");
        std::fs::write(&source, "#include <stdio.h>\nint main(int argc, char **argv) { if (argc != 2 || argv[1][0] != 'x') return 71; puts(\"Hello, World!\"); return 0; }\n").unwrap();
        let compiled = Command::new(cc).arg(format!("--target={}", target.triple_str()))
            .args(["-c", "-o"]).arg(&object).arg(&source).output().unwrap();
        assert!(compiled.status.success(), "{}", String::from_utf8_lossy(&compiled.stderr));
        let mut options = LinkOptions::new();
        options.libraries = ["msvcrt", "kernel32", "ws2_32", "winhttp", "mswsock", "advapi32", "d3d11", "dxgi"]
            .into_iter().map(String::from).collect();
        // No hand-supplied import paths, startup objects, or __main definition.
        let executable = temp.path().join("hello.exe");
        NativeLinker::Lld.link_for_target(&[object], &executable, &options, &target).unwrap();
        let ran = Command::new(executable).arg("x").output().unwrap();
        assert!(ran.status.success(), "{:?}", ran);
        assert_eq!(String::from_utf8(ran.stdout).unwrap().replace("\r\n", "\n"), "Hello, World!\n");
    }

    #[test]
    #[cfg(all(windows, target_env = "gnu"))]
    #[ignore = "requires GNU clang and ld.lld; executes the implicit-host CRT path"]
    fn test_implicit_gnu_host_uses_gnu_driver_target() {
        let temp = tempfile::tempdir().unwrap();
        let explicit = Target { linker_flavor_hint: Some(LinkerFlavor::Gnu), ..Target::host() };
        let source = temp.path().join("main.c");
        let object = temp.path().join("main.o");
        std::fs::write(&source, "#include <stdio.h>\nint main(void) { puts(\"implicit GNU host\"); return 37; }\n").unwrap();
        let cc = simple_common::platform::cc_detect::detect_c_compiler_for_target(&explicit);
        let compiled = Command::new(cc).arg(format!("--target={}", explicit.triple_str()))
            .args(["-c", "-o"]).arg(&object).arg(source).output().unwrap();
        assert!(compiled.status.success(), "{}", String::from_utf8_lossy(&compiled.stderr));
        let host = Target::host();
        assert_eq!(host.linker_flavor_hint, None);
        assert_eq!(host.linker_flavor(), LinkerFlavor::Gnu);
        let executable = temp.path().join("implicit.exe");
        NativeLinker::Lld.link_for_target(&[object], &executable, &LinkOptions::new(), &host).unwrap();
        let ran = Command::new(executable).output().unwrap();
        assert_eq!(ran.status.code(), Some(37));
        assert_eq!(String::from_utf8(ran.stdout).unwrap().replace("\r\n", "\n"), "implicit GNU host\n");
    }

    /// Compile real COFF/ELF objects, then exercise the public builder and native linker.
    #[test]
    #[ignore = "requires clang, ld.lld, and lld-link; run explicitly for linker changes"]
    fn test_explicit_target_links_real_pe_and_elf_artifacts() {
        use crate::linker::builder::LinkerBuilder;
        let temp = tempfile::tempdir().unwrap();
        let source = temp.path().join("entry.c");
        std::fs::write(
            &source,
            r#"
#ifdef _WIN32
__declspec(dllimport) void *GetStdHandle(unsigned long);
__declspec(dllimport) int WriteFile(void *, const void *, unsigned long, unsigned long *, void *);
__declspec(dllimport) void ExitProcess(unsigned int);
void entry(void) {
    unsigned long written = 0;
    const char text[] = "Hello, World!\n";
    if (!WriteFile(GetStdHandle((unsigned long)-11), text, sizeof(text) - 1, &written, 0)) ExitProcess(99);
    ExitProcess(written == sizeof(text) - 1 ? 37 : 98);
}
#else
int entry(void) { return 37; }
#endif
"#,
        )
        .unwrap();
        let clang = std::env::var("SIMPLE_LINKER_TEST_CLANG").unwrap_or_else(|_| "clang".into());
        let import_path = Command::new(&clang)
            .args(["--target=x86_64-w64-windows-gnu", "--print-file-name=libkernel32.a"])
            .output()
            .unwrap();
        assert!(import_path.status.success());
        let kernel32 = PathBuf::from(String::from_utf8(import_path.stdout).unwrap().trim());
        assert!(kernel32.is_file(), "MinGW kernel32 import archive required");
        for (triple, subsystem, magic) in [
            ("x86_64-pc-windows-gnu", "--subsystem=console", b"MZ".as_slice()),
            ("x86_64-pc-windows-msvc", "/SUBSYSTEM:CONSOLE", b"MZ".as_slice()),
            ("x86_64-unknown-linux-gnu", "--build-id=none", b"\x7fELF".as_slice()),
        ] {
            let object = temp.path().join(format!("{triple}.obj"));
            let compiled = Command::new(&clang)
                .arg(format!("--target={triple}"))
                .args(["-c", "-ffreestanding", "-fno-stack-protector"])
                .arg(&source)
                .arg("-o")
                .arg(&object)
                .output()
                .unwrap();
            assert!(
                compiled.status.success(),
                "{triple}: {}",
                String::from_utf8_lossy(&compiled.stderr)
            );
            let output = temp.path().join(format!("{triple}.exe"));
            let map = temp.path().join(format!("{triple}.map"));
            let mut builder = LinkerBuilder::new()
                .target(Target::parse(triple).unwrap())
                .linker(NativeLinker::Lld)
                .object(&object)
                .output(&output)
                .entry("entry")
                .pie()
                .strip()
                .threads(1)
                .map(&map)
                .flag(subsystem);
            if magic == b"MZ" {
                builder = builder.object(&kernel32);
            }
            builder.link().unwrap();
            assert!(std::fs::read(&output).unwrap().starts_with(magic), "{triple}");
            assert!(map.is_file(), "{triple} linker map missing");
            if cfg!(windows) && magic == b"MZ" {
                let executed = Command::new(&output).output().unwrap();
                assert_eq!(executed.status.code(), Some(37), "{triple}");
                assert_eq!(executed.stdout, b"Hello, World!\n", "{triple}");
            }
        }
    }

    #[test]
    fn test_linker_from_name() {
        assert_eq!(NativeLinker::from_name("mold"), Some(NativeLinker::Mold));
        assert_eq!(NativeLinker::from_name("MOLD"), Some(NativeLinker::Mold));
        assert_eq!(NativeLinker::from_name("lld"), Some(NativeLinker::Lld));
        assert_eq!(NativeLinker::from_name("ld.lld"), Some(NativeLinker::Lld));
        assert_eq!(NativeLinker::from_name("lld-link"), Some(NativeLinker::Lld));
        assert_eq!(NativeLinker::from_name("ld"), Some(NativeLinker::Ld));
        assert_eq!(NativeLinker::from_name("gnu"), Some(NativeLinker::Ld));
        assert_eq!(NativeLinker::from_name("msvc"), Some(NativeLinker::Msvc));
        assert_eq!(NativeLinker::from_name("link"), Some(NativeLinker::Msvc));
        assert_eq!(NativeLinker::from_name("link.exe"), Some(NativeLinker::Msvc));
        assert_eq!(NativeLinker::from_name("unknown"), None);
    }

    #[test]
    fn test_linker_command() {
        assert_eq!(NativeLinker::Mold.command(), "mold");
        #[cfg(not(target_os = "windows"))]
        assert_eq!(NativeLinker::Lld.command(), "ld.lld");
        #[cfg(target_os = "windows")]
        assert_eq!(NativeLinker::Lld.command(), "lld-link");
        assert_eq!(NativeLinker::Ld.command(), "ld");
        assert_eq!(NativeLinker::Msvc.command(), "link.exe");
    }

    #[test]
    fn test_linker_command_for_target() {
        use simple_common::target::{TargetArch, TargetOS};

        let linux = Target::new(TargetArch::X86_64, TargetOS::Linux);
        assert_eq!(
            NativeLinker::Lld.command_for_target(&linux),
            if cfg!(windows) { "ld.lld.exe" } else { "ld.lld" }
        );

        // Force MSVC flavor for this test — linker_flavor() auto-detects MSYS2/MinGW
        // at runtime which would return GNU flavor on MSYS2 shells
        let saved = std::env::var("SIMPLE_LINKER_FLAVOR").ok();
        std::env::set_var("SIMPLE_LINKER_FLAVOR", "msvc");
        let windows = Target::new(TargetArch::X86_64, TargetOS::Windows);
        assert_eq!(NativeLinker::Lld.command_for_target(&windows), "lld-link");
        match saved {
            Some(v) => std::env::set_var("SIMPLE_LINKER_FLAVOR", v),
            None => std::env::remove_var("SIMPLE_LINKER_FLAVOR"),
        }
    }

    #[test]
    fn test_linker_name() {
        assert_eq!(NativeLinker::Mold.name(), "mold");
        assert_eq!(NativeLinker::Lld.name(), "lld");
        assert_eq!(NativeLinker::Ld.name(), "GNU ld");
        assert_eq!(NativeLinker::Msvc.name(), "MSVC link.exe");
    }

    #[test]
    fn test_link_options_builder() {
        let opts = LinkOptions::new()
            .library("c")
            .library("m")
            .library_path("/usr/lib")
            .with_map("/tmp/map.txt")
            .strip_symbols()
            .as_pie()
            .with_threads(4)
            .verbose()
            .flag("--gc-sections");

        assert_eq!(opts.libraries, vec!["c", "m"]);
        assert_eq!(opts.library_paths, vec![PathBuf::from("/usr/lib")]);
        assert!(opts.generate_map);
        assert_eq!(opts.map_file, Some(PathBuf::from("/tmp/map.txt")));
        assert!(opts.strip);
        assert!(opts.pie);
        assert_eq!(opts.threads, Some(4));
        assert!(opts.verbose);
        assert_eq!(opts.extra_flags, vec!["--gc-sections"]);
    }

    #[test]
    fn test_static_simple_runtime_precedes_system_libraries() {
        let libs = vec![
            "c".to_string(),
            "pthread".to_string(),
            "dl".to_string(),
            "m".to_string(),
            "gcc_s".to_string(),
            "simple_runtime".to_string(),
        ];

        let ordered = super::ordered_libraries_for_static_runtime(&libs)
            .into_iter()
            .map(|lib| lib.as_str())
            .collect::<Vec<_>>();

        assert_eq!(ordered, vec!["simple_runtime", "c", "pthread", "dl", "m", "gcc_s"]);
    }

    #[test]
    fn test_detect_linker() {
        // This test just verifies detection doesn't panic
        // Actual availability depends on system
        let _linker = NativeLinker::detect();
    }

    #[test]
    fn test_detect_for_target() {
        use simple_common::target::{TargetArch, TargetOS};

        // Should not panic regardless of available linkers
        let linux = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let _linker = NativeLinker::detect_for_target(&linux);

        let windows = Target::new(TargetArch::X86_64, TargetOS::Windows);
        let _linker = NativeLinker::detect_for_target(&windows);

        let macos = Target::new(TargetArch::Aarch64, TargetOS::MacOS);
        let linker = NativeLinker::detect_for_target(&macos);
        if NativeLinker::is_available(NativeLinker::Ld) {
            assert_eq!(linker, Some(NativeLinker::Ld));
        } else {
            assert_eq!(linker, None);
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_shared_plugins_bind_runtime_symbols_from_host() {
        let mut command = Command::new("ld");
        NativeLinker::Ld.add_common_flags(&mut command, &LinkOptions::new().as_shared());
        let args = command
            .get_args()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect::<Vec<_>>();

        assert!(args.windows(2).any(|pair| pair == ["-undefined", "dynamic_lookup"]));
    }

    #[test]
    fn test_extract_undefined_symbol() {
        // GNU ld pattern
        let stderr = "ld: error: undefined reference to `missing_func'\n";
        assert_eq!(
            NativeLinker::extract_undefined_symbol(stderr),
            Some("missing_func".to_string())
        );

        // LLD pattern
        let stderr2 = "error: undefined symbol: other_func\n";
        assert_eq!(
            NativeLinker::extract_undefined_symbol(stderr2),
            Some("other_func".to_string())
        );

        // LLD COFF pattern with dllimport prefix
        let stderr2b = "lld-link: error: undefined symbol: __declspec(dllimport) NtReadFile\n";
        assert_eq!(
            NativeLinker::extract_undefined_symbol(stderr2b),
            Some("NtReadFile".to_string())
        );

        // MSVC pattern
        let stderr3 = "main.obj : error LNK2019: unresolved external symbol _foo referenced in function _main\n";
        assert_eq!(
            NativeLinker::extract_undefined_symbol(stderr3),
            Some("_foo".to_string())
        );
    }

    #[test]
    fn test_extract_multiple_definition() {
        // GNU ld pattern
        let stderr = "ld: error: multiple definition of `duplicate_sym'\n";
        assert_eq!(
            NativeLinker::extract_multiple_definition(stderr),
            Some("duplicate_sym".to_string())
        );

        // LLD pattern
        let stderr2 = "error: duplicate symbol: other_sym\n";
        assert_eq!(
            NativeLinker::extract_multiple_definition(stderr2),
            Some("other_sym".to_string())
        );

        // MSVC pattern
        let stderr3 = "foo.obj : error LNK2005: _bar already defined in baz.obj\n";
        assert_eq!(
            NativeLinker::extract_multiple_definition(stderr3),
            Some("_bar".to_string())
        );
    }

    #[test]
    fn stripped_elf_links_emit_build_id_none_and_guard_icf_on_gnu_ld() {
        let linux = Target::new(TargetArch::Aarch64, TargetOS::Linux);
        let stripped = LinkOptions::new().strip_symbols().as_pie();

        for linker in [NativeLinker::Lld, NativeLinker::Mold] {
            let mut cmd = Command::new(linker.command());
            linker.add_common_flags(&mut cmd, &stripped);
            linker.add_elf_minimal_strip_flags(&mut cmd, &stripped, Some(&linux));
            let args = cmd
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect::<Vec<_>>();
            assert!(args.contains(&"--icf=all".to_string()), "{linker}: {args:?}");
            assert!(args.contains(&"--build-id=none".to_string()), "{linker}: {args:?}");
        }

        let mut ld_cmd = Command::new(NativeLinker::Ld.command());
        NativeLinker::Ld.add_common_flags(&mut ld_cmd, &stripped);
        NativeLinker::Ld.add_elf_minimal_strip_flags(&mut ld_cmd, &stripped, Some(&linux));
        let ld_args = ld_cmd
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect::<Vec<_>>();
        assert!(!ld_args.iter().any(|a| a.starts_with("--icf=")), "{ld_args:?}");
        assert!(ld_args.contains(&"--build-id=none".to_string()), "{ld_args:?}");

        let unstripped = LinkOptions::new().as_pie();
        let mut unstripped_cmd = Command::new(NativeLinker::Lld.command());
        NativeLinker::Lld.add_common_flags(&mut unstripped_cmd, &unstripped);
        NativeLinker::Lld.add_elf_minimal_strip_flags(&mut unstripped_cmd, &unstripped, Some(&linux));
        let unstripped_args = unstripped_cmd
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect::<Vec<_>>();
        assert!(!unstripped_args.contains(&"--build-id=none".to_string()));
    }

    #[test]
    fn test_resolve_macos_deployment_target_and_sdk_clamp() {
        assert_eq!(super::resolve_macos_deployment_target(None).unwrap(), "11.0");
        assert_eq!(super::resolve_macos_deployment_target(Some("")).unwrap(), "11.0");
        assert_eq!(super::resolve_macos_deployment_target(Some("   \t\n ")).unwrap(), "11.0");
        assert_eq!(super::resolve_macos_deployment_target(Some("15")).unwrap(), "15.0");
        assert_eq!(super::resolve_macos_deployment_target(Some("15.0")).unwrap(), "15.0");
        assert_eq!(super::resolve_macos_deployment_target(Some(" 15.0 ")).unwrap(), "15.0");
        assert_eq!(super::resolve_macos_deployment_target(Some("15.4.1")).unwrap(), "15.4.1");
        assert_eq!(super::resolve_macos_deployment_target(Some("26.5")).unwrap(), "26.5");
        for bad in ["10.15", "9.0", "100.0", "15.100", "15.0.1.2", "-Wl,-foo", "15.0\n", "15.0\r", "15.0\0"] {
            let err = super::resolve_macos_deployment_target(Some(bad)).unwrap_err();
            assert!(
                matches!(err, LinkerError::InvalidConfig(ref msg) if msg.contains("MACOSX_DEPLOYMENT_TARGET")),
                "expected InvalidConfig naming MACOSX_DEPLOYMENT_TARGET for {bad:?}, got {err:?}"
            );
        }
        match super::resolve_macos_deployment_target(Some("15.0\n")).unwrap_err() {
            LinkerError::InvalidConfig(msg) => assert!(msg.contains("\\n"), "expected raw newline escape in {msg:?}"),
            other => panic!("expected InvalidConfig for newline, got {other:?}"),
        }
        assert_eq!(super::clamp_macos_sdk_version("14.5", "15.0"), "15.0");
        assert_eq!(super::clamp_macos_sdk_version("15.0", "15.0"), "15.0");
        assert_eq!(super::clamp_macos_sdk_version("15.2", "15.0"), "15.2");
        assert_eq!(super::clamp_macos_sdk_version("15.2", "15.2.1"), "15.2.1");
        assert_eq!(super::clamp_macos_sdk_version("15.2.3", "15.2.1"), "15.2.3");
    }
}

const DEFAULT_MACOS_DEPLOYMENT_TARGET: &str = "11.0";

#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
fn resolve_macos_deployment_target(raw: Option<&str>) -> Result<String, LinkerError> {
    let Some(raw_value) = raw else {
        return Ok(DEFAULT_MACOS_DEPLOYMENT_TARGET.to_string());
    };
    let trimmed = raw_value.trim();
    if trimmed.is_empty() {
        return Ok(DEFAULT_MACOS_DEPLOYMENT_TARGET.to_string());
    }
    if raw_value.contains('\n') || raw_value.contains('\r') || raw_value.contains('\0') {
        return Err(LinkerError::InvalidConfig(format!(
            "invalid MACOSX_DEPLOYMENT_TARGET: {raw_value:?}"
        )));
    }
    let parts = parse_macos_deployment_target_parts(trimmed).ok_or_else(|| {
        LinkerError::InvalidConfig(format!("invalid MACOSX_DEPLOYMENT_TARGET: {trimmed}"))
    })?;
    if !trimmed.contains('.') {
        Ok(format!("{}.0", parts.0))
    } else {
        Ok(trimmed.to_string())
    }
}

#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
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

#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
fn clamp_macos_sdk_version(sdk_version: &str, min_version: &str) -> String {
    let parse_tuple = |v: &str| -> Option<(u16, u16, u16)> {
        let parts: Vec<&str> = v.trim().split('.').collect();
        if !matches!(parts.len(), 1..=3) {
            return None;
        }
        let mut nums = [0u16; 3];
        for (i, part) in parts.iter().enumerate() {
            if part.is_empty() || !part.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            nums[i] = part.parse::<u16>().ok()?;
        }
        Some((nums[0], nums[1], nums[2]))
    };
    match (parse_tuple(sdk_version), parse_tuple(min_version)) {
        (Some(sdk), Some(min)) if sdk < min => min_version.to_string(),
        _ => sdk_version.to_string(),
    }
}

/// Import library written beside a GNU-PE DLL: `<dir>/libfoo.dll` -> `<dir>/foo.lib`
/// (the `lib` prefix is dropped so both `-lfoo` consumers and lld-link find it).
fn gnu_pe_import_library_path(dll: &Path) -> PathBuf {
    let stem = dll.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let name = stem.strip_prefix("lib").filter(|s| !s.is_empty()).unwrap_or(&stem);
    dll.with_file_name(format!("{name}.lib"))
}

#[cfg(test)]
mod gnu_pe_import_library_tests {
    use super::*;

    #[test]
    fn import_library_drops_lib_prefix_and_swaps_extension() {
        assert_eq!(gnu_pe_import_library_path(Path::new("out/libcalculator.dll")), PathBuf::from("out/calculator.lib"));
        assert_eq!(gnu_pe_import_library_path(Path::new("out/plain.dll")), PathBuf::from("out/plain.lib"));
        assert_eq!(gnu_pe_import_library_path(Path::new("lib.dll")), PathBuf::from("lib.lib"));
    }
}
