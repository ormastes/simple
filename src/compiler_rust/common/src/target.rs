//! Target architecture abstraction for cross-compilation support.
//!
//! This module provides:
//! - `TargetArch` enum for all supported architectures
//! - `PointerSize` for 32-bit vs 64-bit handling
//! - `TargetConfig` with architecture-specific constants
//! - Functions to detect host architecture and parse target strings

use std::fmt;
use std::str::FromStr;

/// Supported CPU architectures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum TargetArch {
    /// x86-64 (AMD64)
    X86_64 = 0,
    /// ARM64 (AArch64)
    Aarch64 = 1,
    /// x86 32-bit (i686)
    X86 = 2,
    /// ARM 32-bit (ARMv7)
    Arm = 3,
    /// RISC-V 64-bit
    Riscv64 = 4,
    /// RISC-V 32-bit
    Riscv32 = 5,
    /// WebAssembly 32-bit
    Wasm32 = 6,
    /// WebAssembly 64-bit (experimental)
    Wasm64 = 7,
}

impl TargetArch {
    /// Get the architecture for the host machine.
    #[cfg(target_arch = "x86_64")]
    pub const fn host() -> Self {
        TargetArch::X86_64
    }

    #[cfg(target_arch = "aarch64")]
    pub const fn host() -> Self {
        TargetArch::Aarch64
    }

    #[cfg(target_arch = "x86")]
    pub const fn host() -> Self {
        TargetArch::X86
    }

    #[cfg(target_arch = "arm")]
    pub const fn host() -> Self {
        TargetArch::Arm
    }

    #[cfg(target_arch = "riscv64")]
    pub const fn host() -> Self {
        TargetArch::Riscv64
    }

    #[cfg(target_arch = "riscv32")]
    pub const fn host() -> Self {
        TargetArch::Riscv32
    }

    /// Fallback for unsupported host architectures (compile-time error for actual use).
    #[cfg(not(any(
        target_arch = "x86_64",
        target_arch = "aarch64",
        target_arch = "x86",
        target_arch = "arm",
        target_arch = "riscv64",
        target_arch = "riscv32"
    )))]
    pub const fn host() -> Self {
        // Default to x86_64 for unknown architectures (will fail at runtime if actually used)
        TargetArch::X86_64
    }

    /// Get the pointer size for this architecture.
    pub const fn pointer_size(&self) -> PointerSize {
        match self {
            TargetArch::X86_64 | TargetArch::Aarch64 | TargetArch::Riscv64 | TargetArch::Wasm64 => PointerSize::Bits64,
            TargetArch::X86 | TargetArch::Arm | TargetArch::Riscv32 | TargetArch::Wasm32 => PointerSize::Bits32,
        }
    }

    /// Check if this is a 64-bit architecture.
    pub const fn is_64bit(&self) -> bool {
        matches!(self.pointer_size(), PointerSize::Bits64)
    }

    /// Check if this is a 32-bit architecture.
    pub const fn is_32bit(&self) -> bool {
        matches!(self.pointer_size(), PointerSize::Bits32)
    }

    /// Check if this is a WebAssembly architecture.
    pub const fn is_wasm(&self) -> bool {
        matches!(self, TargetArch::Wasm32 | TargetArch::Wasm64)
    }

    /// Get the Cranelift target triple string.
    pub const fn triple_str(&self) -> &'static str {
        match self {
            TargetArch::X86_64 => "x86_64-unknown-linux-gnu",
            TargetArch::Aarch64 => "aarch64-unknown-linux-gnu",
            TargetArch::X86 => "i686-unknown-linux-gnu",
            TargetArch::Arm => "armv7-unknown-linux-gnueabihf",
            TargetArch::Riscv64 => "riscv64gc-unknown-linux-gnu",
            TargetArch::Riscv32 => "riscv32gc-unknown-linux-gnu",
            TargetArch::Wasm32 => "wasm32-unknown-unknown",
            TargetArch::Wasm64 => "wasm64-unknown-unknown",
        }
    }

    /// Get the short name for this architecture.
    pub const fn name(&self) -> &'static str {
        match self {
            TargetArch::X86_64 => "x86_64",
            TargetArch::Aarch64 => "aarch64",
            TargetArch::X86 => "i686",
            TargetArch::Arm => "armv7",
            TargetArch::Riscv64 => "riscv64",
            TargetArch::Riscv32 => "riscv32",
            TargetArch::Wasm32 => "wasm32",
            TargetArch::Wasm64 => "wasm64",
        }
    }

    /// Get all supported architectures.
    pub const fn all() -> &'static [TargetArch] {
        &[
            TargetArch::X86_64,
            TargetArch::Aarch64,
            TargetArch::X86,
            TargetArch::Arm,
            TargetArch::Riscv64,
            TargetArch::Riscv32,
            TargetArch::Wasm32,
            TargetArch::Wasm64,
        ]
    }

    /// Get the configuration for this architecture.
    pub const fn config(&self) -> TargetConfig {
        TargetConfig::for_arch(*self)
    }
}

impl fmt::Display for TargetArch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.name())
    }
}

impl FromStr for TargetArch {
    type Err = TargetParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let s_lower = s.to_lowercase();
        match s_lower.as_str() {
            "x86_64" | "x86-64" | "amd64" | "x64" => Ok(TargetArch::X86_64),
            "aarch64" | "arm64" => Ok(TargetArch::Aarch64),
            "x86" | "i686" | "i386" | "i586" => Ok(TargetArch::X86),
            "arm" | "armv7" | "armv7l" | "arm32" => Ok(TargetArch::Arm),
            "riscv64" | "riscv64gc" => Ok(TargetArch::Riscv64),
            "riscv32" | "riscv32gc" => Ok(TargetArch::Riscv32),
            "wasm32" | "wasm" => Ok(TargetArch::Wasm32),
            "wasm64" => Ok(TargetArch::Wasm64),
            _ => Err(TargetParseError::UnknownArch(s.to_string())),
        }
    }
}

/// Error when parsing a target architecture.
#[derive(Debug, Clone)]
pub enum TargetParseError {
    UnknownArch(String),
}

impl fmt::Display for TargetParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TargetParseError::UnknownArch(s) => {
                write!(f, "unknown architecture '{}'. Supported: ", s)?;
                let names: Vec<_> = TargetArch::all().iter().map(|a| a.name()).collect();
                write!(f, "{}", names.join(", "))
            }
        }
    }
}

impl std::error::Error for TargetParseError {}

/// Native codegen backend selection for AOT/native builds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativeCodegenBackend {
    Cranelift,
    Llvm,
}

impl NativeCodegenBackend {
    pub const fn name(&self) -> &'static str {
        match self {
            NativeCodegenBackend::Cranelift => "cranelift",
            NativeCodegenBackend::Llvm => "llvm",
        }
    }
}

impl fmt::Display for NativeCodegenBackend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.name())
    }
}

impl FromStr for NativeCodegenBackend {
    type Err = NativeCodegenBackendParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "cranelift" | "clif" => Ok(Self::Cranelift),
            "llvm" => Ok(Self::Llvm),
            other => Err(NativeCodegenBackendParseError(other.to_string())),
        }
    }
}

#[derive(Debug, Clone)]
pub struct NativeCodegenBackendParseError(pub String);

impl fmt::Display for NativeCodegenBackendParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "unknown backend '{}'. Supported: cranelift, llvm", self.0)
    }
}

impl std::error::Error for NativeCodegenBackendParseError {}

/// CPU selection policy for native compilation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub enum TargetCpu {
    /// Backend/arch-specific default.
    #[default]
    Default,
    /// Host-native CPU and features.
    Native,
    /// x86-64-v1 baseline profile.
    X86_64V1,
    /// x86-64-v2 profile.
    X86_64V2,
    /// x86-64-v3 profile.
    X86_64V3,
    /// x86-64-v4 profile.
    X86_64V4,
    /// Backend-specific free-form CPU string.
    Custom(String),
}

impl TargetCpu {
    /// Portable executable default. Builder CPUID is not target ISA authority.
    pub const fn portable_artifact_default_for_arch(arch: TargetArch) -> Self {
        match arch {
            TargetArch::X86_64 => Self::X86_64V1,
            _ => Self::Default,
        }
    }

    pub const fn builtin_default_for_arch(arch: TargetArch) -> Self {
        match arch {
            TargetArch::X86_64 => Self::X86_64V3,
            _ => Self::Default,
        }
    }

    /// Host-aware default CPU for a target that will actually be BUILT.
    ///
    /// `builtin_default_for_arch` returns `X86_64V3` (AVX2) and is a `const fn`,
    /// so it cannot consult the host. Every native-build path seeded `self.cpu`
    /// from it, which made the v4 widening in
    /// `backend_core.rs:default_x86_64_cpu_name` DEAD CODE: `llvm_cpu_name`
    /// answered `Some("x86-64-v3")` and the `unwrap_or(..)` arm never ran. So
    /// LLVM's loop and SLP vectorizers -- both enabled -- were still capped at
    /// 256 bits for every DB, HTTP and renderer binary.
    ///
    /// Widening requires the target to be the SAME EXECUTION DOMAIN as the
    /// builder, which is stricter than the triple-prefix test it replaces:
    ///
    ///   * same arch AND same OS as the host. An x86_64-linux binary built on
    ///     x86_64-windows is a cross build; the builder's CPUID says nothing
    ///     about the machine that runs it.
    ///   * never freestanding. A SimpleOS or bare-metal kernel does not set
    ///     XCR0 (no `xsetbv` outside the userland probes), so a ZMM instruction
    ///     there faults with #UD rather than running slowly.
    ///   * AVX-512 F, VL and BW all present on the host.
    ///
    /// Anything short of that returns the builtin default, so this can only
    /// widen, never narrow.
    pub fn host_aware_default_for(target: Target) -> Self {
        let builtin = Self::builtin_default_for_arch(target.arch);
        if target.arch != TargetArch::X86_64 {
            return builtin;
        }
        if matches!(target.os, TargetOS::SimpleOS | TargetOS::None | TargetOS::Any) {
            return builtin;
        }
        let host = Target::host();
        if target.arch != host.arch || target.os != host.os {
            return builtin;
        }
        #[cfg(target_arch = "x86_64")]
        {
            if std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx512vl")
                && std::is_x86_feature_detected!("avx512bw")
            {
                return Self::X86_64V4;
            }
        }
        builtin
    }

    pub const fn is_x86_64_level(&self) -> bool {
        matches!(
            self,
            TargetCpu::X86_64V1 | TargetCpu::X86_64V2 | TargetCpu::X86_64V3 | TargetCpu::X86_64V4
        )
    }

    pub fn as_str(&self) -> &str {
        match self {
            TargetCpu::Default => "default",
            TargetCpu::Native => "native",
            TargetCpu::X86_64V1 => "x86-64-v1",
            TargetCpu::X86_64V2 => "x86-64-v2",
            TargetCpu::X86_64V3 => "x86-64-v3",
            TargetCpu::X86_64V4 => "x86-64-v4",
            TargetCpu::Custom(value) => value.as_str(),
        }
    }

    pub fn llvm_cpu_name(&self, arch: TargetArch) -> Option<&str> {
        match self {
            TargetCpu::Default => None,
            TargetCpu::Native => Some("native"),
            TargetCpu::X86_64V1 if arch == TargetArch::X86_64 => Some("x86-64"),
            TargetCpu::X86_64V2 if arch == TargetArch::X86_64 => Some("x86-64-v2"),
            TargetCpu::X86_64V3 if arch == TargetArch::X86_64 => Some("x86-64-v3"),
            TargetCpu::X86_64V4 if arch == TargetArch::X86_64 => Some("x86-64-v4"),
            TargetCpu::Custom(value) => Some(value.as_str()),
            _ => None,
        }
    }
}

impl fmt::Display for TargetCpu {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

impl FromStr for TargetCpu {
    type Err = TargetCpuParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let normalized = s.trim();
        if normalized.is_empty() {
            return Err(TargetCpuParseError("cpu value must not be empty".to_string()));
        }
        match normalized.to_ascii_lowercase().as_str() {
            "default" => Ok(Self::Default),
            "native" => Ok(Self::Native),
            "x86-64-v1" => Ok(Self::X86_64V1),
            "x86-64-v2" => Ok(Self::X86_64V2),
            "x86-64-v3" => Ok(Self::X86_64V3),
            "x86-64-v4" => Ok(Self::X86_64V4),
            _ => Ok(Self::Custom(normalized.to_string())),
        }
    }
}

#[derive(Debug, Clone)]
pub struct TargetCpuParseError(pub String);

impl fmt::Display for TargetCpuParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid cpu selection: {}", self.0)
    }
}

impl std::error::Error for TargetCpuParseError {}

/// Pointer size (32-bit or 64-bit).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PointerSize {
    Bits32,
    Bits64,
}

impl PointerSize {
    /// Size in bytes.
    pub const fn bytes(&self) -> usize {
        match self {
            PointerSize::Bits32 => 4,
            PointerSize::Bits64 => 8,
        }
    }

    /// Size in bits.
    pub const fn bits(&self) -> usize {
        match self {
            PointerSize::Bits32 => 32,
            PointerSize::Bits64 => 64,
        }
    }
}

/// Target-specific configuration constants.
#[derive(Debug, Clone, Copy)]
pub struct TargetConfig {
    /// The target architecture.
    pub arch: TargetArch,
    /// Pointer size in bytes (4 or 8).
    pub pointer_bytes: usize,
    /// Size of RuntimeValue in bytes.
    pub value_bytes: usize,
    /// Tag bits used in tagged pointers.
    pub tag_bits: usize,
    /// Alignment requirement for heap allocations.
    pub heap_align: usize,
    /// Whether this architecture uses little-endian byte order.
    pub is_little_endian: bool,
    /// Default stack size in bytes.
    pub default_stack_size: usize,
}

impl TargetConfig {
    /// Create a configuration for a specific architecture.
    pub const fn for_arch(arch: TargetArch) -> Self {
        match arch.pointer_size() {
            PointerSize::Bits64 => Self {
                arch,
                pointer_bytes: 8,
                value_bytes: 8, // 64-bit tagged values
                tag_bits: 3,    // 3 bits = 8 tags
                heap_align: 8,  // 8-byte alignment for pointers
                is_little_endian: true,
                default_stack_size: 8 * 1024 * 1024, // 8 MB
            },
            PointerSize::Bits32 => Self {
                arch,
                pointer_bytes: 4,
                value_bytes: 8, // Still use 64-bit values for consistent semantics
                tag_bits: 3,    // Same tagging scheme
                heap_align: 8,  // 8-byte alignment for 64-bit values
                is_little_endian: true,
                default_stack_size: 2 * 1024 * 1024, // 2 MB
            },
        }
    }

    /// Get the mask for tag bits.
    pub const fn tag_mask(&self) -> u64 {
        (1u64 << self.tag_bits) - 1
    }

    /// Get the maximum pointer value that can fit with tag bits.
    pub const fn max_tagged_ptr(&self) -> u64 {
        match self.arch.pointer_size() {
            PointerSize::Bits64 => !self.tag_mask(),
            PointerSize::Bits32 => (u32::MAX as u64) & !self.tag_mask(),
        }
    }

    /// Check if this is the host architecture.
    pub fn is_host(&self) -> bool {
        self.arch == TargetArch::host()
    }
}

impl Default for TargetConfig {
    fn default() -> Self {
        Self::for_arch(TargetArch::host())
    }
}

/// Supported operating systems.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum TargetOS {
    /// Platform-agnostic (bare metal or any OS)
    Any = 0,
    /// Linux
    Linux = 1,
    /// Windows
    Windows = 2,
    /// macOS
    MacOS = 3,
    /// FreeBSD
    FreeBSD = 4,
    /// SimpleOS (custom OS built with Simple language)
    SimpleOS = 5,
    /// Bare metal (no OS)
    None = 6,
}

impl TargetOS {
    /// Get the OS for the host machine.
    #[cfg(target_os = "linux")]
    pub const fn host() -> Self {
        TargetOS::Linux
    }

    #[cfg(target_os = "windows")]
    pub const fn host() -> Self {
        TargetOS::Windows
    }

    #[cfg(target_os = "macos")]
    pub const fn host() -> Self {
        TargetOS::MacOS
    }

    #[cfg(target_os = "freebsd")]
    pub const fn host() -> Self {
        TargetOS::FreeBSD
    }

    #[cfg(not(any(
        target_os = "linux",
        target_os = "windows",
        target_os = "macos",
        target_os = "freebsd"
    )))]
    pub const fn host() -> Self {
        TargetOS::Any
    }

    /// Get the short name for this OS.
    pub const fn name(&self) -> &'static str {
        match self {
            TargetOS::Any => "any",
            TargetOS::Linux => "linux",
            TargetOS::Windows => "windows",
            TargetOS::MacOS => "macos",
            TargetOS::FreeBSD => "freebsd",
            TargetOS::SimpleOS => "simpleos",
            TargetOS::None => "none",
        }
    }
}

impl fmt::Display for TargetOS {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.name())
    }
}

/// WebAssembly runtime environment
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum WasmRuntime {
    /// Standalone WASM (no imports except memory)
    Standalone = 0,
    /// WASI (WebAssembly System Interface) - POSIX-like syscalls
    Wasi = 1,
    /// Browser environment (web-sys, wasm-bindgen)
    Browser = 2,
    /// Emscripten compatibility layer
    Emscripten = 3,
}

impl WasmRuntime {
    /// Get the short name for this runtime.
    pub const fn name(&self) -> &'static str {
        match self {
            WasmRuntime::Standalone => "standalone",
            WasmRuntime::Wasi => "wasi",
            WasmRuntime::Browser => "browser",
            WasmRuntime::Emscripten => "emscripten",
        }
    }
}

impl fmt::Display for WasmRuntime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.name())
    }
}

/// Full target specification (architecture + OS + optional WASM runtime).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Target {
    pub arch: TargetArch,
    pub os: TargetOS,
    /// Explicit object/link ABI carried by a parsed target triple.
    pub linker_flavor_hint: Option<LinkerFlavor>,
    /// WebAssembly runtime environment (only applicable for WASM targets)
    pub wasm_runtime: Option<WasmRuntime>,
}

impl Target {
    /// Create a new target specification.
    pub const fn new(arch: TargetArch, os: TargetOS) -> Self {
        Self {
            arch,
            os,
            linker_flavor_hint: None,
            wasm_runtime: None,
        }
    }

    /// Create a new WASM target with runtime environment.
    pub const fn new_wasm(arch: TargetArch, runtime: WasmRuntime) -> Self {
        Self {
            arch,
            os: TargetOS::None,
            linker_flavor_hint: None,
            wasm_runtime: Some(runtime),
        }
    }

    /// Get the host target.
    pub const fn host() -> Self {
        Self {
            arch: TargetArch::host(),
            os: TargetOS::host(),
            linker_flavor_hint: None,
            wasm_runtime: None,
        }
    }

    /// Get the configuration for this target.
    pub const fn config(&self) -> TargetConfig {
        TargetConfig::for_arch(self.arch)
    }

    /// Check if this is the host target.
    pub fn is_host(&self) -> bool {
        self.arch == TargetArch::host() && self.os == TargetOS::host()
    }

    /// Whether libraries built for this compiler's host ABI may be reused.
    /// A parsed Windows triple carries an ABI hint while `host()` deliberately
    /// remains const and hint-free. Compare the effective ABI against the
    /// compiler's build ABI, not an ambient override of the host target.
    pub fn uses_host_runtime_abi(&self) -> bool {
        if self.os != TargetOS::Windows {
            return *self == Self::host();
        }
        self.is_host()
            && self.wasm_runtime == Self::host().wasm_runtime
            && self.linker_flavor()
                == if cfg!(target_env = "gnu") { LinkerFlavor::Gnu } else { LinkerFlavor::Msvc }
    }

    /// Parse a target triple string (e.g., "x86_64-linux", "aarch64-macos", "wasm32-wasi").
    pub fn parse(s: &str) -> Result<Self, TargetParseError> {
        let parts: Vec<&str> = s.split('-').collect();

        let arch = parts
            .first()
            .map(|s| s.parse())
            .transpose()?
            .unwrap_or(TargetArch::host());

        // Detect WASM runtime from triple
        let wasm_runtime = if matches!(arch, TargetArch::Wasm32 | TargetArch::Wasm64) {
            parts.get(1).map(|s| match s.to_lowercase().as_str() {
                "wasi" => WasmRuntime::Wasi,
                "unknown" => {
                    // Check third part for "emscripten"
                    parts
                        .get(2)
                        .map_or(WasmRuntime::Standalone, |p| match p.to_lowercase().as_str() {
                            "emscripten" => WasmRuntime::Emscripten,
                            _ => WasmRuntime::Standalone,
                        })
                }
                _ => WasmRuntime::Standalone,
            })
        } else {
            None
        };

        // Join all parts after the arch for OS detection.
        // This handles both short forms (x86_64-simpleos) and standard triples
        // (x86_64-unknown-simpleos, x86_64-unknown-linux-gnu).
        let os_parts = if parts.len() > 1 { &parts[1..] } else { &[] as &[&str] };
        let os_joined = os_parts.iter().map(|p| p.to_lowercase()).collect::<Vec<_>>().join("-");

        let os = if os_parts.is_empty() {
            TargetOS::host()
        } else if os_joined.contains("simpleos")
            || os_joined.contains("simple-os")
            || os_joined.contains("simple_os")
            || (os_parts.first().map(|s| s.to_lowercase()) == Some("simple".to_string()))
        {
            TargetOS::SimpleOS
        } else {
            match os_parts[0].to_lowercase().as_str() {
                "linux" | "gnu" => TargetOS::Linux,
                "windows" | "win" | "msvc" => TargetOS::Windows,
                "macos" | "darwin" | "apple" => TargetOS::MacOS,
                "freebsd" => TargetOS::FreeBSD,
                "none" | "bare" | "wasi" => TargetOS::None,
                // llvm-mingw spelling: `<arch>-w64-mingw32` / `<arch>-w64-windows-gnu`.
                "w64" => TargetOS::Windows,
                "unknown" | "pc" => {
                    // Standard triple: arch-vendor-os or arch-vendor-os-env
                    // Check remaining parts for OS identification
                    let rest = os_parts[1..]
                        .iter()
                        .map(|p| p.to_lowercase())
                        .collect::<Vec<_>>()
                        .join("-");
                    match rest.as_str() {
                        s if s.starts_with("linux") => TargetOS::Linux,
                        s if s.starts_with("windows") => TargetOS::Windows,
                        s if s.starts_with("darwin") => TargetOS::MacOS,
                        s if s.starts_with("freebsd") => TargetOS::FreeBSD,
                        s if s.starts_with("simpleos") => TargetOS::SimpleOS,
                        s if s.starts_with("none") => TargetOS::None,
                        _ => TargetOS::None,
                    }
                }
                _ => TargetOS::Any,
            }
        };

        let linker_flavor_hint = if os == TargetOS::Windows {
            if os_joined.ends_with("-gnu")
                || os_joined.ends_with("-gnullvm")
                || os_joined.ends_with("-mingw32")
            {
                Some(LinkerFlavor::Gnu)
            } else if os_joined.ends_with("-msvc") {
                Some(LinkerFlavor::Msvc)
            } else {
                None
            }
        } else {
            None
        };

        Ok(Self {
            arch,
            os,
            linker_flavor_hint,
            wasm_runtime,
        })
    }

    /// Get the triple string for Cranelift.
    ///
    /// Returns an OS-aware target triple (e.g., `x86_64-apple-darwin` on macOS).
    /// Falls back to `TargetArch::triple_str()` for unrecognized combinations.
    pub const fn triple_str(&self) -> &'static str {
        match (&self.arch, &self.os) {
            (TargetArch::Wasm32, _) => match self.wasm_runtime {
                Some(WasmRuntime::Wasi) => "wasm32-wasi",
                Some(WasmRuntime::Emscripten) => "wasm32-unknown-emscripten",
                Some(WasmRuntime::Browser) | Some(WasmRuntime::Standalone) | None => "wasm32-unknown-unknown",
            },
            (TargetArch::Wasm64, _) => match self.wasm_runtime {
                Some(WasmRuntime::Wasi) => "wasm64-wasi",
                Some(WasmRuntime::Emscripten) => "wasm64-unknown-emscripten",
                Some(WasmRuntime::Browser) | Some(WasmRuntime::Standalone) | None => "wasm64-unknown-unknown",
            },
            // Baremetal / freestanding targets (TargetOS::None, non-WASM)
            (TargetArch::X86_64, TargetOS::None) => "x86_64-unknown-none-elf",
            (TargetArch::X86, TargetOS::None) => "i686-unknown-none-elf",
            (TargetArch::Aarch64, TargetOS::None) => "aarch64-unknown-none-elf",
            (TargetArch::Arm, TargetOS::None) => "armv7a-unknown-none-eabihf",
            (TargetArch::Riscv64, TargetOS::None) => "riscv64gc-unknown-none-elf",
            (TargetArch::Riscv32, TargetOS::None) => "riscv32gc-unknown-none-elf",
            // SimpleOS targets (bare-metal ELF — LLVM doesn't recognize "simpleos")
            (TargetArch::X86_64, TargetOS::SimpleOS) => "x86_64-unknown-none-elf",
            (TargetArch::Aarch64, TargetOS::SimpleOS) => "aarch64-unknown-none-elf",
            (TargetArch::Riscv64, TargetOS::SimpleOS) => "riscv64gc-unknown-none-elf",
            (TargetArch::Riscv32, TargetOS::SimpleOS) => "riscv32imac-unknown-none-elf",
            (TargetArch::X86, TargetOS::SimpleOS) => "i686-unknown-none-elf",
            (TargetArch::Arm, TargetOS::SimpleOS) => "armv7a-unknown-none-eabihf",
            // OS-aware targets
            (TargetArch::X86_64, TargetOS::Linux) => "x86_64-unknown-linux-gnu",
            (TargetArch::X86_64, TargetOS::Windows) => match self.linker_flavor_hint {
                Some(LinkerFlavor::Gnu) => "x86_64-pc-windows-gnu",
                _ => "x86_64-pc-windows-msvc",
            },
            (TargetArch::X86_64, TargetOS::MacOS) => "x86_64-apple-darwin",
            (TargetArch::X86_64, TargetOS::FreeBSD) => "x86_64-unknown-freebsd",
            (TargetArch::Aarch64, TargetOS::Linux) => "aarch64-unknown-linux-gnu",
            (TargetArch::Aarch64, TargetOS::Windows) => match self.linker_flavor_hint {
                Some(LinkerFlavor::Gnu) => "aarch64-pc-windows-gnu",
                _ => "aarch64-pc-windows-msvc",
            },
            (TargetArch::Aarch64, TargetOS::MacOS) => "aarch64-apple-darwin",
            (TargetArch::Aarch64, TargetOS::FreeBSD) => "aarch64-unknown-freebsd",
            (TargetArch::Riscv64, TargetOS::Linux) => "riscv64gc-unknown-linux-gnu",
            (TargetArch::X86, TargetOS::Windows) => match self.linker_flavor_hint {
                Some(LinkerFlavor::Gnu) => "i686-pc-windows-gnu",
                _ => "i686-pc-windows-msvc",
            },
            _ => self.arch.triple_str(),
        }
    }

    /// Check if this is a baremetal target (no OS or SimpleOS which uses baremetal compilation).
    pub const fn is_baremetal(&self) -> bool {
        matches!(self.os, TargetOS::None | TargetOS::SimpleOS) && self.wasm_runtime.is_none()
    }

    /// True when the freestanding C runtime for this target lays `RuntimeArray`
    /// out as a header plus a flexible array member — `{HeapHeader(8),
    /// u32 len@8, u32 cap@12, RuntimeValue items@16}` — with every element
    /// (including bytes) stored as one tagged `RuntimeValue` slot, instead of
    /// the hosted layout `{u64 len@8, u64 cap@16, RuntimeValue *data@24}` with
    /// elements in a separate allocation.
    ///
    /// This is a property of the per-arch freestanding C runtimes under
    /// `examples/09_embedded/simple_os/arch/`: aarch64, arm32 and x86_32 use
    /// the FAM layout (see their `baremetal_stubs.c` / `baremetal_runtime.h`);
    /// riscv64 and x86_64 freestanding use the hosted layout, as does the
    /// hosted Rust runtime (`runtime/src/value/collections.rs`). The seed
    /// compiler's inline array fast paths must emit loads/stores for the
    /// target's actual layout or `.len()` reads `len | cap<<32` and indexing
    /// dereferences an element slot as a pointer
    /// (doc/08_tracking/aarch64_in_guest_clang_compile_lane_status_2026-09-25.md,
    /// Blocker 2).
    pub const fn uses_fam_array_abi(&self) -> bool {
        self.is_baremetal()
            && matches!(
                self.arch,
                TargetArch::Aarch64 | TargetArch::Arm | TargetArch::X86
            )
    }

    /// True when this target's freestanding C runtime implements
    /// `rt_array_push` (and the typed `rt_typed_*_push` family) as
    /// grow-by-`realloc` of the whole FAM block, RETURNING the possibly
    /// relocated array header: `RuntimeValue rt_array_push(RuntimeValue arr,
    /// RuntimeValue val)`. The canonical hosted ABI instead returns `bool`
    /// and keeps the header in a stable allocation
    /// (`runtime/src/value/collections.rs::rt_array_push_grow`).
    ///
    /// On a bump-allocator freestanding heap the realloc ALWAYS moves, so a
    /// compiled push loop that discards the return keeps re-growing the stale
    /// pre-grow block — a per-element leak that OOMs the heap
    /// (doc/08_tracking/bug/array_push_stale_receiver_store_arm64_2026-09-25.md).
    /// The compiler must therefore thread the post-grow return as the array
    /// value at every push emission on these targets. Currently coincides
    /// with the FAM-layout baremetal set (aarch64/arm32/x86_32
    /// `baremetal_stubs.c`); kept as a separate predicate so a runtime
    /// migration to stable headers flips only this bit.
    pub const fn array_push_returns_header(&self) -> bool {
        self.uses_fam_array_abi()
    }

    /// Check if this is a WASM target.
    pub const fn is_wasm(&self) -> bool {
        matches!(self.arch, TargetArch::Wasm32 | TargetArch::Wasm64)
    }

    /// Get the default executable file extension for this target.
    pub const fn default_exe_ext(&self) -> &'static str {
        match self.os {
            TargetOS::Windows => ".exe",
            _ if self.is_wasm() => ".wasm",
            _ => "",
        }
    }

    /// Get the default shared library extension for this target.
    pub const fn default_lib_ext(&self) -> &'static str {
        match self.os {
            TargetOS::Windows => ".dll",
            TargetOS::MacOS => ".dylib",
            _ if self.is_wasm() => ".wasm",
            _ => ".so",
        }
    }

    /// Get the default static library extension for this target.
    pub const fn default_static_lib_ext(&self) -> &'static str {
        match self.os {
            TargetOS::Windows => ".lib",
            _ => ".a",
        }
    }

    /// Get the linker flavor for this target.
    ///
    /// Supports `SIMPLE_LINKER_FLAVOR` env var override (`gnu`/`mingw` or `msvc`)
    /// to force a specific toolchain without depending on auto-detection.
    pub fn linker_flavor(&self) -> LinkerFlavor {
        if let Some(flavor) = self.linker_flavor_hint {
            return flavor;
        }
        // Allow explicit override via environment variable
        if let Ok(flavor) = std::env::var("SIMPLE_LINKER_FLAVOR") {
            match flavor.to_lowercase().as_str() {
                "gnu" | "mingw" => return LinkerFlavor::Gnu,
                "msvc" => return LinkerFlavor::Msvc,
                _ => {} // Fall through to auto-detection
            }
        }
        // The bootstrap's Windows ABI selector (also read by the Simple-side
        // runtime compiler / linker) must steer the Rust seed the same way, or
        // the LLVM triple and the link driver can disagree.
        if self.os == TargetOS::Windows {
            if let Ok(abi) = std::env::var("SIMPLE_WINDOWS_ABI") {
                match abi.to_lowercase().as_str() {
                    "gnu" | "mingw" => return LinkerFlavor::Gnu,
                    "msvc" => return LinkerFlavor::Msvc,
                    _ => {}
                }
            }
        }
        match self.os {
            TargetOS::Windows => {
                // Detect MinGW environment: if gcc is available, use GNU linker flavor
                // instead of MSVC. This allows bootstrap on MSYS2/MinGW without
                // requiring Visual Studio build tools.
                // Only check host environment when actually running on Windows;
                // cross-compiling from Linux should default to Msvc flavor.
                if cfg!(target_os = "windows") && cfg!(target_env = "gnu") {
                    LinkerFlavor::Gnu
                } else if cfg!(target_os = "windows") && std::env::var("MSYSTEM").is_ok() {
                    // MSYS2 environment detected (MINGW64, UCRT64, etc.)
                    LinkerFlavor::Gnu
                } else {
                    LinkerFlavor::Msvc
                }
            }
            _ if self.is_wasm() => LinkerFlavor::WasmLd,
            _ => LinkerFlavor::Gnu,
        }
    }

    /// Get the path separator for this target OS.
    pub const fn path_separator(&self) -> char {
        match self.os {
            TargetOS::Windows => '\\',
            _ => '/',
        }
    }
}

/// Linker flavor determines which linker/link conventions to use.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LinkerFlavor {
    /// GNU-style linker (ld, lld) - Linux, macOS, FreeBSD
    Gnu,
    /// MSVC-style linker (link.exe) - Windows
    Msvc,
    /// WASM linker (wasm-ld)
    WasmLd,
}

impl Default for Target {
    fn default() -> Self {
        Self::host()
    }
}

impl fmt::Display for Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_wasm() {
            match self.wasm_runtime {
                Some(runtime) => write!(f, "{}-{}", self.arch, runtime),
                None => write!(f, "{}-{}", self.arch, self.os),
            }
        } else {
            write!(f, "{}-{}", self.arch, self.os)
        }
    }
}

impl FromStr for Target {
    type Err = TargetParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn windows_runtime_reuse_requires_compiler_host_abi_and_arch() {
        use super::{LinkerFlavor, Target, TargetArch, TargetOS};
        for flavor in [LinkerFlavor::Gnu, LinkerFlavor::Msvc] {
            let target = Target { linker_flavor_hint: Some(flavor), ..Target::host() };
            if cfg!(target_os = "windows") {
                assert_eq!(target.uses_host_runtime_abi(),
                    flavor == if cfg!(target_env = "gnu") { LinkerFlavor::Gnu } else { LinkerFlavor::Msvc });
                let other_arch = if target.arch == TargetArch::X86_64 { TargetArch::Aarch64 } else { TargetArch::X86_64 };
                assert!(!Target { arch: other_arch, ..target }.uses_host_runtime_abi());
                assert!(!Target { os: TargetOS::Linux, ..target }.uses_host_runtime_abi());
            } else {
                // Preserve the old exact-target rule outside Windows.
                assert!(!target.uses_host_runtime_abi());
            }
        }
    }
    use super::*;

    #[test]
    fn test_host_arch() {
        let host = TargetArch::host();
        // Should be a valid arch
        assert!(TargetArch::all().contains(&host));
    }

    #[test]
    fn test_parse_arch() {
        assert_eq!("x86_64".parse::<TargetArch>().unwrap(), TargetArch::X86_64);
        assert_eq!("amd64".parse::<TargetArch>().unwrap(), TargetArch::X86_64);
        assert_eq!("aarch64".parse::<TargetArch>().unwrap(), TargetArch::Aarch64);
        assert_eq!("arm64".parse::<TargetArch>().unwrap(), TargetArch::Aarch64);
        assert_eq!("i686".parse::<TargetArch>().unwrap(), TargetArch::X86);
        assert_eq!("armv7".parse::<TargetArch>().unwrap(), TargetArch::Arm);
        assert_eq!("riscv64".parse::<TargetArch>().unwrap(), TargetArch::Riscv64);
        assert_eq!("riscv32".parse::<TargetArch>().unwrap(), TargetArch::Riscv32);
    }

    #[test]
    fn test_parse_wasm_wasi_target() {
        let target = Target::parse("wasm32-wasi").unwrap();
        assert_eq!(target.arch, TargetArch::Wasm32);
        assert_eq!(target.os, TargetOS::None);
        assert_eq!(target.wasm_runtime, Some(WasmRuntime::Wasi));
        assert_eq!(target.triple_str(), "wasm32-wasi");
        assert_eq!(target.to_string(), "wasm32-wasi");
    }

    #[test]
    fn test_pointer_size() {
        assert!(TargetArch::X86_64.is_64bit());
        assert!(TargetArch::Aarch64.is_64bit());
        assert!(TargetArch::Riscv64.is_64bit());

        assert!(TargetArch::X86.is_32bit());
        assert!(TargetArch::Arm.is_32bit());
        assert!(TargetArch::Riscv32.is_32bit());
    }

    #[test]
    fn test_target_config() {
        let config_64 = TargetArch::X86_64.config();
        assert_eq!(config_64.pointer_bytes, 8);
        assert_eq!(config_64.value_bytes, 8);

        let config_32 = TargetArch::X86.config();
        assert_eq!(config_32.pointer_bytes, 4);
        assert_eq!(config_32.value_bytes, 8); // Still 64-bit values
    }

    #[test]
    fn test_parse_target() {
        let target = Target::parse("x86_64-linux").unwrap();
        assert_eq!(target.arch, TargetArch::X86_64);
        assert_eq!(target.os, TargetOS::Linux);

        let target = Target::parse("aarch64-macos").unwrap();
        assert_eq!(target.arch, TargetArch::Aarch64);
        assert_eq!(target.os, TargetOS::MacOS);
    }

    #[test]
    fn parse_windows_arm64_mingw_triples_select_gnu_flavor() {
        for triple in [
            "aarch64-pc-windows-gnullvm",
            "aarch64-pc-windows-gnu",
            "aarch64-w64-mingw32",
            "aarch64-w64-windows-gnu",
        ] {
            let target = Target::parse(triple).unwrap();
            assert_eq!(target.arch, TargetArch::Aarch64, "{triple}");
            assert_eq!(target.os, TargetOS::Windows, "{triple}");
            assert_eq!(target.linker_flavor_hint, Some(LinkerFlavor::Gnu), "{triple}");
        }
        let x64 = Target::parse("x86_64-w64-mingw32").unwrap();
        assert_eq!(x64.os, TargetOS::Windows);
        assert_eq!(x64.linker_flavor_hint, Some(LinkerFlavor::Gnu));
    }

    #[test]
    fn test_parse_native_backend() {
        assert_eq!(
            "llvm".parse::<NativeCodegenBackend>().unwrap(),
            NativeCodegenBackend::Llvm
        );
        assert_eq!(
            "cranelift".parse::<NativeCodegenBackend>().unwrap(),
            NativeCodegenBackend::Cranelift
        );
    }

    #[test]
    fn test_parse_target_cpu() {
        assert_eq!("default".parse::<TargetCpu>().unwrap(), TargetCpu::Default);
        assert_eq!("native".parse::<TargetCpu>().unwrap(), TargetCpu::Native);
        assert_eq!("x86-64-v3".parse::<TargetCpu>().unwrap(), TargetCpu::X86_64V3);
        assert_eq!(
            "znver4".parse::<TargetCpu>().unwrap(),
            TargetCpu::Custom("znver4".to_string())
        );
    }

    #[test]
    fn test_target_display() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        assert_eq!(format!("{}", target), "x86_64-linux");
    }

    #[test]
    fn test_target_triple_str_os_aware() {
        // Linux triples
        assert_eq!(
            Target::new(TargetArch::X86_64, TargetOS::Linux).triple_str(),
            "x86_64-unknown-linux-gnu"
        );
        assert_eq!(
            Target::new(TargetArch::Aarch64, TargetOS::Linux).triple_str(),
            "aarch64-unknown-linux-gnu"
        );
        assert_eq!(
            Target::new(TargetArch::Riscv64, TargetOS::Linux).triple_str(),
            "riscv64gc-unknown-linux-gnu"
        );

        // macOS triples
        assert_eq!(
            Target::new(TargetArch::X86_64, TargetOS::MacOS).triple_str(),
            "x86_64-apple-darwin"
        );
        assert_eq!(
            Target::new(TargetArch::Aarch64, TargetOS::MacOS).triple_str(),
            "aarch64-apple-darwin"
        );

        // Windows triples
        assert_eq!(
            Target::new(TargetArch::X86_64, TargetOS::Windows).triple_str(),
            "x86_64-pc-windows-msvc"
        );
        assert_eq!(
            Target::new(TargetArch::Aarch64, TargetOS::Windows).triple_str(),
            "aarch64-pc-windows-msvc"
        );

        // FreeBSD triples
        assert_eq!(
            Target::new(TargetArch::X86_64, TargetOS::FreeBSD).triple_str(),
            "x86_64-unknown-freebsd"
        );
        assert_eq!(
            Target::new(TargetArch::Aarch64, TargetOS::FreeBSD).triple_str(),
            "aarch64-unknown-freebsd"
        );

        // WASM triples (OS-independent)
        assert_eq!(
            Target::new(TargetArch::Wasm32, TargetOS::None).triple_str(),
            "wasm32-unknown-unknown"
        );

        // Baremetal / freestanding triples
        assert_eq!(
            Target::new(TargetArch::X86_64, TargetOS::None).triple_str(),
            "x86_64-unknown-none-elf"
        );
        assert_eq!(
            Target::new(TargetArch::Aarch64, TargetOS::None).triple_str(),
            "aarch64-unknown-none-elf"
        );
        assert_eq!(
            Target::new(TargetArch::Riscv64, TargetOS::None).triple_str(),
            "riscv64gc-unknown-none-elf"
        );
        assert_eq!(
            Target::new(TargetArch::Riscv32, TargetOS::None).triple_str(),
            "riscv32gc-unknown-none-elf"
        );
    }

    #[test]
    fn test_baremetal_targets() {
        let t = Target::new(TargetArch::X86_64, TargetOS::None);
        assert!(t.is_baremetal());
        assert!(!t.is_host());

        let t = Target::new(TargetArch::Aarch64, TargetOS::None);
        assert!(t.is_baremetal());

        // Host target is never baremetal
        let t = Target::host();
        assert!(!t.is_baremetal());
    }

    #[test]
    fn test_simpleos_targets() {
        // SimpleOS should be treated as baremetal
        let t = Target::new(TargetArch::X86_64, TargetOS::SimpleOS);
        assert!(t.is_baremetal());
        assert!(!t.is_host());

        let t = Target::new(TargetArch::Aarch64, TargetOS::SimpleOS);
        assert!(t.is_baremetal());

        let t = Target::new(TargetArch::Riscv64, TargetOS::SimpleOS);
        assert!(t.is_baremetal());
    }

    #[test]
    fn test_uses_fam_array_abi() {
        // Freestanding C runtimes with the FAM RuntimeArray layout
        // (`u32 len@8; u32 cap@12; RuntimeValue items@16`): aarch64, arm32, x86_32.
        for os in [TargetOS::None, TargetOS::SimpleOS] {
            assert!(Target::new(TargetArch::Aarch64, os).uses_fam_array_abi());
            assert!(Target::new(TargetArch::Arm, os).uses_fam_array_abi());
            assert!(Target::new(TargetArch::X86, os).uses_fam_array_abi());
            // riscv64/x86_64 freestanding C runtimes mirror the hosted layout
            // (`u64 len@8; u64 cap@16; RuntimeValue *data@24`).
            assert!(!Target::new(TargetArch::Riscv64, os).uses_fam_array_abi());
            assert!(!Target::new(TargetArch::X86_64, os).uses_fam_array_abi());
        }
        // Hosted targets never use the FAM layout.
        assert!(!Target::new(TargetArch::Aarch64, TargetOS::Linux).uses_fam_array_abi());
        assert!(!Target::new(TargetArch::Arm, TargetOS::Linux).uses_fam_array_abi());
        assert!(!Target::new(TargetArch::X86, TargetOS::Linux).uses_fam_array_abi());
        assert!(!Target::host().uses_fam_array_abi());
    }

    #[test]
    fn test_array_push_returns_header() {
        // The moving-header push ABI (rt_array_push returns the possibly
        // realloc-moved FAM header) ships with the FAM-layout freestanding C
        // runtimes: aarch64/arm32/x86_32 baremetal. Everything else keeps the
        // canonical hosted bool-return, stable-header push ABI.
        for os in [TargetOS::None, TargetOS::SimpleOS] {
            assert!(Target::new(TargetArch::Aarch64, os).array_push_returns_header());
            assert!(Target::new(TargetArch::Arm, os).array_push_returns_header());
            assert!(Target::new(TargetArch::X86, os).array_push_returns_header());
            assert!(!Target::new(TargetArch::Riscv64, os).array_push_returns_header());
            assert!(!Target::new(TargetArch::X86_64, os).array_push_returns_header());
        }
        assert!(!Target::new(TargetArch::Aarch64, TargetOS::Linux).array_push_returns_header());
        assert!(!Target::host().array_push_returns_header());
    }

    #[test]
    fn test_parse_simpleos_target() {
        // Short form
        let target = Target::parse("x86_64-simpleos").unwrap();
        assert_eq!(target.arch, TargetArch::X86_64);
        assert_eq!(target.os, TargetOS::SimpleOS);

        // Hyphenated form
        let target = Target::parse("aarch64-simple-os").unwrap();
        assert_eq!(target.arch, TargetArch::Aarch64);
        assert_eq!(target.os, TargetOS::SimpleOS);

        // "simple" alone
        let target = Target::parse("riscv32-simple").unwrap();
        assert_eq!(target.arch, TargetArch::Riscv32);
        assert_eq!(target.os, TargetOS::SimpleOS);

        // Full triple form (as used with --target)
        let target = Target::parse("x86_64-unknown-simpleos").unwrap();
        assert_eq!(target.arch, TargetArch::X86_64);
        assert_eq!(target.os, TargetOS::SimpleOS);
    }

    #[test]
    fn test_simpleos_triple_str() {
        assert_eq!(
            Target::new(TargetArch::X86_64, TargetOS::SimpleOS).triple_str(),
            "x86_64-unknown-none-elf"
        );
        assert_eq!(
            Target::new(TargetArch::Aarch64, TargetOS::SimpleOS).triple_str(),
            "aarch64-unknown-none-elf"
        );
        assert_eq!(
            Target::new(TargetArch::Riscv64, TargetOS::SimpleOS).triple_str(),
            "riscv64gc-unknown-none-elf"
        );
        assert_eq!(
            Target::new(TargetArch::Riscv32, TargetOS::SimpleOS).triple_str(),
            "riscv32imac-unknown-none-elf"
        );
        assert_eq!(
            Target::new(TargetArch::X86, TargetOS::SimpleOS).triple_str(),
            "i686-unknown-none-elf"
        );
        // i686 Windows must keep its OS: the arch fallback is "i686-unknown-linux-gnu",
        // which made LLVM emit ELF/Linux objects for i686-pc-windows-gnu.
        assert_eq!(Target::parse("i686-pc-windows-gnu").unwrap().triple_str(), "i686-pc-windows-gnu");
        assert_eq!(Target::parse("i686-pc-windows-msvc").unwrap().triple_str(), "i686-pc-windows-msvc");
        assert_eq!(
            Target::new(TargetArch::Arm, TargetOS::SimpleOS).triple_str(),
            "armv7a-unknown-none-eabihf"
        );
    }

    #[test]
    fn test_simpleos_display() {
        let target = Target::new(TargetArch::X86_64, TargetOS::SimpleOS);
        assert_eq!(format!("{}", target), "x86_64-simpleos");
    }
}

#[cfg(test)]
mod host_aware_default_tests {
    use super::*;

    fn t(arch: TargetArch, os: TargetOS) -> Target {
        let mut x = Target::host();
        x.arch = arch;
        x.os = os;
        x
    }

    #[test]
    fn freestanding_x86_64_is_never_widened() {
        // A SimpleOS or bare-metal kernel does not set XCR0, so a ZMM
        // instruction there is #UD, not merely slow.
        for os in [TargetOS::SimpleOS, TargetOS::None, TargetOS::Any] {
            assert_eq!(
                TargetCpu::host_aware_default_for(t(TargetArch::X86_64, os)),
                TargetCpu::X86_64V3,
                "freestanding os {os:?} was widened"
            );
        }
    }

    #[test]
    fn a_different_os_on_the_same_arch_is_a_cross_build() {
        // x86_64-linux built on x86_64-windows: the triple still starts with
        // x86_64, but the builder's CPUID says nothing about the target host.
        let host = Target::host();
        let other = if host.os == TargetOS::Linux { TargetOS::Windows } else { TargetOS::Linux };
        assert_eq!(
            TargetCpu::host_aware_default_for(t(TargetArch::X86_64, other)),
            TargetCpu::X86_64V3
        );
    }

    #[test]
    fn non_x86_targets_keep_their_builtin_default() {
        for arch in [TargetArch::Aarch64, TargetArch::Riscv64, TargetArch::Wasm32] {
            assert_eq!(
                TargetCpu::host_aware_default_for(t(arch, TargetOS::Linux)),
                TargetCpu::builtin_default_for_arch(arch)
            );
        }
    }

    #[test]
    fn never_narrows_below_the_builtin_default() {
        let host = Target::host();
        let got = TargetCpu::host_aware_default_for(host);
        assert!(
            got == TargetCpu::X86_64V3 || got == TargetCpu::X86_64V4 || got == TargetCpu::Default,
            "host default resolved to {got:?}, below the builtin baseline"
        );
    }

    #[test]
    #[cfg(target_arch = "x86_64")]
    fn the_host_target_widens_exactly_when_the_host_admits_avx512() {
        // The whole point: this must track the real probe, and it must be
        // REACHABLE -- the previous widening sat behind llvm_cpu_name() and
        // was dead code.
        let host = Target::host();
        if host.arch != TargetArch::X86_64 {
            return;
        }
        let expected_wide = std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512vl")
            && std::is_x86_feature_detected!("avx512bw");
        let got = TargetCpu::host_aware_default_for(host);
        assert_eq!(got == TargetCpu::X86_64V4, expected_wide, "got {got:?}");
    }

    #[test]
    fn a_widened_default_still_maps_to_a_real_llvm_cpu_name() {
        // Regression on the actual failure: llvm_cpu_name must RESOLVE the
        // widened value, not fall through to the unwrap_or default.
        assert_eq!(
            TargetCpu::X86_64V4.llvm_cpu_name(TargetArch::X86_64),
            Some("x86-64-v4")
        );
    }
}
