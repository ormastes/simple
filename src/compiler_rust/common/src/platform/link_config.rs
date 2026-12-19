//! Platform-specific linking configuration.
//!
//! Single source of truth for per-OS library lists, search paths,
//! stub generation strategies, and linker flags. Extracted from
//! scattered `#[cfg(target_os)]` blocks in `native_project.rs`
//! and `native_binary.rs` following MDSOC L0 Common principles.

use crate::target::{Target, TargetArch, TargetOS};

/// Strategy for generating stubs for unresolved symbols at link time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StubStrategy {
    /// Linux ELF: `.weak <sym>` — real definitions take precedence.
    Weak,
    /// macOS Mach-O: `.weak_definition <sym>`.
    WeakDefinition,
    /// FreeBSD ELF: `.globl <sym>` strong stub + `--allow-multiple-definition`.
    StrongWithAllowMultiple,
}

/// Per-OS linking configuration for native project builds.
#[derive(Debug, Clone)]
pub struct PlatformLinkConfig {
    /// Libraries to link (e.g., `["pthread", "dl", "m"]`).
    pub libraries: Vec<&'static str>,
    /// Additional library search paths (e.g., `["/usr/local/lib"]`).
    pub library_search_paths: Vec<&'static str>,
    /// System shared libraries to scan for defined symbols
    /// (to avoid generating stubs for them).
    pub system_scan_libs: Vec<&'static str>,
    /// `nm` flags for scanning system libraries.
    pub nm_flags: Vec<&'static str>,
    /// Strategy for generating stub functions.
    pub stub_strategy: StubStrategy,
    /// Extra characters valid in assembly labels (beyond alphanumerics and `_`).
    pub asm_label_extra_chars: Vec<char>,
    /// Linker flags for handling unresolved symbols after stubs.
    pub unresolved_symbol_flags: Vec<&'static str>,
    /// Whether to disable PIE (position-independent executable).
    pub disable_pie: bool,
}

impl PlatformLinkConfig {
    /// True when the final link, with `unresolved_symbol_flags` applied, leaves
    /// an undefined symbol in the binary (ELF `--unresolved-symbols=ignore-all`,
    /// Mach-O `-undefined dynamic_lookup`) instead of failing. A COFF link
    /// (lld-link, ld.lld `-m i386pep`) has no such flag here and rejects every
    /// undefined symbol, so an undefined-symbol preflight that models a NULL
    /// GOT slot does not apply there.
    pub fn tolerates_unresolved_symbols(&self) -> bool {
        self.unresolved_symbol_flags
            .iter()
            .any(|flag| flag.contains("--unresolved-symbols=ignore") || flag.contains("-undefined,dynamic_lookup"))
    }

    /// Get the link configuration for the host platform.
    pub fn for_host() -> Self {
        Self::for_target(&Target::host())
    }

    /// Get the link configuration for a specific target.
    pub fn for_target(target: &Target) -> Self {
        match target.os {
            TargetOS::Linux => Self::linux_for_arch(target.arch),
            TargetOS::MacOS => Self::macos(),
            TargetOS::FreeBSD => Self::freebsd(),
            TargetOS::Windows => {
                if target.linker_flavor() == crate::target::LinkerFlavor::Gnu {
                    Self::windows_mingw()
                } else {
                    Self::windows()
                }
            }
            _ => Self::linux(), // fallback
        }
    }

    /// `linux()` with the libc scan list of the target's Debian multiarch
    /// directory. The stub generator weak-stubs every referenced name it does
    /// not find in these libraries; with the x86_64 paths on an aarch64 host
    /// it stubbed 177 libc names (`__memcpy_chk`, `glob`, `accept4`, ...) for
    /// a Vulkan native_all link, and the exported stubs interposed libc inside
    /// the NVIDIA ICD (SIGSEGV in `eglGetProcAddress`). Measured 2026-11-23, GB10.
    fn linux_for_arch(arch: TargetArch) -> Self {
        let mut config = Self::linux();
        config.system_scan_libs = match arch {
            TargetArch::Aarch64 => vec![
                "/lib/aarch64-linux-gnu/libc.so.6",
                "/lib/aarch64-linux-gnu/libm.so.6",
                "/lib/aarch64-linux-gnu/libpthread.so.0",
                "/lib/aarch64-linux-gnu/libdl.so.2",
                // `_Unwind_*` (libstdc++ inside a GPU ICD throws through them).
                "/lib/aarch64-linux-gnu/libgcc_s.so.1",
            ],
            TargetArch::Riscv64 => vec![
                "/lib/riscv64-linux-gnu/libc.so.6",
                "/lib/riscv64-linux-gnu/libm.so.6",
                "/lib/riscv64-linux-gnu/libpthread.so.0",
                "/lib/riscv64-linux-gnu/libdl.so.2",
                "/lib/riscv64-linux-gnu/libgcc_s.so.1",
            ],
            _ => config.system_scan_libs,
        };
        config
    }

    fn linux() -> Self {
        Self {
            // Static LLVM objects retained from `libsimple_native_all.a` depend on
            // compression and terminal-info libraries. Cargo supplies these when it
            // links the seed; native-build must carry the same transitive contract.
            // `--as-needed` keeps them out of binaries that do not retain LLVM code.
            // No `unwind`: Simple has no exceptions, and the residual `_Unwind_*`
            // references that do exist come from prebuilt sysroot crates (`std`'s
            // backtrace support, `compiler_builtins`). Those are `@GCC_*`-versioned
            // and are defined ONLY by `libgcc_s.so.1`, which the compiler driver
            // adds automatically. Measured on aarch64-linux-gnu: `libgcc_s.so.1`
            // defines 18 `_Unwind_*`; `libunwind.so.8` defines ZERO. `-lunwind`
            // therefore resolved nothing and only broke links on hosts that ship
            // `libunwind.so.8` without the `libunwind.so` dev symlink.
            libraries: vec!["pthread", "dl", "m", "sqlite3", "z", "zstd", "tinfo"],
            library_search_paths: vec![],
            system_scan_libs: vec![
                "/lib/x86_64-linux-gnu/libc.so.6",
                "/lib/x86_64-linux-gnu/libm.so.6",
                "/lib/x86_64-linux-gnu/libpthread.so.0",
                "/lib/x86_64-linux-gnu/libdl.so.2",
            ],
            nm_flags: vec!["-D", "-g", "-p"],
            stub_strategy: StubStrategy::Weak,
            asm_label_extra_chars: vec!['.', '$'],
            unresolved_symbol_flags: vec!["-Wl,--allow-multiple-definition", "-Wl,--unresolved-symbols=ignore-all"],
            disable_pie: true,
        }
    }

    fn macos() -> Self {
        Self {
            // `m`/`System` are the libc/libm base. The combined `libsimple_native_all.a`
            // additionally references the C libraries that several runtime/vendor crates
            // bind (libffi for dynamic FFI, libedit for the REPL, zlib/zstd for
            // compression, libxml2 for the XML helpers, libncurses for terminfo, libobjc
            // for the Objective-C runtime, libiconv for text transcoding). These are not
            // emitted as load commands by this native-build link path the way `cargo`/
            // rustc auto-adds them, so they must be listed explicitly or their symbols go
            // unresolved (and, with `SIMPLE_NO_STUB_FALLBACK=1`, fail the build).
            libraries: vec![
                "m", "System", "z", "ffi", "edit", "zstd", "xml2", "ncurses", "objc", "iconv",
            ],
            // Homebrew prefixes so `-lzstd` resolves (no `libzstd.tbd` ships in the SDK):
            // /opt/homebrew on Apple silicon, /usr/local on Intel (release run 39709151208,
            // darwin-x86_64: `ld: library not found for -lzstd`).
            library_search_paths: vec!["/opt/homebrew/lib", "/usr/local/lib"],
            system_scan_libs: vec!["/usr/lib/libSystem.B.dylib"],
            nm_flags: vec!["-g", "-p"],
            stub_strategy: StubStrategy::WeakDefinition,
            asm_label_extra_chars: vec!['$'],
            unresolved_symbol_flags: vec!["-Wl,-undefined,dynamic_lookup"],
            disable_pie: false,
        }
    }

    /// Apple frameworks required by the Rust standard library and its transitive
    /// dependencies (CommonCrypto, I/O, networking, UI for some optional paths).
    /// Linked via `-framework` flags on macOS.
    pub fn macos_frameworks() -> Vec<&'static str> {
        vec![
            "CoreFoundation",
            "Security",
            "SystemConfiguration",
            "IOKit",
            "CoreServices",
            "Foundation",
            "AppKit",
            // Metal/CoreGraphics are referenced by the graphics runtime baked into
            // the selected Rust runtime archive (including `libsimple_runtime.a`,
            // e.g. `_MTLCreateSystemDefaultDevice`); without these frameworks those
            // symbols stay unresolved at final link time.
            "Metal",
            "CoreGraphics",
            // winit references CoreVideo display links and Carbon keyboard input.
            "CoreVideo",
            "Carbon",
        ]
    }

    fn freebsd() -> Self {
        Self {
            // kvm/procstat/elf back the process-inspection symbols native_all
            // references (kvm_getprocs, procstat_getfiles, ...). Every linked
            // library must also be scanned below: a symbol absent from the scan
            // is stubbed, and these STRONG stubs win over the real library.
            // Measured 2026-10-21 (FreeBSD 14.4 riscv64 stage1): openpty,
            // kvm_* and procstat_* were all stubbed for exactly that reason.
            libraries: vec!["pthread", "m", "execinfo", "z", "zstd", "util", "rt", "kvm", "procstat", "elf"],
            library_search_paths: vec!["/usr/local/lib"],
            system_scan_libs: vec![
                "/lib/libc.so.7",
                "/lib/libm.so.5",
                "/lib/libthr.so.3",
                "/usr/lib/libexecinfo.so.1",
                "/lib/libutil.so.9",
                "/lib/libkvm.so.7",
                "/usr/lib/libprocstat.so.1",
                "/lib/libelf.so.2",
            ],
            nm_flags: vec!["-D", "-g", "-p"],
            stub_strategy: StubStrategy::StrongWithAllowMultiple,
            asm_label_extra_chars: vec!['.', '$'],
            unresolved_symbol_flags: vec!["-Wl,--allow-multiple-definition", "-Wl,--unresolved-symbols=ignore-all"],
            disable_pie: true,
        }
    }

    fn windows() -> Self {
        Self {
            libraries: vec![
                "kernel32",
                "ws2_32",
                "winhttp",
                "mswsock",
                "bcrypt",
                "userenv",
                "ntdll",
                "advapi32",
                "dbghelp",
                "ole32",
                "oleaut32",
                "shell32",
                // Debug native-all archives retain Windows variant conversion
                // and WinRT error helpers even when optimized archives do not.
                "propsys",
                "runtimeobject",
                "crypt32",
                "secur32",
                "ncrypt",
                "iphlpapi",
                // sysinfo references retained by the native-all runtime archive.
                "pdh",
                "netapi32",
                "psapi",
                "powrprof",
                "d3d11",
                "dxgi",
                "user32",
                "gdi32",
                "ucrt",
                "msvcrt",
                "vcruntime",
            ],
            library_search_paths: vec![],
            system_scan_libs: vec![],
            nm_flags: vec![],
            stub_strategy: StubStrategy::Weak, // not used on Windows
            asm_label_extra_chars: vec![],
            unresolved_symbol_flags: vec![],
            disable_pie: false,
        }
    }

    /// Adjust Windows config for MinGW toolchain (GNU ABI instead of MSVC).
    pub fn windows_mingw() -> Self {
        Self {
            // Rust std + crate dependencies on MinGW require these system libs.
            // Matches what rustc normally passes for x86_64-pc-windows-gnu.
            libraries: vec![
                "kernel32",
                "ntdll",
                "userenv",
                "ws2_32",
                "winhttp",
                "mswsock",
                "dbghelp",
                "advapi32",
                "bcrypt",
                "ole32",
                "oleaut32",
                "shell32",
                "propsys",
                "runtimeobject",
                "synchronization",
                "crypt32",
                "secur32",
                "ncrypt",
                "iphlpapi",
                "pdh",
                "netapi32",
                "psapi",
                "powrprof",
                "d3d11",
                "dxgi",
                "user32",
                "gdi32",
                "dwmapi",
                "imm32",
                "uxtheme",
                "winmm",
                "shlwapi",
                // No explicit gcc_eh/gcc: the clang driver (llvm-mingw: compiler-rt +
                // libunwind) supplies its own runtime; libgcc does not exist there.
                "msvcrt",
                "mingwex",
                "mingw32",
            ],
            library_search_paths: vec![],
            system_scan_libs: vec![],
            nm_flags: vec![],
            stub_strategy: StubStrategy::Weak,
            asm_label_extra_chars: vec!['.', '$'],
            unresolved_symbol_flags: vec![
                "-Wl,--allow-multiple-definition",
                "-Wl,--no-fatal-warnings",
            ],
            disable_pie: false,
        }
    }

    /// Check if a symbol name is valid as an assembly label on this platform.
    pub fn is_valid_asm_label(&self, sym: &str) -> bool {
        !sym.is_empty()
            && sym
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || self.asm_label_extra_chars.contains(&c))
    }

    fn needs_asm_quoting(&self, sym: &str) -> bool {
        sym.chars().next().is_some_and(|c| c.is_ascii_digit())
            || sym
                .chars()
                .any(|c| !(c.is_ascii_alphanumeric() || c == '_' || self.asm_label_extra_chars.contains(&c)))
    }

    fn asm_symbol(&self, sym: &str) -> String {
        if !self.needs_asm_quoting(sym) {
            return sym.to_string();
        }

        let escaped = sym.replace('\\', "\\\\").replace('"', "\\\"");
        format!("\"{}\"", escaped)
    }

    /// Generate assembly stub for a symbol.
    pub fn generate_stub_asm(&self, sym: &str, ret_nil: &str) -> String {
        let sym = self.asm_symbol(sym);
        match self.stub_strategy {
            StubStrategy::WeakDefinition => {
                format!(".weak_definition {0}\n.globl {0}\n{0}:\n  {1}\n\n", sym, ret_nil)
            }
            StubStrategy::StrongWithAllowMultiple => {
                format!(".globl {0}\n{0}:\n  {1}\n\n", sym, ret_nil)
            }
            StubStrategy::Weak => {
                format!(".weak {0}\n{0}:\n  {1}\n\n", sym, ret_nil)
            }
        }
    }

    /// Generate assembly for a builtin trampoline (e.g., `___builtin_X` → `_X`).
    pub fn generate_builtin_trampoline_asm(&self, sym: &str, jmp_prefix: &str, real_fn: &str) -> String {
        let sym = self.asm_symbol(sym);
        let real_fn = self.asm_symbol(real_fn);
        match self.stub_strategy {
            StubStrategy::WeakDefinition => {
                format!(
                    ".weak_definition {0}\n.globl {0}\n{0}:\n  {1} {2}\n\n",
                    sym, jmp_prefix, real_fn
                )
            }
            StubStrategy::StrongWithAllowMultiple => {
                format!(".globl {0}\n{0}:\n  {1} {2}\n\n", sym, jmp_prefix, real_fn)
            }
            StubStrategy::Weak => {
                format!(".weak {0}\n{0}:\n  {1} {2}\n\n", sym, jmp_prefix, real_fn)
            }
        }
    }
}

/// Default libraries for standalone native binary linking.
/// Used by `NativeBinaryOptions` in `native_binary.rs`.
pub fn default_libraries_for_target(target: &Target) -> Vec<String> {
    match target.os {
        TargetOS::Linux => vec![
            "c".into(),
            "pthread".into(),
            "dl".into(),
            "m".into(),
            "gcc_s".into(),
            "simple_runtime".into(),
        ],
        TargetOS::MacOS => vec!["System".into(), "simple_runtime".into()],
        TargetOS::Windows if target.linker_flavor() == crate::target::LinkerFlavor::Gnu => {
            let mut libraries: Vec<String> = PlatformLinkConfig::windows_mingw().libraries
                .into_iter().map(String::from).collect();
            libraries.push("simple_runtime".into());
            libraries
        }
        TargetOS::Windows => {
            let mut libraries: Vec<String> = PlatformLinkConfig::windows().libraries
                .into_iter().map(String::from).collect();
            libraries.push("simple_runtime".into());
            libraries
        }
        TargetOS::FreeBSD => vec![
            "c".into(),
            "pthread".into(),
            "m".into(),
            "execinfo".into(),
            "simple_runtime".into(),
        ],
        _ => vec!["c".into()],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn standalone_windows_uses_crt_without_unix_libc() {
        for triple in ["x86_64-pc-windows-gnu", "x86_64-pc-windows-msvc"] {
            let libraries = default_libraries_for_target(&Target::parse(triple).unwrap());
            assert!(!libraries.iter().any(|library| library == "c"), "{triple}");
            assert!(libraries.iter().any(|library| library == "msvcrt"), "{triple}");
        }
        let linux = default_libraries_for_target(&Target::parse("x86_64-unknown-linux-gnu").unwrap());
        assert!(linux.iter().any(|library| library == "c"));
    }

    #[test]
    fn standalone_windows_gnu_covers_runtime_imports_for_each_architecture() {
        for triple in ["x86_64-pc-windows-gnu", "aarch64-pc-windows-gnu", "i686-pc-windows-gnu"] {
            let libraries = default_libraries_for_target(&Target::parse(triple).unwrap());
            for library in PlatformLinkConfig::windows_mingw().libraries {
                assert!(libraries.iter().any(|item| item == library), "{triple}: {library}");
            }
            assert_eq!(libraries.iter().filter(|item| *item == "simple_runtime").count(), 1);
        }
    }

    #[test]
    fn standalone_windows_msvc_covers_runtime_imports_for_each_architecture() {
        for triple in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
            let libraries = default_libraries_for_target(&Target::parse(triple).unwrap());
            for library in PlatformLinkConfig::windows().libraries {
                assert!(libraries.iter().any(|item| item == library), "{triple}: {library}");
            }
            assert_eq!(libraries.iter().filter(|item| *item == "simple_runtime").count(), 1);
        }
    }

    #[test]
    fn coff_links_do_not_tolerate_unresolved_symbols() {
        // ELF/Mach-O leave an undefined symbol as a NULL slot; both COFF lanes
        // fail the link instead, so the NULL-GOT preflight must defer to them.
        assert!(PlatformLinkConfig::linux().tolerates_unresolved_symbols());
        assert!(PlatformLinkConfig::freebsd().tolerates_unresolved_symbols());
        assert!(PlatformLinkConfig::macos().tolerates_unresolved_symbols());
        assert!(!PlatformLinkConfig::windows().tolerates_unresolved_symbols());
        assert!(!PlatformLinkConfig::windows_mingw().tolerates_unresolved_symbols());
    }

    #[test]
    fn linux_system_scan_libs_follow_target_arch() {
        let aarch64 = PlatformLinkConfig::linux_for_arch(TargetArch::Aarch64);
        assert!(aarch64.system_scan_libs.iter().all(|lib| lib.starts_with("/lib/aarch64-linux-gnu/")));
        assert!(aarch64.system_scan_libs.contains(&"/lib/aarch64-linux-gnu/libc.so.6"));
        let x86_64 = PlatformLinkConfig::linux_for_arch(TargetArch::X86_64);
        assert!(x86_64.system_scan_libs.contains(&"/lib/x86_64-linux-gnu/libc.so.6"));
    }

    #[test]
    fn trampoline_quotes_digit_start_target() {
        let config = PlatformLinkConfig::linux();
        let asm = config.generate_builtin_trampoline_asm(
            "rt_hashmap_new",
            "jmp",
            "01_unit__lib__nogc_async_mut__spec__rt_hashmap_new",
        );

        assert!(asm.contains("rt_hashmap_new:\n  jmp \"01_unit__lib__nogc_async_mut__spec__rt_hashmap_new\""));
    }

    #[test]
    fn stub_quotes_digit_start_symbol() {
        let config = PlatformLinkConfig::linux();
        let asm = config.generate_stub_asm("01_unit__entry", "retq");

        assert!(asm.contains(".weak \"01_unit__entry\""));
        assert!(asm.contains("\"01_unit__entry\":\n  retq"));
    }

    #[test]
    fn asm_label_validation_is_ascii_only() {
        let config = PlatformLinkConfig::linux();

        assert!(config.is_valid_asm_label("rt_hashmap_new"));
        assert!(!config.is_valid_asm_label("rt_hashmap_ñ"));
    }

    #[test]
    fn linux_links_static_llvm_transitive_libraries() {
        let config = PlatformLinkConfig::linux();

        for library in ["z", "zstd", "tinfo"] {
            assert!(config.libraries.contains(&library));
        }
    }

    #[test]
    fn windows_mingw_does_not_link_libgcc() {
        let config = PlatformLinkConfig::windows_mingw();
        assert!(!config.libraries.contains(&"gcc"));
        assert!(!config.libraries.contains(&"gcc_eh"));
    }

    #[test]
    fn windows_links_native_all_sysinfo_dependencies() {
        for config in [PlatformLinkConfig::windows(), PlatformLinkConfig::windows_mingw()] {
            for library in ["pdh", "netapi32", "psapi", "powrprof"] {
                assert!(config.libraries.contains(&library), "missing {library}");
            }
        }
    }
}
