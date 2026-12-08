# Domain Research — Cross-Platform Compiler & Runtime Binary Sharing

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Scope:** External systems engineering prior art for sharing compiler and runtime DSOs (`ELF`, `Mach-O`, `PE/COFF`) across concurrent CLI, worker, LSP, MCP, and orchestrator processes, minimizing copy-on-write relocation page faults (`Private_Dirty`) and startup latency, and enforcing ABI/hash admission without C++ ABI fragility.

---

## 1. Compiler Toolchain Binary Sharing Prior Art

| Toolchain | Shared Packaging Model | ABI / Versioning Strategy | Observed Tradeoffs & Lessons for Simple |
|---|---|---|---|
| **LLVM / Clang (`libLLVM.so`, `libclang-cpp.so`)** | Distro packages share one `libLLVM-<major>.so` + `libclang-cpp.so` across `clang`, `lld`, `clangd`, and `opt`. | Major-version SONAME (`libLLVM-19.so`), unstable C++ ABI across major releases; `libclang` C API (`libclang.so`) is stable. | Sharing cuts multi-tool disk footprint and resident PSS across `clang` + `clangd` + `lld`, but un-hidden C++ symbols inflate `.dynsym` and relocation tables, adding **50–100+ ms** cold startup overhead without `-fvisibility=hidden` and relocation compression (`DT_RELR`). |
| **Rust (`rustc` / `librustc_driver.so`)** | `rustc`, `rustdoc`, `clippy-driver`, and `rust-analyzer` proc-macro hosts link `librustc_driver-<hash>.so` + `libstd-<hash>.so`. | Content-hashed DSO filenames (`librustc_driver-<crate_hash>.so`) rather than semver stability for internal Rust ABI; stable C ABI only at proc-macro/plugin boundary. | Content-hashed SONAMEs / filenames prevent silent ABI skew when a minor compiler rebuild changes struct layouts or vtables. However, embedding host paths in hashes breaks reproducible builds unless normalized via prefix mapping. |
| **Go (`cmd/compile`, `cmd/link`, `gopls`)** | Historically monolithic static executables (`one-binary`), with optional `-buildmode=shared` / `-linkshared` on ELF. | Package export data + action IDs (`contentID`); `-linkshared` requires exact matching toolchain/package hashes (`shlibname`). | Static `one-binary` gives ~2 ms CLI startup and zero DSO search hazards, making it ideal for single-shot release distribution, whereas resident/multi-worker clusters (build workers + `gopls` + subtools) only avoid duplicated text RSS if they share pages via DSOs or a single multi-call binary. |
| **Swift / Apple Toolchains (`libswiftCore.dylib`, `dyld_shared_cache`)** | Mach-O DSOs with `@rpath`, `LC_DYLD_CHAINED_FIXUPS`, and `__DATA_CONST`. | `compatibility_version` + `current_version` + `@rpath/lib...dylib`; `dyld` page-in linking for chained fixups. | Splitting read-only-after-reloc pointer tables into `__DATA_CONST` and encoding fixups inline (`LC_DYLD_CHAINED_FIXUPS`) keeps startup fast and avoids dirtying pages that remain clean after binding. |

**Synthesis for Simple:** Because Simple compiles both the compiler (`libcompiler_*`) and `libsimple_rt_core` from a controlled in-tree DAG (`config/build/carbon_lib_packs.sdn`), Simple can combine **both** lessons:
1. Keep **static `one-binary`** as an equal first-class deployment mode for hermetic single-binary distribution and Phase 3 recovery.
2. For **shared-DSO mode** (`libcompiler_{front,hir,mir,codegen,driver}` + `libsimple_rt_core`), pair **OS-native ABI versioning** (`DT_SONAME` / `@rpath` / DLL `-v<abi>`) with **cryptographic `iface_digest` + `sha256` sidecar admission** (`.lib.sdn`) and a **C-ABI plugin boundary** (`simple_backend_plugin_v1.h`) for optional/cross-target backends.

---

## 2. Eliminating Copy-on-Write Relocation Faults (`Private_Dirty` vs `PSS`)

When 8–80 processes (`simple` + workers + `simple_mcp_server` + `simple_lsp_mcp_server` + `simple-orchestrator` + `buildrunner`) map the same DSOs:

- **Shared Clean vs Private Dirty:** Read-only `.text` and `.rodata` pages are mapped `MAP_PRIVATE` / read-only from the kernel page cache, contributing `Size / N` to each process's **PSS** (`Proportional Set Size`) and `0` to `Private_Dirty`.
- **Why Relocation Causes `Private_Dirty` Bloat:** Under ASLR/PIC, any pointer stored in writable data (vtable dispatch tables, static string/slice descriptors, function-pointer arrays, GOT entries) must be patched at load time by the dynamic linker (`ld.so` / `rtld` / `dyld` / `ntdll`). Every patched 4 KiB (or 16 KiB on Apple Silicon) page triggers a copy-on-write fault and becomes **per-process `Private_Dirty`** that is *never* shared across the 8–80 processes!
- **Four Complementary Techniques to Drive `Private_Dirty` Near Zero:**
  1. **`.data.rel.ro` + Full RELRO (`-Wl,-z,relro,-z,now` on ELF, `__DATA_CONST` on Mach-O, `.rdata` const-merging on PE/COFF):** Compiler/codegen places relocated-once constant tables (vtables, jump tables, immutable descriptor tables) into `.data.rel.ro` / `__DATA_CONST`. Full RELRO (`BIND_NOW`) resolves all relocations eagerly and calls `mprotect(..., PROT_READ)` before user code runs—eliminating lazy PLT/GOT writes and hardening against GOT hijacking. (Note: while RELRO pages still undergo COW during `ld.so` patching in separate processes unless prelinked/shared-cached, moving non-constant writable globals out of `.data.rel.ro` prevents runtime writes from dirtying adjacent pages, and pairing with `DT_RELR` / visibility cuts the *count* of relocated pages drastically.)
  2. **Symbol Visibility Hygiene (`-fvisibility=hidden` + explicit export lists / `--version-script` / `-exported_symbols_list`):** Hiding internal compiler symbols prevents them from entering `.dynsym` / `.got.plt`, converting inter-TU calls inside a single pack (e.g., inside `libcompiler_hir`) from indirect GOT/PLT calls into direct PC-relative calls with **zero** dynamic relocations.
  3. **`-Bsymbolic` / `-Bsymbolic-functions` (ELF) and Two-Level Namespace (Mach-O):** On ELF, global symbol interposition forces calls between exported functions inside the *same* DSO to go through the PLT/GOT (creating extra relocations and GOT pages). `-Wl,-Bsymbolic-functions` (or `-Wl,-Bsymbolic` when pack-internal data symbols need no interposition) binds intra-DSO references at link time, eliminating intra-pack PLT stubs and `.got.plt` entries. Mach-O's default two-level namespace already avoids flat interposition.
  4. **Packed Relative Relocations (`DT_RELR` / `SHT_RELR` via `-Wl,--pack-dyn-relocs=relr` in LLD or `-Wl,-z,pack-relative-relocs` in GNU ld; `LC_DYLD_CHAINED_FIXUPS` on Mach-O):** Replaces 24-byte `Elf64_Rela` relative relocation records (`R_X86_64_RELATIVE`, `R_AARCH64_RELATIVE`) with bitmaps/run-lengths (~95% smaller relocation tables), reducing file size, page-cache pressure, and `ld.so` startup time.

---

## 3. Cross-Platform Loader, Search-Path & ABI Rules

| Platform | Loader / Format | Versioning & Runpath | Key Pitfalls & Mitigations |
|---|---|---|---|
| **Linux (`ld.so`, glibc/musl)** | ELF64 (`lib<pack>.so.<abi_major>`) | `DT_SONAME` (`libcompiler_front.so.1`), `DT_RUNPATH` (`$ORIGIN:$ORIGIN/../lib/simple/<triple>`), `-Wl,--enable-new-dtags` | Avoid `LD_LIBRARY_PATH` leaks in wrappers; use `$ORIGIN` + pinned sidecar SHA-256 verification. Guard `dlopen` with `RTLD_NOW \| RTLD_LOCAL` and `pthread_atfork` state reset for forked workers. Use `DT_RELR` where glibc >= 2.36 / LLD supports it, with automatic fallback when targeting older sysroots. |
| **FreeBSD (`rtld` / `ld-elf.so.1`)** | ELF64 (`lib<pack>.so.<abi_major>`) | `DT_SONAME`, `-Wl,-z,origin -Wl,-rpath,$ORIGIN:$ORIGIN/../lib/simple/<triple>`, `-Wl,-z,relro,-z,now` | FreeBSD `rtld` requires `-Wl,-z,origin` (or `--enable-new-dtags` / explicit origin flag) on older toolchains for `$ORIGIN` expansion; supports `DT_RELR` in FreeBSD 14+. Verify via `scripts/check/check-freebsd-bootstrap-qemu.shs`. |
| **macOS (`dyld`)** | Mach-O (`lib<pack>.<abi_major>.dylib`) | `-install_name @rpath/lib<pack>.<abi_major>.dylib`, `-compatibility_version <maj>.<min>.0`, `-rpath @loader_path`, `-rpath @executable_path/../lib/simple/<triple>` | **Code signing / AMFI vnode cache:** Never mutate a mapped `.dylib` in place; stage to temp, `codesign -s - --force`, then atomic `rename`. Prefer `LC_DYLD_CHAINED_FIXUPS` (macOS 12+) and `__DATA_CONST`. Avoid `-Wl,-undefined,dynamic_lookup` on compiler packs so missing symbols fail at link time rather than at first call. |
| **Windows MSVC & MinGW (`ntdll.dll`)** | PE/COFF (`<pack>-v<abi_major>.dll` + import lib `.lib` / `.dll.a`) | No ELF SONAME; major ABI embedded in DLL filename (`compiler_front-v1.dll`) + `IMAGE_FILE_HEADER` / PE `.edata` + `.lib.sdn` sidecar | **1. Import libraries required:** PE linkers (`lld-link`, `link.exe`, MinGW `ld`) require `.lib` / `.dll.a` import libraries generated at DLL link time (`--out-implib` / `/IMPLIB:`).<br>**2. CRT/Allocator boundary:** Never mix `msvc` and `mingw` CRT heaps across a DLL boundary; keep `libsimple_rt_core` as the single allocator/runtime owner (`rt_malloc`/`rt_free`) and pass opaque handles or `simple_backend_owned_buffer_v1`-style release callbacks across C ABI boundaries.<br>**3. DLL hijacking & Loader Lock:** Load dynamic plugins via `LoadLibraryExW(..., LOAD_LIBRARY_SEARCH_APPLICATION_DIR \| LOAD_LIBRARY_SEARCH_USER_DIRS)` (after `AddDllDirectory`) instead of bare `LoadLibraryW` (which searches CWD), and never run `LoadLibrary`/`dlopen` or runtime initialization inside `DllMain`. |

---

## 4. Transitive Dependency Admission & Startup Performance

1. **Why Top-Level Hashing Alone Is Insufficient:** Linux `dynlib_admit_exact_v1` seals and hashes `/proc/self/fd/<fd>` for a single `.so`. However, `ld.so` resolves `DT_NEEDED` edges (e.g., `libcompiler_driver.so` -> `libcompiler_codegen.so` -> `libsimple_rt_core.so`) using filesystem paths (`DT_RUNPATH` / search order). If an attacker or stale build overwrites a transitive dependency in place, `dlopen` would map unverified bytes.
   - **Remedy:** Content-addressed/versioned directory layout + transitive closure verification against `.lib.sdn` manifests (and read-only permissions / atomic rename publication, never in-place overwrite).
2. **Amortizing Warm Startup Hashing:** As observed locally in `making_simple_competitive_with_go_native_builds_2026-12-07.md` §2, hashing ~38 MB of loaded DSOs on every short-lived CLI invocation takes **~20 ms**—which exceeds Go's entire compile step (11 ms)!
   - **Solution:**
     - **Resident tools (`simple_mcp_server`, `simple_lsp_mcp_server`, `buildrunner`, `simple-orchestrator`, warm workers):** Perform full SHA-256 verification **once** at process startup or generation pin, and revalidate cheaply using `(dev, ino, mtime_ns, size)` stat witnesses before re-hashing.
     - **Short-lived `simple` CLI:** Keep `simple` either statically linked (`one-binary` release) OR verify DSOs via a **kernel-pinned/build-admitted manifest cache** (checking `stat` `(dev, ino, size, mtime_ns)` + immutable `lib/simple/<triple>/pack_manifest.sdn` generation digest, falling back to full SHA-256 only on `SIMPLE_STRICT_DSO_VERIFY=1` or stat mismatch).

---

## 5. External References (from `search_web` & Standards)

- MaskRay / LLVM LLD: *Relocation Read-Only (RELRO)*, *`DT_RELR` / `SHT_RELR` packed relative relocations* (`--pack-dyn-relocs=relr`, `-z pack-relative-relocs`), `-Bsymbolic-functions`, `-fvisibility=hidden`
- FreeBSD `rtld(1)` & ELF `DT_RELR` / `$ORIGIN` / `DF_BIND_NOW` specifications
- Apple `dyld` (`LC_DYLD_CHAINED_FIXUPS`, `__DATA_CONST`, `@rpath`, `@loader_path`, AMFI signature rules)
- Microsoft Win32 DLL Best Practices (`DllMain` Loader Lock restrictions, `LoadLibraryEx` `LOAD_LIBRARY_SEARCH_APPLICATION_DIR`, `AddDllDirectory`, CRT heap isolation)
- `rustc` (`librustc_driver`) and LLVM (`libLLVM` / `libclang`) shared-library packaging and ABI-isolation case studies
