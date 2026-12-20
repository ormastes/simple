# Detail Design — Carbon Compiler & Tooling Binary Sharing (v1)

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Architecture:** [carbon_compiler_binary_sharing.md](../../../04_architecture/compiler/carbon_compiler_binary_sharing.md)  
**Feature Requirements:** [carbon_compiler_binary_sharing.md](../../../02_requirements/feature/carbon_compiler_binary_sharing.md)  
**NFR Requirements:** [carbon_compiler_binary_sharing.md](../../../02_requirements/nfr/carbon_compiler_binary_sharing.md)  
**Target Sources:** `src/compiler/00.common/build_mode_resolver.spl`, `src/compiler/00.common/data/node_lifecycle_contracts.spl` (read-only consumer of `phase_cell_*_v1`), `src/compiler/80.driver/libver/{identity,naming,sidecar,admit,cache,pack_plan}.spl`, `src/compiler/80.driver/driver_build/{library_unit_dynlib_v1,library_unit_link_v1,aspect_pack_emitter_v1}.spl`, `src/compiler/70.backend/linker/{link_engine_external.spl,object_handoff_link_bridge_v1.spl,elf/elf_exec_writer.spl,elf/shared_object.spl,_LinkerWrapper/shared_linking.spl}`, `src/compiler/70.backend/backend/runtime_compiler.spl`, `src/compiler/80.driver/{driver_aot_native_output,driver_aot_optional_packaging_v1}.spl`, `src/app/io/_CliCompile/compile_targets.spl`, `src/app/cli/{main.spl,_CliMain/main_and_help.spl,startup_aspect_packs.spl}`, `src/compositions/core_host_slim/app/cli/startup_aspect_packs.spl`, `src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl`, `src/runtime/runtime_dynload.c`

---

## 1. SDN Configuration & Manifest Schemas

All new configuration, manifest, and receipt formats use **SDN** (JSON is reserved exclusively for existing MCP/LSP stdio wire protocols and `--version --json`).

### 1.1 `simple.sdn` Profile Extension (`host_components` + `app_libraries`, aligned 1:1 with `BP-W4B` §3)

Extends `build_mode_resolver.spl` (`ProjectProfileOverrideV1` / `ResolvedNativeBuildModeV1`) using the exact `making_simple_competitive_with_go_native_builds_2026-12-07.md` §3 profile schema (`host_components.{scv,frontend,backend,linker}` + additive `runtime` for `libsimple_rt_core`, alongside `app_libraries.{core,extensions,overrides}`), while keeping `backend`, `linker`, `link_strategy`, and `library_mode` orthogonal:

```sdn
# simple.sdn (aligned 1:1 with making_simple_competitive_with_go_native_builds_2026-12-07.md §3 + additive runtime)
profiles:
    dev:
        backend: auto
        linker: auto
        link_strategy: auto
        required_debug: line_tables
        host_components:
            scv: static          # static | shared | auto
            frontend: shared     # binds libcompiler_front + libcompiler_hir
            backend: shared      # binds libcompiler_mir + libcompiler_codegen + libcompiler_interp
            linker: shared       # binds linker slice in libcompiler_codegen
            runtime: shared      # additive: binds libsimple_rt_core
        app_libraries:
            core: static
            extensions: static
            overrides:
                graphics: shared
    release:
        backend: llvm
        linker: native_prefer_mold
        host_components:
            scv: static
            frontend: static     # one-binary release CLI default; override to shared for cluster installs
            backend: static
            linker: static
            runtime: static
```

**Resolution Precedence (`preset -> project -> target -> env -> cli`):**
- New env var: `SIMPLE_HOST_COMPONENTS` (comma-separated `frontend=shared,backend=shared,runtime=shared` or scalar `shared|static|auto`).
- New CLI flags: `--host-components=<static|shared|auto>` and `--p4-link-mode=one-binary|dynload` (`phase4.shs` unlocked for Phase 4 `W8`; Phase 3 `G-P3-HOST` stays `one-binary`).
- `build_mode_explain_sdn_v1` emits both requested and effective `host_components.*` plus `fallback_reason`.

### 1.2 Shared Pack Install Manifest (`lib/simple/{triple}/pack_manifest.sdn`, additive on `libver_publish_manifest`)

Extends `src/compiler/80.driver/libver/cache.spl` (`libver_publish_manifest` `AC-10`, `LibPublishEntry`) and `LibIdentity` (`identity.spl`) rather than creating a parallel manifest/refusal schema. All refusal diagnostics inside `src/compiler/80.driver/libver/` remain strictly typed in `LibRefusal` (zero `Any`, zero bare strings per `AC-8`). Published atomically at the end of `build-carbon-libs.shs --build --shared` or `phase4.shs --p4-link-mode=dynload`:

```sdn
schema: "simple.carbon-pack-manifest/v1"
generation_id: "gen-20261208-718fe35b"
triple: "x86_64-unknown-linux-gnu"
abi_flavor: "elf-gnu"          # elf-gnu | macho-darwin | pe-mingw | pe-msvc
tier: "generic"
profile: "release"
rt_core_pack:
    name: "simple_rt_core"
    soname: "libsimple_rt_core.so.1"
    filename: "libsimple_rt_core-1.0.0-x86_64-unknown-linux-gnu-generic.so"
    import_lib: ""             # ".lib" or ".dll.a" on Windows; empty on POSIX
    sha256: "e3b0c442..."
    byte_len: 1482912
    dev: 66306
    ino: 9812341
    mtime_ns: 1796701200000000000

packs |name, semver, abi_major, abi_minor, filename, soname, import_lib, iface_digest, sha256, byte_len, dev, ino, mtime_ns, deps|
    compiler_front, 1.1.0, 1, 1, libcompiler_front-1.1.0-x86_64-unknown-linux-gnu-generic.so, libcompiler_front.so.1, "", "a1b2...", "c3d4...", 4120576, 66306, 9812342, 1796701200000000000, simple_rt_core
    compiler_hir, 1.0.0, 1, 0, libcompiler_hir-1.0.0-x86_64-unknown-linux-gnu-generic.so, libcompiler_hir.so.1, "", "e5f6...", "0123...", 5242880, 66306, 9812343, 1796701200000000000, compiler_front+simple_rt_core
    compiler_mir, 1.3.0, 1, 3, libcompiler_mir-1.3.0-x86_64-unknown-linux-gnu-generic.so, libcompiler_mir.so.1, "", "789a...", "bcde...", 3801088, 66306, 9812344, 1796701200000000000, compiler_hir+compiler_front+simple_rt_core
    compiler_codegen, 1.2.0, 1, 2, libcompiler_codegen-1.2.0-x86_64-unknown-linux-gnu-generic.so, libcompiler_codegen.so.1, "", "f012...", "3456...", 14680064, 66306, 9812345, 1796701200000000000, compiler_mir+compiler_hir+compiler_front+simple_rt_core
    compiler_interp, 1.0.0, 1, 0, libcompiler_interp-1.0.0-x86_64-unknown-linux-gnu-generic.so, libcompiler_interp.so.1, "", "7890...", "abcd...", 2097152, 66306, 9812346, 1796701200000000000, compiler_mir+compiler_hir+compiler_front+simple_rt_core
    compiler_driver, 1.6.0, 1, 5, libcompiler_driver-1.6.0-x86_64-unknown-linux-gnu-generic.so, libcompiler_driver.so.1, "", "ef01...", "2345...", 6291456, 66306, 9812347, 1796701200000000000, compiler_codegen+compiler_interp+compiler_mir+compiler_hir+compiler_front+simple_rt_core
```

### 1.3 Aspect-Pack Build Receipt (`<output>.aspk.lib.sdn`)

```sdn
schema: "simple.aspect-pack-receipt/v1"
output: "build/native/app"
build_mode: "dynload"
automatic_pack_count: 1
aspects_declared: 3
pack_path: "build/native/app.aspk"
smf_section_embedded: true
pack_sha256: "9f86d081..."
iface_digest: "4b227777..."
```

---

## 2. Startup Path & Hot DSO Resolution Sequence

### 2.1 Fast-Path Startup (`simple --version`, `--help`)
1. OS loader maps only the thin executable (`~150 KiB`) + `libsimple_rt_core` (`~1.4 MiB`, shared across all tools).
2. `src/app/cli/main.spl` (`cli_is_version_json_args` / `cli_static_fast_path_kind`) runs before any `libcompiler_*` pack is opened via `dlopen` / `LoadLibraryExW`, and before `apply_startup_aspect_packs()` runs.
3. Target latency: **<= 3.0 ms p50**, **<= 4.5 ms p95**.

### 2.2 Compile / Daemon Hot Load & Verification Path

```mermaid
sequenceDiagram
    participant Caller as "Tool Process (simple / mcp / lsp / buildrunner)"
    participant Guard as "PackAdmitGateV1 (libver + dynlib_exact_admission_v1)"
    participant FS as "lib/simple/{triple}/pack_manifest.sdn"
    participant OS as "OS Dynamic Linker (ld.so / rtld / dyld / ntdll)"

    Caller->>Guard: "admit_pack_closure(required_packs, strict_mode)"
    Guard->>FS: "open_no_follow + read pack_manifest.sdn"
    Guard->>Guard: "check triple, abi_flavor, abi_window=1"
    alt "Daemon startup OR strict_mode=1 OR stat witness miss"
        loop "Topological order: rt_core -> front -> hir -> ..."
            Guard->>OS: "open snapshot fd / regular file, compute SHA-256"
            Guard->>Guard: "verify actual_sha256 == manifest.sha256"
        end
    else "Short-lived CLI warm hit"
        loop "Topological order"
            Guard->>OS: "fstat(path): verify dev, ino, byte_len, mtime_ns"
        end
    end
    alt "Any mismatch / missing / tampered"
        Guard-->>Caller: "Err(LibRefusal::HashMismatch | AbiMajorMismatch) - FAIL CLOSED"
    else "All packs admitted"
        Guard->>OS: "dlopen(RTLD_NOW | RTLD_LOCAL) or LoadLibraryExW(LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_DEFAULT_DIRS)"
        Guard-->>Caller: "Ok(AdmittedPackGenerationV1(generation_id, handles))"
    end
```

### 2.3 Worker Generation Pinning (`phase_cell_*_v1` & `ProviderPinLeaseV1`)
- `buildrunner/compiler_service_adapter.spl` and `lsp_query_owned_process_v1.spl` bind `pack_generation_id` via the existing write-once readiness cells (`phase_cell_declare_v1`, `phase_cell_publish_v1`, `phase_cell_await_v1` in `src/compiler/00.common/data/node_lifecycle_contracts.spl`) and `ProviderPinLeaseV1` (`immutable_views_async_init_revisions_2026-11-13.md`, `REQ-MEM-004`, `REQ-MEM-008`)—never a second state machine.
- When a pooled worker receives a `CompilerServiceRequestV1` whose `pack_generation_id` differs from its pinned `AdmittedPackGenerationV1.generation_id`, the worker refuses with `PACK_GENERATION_MISMATCH`, retires its `ProviderPinLeaseV1`, and exits cleanly so the coordinator spawns a fresh worker against the new immutable `pack_manifest.sdn`.

---

## 3. Relocation-Fault (`Private_Dirty`) & Visibility Hygiene

To achieve `Private_Dirty <= 2.5 MiB` per process and `Shared_Clean >= 85%` across 8–80 concurrent processes:

### 3.1 Codegen & Linker Flags by Platform

In `src/compiler/80.driver/driver_build/library_unit_dynlib_v1.spl` (`library_unit_dynlib_link_flags_v1`) and `src/compiler/70.backend/linker/_LinkerWrapper/shared_linking.spl`:

| Platform | Required Shared Pack Link Flags | Mechanism & Impact |
|---|---|---|
| **Linux (ELF)** | `-shared -fPIC -fvisibility=hidden -Wl,--version-script=<pack>.ver -Wl,-Bsymbolic-functions -Wl,-z,relro -Wl,-z,now -Wl,--pack-dyn-relocs=relr -Wl,-soname,<soname> -Wl,-rpath,$ORIGIN:$ORIGIN/../lib/simple/<triple> -Wl,--enable-new-dtags` | Moves constant pointer tables to `.data.rel.ro`, seals GOT + `.data.rel.ro` read-only before `main`, binds intra-pack calls directly (`-Bsymbolic-functions`), hides internal symbols (`-fvisibility=hidden`), and compresses `R_*_RELATIVE` by ~95% (`DT_RELR`). Falls back from `--pack-dyn-relocs=relr` only if `BuildModeCapabilityV1.dt_relr_supported == "false"` (glibc < 2.36 / GNU ld < 2.38). |
| **FreeBSD (ELF)** | `-shared -fPIC -fvisibility=hidden -Wl,--version-script=<pack>.ver -Wl,-Bsymbolic-functions -Wl,-z,relro -Wl,-z,now -Wl,-z,origin -Wl,-soname,<soname> -Wl,-rpath,$ORIGIN:$ORIGIN/../lib/simple/<triple>` (+ `--pack-dyn-relocs=relr` on FreeBSD >= 14) | Explicit `-Wl,-z,origin` ensures `rtld` expands `$ORIGIN` reliably. |
| **macOS (Mach-O)** | `-dynamiclib -fPIC -fvisibility=hidden -Wl,-exported_symbols_list,<pack>.exp -Wl,-install_name,@rpath/<soname> -Wl,-compatibility_version,<maj>.<min>.0 -Wl,-current_version,<maj>.<min>.<patch> -Wl,-fixup_chains -Wl,-rpath,@loader_path -Wl,-rpath,@executable_path/../lib/simple/<triple>` | Two-level namespace avoids flat interposition; `LC_DYLD_CHAINED_FIXUPS` + `__DATA_CONST` minimize dirty pages; drops `-Wl,-undefined,dynamic_lookup` for compiler packs so link-time symbol errors fail immediately. |
| **Windows MinGW (PE)** | `-shared -fvisibility=hidden -Wl,--out-implib,<pack>.dll.a -Wl,--exclude-all-symbols <pack>.def -Wl,--nxcompat -Wl,--dynamicbase` | Generates `.dll.a` import library, strips unintended auto-exports via `--exclude-all-symbols` + explicit `<pack>.def` (never `--export-all-symbols=0`, which GNU ld/lld reject as `--export-all-symbols` is boolean), preserves ASLR (`/DYNAMICBASE`), links against `libsimple_rt_core.dll.a`. |
| **Windows MSVC (PE)** | `/DLL /IMPLIB:<pack>.lib /DEF:<pack>.def /NXCOMPAT /DYNAMICBASE /OPT:REF /OPT:ICF` | Generates `.lib` import library, uses `.rdata` const-merging (`/OPT:ICF`), links against `simple_rt_core.lib` (single UCRT heap owner). |

### 3.2 `.data.rel.ro` Promotion in Simple Codegen & ELF/PE Linkers
- Read-only constant dispatch tables, static string-slice headers, and vtable structs emitted by `70.backend` (LLVM + Cranelift) MUST emit into `.data.rel.ro` (ELF) / `__DATA_CONST,__const` (Mach-O) / `.rdata` (PE) rather than `.data`.
- `src/compiler/80.driver/smf_elf_parser.spl` already promotes `.data.rel.ro*` sections; for internal ELF image emission, `src/compiler/70.backend/linker/elf/elf_exec_writer.spl` (`PT_GNU_RELRO`) and `src/compiler/70.backend/linker/elf/shared_object.spl` (`ET_DYN` reader) are updated alongside external linkers (`src/compiler/70.backend/linker/link_engine_external.spl`, `src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl`, `src/compiler/70.backend/linker/_LinkerWrapper/shared_linking.spl`, `src/compiler/70.backend/linker/mold.spl`, `src/compiler/70.backend/linker/lld_sffi.spl`) to keep `PT_GNU_RELRO` page-aligned (`4096` on x86_64, `16384` on aarch64) so `mprotect(PROT_READ)` does not straddle writable `.data` variables on the same page (which would force COW `Private_Dirty`!). Shared-pack link jobs consume `LinkerTransportPlanV1` (`external_paths` / `PinnedFileRange`) from `src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl` (PR #15374) rather than introducing a separate object queue.
- Remove `-Wl,--export-dynamic` from `library_unit_exec_rpath_flags_v1` (`library_unit_dynlib_v1.spl:425,431`) for normal consumers; use a minimal dynamic export list only when hosting legacy C-symbol plugins.

---

## 4. `libsimple_rt_core` Split & Cross-Platform Allocator Boundary

### 4.1 `libsimple_rt_core` Pack Scope & Single Global-State Boundary (`runtime_compiler.spl`)
- `runtime_minimal_console_c_sources_v1()` (`runtime_compiler.spl:1321-1328`) defines the C source set for `libsimple_rt_core` (omitting `runtime_glfw`, `sdl2`, `sdl3`, `audio`, `renderdoc`, `directx_core`, `rocm`, `framebuffer`, `font`, `image`, `hosted_cocoa`, `hosted_win32`).
- **Explicit boundary decision (`carbon_lib_packs.sdn:10-16,37`):** Because `compiler_front` depends on `simple_common+simple_nogc_sync_mut+simple_nogc_async_mut` and `src/lib` currently retains bidirectional SCCs among those packs, `libsimple_rt_core.{so,dylib,dll}` MUST bundle those C runtime objects together with `simple_common`, `simple_nogc_sync_immut`, `simple_nogc_async_immut`, `simple_nogc_sync_mut`, `simple_nogc_async_mut`, and `simple_nogc_noalloc` as **one shared DSO**. They MUST NEVER be statically archived (`.a`) into individual `libcompiler_*.{so,dylib,dll}` packs—static duplication would create split copies of process-global state such as `_dynlib_snapshot_registry_descriptors_v1` (`src/lib/nogc_sync_mut/sffi/dynlib_snapshot_registry_v1.spl:19`), `_g_build_trace_state` (`src/compiler/80.driver/driver_log_helpers.spl:48`), and `rt_core_register_immortal_ptr`.
- On **Windows (MinGW & MSVC)**:
  - `libsimple_rt_core` exports `rt_malloc`, `rt_realloc`, `rt_free`, `rt_core_register_immortal_ptr`, `rt_bytes_from_raw`, `spl_backend_plugin_*`, and the `simple_common`/`simple_nogc_*` pack entry symbols.
  - All `libcompiler_*.dll` packs and host executables import these from `simple_rt_core-v1.dll`, ensuring **one** heap and **one** `immortal_registry` / snapshot registry across every DLL boundary.
  - `DllMain` is restricted to `return TRUE;` (zero allocations, zero `LoadLibrary`, zero locks).
  - Dynamic plugin loading in `src/runtime/runtime_dynload.c` and `src/runtime/runtime_backend_plugin.c` replaces bare `LoadLibraryW(path)` with `LoadLibraryExW(wide_path, NULL, LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_DEFAULT_DIRS)` for full-path DLLs (searching the DLL's own directory for `simple_rt_core-v1.dll` without searching CWD), or pairs `AddDllDirectory(wide_pack_dir)` before `LoadLibraryExW(..., LOAD_LIBRARY_SEARCH_APPLICATION_DIR | LOAD_LIBRARY_SEARCH_USER_DIRS)` when loading from an explicit pack directory (`LOAD_LIBRARY_SEARCH_USER_DIRS` has no effect unless directories are registered via `AddDllDirectory`).

---

## 5. Resolving `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`

### 5.1 Producer Pipeline (new `aspect_pack_emitter_v1.spl` + `driver_aot_native_output.spl` & `driver_aot_optional_packaging_v1.spl`)
1. During `CompilerDriver.compile_to_native`, collect active `@advice` / aspect declarations and woven rules from the verified AOP modules: `src/compiler/10.frontend/aspect_registry.spl` (`AspectDeclarationRowV2`, `AspectDeclarationInventoryV2`), `src/compiler/10.frontend/core/aop.spl` (`WeavingConfig`, `WeavingRule`), `src/compiler/35.semantics/aspect_validation.spl`, `src/compiler/50.mir/mir_aop_injection.spl`, and `src/compiler/90.tools/aop.spl` (bridged via cache-contract types in `src/compiler/00.common/cache_contract/aspect_decl_section_v1.spl` and `src/compiler/00.common/cache_contract/directory_aspect_projection_v2.spl`).
2. When `build_mode == "dynload"` (or `--p4-link-mode=dynload`), invoke the new emitter module `src/compiler/80.driver/driver_build/aspect_pack_emitter_v1.spl`:
   - **Case A (`aspects.len() > 0`):** Build `SMFAPK1` container bytes via `std.common.aspect_pack`, write `<output>.aspk` atomically (and embed `.aspect_pack` via `SmfWriter.add_aspect_pack_section` for `.smf` outputs), write `<output>.aspk.lib.sdn` with `pack_sha256` and `iface_digest`, and pass `automatic_pack_count = 1`.
   - **Case B (`aspects.len() == 0`):** Write `<output>.aspk.lib.sdn` with `aspects_declared: 0`, `automatic_pack_count: 0`, `status: "no-aspects-declared"`, and suppress `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED` once the producer receipt is verified!
   - Keep `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED` strictly as a fail-visible warning **only** if aspect metadata existed (`aspects.len() > 0`) and emission was skipped or disabled.
3. On load (`startup_aspect_packs.spl` + `aspect_pack_section.spl`):
   - Verify `<output>.aspk.lib.sdn` `pack_sha256` before calling `apk_open_pack_v1` / `smf_validate_optional_aspect_pack`.
   - On mismatch or truncation, fail closed with exit code `1` and rollback all registered packs in reverse order (existing transaction logic in `startup_load_aspect_packs`).

---

## 6. Cross-Platform `dynlib_exact_admission_v1` Extension

Extend `src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl` beyond Linux:

| Platform | Snapshot / Pinning Mechanism | Pre-Load Integrity Check | Loader Call |
|---|---|---|---|
| **Linux** | `spl_dynlib_snapshot_linux(path)` + monotonic `fcntl(F_DUPFD_CLOEXEC, floor)` | SHA-256 over `/proc/self/fd/<fd>` (or stat witness for CLI warm hit) + transitive `pack_manifest.sdn` check | `dlopen("/proc/self/fd/<fd>", RTLD_NOW \| RTLD_LOCAL)` |
| **FreeBSD** | `open(path, O_RDONLY \| O_CLOEXEC \| O_NOFOLLOW)` + `fstat` `(st_dev, st_ino, st_size, st_mtim)` | SHA-256 over fd + post-open `fstat` inode match | `fdlopen(fd, RTLD_NOW \| RTLD_LOCAL)` (FreeBSD native `fdlopen`!) |
| **macOS** | Private read-only `0555` staging or verified `lib/simple/<triple>/` path + `codesign -v` | SHA-256 over `O_NOFOLLOW` fd + Mach-O `CDHash`/slice check (`darwin_runtime_artifact_error_v1`) | `dlopen(path, RTLD_NOW \| RTLD_LOCAL)` |
| **Windows** | `CreateFileW(GENERIC_READ, FILE_SHARE_READ, OPEN_EXISTING)` handle held open during hash + load | SHA-256 over opened handle + PE `IMAGE_NT_HEADERS` machine/ABI check (`mingw` vs `msvc`) | `AddDllDirectory(pack_dir)` + `LoadLibraryExW(path, NULL, LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR \| LOAD_LIBRARY_SEARCH_DEFAULT_DIRS \| LOAD_LIBRARY_SEARCH_USER_DIRS)` |

Note that FreeBSD natively provides `fdlopen(int fd, int mode)`, giving it the exact same fd-pinned TOCTOU protection as Linux `/proc/self/fd/<fd>`!

---

## 7. Explicit Quantitative Targets & Verification Oracles

| Target ID | Metric | Target | Oracle / Tool |
|---|---|---|---|
| `TGT-START-01` | `simple --version --json` p50 / p95 (shared `rt_core`) | `<= 3.0 ms` / `<= 4.5 ms` | 30 alternating runs (`hyperfine` / monotonic timer) |
| `TGT-START-02` | `simple` compile startup w/ `pack_manifest.sdn` (stat hit) | `<= 5.0 ms` | `PhaseSpanTrackerV1` startup span |
| `TGT-MEM-01` | `Private_Dirty` across `libcompiler_*` + `libsimple_rt_core` per process | `<= 2.5 MiB` | `awk '/Pss:|Private_Dirty:|Shared_Clean:/' /proc/<pid>/smaps_rollup` |
| `TGT-MEM-02` | `Shared_Clean` share of mapped DSO text/rodata | `>= 85%` | Linux `/proc/<pid>/smaps`, macOS `vmmap -summary` |
| `TGT-MEM-03` | 8-worker parallel compile PSS per worker (compiler+RT DSOs) | `<= 18 MiB / worker` | 8-process simultaneous compile snapshot |
| `TGT-MEM-04` | 80-process concurrent cluster (`simple` + LSP + MCP + workers + orchestrator) total shared-DSO footprint | `<= 450 MiB` | Multi-process PSS aggregator |
| `TGT-LINK-01` | Body-only edit in `compiler_codegen` incremental rebuild | 1 DSO relink (`libcompiler_codegen`), `0` downstream tool relinks | `build-carbon-libs.shs --plan` + timing |
| `TGT-CLOS-01` | Slim-core static closure ratchet | `default_composition <= 26`, `cli_main <= 1669` | `slim_core_closure_ratchet_spec.spl` |
