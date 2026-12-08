# Architecture — Carbon Compiler & Tooling Binary Sharing

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Status:** Approved Architecture (aligned with `config/build/carbon_lib_packs.sdn` and `src/compositions/core_host_slim`)  
**Feature Requirements:** [carbon_compiler_binary_sharing.md](../../02_requirements/feature/carbon_compiler_binary_sharing.md)  
**NFR Requirements:** [carbon_compiler_binary_sharing.md](../../02_requirements/nfr/carbon_compiler_binary_sharing.md)  
**Companion Design:** [carbon_compiler_binary_sharing_design_v1.md](../../05_design/compiler/perf/carbon_compiler_binary_sharing_design_v1.md)

---

## 1. Architectural Goals & Core Invariants

1. **1:1 Carbon Pack DSO Graph:** Package the compiler layers from `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`) as versioned shared libraries (`libcompiler_front`, `libcompiler_hir`, `libcompiler_mir`, `libcompiler_codegen`, `libcompiler_interp`, `libcompiler_driver`) layered over a single shared **`libsimple_rt_core`** DSO (`runtime_minimal_console_c_sources_v1()` + `simple_common` + `simple_nogc_{sync,async}_{immut,mut}` + `simple_nogc_noalloc`).
2. **Strict Orthogonality & Existing-Plan Alignment (`R01..R10`, `W0..W8`, `BP-W4B`, `AC-1..AC-17`):**
   - **Bootstrap phase separation (`phase3_first_dynlib_architecture_bootstrap_2026-11-18.md`):** `R01..R04` are preserved verbatim—Phase 3 (`G-P3-HOST`) remains host-only static `one-binary` (`dev`) plus `G-DYN-ONE` (`simple_backend_plugin_v1`). Shared compiler-pack DSOs (`libcompiler_*` + `libsimple_rt_core`) execute strictly in Phase 4 (`W8`, `--p4-link-mode=dynload`, `G-P4-DEBUG` / `G-P4-RELEASE`) and Stage-5 tools (`phase4_whole_libraries_cli_shared_build_2026-10-27.md`).
   - **Profile & build-perf alignment (`BP-W4B` §3):** `host_components.{scv,frontend,backend,linker}` (from `making_simple_competitive_with_go_native_builds_2026-12-07.md` §3, plus additive `runtime` for `libsimple_rt_core`) controls how the 6 toolchain binaries bind compiler/runtime packs, keeping `app_libraries.{core,extensions,overrides}` and `driver_library_mode_resolution_v1.spl` (`nogc`/`gc`) orthogonal and preserving `--p4-link-mode=one-binary`.
   - **`libver` & `object_handoff_link_bridge_v1` non-duplication:** Manifest and admission extend `src/compiler/80.driver/libver/` (`LibIdentity`, `LibRefusal` zero-`Any` `AC-8`, `libver_platform_names` `AC-13..AC-17`, `libver_publish_manifest` `AC-10`), and shared-pack link inputs consume `LinkerTransportPlanV1` (`src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl`, landed in PR #15374).
3. **Slim-Core Closure Preservation:** `src/compositions/core_host_slim` and `src/compositions/backends_host_only` remain the authoritative static closure overlays, preserving `CLI_MAIN_CLOSURE_CEILING = 1669` and `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26` in `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`.
4. **Single Allocator / CRT Ownership:** `libsimple_rt_core` is the sole runtime allocator and object-header registry owner across all DSOs in a process (critical for Windows MinGW/MSVC CRT isolation and immortal pointer tracking).
5. **Relocation Fault & PSS Hygiene:** Every compiler DSO is built with hidden default visibility, explicit cross-pack exports, `-Bsymbolic-functions` (ELF), `.data.rel.ro` + Full RELRO (`-z relro -z now`) / Mach-O `__DATA_CONST`, and `DT_RELR` / `LC_DYLD_CHAINED_FIXUPS` so 8–80 concurrent processes share `>= 85%` clean pages with `Private_Dirty <= 2.5 MiB` per process.
6. **Authenticated Aspect Packs:** `--mode dynload` / `--p4-link-mode=dynload` emits and validates real `SMFAPK1` payloads (`SmfWriter.add_aspect_pack_section` + `<output>.aspk` + `.lib.sdn`), eliminating `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`.

---

## 2. MDSOC Layer & Shared-Pack Topology

The Simple compiler already organizes `src/compiler/` into numbered MDSOC layers (`00.common`..`99.loader`, validated by `src/compiler/85.mdsoc/layer_checker.spl`). The shared-library packaging maps those exact MDSOC layers 1:1 onto versioned DSO packs with strictly acyclic downward dependencies:

```mermaid
flowchart TD
    APP_CLI["simple CLI (src/app/cli/main.spl)"] --> DRV["libcompiler_driver (80.driver, 85.mdsoc, 99.loader)"]
    APP_WRK["Compiler File Workers"] --> DRV
    APP_MCP["simple_mcp_server (src/app/mcp)"] --> DRV
    APP_LSP["simple_lsp_mcp_server (src/app/simple_lsp_mcp)"] --> HIR["libcompiler_hir (20.hir, 25.traits, 30.types, 35.semantics)"]
    APP_ORC["simple-orchestrator (src/app/orchestrator)"] --> DRV
    APP_BR["buildrunner (src/app/buildrunner)"] --> DRV

    DRV --> CG["libcompiler_codegen (70.backend, 90.tools)"]
    DRV --> INT["libcompiler_interp (95.interp)"]
    DRV --> MIR["libcompiler_mir (50.mir, 55.borrow, 60.mir_opt)"]
    DRV --> HIR
    DRV --> FRT["libcompiler_front (00.common, 10.frontend, 15.blocks)"]
    DRV --> RTC["libsimple_rt_core (rt_core C + simple_common + simple_nogc_*)"]

    CG --> MIR
    CG --> HIR
    CG --> FRT
    CG --> RTC
    CG -. "BackendSession / simple_backend_plugin_v1" .-> PLG["Optional Backend DSOs (cuda, vulkan, vhdl, wasm)"]

    INT --> MIR
    INT --> HIR
    INT --> FRT
    INT --> RTC

    MIR --> HIR
    MIR --> FRT
    MIR --> RTC

    HIR --> FRT
    HIR --> RTC

    FRT --> RTC

    APP_LSP --> FRT
    APP_LSP --> RTC
    APP_MCP --> RTC
```

### 2.1 Cycle & Closure Boundaries

| Boundary | Local State Observed | Architectural Resolution |
|---|---|---|
| `70.backend/linker/obj_taker.spl` -> `99.loader/loader/compiler_sffi.spl` | `src/compiler/40.mono/` and `lazy_instantiator.spl` (from older `phase3_lib_split_plan.md`) are absent in the live tree; instead `obj_taker.spl` (`compiler_codegen`) imports `compiler.loader.loader.compiler_sffi.*` (`99.loader`, in `compiler_driver`), creating an upward pack edge. | Extract a narrow `CompilerInstantiationPortV1` trait/callback contract into `src/compiler/00.common/` (`compiler_front`) implemented by `99.loader/loader/compiler_sffi.spl`, keeping `compiler_codegen` strictly below `compiler_driver`. |
| `src/lib` bidirectional SCCs & `simple_nogc_{sync,async}_mut` (`carbon_lib_packs.sdn:10-16,37`) | `compiler_front` depends on `simple_common+simple_nogc_sync_mut+simple_nogc_async_mut`, while `src/lib` still has bidirectional SCCs. Moreover, `src/lib/nogc_sync_mut/sffi/dynlib_snapshot_registry_v1.spl` (`_dynlib_snapshot_registry_descriptors_v1`) and `src/compiler/80.driver/driver_log_helpers.spl` (`_g_build_trace_state`) hold process-global mutable state that MUST NOT be duplicated per DSO. | **Architectural decision:** Bundle `simple_common`, `simple_nogc_sync_immut`, `simple_nogc_async_immut`, `simple_nogc_sync_mut`, `simple_nogc_async_mut`, and `simple_nogc_noalloc` together with `runtime_minimal_console_c_sources_v1()` into the single shared **`libsimple_rt_core`** DSO (never linked statically `.a` into multiple `libcompiler_*.so` packs). Once `src/lib` SCCs are severed in a later cleanup, `libsimple_nogc_*.{so,dylib,dll}` may be split out as separate shared DSOs while keeping `libsimple_rt_core` as the sole C-runtime/allocator owner. Optional `simple_gc_*` and UI/GPU/media C owners (`runtime_ui_gpu_media_c_sources_v1()`) remain outside `libsimple_rt_core`. |
| `core_host_slim` closure ceiling | `CLI_MAIN_CLOSURE_CEILING = 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`. | Host-mode resolver (`host_components.{scv,frontend,backend,linker,runtime}`) lives in `00.common/build_mode_resolver.spl`; full `SMFAPK1` codec (`std.common.aspect_pack`) stays behind `compiler_driver` / full composition, so `core_host_slim/app/cli/startup_aspect_packs.spl` preserves its thin fail-closed gate. |
| Optional Backends (`cuda`, `vulkan`, `vhdl`, `c`, `wasm`) | Excluded from `core_host_slim` static closure (`PLUG-E-NOTFOUND`). | Remain out-of-closure DSOs loaded strictly on demand through `BackendSession` (`session.spl`) and `simple_backend_plugin_v1.h` (`dynamic_loader.spl`), never linked as `DT_NEEDED` of `libcompiler_codegen`. |

---

## 3. Carbon 16-Pack ABI & Multi-Tool Sharing Contract

### 3.1 Pack Naming, Versioning & Sidecars

Extending `config/build/lib_versioning.sdn` and `src/compiler/80.driver/libver/naming.spl`:

| Platform | Shared Pack Filename | Link-Time Import Artifact | OS Loader Identity | Sidecar |
|---|---|---|---|---|
| **Linux / FreeBSD (ELF)** | `lib<pack>-<semver>-<triple>-<tier>.so` (symlink/alias `lib<pack>.so.<abi_major>`) | Same `.so` | `DT_SONAME = lib<pack>.so.<abi_major>` | `<file>.lib.sdn` |
| **macOS (Mach-O)** | `lib<pack>-<semver>-<triple>-<tier>.dylib` (alias `lib<pack>.<abi_major>.dylib`) | Same `.dylib` | `@rpath/lib<pack>.<abi_major>.dylib`, `compat <maj>.<min>.0` | `<file>.lib.sdn` |
| **Windows MinGW (PE/COFF)** | `<pack>-v<abi_major>.dll` (staged in `<triple>/`) | `lib<pack>-<semver>-<triple>-<tier>.dll.a` | DLL name `<pack>-v<abi_major>.dll` | `<file>.lib.sdn` |
| **Windows MSVC (PE/COFF)** | `<pack>-v<abi_major>.dll` (staged in `<triple>/`) | `<pack>-<semver>-<triple>-<tier>.lib` | DLL name `<pack>-v<abi_major>.dll` | `<file>.lib.sdn` |

### 3.2 Thin Host Packaging Matrix Across the 6 Consumers

Each consumer links only the minimum required packs (or `one-binary` static when `host_components.* == static`):

| Consumer Binary | `libsimple_rt_core` | `libcompiler_front` | `libcompiler_hir` | `libcompiler_mir` | `libcompiler_codegen` | `libcompiler_interp` | `libcompiler_driver` |
|---|---|---|---|---|---|---|---|
| `simple` (`--version` / `--help`) | Required (eager) | Lazy / on compile | Lazy / on compile | Lazy / on compile | Lazy / on AOT | Lazy / on interp | Lazy / on command |
| `simple` (compile / native-build) | Required | Required | Required | Required | Required | Optional | Required |
| Compiler File Workers | Required | Required | Required | Required | Required | Optional | Required |
| `simple_lsp_mcp_server` | Required | Required | Required | On demand | None (unless build) | None | Query slice / on demand |
| `simple_mcp_server` | Required | Lazy (on query tool) | Lazy (on query tool) | None | None | None | Lazy (on build/diag) |
| `simple-orchestrator` | Required | None | None | None | None | None | Optional (coordinator) |
| `buildrunner` | Required | On inline 1-file compile | On inline 1-file compile | On inline 1-file compile | On inline 1-file compile | None | Required |

---

## 4. Authenticated Startup, Load Path & Invalidation Architecture

```mermaid
flowchart LR
    P["Process Launch (simple / mcp / lsp / worker / buildrunner)"] --> RT["OS Loader Maps libsimple_rt_core"]
    RT --> FP{"Fast Path? (--version / --help)"}
    FP -- "Yes" --> EXIT["Print & Exit (<= 3.0 ms, no compiler DSOs)"]
    FP -- "No" --> MAN["Read pack_manifest.sdn (single read)"]
    MAN --> MODE{"Daemon or Strict Verify?"}
    MODE -- "CLI Warm" --> STAT["Check Stat Witness (dev, ino, size, mtime_ns)"]
    STAT -- "Match" --> MAP["Map / dlopen Pack DSOs via $ORIGIN / @rpath / LoadLibraryEx"]
    STAT -- "Mismatch / Missing" --> HASH["Full SHA-256 + ABI Window Check"]
    MODE -- "Daemon / Strict" --> HASH
    HASH -- "Valid" --> PIN["Pin Generation ID in Process / CompilerServiceV1"]
    HASH -- "Mismatch" --> FAIL["Fail Closed (LibRefusal / exit != 0)"]
    MAP --> PIN
    PIN --> EXEC["Execute Command / Request"]
```

### 4.1 Invalidation & Generation Pinning Rules (Reconciled with `immutable_views_async_init_revisions_2026-11-13.md`)
1. **Immutable Revision / Write-Once Readiness Contract (`R07`, `W6`, `phase_cell_*_v1`, `FPT1`):**
   - Each published pack directory (`lib/simple/{triple}/pack_manifest.sdn`) and `AdmittedPackGenerationV1` is a `FrozenImmutable`-style sealed snapshot indexed by `generation_id`.
   - Generation readiness and worker pinning reuse the existing write-once `phase_cell_*_v1` state machine (`src/compiler/00.common/data/node_lifecycle_contracts.spl:207-301`: `PhaseCellTableV1`, `phase_cell_declare_v1`, `phase_cell_publish_v1`, `phase_cell_fail_v1`, `phase_cell_await_v1`) and `FPT1` / `ProviderPinLeaseV1` lease retirement rules (`carbon_compiler_buildrunner_shared_memory` `REQ-MEM-002..004`), rather than introducing a competing once-only readiness state machine.
2. **Body-Only Edit in Pack $P$:**
   - `iface_digest` unchanged; `sha256` and `unit_key` of $P$ change.
   - `CarbonLibPackPlanV1` marks $P$ `REBUILD_LIB` and downstream packs `UP_TO_DATE` (unless static `one-binary`, which is `RELINK_ONLY`).
   - Resident daemons (`buildrunner`, `simple_lsp_mcp_server`, `simple_mcp_server`, `simple-orchestrator`) detect the new `pack_manifest.sdn` generation ID and refuse reusing pre-upgrade worker processes (`PACK_GENERATION_MISMATCH`), draining pinned `ProviderPinLeaseV1` consumers and respawning workers against the new immutable directory without overwriting mapped files in place.
3. **Public Interface / Struct Layout / ABI Edit in Pack $P$:**
   - `iface_digest` changes -> `build-carbon-libs.shs --check-versions` enforces `semver` + `abi_minor` (or `abi_major` on breaking layout) bump (`PACK_ACTION_VERSION_BUMP_REQUIRED`).
   - All downstream packs with matching dependency edges rebuild (`REBUILD_AND_RELINK`).
   - Consumers enforcing `abi_window: 1` (`libver` `AC-4`, `AC-11`) reject `abi_major` outside `[N-1, N]` or `abi_minor > consumer_supported_minor` (`LibRefusal.AbiMajorMismatch`, `LibRefusal.AbiMinorTooNew`).

---

## 5. Aspect-Pack Production & Validation Under `--p4-link-mode=dynload`

To resolve `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`:

1. **Aspect Discovery During Compilation (`compiler_front` / `compiler_hir` / `compiler_mir` -> `compiler_driver`):**
   - Collect declared `@advice` / aspect registrations and woven join-point records from the existing AOP pipeline: `src/compiler/10.frontend/aspect_registry.spl` (`AspectDeclarationRowV2`, `AspectDeclarationInventoryV2`), `src/compiler/10.frontend/core/aop.spl` (`WeavingConfig`, `WeavingRule`), `src/compiler/35.semantics/aspect_validation.spl`, `src/compiler/50.mir/mir_aop_injection.spl`, and `src/compiler/90.tools/aop.spl` (alongside the cache-contract carriers in `src/compiler/00.common/cache_contract/aspect_decl_section_v1.spl` and `src/compiler/00.common/cache_contract/directory_aspect_projection_v2.spl`).
2. **Pack Emission (new `src/compiler/80.driver/driver_build/aspect_pack_emitter_v1.spl` + `driver_aot_optional_packaging_v1.spl` + `smf_writer.spl`):**
   - Encode an `SMFAPK1` container (`std.common.aspect_pack`) containing the directory entries, facet flags (`APK_FLAG_ASPECT_PACK = 1`), and SHA-256 payload digest.
   - For `.smf` outputs: call `SmfWriter.add_aspect_pack_section(payload)` (wire type `16`, setting `SMF_FLAG_ASPECT_PACK`).
   - For native executables / shared packs under `--mode dynload` / `--p4-link-mode=dynload`: emit `<output>.aspk` (or `<output>.aspect_pack.smf`) atomically alongside a `.lib.sdn` sidecar and pass the real `automatic_pack_count` into `cli_native_build_dynload_pack_notice`.
   - When a binary genuinely declares **zero** aspects, record `aspects_declared: 0` in the build receipt instead of emitting a misleading "packaging not yet available" warning.
3. **Fail-Closed Startup Registration (`startup_aspect_packs.spl` + `aspect_pack_section.spl`):**
   - `smf_validate_optional_aspect_pack` verifies `SMF_FLAG_ASPECT_PACK` agreement, bounds, and `SMFAPK1` directory integrity before `smf_register_validated_aspect_pack` mutates loader state.
   - `core_host_slim` preserves its thin stub when `SIMPLE_ASPECT_PACKS` is empty and fails closed (`CORE-E-OPTIONAL-TOOL`) when non-empty.

---

## 6. Failure & Rollback Paths

| Failure Mode | Detection Point | Fail-Closed Behavior & Rollback |
|---|---|---|
| Missing or corrupt `.lib.sdn` sidecar | `pack_manifest` / `libver_admit` | Return `LibRefusal.SidecarMissing` / `SidecarMalformed`; abort load before `dlopen` / `LoadLibraryEx`. |
| SHA-256 tamper or truncated DSO | `dynlib_admit_exact_v1` / manifest check | Reject with `LibRefusal.HashMismatch` / `DynlibAdmissionErrorV1.DigestMismatch`; close snapshot fd; never execute constructors. |
| ABI major out of `abi_window: 1` or minor too new | `libver_admit` | Reject with `AbiMajorMismatch` / `AbiOutOfWindow` / `AbiMinorTooNew`; print expected vs found ABI in SDN error. |
| Windows MinGW vs MSVC CRT mismatch | Triple & `abi_flavor` check in `pack_manifest.sdn` | Refuse loading `windows-gnu` DLL into `windows-msvc` host (`TripleMismatch`) before `LoadLibraryEx`. |
| Partial install / atomic upgrade interruption | Temp staging + atomic rename | Write to `<dir>/.tmp.<pid>/`, `codesign` (macOS), verify SHA-256, then `rename` `pack_manifest.sdn` last; old generation stays intact until drained. |
| Explicit `--host-components=shared` on unsupported host | `build_mode_resolver.spl` | Fail closed with `BUILD-MODE-E-CAPABILITY`; only `auto` may fall back to `static` and must record `fallback_reason` in receipt SDN. |

---

## 7. Performance, Memory & Startup Targets

| Metric | Baseline (`one-binary` / unoptimized DSO) | Target (`carbon_compiler_binary_sharing` v1) | Measurement Gate |
|---|---|---|---|
| `simple --version --json` startup (p50 / p95) | 2.32 ms / 3.26 ms (static); 2.08 ms / 2.86 ms (shared RT ARM64) | **<= 3.0 ms p50 / <= 4.5 ms p95** | Warm 30-run pair benchmark |
| `simple` compile startup w/ manifest check (p50) | ~20 ms (full 38 MB re-hash) | **<= 5.0 ms** (stat-witness hit); **<= 22 ms** (`SIMPLE_STRICT_DSO_VERIFY=1`) | `PhaseSpanTrackerV1` startup span |
| Daemon per-request DSO verification | N/A | **<= 0.1 ms** (generation-pinned) | `simple_mcp_server` / `buildrunner` trace |
| `Private_Dirty` across compiler+runtime DSOs per process | ~15–25 MiB (naive `-shared -fPIC`) | **<= 2.5 MiB / process** (RELRO + `-fvisibility=hidden` + `-Bsymbolic-functions` + `DT_RELR`) | Linux `/proc/<pid>/smaps_rollup` |
| Shared Clean ratio of mapped DSO `.text`/`.rodata` | < 60% without hygiene | **>= 85% `Shared_Clean`** | Linux `smaps_rollup` / macOS `vmmap` |
| 8-worker concurrent build PSS (compiler+RT DSOs) | ~8 × 45 MiB = ~360 MiB (`one-binary`) | **<= 18 MiB PSS / worker** (<= 144 MiB total for 8 workers) | 8-worker parallel compile test |
| 80-process concurrent tooling footprint (CLI+LSP+MCP+workers) | > 2.5 GiB RSS (`one-binary`) | **<= 450 MiB total RSS/PSS** for shared compiler+runtime pages | 80-process simulated cluster harness |
| Body-only rebuild (`compiler_codegen`) relink time | Full CLI + 5 Stage-5 tools (~6 relinks) | **1 DSO relink (`libcompiler_codegen`)**, 0 tool relinks | `build-carbon-libs.shs` + `PhaseSpanTrackerV1` |
