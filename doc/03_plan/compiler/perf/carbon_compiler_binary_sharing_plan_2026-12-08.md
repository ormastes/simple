# Implementation Plan — Carbon Compiler & Tooling Binary Sharing

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Worktree / Branch:** `/home/yoon/dev/simple-carbon-bin-sharing` (`work/carbon-bin-sharing-plan-20261208`)  
**Companion Docs:**  
- [Local Research](../../../01_research/local/carbon_compiler_binary_sharing.md)  
- [Domain Research](../../../01_research/domain/carbon_compiler_binary_sharing.md)  
- [Architecture](../../../04_architecture/compiler/carbon_compiler_binary_sharing.md)  
- [Detail Design v1](../../../05_design/compiler/perf/carbon_compiler_binary_sharing_design_v1.md)  
**Feature Requirements:** [carbon_compiler_binary_sharing.md](../../../02_requirements/feature/carbon_compiler_binary_sharing.md) (`F1-B`, `F2-B`, `F3-B`)  
**NFR Requirements:** [carbon_compiler_binary_sharing.md](../../../02_requirements/nfr/carbon_compiler_binary_sharing.md) (`N1-B`, `N2-B`, `N3-B`)  
**System Test Plan:** [carbon_compiler_binary_sharing.md](../../sys_test/carbon_compiler_binary_sharing.md)  
- [Parallel Agent Tasks](../../agent_tasks/carbon_compiler_binary_sharing.md)

> **Approved Selections & Non-Duplication Binding:** Feature options `F1-B + F2-B + F3-B` (`doc/02_requirements/feature/carbon_compiler_binary_sharing.md`) and NFR options `N1-B + N2-B + N3-B` (`doc/02_requirements/nfr/carbon_compiler_binary_sharing.md`) are finalized (`"accept all"`). Implementation strictly preserves Phase 3 (`G-P3-HOST`) as host-only static `one-binary` (`R01..R04`), extends `libver` (`AC-1..AC-17`, zero `Any`/bare strings per `AC-8`), aligns `host_components` + `rt_core` with `BP-W4B`, consumes `object_handoff_link_bridge_v1.spl` (`LinkerTransportPlanV1`), and reuses `phase_cell_*_v1` / `FPT1` generation pinning.

---

## 0. Existing Plan Reconciliation & Landed-vs-Remaining Delta

| Plan / ID | Scope & Non-Duplication Binding | Status | Verified Rebased Anchor (`614996471ee`) |
|---|---|---|---|
| `phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (`R01..R10`, `W0..W8`) | Phase 3 (`G-P3-HOST`) stays `one-binary` host-static + `G-DYN-ONE` (`simple_backend_plugin_v1`); shared compiler packs run in Phase 4 (`W8`, `G-P4-DEBUG`/`G-P4-RELEASE`). | **PARTIAL** | `scripts/bootstrap/build-phase3-phase4.shs:28-35`, `phase4.shs:238-243` (locked to `one-binary`), `backend_plugin/{session,dynamic_loader}.spl` (`LANDED`). |
| `lib_dylib_versioning_plan.md` & `lib_dylib_versioning.md` (`AC-1..AC-17`) | Additive extension of `LibIdentity`, `LibRefusal` (`AC-8` zero `Any`), `libver_platform_names` (`AC-13..AC-17`), `libver_publish_manifest` (`AC-10`). | **PARTIAL** | `src/compiler/80.driver/libver/{identity,admit,sidecar,cache,naming,pack_plan}.spl` (`LANDED` for `.a`/plugins; `.so`/`.dylib`/`.dll` + stat-witness manifest `REMAINING`). |
| `phase3_lib_split_plan.md` & `phase4_whole_libraries_cli_shared_build_2026-10-27.md` | Build each shared pack once for all 6+ Phase 4 executables; break `obj_taker.spl -> compiler_sffi.spl` upward edge (`40.mono` & `lazy_instantiator.spl` absent in live tree). | **PARTIAL** | `src/compiler/70.backend/linker/obj_taker.spl:20` -> `99.loader/loader/compiler_sffi.spl`; `library_unit_dynlib_v1.spl:590` rejects Windows `.dll`. |
| `making_simple_competitive_with_go_native_builds_2026-12-07.md` & addendum (`BP-W4B`) | `§3` `host_components` + `app_libraries` schema, `rt_core` C source split, `object_handoff_link_bridge_v1.spl` (`REQ-MEM-012`, #15374). | **PARTIAL** | `runtime_compiler.spl:1317-1404` & `object_handoff_link_bridge_v1.spl:1-140` (`LANDED`); `build_mode_resolver.spl` `host_components` (`REMAINING`). |
| `immutable_views_async_init_revisions_2026-11-13.md` (`R07`, `W6`, `phase_cell_*_v1`, `FPT1`) | Immutable revision/generation pinning for workers (`AdmittedPackGenerationV1`) without a duplicate state machine. | **LANDED (contracts) / REMAINING (DSO wiring)** | `src/compiler/00.common/data/node_lifecycle_contracts.spl:207-301` (`phase_cell_*_v1` `LANDED`); worker `pack_generation_id` pin (`REMAINING`). |
| `aspect_facet_dynload_smf_pack_design_2026-08-04.md` & `aspect_dynload_visibility_improvement_plan_2026-10-31.md` (`SMFAPK1`) | Producer emits `SMFAPK1` `.aspk` + `.aspect_pack` section; release disables debug XRay folder-trace aspect by default. | **PARTIAL** | `aspect_pack.spl`, `smf_writer.spl:317`, `aspect_pack_section.spl:97`, `aspect_registry.spl:60` (`LANDED`); producer absent (`compile_targets.spl:324` `REMAINING`). |

---

## 1. Execution Waves & Stop Gates

### Wave 0 — Baseline Measurement & Closure Audit (`CBS-W0`)
- Capture baseline static `one-binary` vs naive DSO metrics on Linux x86_64:
  - `simple --version --json` p50/p95 startup
  - 1-process and 8-process `/proc/<pid>/smaps_rollup` (`Pss`, `Private_Dirty`, `Shared_Clean`) across `simple`, `simple_mcp_server`, `simple_lsp_mcp_server`, and `buildrunner`
  - Current `slim_core_closure_ratchet_spec.spl` counts (`<= 26` / `<= 1669`)
- Verify `scripts/build/build-carbon-libs.shs --check-versions` and audit `src/compiler/70.backend/linker/obj_taker.spl` -> `src/compiler/99.loader/loader/compiler_sffi.spl` (noting `src/compiler/40.mono/` and `lazy_instantiator.spl` are absent in the live tree) plus `simple_nogc_{sync,async}_mut` global state (`_dynlib_snapshot_registry_descriptors_v1`, `_g_build_trace_state`).
- **Gate `G-CBS-W0`:** Baseline SDN metrics captured; `build-carbon-libs.shs --selftest` and `slim_core_closure_ratchet_spec.spl` green.

### Wave 1 — `host_components` Resolver, `libver` DSO Naming & `pack_manifest.sdn` (`CBS-W1`)
- Extend `src/compiler/00.common/build_mode_resolver.spl` with the `BP-W4B` §3 `host_components.{scv,frontend,backend,linker,runtime}: static | shared | auto` and `app_libraries.{core,extensions,overrides}` schema, `SIMPLE_HOST_COMPONENTS`, `--host-components`, and `BuildModeCapabilityV1.dt_relr_supported`.
- Extend `config/build/lib_versioning.sdn` and `src/compiler/80.driver/libver/` (`naming.spl`, `cache.spl`, `admit.spl`) additively (`AC-1..AC-17`, preserving `AC-8`: zero `Any`, zero bare strings in `LibRefusal`) to support `.so` / `.dylib` / `.dll` + `.lib`/`.dll.a` import-lib naming, `simple_rt_core`, `libver_publish_manifest` (`pack_manifest.sdn`), and stat-witness admission (`dev`, `ino`, `byte_len`, `mtime_ns`, `sha256`, `abi_window: 1`).
- **Gate `G-CBS-W1`:** Unit specs pass for `build_mode_resolver`, `libver` DSO naming/admission (including `AbiMajorMismatch`, `HashMismatch`, `TripleMismatch`), and `CLI_MAIN_CLOSURE_CEILING = 1669` stays green.

### Wave 2 — `libsimple_rt_core` Shared Split & Cross-Platform DSO Linking (`CBS-W2`)
- Extend `src/compiler/70.backend/backend/runtime_compiler.spl` to build `libsimple_rt_core.{so,dylib,dll}` from `runtime_minimal_console_c_sources_v1()` (aligned 1:1 with `BP-W4B`) + `simple_common` + `simple_nogc_*` (`sync_immut`, `async_immut`, `sync_mut`, `async_mut`, `noalloc`) (excluding UI/GPU/media C owners and `simple_gc_*`), with explicit symbol export lists and zero `DllMain` init.
- Extend `src/compiler/80.driver/driver_build/library_unit_dynlib_v1.spl`, `src/compiler/70.backend/linker/_LinkerWrapper/shared_linking.spl`, `src/compiler/70.backend/linker/link_engine_external.spl`, `src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl` (`LinkerTransportPlanV1`), and `src/compiler/70.backend/linker/elf/{elf_exec_writer.spl,shared_object.spl}`:
  - **ELF:** `-fvisibility=hidden`, `--version-script`, `-Bsymbolic-functions`, `-z relro -z now`, `--pack-dyn-relocs=relr` (when capability-admitted), `-z origin` (FreeBSD), `$ORIGIN` rpath, and page-aligned `PT_GNU_RELRO` in `elf/elf_exec_writer.spl`. Drop `--export-dynamic` from standard consumer links.
  - **Mach-O:** `-fvisibility=hidden`, `-exported_symbols_list`, `@rpath`, `-compatibility_version`, `-fixup_chains`, `__DATA_CONST`, atomic temp + `codesign -s - --force` + rename.
  - **Windows (MinGW + MSVC):** Remove the line-590 rejection in `library_unit_dynlib_v1.spl`; emit `<pack>-v<abi>.dll` + `.dll.a` (`--out-implib` + `-Wl,--exclude-all-symbols <pack>.def`) / `.lib` (`/IMPLIB:` + `/DEF:<pack>.def`) exports; enforce single `simple_rt_core` heap.
- **Gate `G-CBS-W2`:** `readelf -d/-l/-r` confirms `RELRO`, `BIND_NOW`, `DT_RELR`, and `DT_SONAME` on ELF; `otool -l` confirms `LC_DYLD_CHAINED_FIXUPS` + `@rpath` on macOS; MinGW/MSVC produce loadable DLL + import lib; `Private_Dirty <= 2.5 MiB/process` on Linux Hello/compile fixture.

### Wave 3 — Cross-Platform Exact Admission & Aspect-Pack Producer (`CBS-W3`)
- Extend `src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl` + `src/runtime/runtime_dynload.c`:
  - FreeBSD `fdlopen(fd, RTLD_NOW | RTLD_LOCAL)` + `O_NOFOLLOW` + `fstat` verification.
  - macOS `O_NOFOLLOW` digest + `darwin_runtime_artifact_error_v1`.
  - Windows `CreateFileW` read-shared handle + `AddDllDirectory(pack_dir)` + `LoadLibraryExW(..., LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_DEFAULT_DIRS | LOAD_LIBRARY_SEARCH_USER_DIRS)` (replacing bare `LoadLibraryW` CWD search).
  - Transitive closure verification against `pack_manifest.sdn`.
- Wire `SMFAPK1` aspect-pack emission via new `src/compiler/80.driver/driver_build/aspect_pack_emitter_v1.spl`, `src/compiler/80.driver/driver_aot_native_output.spl`, `driver_aot_optional_packaging_v1.spl`, `src/app/io/_CliCompile/compile_targets.spl`, and `src/app/cli/{main.spl,_CliMain/main_and_help.spl,startup_aspect_packs.spl}` + `src/compositions/core_host_slim/app/cli/startup_aspect_packs.spl`:
  - Emit `<output>.aspk` + `.aspect_pack` SMF section + `<output>.aspk.lib.sdn` receipt when aspects exist.
  - Emit `aspects_declared: 0` receipt when none exist, eliminating `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`.
  - Preserve `core_host_slim` fail-closed gate (`CORE-E-OPTIONAL-TOOL`) when `SIMPLE_ASPECT_PACKS` is non-empty.
- **Gate `G-CBS-W3`:** `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED` eliminated on `--mode dynload` builds; tampered `.aspk` / DSO rejected fail-closed before load on all platforms.

### Wave 4 — Phase 4 (`W8`) Bootstrap Unlock (`--p4-link-mode=dynload`) & 6-Tool Integration (`CBS-W4`)
- Preserve Phase 3 (`G-P3-HOST`) as `one-binary` host-static `dev` + `G-DYN-ONE` (`R01..R04`); update `scripts/bootstrap/phase4.shs` (line 238-243) and `build-phase3-phase4.shs` exclusively for Phase 4 (`W8`, `G-P4-DEBUG` / `G-P4-RELEASE`) to support `--p4-link-mode=dynload` alongside `one-binary`.
- Update `scripts/build/build-carbon-libs.shs` with `--shared` to emit all 6 compiler packs (`libcompiler_{front,hir,mir,codegen,interp,driver}`) + `libsimple_rt_core` + `pack_manifest.sdn` (`libver_publish_manifest`).
- Link `simple`, workers, `simple_mcp_server`, `simple_lsp_mcp_server`, `simple-orchestrator`, and `buildrunner` against their minimal required pack subset when `--p4-link-mode=dynload` is selected (`phase4_whole_libraries_cli_shared_build_2026-10-27.md`), and wire `pack_generation_id` pinning (via `phase_cell_*_v1` / `ProviderPinLeaseV1`) into `buildrunner/compiler_service_adapter.spl` and `lsp_query_owned_process_v1.spl`.
- **Gate `G-CBS-W4`:** Full 6-tool Phase 4 (`G-P4-DEBUG`, `G-P4-RELEASE`) passes under both `--p4-link-mode=one-binary` and `--p4-link-mode=dynload`; body-only edit in `compiler_codegen` rebuilds only `libcompiler_codegen` with `0` tool relinks.

### Wave 5 — 8–80 Process PSS/Startup Verification & Cross-OS Qualification (`CBS-W5`)
- Run SPipe system suite (`doc/03_plan/sys_test/carbon_compiler_binary_sharing.md`), 8-worker compile benchmark, and 80-process concurrent cluster PSS/RSS benchmark.
- Run platform gates (`cross_platform_dynload_remaining_plan_2026-07-10.md`, `libver` `AC-13..AC-17`):
  - Linux (`x86_64`, `aarch64`): native `smaps_rollup` + `mcp_stdio_integration_spec.spl`
  - FreeBSD: `sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke`
  - macOS & Windows (MinGW + MSVC): host gates or `BLOCKED` status rows if hardware unavailable.
- **Gate `G-CBS-W5`:** All `TGT-*` targets verified with real receipts; `sh scripts/audit/direct-env-runtime-guard.shs --working` and `bin/simple check` pass.

---

## 2. Risk Register & Mitigations

| Risk | Likelihood | Impact | Mitigation |
|---|---|---|---|
| `70.backend/linker/obj_taker.spl` -> `99.loader/loader/compiler_sffi.spl` upward edge creates cycle | High | Blocks 6-pack DSO DAG | Extract `CompilerInstantiationPortV1` into `00.common` (`compiler_front`) during `CBS-W0`/`W1`, implemented by `99.loader/loader/compiler_sffi.spl`. |
| `-fvisibility=hidden` hides symbols needed across pack boundaries | Medium | Link errors on DSO build | Auto-generate `--version-script` / `.exp` / `.def` from `native_interface_decls_v1` (`library_unit_iface_v1.spl`) during pack build. |
| `DT_RELR` unsupported on older Linux distro glibc (< 2.36) | Medium | `ld.so` refuses to load `.so` | Probe host/target `ld.so` + linker in `BuildModeCapabilityV1`; gate `--pack-dyn-relocs=relr` behind capability flag. |
| Windows DLL CWD hijacking or `DllMain` deadlock | Medium | Security/hang on Windows | Enforce `LoadLibraryExW` with `LOAD_LIBRARY_SEARCH_*` flags and empty `DllMain` (`return TRUE;`). |
| `CLI_MAIN_CLOSURE_CEILING = 1669` breached by new resolver/manifest imports | Medium | Unit ratchet failure | Keep new manifest/loader helpers out of `default_composition.spl` (`<= 26`) and lazily/cleanly bounded in `00.common` + `80.driver`. |
