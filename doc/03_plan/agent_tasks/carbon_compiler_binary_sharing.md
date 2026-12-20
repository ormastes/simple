# Agent Task Breakdown — Carbon Compiler & Tooling Binary Sharing

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Branch / Worktree Policy:** Isolated `work/carbon-bin-sharing-*` worktrees per lane; PRs land via `gh pr create` + `gh pr review` + `gh pr merge --admin --merge` (never push `main`/`release/*` directly).  
**Feature Requirements:** [carbon_compiler_binary_sharing.md](../../02_requirements/feature/carbon_compiler_binary_sharing.md) (`F1-B`, `F2-B`, `F3-B`)  
**NFR Requirements:** [carbon_compiler_binary_sharing.md](../../02_requirements/nfr/carbon_compiler_binary_sharing.md) (`N1-B`, `N2-B`, `N3-B`)  
**Approved Scope:** Finalized options `F1-B + F2-B + F3-B` and `N1-B + N2-B + N3-B` (`"accept all"`).

---

## 1. Governance, Merge Owner & Final Reviewer

| Role | Owner | Scope & Authority |
|---|---|---|
| **Contract & Interface Owner** | Carbon Principal Compiler Architect (Primary High-Capability Model) | Freezes `host_components` SDN schema, `pack_manifest.sdn` (`simple.carbon-pack-manifest/v1`), `libver` naming/refusal enums, `libsimple_rt_core` symbol contract, and SPipe `step(...)` / `cbs_*` helper signatures before any sidecar or parallel lane starts. |
| **Merge Owner** | Carbon Principal Compiler Architect (Root Worktree Integrator) | Owns dependency-order integration into `work/carbon-bin-sharing-*` PRs, resolves cross-lane contract wiring, and runs `direct-env-runtime-guard.shs` + `slim_core_closure_ratchet_spec.spl`. |
| **Final Reviewer** | Carbon Reviewer (Normal / Highest-Capability Model, independent of author) | Reviews every PR diff (`gh pr diff`), verifies zero P0/P1 findings, audits any lower-model sidecar outputs, validates generated SPipe manual quality (`doc/06_spec/...`), and checks `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`. |
| **Lower-Model Sidecar Policy** | **Scoped Read-Only / Draft-Only** (Claude Haiku / Claude Sonnet / Codex Spark) | Allowed ONLY for read-only symbol/relocation audits (Lane `L0`) and unit-spec/SPipe boilerplate drafting under frozen helper contracts (Lane `L6`). **Forbidden** for security-critical admission (`dynlib_exact_admission_v1`, `runtime_dynload.c`), linker/RELRO flags, Windows CRT boundaries, and final done-marks/exclusions without normal/highest-capability review. |

---

## 2. Disjoint Parallel Execution Lanes

All 7 implementation lanes have **strictly disjoint file ownership** so multiple agents can work concurrently in isolated worktrees without merge conflicts:

| Lane | Wave | Owner Model | Sidecar Policy | Exclusive File Ownership (No Overlap) | Deliverables & Gate |
|---|---|---|---|---|---|
| **`L0-AUDIT`** | W0 | Primary + Read-Only Sidecar (Haiku/Spark) | **Allowed (read-only)** for symbol/SCC census + baseline timing | `doc/10_metrics/perf/carbon_compiler_binary_sharing_baseline_2026-12-08.sdn` (new), read-only scan of `70.backend/linker/obj_taker.spl` -> `99.loader/loader/compiler_sffi.spl` and `50.mir` / `70.backend` edges (confirming `40.mono`/`lazy_instantiator.spl` absent) | Baseline `smaps_rollup`, `--version` p50/p95, upward-edge inventory (`G-CBS-W0`). |
| **`L1-RESOLVER`** | W1 | Primary / Sonnet+Review | **N/A** (core compiler resolver & ratchet-sensitive) | `src/compiler/00.common/build_mode_resolver.spl`, `src/compiler/00.common/compiler_instantiation_port_v1.spl` (new), `config/build/lib_versioning.sdn`, `config/build/carbon_lib_packs.sdn`, `src/compiler/80.driver/libver/{identity,naming,sidecar,admit,cache,pack_plan}.spl` (`AC-1..AC-17`, zero `Any`), `test/01_unit/compiler/driver/libver/*` | `BP-W4B` `host_components` + `app_libraries` resolution, `.so`/`.dylib`/`.dll` + `.lib`/`.dll.a` naming, additive `libver_publish_manifest` (`pack_manifest.sdn`), instantiation port extraction, `G-CBS-W1`. |
| **`L2-RTCORE-LINK`** | W2 | Primary (High-Capability) | **N/A** (linker/RELRO/Windows CRT security-critical) | `src/compiler/70.backend/backend/runtime_compiler.spl`, `src/compiler/70.backend/linker/{link_engine_external.spl,object_handoff_link_bridge_v1.spl}`, `src/compiler/70.backend/linker/elf/{elf_exec_writer.spl,shared_object.spl}`, `src/compiler/70.backend/linker/_LinkerWrapper/{shared_linking.spl,native_linking.spl}`, `src/compiler/70.backend/linker/{mold.spl,lld_sffi.spl,obj_taker.spl}`, `src/compiler/80.driver/driver_build/{library_unit_dynlib_v1.spl,library_unit_link_v1.spl}` | `libsimple_rt_core` (`rt_core` + `simple_common` + `simple_nogc_*`) shared target, `LinkerTransportPlanV1` integration, ELF RELRO/`-Bsymbolic-functions`/`DT_RELR`, Mach-O `@rpath`/`codesign`/chained fixups, Windows `.dll` + `.lib`/`.dll.a`, `obj_taker` port wiring, `G-CBS-W2`. |
| **`L3-ADMIT-C`** | W3 | Primary (High-Capability) | **N/A** (C FFI, TOCTOU, Windows `LoadLibraryExW`) | `src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl`, `src/runtime/runtime_dynload.c`, `src/runtime/runtime_backend_plugin.c`, `src/runtime/test/*dynload*` | FreeBSD `fdlopen`, macOS `O_NOFOLLOW` + `codesign`, Windows `AddDllDirectory` + `LoadLibraryExW(LOAD_LIBRARY_SEARCH_*)` + empty `DllMain`, transitive closure check, `G-CBS-W3`. |
| **`L4-ASPECT-PACK`** | W3 | Primary / Sonnet+Review | **N/A** (SMF binary section, CLI startup & fail-closed admission) | `src/compiler/80.driver/driver_build/aspect_pack_emitter_v1.spl` (new), `src/compiler/80.driver/driver_aot_native_output.spl`, `src/compiler/80.driver/driver_aot_optional_packaging_v1.spl`, `src/compiler/99.loader/aspect_pack_section.spl`, `src/compiler/99.loader/loader/compiler_sffi.spl`, `src/app/io/_CliCompile/compile_targets.spl`, `src/app/cli/{main.spl,_CliMain/main_and_help.spl,startup_aspect_packs.spl}`, `src/compositions/core_host_slim/app/cli/startup_aspect_packs.spl` | `SMFAPK1` `.aspk` + `.aspect_pack` section emission, eliminate `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`, CLI fast-path & fail-closed startup packs, `compiler_sffi` port impl, `G-CBS-W3`. |
| **`L5-BOOTSTRAP-TOOLS`** | W4 | Primary (High-Capability) | **N/A** (protected bootstrap scripts & daemon generation pins) | `scripts/bootstrap/{phase4,build-phase3-phase4,bootstrap}.shs` (with explicit user approval; Phase 3 `G-P3-HOST` untouched), `scripts/build/build-carbon-libs.shs`, `src/app/buildrunner/compiler_service_adapter.spl`, `src/app/simple_lsp_mcp/{main.spl,lsp_query_owned_process_v1.spl}`, `src/app/mcp/main.spl`, `src/app/cli/orchestrator_entry_v1.spl` | Unlock Phase 4 (`W8`) `--p4-link-mode=dynload`, build 6 compiler DSOs + `libsimple_rt_core`, wire `phase_cell_*_v1`/`ProviderPinLeaseV1` `pack_generation_id` pin across all 6 tools, `G-CBS-W4`. |
| **`L6-SYSTEST-VERIFY`** | W5 | Primary + Draft Sidecar (Sonnet) | **Allowed (draft only)** for SPipe scenarios under frozen `cbs_*` / `step(...)` contracts; Primary reviews & runs real gates | `test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl`, `doc/06_spec/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.md`, `doc/09_report/perf/carbon_compiler_binary_sharing_results_2026-12-08.md` | SPipe system tests (`CBS-SYS-01..07`), 8-80 process PSS/startup evidence, FreeBSD QEMU + Linux/macOS/Windows matrix, `G-CBS-W5`. |

---

## 3. Dependency DAG & Handoff Sequence

```mermaid
flowchart LR
    SEL["User Option Selection + Final Req/NFR Docs"] --> L0["L0-AUDIT (Baseline + Upward-Edge Census)"]
    L0 --> L1["L1-RESOLVER (host_components + libver + pack_manifest)"]
    L1 --> L2["L2-RTCORE-LINK (libsimple_rt_core + RELRO/RELR/PE implibs)"]
    L1 --> L3["L3-ADMIT-C (Cross-OS Exact Admission + LoadLibraryExW)"]
    L1 --> L4["L4-ASPECT-PACK (SMFAPK1 Producer + CLI Startup)"]
    L2 --> L5["L5-BOOTSTRAP-TOOLS (--p4-link-mode=dynload + 6 Consumers)"]
    L3 --> L5
    L4 --> L5
    L5 --> L6["L6-SYSTEST-VERIFY (SPipe + 8-80 PSS + 4-OS Gates)"]
```

---

## 4. Mandatory Pre-Merge Checks per Lane

Every lane PR MUST pass all of the following before the Merge Owner integrates it:

1. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` pass with zero violations.
2. `find doc/06_spec -name '*_spec.spl' | wc -l` prints `0`.
3. `bin/simple test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` passes (`default <= 26`, `cli_main <= 1669`).
4. `SIMPLE_LIB=src bin/simple test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter` passes for `L5`/`L6`.
5. `<runtime> check src/compiler`, `src/lib`, `src/app/mcp`, `src/app/simple_lsp_mcp` pass cleanly.
6. Any sidecar-authored unit or SPipe spec is explicitly audited line-by-line by the Final Reviewer for real assertions (no `pass_todo`, no `expect(true).to_equal(true)`, no hardcoded stubs) and readable generated manuals in `doc/06_spec/`.
