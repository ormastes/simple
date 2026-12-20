# Agent Tasks — Carbon Large-App Offload Codegen (`1,000+` Modules)

**Feature Slug:** `carbon_large_app_offload_codegen`  
**Date:** 2026-12-08  
**Feature Requirements:** [carbon_large_app_offload_codegen.md](../../02_requirements/feature/carbon_large_app_offload_codegen.md)  
**NFR Requirements:** [carbon_large_app_offload_codegen.md](../../02_requirements/nfr/carbon_large_app_offload_codegen.md)  
**Plan Reference:** [carbon_large_app_offload_codegen_plan_2026-12-08.md](../compiler/perf/carbon_large_app_offload_codegen_plan_2026-12-08.md)  
**System Test Plan:** [carbon_large_app_offload_codegen.md](../sys_test/carbon_large_app_offload_codegen.md)

---

## 1. Coordination, Sidecar Policy, Merge Owner & Final Reviewer

- **Merge Owner:** Carbon Coordinator (high-capability architect/integrator on `release/1.0.0`).
- **Final Reviewer:** Carbon Principal Reviewer (independent verification of `git diff`, Carbon 16-pack version bumps, slim-core closure ratchets `1669`/`26`, SPipe assertions, and Windows/POSIX parity).
- **Lower-Model Sidecar Policy:** `N/A` for implementation and SPipe qualification lanes (`CO-W1` through `CO-W5`) — compiler driver classification, Ed25519 completion verification, zero-copy CAS object handoff, and prebuilt ABI sidecar emission require full high-capability verification. (`CO-W0` planning lane also completed by high-capability architect.)
- **Isolation & Stop Guard:**
  - Every lane executes in its own isolated git worktree (`work/co-<lane>-20261208`) with zero overlapping modified files.
  - Max **6** verify/fix iterations per lane; never loop on already-green checks.

---

## 2. Disjoint Parallel Lanes (`CO-W0` – `CO-W5`)

| Lane ID | Wave | Exclusive Owned Paths | Sidecar | Exit Gate |
|---|---|---|---|---|
| `CO-W0-PLAN` | Wave 0 | `doc/01_research/{local,domain}/carbon_large_app_offload_codegen.md`, `doc/02_requirements/{feature,nfr}/carbon_large_app_offload_codegen.md`, `doc/04_architecture/compiler/carbon_large_app_offload_codegen.md`, `doc/05_design/compiler/perf/carbon_large_app_offload_codegen_design_v1.md`, `doc/03_plan/{compiler/perf,sys_test,agent_tasks}/carbon_large_app_offload_codegen*` | `N/A` | All 9 docs complete with final requirements (Feature Option B + NFR Option NFR-2); `direct-env-runtime-guard.shs --working` PASS; `0` `.spl` in `doc/06_spec/` |
| `CO-W1-PREBUILT-IFACE` | Wave 1 (`BP-W4B` item 1 + `BP-W2`) | `src/app/build/std_archive/{sidecar_main,std_archive}.spl`, `src/compiler/80.driver/libver/prebuilt.spl`, `scripts/build/build-carbon-libs.shs`, `test/01_unit/app/build/std_archive_*_spec.spl` | `N/A` | `sidecar_main.spl` emits full `PrebuiltSidecarV1` (`iface_digest` + `spec_facts_digest`) across all 16 packs; `std_archive.spl` unquotes via `sdn_unquote` / migrates `std_archive_admit` + `std_archive_admit_strict_v1` to `libver_parse_prebuilt_sidecar_v1` + `prebuilt_admit_archive_v1`; `parsed=0, typed=0, lowered=0, emitted=0` verified |
| `CO-W2-CLASSIFIER` | Wave 2 (`true_per_file` `PR2c`/`PR4..PR6` + `generic_aop_macro_semantic_cache_plan` + `aop_directory_plan_cache`) | `src/compiler/80.driver/driver_build/unit_offload_classifier_v1.spl`, `src/compiler/80.driver/{driver_advice_scan_v1,driver_unit_tldr_imports_v1,driver_tldr_surface_register_v1,driver_tldr_import_route_v1,driver_worker_surface_closure_v1}.spl`, `test/01_unit/compiler/driver/unit_offload_classifier_v1_spec.spl` | `N/A` | 4-class deterministic classifier (`PURE_ORDINARY_OFFLOAD`, `MACRO_BARRIER_LOCAL`, `AOP_WEAVE_LOCAL`, `TLDR_FALLBACK_LOCAL`) honoring `ConcreteTldrKey`, `DirFactsKey`, `PointcutMatchKey`, `MacroDefKey`, `MacroExpandKey` (`.rr` never a forward key input), `unit_tldr_surface_index_v1`, `driver_register_tldr_surfaces_v1`, and fail-closed tests on macro, `pc{...}`, `__init__.spl`, and missing `.hirkey` |
| `CO-W3-UNIFIED-POOL` | Wave 3 (`true_per_file` `PR1`/`PR3` `#4962` + `BP-W4B` `0/1`-dirty) | `src/app/cli/native_build_main.spl`, `src/compiler/80.driver/driver_build/{unit_action_key_v1,native_file_worker_v1,native_file_unit_loop_v1,direct_fast_path_v1,native_file_worker_incremental_v1,native_file_worker_incremental_io_v1}.spl` | `N/A` | Both `--entry` and `--entry --entry-closure` emit `UnitInventoryManifestV1` + `UnitActionKeyV1` (`unit_action_key_v1.spl`) and enter single-pass unit pool; `native_build_main.spl` crosses external `buildrunner` subprocess/SDN handoff (`unit_offload_dispatch.sdn`, **zero** static `use app.buildrunner.*`, `CLI_MAIN_CLOSURE_CEILING <= 1669`); `0`-dirty `<=25 ms`; `1`-dirty `<=250 ms` |
| `CO-W4-REMOTE-CAS-LINK` | Wave 4 (`dist_build_scheduler` + `BP-W4` + PR `#15374`) | `src/app/buildrunner/{main,cli,compiler_service_adapter,host_slots_v1,remote_host_v1,remote_authority_v1,distributed_submission,unit_offload_cas_v1}.spl`, `src/compiler/80.driver/driver_build/{object_handoff_descriptor_v1,lto_bitcode_handoff_v1}.spl`, `src/compiler/80.driver/cache/{binary_object_cas,cas_store}.spl`, `src/compiler/70.backend/linker/{object_handoff_link_bridge_v1,link_engine_external,link_recipe_cache}.spl` | `N/A` | Consumes `unit_offload_dispatch.sdn` via external BuildRunner CLI seam; `unit_offload_cas_lookup_v1` + `remote_verify_completion_v1` + `cas_store` / `binary_object_cas` (`payload_writes_on_hit == 0`) feed landed `object_handoff_link_bridge_v1.spl` (`LinkerTransportPlanV1`, **zero duplicate in `80.driver`**) extended into `link_engine_external.spl` / `link_recipe_cache.spl` (`linker_transport_plan.sdn`, `inputs_ordered: true`) with parity & fail-closed fallback PASS |
| `CO-W5-SPIPE-QUAL` | Wave 5 (`BP-W5`/`BP-W6` + PR `#15374` `memory_qualification_receipt_v1`) | `src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`, `test/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.md`, `test/05_perf/build_go_bun/*offload*` | `N/A` | All 6 `SCN-OFFLOAD-001..006` SPipe scenarios + `1,024`-module scale RSS/latency targets (`adjudicate_carbon_memory_qual_v1`) + `CLI_MAIN_CLOSURE_CEILING <= 1669` + `DEFAULT_COMPOSITION_CLOSURE_CEILING <= 26` PASS |

---

## 3. Parallel Execution Order

```mermaid
flowchart LR
    W0["CO-W0-PLAN (Final Reqs Selected)"] --> W1["CO-W1-PREBUILT-IFACE"]
    W0 --> W2["CO-W2-CLASSIFIER"]
    W1 --> W3["CO-W3-UNIFIED-POOL"]
    W2 --> W3
    W2 --> W4["CO-W4-REMOTE-CAS-LINK"]
    W3 --> W4
    W3 --> W5["CO-W5-SPIPE-QUAL"]
    W4 --> W5
```

- **Batch 1 (Parallel after Wave-0 merge):** `CO-W1-PREBUILT-IFACE` and `CO-W2-CLASSIFIER` execute concurrently on completely disjoint file sets.
- **Batch 2 (Staged `CO-W3` -> `CO-W4`):** `CO-W3-UNIFIED-POOL` lands the unified `UnitInventoryManifestV1`, `UnitActionKeyV1`, and `unit_offload_dispatch.sdn` subprocess seam in `native_build_main.spl` (keeping `CLI_MAIN_CLOSURE_CEILING <= 1669`); `CO-W4-REMOTE-CAS-LINK` depends on `CO-W3` (`W3 --> W4`, matching `carbon_large_app_offload_codegen_plan_2026-12-08.md`) to implement BuildRunner remote offload, `unit_offload_cas_lookup_v1`, `unit_offload_receipt.sdn`, and `object_handoff_link_bridge_v1.spl` integration into `link_engine_external.spl` / `link_recipe_cache.spl`.
- **Batch 3 (Final Qualification):** `CO-W5-SPIPE-QUAL` runs end-to-end SPipe + `1,024`-module Linux/Windows verification and generates `doc/06_spec/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.md`.
