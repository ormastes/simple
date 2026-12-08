# Implementation Plan — Carbon Large-App Offload Codegen (`1,000+` Modules)

**Feature Slug:** `carbon_large_app_offload_codegen`  
**Date:** 2026-12-08  
**Feature Requirements:** [carbon_large_app_offload_codegen.md](../../../02_requirements/feature/carbon_large_app_offload_codegen.md)  
**NFR Requirements:** [carbon_large_app_offload_codegen.md](../../../02_requirements/nfr/carbon_large_app_offload_codegen.md)  
**Architecture:** [carbon_large_app_offload_codegen.md](../../../04_architecture/compiler/carbon_large_app_offload_codegen.md)  
**Detail Design:** [carbon_large_app_offload_codegen_design_v1.md](../../../05_design/compiler/perf/carbon_large_app_offload_codegen_design_v1.md)  
**Agent Tasks:** [carbon_large_app_offload_codegen.md](../../agent_tasks/carbon_large_app_offload_codegen.md)

---

## 1. Delivery Waves (`CO-W0` – `CO-W5`)

| Wave | Scope | Primary Deliverables | Exit Criteria |
|---|---|---|---|
| **CO-W0** (Complete in Plan Branch) | Research, Final Requirements, Architecture, Design, Plans | 9 planning/design docs (Feature Option B + NFR Option NFR-2 finalized; no `src/` edits) | `direct-env-runtime-guard.shs --working` PASS; `0` `.spl` in `doc/06_spec/` |
| **CO-W1** | Canonical Prebuilt Carbon Pack `iface_digest` & Zero-Codegen (`BP-W4B-COMP-LINK-OPT` item 1 + `BP-W2`) | Upgrade `src/app/build/std_archive/{sidecar_main,std_archive}.spl` to emit `PrebuiltSidecarV1` via `prebuilt_combine_source_layers_v1` + unquote via `sdn_unquote`, read `config/build/carbon_lib_packs.sdn`, fail closed on missing sources, align `scripts/build/build-carbon-libs.shs`, admit via `prebuilt_admit_archive_v1` | `16/16` Carbon packs emit matching `iface_digest` + `spec_facts_digest`; two-app reuse logs `parsed=0, typed=0, lowered=0, emitted=0` |
| **CO-W2** | Deterministic Unit Offload Classifier (`true_per_file_src_to_obj_plan.md` `PR2c`/`PR4..PR6` + `generic_aop_macro_semantic_cache_plan` + `aop_directory_plan_cache`) | Implement `UnitOffloadClassifierV1` in `src/compiler/80.driver/driver_build/unit_offload_classifier_v1.spl` combining `advice_source_may_declare_v1`, `MacroForwardCandidateV1`, `unit_tldr_plan_with_sources_v1` (`tldr_summary_v1`), `ConcreteTldrKey`, `DirFactsKey`, `PointcutMatchKey`, `MacroDefKey`, `MacroExpandKey`, and `aop_match_cache_driver_v1` (`.rr` never a forward key input) | `100%` classification determinism; zero false `PURE_ORDINARY_OFFLOAD` on AOP/macro/`__init__`/fallback fixtures |
| **CO-W3** | Unified `--entry` & `--entry-closure` Single-Pass Unit Route (`true_per_file_src_to_obj_plan.md` `PR1`, `PR3` `#4962`, `BP-W4B` `0/1`-dirty) | Unify `native_build_main.spl` (`_run_native_build_worker_request_v1` & `native_build_focused_capsule_shards_v1`) onto `UnitInventoryManifestV1` + `UnitActionKeyV1` (`unit_action_key_v1.spl`) + `direct_fast_path_decide_v1` + `run_file_worker_pool_v1` / `native_file_unit_worker_loop_v1` + `unit_offload_dispatch.sdn` external seam (**zero** `use app.buildrunner.*`) | Both `--entry` and `--entry --entry-closure` use single-pass unit workers (`import_hir_lowered == 0` for pure units); `0`-dirty `<=25 ms`; `1`-dirty `<=250 ms`; `CLI_MAIN_CLOSURE_CEILING <= 1669` |
| **CO-W4** | Local `CarbonProcessPoolV1` + BuildRunner Remote Offload & Zero-Copy CAS Bridge (`dist_build_scheduler` + `BP-W4` + PR `#15374`) | Consume `unit_offload_dispatch.sdn` across subprocess/SDN boundary in `src/app/buildrunner/` (`compiler_service_adapter.spl`, `remote_host_v1.spl`, `remote_authority_v1.spl`, `distributed_submission.spl`, `unit_offload_cas_v1.spl`) -> `ObjectHandoffQueueV1` -> import & extend landed `src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl` (`LinkerTransportPlanV1`) into `link_engine_external.spl` / `link_recipe_cache.spl` | Ed25519 + epoch + CAS SHA-256 verification; `payload_writes_on_hit == 0`; byte-identical output across `in-process` / `local-pool` / `remote-offload`; fail-closed local fallback on tampered envelope |
| **CO-W5** | Large-App (`1,000+` Modules) SPipe & Perf Qualification (`BP-W5`/`BP-W6` + `memory_qualification_receipt_v1`) | Execute synthetic/real `1,000+`-module SPipe & benchmark suite on Linux + Windows; verify coordinator RSS `<= 256 MiB`, pure worker RSS `<= 1.2 GiB`, `adjudicate_carbon_memory_qual_v1`, `CLI_MAIN_CLOSURE_CEILING <= 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING <= 26` | All unit, integration, SPipe system specs, and Carbon gates PASS |

---

## 2. Existing Plan Reconciliation & Landed-vs-Remaining Delta

| Authoritative Plan / PR | Scope | Status (`614996471ee`) | Mapped Wave (`CO-W*`) & Remaining Work |
|---|---|---|---|
| [true_per_file_src_to_obj_plan.md](../build_system/true_per_file_src_to_obj_plan.md) | `PR1` (`[parse-closure]` single publish), `PR2b/2c` (`tldr_summary_v1.spl`, `SIMPLE_TLDR_IMPORTS=1`), `PR3` (`#4962` `native_file_unit_loop_v1.spl`), `PR4..PR6` / `G1..G3` (`generic-spec` fixpoint) | `PR2b/2c/PR3` **LANDED**; `PR1` **PARTIAL**; `PR4..PR6` **REMAINING** | `CO-W2` + `CO-W3` (unify `--entry` without `--entry-closure`, classify `[tldr-fallback]` & generic-instance gaps) |
| [making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md](making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md) | `BP-W4B-COMP-LINK-OPT`: `sidecar_main.spl` `iface_digest`, `0`-dirty warm restore, `1`-dirty `direct_fast_path_decide_v1`, `>1`-dirty worker pool | `0`/`1`-dirty **LANDED**; `sidecar_main.spl` & `>1`-dirty `--entry` **PARTIAL** | `CO-W1` (full `PrebuiltSidecarV1` + `std_archive.spl` unquoting + `build-carbon-libs.shs`) + `CO-W3` |
| [build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md](build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md) | `BP-W1..BP-W6` | `BP-W1..BP-W4` **LANDED**; `BP-W5..BP-W6` **REMAINING** | `CO-W1` (`BP-W2` prebuilt) + `CO-W5` (`BP-W5/W6` qualification) |
| [generic_aop_macro_semantic_cache_plan_2026-10-24.md](../cache/generic_aop_macro_semantic_cache_plan_2026-10-24.md) & [aop_directory_plan_cache_2026-10-30.md](../cache/aop_directory_plan_cache_2026-10-30.md) | `ConcreteTldrKey`, `DirFactsKey`, `PointcutMatchKey`, `MacroDefKey`, `MacroExpandKey`, `aop_selector_plan_acquire_v1` (`.rr` never forward input) | Contracts **LANDED**; classifier wiring **REMAINING** | `CO-W2` (`UnitOffloadClassifierV1` enforces `.rr` non-forward rule & barrier routing) |
| [dist_build_scheduler_2026-09-25.md](../build_system/dist_build_scheduler_2026-09-25.md) (+ `BP-W4`) | Distributed BuildRunner remote host execution | `remote_host_v1.spl` / `remote_authority_v1.spl` **LANDED**; `native_build_main` seam **REMAINING** | `CO-W4` (external subprocess/SDN seam preserving `CLI_MAIN_CLOSURE_CEILING <= 1669`) |
| [simple_compiler_offload_plan.md](../../platform/structural_compute/simple_compiler_offload_plan.md) | GPU/hybrid structural-compute (`QueryIR`/`MutationIR`) | **OUT OF SCOPE (`Proposed`, `0` live modules)** | Separate structural-compute lane (`60.mir_opt/structural_adapter/`, `85.mdsoc/feature/tagging/`); not BuildRunner `CO-W4` |
| PR **`#15374`** (`f3b89fa36d5`) | `object_handoff_link_bridge_v1.spl` (`LinkerTransportPlanV1`), `lto_bitcode_handoff_v1.spl`, `memory_qualification_receipt_v1.spl` | **LANDED** in `release/1.0.0`; external linker wiring **REMAINING** | `CO-W4` (import & extend `object_handoff_link_bridge_v1.spl` into `link_engine_external.spl` / `link_recipe_cache.spl`) + `CO-W5` |

---

## 3. Dependency Graph

```mermaid
flowchart LR
    W0["CO-W0: Research & Design Docs"] --> W1["CO-W1: Sidecar iface_digest & Prebuilt Packs"]
    W0 --> W2["CO-W2: UnitOffloadClassifierV1"]
    W1 --> W3["CO-W3: Unified --entry Unit Pool"]
    W2 --> W3
    W2 --> W4["CO-W4: Remote BuildRunner + LinkerTransportPlanV1"]
    W3 --> W4
    W4 --> W5["CO-W5: 1,000+ Module SPipe & Qualification"]
```

---

## 4. Mandatory Verification Gates Per Wave

1. `sh scripts/build/build-carbon-libs.shs --check-versions` (`16/16` packs, `0` cycles).
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`.
3. `find doc/06_spec -name '*_spec.spl' | wc -l` equals `0`.
4. `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl --mode=interpreter` (`CLI_MAIN_CLOSURE_CEILING <= 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING <= 26`).
5. `<runtime> check src/compiler`, `<runtime> check src/lib`, and `<runtime> check src/app/buildrunner` pass after code changes.
6. Lane SPipe specs under `test/03_system/compiler/build_perf/` pass with real assertions and generated Markdown manuals under `doc/06_spec/03_system/compiler/build_perf/`.
