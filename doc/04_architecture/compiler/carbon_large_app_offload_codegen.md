# Architecture — Carbon Large-App Offload Codegen (`1,000+` Modules)

**Feature Slug:** `carbon_large_app_offload_codegen`  
**Date:** 2026-12-08  
**Architecture Style:** MDSOC (Multi-Dimensional Separation of Concerns) + Carbon 16-Pack DAG  
**Feature Requirements:** [carbon_large_app_offload_codegen.md](../../02_requirements/feature/carbon_large_app_offload_codegen.md)  
**NFR Requirements:** [carbon_large_app_offload_codegen.md](../../02_requirements/nfr/carbon_large_app_offload_codegen.md)  
**Companion Designs:**
- [carbon_compiler_runner_memory_design_v1.md](../../05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md)
- [build_performance_to_beat_go_and_bun_carbon_architecture_v1.md](../../05_design/compiler/perf/build_performance_to_beat_go_and_bun_carbon_architecture_v1.md)
- [making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md](../../03_plan/compiler/perf/making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md)
- [true_per_file_src_to_obj_plan.md](../../03_plan/compiler/build_system/true_per_file_src_to_obj_plan.md)
- [generic_aop_macro_semantic_cache_plan_2026-10-24.md](../../03_plan/compiler/cache/generic_aop_macro_semantic_cache_plan_2026-10-24.md)
- [dist_build_scheduler_2026-09-25.md](../../03_plan/compiler/build_system/dist_build_scheduler_2026-09-25.md)

---

## 1. Architectural Overview & Problem Alignment

To scale `native-build` cleanly across `1,000+`-module Simple applications while preserving `0` slim-core closure growth (`CLI_MAIN_CLOSURE_CEILING = 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`), the architecture unifies four orthogonal mechanisms onto existing Carbon packs:

1. **Unified Single-Pass Unit Route (`--entry` and `--entry --entry-closure`):** Both positional `--entry` and `--entry --entry-closure` emit one canonical `UnitInventoryManifestV1` from `CompilerSourceAuthorityV1` (`SCV`), pass through `direct_fast_path_decide_v1` (0-dirty restore, 1-dirty inline), and enter the unified `run_file_worker_pool_v1` -> `native_file_unit_worker_loop_v1` (`src -> HIR -> MIR -> .o`) without falling back to in-process HIR (`worker_hir_pool_skip_without_closure_v1`) or two-pass `run_mir_shards`.
2. **Deterministic Pre-Dispatch Unit Offload Classifier (`UnitOffloadClassifierV1`):** Before spawning local or remote workers, each non-prebuilt unit is deterministically partitioned into one of four classes using only lexical/surface/TLDR/macro-forward facts:
   - `PURE_ORDINARY_OFFLOAD` (`parsed = own`, `import_hir_lowered = 0`, zero `pc{...}` AOP, zero `macro`, zero `[tldr-fallback]`) -> eligible for **local pool AND remote BuildRunner offload**.
   - `MACRO_BARRIER_LOCAL` (`MacroForwardCandidateV1` definitions/uses or incomplete/unknown candidate) -> ordered locally by Tarjan SCC wave (`has_macro_barrier`).
   - `AOP_WEAVE_LOCAL` (`advice_source_may_declare_v1 == true` or incomplete `PointcutDirChangeV1` directory witness) -> ordered locally after aspect facts (`has_aop_barrier`).
   - `TLDR_FALLBACK_LOCAL` (`/__init__.spl`, missing `.tldr`/`.hirkey` nominal/const/enum/trait provider, or `body_contract`) -> scheduled locally with bounded fallback telemetry.
3. **Hybrid Local Pool + Signed Remote BuildRunner Offload with Zero-Copy CAS Handoff:** `PURE_ORDINARY_OFFLOAD` units are dispatched locally via `run_file_worker_pool_v1` (`CarbonProcessPoolV1`) or—when remote offload is enabled—handed off across an external `buildrunner` subprocess/tool seam (`optional_tool_dispatch_v1` pattern, emitting `unit_offload_dispatch.sdn`) with **zero** static `use app.buildrunner.*` imports inside `native_build_main.spl`. Inside `src/app/buildrunner/`, `compiler_service_adapter.spl` + `host_slots_v1.spl` + `remote_host_v1.spl` + `distributed_admission.spl` schedule enrolled remote BuildRunner hosts. Remote completions must pass Ed25519 + epoch + grant verification (`RemoteCompletionEnvelopeV1`, `remote_verify_completion_v1`) and CAS SHA-256 verification (`binary_object_cas.spl` / `cas_store.spl`), returning `ObjectHandoffDescriptorV1` entries into the landed `LinkerTransportPlanV1` (`src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl`) with `payload_writes_on_hit == 0`.
4. **Canonical `iface_digest` Prebuilt Carbon Packs (`parsed=0, typed=0, lowered=0, emitted=0`):** `src/app/build/std_archive/sidecar_main.spl` becomes the single canonical emitter of `PrebuiltSidecarV1` (`libver_emit_prebuilt_sidecar_v1`) across all 16 packs in `config/build/carbon_lib_packs.sdn`, `std_archive.spl` unquotes via `sdn_unquote` / `libver_parse_prebuilt_sidecar_v1`, `scripts/build/build-carbon-libs.shs` delegates to `sidecar_main.spl`, and admitted packs link via `prebuilt_admit_archive_v1` + `OBJ_BACKING_PINNED_FILE_RANGE`.

```mermaid
flowchart TD
    CLI["CLI Entry (native_build_main.spl)"] --> SCV["SCV Authority & Warm Receipt Check"]
    SCV -->|"0 dirty + warm hit"| RESTORE["Atomic Artifact Restore (0 compile, 0 link)"]
    SCV -->|"miss / dirty > 0"| PREBUILT["Carbon 16-Pack Prebuilt Resolver (prebuilt_admit_archive_v1)"]
    PREBUILT -->|"parsed=0, typed=0, lowered=0, emitted=0"| LINK_PLAN["LinkerTransportPlanV1 (Pinned Archive Descriptors)"]
    SCV -->|"app units"| INV["Unified UnitInventoryManifestV1 (--entry & --entry-closure)"]
    INV --> FPATH["direct_fast_path_decide_v1 (1-dirty inline cutoff)"]
    FPATH -->|"<= cutoff"| INPROC["Direct In-Process Unit"]
    FPATH -->|"> cutoff"| CLASSIFY["UnitOffloadClassifierV1"]
    CLASSIFY -->|"PURE_ORDINARY_OFFLOAD"| SCHED["Local CarbonPool or External BuildRunner Subprocess (SDN Handoff)"]
    CLASSIFY -->|"MACRO_BARRIER_LOCAL / AOP_WEAVE_LOCAL / TLDR_FALLBACK_LOCAL"| LOCAL_UNIT["Local Bounded Unit Pool (native_file_unit_worker_loop_v1)"]
    SCHED -->|"local slot"| LOCAL_UNIT
    SCHED -->|"remote subprocess seam"| REMOTE["BuildRunner RemoteHostExecutionV1 + RemoteCompletionEnvelopeV1"]
    REMOTE --> VERIFY["Ed25519 + Epoch + CAS SHA-256 Verification"]
    VERIFY -->|"verified"| HANDOFF["ObjectHandoffQueueV1 (Zero-Copy CAS PinnedRange)"]
    VERIFY -->|"verify fail / timeout"| LOCAL_UNIT
    LOCAL_UNIT --> HANDOFF
    INPROC --> HANDOFF
    HANDOFF --> LINK_PLAN
    LINK_PLAN --> LINKER["link_engine_external / link_recipe_cache -> Output"]
```

---

## 2. MDSOC Layering & Carbon 16-Pack Mapping

All new capabilities map strictly onto existing MDSOC tiers and the 16 packs in `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`) without introducing cyclic pack dependencies or new default CLI imports:

| MDSOC Dimension / Layer | Carbon Pack (`carbon_lib_packs.sdn`) | Owning Source Modules | Architectural Responsibility |
|---|---|---|---|
| **Common Contracts & Schedulers** | `simple_common` (`1.9.0`) | `src/lib/common/task_runner/{compiler_service,fiber_scheduler,scheduler,append_journal}.spl`, `src/lib/common/build_manager/contracts.spl` | Pure `CompilerServiceRequestV1`, `PipelineUnitV1` (`has_macro_barrier`, `has_aop_barrier`), `CarbonProcessPoolV1`, `BuildTaskV1`. |
| **Host Capacity & SCV** | `simple_nogc_sync_mut` (`1.7.0`), `simple_nogc_async_mut` (`1.9.0`) | `src/lib/scv/`, `src/lib/nogc_sync_mut/host_limits.spl`, `src/lib/nogc_sync_mut/io/host_capacity.spl` | Immutable `CompilerSourceAuthorityV1` generation handle, cgroup/RAM probing, env/process facades (`direct-env-runtime-guard`). |
| **Frontend Lexical / Parse CAS** | `compiler_front` (`1.1.0`) | `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl`, `src/compiler/10.frontend/core/lexer_struct.spl` | Parse CAS + `core_lexer_next_token` backing `advice_source_may_declare_v1` and `tldr_frozen_span_projection_v1`. |
| **HIR Frozen Surfaces** | `compiler_hir` (`1.0.0`) | `src/compiler/20.hir/frozen_provider_table_v1.spl`, `src/compiler/20.hir/hir_lowering/module_surface_from_tldr_v1.spl` | `FrozenProviderStoreV1` (`FPT1`) and TLDR-derived `ModuleSurface` views (`import_hir_lowered = 0`). |
| **MIR Reclamation** | `compiler_mir` (`1.3.0`) | `src/compiler/50.mir/`, `src/compiler/60.mir_opt/` | Per-unit MIR lowering and batch reclamation (`SIMPLE_BATCH_MIR_RECLAIM=1`). |
| **Backend & Linker Transport** | `compiler_codegen` (`1.2.0`) | `src/compiler/70.backend/linker/{object_handoff_link_bridge_v1,link_engine_external,link_recipe_cache}.spl` | Extends landed `object_handoff_link_bridge_v1.spl` (`LinkerTransportPlanV1`, `linker_transport_plan_from_queue_v1`) into `link_engine_external.spl` / `link_recipe_cache.spl` for prebuilt `.a` + `.o` descriptors with cached archive indices and section GC. |
| **Driver Classification, Offload & Prebuilt** | `compiler_driver` (`1.6.0`) | `src/compiler/80.driver/driver_build/`, `src/compiler/80.driver/cache/{binary_object_cas,cas_store,action_key,binary_object_action,tldr_summary_v1,aop_match_cache_driver_v1,macro_forward_*}.spl`, `src/compiler/80.driver/libver/prebuilt.spl`, `src/compiler/80.driver/{driver_advice_scan_v1,driver_unit_tldr_imports_v1,driver_tldr_surface_register_v1,driver_tldr_import_route_v1,driver_worker_surface_closure_v1}.spl` | `UnitOffloadClassifierV1` (`ConcreteTldrKey`, `DirFactsKey`, `PointcutMatchKey`, `MacroDefKey`, `MacroExpandKey`; `.rr` non-forward), `UnitActionKeyV1`, `UnitInventoryManifestV1`, `ObjectHandoffQueueV1`, `lto_bitcode_handoff_v1`, `memory_qualification_receipt_v1`, `binary_object_cas` / `cas_store`, `prebuilt_admit_archive_v1`. |
| **CLI, BuildRunner & Sidecar Tooling (Out of Slim-Core Core)** | App Leaves (`src/app/**`) | `src/app/cli/native_build_main.spl` (SDN subprocess seam only), `src/app/buildrunner/{host_slots_v1,compiler_service_adapter,remote_host_v1,remote_authority_v1,distributed_admission,distributed_submission,unit_offload_cas_v1}.spl`, `src/app/build/std_archive/{sidecar_main,std_archive}.spl` | Coordinator SDN dispatch seam, BuildRunner remote signed execution/CAS lookup (`unit_offload_cas_lookup_v1`), `sidecar_main.spl` + `std_archive.spl` unquoted admission. |

---

## 3. Slim-Core Closure Bound Enforcement (`1669` / `26`)

Measured in `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`:
- `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26` (`src/compiler/15.blocks/blocks/default_composition.spl`)
- `CLI_MAIN_CLOSURE_CEILING = 1669` (`src/app/cli/main.spl`)

**Structural Rules to Guarantee `0` Closure Growth:**
1. `src/app/cli/main.spl:18 -> src/app/cli/_CliMain/main_and_help.spl:61` statically imports `app.cli.native_build_main` (`run_native_build_worker`). Therefore `native_build_main.spl` is INSIDE the `CLI_MAIN_CLOSURE_CEILING = 1669` closure and MUST NOT gain any static `use` edge into `app.buildrunner.*`, `app.bootstrap_builder.*`, `app.build.std_archive.*`, or `app.llm_caret.*`.
2. Remote offload transport (`compiler_service_adapter`, `RemoteHostExecutionV1`, `RemoteCompletionEnvelopeV1`, `distributed_admission`, `distributed_submission`, `unit_offload_cas_v1`) stays isolated inside `src/app/buildrunner/`. `native_build_main.spl` crosses an external subprocess/tool seam (`optional_tool_dispatch_v1` pattern: spawning `simple_buildrunner` or `bin/simple run src/app/buildrunner/main.spl` with `--offload-dispatch unit_offload_dispatch.sdn` and reading back `unit_offload_receipt.sdn` + `linker_transport_plan.sdn`), adding **zero** modules to `CLI_MAIN_CLOSURE_CEILING = 1669`.
3. `UnitOffloadClassifierV1` and `UnitActionKeyV1` live in `compiler_driver` (`src/compiler/80.driver/driver_build/`), and `LinkerTransportPlanV1` already lives in `compiler_codegen` (`src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl`), using only `simple_common` / `compiler_front` / `compiler_driver` primitives already in closure (never duplicating `LinkerTransportPlanV1` in `80.driver`).
4. `sidecar_main.spl` is a standalone build-tool entrypoint (`bin/simple run src/app/build/std_archive/sidecar_main.spl`) never imported by `src/app/cli/main.spl`.

---

## 4. Offload Sequence & Fail-Closed Authority Boundary

```mermaid
sequenceDiagram
    participant Coord as "Coordinator (native_build_main)"
    participant Class as "UnitOffloadClassifierV1"
    participant Local as "Local Unit Worker Pool"
    participant Runner as "BuildRunner Remote Host"
    participant CAS as "BinaryObjectCas + ObjectHandoffQueueV1"
    participant Link as "LinkerTransportPlanV1"

    Coord->>Class: "Classify UnitInventoryManifestV1 (SDN)"
    Class-->>Coord: "PURE_ORDINARY_OFFLOAD vs LOCAL_BARRIER lists"
    par "Local Barrier Units (Macro / AOP / TLDR-Fallback)"
        Coord->>Local: "Dispatch SCC-ordered local units"
        Local->>CAS: "Put .o + verify SHA-256"
    and "Pure Ordinary Units (Remote Subprocess Seam)"
        Coord->>Runner: "Subprocess (unit_offload_dispatch.sdn) -> BuildTaskV1 + UnitActionKeyV1"
        Runner-->>Coord: "RemoteCompletionEnvelopeV1 (Ed25519) + unit_offload_receipt.sdn"
        Coord->>Coord: "remote_verify_completion_v1 (epoch, grant, signature)"
        alt "Signature & CAS SHA-256 valid"
            Coord->>CAS: "Admit zero-copy PinnedFileRange into ObjectHandoffQueueV1"
        else "Signature/epoch/CAS mismatch or timeout"
            Coord->>Local: "Fail-closed local fallback for affected unit(s)"
        end
    end
    Coord->>Link: "Emit LinkerTransportPlanV1 (ordered objects + prebuilt .a packs)"
    Link-->>Coord: "Linked executable + SDN phase/offload receipt"
```
