# Implementation Plan — Carbon-Integrated Compiler & Runner Memory Optimization

**Date:** 2026-12-07  
**Branch:** `release/1.0.0` (base `eb61c873261` / `6378f30a7999`)  
**Design:** [carbon_compiler_runner_memory_design_v1.md](../../../05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md)  
**Agent Tasks:** [carbon_compiler_runner_memory.md](../../agent_tasks/carbon_compiler_runner_memory.md)

---

## Scope & Phasing

### Phase 1 — First Implementation Cut (This PR)

1. **Cut 1: Residual Batch Memory Counters & Fail-Closed MIR Reclamation**
   - Add `src/compiler/80.driver/driver_build/batch_memory_reclaim_v1.spl` defining `BatchMemoryCountersV1`, SDN reporting (`batch_memory_counters_to_sdn_v1`), injectable `BatchReclaimPortV1`, and `rt_rc_share`/`rt_rc_release`/`rt_heap_graph_bytes` wrappers.
   - Integrate counters into `NativeStagedCodegenStateV1`, claim lowered MIR modules on demand (`SIMPLE_BATCH_MIR_RECLAIM=1`) in `driver_pipeline_lowering.spl`, and evict + release them AFTER `compile_to_native`, initializer capture, SMF part recording, and shard publish finish in `driver_aot_pipeline.spl`.
2. **Cut 2: Frozen Provider Declaration Table (`FPT1`) & Private Importer Overlay**
   - Add `src/compiler/20.hir/frozen_provider_table_v1.spl` implementing the pseudo-immutable lifecycle (`Build -> Seal -> Name -> Publish -> Borrow -> Rewrite -> Retire`), validated binary encoding/decoding, bounded pin-aware LRU store (`FrozenProviderStoreV1`), immutable file publish (`file_publish_noreplace_raw` + bounded verification), private `ImporterBindingOverlayV1`, ordinary vs inline invalidation, and SDN metrics.
3. **Cut 3: File-Backed Object Handoff Descriptor & Carbon Backpressure**
   - Add `src/compiler/80.driver/driver_build/object_handoff_descriptor_v1.spl` integrating `SmfObjectSpoolV1`, `binary_object_cas.spl`, and Carbon `FiberSchedV1` (`max_queued_bytes` / `queued_bytes` / `backpressure_pauses`).
   - Implement pre-emission routing, exact-hit zero-copy pinning (`payload_writes_on_hit == 0`), atomic publish with disk-reserve & cancellation safety, deterministic logical input ordering, `NativeLinkConfig` path recipe export, and `ObjectWindowSessionV1` (one-object header indexing + immediate release + bounded file-range slice reads).
4. **BuildRunner Shared-Memory Session & SPipe Qualification**
   - Add [shared_memory_session_v1.spl](../../../../src/app/buildrunner/shared_memory_session_v1.spl) (`BuildRunnerSharedMemorySessionV1`) to pin shared frozen provider generations once per build ID across `compiler_service_execute_pipelined_v1`, fail-closed rollback on missing providers, unconditional pin/eviction cleanup on completion or cancellation, and SDN telemetry receipts.
   - Add SPipe requirements ([carbon_compiler_buildrunner_shared_memory.md](../../../02_requirements/feature/carbon_compiler_buildrunner_shared_memory.md)), system test plan ([carbon_compiler_buildrunner_shared_memory.md](../../sys_test/carbon_compiler_buildrunner_shared_memory.md)), executable system spec ([carbon_shared_memory_efficiency_spec.spl](../../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl)), unit specs under `test/01_unit/compiler/memory/`, and SPipe manual ([carbon_shared_memory_efficiency_spec.md](../../../06_spec/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.md)).

### Phases 3–4 — Parse-Session Ownership, Driver HIR Bridge & RO `MAP_SHARED` (Current Cut)

- **Phase 3A (`src/compiler/10.frontend/parse_session_owner_v1.spl`):** **Implemented.** Places flat AST module-global pool snapshots (`flat_pools_dump_all`, `flat_pools_restore_all`, `reset_all_pools`) behind explicit task ownership (`ParseSessionRegistryV1`), blocking foreign resets and preserving per-task snapshots across yield/resume.
- **Phase 3B (`src/compiler/80.driver/driver_frozen_provider_bridge_v1.spl`):** **Implemented.** Bridges real `HirModule` declarations and `HirModule.imports` directly into `FrozenProviderStoreV1` (`FPT1`) and private `ImporterBindingOverlayV1` tables with SDN dedup accounting (`replicated_rows_avoided`).
- **Phase 4 (`src/runtime/runtime_file_view.c`, `src/compiler_rust/runtime/src/file_view.rs`, `src/lib/nogc_sync_mut/io/read_only_file_view.spl`):** **Implemented.** Adds persistent read-only `MAP_SHARED` (`CreateFileMappingW`/`MapViewOfFile` on Win32) mapping primitives (`rt_file_view_map_ro_open_v1`, `_size_v1`, `_read_slice_v1`, `_read_u32_le_v1`, `_close_v1`), passing `I7` C/Rust dual-implementation parity, C `fork()` selfcheck, and `PersistentMappedFileViewV1` wrapper tests.

### Phases 2, 5–6 — Remaining Integration & Qualification Infrastructure (Current Cut)

- **Phase 2 Activation Gate (`src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`):** **Implemented.** Provides fail-closed Stage-3 default-enablement readiness gating (`evaluate_driver_memory_activation_v1`) over `SIMPLE_BATCH_MIR_RECLAIM=1` + `SIMPLE_BUILD_SESSION_END=1` (requiring zero residual live MIR, zero cross-module escape audit failures, and zero leaked pins before switching from opt-in to default). Matched full-repo Stage-3 bootstrap cgroup verification on a live runtime remains a runtime qualification run.
- **Phase 4→2 `FPT1` Mmap Bridge (`src/compiler/20.hir/frozen_provider_mmap_v1.spl`, `frozen_provider_mmap_live_port_v1.spl`):** **Implemented.** Connects `FPT1` storage artifacts to `PersistentMappedFileViewV1` via an injectable port, validating minimum framing (`>= 116 B`) and `"FPT1"` magic (`0x31545046`) fail-closed.
- **Phase 5A Linker Transport Bridge (`src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl`):** **Implemented.** Converts `ObjectHandoffQueueV1` into ordered `LinkerTransportPlanV1` recipes supporting embedded buffers under byte caps, overflow/external path spills, `PinnedFileRange` zero-copy hits (`payload_writes_on_hit == 0`), archive duplicate preservation, and bounded `ObjectWindowSessionV1` indexing (`window_live_bytes_after_index == 0`).
- **Phase 5B TestRunner Shared Inventory (`src/lib/nogc_sync_mut/test_runner/shared_memory_inventory_v1.spl`):** **Implemented.** Shares generation-pinned test inventories, image artifacts, and immutable fixture templates across workers while isolating per-worker mutable state in `TestWorkerPrivateOverlayV1` and enforcing pin-protected eviction.
- **Phase 6A/6B LTO Bitcode Handoff & `peer-qualification-v2` Gate (`lto_bitcode_handoff_v1.spl`, `memory_qualification_receipt_v1.spl`, `test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs`):** **Implemented.** Enforces producer MIR retirement before LTO bitcode admission, bounds ThinLTO / Full LTO concurrency against memory budgets, emits `peer-qualification-v2` SDN receipts (preserving explicit `null` + `unavailable_reason` on missing RSS/PSS counters), and enforces Carbon thresholds (`<= 6144 MiB`, `<= +5%`, `<= 500 ms` warm lib) in POSIX `--selftest` / `--receipt` gate scripts. Full hardware-measured ThinLTO/Full LTO and `peer-qualification-v2` bootstrap matrix runs depend on a matched live runtime.

---

## Verification Gate (Phase 1)

- Pure-Simple Stage 2 (`native-build` and `compile --format=smf`) compiles all modified driver modules and executes a native verification binary testing Cut 1 real `rt_rc_share`/`rt_rc_release` reclamation, Cut 2 `FPT1` seal/decode/publish/pin/overlay/inline paths, Cut 3 `ObjectHandoffQueueV1` + `FiberSchedV1` + `binary_object_cas_put` + `ObjectWindowSessionV1`, and all 6 acceptance scenarios.
- `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` PASS.
- `sh test/05_perf/compiler/driver/prehir_floor_rss_budget.shs --selftest` and `sh test/05_perf/compiler/hir/hir_rss_slope_budget.shs --selftest` PASS.
- `find doc/06_spec -name '*_spec.spl' | wc -l` outputs `0`.
