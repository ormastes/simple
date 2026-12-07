# Carbon Compiler & BuildRunner Shared Memory Specification

> Shares one frozen provider table (`FPT1`) and file-backed object handoff descriptors across BuildRunner builds and compiler batches while reclaiming MIR batch allocations fail-closed before final link.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Carbon Compiler & BuildRunner Shared Memory Specification

Coordinates shared frozen provider tables (`FrozenProviderStoreV1`), file-backed object handoff (`ObjectHandoffQueueV1`), Carbon `FiberSchedV1` byte-bounded backpressure, AOP negative-match completeness witnesses (`PointcutMatchCacheV1`), and residual MIR batch reclamation (`BatchMemoryCountersV1`) across compiler workers and `BuildRunner` (`BuildRunnerSharedMemorySessionV1`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application / Compiler |
| Status | Active |
| Requirements | `doc/02_requirements/feature/carbon_compiler_buildrunner_shared_memory.md` (`REQ-MEM-001`..`REQ-MEM-008`) |
| Plan | `doc/03_plan/sys_test/carbon_compiler_buildrunner_shared_memory.md` |
| Design | `doc/05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md` |
| Source | `test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl` |
| Updated | 2026-12-07 |

## Scenarios & Verified Contracts

1. **Shared Provider Deduplication (`REQ-MEM-002`, `REQ-MEM-003`, `REQ-MEM-008`)**
   - `BuildRunnerSharedMemorySessionV1` publishes `core.io` generation 1 once (`provider_generations_resident == 1`).
   - 16 distinct importer overlays resolve local aliases against that single frozen generation with `inline_body_loads == 0`.
   - After `buildrunner_shared_mem_execute_pipelined_v1` completes, `provider_active_pins_after_run == 0` and SDN telemetry emits `buildrunner_shared_memory_receipt_v1`.
2. **Fail-Closed Pin Rollback, Paused Reader & Mid-Pipeline Cancellation (`REQ-MEM-004`, `REQ-MEM-008`)**
   - Missing provider pin requests roll back prior pins immediately (`active_build_pins.keys().len() == 0`).
   - While a paused reader holds generation 1, generation 2 is published and generation 1 stays pinned and intact; after a cancelled build (`cancel_after_steps = 2`), build pins clean up (`build-002` removed), and once the paused reader retires, eviction reclaims generation 1 while keeping generation 2.
3. **Batch MIR Reclamation, AOP Negative Match & Zero-Copy Object Handoff (`REQ-MEM-001`, `REQ-MEM-005`, `REQ-MEM-006`, `REQ-MEM-007`)**
   - Per-batch counters track live/peak/reclaimed MIR bytes and flush cleanly (`live_mir_modules == 0`, `modules_reclaimed == 1`).
   - Cached empty AOP match (`execution(trace_*)`) misses when generated join point `jp_gen` changes the directory facts witness.
   - `SmfObjectSpoolV1` adapts to `OBJ_BACKING_PINNED_FILE_RANGE` with `payload_writes_on_hit == 0`, disk reserve exhaustion returns `Err("disk-reserve-exhausted")`, `ObjectHandoffQueueV1` preserves link order `[late.o, unit.cached]`, and `ObjectWindowSessionV1` drops `live_window_bytes` to `0` after header indexing while serving bounded slice rereads.

## Recovery and Troubleshooting

- **Missing provider during `buildrunner_shared_mem_pin_build_v1`:** Any already-acquired leases in the same call are retired before returning `ok: false`. Re-publish missing provider artifacts before re-dispatching.
- **Disk reserve exhausted during object CAS publish:** Temporary staging directories are removed immediately with zero partial CAS blobs and zero leaked pin counts; free disk space or lower worker concurrency and retry.

## Observed Native Verification Evidence (Stage 2 `native-build --entry-closure`)

- Native verification executable (`/tmp/carbon-mem-verify/verify_bin`, 169 linked objects, pure-Simple Stage 2): **PASS** (exit 0, `ALL_NATIVE_VERIFICATIONS_PASSED`)
  - **Cut 1:** `CUT1_OK graph_bytes=4128 mir_container_bytes=1824` (live `rt_rc_share`, `rt_rc_count == 1`, `rt_rc_release`, `rt_heap_graph_bytes`, and 8-container `MirModule` claim/reclaim)
  - **Cut 2:** `CUT2_OK resident_bytes=371 evictions=1 shared_importers=16` (16 importer overlays resolved off one 371 B `FPT1` table with zero body loads; paused gen 17 held across gen 18 publish until retire)
  - **AOP Negative Match:** `AOP_OK matched_id=jp2`
  - **Cut 3:** `CUT3_OK ordered=2 window_peak=64 backpressure_pauses=1` (`SmfObjectSpoolV1` zero-write hits, disk-reserve/cancel recovery, `ObjectWindowSessionV1` `live_window_bytes=0` and byte-exact slice reread, Carbon `FiberSchedV1` backpressure)
  - **BuildRunner Shared Memory:** `BUILDRUNNER_OK pinned=1 resident=371 post_pins=0` (normal + mid-pipeline cancellation pin cleanup + SDN receipt)

</details>
