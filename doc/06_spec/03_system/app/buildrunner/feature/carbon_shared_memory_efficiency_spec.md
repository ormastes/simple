# Carbon Compiler & BuildRunner Shared Memory Specification

> Shares one frozen provider table (`FPT1`) and file-backed object handoff descriptors across BuildRunner builds and compiler batches while reclaiming MIR batch allocations fail-closed before final link.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Carbon Compiler & BuildRunner Shared Memory Specification

Coordinates shared frozen provider tables (`FrozenProviderStoreV1`), file-backed object handoff (`ObjectHandoffQueueV1`), Carbon `FiberSchedV1` byte-bounded backpressure, AOP negative-match completeness witnesses (`PointcutMatchCacheV1`), and residual MIR batch reclamation (`BatchMemoryCountersV1`) across compiler workers and `BuildRunner` (`BuildRunnerSharedMemorySessionV1`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application / Compiler |
| Status | Active |
| Requirements | `doc/02_requirements/feature/carbon_compiler_buildrunner_shared_memory.md` (`REQ-MEM-001`..`REQ-MEM-015`) |
| Plan | `doc/03_plan/sys_test/carbon_compiler_buildrunner_shared_memory.md` |
| Design | `doc/05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md` |
| Source | `test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl` |
| Updated | 2026-12-08 |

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
4. **Parse-Session Ownership, Driver HIR->FPT1 Bridge & Persistent `MAP_SHARED` File View (`REQ-MEM-009`, `REQ-MEM-010`, `REQ-MEM-011`)**
   - `ParseSessionRegistryV1` (`parse_session_owner_v1.spl`) with separated thin live adapter (`parse_session_live_port_v1.spl`) saves per-task flat-AST pool snapshots on yield, clears suspended snapshot payloads on resume (`blob_bytes == 0` single physical backing), and blocks foreign task resets (`blocked_foreign_resets`).
   - `driver_frozen_provider_publish_hir_module_v1` and `driver_frozen_provider_bind_importer_v1` (`driver_frozen_provider_bridge_v1.spl`) project `HirModule` declarations into one sealed `FPT1` generation, bind 16 distinct importer overlays with zero ordinary body loads, and report SDN dedup telemetry (`replicated_rows_avoided`).
   - `PersistentMappedFileViewV1` (`read_only_file_view.spl`) backed by `rt_file_view_map_ro_*_v1` in C (`src/runtime/runtime_file_view.c`) and Rust (`src/compiler_rust/runtime/src/file_view.rs`, `I7` parity) maps immutable files read-only via `MAP_SHARED` (`CreateFileMappingW`/`MapViewOfFile` on Win32) and closes the source descriptor immediately for zero fd leaks.
5. **Linker Transport Bridge, Shared TestRunner Inventory, `FPT1` Mmap Adapter, LTO Gate & `peer-qualification-v2` (`REQ-MEM-012`..`REQ-MEM-015`)**
   - `linker_transport_plan_from_queue_v1` (`src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl`) converts `ObjectHandoffQueueV1` into ordered `LinkerTransportPlanV1` recipes without mutating caller queues, routes embedded buffers up to `max_buffer_total_bytes` while spilling excess buffers onto spool/CAS files, preserves duplicate archives and `PinnedFileRange` zero-copy hits (`payload_writes_on_hit == 0`), and indexes headers through `ObjectWindowSessionV1` (`window_live_bytes_after_index == 0`).
   - `test_shared_inventory_*_v1` (`src/lib/nogc_sync_mut/test_runner/shared_memory_inventory_v1.spl`) pins generation-scoped inventories, images, and fixtures per worker, isolates per-worker outputs in `TestWorkerPrivateOverlayV1`, and protects pinned generations from eviction until worker retirement.
   - `frozen_provider_mmap_attach_v1` (`src/compiler/20.hir/frozen_provider_mmap_v1.spl`, with live adapter in `frozen_provider_mmap_live_port_v1.spl`) attaches `PersistentMappedFileViewV1` read-only over `FPT1` tables and rejects invalid sizes (`< 116 B`) or bad `"FPT1"` magic fail-closed by closing the view immediately.
   - `lto_handoff_admit_unit_v1` & `lto_handoff_compute_plan_v1` (`src/compiler/80.driver/driver_build/lto_bitcode_handoff_v1.spl`) refuse bitcode admission while `BatchMemoryCountersV1.live_mir_modules > 0`, bound ThinLTO/Full LTO concurrency against memory budgets, and emit sorted `OBJ_INPUT_BITCODE` handoff descriptors.
   - `evaluate_driver_memory_activation_v1`, `adjudicate_carbon_memory_qual_v1`, and `carbon_memory_qual_to_peer_v2_sdn_v1` (`src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`) gate Stage-3 default readiness (`SIMPLE_BATCH_MIR_RECLAIM=1` + `SIMPLE_BUILD_SESSION_END=1`) and emit `peer-qualification-v2` SDN receipts preserving explicit `null` + `unavailable_reason` when RSS/PSS metrics are unavailable.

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

### Phase 3 & 4 Verification Evidence (2026-12-08)

- **Lane A (`verify_p3a_bin`, pure-Simple Stage 2 `native-build --threads 8`, 2 linked objects):** **PASS** (exit 0)
  - Output: `PHASE3A_OK yield_saves=2 resume_restores=1 blocked_foreign_resets=1` (verifies single-backing snapshot clear `blob_bytes == 0` on resume and foreign-reset rejection).
- **Lane C (`LANE_C_ALL_PASS`, C selfcheck + Rust metadata + static guards + 4 `.smf` compiles):** **PASS** (exit 0)
  - `sh scripts/check/check-runtime-file-view.shs`: `rt_file_view_selfcheck: PASS` (persistent `MAP_SHARED` `FPT1` magic/slice/u32_le/bounds, closed-fd persistence, stale-handle rejection, 0-byte & >64KB cases, POSIX `fork()` + `waitpid()` cross-process test).
  - `rustc --edition 2021 --emit=metadata --crate-type lib src/compiler_rust/runtime/src/file_view.rs`: **PASS** (`RUST_FILE_VIEW_META_OK`). Note: offline `cargo test --offline -p simple-runtime --test file_view_capability` could not execute due to uncached `anes v0.1.6`; verified instead via `rustc --emit=metadata`, `sh scripts/check/check-rt-dual-implementation-ratchet.shs` (`0` new single-lane `rt_file_view_map_ro_*_v1` symbols), and C `fork()` selfcheck.
  - `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard`.
  - `find doc/06_spec -name '*_spec.spl' | wc -l`: `SPEC_SPL_COUNT=0`.
  - Stage 2 `compile --format=smf` on `read_only_file_view.spl`, `parse_session_owner_v1.spl`, `parse_session_live_port_v1.spl`, and `driver_frozen_provider_bridge_v1.spl`: all **PASS** (`LANE_C_ALL_PASS`).

### Phase 2, 5 & 6 + Memory Improvement Verifier Evidence (2026-12-08)

- **V1 (`carbon_memory_qualification_gate.shs --selftest` + guards):** **PASS** (exit 0; `STATUS: PASS carbon-memory-qualification-gate --selftest`, `STATUS: PASS direct-env-runtime-guard`, `SPEC_SPL_COUNT=0`).
- **V2 (`verify_phase256_bin`, pure-Simple Stage 2 `native-build --entry-closure --threads 8`, 165 linked objects):** **PASS** (exit 0; `/usr/bin/time -v` Max RSS = `2,144 KiB`)
  - `LANE1_OK buffers=1 spilled=1 hits=2 ext_paths=5`
  - `LANE2_OK evictions=1 copies_avoided=1 mmap_closes=2`
  - `LANE3_OK thin_jobs=2 full_jobs=1 rejected=1`
  - `LANE4_OK verdict=pass unavail=unavailable`
  - `ALL_PHASE256_VERIFICATIONS_PASSED`
- **V3 (Stage 2 `compile --format=smf` across all 6 new modules):** **PASS** (exit 0; `VERIFY_V3_ALL_SMF_PASS` + post-fix re-compile of `object_handoff_link_bridge_v1.spl` -> `build/tmp/ohlb.smf`, `27,208 B`).
- **Carbon Memory Improvement Verifier (`check_carbon_memory_improvement.shs --run --stage2 ...` via `carbon-improvement-checker`):** **PASS** (exit 0; `STATUS: PASS check-carbon-memory-improvement`)
  - Real `16 MiB` `FPT1` `MAP_SHARED` (`runtime_file_view.c`) vs private heap (`/proc/<pid>/smaps_rollup`):
    - **4 workers:** PSS `65,840 KiB -> 16,730 KiB` (**`-74%`**), `Private_Dirty` `65,712 KiB -> 192 KiB`
    - **8 workers:** PSS `131,488 KiB -> 17,008 KiB` (**`-87%`**), `Private_Dirty` `131,360 KiB -> 384 KiB`
  - Compiler memory budget gates: **`5 / 5`** `--selftest` PASS (`carbon_memory_qualification_gate`, `prehir_floor_rss_budget`, `hir_rss_slope_budget`, `parse_phase_rss_budget`, `mir_staged_batch_rss_budget`).
  - Isolated Stage 2 single-module `.smf` A/B check (`memory_qualification_receipt_v1.spl`): `stage2_ab_available: true`, `stage2_baseline_rss_kib: 135180` (`2,227 ms`), `stage2_reclaim_rss_kib: 135556` (`3,330 ms`). (Full-repo Stage 3 bootstrap cgroup run & hardware ThinLTO/Full LTO matrix await a matched rebuilt Stage 2 runtime carrying `rt_file_view_map_ro_*_v1`.)

</details>
