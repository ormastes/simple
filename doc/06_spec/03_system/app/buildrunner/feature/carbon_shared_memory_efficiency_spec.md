# Carbon Compiler & BuildRunner Shared Memory Specification

> Shares one frozen provider table (`FPT1`) and file-backed object handoff descriptors across BuildRunner builds and compiler batches while reclaiming MIR batch allocations fail-closed before final link.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Carbon Compiler & BuildRunner Shared Memory Specification

Coordinates shared frozen provider tables (`FrozenProviderStoreV1`), file-backed object handoff (`ObjectHandoffQueueV1`), Carbon `FiberSchedV1` byte-bounded backpressure, AOP negative-match completeness witnesses (`PointcutMatchCacheV1`), and residual MIR batch reclamation (`BatchMemoryCountersV1`) across compiler workers and `BuildRunner` (`BuildRunnerSharedMemorySessionV1`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application / Compiler |
| Status | Active |
| Requirements | `doc/02_requirements/feature/carbon_compiler_buildrunner_shared_memory.md` (`REQ-MEM-001`..`REQ-MEM-011`) |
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

</details>
