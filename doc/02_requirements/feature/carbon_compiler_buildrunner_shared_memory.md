# Feature Requirements — Carbon Compiler & BuildRunner Shared Memory and Memory Efficiency

**Date:** 2026-12-07  
**Branch / Baseline:** `release/1.0.0` at `6378f30a7999` (`eb61c873261`)  
**Design:** [carbon_compiler_runner_memory_design_v1.md](../../05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md)  
**Plan:** [carbon_compiler_runner_memory_plan_2026-12-07.md](../../03_plan/compiler/memory/carbon_compiler_runner_memory_plan_2026-12-07.md)

## Functional Requirements

- **REQ-MEM-001 (Per-batch MIR accounting & fail-closed reclamation):**  
  The compiler driver tracks `live_mir_modules`, `peak_live_mir_modules`, `live_mir_bytes_est`, `peak_live_mir_bytes_est`, `reclaimed_mir_bytes_est`, `outstanding_object_bytes`, `spooled_object_bytes`, and `cache_hit_zero_copy_count` per staged batch (`BatchMemoryCountersV1`), claims `MirModule`-owned container roots under `SIMPLE_BATCH_MIR_RECLAIM=1`, and releases them fail-closed only after emission and receipt capture complete and dictionary/alias references are evicted (`batch_memory_reclaim_v1.spl`).

- **REQ-MEM-002 (Pseudo-immutable frozen provider declaration table):**  
  Provider export surfaces (`TLDR` / imported HIR) seal into validated immutable `FPT1` artifacts (`FrozenProviderArtifactV1`) carrying header/section bounds, UTF-8-validated symbol names and digests, optional inline-only bodies, and a trailing SHA-256 content digest, rejecting any truncated, invalid-magic, out-of-bounds, or checksum-tampered payload (`frozen_provider_table_v1.spl`).

- **REQ-MEM-003 (Multi-worker deduplication via private importer overlays):**  
  Multiple workers or importers bind local aliases (`fast_io.read` vs `io.read`), visibility, and use-site spans inside lightweight `ImporterBindingOverlayV1` records pointing by `(artifact_id, generation, table_kind, ordinal)` into a single shared frozen provider table instead of replicating HIR declaration rows per importer (`frozen_provider_table_v1.spl`).

- **REQ-MEM-004 (Paused-reader generation pinning & ordinary vs inline invalidation):**  
  Concurrent builds pin explicit provider generations (`ProviderPinLeaseV1`) so publishing generation `N+1` and evicting unpinned generations preserves active generation `N` readers until pin retirement, while ordinary callers load zero provider bodies (`inline_body_loads == 0`) and avoid rebuilds when only an unused/private body changes (`frozen_provider_table_v1.spl`).

- **REQ-MEM-005 (AOP negative-match completeness witness invalidation):**  
  Cached empty AOP selector matches (`PointcutMatchCacheV1`) incorporate the full directory fact/completeness witness (`directory_facts_key_v1`) so adding a matching generated join point changes the witness, misses the stale empty shard, and produces the updated sorted match ids (`aspect_match_shard_v1.spl`).

- **REQ-MEM-006 (Pre-emission object routing, zero-copy hits & Carbon backpressure):**  
  Object handoff chooses between `PinnedFileRange`, `OwnedBuffer`, and `SpoolFile` before allocation (`object_handoff_descriptor_v1.spl`), passes cached and `SmfObjectSpoolV1` objects by reference with zero payload writes (`payload_writes_on_hit == 0`), preserves deterministic link-recipe order (including repeated archive occurrences) independently of completion order, and synchronizes high/low RAM watermarks with Carbon `FiberSchedV1` byte-bounded backpressure (`fiber_scheduler.spl`).

- **REQ-MEM-007 (One-object linker window & disk-pressure/cancel safety):**  
  `ObjectWindowSessionV1` indexes object headers within a capped byte window, immediately resets `live_window_bytes` to `0`, serves bounded slice rereads from pinned file ranges for late symbol definitions and archive rescans, enforces `disk_free_reserve_bytes`, and cleans up cancelled temp stages atomically without partial blobs, duplicate CAS blobs, or leaked pins (`object_handoff_descriptor_v1.spl`).

- **REQ-MEM-008 (BuildRunner shared-memory session governance & SDN receipts):**  
  `BuildRunnerSharedMemorySessionV1` (`src/app/buildrunner/shared_memory_session_v1.spl`) shares `FrozenProviderStoreV1` generations across pipelined `compiler_service_execute_pipelined_v1` builds, rolls back partial pins fail-closed on missing providers, unconditionally retires all build pins and evicts unpinned generations on completion or mid-pipeline cancellation, and emits canonical SDN resource receipts (`BuildRunnerSharedMemoryReceiptV1`).

- **REQ-MEM-009 (Explicit flat-AST parse-session task owner):**  
  `ParseSessionRegistryV1` (`src/compiler/10.frontend/parse_session_owner_v1.spl`) owns `flat_pools_dump_all` / `flat_pools_restore_all` / `reset_all_pools` across interleaved parser tasks, auto-saves an active task's pool snapshot on yield or task switch, restores exact snapshots on resume, refuses foreign-task resets with `blocked_foreign_resets`, and reports session metrics in SDN (`parse_session_stats_sdn_v1`).

- **REQ-MEM-010 (Driver `HirModule` → `FPT1` provider bridge & dedup telemetry):**  
  `driver_frozen_provider_bridge_v1.spl` (`src/compiler/80.driver/driver_frozen_provider_bridge_v1.spl`) projects real `HirModule` functions, structs, classes, enums, traits, and constants into one sealed `FPT1` generation (`driver_frozen_provider_publish_hir_module_v1`), binds each importer's `HirModule.imports` onto a private `ImporterBindingOverlayV1` (`driver_frozen_provider_bind_importer_v1`), resolves ordinary lookups with zero body loads, and emits SDN deduplication metrics (`driver_frozen_provider_dedup_report_sdn_v1`).

- **REQ-MEM-011 (Persistent read-only `MAP_SHARED` file views with `I7` C/Rust twins):**  
  `src/runtime/runtime_file_view.c`, `src/compiler_rust/runtime/src/file_view.rs`, and `src/lib/nogc_sync_mut/io/read_only_file_view.spl` provide persistent read-only `MAP_SHARED` (`CreateFileMappingW`/`MapViewOfFile` on Win32) mapping handles (`rt_file_view_map_ro_open_v1`, `_size_v1`, `_read_slice_v1`, `_read_u32_le_v1`, `_close_v1`, `PersistentMappedFileViewV1`) allowing parent/worker processes to read validated immutable artifacts concurrently without duplicating heap buffers.

- **REQ-MEM-012 (Linker transport bridge for embedded buffers vs ordered external paths):**  
  `object_handoff_link_bridge_v1.spl` (`src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl`) translates `ObjectHandoffQueueV1` into a deterministic `LinkerTransportPlanV1` supporting `LINK_TRANSPORT_EMBEDDED_BUFFER` (keeping in-memory buffers under `max_buffer_total_bytes` and spilling overflow once) and `LINK_TRANSPORT_EXTERNAL_PATHS`, preserving logical position order and repeated archive occurrences, passing `PinnedFileRange` hits with `payload_writes_on_hit == 0`, and bounding header indexing through `ObjectWindowSessionV1` with `window_live_bytes_after_index == 0`.

- **REQ-MEM-013 (Shared test-runner inventory, worker pin cleanup & `FPT1` mmap adapter):**  
  `shared_memory_inventory_v1.spl` (`src/lib/nogc_sync_mut/test_runner/shared_memory_inventory_v1.spl`) shares generation-pinned test inventories, compiled test image artifacts, and immutable fixture templates across workers while isolating per-worker mutable fixtures/coverage/stdout in `TestWorkerPrivateOverlayV1` and retiring pins unconditionally before unpinned eviction; `frozen_provider_mmap_v1.spl` (`src/compiler/20.hir/frozen_provider_mmap_v1.spl`) binds `FPT1` views to persistent read-only `MAP_SHARED` handles with fail-closed `FPT1` magic (`0x31545046`) and size validation.

- **REQ-MEM-014 (LTO bitcode handoff, MIR retirement gate & bounded backend concurrency):**  
  `lto_bitcode_handoff_v1.spl` (`src/compiler/80.driver/driver_build/lto_bitcode_handoff_v1.spl`) enforces fail-closed producer MIR retirement (`live_mir_modules == 0` and `producer_mir_retired == true`) before admitting `LtoBitcodeUnitV1` items, bounds ThinLTO parallel jobs within total/cache memory budgets, clamps Full LTO concurrency to `1`, emits `OBJ_INPUT_BITCODE` descriptors in deterministic order, and produces canonical SDN receipts.

- **REQ-MEM-015 (Phase 2 activation readiness & `peer-qualification-v2` threshold gate):**  
  `memory_qualification_receipt_v1.spl` (`src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`) and `carbon_memory_qualification_gate.shs` (`test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs`) enforce fail-closed Stage-3 default-enablement readiness (`evaluate_driver_memory_activation_v1`), adjudicate correctness/latency/memory/storage against Carbon control-host limits (`<= 6144 MiB`, `<= +5%`, `<= 500 ms` warm-lib, zero hit writes/leaked pins/live MIR), and preserve explicit `null` + `unavailable_reason` on missing RSS/PSS telemetry.
