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
