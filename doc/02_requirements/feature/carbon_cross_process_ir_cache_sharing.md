# Feature Requirements: Cross-Process Physical-Memory Sharing for Carbon IR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Approved Option:** Option 2 — Consolidated Pack-Slab `MAP_SHARED` (`FPT2` + `TLDRP1` + `.spab` Direct View) + Dual POSIX Fork-COW / Windows Persistent Mapped Workers
**Architecture:** [carbon_cross_process_ir_cache_sharing.md](../../04_architecture/compiler/carbon_cross_process_ir_cache_sharing.md)
**Detail Design:** [carbon_cross_process_ir_cache_sharing_design_v1.md](../../05_design/compiler/memory/carbon_cross_process_ir_cache_sharing_design_v1.md)
**System Test Plan:** [carbon_cross_process_ir_cache_sharing.md](../../03_plan/sys_test/carbon_cross_process_ir_cache_sharing.md)

---

## Functional Requirements

- **REQ-SHM-RUNTIME (Persistent Mapped View Capacity, Shared-Reader Locking & `I7` Parity):**
  `src/runtime/runtime_file_view.c`, `src/compiler_rust/runtime/src/file_view.rs`, and `src/lib/nogc_sync_mut/io/read_only_file_view.spl` MUST raise `FILE_VIEW_MAP_CAPACITY` from `256` to `1024`, protect `rt_file_view_map_ro_*_v1` hot read paths with shared reader locks (`pthread_rwlock_rdlock` on POSIX, `AcquireSRWLockShared` on Win32) paired with exclusive write locks on `open`/`close` and `ProviderPinLeaseV1` quiesced-retire (`pin_count == 0`), and provide `rt_file_view_map_ro_read_utf8_v1` + `rt_file_view_map_ro_read_u64_le_v1` (`read_only_file_view_map_ro_read_utf8_v1`, `read_only_file_view_map_ro_read_u64_le_v1`) with strict `I7` C/Rust parity.

- **REQ-SHM-FPT2 (Extend `frozen_provider_mmap_v1` & `frozen_provider_table_v1` to `FPT2` Interface-HIR Slabs):**
  `src/compiler/20.hir/frozen_provider_table_v1.spl`, `src/compiler/20.hir/frozen_provider_mmap_v1.spl`, and `src/compiler/20.hir/frozen_provider_mmap_live_port_v1.spl` MUST be extended (rather than duplicated) from `FPT1` (`116 B` min, `0x31545046`) to `FPT2` (`FPT_VERSION_V2 = 2`, `0x32545046`, 80-byte LE header + 48-byte alignment pad, 40-byte sorted module directory rows, 64-byte declaration rows, canonical `HirType` arena, layout arena, UTF-8 string pool, inline-only body section, and 64-byte SHA-256 hex trailer), extending `FrozenProviderMmapPortV1` (`read_utf8_fn`, `read_u64_le_fn`) and `FrozenProviderMappedHandleV1` so mapped artifacts leave `encoded_bytes` empty on heap while preserving full backward compatibility with `FPT1`.

- **REQ-SHM-TLDR (Consolidated `TLDRP1` Packed TLDR Summary Index):**
  `src/compiler/80.driver/cache/tldr_summary_v1.spl` MUST implement `TLDRP1` (64-byte header, 48-byte sorted module directory rows with 64-byte `source_sha256` and `summary_digest` hex slices, 16-byte section records, UTF-8 string pool, and 64-byte SHA-256 trailer) coordinated with `TldrTableV1` (`tldr_table_v1.spl`) so per-pack/per-closure TLDR queries attach and resolve via `PersistentMappedFileViewV1` without opening 260–1,871 individual text `.tldrs` files.

- **REQ-SHM-PARSE (`.spab` Pack Slabs, `REV-02` Coordination & `ParseSessionRegistryV1` Task Isolation):**
  `src/compiler/10.frontend/core/flat_pool_packed_v1.spl`, `frontend_spab_cache_v1.spl`, `frontend_shared_parse_cas_v1.spl`, and `parse_session_owner_v1.spl` MUST support pack-consolidated `.spab` (`SPLARTF1`) slabs via `PersistentMappedFileViewV1` (keeping `10.frontend` free of `simple_nogc_async_mut` imports and coordinating pointer-free persistence invariants with Lane 4 `REV-02` / `src/compiler/00.common/cache_contract/canonical_cache_codec_v1.spl` and `immutable_views_async_init_revisions_2026-11-13.md` write-once `phase_cell_*_v1` semantics), enforce `ParseSessionRegistryV1` ownership over the ~154 global AST pools (`blocked_foreign_resets == 0`), and retire parsed AST pools immediately after HIR lowering.

- **REQ-SHM-DRIVER (`CompilerDriver`, `driver_unit_tldr_imports_v1`, `driver_hir_cache` & `50.mir` Live Wiring):**
  `CompilerDriver` (`driver_compiler_type.spl`), `driver_unit_tldr_imports_v1.spl`, `driver_frozen_provider_bridge_v1.spl`, `driver_hir_cache.spl`, `driver_hir_pipeline_lowering.spl`, and `src/compiler/50.mir/mir_frozen_provider_port_v1.spl` MUST wire `frozen_provider_mmap_port_live_v1()` to resolve non-picked imports from mapped `TLDRP1` + `FPT2` slabs into private `ImporterBindingOverlayV1` tables with zero ordinary body loads (`inline_body_loads == 0`), eliminating `spl-hircodec-v25` per-importer decode in `hir_unit_import_interface_load_v1` and avoiding symbol replication (`replicated_rows_avoided > 100000` on the 260-module closure).

- **REQ-SHM-FORK (POSIX `SIMPLE_MIR_FORK_WORKERS=N` Post-Mono COW + Batch Reclamation):**
  `src/compiler/80.driver/driver_build/native_mir_fork_v1.spl` and `driver_pipeline_lowering.spl` MUST attach `TLDRP1` + `FPT2` slabs pre-fork, unify cleanly with `driver_mir_shard_hir_residency_v1.spl` (removing the blind `FPT` exclusion while preserving claimed-module full-body reload), freeze immortal/provider registries before `rt_fork_shared_heap_v1()`, calibrate `SIMPLE_MIR_FORK_CHILD_KB` (`4194304` KiB default when IR SHM is active), and run `SIMPLE_BATCH_MIR_RECLAIM=1` (`batch_memory_reclaim_v1.spl`) inside forked children so `live_mir_modules == 0` after each flushed batch.

- **REQ-SHM-WIN (Windows Persistent Mapped-Slab Worker Pool):**
  When `rt_fork_shared_heap_v1()` returns `-3` on Windows (`_WIN32`), `src/compiler/80.driver/driver_build/win_mapped_worker_pool_v1.spl`, `src/app/cli/native_build_main.spl`, `native_build_worker.spl`, and `native_build_worker_entry.spl` MUST spawn a bounded persistent worker pool (`--persistent-shm`), map identical `FPT2` / `TLDRP1` / `.spab` slabs via `CreateFileMappingW(PAGE_READONLY)` + `MapViewOfFile(FILE_MAP_READ)`, dispatch module batches via SDN IPC, and sweep `BuildSession` between batches while retaining `ProviderPinLeaseV1` across tasks until generation retirement.

- **REQ-SHM-SAFE (Fail-Closed Corruption, Truncation, Symlink-Escape, `I5-P02` & Atomic Publication):**
  All slab publishers MUST stage to temporary files, verify SHA-256 readback, and publish via `file_publish_noreplace_raw` without overwriting live generations (`pin_count > 0`). All slab readers MUST validate magic, version, layout tag, section bounds, UTF-8 spans, `O_NOFOLLOW` / `FV_FILE_OPEN_REPARSE_POINT`, and SHA-256 trailers fail-closed (`"truncated-or-out-of-bounds"` for `FPT2`/`TLDRP1`; `"truncated-header"` and `"fpt1-too-small"` preserved for `FPT1`), satisfying `p02_immutable_mapping.md` (`I5-P02-AC01..08`) digest/pin/mutation-refusal invariants, closing handles cleanly, and falling back to verified reparse/HIR lowering.

- **REQ-SHM-BOOT (Bootstrap Transition Capability Gating):**
  `CompilerDriver.create` MUST probe `rt_file_view_map_ro_open_v1` capability once per process (`IrShmCapabilityV1`) and honor `SIMPLE_IR_SHM=0`; when unbacked in an older Stage 2 seed or explicitly disabled, it MUST log `[ir-shm] capability=fallback` once and execute the verified buffered `tldr_summary_ensure_v1` / `hir_unit_import_interface_load_v1` path with bit-identical compilation output.

---

## Acceptance Criteria Summary

1. `frozen_provider_mmap_v1.spl` + `frozen_provider_mmap_live_port_v1.spl` + `frozen_provider_table_v1.spl` attach `FPT2` and `TLDRP1` pack slabs via `PersistentMappedFileViewV1` (`<= 32` handles per 260-module closure, within `FILE_VIEW_MAP_CAPACITY = 1024`) with zero `encoded_bytes` heap copies.
2. `driver_unit_tldr_imports_v1` + `CompilerDriver` + `50.mir` resolve imported declarations via `ImporterBindingOverlayV1` with `inline_body_loads == 0` and `replicated_rows_avoided > 100000` on the 260-module `test_runner_new` closure.
3. POSIX `SIMPLE_MIR_FORK_WORKERS=N` (`rt_fork_shared_heap_v1`) and Windows `--persistent-shm` (`CreateFileMappingW`) execute identical `FPT2`/`TLDRP1`/`.spab` slabs cleanly with `live_mir_modules == 0` post-batch.
4. Corrupt, truncated, tampered-SHA256, and symlink-escaped slabs fail closed with zero partial artifacts, zero miscompiles, and zero fd/handle leaks.
5. `SIMPLE_IR_SHM=0` / missing `map_ro` capability produces bit-identical output via buffered fallback.
