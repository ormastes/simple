# Implementation Plan: Cross-Process Physical-Memory Sharing for Carbon IR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`, merged PR #15374)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Requirements:** [Feature](../../../02_requirements/feature/carbon_cross_process_ir_cache_sharing.md) · [NFR](../../../02_requirements/nfr/carbon_cross_process_ir_cache_sharing.md)
**Architecture:** [carbon_cross_process_ir_cache_sharing.md](../../../04_architecture/compiler/carbon_cross_process_ir_cache_sharing.md)
**Detail Design:** [carbon_cross_process_ir_cache_sharing_design_v1.md](../../../05_design/compiler/memory/carbon_cross_process_ir_cache_sharing_design_v1.md)
**Agent Tasks:** [carbon_cross_process_ir_cache_sharing.md](../../agent_tasks/carbon_cross_process_ir_cache_sharing.md)

---

## 1. Existing Plan Reconciliation & Landed-vs-Remaining Delta

This plan builds **on top of** merged PR #15374 and existing compiler memory/immutable-async plans—extending landed adapters and qualification scripts rather than duplicating them:

| Existing Plan / Artifact | Status | Verified Anchor | Remaining Delta Planned Here |
|---|---|---|---|
| `carbon_compiler_runner_memory_plan_2026-12-07.md` Phase 1 (Cuts 1–3) | **LANDED** | `batch_memory_reclaim_v1.spl`, `frozen_provider_table_v1.spl`, `object_handoff_types_v1.spl`, `object_handoff_descriptor_v1.spl`, `shared_memory_session_v1.spl` | Wire `FrozenProviderStoreV1` & `MirLowering.query_frozen_provider_layout_v1` into live `CompilerDriver` & `50.mir` (**wired 2026-12-09**) |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` Phase 2 & 6A/6B | **LANDED** | `memory_qualification_receipt_v1.spl`, `lto_bitcode_handoff_v1.spl`, `carbon_memory_qualification_gate.shs`, `check_carbon_memory_improvement.shs` | Extended `--require-shm`, behavior capability probe, `$ROOT` + `env -i` + `--source` Stage-3 `systemd-run` wrapper & in-scope `memory.peak` capture (**fixed 2026-12-09**) |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` Phase 3A/3B | **LANDED** | `parse_session_owner_v1.spl`, `driver_frozen_provider_bridge_v1.spl`, `driver_source_parse_streaming.spl` | Wired `ParseSessionRegistryV1`, `tldr_pack_seal_v1`, `flat_packed_pack_store_v1`, `<cache_root>/ir_shm/pack_manifest.sdn`, and `hir_fpt2_provider_attach_v1` onto live `CompilerDriver` (**wired 2026-12-09**) |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` Phase 4 & 4->2 | **LANDED** | `runtime_file_view.c:932-1025`, `file_view.rs:75-97`, `read_only_file_view.spl:277-392`, `frozen_provider_mmap_v1.spl`, `frozen_provider_mmap_live_port_v1.spl` | `FILE_VIEW_MAP_CAPACITY=1024`, `rwlock` + `read_utf8_v1`, `FPT2` mmap + Rust `runtime_sffi.rs` / `cache_host.rs` / `runtime_symbols.rs` parity (**landed 2026-12-09**) |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` Phase 5A/5B | **LANDED** | `object_handoff_link_bridge_v1.spl`, `shared_memory_inventory_v1.spl` | Reused unchanged by Stage-3 build & test runner |
| `hir_import_replica_residency_v1.md` | **PARTIAL** | `imported_layout_row_v1.spl` (Step 1 landed); Steps 2–3 open | Replace per-importer `HirSymbol` replicas via `FPT2` + `ImporterBindingOverlayV1` |
| `mir_shard_hir_residency_v1.md` | **LANDED** | `driver_mir_shard_hir_residency_v1.spl` (`SIMPLE_MIR_SHARD_INTERFACE_HIR=1`) | Harmonize with `FPT2` slabs & `SIMPLE_MIR_FORK_WORKERS=N` |
| `mir_fork_workers_cow_v1.md` | **PARTIAL** | `native_mir_fork_v1.spl`, `runtime_fork.c:689-735` | Qualify POSIX fork COW + `BATCH_MIR_RECLAIM=1`; add Windows `CreateFileMappingW` pool |
| `immutable_views_async_init_revisions_2026-11-13.md` & `pseudo_immutable_cache_async_build_design.md` | **PARTIAL** | `canonical_cache_codec_v1.spl` (`REV-02`), `tldr_table_v1.spl`, `flat_pool_packed_v1.spl`, `node_lifecycle_contracts.spl` (`phase_cell_*_v1`) | Coordinate `.spab` pack slabs with `REV-02` & `TldrTableV1` write-once slots |
| `p02_immutable_mapping.md` (`I5-P02-AC01..08`) | **COVERED IN `SCN-SHM-*`** | `doc/03_plan/sys_test/item5_pending/p02_immutable_mapping.md`, `test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.spl` | Covered digest, pin, mutation-refusal & zero-source-parse checks in `SCN-SHM-01..08` |

---

## 2. Phased Implementation Roadmap

### Phase 0 — Runtime `PersistentMappedFileViewV1` Hardening & `I7` Parity
**Files:** `src/runtime/runtime_file_view.c`, `src/compiler_rust/runtime/src/file_view.rs`, `src/lib/nogc_sync_mut/io/read_only_file_view.spl`, `config/build/ir_shm_policy.sdn`
1. Raise `FILE_VIEW_MAP_CAPACITY` from `256` to `1024` (`runtime_file_view.c:72`).
2. Add shared reader-writer locking (`pthread_rwlock_rdlock` on POSIX, `AcquireSRWLockShared` on Win32) for mapped reads alongside the `ProviderPinLeaseV1` quiesced-retire invariant (`pin_count == 0` before `close`), and add direct UTF-8 string + `u64` reads (`rt_file_view_map_ro_read_utf8_v1` + `rt_file_view_map_ro_read_u64_le_v1`) in both C (`runtime_file_view.c`) and Rust (`file_view.rs`) to satisfy `I7` dual-implementation parity.
3. Expose `read_only_file_view_map_ro_read_utf8_v1` and `read_only_file_view_map_ro_read_u64_le_v1` in `src/lib/nogc_sync_mut/io/read_only_file_view.spl`.
4. **Verification:** `rt_file_view` C/Rust parity self-check + 100-iteration open/read/close fd-leak test (`0` leaked fds/slots).

### Phase 1 — Extend `frozen_provider_mmap_v1` / `table_v1` to `FPT2`, Add `TLDRP1` & `.spab` Pack Slabs
**Files:** `src/compiler/20.hir/frozen_provider_table_v1.spl`, `src/compiler/20.hir/frozen_provider_mmap_v1.spl`, `src/compiler/20.hir/frozen_provider_mmap_live_port_v1.spl`, `src/compiler/80.driver/cache/tldr_summary_v1.spl`, `src/compiler/10.frontend/core/flat_pool_packed_v1.spl`
1. Extend `FrozenProviderMmapPortV1` (`read_utf8_fn`, `read_u64_le_fn`), `FrozenProviderMappedHandleV1` (`format_version`, `FPT2` section offsets), `frozen_provider_mmap_attach_v1`, and `frozen_provider_mmap_port_live_v1()` from `FPT1` (`0x31545046`) to `FPT2` (`0x32545046`, pack-consolidated module directory + `HirType`/layout arenas), preserving full `FPT1` compatibility.
2. Attach `mapped_handle: FrozenProviderMappedHandleV1?` onto `FrozenProviderArtifactV1` (`frozen_provider_table_v1.spl`) so mapped artifacts leave `encoded_bytes: []` empty on heap.
3. Add `TLDRP1` packed summary bundle encoder/reader in `tldr_summary_v1.spl` (`tldr_pack_seal_v1`, `tldr_pack_open_v1`, `tldr_pack_lookup_v1`), coordinated with `TldrTableV1`.
4. Add pack-slab indexing for `.spab` (`flat_pool_packed_v1.spl`) using `PersistentMappedFileViewV1`, coordinated with Lane 4 (`REV-02` / `canonical_cache_codec_v1.spl` `FileAstV1`) so `10.frontend` remains free of `simple_nogc_async_mut` dependencies.

### Phase 2 — `CompilerDriver`, `driver_unit_tldr_imports_v1`, `50.mir` & Bootstrap Gating
**Files:** `src/compiler/80.driver/driver_compiler_type.spl`, `src/compiler/80.driver/driver_frozen_provider_bridge_v1.spl`, `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl`, `src/compiler/80.driver/driver_hir_cache.spl`, `src/compiler/80.driver/driver_hir_pipeline_lowering.spl`, `src/compiler/50.mir/mir_frozen_provider_port_v1.spl`, `src/compiler/50.mir/mir_lowering_types.spl`
1. Add `ir_shm_store: FrozenProviderStoreV1?` and `ir_shm_capability_checked: bool` to `CompilerDriver` (`driver_compiler_type.spl`).
2. Add runtime capability probe (`ir_shm_probe_capability_v1`): detects whether `rt_file_view_map_ro_open_v1` is backed in the current host Stage 2 binary; if unbacked or `SIMPLE_IR_SHM=0`, cleanly routes to buffered fallback (`tldr_summary_ensure_v1` / `hir_unit_import_interface_load_v1`).
3. Wire `unit_tldr_plan_with_sources_v1` (`driver_unit_tldr_imports_v1.spl`) to query `TLDRP1` slabs first, falling back to `.tldrs` / source parse only on misses or explicit fallbacks.
4. Wire `hir_unit_import_interface_load_v1` (`driver_hir_cache.spl`), `driver_frozen_provider_bridge_v1.spl`, and `src/compiler/50.mir/mir_frozen_provider_port_v1.spl` to serve imported `HirModule` declarations, layouts, enums, traits, and constants directly from mapped `FPT2` slabs (`frozen_provider_mmap_port_live_v1()`) + `ImporterBindingOverlayV1`.

### Phase 3 — Frontend Parse-Session Ownership & Immediate AST Release
**Files:** `src/compiler/10.frontend/parse_session_owner_v1.spl`, `src/compiler/10.frontend/frontend_spab_cache_v1.spl`, `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl`
1. Wire `ParseSessionRegistryV1` into `CompilerDriver` streaming parse so interleaved parse tasks never corrupt the ~154 module-global AST pools (`blocked_foreign_resets == 0` under concurrent tasks).
2. Switch `frontend_shared_parse_cas_v1.spl` hot load path to prefer `.spab` pack slabs mapped via `PersistentMappedFileViewV1` when `SIMPLE_IR_SHM=1` and retire parsed AST pools immediately after HIR lowering.

### Phase 4 — Dual Execution Qualification: POSIX `fork()` COW & Windows Persistent Mapped Pool
**Files:** `src/compiler/80.driver/driver_build/native_mir_fork_v1.spl`, `src/compiler/80.driver/driver_pipeline_lowering.spl`, `src/compiler/80.driver/driver_build/win_mapped_worker_pool_v1.spl`, `src/app/cli/native_build_main.spl`, `src/app/cli/native_build_worker.spl`, `src/app/cli/native_build_worker_entry.spl`
1. Qualify `SIMPLE_MIR_FORK_WORKERS=N` on Linux with `FPT2`/`TLDRP1` mapped pre-fork, `SIMPLE_BATCH_MIR_RECLAIM=1` enabled in forked children (verifying `live_mir_modules == 0` prior to `lto_bitcode_handoff_v1`), and `SIMPLE_MIR_FORK_CHILD_KB` calibrated to `4194304` KiB for `<= 6144 MiB` Stage-3 cgroup peak.
2. Implement `win_mapped_worker_pool_v1.spl` + `--persistent-shm` worker entry dispatch for `_WIN32` (`rt_fork_shared_heap_v1 == -3`): pre-spawned persistent worker pool receiving SDN batch tasks, mapping identical `FPT2` / `TLDRP1` / `.spab` slabs via `CreateFileMappingW` + `MapViewOfFile`, and sweeping `BuildSession` between tasks.

### Phase 5 — Extend PR #15374 `/proc/<pid>/smaps_rollup` & Stage-3 Cgroup Qualification Gate
**Files:** `src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`, `test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs`, `test/05_perf/compiler/memory/check_carbon_memory_improvement.shs`, `test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.spl`
1. Extend `memory_qualification_receipt_v1.spl` and `carbon_memory_qualification_gate.shs` (do not recreate) with `mapped_cache_kib > 0`, `mapped_private_dirty_kib <= 1024`, `worker_pss_reduction_pct >= 70`, `warm_attach_ms <= 150`, and `decl_lookup_p95_us < 50`.
2. Extend `check_carbon_memory_improvement.shs` (`--run --stage2 <bin>`) to execute a real 260-module Stage-3 `test_runner_new` `native-build` inside `systemd-run --user --scope -p MemoryAccounting=yes` alongside `/proc/<pid>/smaps_rollup` (`sum_pss`, `Shared_Clean`, `Private_Dirty`) and VMA `mapped_cache` checks.

---

## 3. Rollback & Risk Mitigation

| Risk | Mitigation / Rollback |
|---|---|
| Pre-Stage-2 host binary lacks updated `rt_file_view_map_ro_*_v1` | Capability probe disables `PersistentMappedFileViewV1` cleanly; `SIMPLE_IR_SHM=0` forces legacy path. |
| `SIMPLE_BATCH_MIR_RECLAIM=1` hits cross-module tag-0 alias | Keep `SIMPLE_BATCH_MIR_RECLAIM` independently toggleable (`evaluate_driver_memory_activation_v1` fail-closed gate) until Stage-3 bootstrap passes 2× cleanly. |
| Windows file lock prevents GC of retired slab | `ProviderPinLeaseV1` ensures `UnmapViewOfFile` + `CloseHandle` completes (`pin_count == 0`) before deletion; atomic `file_publish_noreplace_raw` never overwrites live files. |
| `FILE_VIEW_MAP_CAPACITY` pressure under full CLI | Consolidation into `<= 16` pack slabs keeps handle count `<= 32`, well below `1024` cap. |
