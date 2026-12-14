# Local Research: Cross-Process Physical-Memory Sharing for Carbon IR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`, merged PR #15374)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Worktree:** isolated worktree (`work/shm-goal-fix-20261209`, rebased on `origin/release/1.0.0`)

---

## 1. Executive Summary of Local Findings

Inspection of `src/` and `doc/` in the rebased worktree (`614996471ee`, including merged PR #15374) establishes that Simple already possesses:
- Runtime persistent read-only mapping primitives (`rt_file_view_map_ro_*_v1` in `src/runtime/runtime_file_view.c` + `src/compiler_rust/runtime/src/file_view.rs` + `PersistentMappedFileViewV1` in `src/lib/nogc_sync_mut/io/read_only_file_view.spl`),
- The `FPT1` provider table and mmap port adapter (`src/compiler/20.hir/frozen_provider_table_v1.spl`, `src/compiler/20.hir/frozen_provider_mmap_v1.spl`, `src/compiler/20.hir/frozen_provider_mmap_live_port_v1.spl`),
- Driver/runner/qualification infrastructure (`driver_frozen_provider_bridge_v1.spl`, `ParseSessionRegistryV1`, `lto_bitcode_handoff_v1.spl`, `memory_qualification_receipt_v1.spl`, `shared_memory_inventory_v1.spl`, `test/05_perf/compiler/memory/{carbon_memory_qualification_gate,check_carbon_memory_improvement}.shs`), and
- Prior immutable-async & HIR residency plans (`immutable_views_async_init_revisions_2026-11-13.md`, `pseudo_immutable_cache_async_build_design.md`, `hir_import_replica_residency_v1.md`, `mir_shard_hir_residency_v1.md`, `mir_fork_workers_cow_v1.md`, `p02_immutable_mapping.md`).

**Core Remaining Gap:** `frozen_provider_mmap_v1.spl` and `frozen_provider_mmap_live_port_v1.spl` validate `FPT1` framing (`>= 116 B`, `0x31545046`), and `check_carbon_memory_improvement.shs` proves `MAP_SHARED` `smaps_rollup` PSS savings on a synthetic 16 MiB `FPT1` C microbench, **but live `CompilerDriver`, `driver_unit_tldr_imports_v1`, `hir_unit_import_interface_load_v1`, and `50.mir` `MirLowering` are NOT yet wired onto mapped `FPT2` / `TLDRP1` / `.spab` pack slabs**, so `mapped_cache` in `/proc/<pid>/smaps` remains **`0 KiB`** on real Stage 2 native builds.

### Measured Memory Profile Baseline (`doc/01_research/local/bootstrap_build_memory_profile_report_2026-12-07.md`)
- **Single-process Stage 2 build of `src/app/test_runner_new/main.spl` (260 source files, 517 logical source rows, Run 1a):**
  - Cgroup peak: **`9,922.7 MiB`** (`10,404,737,024` bytes); same-time `sum_pss`: **`9,649.7 MiB`** (`9,636.2 MiB` `Private_Dirty`, `0 KiB` `mapped_cache`).
  - Phase breakdown: Phase 1 `load_sources` (`58.5 -> 259.0 MiB` RSS), Phase 2 `parse` (`259.0 -> 680.2 MiB` peak, `412.3 MiB` exit), Phase 3 `hir` (`414.7 -> 1,403.6 MiB` HWM, `1,526 KiB/mod` slope), Phase 4a `mir_setup` (`1,396.0 -> 2,033.5 MiB` spike in `struct_prescan`), Phase 4b `lower_to_mir` + `staged_codegen` (`1,625.3 -> 9,922.7 MiB` cgroup peak, `+7,031 MiB` unfreed promoted MIR/codegen retention).
- **Real 260-Module HIR Cache Corpus (`spl-hircodec-v25`, `86.04 MiB`, `18,690,945` codec lines):**
  - `SymbolTable` accounts for **`57.4%`** (`10,719,976` lines).
  - **`109,371` symbol rows (`76.8%` of all symbol rows, `38.8%` of the entire HIR corpus)** are per-importer replicas of only **`6,730` unique exported declarations** across `238` providers (**`16.25×`** average replication; e.g., `lib.nogc_sync_mut.io_runtime` replicated in 141/260 modules; `lib.nogc_sync_mut.io.process_ops` has `10,553` replica rows across 75 importers).
- **Controlled 4-Worker Native Corpus Probe (`hir_share_exp`, `hir_frozen.bin = 809,207 B`):**
  - Mode A (`replica`, per-importer decoded replicas): `1,608,054 KiB` `sum_pss` (`1,607,834 KiB` `Private_Dirty`).
  - Mode B (`inproc_provider`, 1 provider table): `102,644 KiB` `sum_pss` (**`-93.6%`**).
  - Mode C1 (`priv_read`, packed binary via `read()`): `3,542 KiB` `sum_pss` (`3,332 KiB` `Private_Dirty`, **`-99.8%`**).
  - Mode C2 (`mmap_ro`, packed binary via `mmap(PROT_READ, MAP_SHARED)`): **`1,015 KiB` `sum_pss`** (**`140 KiB` `Private_Dirty`**, `38` `minflt`/worker, **`-99.9%`**).
- **Full CLI (`src/app/cli/_CliMain/main_and_help.spl`, 1,871 files / 2,559 logical rows, Run 5):**
  - Failed `prehir_floor_rss_budget.shs` (`1,567 MiB > 470 MiB`) and `preclosed_alias_walk_rss_budget.shs` (`1,084 MiB > 512 MiB`).

---

## 2. Inventory of Existing Components & Exact Gaps

### 2.1 Runtime Read-Only Mapping Layer
- **Files verified:**
  - `src/runtime/runtime_file_view.c` (1,039 lines)
  - `src/compiler_rust/runtime/src/file_view.rs` (122 lines)
  - `src/lib/nogc_sync_mut/io/read_only_file_view.spl` (394 lines)
  - `src/lib/nogc_async_mut/sosix/file_map.spl` & `src/lib/nogc_async_mut/sosix/packed_blob_view.spl` (391 lines)
- **What exists:**
  - `runtime_file_view.c` implements root-pinned no-follow opens (`rt_file_view_open_beneath_no_follow_v1` via `openat(..., O_RDONLY | O_NOFOLLOW | O_CLOEXEC)` on POSIX and `NtCreateFile(..., FV_FILE_OPEN_REPARSE_POINT)` on Win32) and persistent read-only shared views (`rt_file_view_map_ro_open_v1`, `_size_v1`, `_read_slice_v1`, `_read_u32_le_v1`, `_close_v1`) using POSIX `mmap(NULL, size, PROT_READ, MAP_SHARED, fd, 0)` and Win32 `CreateFileMappingW(..., PAGE_READONLY, ...)` + `MapViewOfFile(..., FILE_MAP_READ, ...)`.
  - `file_view.rs` exports matching `#[no_mangle] pub extern "C" fn rt_file_view_*` wrappers over `spl_c_file_view_*` (`I7` C/Rust parity).
  - `read_only_file_view.spl` wraps these in `PersistentMappedFileViewV1` (`map_handle`, `size`, `open`).
- **Observed bottlenecks & gaps:**
  1. `FILE_VIEW_MAP_CAPACITY` is fixed at **`256`** slots (`runtime_file_view.c:72`) and `FILE_VIEW_MAP_MAX_BYTES` is `268435456` (256 MiB). Mapping individual per-module `.fpt`, `.tldrs`, `.spab`, or `.hir` files for 260–1,871 modules exhausts 256 handles unless consolidated packs/slabs are used and capacity is raised to `1024`.
  2. `rt_file_view_map_ro_read_u32_le_v1` acquires exclusive `file_view_lock` (`pthread_mutex_lock` / `AcquireSRWLockExclusive`) on **every single 4-byte read**, and `rt_file_view_map_ro_read_slice_v1` allocates a fresh packed `[u8]` (`bytes_array`) on every slice read instead of providing shared-reader locking (`pthread_rwlock_rdlock` / `AcquireSRWLockShared`) and direct UTF-8/`u64` reads.
  3. Older Stage 2 bootstrap binaries predating `rt_file_view_map_ro_*_v1` lack those symbols, requiring explicit runtime capability detection/fallback gating during bootstrap transitions.

### 2.2 Parse, Flat-AST & Immutable-Async Cache Layer (`REV-02` / `.spab`)
- **Files verified:**
  - `src/compiler/10.frontend/core/flat_pool_codec.spl` (1,042 lines; `FLAT_POOL_CODEC_VERSION = "spl-flatpool-v19-aspect-owner-declaration-intent-manifest-v1"`)
  - `src/compiler/10.frontend/core/flat_pool_packed_v1.spl` (1,497 lines; `.spab v1`, magic `"SPLARTF1"`)
  - `src/compiler/10.frontend/frontend_spab_cache_v1.spl` (188 lines)
  - `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl` (365 lines; `SHARED_PARSE_CELL_VERSION_V1 = "simple-shared-flat-pool-v1"`, `.spc` cells)
  - `src/compiler/10.frontend/parse_session_owner_v1.spl` (271 lines; `ParseSessionRegistryV1`, `ParseSessionPoolPortV1`)
  - `src/compiler/00.common/cache_contract/canonical_cache_codec_v1.spl` (1,601 lines; `REV-02` `FileAstV1` codec, pinned by `test/01_unit/compiler/cache/rev02_frozen_file_ast_codec_spec.spl`)
  - `doc/03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md` (333 lines; `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>`, `@support_async_immutable`, `phase_cell_*_v1` in `node_lifecycle_contracts.spl`, W8 `REV-01`/`REV-02`)
  - `doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md` (348 lines; R07 lazy TLDR forward decls `TldrTableV1`, R08 packed mmap-aligned blobs, R10 hash agility, R12 `BuildSession`)
- **Observed bottlenecks & gaps:**
  1. `frontend_spab_cache_v1.spl` (lines 15–18) explicitly documents: *"REMAINING COPY (open, P-C part 2): that pool rebuild -- a hit is NOT yet fully zero-copy; consumers do not read the pools from the mapping in place."* Every `.spab` hit maps the file via `PackedBlobView` (`std.nogc_async_mut.sosix.packed_blob_view`), then materializes all ~154 module-global pools into heap arrays via `FlatPoolReader.from_tokens` + `build_module_from_packed_view_v1`.
  2. `frontend_shared_parse_cas_v1.spl` stores text-encoded `.spc` cells via `shared_parse_cell_read_nofollow_v1` rather than pointer-free `.spab` pack slabs mapped via `PersistentMappedFileViewV1`.
  3. `ParseSessionRegistryV1` (`parse_session_owner_v1.spl`) isolates the ~154 global pools behind `dump_fn`/`restore_fn`/`reset_fn`, but snapshots are serialized as heap `text` blobs and are not yet wired into `CompilerDriver`'s streaming parse path; `.spab` `PersistentMappedFileViewV1` mapping must coordinate with Lane 4 (`REV-02` / `canonical_cache_codec_v1.spl`) so `FileAstV1` pointer-free persistence and `.spab` slabs share identical non-pointer invariants.

### 2.3 TLDR Summary & Unit Import Layer
- **Files verified:**
  - `src/compiler/80.driver/cache/tldr_summary_v1.spl` (413 lines; `TLDR_SUMMARY_MAGIC_V1 = "tldr-summary-v1.4"`)
  - `src/compiler/80.driver/cache/module_tldr_sections_v1.spl` (263 lines)
  - `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl` (518 lines; `UnitTldrPlanV1`, `UnitTldrSurfaceIndexV1`)
  - `src/compiler/80.driver/driver_tldr_surface_register_v1.spl` (34 lines)
  - `src/compiler/80.driver/cache/reader/tldr_table_v1.spl` (`TldrTableV1` write-once set-once handle table)
- **Observed bottlenecks & gaps:**
  1. Each module writes an individual text `.tldrs` file (`tldr_summary_path_v1`: `{root}/{module_id}.tldrs`). `unit_tldr_plan_with_sources_v1` calls `_unit_tldr_source_text` (`file_read`) and `tldr_summary_ensure_v1` (`file_exists` + `file_read` + string parsing + `sha256`) per transitive import across every unit worker.
  2. `unit_tldr_plan_with_sources_v1` still constructs full heap `ModuleSurface` objects (`surfaces: [ModuleSurface]`) per unit worker and falls back to full source parsing (`[tldr-fallback] ... reason=class-without-interface-hir` or `decl-without-interface-hir`) whenever a provider lacks a `.hirkey` sidecar.
  3. There is no consolidated, pointer-free packed `TLDRP1` bundle index mapped `MAP_SHARED` across unit workers.

### 2.4 HIR & Frozen Provider Table / Mmap Adapter Layer (PR #15374 Reconciled)
- **Files verified:**
  - `src/compiler/20.hir/frozen_provider_table_v1.spl` (963 lines; `FPT1`, 52-byte header, 48-byte rows, UTF-8 string pool, inline body section, 64-byte SHA-256 hex trailer)
  - `src/compiler/20.hir/frozen_provider_mmap_v1.spl` (**landed in PR #15374**, 187 lines; `FPT1_MAGIC_U32_LE_V1 = 827609158`, `FPT1_MIN_BACKING_BYTES_V1 = 116`, `FrozenProviderMmapPortV1`, `FrozenProviderMappedHandleV1`, `frozen_provider_mmap_attach_v1`, `frozen_provider_mmap_read_slice_v1`, `frozen_provider_mmap_detach_v1`)
  - `src/compiler/20.hir/frozen_provider_mmap_live_port_v1.spl` (**landed in PR #15374**, 23 lines; `frozen_provider_mmap_port_live_v1` wrapping `read_only_file_view_map_ro_*_v1`)
  - `src/compiler/80.driver/driver_frozen_provider_bridge_v1.spl` (379 lines; `driver_frozen_provider_publish_hir_module_v1`, `driver_frozen_provider_bind_importer_v1`)
  - `src/compiler/80.driver/driver_hir_cache.spl` (2,173 lines; `hir_unit_import_interface_load_v1` at line 2100, `hir_shard_provider_settle_wait_v1` at line 2152)
  - `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` (`hir_unit_import_interface_load_v1` call at line 1420)
  - `src/compiler/20.hir/hir_column_arena_v1.spl` (232 lines; non-owning columnar span/expr/stmt stats pilot)
  - `src/compiler/80.driver/driver_compiler_type.spl` (102 lines; `CompilerDriver`)
  - `doc/05_design/compiler/perf/hir_import_replica_residency_v1.md` (187 lines) & `doc/05_design/compiler/perf/mir_shard_hir_residency_v1.md` (345 lines)
  - `doc/05_design/compiler/perf/item5_shared_provider_interfaces_2026-10-09.md` (140 lines) & `doc/03_plan/sys_test/item5_pending/p02_immutable_mapping.md` (22 lines; `I5-P02-AC01..08`)
- **Observed bottlenecks & gaps:**
  1. `frozen_provider_mmap_v1.spl` and `frozen_provider_mmap_live_port_v1.spl` currently validate only `FPT1` (`>= 116 B`, magic `0x31545046`) and expose `read_slice_fn` (`[u8]` copy); they have **zero live callers** in `CompilerDriver`, `driver_frozen_provider_bridge_v1.spl`, `driver_unit_tldr_imports_v1.spl`, or `driver_hir_pipeline_lowering.spl`.
  2. `FrozenProviderArtifactV1` (`frozen_provider_table_v1.spl:127`) still retains `encoded_bytes: [u8]`, `rows: [FrozenProviderDeclRowV1]`, and `name_to_ordinal: Dict<text, i64>` on the Simple heap even after `_fpt_publish_backing_file` writes `.fpt` to disk.
  3. `FPT1` encodes only declaration summary digests and inline bodies—not the full `HirType`/signature/field-layout/enum/trait interface arenas needed by `50.mir` `MirLowering` (`mir_shard_hir_residency_v1.md:59-65`), so `driver_hir_pipeline_lowering.spl:1420` still calls `hir_unit_import_interface_load_v1` -> `hir_cache_load_parsed_v1` (text `spl-hircodec-v25` decode into per-process `HirModule` objects).

### 2.5 MIR Fork COW, Batch Reclamation, LTO & Perf Qualification Gates (PR #15374 Reconciled)
- **Files verified:**
  - `src/compiler/80.driver/driver_build/native_mir_fork_v1.spl` (718 lines) & `doc/05_design/compiler/perf/mir_fork_workers_cow_v1.md` (310 lines)
  - `src/compiler/80.driver/driver_pipeline_lowering.spl` (`native_mir_fork_at_claim_loop_v1` at line 1722)
  - `src/compiler/80.driver/driver_build/batch_memory_reclaim_v1.spl` (442 lines)
  - `src/compiler/80.driver/driver_build/lto_bitcode_handoff_v1.spl` (**landed in PR #15374**, 293 lines; `LtoHandoffSessionV1`, `require_mir_retired_before_lto`)
  - `src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl` (**landed in PR #15374**, 245 lines; `DriverMemoryActivationPolicyV1`, `CarbonMemoryQualThresholdsV1` with `max_closure_peak_mib = 6144`, `CarbonMemoryQualSampleV1` with `worker_pss_reduction_pct`, `adjudicate_carbon_memory_qual_v1`, `carbon_memory_qual_to_peer_v2_sdn_v1`)
  - `src/lib/nogc_sync_mut/test_runner/shared_memory_inventory_v1.spl` (**landed in PR #15374**, 270 lines)
  - `test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs` (**landed in PR #15374**, 180 lines) & `check_carbon_memory_improvement.shs` (**landed in PR #15374**, 447 lines)
  - `src/runtime/runtime_fork.c` (lines 65–73, 689–735) & `src/compiler_rust/runtime/src/fork_shared_heap_v1.rs`
- **Observed bottlenecks & gaps:**
  1. `SIMPLE_MIR_FORK_WORKERS=N` is experimental and unexecuted (`mir_fork_workers_cow_v1.md:3`), defaults `SIMPLE_MIR_FORK_CHILD_KB` to `12000000` KiB, and `SIMPLE_MIR_SHARD_INTERFACE_HIR` explicitly refuses arming when `SIMPLE_MIR_FORK_WORKERS > 1` (`mir_shard_hir_residency_v1.md:103`).
  2. On Windows (`_WIN32`), `rt_fork_shared_heap_v1` returns `-3` (`runtime_fork.c:65–67`), with no persistent `CreateFileMappingW` worker pool yet.
  3. `check_carbon_memory_improvement.shs` currently runs only the synthetic C `pss_bench.c` (`FPT1` 16 MiB) + single-file `.smf` check, and `carbon_memory_qualification_gate.shs` does not yet enforce live 260-module Stage-3 `mapped_cache_kib > 0`, `mapped_private_dirty_kib <= 1024`, or `worker_pss_reduction_pct >= 70`.

---

## 3. Existing Plan Reconciliation & Landed-vs-Remaining Delta

| Existing Plan / Design / Artifact | Scope | Status | Verified `file:line` Anchor | Remaining Delta for This Feature |
|---|---|---|---|---|
| `carbon_compiler_runner_memory_plan_2026-12-07.md` **Phase 1 (Cuts 1–3)** | Batch MIR reclaim, `FPT1`, `ObjectHandoffQueueV1`, `BuildRunnerSharedMemorySessionV1` | **LANDED** | `batch_memory_reclaim_v1.spl:1-442`, `frozen_provider_table_v1.spl:1-963`, `object_handoff_descriptor_v1.spl`, `shared_memory_session_v1.spl:1-262` | Wire `FrozenProviderStoreV1` into live `CompilerDriver` & `50.mir` |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` **Phase 2 (Activation)** | Stage-3 default-enablement policy for `SIMPLE_BATCH_MIR_RECLAIM=1` + `SIMPLE_BUILD_SESSION_END=1` | **PARTIAL** (policy landed; Stage-3 cgroup run open) | `memory_qualification_receipt_v1.spl:16-128` (`evaluate_driver_memory_activation_v1`, `max_closure_peak_mib: 6144`) | Run live Stage-3 260-mod cgroup qualification (`<= 6144 MiB`) |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` **Phase 3A/3B** | `ParseSessionRegistryV1` & `HirModule -> FPT1` bridge | **PARTIAL** (modules landed; not wired on hot path) | `parse_session_owner_v1.spl:45-271`, `driver_frozen_provider_bridge_v1.spl:249-379` | Wire into `CompilerDriver` streaming parse & HIR lowering |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` **Phase 4 & 4->2** | `rt_file_view_map_ro_*_v1` C/Rust twins & `FPT1` mmap adapter | **PARTIAL** (FPT1 adapter landed; capacity/locking/FPT2/driver wiring open) | `runtime_file_view.c:72,932-1025`, `file_view.rs:75-97`, `frozen_provider_mmap_v1.spl:14-187`, `frozen_provider_mmap_live_port_v1.spl:14-23` | Bump `FILE_VIEW_MAP_CAPACITY=1024`, add `rwlock` + `read_utf8_v1`, extend to `FPT2` |
| `carbon_compiler_runner_memory_plan_2026-12-07.md` **Phase 5A/5B & 6A/6B** | Linker transport, `TestRunnerSharedInventoryV1`, `LtoHandoffSessionV1`, `peer-qualification-v2` gates | **PARTIAL** (codecs/gates landed; live Stage-3 matrix open) | `object_handoff_link_bridge_v1.spl`, `shared_memory_inventory_v1.spl:52-270`, `lto_bitcode_handoff_v1.spl:44-293`, `carbon_memory_qualification_gate.shs:31-180`, `check_carbon_memory_improvement.shs:1-447` | Extend gate `.shs` + `memory_qualification_receipt_v1.spl` with `mapped_cache_kib` & `mapped_private_dirty_kib`, run live Stage-3 |
| `hir_import_replica_residency_v1.md` | Step 1 identity `imported_layouts`; Step 2 stop symbol replicas; Step 3 interned decode | **PARTIAL** (Step 1 landed; Steps 2–3 open) | `hir_import_replica_residency_v1.md:78-147` (`imported_layout_row_v1.spl`) | Replace per-importer `HirSymbol` replicas with `FPT2` mapped lookup + `ImporterBindingOverlayV1` |
| `mir_shard_hir_residency_v1.md` | `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` (interface-only HIR in shard workers, reload on claim) | **LANDED** (default ON in shard workers; refuses `FORK>1`) | `mir_shard_hir_residency_v1.md:3-127`, `driver_mir_shard_hir_residency_v1.spl:61` | Unify `FPT2` mapped interface-HIR across shard, unit, and fork workers |
| `mir_fork_workers_cow_v1.md` | `SIMPLE_MIR_FORK_WORKERS=N` post-mono COW fork | **PARTIAL** (implemented, unexecuted, Linux-only) | `native_mir_fork_v1.spl:39-718`, `runtime_fork.c:65-73,689-735` | Qualify POSIX fork COW + `BATCH_MIR_RECLAIM=1`; add Windows `CreateFileMappingW` persistent pool |
| `immutable_views_async_init_revisions_2026-11-13.md` & `pseudo_immutable_cache_async_build_design.md` | `Immutable<T>`/`FrozenImmutable<T>`, `phase_cell_*_v1`, `REV-02` `FileAstV1`, `TldrTableV1`, `.spab` mmap | **PARTIAL** (`phase_cell`, `REV-02`, `TldrTableV1`, `.spab` landed; live `.spab` zero-copy & async wiring open) | `canonical_cache_codec_v1.spl:1-1601`, `tldr_table_v1.spl:25-51`, `flat_pool_packed_v1.spl:1-120`, `frontend_spab_cache_v1.spl:15-18` | Coordinate `.spab` `PersistentMappedFileViewV1` slabs with `REV-02`; map `TLDRP1` without breaking `TldrTableV1` |
| `p02_immutable_mapping.md` & `item5_shared_provider_interfaces_2026-10-09.md` | `I5-P02-AC01..08` immutable provider mapping acceptance criteria | **LANDED IN `SCN-SHM-*`** | `p02_immutable_mapping.md:1-22`, `carbon_cross_process_ir_cache_sharing_spec.spl` | Verified in `SCN-SHM-01..08` (`FPT2`/`TLDRP1`/`SPAB` digest, pin, mutation-refusal & zero-source-parse checks) |

---

## 4. 2026-12-09 Stabilization Update (`work/shm-goal-fix-20261209`)

1. **MDSOC Layer & Pure-Simple Stage-2 Fixes:** Shared object-handoff types extracted to `src/compiler/00.common/driver_build_types/object_handoff_types_v1.spl` (`70.backend/linker/object_handoff_link_bridge_v1.spl` has zero `80.driver` imports); `SPL-PAT-001` (`match s.to_i64()`) replaced in `driver_compiler_type.spl` and `object_handoff_link_bridge_v1.spl`; legacy `\(...)` lambdas in `win_mapped_worker_pool_v1_spec.spl` rewritten to `\x:`/`\:`.
2. **Rust SFFI & Parity Baseline:** `rt_file_view_map_ro_*_v1` and `rt_phase_cell_{wait_u32,wake}_v1` registered in `runtime_sffi.rs`, `cache_host.rs`, and `runtime_symbols.rs`; `check-runtime-file-view.shs` exercises both `rt_file_view_selfcheck.c` and `rt_file_view_map_ro_v2_selfcheck.c`.
3. **Slim-Core Closure & Live IR SHM Wiring:** `frozen_provider_table_v1.spl` decoupled from `canonical_cache_codec_v1.spl`, CLI flag helpers split into `win_shm_cli_flags_v1.spl` with `use lazy` on `win_mapped_worker_pool_v1.spl`, `<cache_root>/ir_shm/pack_manifest.sdn` (`simple.ir-shm-manifest/v1`) added, and coordinator/worker wiring completed across `CompilerDriver`, `ParseSessionRegistryV1`, `tldr_pack_seal_v1`, `hir_fpt2_provider_attach_v1`, and `MirLowering.query_frozen_provider_layout_v1` / `prescan_frozen_provider_modules_v1`.
4. **Qualification Harness Fixes:** `check_carbon_memory_improvement.shs` uses capability probing rather than stripped `strings` alone, launches Stage-3 from repo root with explicit `--source` and sanitized `env -i` + 8-worker sharding, captures in-scope `memory.peak` before exit, and validates `peer-qualification-v2` receipts via `carbon_memory_qualification_gate.shs --require-shm`.
