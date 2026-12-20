# Architecture: Cross-Process Physical-Memory Sharing for Carbon IR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`, merged PR #15374)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Status:** Proposed Architecture (Option 2 + NFR Option 2 alignment)
**Requirements:** [Feature](../../02_requirements/feature/carbon_cross_process_ir_cache_sharing.md) · [NFR](../../02_requirements/nfr/carbon_cross_process_ir_cache_sharing.md)
**Related Docs:**
- [carbon_compiler_runner_memory_design_v1.md](../../05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md)
- [carbon_compiler_runner_memory_plan_2026-12-07.md](../../03_plan/compiler/memory/carbon_compiler_runner_memory_plan_2026-12-07.md)
- [mir_fork_workers_cow_v1.md](../../05_design/compiler/perf/mir_fork_workers_cow_v1.md)
- [hir_import_replica_residency_v1.md](../../05_design/compiler/perf/hir_import_replica_residency_v1.md)
- [mir_shard_hir_residency_v1.md](../../05_design/compiler/perf/mir_shard_hir_residency_v1.md)
- [pseudo_immutable_cache_async_build_design.md](../../05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md)
- [immutable_views_async_init_revisions_2026-11-13.md](../../03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md)
- [p02_immutable_mapping.md](../../03_plan/sys_test/item5_pending/p02_immutable_mapping.md)
- [mdsoc_architecture_tobe.md](mdsoc/mdsoc_architecture_tobe.md)
- [carbon_lib_packs.sdn](../../../config/build/carbon_lib_packs.sdn)

---

## 1. Architectural Thesis & Four-Cache Convergence

To eliminate redundant per-worker `[heap]`/`[anon]` decoding (`9,636.2 MiB` `Private_Dirty`, `0 KiB` `mapped_cache` on the 260-module `test_runner_new` Stage 2 baseline) and bound Stage-3 cgroup peak RSS to `<= 6144 MiB`, all four compiler IR/cache layers converge onto **pointer-free, offset-relative, generation-pinned read-only mappings** (`MAP_SHARED` on POSIX, `CreateFileMappingW(PAGE_READONLY)` + `MapViewOfFile(FILE_MAP_READ)` on Windows) backed by `PersistentMappedFileViewV1` (`src/lib/nogc_sync_mut/io/read_only_file_view.spl`) and the landed `FrozenProviderMmapPortV1` seam (`src/compiler/20.hir/frozen_provider_mmap_v1.spl` + `frozen_provider_mmap_live_port_v1.spl`):

| Cache Layer | Existing Problem | Shared Physical Backing | Private Per-Worker Overlay |
|---|---|---|---|
| **1. Parse / AST** | `.spab` (`SPLARTF1`) re-materializes ~154 module-global pools into heap; `ParseSessionRegistryV1` dumps text blobs. | Consolidated `.spab` pack slabs + direct offset token cursor (`PersistentMappedFileViewV1`, coordinated with Lane 4 `REV-02` / `canonical_cache_codec_v1.spl` `FileAstV1`). | `ParseSessionRegistryV1` active task cursor + local `ParserModule` assembly for picked files only. |
| **2. TLDR Summaries** | `unit_tldr_plan_with_sources_v1` reads per-module text `.tldrs` (`file_read`) and builds heap `ModuleSurface` arrays. | Packed `TLDRP1` closure/pack index slab mapped once per worker (`MAP_SHARED` / `FILE_MAP_READ`), aligned with `TldrTableV1` write-once slots. | `UnitTldrSurfaceIndexV1` ordinal handles (`(slab_id, mod_ordinal)`); fallback parse list for picked/incomplete modules only. |
| **3. HIR Provider Surfaces** | `109,371` of `142,412` symbol rows are per-importer replicas (`16.25×` avg); `frozen_provider_mmap_v1.spl` only wraps `FPT1` (`116 B`) with `read_slice_fn` and has no live driver callers; `hir_unit_import_interface_load_v1` decodes text `.hir`. | Extend `frozen_provider_mmap_v1.spl` + `frozen_provider_mmap_live_port_v1.spl` + `frozen_provider_table_v1.spl` to `FPT2` packed interface-HIR + provider declaration slabs (`HirType`/layout/callable/inline arenas). | `ImporterBindingOverlayV1` (aliases, visibility, use-site spans, `uses_inline_body`) + module-private locals (`26,252` rows). |
| **4. MIR Lowering & Codegen** | Each shard worker holds 25–29 GiB pre-lowering state or retains `+7,031 MiB` promoted MIR/codegen graphs until exit (`SIMPLE_MIR_SHARD_INTERFACE_HIR=1` excludes `FORK>1`). | **POSIX:** `SIMPLE_MIR_FORK_WORKERS=N` (`rt_fork_shared_heap_v1`) post-mono COW + mapped `FPT2`/`TLDRP1`. **Windows:** persistent pre-spawned worker pool mapping `FPT2`/`TLDRP1`/`.spab` via `CreateFileMappingW`. | Per-batch `MirModule` + `MirLowering` scratch reclaimed via `SIMPLE_BATCH_MIR_RECLAIM=1` (`rt_rc_release`) + `BuildSession` scope sweep before `LtoHandoffSessionV1`. |

```mermaid
flowchart TD
    subgraph "Runtime and SFFI Layer (C/Rust I7 Twins)"
        RT["runtime_file_view.c + file_view.rs (rt_file_view_map_ro_*_v1)"]
        FK["runtime_fork.c + fork_shared_heap_v1.rs (rt_fork_shared_heap_v1)"]
        ROV["read_only_file_view.spl (PersistentMappedFileViewV1)"]
        RT --> ROV
    end

    subgraph "Frontend 10.frontend and HIR 20.hir"
        SPAB["flat_pool_packed_v1.spl (.spab Slabs + REV-02)"]
        PSO["parse_session_owner_v1.spl (ParseSessionRegistryV1)"]
        FPT["frozen_provider_table_v1 + frozen_provider_mmap_v1 + live_port (FPT1/FPT2)"]
        SPAB --> ROV
        FPT --> ROV
    end

    subgraph "MIR 50.mir, Driver 80.driver and Dual Execution"
        CD["CompilerDriver + driver_frozen_provider_bridge_v1.spl"]
        TLDR["driver_unit_tldr_imports_v1.spl (TLDRP1 Index)"]
        MIRP["50.mir/mir_frozen_provider_port_v1.spl"]
        POSIX["POSIX Root: rt_fork_shared_heap_v1 (COW Children)"]
        WIN["Windows Coordinator: Persistent Worker Pool (CreateFileMappingW)"]
        CD --> TLDR
        CD --> FPT
        CD --> PSO
        CD --> MIRP
        MIRP --> FPT
        CD --> POSIX
        CD --> WIN
        FK --> POSIX
        ROV --> WIN
    end

    subgraph "Qualification and Telemetry (PR #15374 Extended)"
        SMAPS["/proc/pid/smaps_rollup + cgroup v2 memory.peak"]
        MQR["memory_qualification_receipt_v1.spl (peer-qualification-v2)"]
        GATE["carbon_memory_qualification_gate.shs + check_carbon_memory_improvement.shs"]
        POSIX --> SMAPS
        WIN --> SMAPS
        SMAPS --> MQR
        MQR --> GATE
    end
```

---

## 2. MDSOC Layer Mapping & Carbon 16-Pack / Slim-Core Bounds

Per `doc/04_architecture/compiler/mdsoc/mdsoc_architecture_tobe.md` and `config/build/carbon_lib_packs.sdn` (`schema: simple.carbon-lib-packs/v1`), dependencies flow strictly downward through numbered MDSOC layers and acyclic Carbon packs:

| MDSOC Layer | Carbon 16-Pack (`carbon_lib_packs.sdn`) | Owned Shared-Memory Modules | Allowed Upward/Downward Dependencies |
|---|---|---|---|
| **Runtime C/Rust** | Host runtime (`libsimple_rt.a`) | `src/runtime/runtime_file_view.c`, `src/compiler_rust/runtime/src/file_view.rs`, `src/runtime/runtime_fork.c` | Zero Simple module imports; C & Rust twins must satisfy `I7` (`rt_dual_implementation_baseline`). |
| **Stdlib `nogc_sync_mut`** | `simple_nogc_sync_mut` | `src/lib/nogc_sync_mut/io/read_only_file_view.spl`, `src/lib/nogc_sync_mut/sffi/process.spl`, `src/lib/nogc_sync_mut/test_runner/shared_memory_inventory_v1.spl` | Depends on `simple_common`, `simple_nogc_sync_immut`, `simple_nogc_async_mut` (per `config/build/carbon_lib_packs.sdn`). Never imports `compiler_*`. |
| **00.common** | `simple_common` / `compiler_front` | `hash_algorithm_registry_v1`, `digest_v1_*`, `span_intern_v1`, `canonical_cache_codec_v1.spl` (`REV-02` `FileAstV1`), `node_lifecycle_contracts.spl` (`phase_cell_*_v1`), `driver_build_types/object_handoff_types_v1.spl` | Zero imports from `10.frontend`..`99.loader`. Breaks `70.backend -> 80.driver` upward import via shared `ObjectHandoffDescriptorV1` / `ObjectHandoffQueueV1` types. |
| **10.frontend** | `compiler_front` | `flat_pool_codec.spl`, `flat_pool_packed_v1.spl`, `frontend_spab_cache_v1.spl`, `frontend_shared_parse_cas_v1.spl`, `parse_session_owner_v1.spl` | Imports `simple_common` and `simple_nogc_sync_mut` (`PersistentMappedFileViewV1` via `read_only_file_view`). Never imports `20.hir` or `80.driver`. |
| **20.hir** | `compiler_hir` | `frozen_provider_table_v1.spl`, `frozen_provider_mmap_v1.spl`, `frozen_provider_mmap_live_port_v1.spl` (`FPT1`/`FPT2` mapped reader/store), `hir_column_arena_v1.spl`, `hir_codec.spl` | Direct pack deps are `compiler_front` + `simple_common` (`simple_nogc_sync_mut` is transitive via `compiler_front`). Never imports `50.mir`, `70.backend`, or `80.driver`. |
| **50.mir** | `compiler_mir` | `mir_frozen_provider_port_v1.spl` (read-only `FPT2` query port), `mir_lowering_types.spl`, `BatchMemoryCountersV1` target hooks | Direct pack deps are `compiler_hir` + `compiler_front` + `simple_common`. Never imports `80.driver`. |
| **80.driver** | `compiler_driver` | `driver_compiler_type.spl` (`IrShmPackManifestV1`, `pack_manifest.sdn`), `driver_frozen_provider_bridge_v1.spl`, `driver_unit_tldr_imports_v1.spl`, `driver_hir_cache.spl`, `driver_pipeline_lowering.spl`, `driver_build/{native_mir_fork_v1,batch_memory_reclaim_v1,lto_bitcode_handoff_v1,memory_qualification_receipt_v1,win_mapped_worker_pool_v1,win_shm_cli_flags_v1}.spl`, `cache/{tldr_summary_v1,reader/tldr_table_v1}.spl` | Orchestrator layer: probes `frozen_provider_mmap_port_live_v1()`, seals & discovers `<cache_root>/ir_shm/pack_manifest.sdn`, coordinates POSIX fork vs Windows worker pool, and enforces capability gating. |

### Slim-Core, Pack Isolation & Existing-Plan Alignment Invariants
1. **Slim-core closure budget (`cli/main.spl <= 1669`):** `frozen_provider_table_v1.spl` uses local LE byte helpers rather than importing `canonical_cache_codec_v1.spl`, and `native_build_worker_entry.spl` imports CLI flag helpers from `win_shm_cli_flags_v1.spl` with `use lazy` on `win_mapped_worker_pool_v1.spl` so `src/app/cli/main.spl` remains within the static closure ceiling (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`).
2. **No new `simple_nogc_async_mut` dependency leak into `compiler_front`:** Routing `.spab`, `FPT2`, and `TLDRP1` through `std.nogc_sync_mut.io.read_only_file_view` (`PersistentMappedFileViewV1`) keeps `10.frontend` and `20.hir` out of `simple_nogc_async_mut`.
3. **Zero new single-lane `rt_*` externs:** Any runtime enhancement to `rt_file_view_map_ro_*_v1` is implemented identically in `src/runtime/runtime_file_view.c` and `src/compiler_rust/runtime/src/file_view.rs`.
4. **Existing immutable-async alignment:** `FPT2`, `TLDRP1`, and `.spab` slabs preserve the pseudo-immutable write-once contract (`{payload: immutable, slots: write-once}` in `pseudo_immutable_cache_async_build_design.md` §4, `phase_cell_*_v1` in `immutable_views_async_init_revisions_2026-11-13.md`, `TldrTableV1` in `tldr_table_v1.spl`, and `I5-P02-AC01..08` in `p02_immutable_mapping.md`). Full landed-vs-remaining reconciliation lives in [carbon_cross_process_ir_cache_sharing_plan_2026-12-08.md](../../03_plan/compiler/memory/carbon_cross_process_ir_cache_sharing_plan_2026-12-08.md) §1.

---

## 3. Cross-Process & Cross-Platform Execution Architecture

### 3.1 Consolidated Pack-Slab Topology (Solving `FILE_VIEW_MAP_CAPACITY = 256`)
Opening one `mmap` per module (`260`–`1,871` modules × `{.spab, .tldrs, .fpt}` = `780`–`5,613` handles) exceeds `runtime_file_view.c`'s `FILE_VIEW_MAP_CAPACITY = 256` and multiplies kernel VMA count. Instead:
- **Build/Closure Slabs:** Modules belonging to a Carbon 16-pack or closure shard are grouped into at most **16 pack slabs + 1 closure delta slab** (`<= 32` `PersistentMappedFileViewV1` handles total per worker), leaving `> 200` handle slots free even under `FILE_VIEW_MAP_CAPACITY = 256` (while raising `FILE_VIEW_MAP_CAPACITY` to `1024` as defense-in-depth).
- **Direct Offset Resolution:** Every slab begins with a sorted module directory `(module_id_xxh3_128, module_id_off, payload_off, payload_len, payload_sha256)`. Workers locate any imported module's `FPT2` interface-HIR or `TLDRP1` summary via binary search in `O(log M)` directly on mapped pages.

### 3.2 POSIX vs Windows Dual Execution Topology

```mermaid
flowchart LR
    C["Coordinator (native_build_main.spl / BuildRunner)"] --> S["Publish Immutable Slabs (FPT2 + TLDRP1 + .spab) Atomic No-Replace"]
    S --> D{"Host OS Capability Probe"}
    D -->|"Linux POSIX (rt_fork_shared_heap_v1)"| R["1 Root Worker: Load Slabs + HIR/MIR Setup"]
    R -->|"fork() Post-Mono COW"| W1["Child 0..N-1: Read Shared Pages + Lower 1/N Share + Reclaim Batch"]
    W1 --> L["Ordered ObjectHandoffQueueV1 -> Linker"]
    D -->|"Windows Win32 (CreateFileMappingW + MapViewOfFile)"| P["Pre-Spawned Persistent Worker Pool (N Workers)"]
    P -->|"Attach PAGE_READONLY Views + SDN Task IPC"| W2["Workers 0..N-1: Map Shared Slabs + Lower Assigned Batch + Flush Session"]
    W2 --> L
```

- **POSIX Path (`SIMPLE_MIR_FORK_WORKERS=N`):**
  1. Root worker maps `TLDRP1` + `FPT2` slabs once (`MAP_SHARED`, `PROT_READ`), parses only picked/fallback files, runs `mir_setup` once, and freezes `ImporterBindingOverlayV1` + immortal registries before calling `rt_fork_shared_heap_v1()`.
  2. Children inherit both the `MAP_SHARED` slabs (`Shared_Clean`, `Private_Dirty ~ 0`) and the post-mono root heap (`COW`), claim `1/N` batches bounded by `SIMPLE_MIR_FORK_CHILD_KB`, reclaim per-batch `MirModule`s via `SIMPLE_BATCH_MIR_RECLAIM=1` (before any `LtoHandoffSessionV1` admission), and exit via `rt_fork_child_exit`.
- **Windows Path (`_WIN32` Persistent Mapped Worker Pool):**
  1. Because `rt_fork_shared_heap_v1` returns `-3` on Windows, the coordinator spawns `N` persistent `native_build_worker --persistent-shm` processes once per build session (or reuses a warm `BuildRunner` worker pool).
  2. Each worker receives the current generation's slab paths + `snapshot_digest` over SDN task messages, opens `PersistentMappedFileViewV1` via `frozen_provider_mmap_port_live_v1()` (`CreateFileMappingW(..., PAGE_READONLY)` + `MapViewOfFile(..., FILE_MAP_READ)`), maps the identical OS physical pages as its sibling workers, lowers assigned batches with `BuildSession` / `rt_rc_release` cleanup between tasks, and keeps the mapped views open across tasks until the generation retires (`pin_count == 0`).

---

## 4. Bootstrap Transition & Capability Gating

During bootstrap, the host `bin/simple` Stage 2 binary may predate new runtime `rt_file_view_map_ro_*_v1` or `rt_fork_shared_heap_v1` additions:
1. **Runtime Probe at `CompilerDriver.create`:** Issue one bounded probe via `frozen_provider_mmap_port_live_v1()` / `rt_file_view_mapping_supported_v1`.
2. **Fail-Closed Fallback:** If `rt_file_view_map_ro_open_v1` returns an unbacked/sentinel failure or `ReadOnlyFileViewErrorV1.mapping_unsupported`, `CompilerDriver` logs `[ir-shm] capability=fallback reason=map-ro-unavailable` once and routes transparently to the verified buffered `hir_unit_import_interface_load_v1` / `tldr_summary_ensure_v1` / `frontend_spab_load_v1` path without altering semantic output.
3. **No Silent Miscompile:** Missing or corrupt mapped slabs always fall back to verified reparse/HIR lowering and never emit partial `.o` artifacts.
