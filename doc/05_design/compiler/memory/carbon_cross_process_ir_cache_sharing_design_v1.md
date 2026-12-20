# Detail Design v1: Cross-Process Physical-Memory Sharing for Parse, TLDR, HIR, and MIR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`, merged PR #15374)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Requirements:** [Feature](../../../02_requirements/feature/carbon_cross_process_ir_cache_sharing.md) · [NFR](../../../02_requirements/nfr/carbon_cross_process_ir_cache_sharing.md)
**Architecture:** [carbon_cross_process_ir_cache_sharing.md](../../../04_architecture/compiler/carbon_cross_process_ir_cache_sharing.md)
**Carbon Memory Baseline:** [carbon_compiler_runner_memory_design_v1.md](carbon_compiler_runner_memory_design_v1.md)

---

## 1. Pointer-Free Binary Layouts & Zero-Copy Runtime Access

All shared cross-process IR caches use **little-endian, 64-byte section-aligned, pointer-free relative offsets** with mandatory bounds validation and trailing SHA-256 digests. No raw virtual memory address, PID, timestamp, or host-specific path prefix may appear inside any mapped payload.

### 1.1 Runtime `PersistentMappedFileViewV1` Enhancements (`runtime_file_view.c` & `file_view.rs`)
Current state in `src/runtime/runtime_file_view.c`:
- `FILE_VIEW_MAP_CAPACITY = 256` (`line 72`), `FILE_VIEW_MAP_MAX_BYTES = 268435456` (256 MiB, `line 75`).
- `rt_file_view_map_ro_read_u32_le_v1` acquires exclusive `file_view_lock` on every 4-byte load, and `rt_file_view_map_ro_read_slice_v1` allocates a fresh `[u8]` on every read.

**Design Updates (C + Rust `I7` Twins):**
1. **Raise `FILE_VIEW_MAP_CAPACITY` from `256` to `1024`** (`FILE_VIEW_MAP_TAG_MASK` `0xFFFFFC0000000000` already reserves 10 slot bits `0..1023` in `decode_map_ro_handle`, matching `FILE_VIEW_CAPACITY = 1024`).
2. **Contention-free shared-reader locking & quiesced-retire invariant:** Replace the global exclusive `file_view_lock` on read-only map hot paths (`rt_file_view_map_ro_{size,read_slice,read_u32_le,read_u64_le,read_utf8}_v1`) with a shared reader-writer lock (`pthread_rwlock_rdlock` on POSIX, `AcquireSRWLockShared` on Win32 `SRWLOCK` — already used in `runtime_file_view.c`). Only `rt_file_view_map_ro_open_v1` and `rt_file_view_map_ro_close_v1` take the exclusive write lock (`pthread_rwlock_wrlock` / `AcquireSRWLockExclusive`), and callers additionally obey the `ProviderPinLeaseV1` quiesced-retire invariant (`pin_count == 0` before `close`), guaranteeing concurrent reader tasks never contend with each other and can never race with `munmap`/`UnmapViewOfFile`.
3. **Direct UTF-8 string & `u64` materialization:** Add `rt_file_view_map_ro_read_utf8_v1(map_handle: i64, offset: u64, length: u64) -> text?` and `rt_file_view_map_ro_read_u64_le_v1(map_handle: i64, offset: u64) -> i64` (in both `runtime_file_view.c` and `file_view.rs`, wrapped as `read_only_file_view_map_ro_read_utf8_v1` and `read_only_file_view_map_ro_read_u64_le_v1` in `read_only_file_view.spl`). `rt_file_view_map_ro_read_utf8_v1` validates UTF-8 directly on `(s->base + offset, length)` and allocates the target `SplString` in one copy, avoiding the intermediate `[u8]` array allocation currently paid by `_fpt_decode_utf8_range`.

### 1.2 Extend `frozen_provider_mmap_v1` + `frozen_provider_table_v1` to `FPT2` Interface-HIR Slabs
**Reuse Decision (PR #15374 Reconciled):** Do **NOT** introduce a parallel mapped-view wrapper alongside `src/compiler/20.hir/frozen_provider_mmap_v1.spl` (`187` lines) and `src/compiler/20.hir/frozen_provider_mmap_live_port_v1.spl` (`23` lines). Instead, extend `FrozenProviderMmapPortV1`, `FrozenProviderMappedHandleV1`, and `FrozenProviderArtifactV1` (`frozen_provider_table_v1.spl`) to support both `FPT1` (`"FPT1"`, `0x31545046`, `>= 116` bytes) and `FPT2` (`"FPT2"`, `0x32545046`, `FPT_VERSION_V2 = 2`):
- Extend `FrozenProviderMmapPortV1` with `read_utf8_fn: fn(PersistentMappedFileViewV1, u64, u64) -> Result<text, ReadOnlyFileViewErrorV1>` and `read_u64_le_fn: fn(PersistentMappedFileViewV1, u64) -> Result<i64, ReadOnlyFileViewErrorV1>`, wired in `frozen_provider_mmap_port_live_v1()`.
- Extend `FrozenProviderMappedHandleV1` with `format_version: i64` (`1` or `2`) and validated `FPT2` header section offsets (`module_count`, `decl_row_count`, `mod_dir_off`, `decl_table_off`, `type_arena_off`, `layout_arena_off`, `str_pool_off`, `body_section_off`, `payload_end`).
- Add `mapped_handle: FrozenProviderMappedHandleV1?` to `FrozenProviderArtifactV1` (`frozen_provider_table_v1.spl:127`) so mapped `FPT1`/`FPT2` artifacts leave `encoded_bytes: []`, `rows: []`, and `name_to_ordinal: {}` empty on the Simple heap. Note: `frozen_provider_table_v1.spl` uses local LE byte helpers rather than importing `canonical_cache_codec_v1.spl` to preserve `cli/main.spl` closure limits.
- **Pack Manifest & Live `CompilerDriver` / `50.mir` Wiring:** `<cache_root>/ir_shm/pack_manifest.sdn` (`schema: "simple.ir-shm-manifest/v1"`, parsed/written by `driver_compiler_type.spl` and discovered by `win_shm_discover_pack_files_v1`) records `generation`, `snapshot_digest`, `slab_root_dir`, `fpt2_pack_paths`, `tldr_pack_paths`, and `spab_pack_paths`. `CompilerDriver.ensure_ir_shm_configured_v1` probes `driver_frozen_provider_probe_capability_v1` and attaches slabs onto `ParseSessionRegistryV1`, `tldr_pack_seal_v1`, `hir_fpt2_provider_attach_v1`, and `MirLowering.prescan_frozen_provider_modules_v1` / `query_frozen_provider_layout_v1`.

```
+-------------------------------------------------------------------+
| FPT2 Header (80 bytes, LE, followed by 48-byte zero pad -> off 128)|
|   [0..4)   magic "FPT2"      [4..8)   version = 2                 |
|   [8..12)  layout_tag        [12..16) module_count                |
|   [16..20) decl_row_count    [20..24) generation                  |
|   [24..28) mod_dir_off       [28..32) mod_dir_len                 |
|   [32..36) decl_table_off    [36..40) decl_table_len              |
|   [40..44) type_arena_off    [44..48) type_arena_len              |
|   [48..52) layout_arena_off  [52..56) layout_arena_len            |
|   [56..60) str_pool_off      [60..64) str_pool_len                |
|   [64..68) body_section_off  [68..72) body_section_len            |
|   [72..76) payload_end       [76..80) reserved_pad = 0            |
|   [80..128) header_align_pad (48 zero bytes; 64B section align)   |
+-------------------------------------------------------------------+
| Module Directory (module_count * 40 bytes, sorted by xxh3_128)    |
|   [0..16)  module_key[16]    [16..20) name_off (rel str_pool)     |
|   [20..24) name_len          [24..28) variant_off (rel str_pool)  |
|   [28..32) variant_len       [32..36) decl_start_ord              |
|   [36..40) decl_count                                             |
+-------------------------------------------------------------------+
| Declaration Row Table (decl_row_count * 64 bytes)                 |
|   [0..48)  FPT1 48B row fields (12 x u32 LE; body_off rel to      |
|            body_section_off, strings rel to str_pool_off)         |
|   [48..52) type_arena_off    [52..56) type_arena_len              |
|   [56..60) layout_off        [60..64) layout_len                  |
+-------------------------------------------------------------------+
| Type Arena (canonical flat HirType records, index-referenced)     |
| Layout Arena (field offsets, enum variants, trait vtable slots)   |
| String Pool (deduplicated sorted UTF-8 bytes)                     |
| Inline Body Section (body_section_off..payload_end; inline only)  |
+-------------------------------------------------------------------+
| Trailer (64 bytes at payload_end): lowercase SHA-256 hex digest   |
+-------------------------------------------------------------------+
```

- Lookups binary-search the sorted module directory / sorted per-module declaration table directly over `FrozenProviderMappedHandleV1`, decoding **only** the referenced `ResolvedProviderDeclV1` / `HirType` / `HirClass` layout into the worker's T0 transient scope, eliminating `spl-hircodec-v25` per-importer decode in `hir_unit_import_interface_load_v1`.
- **Compatibility:** If `mapped_handle` is `None` (interpreter or pre-Stage-2 bootstrap seed), `FrozenProviderStoreV1` falls back to `encoded_bytes` seamlessly.

### 1.3 `TLDRP1` — Consolidated Packed TLDR Summary Index (`tldr_summary_v1.spl` & `TldrTableV1`)
Replaces 260–1,871 separate text `.tldrs` reads with one mapped pack/closure index `"TLDRP1"` (`64`-byte header, `48`-byte directory rows, `16`-byte section records, `64`-byte trailing SHA-256 hex digest), feeding lazy write-once slots (`TldrTableV1` in `src/compiler/80.driver/cache/reader/tldr_table_v1.spl`):
- **Header (64 bytes, LE):**
  - `[0..6)` `magic` (`"TLDRP1"`, 6B), `[6..8)` `version` (`u16 = 1`, 2B)
  - `[8..12)` `layout_tag` (`u32 = 0x01040202`), `[12..16)` `generation` (`u32`)
  - `[16..20)` `module_count` (`u32`), `[20..24)` `section_count` (`u32`)
  - `[24..28)` `dir_off` (`u32 = 64`), `[28..32)` `dir_len` (`u32 = module_count * 48`)
  - `[32..36)` `sections_off` (`u32`, 64-byte aligned), `[36..40)` `sections_len` (`u32 = section_count * 16`)
  - `[40..44)` `str_pool_off` (`u32`, 64-byte aligned), `[44..48)` `str_pool_len` (`u32`)
  - `[48..52)` `payload_end` (`u32 = str_pool_off + str_pool_len`), `[52..64)` `reserved_pad` (`12` zero bytes)
- **Sorted Module Directory (`module_count * 48` bytes, sorted by `module_key`):**
  - `[0..16)` `module_key[16]` (`xxh3_128` of canonical `module_id`)
  - `[16..20)` `module_name_off` (`u32`, rel to `str_pool_off`), `[20..24)` `module_name_len` (`u32`)
  - `[24..28)` `source_sha256_off` (`u32`, rel to `str_pool_off`; fixed `64`-byte lowercase SHA-256 hex slice `source_sha256_off..+64`)
  - `[28..32)` `summary_digest_off` (`u32`, rel to `str_pool_off`; fixed `64`-byte lowercase SHA-256 hex slice `summary_digest_off..+64`)
  - `[32..36)` `section_start_idx` (`u32`, ordinal into `sections_off`), `[36..40)` `section_count` (`u32`)
  - `[40..44)` `flags` (`u32`: bit 0 `HAS_FALLBACK`, bit 1 `NEEDS_CLASS_HIR`, bit 2 `NEEDS_DECL_HIR`), `[44..48)` `reserved` (`u32 = 0`)
- **Section Records (`section_count * 16` bytes):** `[0..4)` `kind_tag: u32`, `[4..8)` `flags: u32`, `[8..12)` `body_off: u32` (rel to `str_pool_off`), `[12..16)` `body_len: u32`.
- **Trailer:** 64-byte lowercase SHA-256 hex over `[0 .. payload_end)`. Total file size must equal `payload_end + 64`.

### 1.4 `.spab` (`SPLARTF1`) Direct-View, `REV-02` Coordination & `ParseSessionRegistryV1`
- `flat_pool_packed_v1.spl` already writes pointer-free 64-byte-aligned `.spab` files (`0x0000` digests, `0x0001..0x04C0` typed pool sections, `0x0501/0x0502` sorted string pool, `0x0601..0x0603` child indices).
- **Coordination with Lane 4 (`REV-02` / `canonical_cache_codec_v1.spl`) & `immutable_views_async_init_revisions_2026-11-13.md`:**
  1. **Pack-level `.spab` slab (`SPAB_PACK_V1`):** Bundle multiple modules' `.spab` blobs into a per-Carbon-pack slab (`<= 16` mappings total) opened via `PersistentMappedFileViewV1`, using the same non-pointer offset discipline as `REV-02` `FileAstV1` (`src/compiler/00.common/cache_contract/canonical_cache_codec_v1.spl`) and `phase_cell_*_v1` write-once completion gates (`node_lifecycle_contracts.spl`).
  2. **Lazy / On-Demand Pool Cursor + Task Retirement:** Only the currently active parsed file (`ParseSessionRegistryV1.active_task_id`) populates the ~154 global flat pools; once `flat_ast_to_module` + `HirLowering` finishes a module, `parse_session_retire_task_v1` resets global pools and drops the module's AST immediately before HIR->MIR setup.

---

## 2. Startup Path, Hot Request Paths & Bootstrap Gating

### 2.1 Startup Path (`CompilerDriver.create` & `BuildRunner`)
```mermaid
sequenceDiagram
    participant CLI as "native_build_main / BuildRunner"
    participant CD as "CompilerDriver.create"
    participant PORT as "frozen_provider_mmap_live_port_v1"
    participant FS as "FrozenProviderStoreV1"

    CLI->>CD: "create(options)"
    CD->>CD: "Probe IrShmCapabilityV1 (map_ro + fork_shared_heap)"
    alt "map_ro supported and SIMPLE_IR_SHM != 0"
        CD->>FS: "frozen_provider_store_new_v1(max_bytes, max_entries, pid, cache_root)"
        CD->>PORT: "frozen_provider_mmap_attach_v1 for TLDRP1 + FPT2 slabs (<= 32 handles)"
        PORT-->>CD: "Validate header + SHA-256 trailer -> PinLease"
    else "Pre-Stage-2 seed or corrupt slab"
        CD-->>CLI: "Log capability=fallback; use buffered hir_cache / tldr_summary"
    end
```

1. **Cold/Warm Startup Target:** Attaching up to 16 pack slabs (`TLDRP1` + `FPT2` + `.spab` pack index) for a 260-module closure takes `<= 150 ms` warm (page-faults deferred until accessed; `O(1)` header + trailer digest check against sealed `.seal` metadata).
2. **Bootstrap Capability Gate (`IrShmCapabilityV1`):**
   - Check `SIMPLE_IR_SHM` env (default `"1"` once qualified; `"0"` forces legacy buffered mode).
   - Probe `frozen_provider_mmap_port_live_v1()` / `rt_file_view_map_ro_open_v1` once; if `mapping_unsupported` or unbacked extern (`handle == 0`), latch `_ir_shm_map_ro_available = false` for the process and fall back to existing `tldr_summary_ensure_v1` / `hir_unit_import_interface_load_v1`.

### 2.2 Hot Request Path 1 — Unit TLDR + Interface-HIR Resolution (`driver_unit_tldr_imports_v1.spl` & `50.mir`)
1. `unit_tldr_plan_with_sources_v1` queries the mapped `TLDRP1` slab (`tldr_pack_lookup_v1(view, module_id, source_sha256)`) instead of opening individual `.tldrs` files.
2. For non-picked imports whose `TLDRP1` entry validates (`HAS_FALLBACK == 0` and `source_sha256` matches), `driver_hir_pipeline_lowering.spl` resolves `HirModule` declarations, struct/class layouts, enums, traits, and constants directly from the mapped `FPT2` slab via `driver_frozen_provider_bind_importer_v1` into a lightweight `ImporterBindingOverlayV1` (queried by `50.mir/mir_frozen_provider_port_v1.spl` during `MirLowering`).
3. Only `picked` modules and explicit `fallback` modules are parsed or lowered into full `HirModule`s. Ordinary callers load **zero** provider function bodies (`inline_body_loads == 0`).

### 2.3 Hot Request Path 2 — POSIX `fork()` COW vs Windows Persistent Mapped Pool

```mermaid
flowchart TD
    A["Root / Coordinator Ready (Slabs Mapped RO)"] --> B{"Platform?"}
    B -->|"Linux POSIX (SIMPLE_MIR_FORK_WORKERS=N)"| C["lower_to_mir Setup Once in Root"]
    C --> D["Freeze Immortal Registry + Flush Stdout"]
    D --> E["rt_fork_shared_heap_v1() -> Child i/N"]
    E --> F["Child Lowers <= BATCH / <= CHILD_KB Modules"]
    F --> G["SIMPLE_BATCH_MIR_RECLAIM=1 (rt_rc_release) -> _exit"]
    B -->|"Windows Win32 (_WIN32)"| H["Coordinator Spawns N Persistent Workers (--persistent-shm)"]
    H --> I["Worker Maps Same FPT2 / TLDRP1 / .spab via CreateFileMappingW"]
    I --> J["Receive SDN Batch Task -> Lower + Emit .o -> BuildSession Sweep"]
    J -->|"Next Batch or Retire Generation"| I
```

- **POSIX `SIMPLE_MIR_FORK_WORKERS=N` Qualification:**
  - Unify with `driver_mir_shard_hir_residency_v1.spl`: mapped `FPT2` + `TLDRP1` slabs serve both `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` and `SIMPLE_MIR_FORK_WORKERS=N` pre-fork, while `SIMPLE_MIR_FORK_CHILD_KB` calibrates to `4194304` KiB (4 GiB) when IR SHM is active.
  - Verify `SIMPLE_BATCH_MIR_RECLAIM=1` runs inside each forked child after `compile_to_native` + `shard_publish_flushed_batch_v1` so `live_mir_modules == 0` before any `lto_bitcode_handoff_v1` admission.
- **Windows Persistent Mapped-Region Worker Pool (`driver_build/win_mapped_worker_pool_v1.spl`):**
  - Activated automatically on Windows when `SIMPLE_MIR_FORK_WORKERS=N` or `--threads=N` is requested (`rt_fork_shared_heap_v1` returns `-3`).
  - Coordinator publishes `FPT2` + `TLDRP1` + `.spab` slabs, spawns `N` persistent `native_build_worker` (`native_build_worker_entry.spl --persistent-shm`) processes, dispatches module batches over stdin/stdout SDN frames (`shm_worker_task_v1` / `shm_worker_result_v1`), and tracks `ProviderPinLeaseV1` per worker generation.
  - Between batches, each Windows worker executes `rt_session_heap_end` / `batch_mir_reclaim_module_v1` so private working set returns to the base slab mapping floor.

---

## 3. Cache, Invalidation & Failure / Corruption / FD-Leak Strategy

### 3.1 Cache Keys & Generation Invalidation
Every slab generation is keyed by:
`slab_key = sha256(pack_id + "\n" + variant_digest + "\n" + HIR_CODEC_VERSION + "\n" + FLAT_POOL_CODEC_VERSION + "\n" + sorted_member_source_sha256s)`.
- **Publication:** Write to `secure_temp_dir_raw`, fsync, verify readback SHA-256 trailer, and atomically publish via `file_publish_noreplace_raw` (never overwrite an existing mapped file in place—critical on both POSIX `SIGBUS` avoidance and Windows file-lock avoidance!).
- **Pin & Retire (`ProviderPinLeaseV1`):** Active workers hold `ProviderPinLeaseV1` (`pin_count > 0`). Eviction (`frozen_provider_evict_unpinned_v1`) only removes and calls `frozen_provider_mmap_detach_v1` where `pin_count == 0`, preventing premature `UnmapViewOfFile`/`CloseHandle` or file deletion while readers are live (`I5-P02-AC03`/`AC04`).
- **Body vs Signature Invalidation:** `frozen_provider_consumer_needs_rebuild_v1` checks `(kind, is_public, is_inline, signature_digest, abi_digest)` for ordinary callers and `body_digest` only when `binding.uses_inline_body == true`.

### 3.2 Fail-Closed Corruption, Truncation & FD-Leak Handling (`I5-P02` Aligned)
| Failure Mode | Detection | Fail-Closed Action |
|---|---|---|
| **Truncated or oversized slab** | `view.size < header_bytes + 64` or `view.size > FILE_VIEW_MAP_MAX_BYTES` or section `off + len > view.size` | `frozen_provider_mmap_detach_v1` closes immediately; `FPT2`/`TLDRP1` return `Err("truncated-or-out-of-bounds")` (`FPT1` preserves `"truncated-header"` / `"fpt1-too-small"`); fall back to full parse/HIR. |
| **Corrupt magic / layout / UTF-8 / SHA-256** | Header magic `!= FPT2`/`TLDRP1`, invalid UTF-8 span, or trailer SHA-256 mismatch (`I5-P02-AC02`) | Detach mapping immediately; quarantine/ignore corrupt slab; never emit `.o` from unverified bytes. |
| **Symlink / path traversal** | `rt_file_view_open_beneath_no_follow_v1` (`O_NOFOLLOW` / `FV_FILE_OPEN_REPARSE_POINT`) returns `-2` or `-3` | Refuse open (`path_outside_snapshot` / `symlink_or_non_regular`); zero fd leak. |
| **Handle table exhaustion (`256` / `1024`)** | `rt_file_view_map_ro_open_v1` returns `-1` | Close unpinned LRU views (`pin_count == 0`), retry once; if still full, fall back to buffered read cleanly. |
| **Worker crash mid-build** | Supervisor detects non-zero exit or `PR_SET_PDEATHSIG` | Supervisor reclaims dead worker's `ProviderPinLeaseV1` (`process_instance_id`), unmaps retired generations, and seals claims fail-closed. |
| **Descriptor leak prevention** | `read_only_file_view_map_ro_open_v1` closes underlying `descriptor` immediately after `mmap`/`CreateFileMappingW` (`read_only_file_view.spl:300`) | Zero open file descriptors held per mapped slab on POSIX; on Windows, `UnmapViewOfFile` + `CloseHandle(mapping)` called deterministically in `read_only_file_view_map_ro_close_v1` on every error/retire path. |

---

## 4. SDN Schemas (Reusing & Extending PR #15374 `peer-qualification-v2`)

### 4.1 Policy Config (`config/build/ir_shm_policy.sdn`)
```sdn
schema: "simple.ir-shm-policy/v1"

ir_shm_policy:
  enabled: true
  map_capacity_limit: 1024
  max_slab_bytes: 268435456
  pack_consolidation: true
  allow_bootstrap_fallback: true
  posix_fork_workers_default: 0
  posix_fork_child_kb_default: 4194304
  win32_persistent_pool_default: true
  batch_mir_reclaim: true
  require_trailer_sha256: true
```

### 4.2 Slab Manifest (`<cache_root>/ir_shm/pack_manifest.sdn`)
```sdn
schema: "simple.ir-shm-manifest/v1"
ir_shm_manifest:
  generation: 18
  snapshot_digest: "a1b2c3d4...64hex"
  slab_root_dir: "<cache_root>/ir_shm"
  fpt2_pack_paths: ["slabs/a1b2.fpt2"]
  tldr_pack_paths: ["slabs/c3d4.tldrp1"]
  spab_pack_paths: ["slabs/e5f6.spabpack"]
```

### 4.3 Extended `peer-qualification-v2` Receipt (`memory_qualification_receipt_v1.spl`)
Extend `CarbonMemoryQualSampleV1` and `carbon_memory_qual_to_peer_v2_sdn_v1` (`src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl:36-240`) additively with `mapped_cache_kib`, `mapped_private_dirty_kib`, `warm_attach_ms`, `decl_lookup_p95_us`, and `leaked_map_handles` (preserving `null` + `unavailable_reason` when `/proc/<pid>/smaps` is absent):
```sdn
peer_qualification_v2:
  schema: "peer-qualification-v2"
  workload_id: "test_runner_260_closure"
  release_sha: "614996471ee"
  activation_mode: "default-ready"
  stage3_default_ready: true
  overall_verdict: "pass"
  p50_delta_bps: -182
  p95_delta_bps: -150
  warm_lib_build_ms: 340
  closure_peak_mib: 5420
  closure_peak_unavailable_reason: ""
  worker_pss_reduction_pct: 74
  worker_pss_unavailable_reason: ""
  mapped_cache_kib: 49152
  mapped_private_dirty_kib: 148
  warm_attach_ms: 42
  decl_lookup_p95_us: 11
  leaked_map_handles: 0
  post_batch_live_mir: 0
  leaked_pins: 0
  payload_writes_on_hit: 0
  steady_state_block_growth_bytes: 0
```

---

## 5. Quantitative Targets & Verification Mechanism

| Metric | Baseline (Measured) | Target (`carbon_cross_process_ir_cache_sharing`) | Verification Mechanism |
|---|---|---|---|
| **Stage-3 260-mod cgroup peak RSS** | `9,922.7 MiB` | **`<= 6144 MiB`** | `systemd-run --user --scope -p MemoryAccounting=yes` `memory.peak` + `carbon_memory_qualification_gate.shs` |
| **8-worker IR cache `sum_pss` reduction** | Replica `~3,200 MiB` (`1,608 MiB` @ 4w) | **`>= 70%` reduction** | `/proc/<pid>/smaps_rollup` `Pss` summed across 8 live compiler workers (`check_carbon_memory_improvement.shs`) |
| **Mapped IR `Private_Dirty` & `mapped_cache`** | `0 KiB` `mapped_cache` (all `[heap]`) | **`Private_Dirty <= 1024 KiB`**, **`mapped_cache > 0 KiB`** | `/proc/<pid>/smaps` VMA filter for `.fpt2`/`.tldrp1`/`.spab` in `check_carbon_memory_improvement.shs` + `carbon_memory_qualification_gate.shs` |
| **Warm slab attach time (260 mod)** | N/A (per-file parse/decode `~197 s` cold / `~43 s` warm HIR) | **`<= 150 ms`** | Monotonic timestamp around `CompilerDriver` slab attach |
| **Hot decl/summary lookup p95** | Heap dict lookup after full decode | **`< 50 µs` p95** | Native microbench on 260-mod `FPT2` + `TLDRP1` slabs |
| **Handle/FD leaks** | N/A | **`0` leaks** across 100 open/close cycles | `/proc/self/fd` count + `read_only_file_view_map_ro_close_v1` stress spec |
| **Windows parity** | `rt_fork_shared_heap_v1` returns `-3` | Persistent pool maps identical `FPT2`/`TLDRP1` (`PAGE_READONLY`) | Windows worker pool integration spec + `GetProcessMemoryInfo` |
