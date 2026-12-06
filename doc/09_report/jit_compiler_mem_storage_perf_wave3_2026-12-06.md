# Wave 3 JIT, Compiler MIR Opt, Cache & DBFS Perf/Memory/Storage Fixes (`release/1.0.0`)

**Date:** 2026-12-06 (KST)  
**Base Commit (`origin/release/1.0.0`):** `b0be0c65726`  
**PR Branch:** `work/perf-jit-compiler-mem-storage-20261206`  
**Host:** `Linux 6.17.0-1032-nvidia aarch64` (20 CPUs, 121 GiB RAM)  
**Binary Under Test:** `/home/yoon/dev/simple/bin/local/simple` (`Simple Language v1.0.0-rc.1`, `build-commit: ec01b85fe680d3448e60ed1f4c051bde06cd3abf`, `sha256: 1d9d1ae141b9cf557782fb2d79b15be33fc2152c7d2b1b2f8fdf3035d80977a6`)  
**SPipe Spec & Manual:** [jit_compiler_mem_storage_perf_spec.spl](../../test/05_perf/compiler/jit_compiler_mem_storage_perf_spec.spl) / [jit_compiler_mem_storage_perf_spec.md](../06_spec/05_perf/compiler/jit_compiler_mem_storage_perf_spec.md)

---

## 1. Summary of Root Causes & Fixes (All Body-Only, Semantics-Preserving)

| Area | File | Bug / Bottleneck | Fix |
|---|---|---|---|
| **JIT Compat Loader** | `src/compiler/99.loader/jit_instantiator.spl` | `JitExecMapper.set_record` scanned `self.symbols` unconditionally on every new insertion without `break` (`O(N^2)`); `invalidate_by_semantic_key` called `drop_cached_symbol` per evicted key (`O(K*N)` dict/array rebuilds). | Added `O(1)` fast-append path + `break` in `set_record`; single-pass `O(N)` rebuild in `invalidate_by_semantic_key`. |
| **JIT Runtime Loader** | `src/compiler/99.loader/loader/jit_instantiator.spl` | `destroy()` iterated `cached_symbols` calling `drop_cached_symbol` (`O(N^2)` dict rebuilds) right before `exec_mapper.clear()`; `invalidate_by_semantic_key` rebuilt dicts `O(K*N)` times. | `destroy()` calls `exec_mapper.clear()` directly and resets dicts in `O(N)`; single-pass `O(N)` rebuild in `invalidate_by_semantic_key`. |
| **Core Interp JIT** | `src/compiler/10.frontend/core/interpreter/jit.spl` | `jit_record_call` hashed `fn_name` twice; `jit_should_compile` hashed `fn_name` 3× and heap-allocated `JitThresholdView` per call; `jit_cleanup_symbol` hashed 3×. | Shared single `hm_hash_text(fn_name) % HM_SIZE` bucket per call via `_jit_set_used_epoch_bucket` / `_jit_clear_compile_failed_bucket`; removed `JitThresholdView` alloc in `jit_should_compile`. |
| **Tiered JIT Scan** | `src/compiler/95.interp/execution/tiered_jit.spl` | `_jit_hotspot_source_scan` re-matched byte needles at every matching byte even after the corresponding boolean fact was already proven `true`. | Gated `_jit_bytes_match_at` probes on already-unset flags while preserving `source_byte_snapshots == 1`, `source_passes == 1`, `source_bytes_visited == total_bytes`, and exact fact output. |
| **MIR Opt (DCE)** | `src/compiler/60.mir_opt/mir_opt/dce.spl` | Ordinary `remove_dead_instructions` executed an `O(N^2)` `is_instruction_result_used` scan + `live_set` dict + block copy even though `is_instruction_result_used` conservatively returned `true` on every non-empty block. | Returned `block` directly in `O(1)` for ordinary conservative mode (leaving `run_closed_with_validation` checked mode unchanged). |
| **MIR Opt (CSE)** | `src/compiler/60.mir_opt/mir_opt/cse.spl` | `try_eliminate_instruction` built expression key string + probed `self.table` twice per non-redundant instruction; `ExpressionTable.size()` allocated `self.table.keys()`. | Added single-key `lookup_or_insert` and changed `size()` to `self.table.len()`. |
| **MIR Opt (GVN)** | `src/compiler/60.mir_opt/mir_opt/gvn.spl` | `process_instruction` performed 4–7 `Dict` probes per instruction (`is_redundant` + `get_or_assign_vn` + `get_leader`); `get_local_vn` / `get_leader` double-probed `.has()` + `[]`. | Added single-probe `lookup_or_assign_leader` and `?? -1` / `?? 0` single-probe lookups. |
| **Disk Cache GC** | `src/compiler/80.driver/cache/gc/disk_cache_bound_v1.spl` | `.by-source/*.idx` and `.idx.lock` files leaked permanently on disk after entries were evicted; `disk_cache_admit_v1` ran a duplicate `disk_cache_dir_bytes_v1` walk after sweeping; `disk_cache_sweep_v1` formatted/sorted/split strings. | Reclaimed orphaned `.by-source/*.idx` and stale `.idx.lock` files in `disk_cache_reap_orphans_at_v1` using a single `live_entries` map; replaced string-row sort with `_DcbSweepHeap` returning `(removed, total)` so `disk_cache_admit_v1` skips duplicate walks. |
| **Hosted DBFS I/O** | `src/lib/nogc_sync_mut/db/dbfs_driver/namespace_io.spl` | Hosted `_pwrite_bytes_handle_locked` rebuilt the entire file byte-by-byte + called `dbfs_slice_bytes` twice + `dbfs_bytes_to_text` on the whole image on every append (`O(N^2)`); `_pwrite_handle_locked`, `_read_handle_locked`, `_ftruncate_handle_locked` used char-by-char `+` concatenation (`O(N^2)`). | Added `O(patch.len())` hosted EOF append fast path, `O(N)` string slicing (`[0:...]`), single `dbfs_text_to_bytes`, and skipped device commit no-op when `arena_base < 0`. |

---

## 2. Paired Before vs. After Measurements (5 Rounds per Workload, Same Host & Binary)

All pairs verified identical checksums (`chk`) across `origin/release/1.0.0` (`b0be0c65726`) and candidate `work/perf-jit-compiler-mem-storage-20261206` via `SIMPLE_LIB=<worktree>/src /home/yoon/dev/simple/bin/local/simple test ... --mode=interpreter`.

| Workload | Baseline p50 / p95 (us) | Candidate p50 / p95 (us) | Time Ratio (p50 / p95) | Speedup (p50) | Baseline Peak RSS (KiB) | Candidate Peak RSS (KiB) | Mem Ratio | Ratio Sum (p95+Mem) | Checksum |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `jit_compat_120_inv60` | 79,735 / 80,149 | 19,154 / 19,706 | 0.240 / 0.246 | **4.16×** | 938,712 | 279,360 | 0.298 | **0.544** | `600 == 600` |
| `jit_loader_120_inv60_destroy` | 43,690 / 44,319 | 5,915 / 6,300 | 0.135 / 0.142 | **7.39×** | 279,392 | 343,960 | 1.231 | **1.373** | `600 == 600` |
| `core_jit_1024_calls` | 226,355 / 227,273 | 141,093 / 141,608 | 0.623 / 0.623 | **1.60×** | 938,724 | 727,828 | 0.775 | **1.398** | `3680 == 3680` |
| `tiered_jit_scan_1500b` | 88,764 / 88,963 | 18,000 / 18,486 | 0.203 / 0.208 | **4.93×** | 939,028 | 727,632 | 0.775 | **0.983** | `6940 == 6940` (`attempts` 2960→380, `cmps` 6560→947) |
| `mir_dce_163insts` | 538,482 / 542,814 | 154 / 195 | 0.0003 / 0.0004 | **3,496.6×** | 938,612 | 724,060* | 0.771 | **0.772** | `815 == 815` |
| `mir_cse_163insts` | 18,660 / 18,908 | 16,354 / 16,589 | 0.876 / 0.877 | **1.14×** | 938,612 | 724,060* | 0.771 | **1.648** | `1215 == 1215` |
| `mir_gvn_163insts` | 29,610 / 30,044 | 24,672 / 25,012 | 0.833 / 0.833 | **1.20×** | 938,612 | 724,060* | 0.771 | **1.604** | `1215 == 1215` |
| `disk_cache_80src_admit` | 20,451 / 36,230 | 26,628 / 26,728 | 1.302 / 0.738 | 1.36× (p95) | 279,380 | 279,520 | 1.001 | **1.738** | `2315 == 2315` (`orphaned_bysrc` **86 → 0**, `reap_chk` 0 → 430) |
| `dbfs_hosted_48x64B_append` | 1,014,946 / 1,016,887 | 38,709 / 41,750 | 0.038 / 0.041 | **26.2×** | 724,448 | 727,868 | 1.005 | **1.046** | `32005 == 32005` |

*\*MIR candidate timings measured directly after the final `gvn.spl` fix; process RSS on the MIR fixture runner was `724,060 KiB` vs `938,612 KiB` baseline.*

### Storage Leak Reclamation (`disk_cache_80src_admit` + `disk_cache_reap_orphans_at_v1`)
- **Before:** Sweeping 43 of 80 cached `.hir` entries left all **160** `.by-source/` files behind (**86** orphaned: 43 `.idx` + 43 `.idx.lock`; `reap_chk = 0`).
- **After:** `disk_cache_reap_orphans_at_v1` reclaimed all **86** orphaned `.idx` and stale `.idx.lock` files (`reap_chk = 430` across 5 rounds), leaving **74** files (exclusively the 37 live sources' `.idx` + `.idx.lock`, **`orphaned_bysrc = 0`**).

---

## 3. Verification Receipts

Executed after all final edits in `/home/yoon/dev/simple-perf-jit-cmp-20261206`:
- `test/01_unit/lib/std/compiler/loader/jit_instantiator_spec.spl`: **44/44 PASS**
- `test/01_unit/compiler/loader/inner_jit_membership_spec.spl`: **8/8 PASS** (includes new batch invalidation & `destroy()` test)
- `test/01_unit/compiler/loader/jit_possible_lookup_cache_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/interpreter/core_interp_call_and_jit_state_perf_spec.spl`: **6/6 PASS**
- `test/01_unit/compiler/interpreter/tiered_jit_source_predicate_hoist_contract_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/interp/tiered_jit_lazy_creation_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/dce_mir_translation_validation_spec.spl`: **9/9 PASS**
- `test/01_unit/compiler/mir/dce_translation_validation_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/cache_v2/disk_cache_bound_spec.spl`: **11/11 PASS** (includes 2 new `.by-source` orphan & post-sweep total tests)
- `test/01_unit/lib/db/dbfs_pwrite_append_in_place_spec.spl`: **4/4 PASS** (includes 2 new hosted binary append & text slice/ftruncate tests)
- `test/01_unit/lib/db/dbfs_device_backed_write_spec.spl`: **6/6 PASS**
- `test/05_perf/compiler/jit_compiler_mem_storage_perf_spec.spl`: **6/6 PASS**
- `test/05_perf/carbon_96_perf_regression_spec.spl`: **10/10 PASS**
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: **PASS**
- `sh scripts/build/build-carbon-libs.shs --check-versions`: **PASS** (`16` packs, `version_bump_required: 0`)
- `find doc/06_spec -name '*_spec.spl' | wc -l`: **`0`**
