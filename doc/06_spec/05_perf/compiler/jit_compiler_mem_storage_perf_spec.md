# Wave 3 JIT, Compiler MIR Opt, Cache & DBFS Performance/Memory/Storage Specification

- **Source Spec:** [jit_compiler_mem_storage_perf_spec.spl](../../../../test/05_perf/compiler/jit_compiler_mem_storage_perf_spec.spl)
- **Feature IDs:** `#PERF-JIT-CMP-MEM-STORAGE-W3`
- **Target Branch:** `release/1.0.0`
- **Evidence Report:** [jit_compiler_mem_storage_perf_wave3_2026-12-06.md](../../../09_report/jit_compiler_mem_storage_perf_wave3_2026-12-06.md)

---

## Operator Workflow

1. Run the focused SPipe specification under the pure-Simple interpreter runner:
   ```sh
   bin/simple test test/05_perf/compiler/jit_compiler_mem_storage_perf_spec.spl --mode=interpreter
   ```
2. Confirm all 6 scenarios execute with zero skipped/stub assertions and pass.
3. Cross-check paired before/after timings, RSS, and storage reclamation counts in [jit_compiler_mem_storage_perf_wave3_2026-12-06.md](../../../09_report/jit_compiler_mem_storage_perf_wave3_2026-12-06.md).

---

## Scenarios Covered

### 1. Single-pass JIT symbol registration and semantic-key invalidation
- **Step 1:** Register 64 cached symbols and update `W3Sym_0` in place via `JitExecMapper.set_record`.
- **Expected:** `exec_mapper.symbols.len()` remains `64` and `lookup("W3Sym_0")` returns the updated address `9999`.
- **Step 2:** Call `invalidate_by_semantic_key("k_evict")`.
- **Expected:** All 32 matching symbols are evicted in one O(N) rebuild pass; `cached_count == 32` and `W3Sym_32` stays cached.

### 2. Core interpreter JIT single-hash call tracking and cleanup
- **Step 1:** Initialize `compiler.core.interpreter.jit` with threshold `4` and record calls for `hot_kernel`.
- **Expected:** `jit_should_compile("hot_kernel")` stays `false` for calls 1..3 and becomes `true` at call 4 without heap-allocating `JitThresholdView`.
- **Step 2:** Register native return `77`, mark compiled, execute checked, and clean up.
- **Expected:** `jit_try_execute_checked` returns `(true, 77)` and `jit_cleanup_symbol` resets compiled state in one bucket computation.

### 3. Tiered-JIT single-pass source scan invariant and probe gating
- **Step 1:** Run `_jit_hotspot_backend_plugin_fact_build` on an 8-function ~1.5 KB hot-loop fixture.
- **Expected:** `source_byte_snapshots == 1`, `source_passes == 1`, `source_bytes_visited == src.bytes().len()`, `needle_byte_comparisons < src.bytes().len()`, and facts (`loop_preheader`, `predication_candidate`, `bounded_scan_terminates`) are preserved identically.

### 4. MIR DCE, CSE, and GVN single-probe / conservative-mode preservation
- **Step 1:** Run `DeadCodeElimination`, `CommonSubexprElimination`, and `GlobalValueNumbering` on a fixture with duplicate `Add`, duplicate `Neg`, and a dead constant chain.
- **Expected:** Conservative `DCE` preserves all instructions in O(1); `CSE` eliminates 2 redundant expressions using single-key `lookup_or_insert`; `GVN` eliminates 2 redundant expressions via single-probe `lookup_or_assign_leader`.

### 5. Flat disk-cache `.by-source` orphan index/lock reclamation and single-walk admission
- **Step 1:** Record 20 source tags in a flat cache directory with `storage_max_bytes = 100`.
- **Expected:** `disk_cache_admit_v1` sweeps 13 entries in one `_DcbSweepHeap` pass and reports `total == 90` (`70` bytes on disk + `20` admitted) without a duplicate directory walk.
- **Step 2:** Run `disk_cache_reap_orphans_at_v1` past the stale lock age.
- **Expected:** All 13 orphaned `.by-source/*.idx` files and 13 stale `.idx.lock` files (`26` total) are deleted while live tags remain intact.

### 6. Hosted DBFS multi-chunk binary append and text slice parity
- **Step 1:** Append 48 × 64-byte binary chunks (`3072` bytes) via `pwrite_bytes_handle`.
- **Expected:** Byte-exact readback of all `3072` bytes via `pread_bytes_handle`.
- **Step 2:** Append/overwrite text via `pwrite_handle` and truncate via `ftruncate_handle`.
- **Expected:** `read_handle` and `pread_handle` match `"alpha-beta-gamma"` and `"alpha-beta"`.
