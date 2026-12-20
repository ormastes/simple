# Wave 3 Track D2 — SMF Loader Lifecycle Benchmarks & Hot-Path Fixes

**Date:** 2026-12-06  
**Host:** `thor` (Linux 6.8.12-1021-tegra, `aarch64` ARM64, OpenJDK 21.0.13.1, Python 3.12, GCC)  
**Plan Reference:** `doc/03_plan/compiler/perf/native_interp_jit_loader_performance_optimization_2026-12-05.md` (§2.3, §14.3 `LDR-01..04`, §15.3 `CMP-LDR-01..24`)  
**Regression Spec:** `test/05_perf/loader/smf_loader_lifecycle_perf_spec.spl`  
**Carbon ABI Gate:** `scripts/build/build-carbon-libs.shs --check-versions` -> `version_bump_required: 0` (`PASS — 16 pack(s) verified`)

---

## 1. Summary & Producer Separation

In accordance with §1 and §2.3 of the performance plan, producer identities are kept strictly separate:

1. **Pure-Simple Self-Hosted Compiler (`bin/simple`, `simple-bootstrap 1.0.0-rc.1`):**
   - Tested `bin/simple compile bench.spl --format=smf`: runs the pure-Simple frontend/HIR/MIR pipeline cleanly (`~1.22–1.35 s` cold), then fails at AOT codegen on `thor` because `llc`/`clang` are not installed on this host and the retained binary was built with `SIMPLE_KERNEL_K1_POLICY=unselected` (Cranelift not linked). Recorded honestly as unavailable for `.smf` emission on `thor` until LLVM (`llc`) or a Cranelift-linked `bin/simple` is present.
2. **Rust Bootstrap Seed SMF Loader (`bin/local/simple`, `v1.0.0-rc.1` @ `f900ca27a82`):**
   - Compiles `test/05_perf/cross_language_suite/workloads/smf_mmap_vs_java8_jre/bench.spl` to an **8,614-byte** `.smf` binary and executes it directly with identical checksum (`loader_ok=1821473658`) to Java 21, Python 3.12, and C (`gcc -O3`).
3. **Pure-Simple Loader Source (`src/compiler/99.loader/**`):**
   - Paired BEFORE (unmodified `origin/release/1.0.0`) vs AFTER (Wave 3 Track D2 worktree) measurements of the pure-Simple loader functions under `bin/local/simple` interpreter mode with identical outputs/checksums.

---

## 2. Cold/Warm Process Comparison on ARM64 `thor` (`CMP-LDR-01`, `CMP-LDR-22`)

Workload: 100,000-step Park–Miller LCG (`s = (s * 48271) % 2147483647`), checksum `loader_ok=1821473658`.  
Methodology: 2 warmup processes + 15 measured fresh processes; peak RSS measured via `os.wait4` (`ru_maxrss`, median of 3 fresh runs). Java 21 C2 warm kernel measured in-process after 200 warmup iterations (15 samples).

| Runtime / Boundary | Median Wall | p95 Wall | Peak RSS (KiB) | Artifact Size | Ratio vs Java 21 Cold | Checksum |
|---|---:|---:|---:|---:|---:|---|
| C (`gcc -O3`, fresh process) | 2.42 ms | 2.75 ms | 9,272 | 70,320 B (ELF) | 0.028× (35.7× faster) | `loader_ok=1821473658` |
| **Simple Seed SMF (cold process)** | **16.13 ms** | **18.18 ms** | **21,504** | **8,614 B (`.smf`)** | **0.187× (5.36× faster)** | `loader_ok=1821473658` |
| Python 3.12 (cold process) | 49.04 ms | 51.33 ms | 9,800 | 93 B (`.py`) | 0.568× (1.76× faster) | `loader_ok=1821473658` |
| Java 21 `-Xint` (cold process) | 81.50 ms | 83.57 ms | 51,592 | 954 B (`.class`) | 0.943× | `loader_ok=1821473658` |
| Java 21 default (cold process) | 86.40 ms | 91.19 ms | 54,384 | 954 B (`.class`) | 1.00× | `loader_ok=1821473658` |
| Java 21 C2 warm kernel (in-process, 200 warmups) | 0.367 ms | 0.377 ms | — | 954 B (`.class`) | separate boundary | `loader_ok=1821473658` |

Key observations:
- Simple Seed SMF cold execution (`16.13 ms`, `21.5 MiB` RSS) meets the §12 final target (`<= 0.33×` Java cold) at **0.187×** Java 21 cold wall time (**5.36× faster**) and **2.53× lower peak RSS** (`21,504` vs `54,384 KiB`), and is **3.04× faster** than Python 3.12.
- The December 3 baseline (§2.3: `17.26 ms` seed SMF vs `88.57 ms` Java 21) is reproduced cleanly on `thor`.

---

## 3. Pure-Simple Loader Hot-Path Fixes & Paired Before/After Measurements

All edits are strictly body-only and ABI-preserving within `src/compiler/99.loader/**` (excluding `segment_mapper.spl` and `smf_group_batch_load.spl` to stay disjoint from Wave 2):

| File | Matrix IDs | Root Cause Fixed |
|---|---|---|
| `src/compiler/99.loader/smf_mmap_native.spl` | `CMP-LDR-05`, `LDR-02` | `native_free_exec_memory` rebuilt the entire `EXEC_MEMORY_ALLOCS` dict on every free (`O(M²)`). Replaced with `O(1)` 0-size tombstone updates, maintained `_EXEC_MEMORY_LIVE_COUNT` / `_EXEC_MEMORY_LIVE_TOTAL` (`O(1)` count/total queries), `O(1)` clear when empty, and amortized 4:1 compaction (`O(M)` total). |
| `src/compiler/99.loader/loader/smf_reloc_partition.spl` | `CMP-LDR-08`, `LDR-03` | Unsorted `code_symbols` fell back to an `O(R × F)` nested linear scan. Added `_smf_sort_disjoint_code_symbols_v1` (bottom-up iterative merge sort + pairwise disjointness and non-empty-name check) to run `O(F log F + R log F)` binary search on unsorted disjoint tables while preserving exact linear-scan fallback semantics for overlapping/unnamed symbols. |
| `src/compiler/99.loader/loader/smf_cache.spl` | `CMP-LDR-11` | `MappedSmf.open` previously performed a duplicate `stat` (`mmap_file(..., 0)`), decoded the SMF header twice (`parse_header_minimal` + `smf_header_from_bytes`), and issued per-section `mmap_read_bytes(..., 64)` + 4 slice allocations per section. Now passes known `file_size`, parses the header once (with explicit `SmfHeader` annotation clearing a HIR lowering error), scans the section table in one bounded FFI read with offset-indexed `_bytes_to_u32_at` / `mapped_section_named_at`, uses `_bytes_to_u32_at` in `read_section`, and defers `driver_api_compile_single` imports to function-local scope inside `validated_smf_load`. |
| `src/compiler/99.loader/loader/smf_mmap_native.spl` | `CMP-LDR-12` | `str_from_utf8_lossy` performed a per-byte Simple NUL scan and per-scalar `char_from_code` string concatenation even for valid UTF-8, and `native_mmap_read_string` copied mapped bytes one-by-one. Added native `utf8_bytes_valid` + `bytes_to_text` + `not converted.contains("\0")` fast path (with exact `byte_len()` check and legacy NUL / lossy `?` fallback) and zero-copy NUL-free fast path in `native_mmap_read_string`. |
| `src/compiler/99.loader/loader/object_mapper.spl` | `CMP-LDR-06` (twin) | `SharedExecMapper.unmap_owner` and `SharedExecMapper.clear` called `unmap_symbol` in a loop (`O(N × S)` / `O(N²)` dict rebuilds). Replaced with single-pass `O(N)` batch unmap and single dict rebuild while preserving retained records and partial-GOT-failure safety. |
| `src/compiler/99.loader/loader/resource_lifecycle.spl` | `CMP-LDR-04` (twin) | `lifecycle_unload_module` rebuilt `self.registry.jit_origin` inside the `for jit_sym in owned.jit_symbols:` loop (`O(J × G)`). Batched dead JIT keys into a single `O(J + G)` pass (and `O(1)` reset when `jit_count <= 0`). |
| `src/compiler/99.loader/loader/module_loader.spl` | `CMP-LDR-04`, `CMP-LDR-24` | Guarded `semantic_exports` / `semantic_dependencies` rebuilds in `moduleloader_try_unload_v1` with `.has(path)`, and released `native_group_data_sections` / `segment_gots` in a single `O(M)` pass inside `moduleloader_try_destroy_v1`. |

### Paired Pure-Simple Measurements (ARM64 `thor`, `bin/local/simple`, identical checksums)

| Benchmark Workload | Matrix ID | Before (ms) | After (ms) | Speedup | Verification |
|---|---|---:|---:|---:|---|
| `str_from_utf8_lossy` (16 KiB valid ASCII/UTF-8) | `CMP-LDR-12` | 849.11 | **0.21** | **4,102×** | `len=16384`, `prefix=ABCDEF` |
| `lifecycle_unload_module` (150 JIT symbols) | `CMP-LDR-04` | 48.92 | **5.99** | **8.17×** | `rem=0` |
| `smf_partition_code_relocations_v1` unsorted (2K relocs / 100 fns) | `CMP-LDR-08` | 1,620.74 | **226.80** | **7.15×** | 100 buckets, parity with sorted (`219.99 ms`) |
| `native_free_exec_memory` (256 × 4 KiB slabs) | `CMP-LDR-05` | 163.07 | **42.23** | **3.86×** | `live=0`, `bytes=0` |
| `MappedSmf.open` + `close` (50× on 16-section v1.3 SMF) | `CMP-LDR-11` | 121.98 | **87.66** | **1.39×** | 1 fewer `stat`, 1 fewer header decode, 15 fewer FFI reads/open |
| `SharedExecMapper.unmap_owner` (32 of 128 syms) | `CMP-LDR-06` | 235.42 | **202.69** | **1.16×** | `rm=32` (remaining cost is `exec_mapping_free` safety drain) |
| `SharedExecMapper.clear` (96 remaining syms) | `CMP-LDR-06` | 622.59 | **582.00** | **1.07×** | `end=0` (remaining cost is `exec_mapping_free` safety drain) |
| `SmfCache.get` warm hits (500×) | `CMP-LDR-03`/`11` | 16.38 | **15.92** | **1.03×** | `31.8 µs`/warm hit, 0 syscalls |

---

## 4. Known Pre-Existing Defect Observed (Not Regressed)

- **Flat-namespace `CacheStats` collision in seed file-mode AST merger:** `src/compiler/99.loader/loader/smf_cache.spl:222` (`struct CacheStats { total_files, total_memory, cache_hits, cache_misses }`) and `src/compiler/70.backend/linker/obj_taker.spl:512` (`struct CacheStats { template_count, instance_count, metadata_count }`) share the same unqualified struct name. When `bin/local/simple test --mode=interpreter` flattens a spec that imports `smf_cache` (which transitively imports `smf_reader -> obj_taker`), `obj_taker.CacheStats` shadows `smf_cache.CacheStats` (`class CacheStats has no field named total_files`), affecting pre-existing specs (`smf_cache_offset_spec.spl`, `smf_cache_manager_cardinality_spec.spl`, `smf_cache_release_failure_spec.spl`). Renaming either struct would break public Carbon pack ABI (`version_bump_required`), so it is recorded here rather than altering public types; `SmfCache.new()` / `SmfCache.get()` / `SmfCache.clear()` / `SmfCacheManager` execute cleanly in direct interpreter runs (`bin/local/simple -c`).

---

## 5. Verification Results

- `SIMPLE_LIB=/home/yoon/dev/simple-perf-w3-d-20261206/src /home/yoon/dev/simple/bin/local/simple test test/05_perf/loader/smf_loader_lifecycle_perf_spec.spl --mode=interpreter`: **8/8 PASS** (0 failures)
- Existing loader unit specs (7 files, 43 examples): **43/43 PASS**
  - `test/01_unit/compiler/loader/smf_reloc_partition_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/loader/smf_reloc_lookup_order_spec.spl`: 9/9 PASS
  - `test/01_unit/compiler/loader/smf_mmap_native_byte_text_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/loader/smf_mmap_native_facade_spec.spl`: 3/3 PASS
  - `test/01_unit/compiler/loader/object_mapper_spec.spl`: 6/6 PASS
  - `test/01_unit/compiler/loader/resource_lifecycle_spec.spl`: 16/16 PASS
  - `test/01_unit/compiler/loader/exec_memory_bulk_write_spec.spl`: 4/4 PASS
- `sh scripts/build/build-carbon-libs.shs --check-versions`: **`version_bump_required: 0`**, **`rebuild_and_relink: 0`**, `PASS — 16 pack(s) verified`.
- Guardrails verified: zero edits to `segment_mapper.spl` or `smf_group_batch_load.spl`, zero edits to `/home/yoon/dev/simple`, zero `nil` added outside `unsafe`, zero `text.len()` mixed with `byte_at`/`slice`, no `git commit` or `git push`.
