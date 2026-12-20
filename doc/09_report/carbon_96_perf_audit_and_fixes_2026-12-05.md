# Carbon DOD 96-Item Performance, Memory & Storage Audit and Fixes (`release/1.0.0`)

**Date:** 2026-12-05 (KST)
**Target Branch:** `release/1.0.0` (base `9279068b525`, PR branch `work/perf-carbon-90-matrix-20261205`)
**Host:** `thor` (`aarch64` Linux, 14 cores, 122 GiB RAM)
**Plan Reference:** [native_interp_jit_loader_performance_optimization_2026-12-05.md](../03_plan/compiler/perf/native_interp_jit_loader_performance_optimization_2026-12-05.md)
**Task Ledger:** [release_1_0_0_perf_carbon.md](../03_plan/agent_tasks/release_1_0_0_perf_carbon.md)
**SPipe Spec & Manual:** [carbon_96_perf_regression_spec.spl](../../test/05_perf/carbon_96_perf_regression_spec.spl) / [carbon_96_perf_regression_spec.md](../06_spec/05_perf/carbon_96_perf_regression_spec.md)

---

## 1. Executive Summary

This wave saved and expanded the consolidated Native/Interpreter/JIT/Loader performance plan with **66 code-verified Carbon DOD weak points** (`RT-01..09`, `LIB-01..09`, `INT-01..06`, `LDR-01..04`, `CMP-01..07`) and a **96-item 4-axis comparison matrix** (`CMP-INT-01..24`, `CMP-CMP-01..24`, `CMP-LDR-01..24`, `CMP-LIB-01..24`), then implemented body-only, semantics-preserving performance, memory, and storage fixes across **38 owned source files** in C runtime, Rust runtime twin, pure-Simple stdlib, interpreter/ExecIR, SMF loader, and compiler MIR opt & cache layers.

All Carbon library pack ABIs (`config/build/carbon_lib_packs.sdn`), checked semantics, GC/nogc family boundaries, and public APIs remain untouched (`RELINK_ONLY`).

---

## 2. Changes by Axis

### Axis 1 — Interpreter, Tiered JIT & ExecIR
| File | Weak Point Fixed |
|---|---|
| `src/compiler/10.frontend/core/interpreter/eval.spl` | O(1) `index_of("::")` in `eval_cast_expr`; O(1) early exit + LIFO monotonic `break` in `eval_run_scope_defers`; bounded `val_array_read_lease` + `val_free` in `eval_for_expr`. |
| `src/compiler/10.frontend/core/interpreter/eval_stmts.spl` | Bounded `val_array_read_lease` + `val_free` in `eval_stmt_for` and `eval_stmt_static_for`. |
| `src/compiler/10.frontend/core/interpreter/_EvalOps/access_literal_assign_eval.spl` | Skip enum/static lookup when `expr_owner_int(base_eid) >= 0`. |
| `src/compiler/95.interp/execution/tiered_jit_manager.spl` | Eliminated 4 redundant `.has()` double-probes in `record_call` without changing class field layout. |
| `src/compiler/95.interp/execir.spl` | Hoisted `execir_depth_cap()` and pre-sized `[0; ...]` arena arrays in `ExecIrArenaCtx.create`. |
| `src/compiler/95.interp/interpreter/pattern.spl` | Single-push `marked_unreachable` flag + memoized `pattern_to_text`. |

### Axis 2 — Native Runtime (C + Rust Twin), Compiler MIR Opt & Driver Cache
| File | Weak Point Fixed |
|---|---|
| `src/runtime/runtime_native.c` | Lock-free `_Atomic` acquire/release 0/1-byte `rt_string_new` cache; `.rodata` view fallback in `rt_string_builder_push` (fixes silent drop bug); O(1) count + bulk `memcpy` in `rt_slice` & single-prefix UTF-8 slice; O(n log n) stable bottom-up merge sort (`rt_merge_sort_tagged_ints`, `rt_merge_sort_f64`, `rt_merge_sort_i64`); O(1) `calloc` zero reuse in `rt_i64_array_alloc`; inline `rt_core_array_ptr_hot` push growth with OOM-safe `realloc`; direct-fill `rt_range`, `rt_array_concat`, `rt_dict_keys`/`values`/`entries`; bounded power-of-2 `rt_dict_new(cap_hint)`, cached `e->hash` direct placement in `rt_core_dict_resize`, single-probe `rt_dict_get_i64_raw`, unboxed IEEE-754 `[f64]` array key hashing. |
| `src/compiler_rust/runtime/src/value/{string_builder,dict,collections}.rs` | Twin parity: `Vec<u8>` string builder buffer + magic zeroing on `finish`/`free`; single-probe `rt_dict_get_i64_raw`; single-lookup `rt_interp_cstr` & `rt_string_concat`; single-prefix UTF-8 `rt_slice`. |
| `src/compiler/60.mir_opt/mir_opt/{dce,collection_opt_core,string_builder_opt}.spl` | Fixed `visited.has(block_id.id)` key type bug in DCE; single-pass `alloc_ids` + `elidable` memoization in `elide_dead_append_only_capacity_arrays`; iterate all safe accumulators in `try_transform_loop`. |
| `src/compiler/80.driver/cache/{package_module_index,persistent_code_cache,shared_generation_store}.spl` | Byte-indexed `frame_read_v1`, `parts.join("")` `list_encode_v1`, O(P + E) CSR Kahn `schedule_packages_v1`, `Dict` visited set in `invalidate_v1`; byte-indexed `pcc_words_decode` & comma counting in `pcc_load`; raised `shared_generation_active_pins_v1` lease cap `128 -> 1024`. |

### Axis 3 — SMF Loader & Startup
| File | Weak Point Fixed |
|---|---|
| `src/compiler/99.loader/loader/smf_cache.spl` | O(N) `byte_at` in `smf_semantic_text_hash`; single-pass O(F) `SmfCache.clear`. |
| `src/compiler/99.loader/loader/module_loader.spl` | Single-pass O(G + S) `dead_addrs` rebuild in `moduleloader_try_unload_v1`. |
| `src/compiler/99.loader/loader/smf_reloc_partition.spl` | O(R + F) CSR-like bucket materialization. |
| `src/compiler/99.loader/smf_mmap_native.spl` | Memoized `_CACHED_MAP_ANON_FLAG`. |

### Axis 4 — Stdlib / Libs Carbon DOD
| File | Weak Point Fixed |
|---|---|
| `src/lib/nogc_sync_mut/io/buffer.spl`, `src/lib/nogc_async_mut/io/buffer.spl` | O(N) `_bytes_to_text`, in-place `self.buf.push` + `clear()`, O(N) `read_exact`/`read_line`, hoisted `byte_len()`. |
| `src/lib/common/json/{serializer,value}.spl` | Single flat `out: [text]` serialization; O(K) `Dict` key index in `json_value_object_from`; single-pass byte-span `json_value_escape_string`. |
| `src/lib/common/text_advanced.spl` | 1D rolling-row O(min(N,M))-space `levenshtein_distance` (with ASCII byte fast path); single-pass `escape_json`; `index_of`+`slice` `cut` & `split_n`. |
| `src/lib/common/math/statistics.spl` | O(N log N) single-copy in-place quicksort `_sorted_asc_internal`; O(N) `Dict<f64, i64>` `mode_single`. |
| `src/lib/common/algorithm_utils.spl` | Hoisted `.len()`, pre-sized `_copy_i64_array`, O(N) `remove_duplicates`, O(N log N) stable merge sort `sorted<T>`, in-place `sort_desc<T>`, short-circuit `break` in `find_sublist`, removed COW array clones. |
| `src/lib/common/crypto/{sha256,types}.spl`, `src/lib/common/text_bytes.spl` | Streaming O(1)-tail `sha256_bytes` + hoisted 64-word schedule; O(N) `crypto_bytes_to_text`; pre-sized `_text_to_bytes_pure`. |
| `src/lib/nogc_sync_mut/src/collections/hashmap.spl` | Power-of-2 `with_capacity`, pre-sized blank arrays, cached hash `(s >> 2)` reuse in `_rebuild`. |
| `src/lib/common/regex_engine/char_utils.spl` | O(1) `byte_at(0)` replacing 98-branch string ladder. |
| `src/lib/common/encoding/{utf8,toml,ini}.spl`, `src/lib/common/sdn/encode.spl`, `src/lib/common/base_encoding/base64.spl` | Inline UTF-8 decode/encode & O(1) backward tail scan; flat `parts.join("")` + O(N) INI section bucketing; `byte_at` SDN checks; pre-sized Base64 encode with peeled tail. |

---

## 3. Measured Results (ARM64 Linux `thor`, Honest Producer Separation)

Full paired tables (C core runtime before/after, C/Rust/Go/Java 21/Python 3 peer comparisons with verified checksums, and Pure-Simple interpreter before/after) are recorded in **§16** of [native_interp_jit_loader_performance_optimization_2026-12-05.md](../03_plan/compiler/perf/native_interp_jit_loader_performance_optimization_2026-12-05.md#L446-L510).

Highlights:
- **C Runtime (`gcc -O3`):** `rt_array_sort_i64_10k_rev` **568.9×** (`125.727 → 0.221 ms`, beats C `qsort` `0.270 ms`); `rt_array_sort_f64_10k_rev` **217.8×** (`38.557 → 0.177 ms`, beats C `qsort` `0.242 ms`, 0 float boxes); `rt_i64_array_alloc(1M)` **86.6×**; `rt_dict_f64_array_keys_2k` **9.76×** (0 float boxes); `rt_slice(500K)` **7.49×**; `rt_range(1M)` **7.45×**; `rt_dict_keys+values` **4.10×**; `rt_string_new_1b_2M` **2.66×**; `rt_dict_get_200k` **2.14×**.
- **ARM64 Peers (`SimpleRT` vs peers, matched checksums):** `array_push_sum_1m` (`13.567 ms`) beats Go (`15.872 ms`) and is **16.5×** faster than Python 3 (`223.311 ms`); `dict_get_200k` (`10.006 ms`) beats Go (`10.326 ms`) and Java 21 warm (`13.150 ms`); `Simple_selfhost` startup median (`14.27 ms`) is **2.1×** faster than Python 3 (`30.37 ms`) and **4.9×** faster than Java 21 (`69.89 ms`).
- **Pure-Simple Interpreter (`bin/local/simple`):** `find_sublist` **15.56×**, `statistics` **12.56×**, `algorithm_utils` **8.43×**, `json_value_obj` **7.46×**, `utf8_4k` **7.24×**, `regex_char_utils` **3.98×**, `text_cut_escape` **2.05×**, `base64_4k` **2.04×**, `levenshtein` **1.41×** (with O(N·M)→O(min(N,M)) space), `hashmap` **1.30×**, `tiered_jit_record` **1.12×**.

---

## 4. Verification Receipts

- **C Runtime Selfchecks:** 8/8 PASS (`rt_carbon_perf_parity_selfcheck` + `rt_dict_float_key_exactness_selfcheck`, `rt_dict_tuple_key_hash_selfcheck`, `rt_dict_tombstone_churn_growth_selfcheck`, `rt_f64_array_semantics_selfcheck`, `rt_array_packed_reverse_index_enumerate_selfcheck`, `rt_array_hardening_selfcheck`, `rt_dict_registry_selfcheck`).
- **Rust Runtime Twin Tests:** 49/49 PASS (`cargo test -p simple-runtime --lib -- string_builder interp_cstr_tests dict`).
- **SPipe Regression Spec & Manual:** `test/05_perf/carbon_96_perf_regression_spec.spl` 10/10 PASS; `doc/06_spec/05_perf/carbon_96_perf_regression_spec.md` generated with 0 stubs and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
- **Unit Test Regression Check:** 100% pass across touched stdlib/compiler unit specs; 0 regressions vs unmodified `origin/release/1.0.0`.
- **Carbon Pack & Repo Audits:** Verified via `build-carbon-libs.shs --check-versions`, `direct-env-runtime-guard.shs`, `compiler-sync-io-audit.shs`, `check-primitive-api-added.shs`, and `check-text-len-unit-mix.shs`.
