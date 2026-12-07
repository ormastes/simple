# Wave 6 Lane W6-D Profile: Dominated Checked-Byte BCE (`TODO 759`) & `EmbeddedHttpServer` Per-Connection Scratch Reuse — 2026-12-07

**Lane:** `W6-D` (`work/perf-w6d-bce-http-arena-20261207`)  
**Base Commit:** `b6f4a4dfe078` (`origin/release/1.0.0`)  
**Host Hardware:** Linux `aarch64` (`spark-f0ce`, 20 CPU cores)  
**Qualification Specs:**
- [dense_and_strict_arithmetic_spec.spl](../../../test/05_perf/qualification/dense_and_strict_arithmetic_spec.spl) ([generated manual](../../06_spec/05_perf/qualification/dense_and_strict_arithmetic_spec.md))
- [http_keepalive_vector_spec.spl](../../../test/05_perf/qualification/http_keepalive_vector_spec.spl) ([generated manual](../../06_spec/05_perf/qualification/http_keepalive_vector_spec.md))

---

## 1. Executive Summary

Wave 6 Lane `W6-D` closes two orthogonal hot-path bottlenecks in the pure-Simple MIR optimizer/LLVM backend and `EmbeddedHttpServer`:

1. **MIR Dominated Checked-Byte BCE (`TODO 759` / `A03` Sieve):**
   - Extended [bounds_check_elim.spl](../../../src/compiler/60.mir_opt/mir_opt/bounds_check_elim.spl) to track canonical `rt_array_len` proofs (`_bce_is_canonical_array_len_name`, `_bce_checked_byte_proof_key`), propagate post-check proofs across clean dominating CFG edges (`_bce_block_collect_post_canon_proofs`, `_bce_path_between_blocks_clean`), version counted byte-array loops with a preheader `rt_array_len` guard + checked fallback loop on guard failure (`_bce_make_canon_len_call_inst`, `_bce_with_locals_and_blocks`), and rewrite dominated `rt_bytes_u8_at` calls to `rt_typed_bytes_u8_unchecked` (`_bce_make_unchecked_byte_read_inst`).
   - Preserved `rt_bytes_u8_set` and exact error-order semantics (`bounds_check` traps `exit 1` before `rt_bytes_u8_set` `F64_PACKED` type trap `exit 70`), while failing closed on non-canonical lengths (`rt_string_len`), intervening pushes/callbacks, index reassignments, and standalone unguarded `rt_bytes_u8_at` calls.
   - Added `@rt_bytes_u8_set` (`i8`) and `@rt_typed_bytes_u8_unchecked` (`i64`, `nounwind willreturn memory(read)`) declarations and type registrations in [asm_constraints_helpers.spl](../../../src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl).
2. **`EmbeddedHttpServer` Per-Connection Scratch Reuse & Zero-Growth KA Memory (`VmHWM`):**
   - Identified and eliminated the primary causes of the W5-C keep-alive `VmHWM` explosion (`141.8 MiB` idle -> `482.7 MiB` under `2K` KA requests) and JIT demotion in [embedded.spl](../../../src/lib/nogc_async_mut/http_server/embedded.spl), [connection.spl](../../../src/lib/nogc_async_mut/http_server/connection.spl), and [response.spl](../../../src/lib/nogc_async_mut/http_server/response.spl):
     - Replaced O(N^2) per-request `std.common.base_encoding.bytes_to_text` byte-by-byte concatenation with `rt_bytes_to_text` (`_embedded_bytes_to_text`).
     - Replaced `spl_thread_sleep` (which caused `[engine-demotion] reason=hybrid-interp-splice` on `EmbeddedHttpServer.start()`) with `std.io_runtime.thread_sleep`.
     - Replaced per-poll `connections.keys()` allocations with an in-place swap-pop `active_fds` list, cached `default_html_headers` / `default_plain_headers`, and pooled `Connection` objects via bounded `conn_pool` + `Connection.reset_for_reuse(...)`.
     - Replaced per-header `.lower()` / `.split(",")` and `add_keepalive_headers` array clones with zero-allocation ASCII case-insensitive comparisons (`_header_name_eq_lower`, `_conn_ascii_eq_ci`), fast `"HTTP/1.1 200 OK\r\n"` / `"Content-Length: 0\r\n"` status paths, reusable per-connection `parts_scratch`, and cached `cached_ka_timeout_s` / `cached_ka_header_line`.
   - Live loopback `4T 2K` keep-alive throughput rose from **`10,927.8 req/s`** paired baseline (**`12,498.1 req/s`** W5-C report) to **`48,835.5 req/s`** (**`4.47x`** vs paired, **`3.91x`** vs W5-C), with **`+0 kB` `VmHWM` growth** (`166,640 kB` idle -> `166,640 kB` under load, vs `412,760 kB` paired / `482,724 kB` W5-C).

---

## 2. Part 1 — MIR Checked-Byte BCE (`TODO 759`) & LLVM Backend

### 2.1 Implemented Optimization & Fail-Closed Guarantees

| Case / Transform | Before | After (`W6-D`) | Semantics / Safety Proof |
|---|---|---|---|
| Same-block dominated `bounds_check(idx, rt_array_len(arr))` -> `rt_bytes_u8_at(arr, idx)` | Kept `rt_bytes_u8_at` | Rewritten to `rt_typed_bytes_u8_unchecked` (`1` call) | Receiver is non-address-taken; length proven via canonical `rt_array_len` |
| Cross-block dominated `bounds_check` (`entry` -> `body`) | Kept `rt_bytes_u8_at` | Rewritten to `rt_typed_bytes_u8_unchecked` (`1` call) | Dominator + CFG path verified free of length mutations and `idx`/`arr` redefs |
| Canonical byte loop (`idx < rt_array_len(arr)`) | Eliminated `bounds_check`, kept `rt_bytes_u8_at` | Eliminated `bounds_check` (`0`) and rewrote `rt_bytes_u8_at` -> `rt_typed_bytes_u8_unchecked` (`1`) | Loop header `Lt` + monotone `+1` non-negative `idx` proves `0 <= idx < arr.len()` |
| Versioned byte loop (`idx < limit` external bound) | Kept `bounds_check` and `rt_bytes_u8_at` | Preheader `limit <= rt_array_len(arr)` branches to fast clone (`0` `bounds_check`, `1` unchecked read) or original checked fallback loop (`1` `bounds_check`, `1` dominated unchecked read) | Fallback loop preserves `bounds_check` (`exit 1`) before `rt_bytes_u8_set` (`exit 70`) |
| `non-canonical-len` (`rt_string_len`), `intervening-push`, `intervening-callback`, `index-mutated`, `standalone-unguarded` | Kept `rt_bytes_u8_at` | Kept `rt_bytes_u8_at` (`0` unchecked reads) | Fails closed on non-canonical len, effects, redefs, or unguarded lenient reads |
| `rt_bytes_u8_set` (same/cross/loop) | Kept `rt_bytes_u8_set` | Kept `rt_bytes_u8_set` | Preserves `F64_PACKED` type-trap `exit 70` on in-bounds store after `bounds_check` |

### 2.2 LLVM Native End-to-End Verification (`native-build --backend=llvm --entry-closure --release`)

Compiled a single-file LLVM `--release` probe exercising the `matched_sieve_u8` kernel (`[1u8; limit + 1]`, `flags[p]`, `flags[m] = 0u8`, `flags[i].to_i64()`) and `[f64]` error-order controls (note: `expr_dispatch.spl:6424-6427` lowers `[u8]` indexing directly to `rt_bytes_u8_at` -> LLVM `@simple.dense.u8_at` inline helper so `[u8]` OOB lenient-zero behavior stays separate from explicit MIR `bounds_check` loops):

| Probe Control | Observed Result | Latency / RSS |
|---|---|---|
| `sieve_u8` (`limit=1,000,000`) | `sieve_u8=78498,999983,838267066` (`rc=0`) | `17.66 ms` (`17,660,966 ns`) |
| `sieve_u8` (`limit=10,000,000`) | `sieve_u8=664579,9999991,790830398` (`rc=0`) | `180.21 ms` (`180,214,655 ns`) |
| `[f64]` OOB `xs[5] = 3.0` (`err_oob`) | `PANIC: bounds_check intrinsic index=5 len=2`, `exit 1` | — |
| `[f64]` in-bounds byte store `as_u8[0] = 0u8` (`err_type`) | `Runtime error: f64 array store: only a float can be stored into a packed [f64] array...`, `exit 70` | — |

---

## 3. Part 2 — `EmbeddedHttpServer` Per-Connection Scratch Reuse & KA Throughput

Measured live on loopback (`127.0.0.1`, `GET /health` -> `HTTP/1.1 200 OK`, body `ok`) using a multi-threaded C load driver, `/proc/<pid>/status` (`VmHWM`), and `/proc/<pid>/smaps_rollup` (`Rss`, `Pss`, `Private_Dirty`):

| Cohort / Mode | Keep-Alive Throughput | Latency p50 / p95 / p99 (ms) | `VmHWM` (kB) | `Rss` / `Pss` / `Private_Dirty` (kB) |
|---|---:|---:|---:|---:|
| **W5-C Report Baseline (`df3c02f05a6`, Idle)** | — | — | `141,784` | `141,784` / — / `140,136` |
| **W5-C Report Baseline (1T, 2K KA)** | `8,440.2 req/s` | `0.077 / 0.178 / 1.199` | `482,724` | `482,724` / — / `481,076` |
| **W5-C Report Baseline (4T, 2K KA)** | `12,498.1 req/s` | `0.307 / 0.372 / 0.799` | `482,724` | `482,724` / — / `481,076` |
| **Before (Paired Host Baseline, Idle)** | — | — | `163,272` | `144,128` (`VmRSS`) |
| **Before (Paired, 1T, 2K KA)** | `8,170.7 req/s` | `0.090 / 0.187 / 0.317` | `274,280` | — |
| **Before (Paired, 4T, 2K KA)** | `10,927.8 req/s` | `0.355 / 0.436 / 0.899` | `412,760` | — / — / `395,580` |
| **After (`W6-D`, Idle)** | — | — | `166,640` | — |
| **After (`W6-D`, 1T, 2K KA)** | **`30,750.3 req/s`** (**`3.76x`** paired / **`3.64x`** W5-C) | **`0.025 / 0.032 / 0.132`** | **`166,640`** (`+0 kB`) | — |
| **After (`W6-D`, 4T, 2K KA)** | **`48,835.5 req/s`** (**`4.47x`** paired / **`3.91x`** W5-C) | **`0.075 / 0.121 / 0.221`** | **`166,640`** (`+0 kB`) | `152,304` / `139,003` / `135,324` |
| **After (`W6-D`, 4T, 10K KA Extended)** | `32,896.9 req/s` | `0.086 / 0.184 / 0.327` | `171,644` | — |
| **After (`W6-D`, 4T, 1K Cold Conn)** | `11,098.9 req/s` | — | `173,968` | — |

---

## 4. Verification Summary

| Check | Command / Mode | Result | Notes |
|---|---|---|---|
| `bounds_check_elim_spec.spl` | `simple test` (interpreter) | **14/14 PASS** | `0` failed, `0` skipped |
| `loop_invariant_motion_spec.spl` | `simple test` (interpreter) | **19/19 PASS** | `0` failed, `0` skipped |
| `llvm_bounds_guard_spec.spl` | `simple test` (interpreter) | **2/2 PASS** | `0` failed, `0` skipped |
| `dense_and_strict_arithmetic_spec.spl` | `simple test` (interpreter) | **6/6 PASS** | `0` failed, `0` skipped |
| `dense_and_strict_arithmetic_spec.spl` | `native-build --backend=llvm --entry-closure` | **BLOCKED** (pre-existing compiler host contract) | Fails at parse/front-end (`error: semantic: nil is forbidden by the non-optional return contract of 'decl_span_at'`) under `/home/yoon/dev/simple/bin/local/simple`; `--backend cranelift` unqualified without `--runtime-bundle core-c-bootstrap`. Verified single-file LLVM `--release` AOT via `sieve_u8` + error-order probe (`PASS`). |
| `http_serve_loop_live_socket_spec.spl` | `simple test` (interpreter) | **1/1 PASS** | `0` failed, `0` skipped |
| `binary_body_spec.spl` | `simple test` (interpreter) | **21/21 PASS** | `0` failed, `0` skipped |
| `http_keepalive_vector_spec.spl` | `simple test` (interpreter) | **4/4 PASS** (`0` stubs) | Includes scratch reuse & `reset_for_reuse` pool isolation + live reconnect tests |
| `spipe-docgen` (`--no-index`) | `simple spipe-docgen` | **2/2 PASS** (`0` stubs) | `find doc/06_spec -name '*_spec.spl' | wc -l == 0`; `INDEX.md` diff reverted |
| `build-carbon-libs.shs --check-versions` | `--base HEAD` (`b6f4a4dfe078` -> working) | **PASS** (`16` packs, `0` bumps) | `simple_nogc_async_mut`, `compiler_mir`, `compiler_codegen` are `REBUILD_LIB` (`body-changed-relink-consumers`). Note: `--base origin/release/1.0.0` diffs against advanced remote head `64e95e0118f`/`be347c0682c` (`182` unrelated files); `0` file overlap with `b6f4a4dfe078..origin/release/1.0.0`. |
| `direct-env-runtime-guard.shs` | `--working` & `--staged` | **PASS** | `STATUS: PASS direct-env-runtime-guard` |
