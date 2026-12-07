# Carbon Plan & Review – Web Server & DB Server 3-Tier Execution (Bare CPU / SIMD / GPU Offload) & Opponent Qualification

**Date:** 2026-12-07 (KST)  
**Lane ID:** `PERF-Q5E-SERVER-3TIER`  
**Base Branch:** `release/1.0.0` (`e448b2cd341`)  
**Related Plan:** [simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md](../../compiler/perf/simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md)  
**Carbon Architecture v1:** [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md)  
**Live Opponents Report:** [web_db_server_3tier_opponents_2026-12-07.md](../../../09_report/perf/web_db_server_3tier_opponents_2026-12-07.md)  
**SPipe Qualification Spec:** [server_db_3tier_gpu_simd_spec.spl](../../../../test/05_perf/qualification/server_db_3tier_gpu_simd_spec.spl)

---

## 1. Already-Done Optimization Audit (Zero Duplication Ledger)

Before designing or modifying code, all existing SIMD, vector-provider, GPU, and server/DB paths on `release/1.0.0` (`e448b2cd341`) were audited to preserve existing work with zero duplication:

| Subsystem | Existing Landed Implementation (Preserved) | Audited Behavior & Remaining Gap Targeted in Lane 9 |
|---|---|---|
| **Web HTTP Vector Parser** | [vector_parser.spl](../../../../src/lib/nogc_sync_mut/http_server/vector_parser.spl), [tcp_read_span.spl](../../../../src/lib/nogc_sync_mut/io/tcp_read_span.spl), [vector_lane.spl](../../../../src/app/simple_web_server/vector_lane.spl) | Admitted `SimpleVectorKernelsV1` (`FIND_BYTE` + `FIND_CRLF`), retained chunk span, split-CRLF carry. **Gap fixed:** `_http_vector_append_range` grew `[u8]` via unreserved byte-by-byte pushes, `_http_vector_parse_request` copied `\r\n` into `line: [u8]` then decoded + re-sliced `\r\n` on every header line, and unconditional `.trim()` reallocated headers without OWS. |
| **ARM64 / Multi-ISA Vector Kernels** | [http_neon.c](../../../../src/runtime/providers/vector/http_neon.c), [bitmap_neon.c](../../../../src/runtime/providers/vector/bitmap_neon.c), [build-vector-provider.shs](../../../../scripts/bootstrap/build-vector-provider.shs) | ARM64 NEON 16-byte `vceqq_u8` + `vandq_u8` + `vmaxvq_u8` CRLF scan (`15.0×` scalar at 1 MiB) and 128-bit `uint32x4_t` bitmap `AND`/`OR`. Preserved verbatim. |
| **CUDA DB Filter Executor** | [cuda_db_filter_u32.spl](../../../../src/lib/gc_async_mut/processing/cuda_db_filter_u32.spl), [cuda_db_filter_lane_perf_spec.spl](../../../../test/05_perf/database/cuda_db_filter_lane_perf_spec.spl) | Resident PTX scan + 3-level hierarchical prefix/scatter (`StrictRows`), device buffer reuse (`device_input`, `device_output`, `strict_scratch`). **Gap fixed:** `ProcessingDbCudaResult` lacked `ir_prepare_us`, `input_stage_us`, `upload_us`, `kernel_us`, `readback_us`, `oracle_us`, `device_time_us`, `total_us`, `backend_handle`, and `receipt`; warm calls also re-allocated `host`/`params`/`args` buffers and ran 3 passes over `mask` on readback. |
| **HTTP & DB Compare Harnesses** | [harness.spl](../../../../test/05_perf/web_server_nginx_compare/harness.spl), [db_crud_compare_driver.spl](../../../../test/05_perf/bench/db_crud_compare_driver.spl), [durable_wal_fsync.spl](../../../../test/05_perf/bench/durable_wal_fsync.spl) | Preserved intact (Lane 5 / existing harnesses). Lane 9 adds zero duplicate parsers, zero duplicate drivers, and zero overlap with Lane 5 (`PERF-Q5D-HTTP-DB`). |

---

## 2. Three-Tier Execution Architecture & Explicit Batch Crossover Rules

Both **Web Server** and **DB Server** stratify compute across three hardware execution tiers, keeping canonical server/DB state parent-owned on CPU and admitting SIMD or GPU offload **only** past measured crossover thresholds:

```mermaid
flowchart LR
    REQ["Incoming Work (HTTP Batch / SQL Predicate)"] --> T1["Tier 1: Bare CPU (Scalar)"]
    REQ --> GATE1{"Payload >= SIMD Crossover?"}
    GATE1 -- "No (< 256 B / single-line)" --> T1
    GATE1 -- "Yes (>= 1 KiB contiguous or batch)" --> T2["Tier 2: SIMD Added (ARM64 NEON / AVX2 / AVX-512)"]
    T2 --> GATE2{"Batch >= GPU Crossover & GPU Admitted?"}
    GATE2 -- "No" --> T2
    GATE2 -- "Yes (H2D + Kernel + D2H < Tier 2)" --> T3["Tier 3: GPU Offload (CUDA GB10 / Vulkan)"]
```

### 2.1 Web Server 3-Tier Execution & Crossover Rules

| Tier | Mechanism | Measured Crossover Rule (NVIDIA GB10 ARM64 Host) | Where It Wins / Loses |
|---|---|---|---|
| **Tier 1: Bare CPU** | Scalar byte loop (`http_server/parser.spl`) & epoll/socket owner | **Default for single requests (`<= 1 KiB`)** where FFI / `TcpReadChunkSpanV1` setup exceeds scan time (`180.9 us/req` scalar vs `238.7 us/req` per-line FFI on 550 B loopback requests). | Zero provider load overhead, zero DSO pin; wins on small per-connection headers. |
| **Tier 2: SIMD Added** | `HttpVectorRequestParserV1` + `http_neon.c` (`vceqq_u8` 16B/step) | **Wins at `>= 1 KiB` header buffers up to `~2,000` batched requests (`~0.5 MiB`):** `31 us` p50 vs `133 us` scalar at 1K requests (`4.29×`); `73.2 us` vs `1,097.8 us` at 1 MiB (`15.0×`). | Beats **both** Tier 1 scalar and Tier 3 GPU at 1K requests (`31 us` NEON vs `53 us` CUDA) because CUDA D2H+launch floor (`~43 us`) exceeds NEON scan. |
| **Tier 3: GPU Offload** | Batch HTTP CRLF/header scan on CUDA (`cuda_scan_http_crlf`) | **Crossover at `~2K–4K` batched requests (`~0.5–1.0 MiB` contiguous ingress ring):** wins cleanly at **16K requests (`3.67 MiB`: `124 us` total vs `581 us` NEON, `4.69×`)** and **64K requests (`14.68 MiB`: `344 us` vs `1,987 us` NEON, `5.78×`)**. | **Never** dispatched on single-socket `recv`; requires coalesced multi-thousand-request batch buffers (`H2D + kernel + D2H` explicitly included). |

### 2.2 DB Server 3-Tier Execution & Crossover Rules

| Tier | Mechanism | Measured Crossover Rule (NVIDIA GB10 ARM64 Host) | Where It Wins / Loses |
|---|---|---|---|
| **Tier 1: Bare CPU** | `PureDatabase` MVCC/PK-flat + `processing_db_filter_u32_cpu_mask` | **Default for OLTP point lookups, small writes (`< 100K` rows), and durability (`BEGIN/COMMIT/fsync`).** | Zero H2D/D2H, `110 us` (`where_pk_100`), `203 us` (`insert_100`). |
| **Tier 2: SIMD Added** | ARM64 NEON `vcgeq_u32`/`vcleq_u32` filter & `bitmap_neon.c` (`AND`/`OR`) | **Wins on in-place native `u32*` arrays across `4K–262K` rows (`71 us` NEON vs `94 us` scalar at 262K rows, `1.32×`)**; blocked in Simple FFI wrapper on small `32K`-word bitmaps (`742 us` vs `255 us` JIT scalar) until zero-copy packed slice staging lands. | Best CPU-side columnar scan without CUDA context/VRAM commitment. |
| **Tier 3: GPU Offload** | `ProcessingDbCudaExecutor` (`processing_scan_u32` + prefix/scatter compaction) | **Native CUDA `nvcc` crossover at `>= 128K–262K` rows (`59 us` vs `71 us` NEON / `94 us` scalar at 262K; `735 us` vs `1,137 us` NEON / `1,515 us` scalar at 4.19M).** In Simple runtime, `StrictRows` beats CPU JIT at **selective predicates (`<= ~25%` selectivity)** (`2,001 us` vs `6,301 us` at 262K/1%, `32,165 us` vs `99,461 us` at 4.19M/1%), whereas `Hybrid` full-mask readback at 50% selectivity loses end-to-end (`9,038 us` vs `6,301 us`) due to `rt_write_u32s_to_raw` + `raw_read_u32s` + `rows.push` boxing overhead. | Selective predicates with `StrictRows` GPU compaction achieve **3.1×** end-to-end speedup even in Simple JIT! |

---

## 3. Four-Axis Scorecard & Qualification Gates (Perf × Memory × Storage × Startup)

All opponent claims follow Carbon `PERF-Q0` rules: paired 31-sample blocks on the same physical GB10 host (`aarch64`, 20 cores, NVIDIA GB10 `sm_121`), exact verified checksums (`mismatch_count == 0`), and explicit `unavailable` marking for uninstalled peers (never fabricated).

### 3.1 Web Server 4-Axis Scorecard vs Fast Opponents

| Workload / Server | Axis 1: Perf (Throughput / p50 / p95 / p99) | Axis 2: Memory (Idle / Load RSS / PSS / Priv / VRAM) | Axis 3: Storage (Binary / Runtime Closure) | Axis 4: Startup (First 200 OK) |
|---|---|---|---|---|
| **Simple Raw Native AOT (`--native`)** | `77,713.8 req/s` KA (`0.007/0.008/0.013 ms`); `40,532.9 req/s` cold (`0.023/0.032/0.042 ms`) | Idle `1,440 / 198 / 184 KiB`; Load HWM `17,900` (`5,624` cold) KiB; `0` VRAM | **`40,016–51,632 B`** standalone ELF | **`1.25–2.37 ms`** |
| **Simple Raw SMF Loader (`.smf`)** | **`90,603.4 req/s` KA** (`0.006/0.007/0.010 ms`); `14,549.6 req/s` cold (`0.027/0.038/1.893 ms`) | Idle `17,356 / 11,399 / 6,932 KiB`; Load HWM `17,928` (`priv 7,504`) KiB | `11,105 B` `.smf` (+ `54.6 MiB` shared host) | `42.69–44.79 ms` |
| **Simple Raw Cranelift JIT** | `26,452.3 req/s` KA (`0.023/0.030/0.061 ms`); `22,828.9 req/s` cold (`0.043/0.051/0.062 ms`) | Idle `23,788 / 15,051 / 7,864 KiB`; Load HWM `24,224` KiB | `1,023 B` `.spl` (+ `54.6 MiB` shared host) | `30.90–74.23 ms` |
| **Simple Raw Interpreter** | `4,447.8 req/s` cold (`0.081/1.080/3.128 ms`) | Idle `22,324 / 14,319 / 7,868 KiB`; Load HWM `22,332` KiB | `1,023 B` `.spl` (+ `54.6 MiB` shared host) | `51.99 ms` |
| **Simple Full `SimpleHttpServer` (JIT)** | `2,569.5 req/s` cold (`0.339/0.426/2.583 ms`) | Idle `147,968 / 136,306 / 131,148 KiB`; Load HWM `156,564` (`priv 131,664`) KiB | Full stdlib source closure | `1,107.59 ms` |
| **Node.js `v22.14.0` (`http`)** | `39,261.1 req/s` KA (`0.056/0.449/0.607 ms`); `31,584.1 req/s` cold (`0.113/0.189/0.303 ms`) | Idle `46,344 / 44,130 / 43,912 KiB`; Load HWM `61,004` (`priv 58,528`) KiB | `117,532,552 B` (`112.1 MiB`) binary | `36.58 ms` |
| **Java `1.8.0_502` (`jjs` + `HttpServer`)** | `14,328.0 req/s` cold (`0.240/0.479/0.836 ms`); `97.0 req/s` KA (40ms delayed-ACK) | Idle `83,232 / 80,610 / 80,384 KiB`; Load HWM `123,024` (`priv 120,164`) KiB | `103,953,780 B` (`99.1 MiB`) JRE tree | `358.03 ms` |
| **Python `3.12.3` (`ThreadingHTTPServer`)** | `3,367.1 req/s` cold (`1.097/1.937/3.953 ms`); `97.7 req/s` KA (split write) | Idle `18,132 / 13,963 / 13,604 KiB`; Load HWM `18,324` (`priv 13,760`) KiB | `7,845,048 B` bin + `26,555,708 B` stdlib | `24.33 ms` |
| **`nginx` / `wrk` / `hey` / `go` / `bun` / `deno` / `ruby`** | `unavailable` (probed `command -v`: absent on host) | `unavailable` | `unavailable` | `unavailable` |

### 3.2 Web Server Loader / Interpreter / JIT Comparison vs Dynamic/VM Web Servers

This comparison isolates the **execution engine boundary** (how source/bytecode/native images load, warm up, serve HTTP, and hold memory/storage) between Simple's four execution modes and live dynamic/VM server runtimes on ARM64:

1. **Startup (`first HTTP 200 OK`):**
   - Simple **Native AOT** (`1.25–2.37 ms`) is **15×–29× faster** than Node.js `v22.14.0` (`36.58 ms`), **10×–19× faster** than Python `3.12.3` (`24.33 ms`), and **151×–286× faster** than Java `1.8.0_502` (`358.03 ms`).
   - Simple **SMF Loader** (`42.69–44.79 ms` for `raw_accept_srv.smf`) starts near Node.js (`36.58 ms`) and **8.0× faster than Java 8** (`358.03 ms`), while full stdlib `SimpleHttpServer` in **JIT** (`1,107.59 ms`) pays stdlib module parse+compile on launch; **SMF compilation of full `SimpleHttpServer`** is currently blocked by `.data.rel.ro.subsection` ELF section parsing in the SMF extractor (documented target for `PERF-Q4-BUILD-LDR`).
2. **Steady-State Performance (`req/s` & `p50/p95/p99`):**
   - Under keep-alive load, Simple **SMF Loader** (`90,603.4 req/s`, `p99=0.010 ms`) and **Native AOT** (`77,713.8 req/s`, `p99=0.013 ms`) beat **Node.js `v22.14.0`** (`39,261.1 req/s`, `p99=0.607 ms`) by **1.98×–2.31×** throughput and **46×–60×** lower tail latency.
   - Simple **Cranelift JIT** (`26,452.3 req/s` KA, `22,828.9 req/s` cold) beats **Java 8 `HttpServer`** cold-conn (`14,328.0 req/s`) and **Python `3.12.3`** (`3,367.1 req/s`) by **1.59×** and **6.78×**.
   - Simple **Interpreter** (`4,447.8 req/s` raw cold-conn) still exceeds **Python `3.12.3`** (`3,367.1 req/s`) by **1.32×**.
3. **Memory (`RSS / Private KiB`):**
   - Simple **Native AOT** uses **`184 KiB`** idle private memory and **`4,376–16,644 KiB`** under load — **3.5×–13.4× less** than Node.js (`58,528 KiB` priv), **7.2×–27.5× less** than Java 8 (`120,164 KiB` priv), and even **0.32×–1.21×** of Python 3.12 (`13,760 KiB` priv).
   - Simple **SMF Loader** holds **`6,932–7,504 KiB`** private memory (**7.8× less than Node.js**, **16.0× less than Java 8**, **1.83× less than Python 3.12**).
4. **Storage (`Installed Runtime & App Closure`):**
   - Standalone Native AOT binary is **`40,016–51,632 B`**, SMF image is **`11,105 B`** (+ `54.6 MiB` shared Simple host runtime vs `117.5 MiB` Node binary, `104.0 MiB` Java 8 JRE, `34.4 MiB` Python 3.12 binary+stdlib).
5. **Exact Benchmark Contract for `unavailable` Peers (to populate on physical hosts with Ruby/Rails, Bun, Deno, Go, nginx):**
   - **Matched contract:** Loopback `127.0.0.1:<port>`, `GET /health` → `HTTP/1.1 200 OK`, `Content-Type: text/plain`, `Content-Length: 2`, body `ok`; `http_bench_driver` 4-thread keep-alive (`4,000` reqs) + 4-thread cold-conn (`1,000` reqs) + cold spawn-to-first-200 probe; `/proc/<pid>/smaps_rollup` idle & load RSS/PSS/Private; binary + runtime closure bytes.
   - **Host probe results (2026-12-07):** `ruby: unavailable`, `rails: unavailable`, `bun: unavailable`, `deno: unavailable`, `go: unavailable`, `nginx: unavailable`, `wrk: unavailable`, `hey: unavailable`.

### 3.3 DB Server 4-Axis Scorecard vs Opponents

| Workload / Engine | Axis 1: Perf (p50 / p95 / throughput) | Axis 2: Memory (RSS / VRAM) | Axis 3: Storage (DB / WAL / Binary) | Axis 4: Startup (First Row) |
|---|---|---|---|---|
| **Simple `PureDatabase` (Memory 100 ops, JIT)** | `insert=203 us` (driver) / `329 us` p50 (31-blk); `where_pk=110/330 us`; `update=554/1,029 us`; `delete=264/395 us`; `txn=193/283 us` | Process HWM `227,700 KiB` (Simple JIT host); `0` VRAM | In-memory (`0` disk) | `7,303 us` (`7.30 ms` warm `open→SELECT`); `838.3 ms` cold CLI |
| **Simple `PureDatabase` (Durable `open_deferred` + `checkpoint` + `fsync`, 100-row txn)** | `21,904 us` p50 / `69,245 us` p95 (`4,565 rows/s` durable) | `227,700 KiB` VmHWM | **`3,447 B`** DB file (atomic snapshot) | `7.30 ms` API open→row |
| **SQLite `3.45.1` (`:memory:` 100 ops)** | `insert=85/101 us`; `where_pk=223/246 us`; `update=139/161 us`; `delete=113/134 us`; `txn=171/197 us` | `12,428 KiB` RSS | `331,984 B` CLI + `1,526,192 B` `libsqlite3.so.0.8.6` | `40,997 us` (`41.0 ms` CLI cold) |
| **SQLite `3.45.1` (WAL + `synchronous=FULL` + `TRUNCATE`, 100-row txn)** | `11,630 us` p50 / `15,219 us` p95 (`8,598 rows/s` durable) | `12,428 KiB` RSS | `8,192 B` DB + `12,392 B` pre-ckpt WAL (`3.60×` write amp vs `PureDatabase` bytes) | `41.0 ms` CLI cold |
| **DB Filter `262,144` `u32` (C/NEON/CUDA `nvcc`)** | Scalar `94/99 us`; NEON `71/78 us`; GB10 CUDA **`59/62 us`** (`prep=1, H2D=26, kern=9, D2H=24`) | `161 us` alloc; `~2 MiB` device bufs | Native kernel only | `161 us` device alloc |
| **DB Filter `4,194,304` `u32` (C/NEON/CUDA `nvcc`)** | Scalar `1,515/1,564 us`; NEON `1,137/1,190 us`; GB10 CUDA **`735/745 us`** (`prep=1, H2D=304, kern=148, D2H=281`) | `1,351 us` alloc; `32 MiB` device bufs | Native kernel only | `1,351 us` device alloc |
| **Simple `ProcessingDbCudaExecutor` (`262K` & `4.19M` `u32`)** | `262K`: CPU `6,301 us`, CUDA `StrictRows` 1% **`2,001 us`** (`3.15×` win), `Hybrid` dev `2,589 us` / tot `9,038 us`; `4.19M`: CPU `99,461 us`, `StrictRows` 1% **`32,165 us`** (`3.09×` win), `Hybrid` dev `41,514 us` / tot `137,349 us` | Warm reused `device_input` / `device_output` / `host_scratch` | PTX embedded in module | `prepare` p50 **`7 us`** / p95 **`9 us`** warm |
| **`psql` / `duckdb`** | `unavailable` (probed `command -v`: absent on host) | `unavailable` | `unavailable` | `unavailable` |

---

## 4. Concrete Implementation & Optimization Action Items (Landed in Lane 9)

1. **`src/lib/nogc_sync_mut/http_server/vector_parser.spl`:**
   - Pre-sized `_http_vector_append_range` via `text_byte_buffer(Capacity(...))` and zero-copy full-span return when `dest.len() == 0 && start == 0 && count == src.len()`.
   - Added `_http_vector_read_line_payload_owned_v1` single-chunk fast path that strips `\r\n` / `\n` before allocating `[u8]` or decoding UTF-8, eliminates `raw_header.ends_with("\n")` and `.slice(0, byte_len - 2)`, and short-circuits the blank header terminator line with zero allocations.
   - Added `_http_vector_trim_ows` fast guard skipping `.trim()` allocations when boundary bytes are non-whitespace.
   - Pre-sized `_http_vector_read_body_owned_v1` buffer with `Capacity(value: count)`.
2. **`src/lib/gc_async_mut/processing/cuda_db_filter_u32.spl` & `test/05_perf/database/cuda_db_filter_lane_perf_spec.spl`:**
   - Added `ProcessingDbCudaReceipt` and complete `ProcessingDbCudaResult` timing fields (`backend_handle`, `ir_prepare_us`, `input_stage_us`, `upload_us`, `kernel_us`, `readback_us`, `oracle_us`, `device_time_us`, `total_us`, `receipt`) with default initializers so zero existing callers break.
   - Cached `host_scratch` and `param_scratch`/`args_scratch` on `ProcessingDbCudaExecutor` (freed in `shutdown()`), cutting warm `ir_prepare_us` p95 from `253 us` down to **`9 us`** (`< 50 us` gate).
   - Fused `_read_scan_result` mask validation, `row_ids` decoding, and checksum into one pass, cutting 3 loops over `mask` down to 1.
   - Removed `@tag:in-development` from `cuda_db_filter_lane_perf_spec.spl` and verified both `device_time_us` (`2,589 us` vs `6,301 us` CPU, `0.41×`) and `StrictRows` 1% selective end-to-end (`2,001 us` vs `6,301 us` CPU, `0.32×`) pass with `mismatch_count == 0`.
3. **Carbon Verification Gates:**
   - `sh scripts/build/build-carbon-libs.shs --check-versions` (`PASS`)
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` (`PASS`)
   - `find doc/06_spec -name '*_spec.spl' | wc -l` (`0`)
   - SPipe spec [server_db_3tier_gpu_simd_spec.spl](../../../../test/05_perf/qualification/server_db_3tier_gpu_simd_spec.spl) + `spipe-docgen` manual (`0 stubs`).
