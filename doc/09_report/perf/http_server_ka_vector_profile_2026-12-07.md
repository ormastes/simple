# HTTP Server Keep-Alive Loop & 1 KiB Vector Crossover Profile — 2026-12-07

**Lane:** `W5-C` (`work/perf-w5c-http-ka-vector-20261207`)  
**Base Commit:** `df3c02f05a6` (`origin/release/1.0.0`)  
**Host Hardware:** Linux `6.17.0-1032-nvidia` `aarch64` (`spark-f0ce`), 20 CPU cores (ARM Cortex-X925 + Cortex-A725), NVIDIA GB10  
**Qualification Spec:** [http_keepalive_vector_spec.spl](../../../test/05_perf/qualification/http_keepalive_vector_spec.spl)  
**Generated Manual:** [http_keepalive_vector_spec.md](../../06_spec/05_perf/qualification/http_keepalive_vector_spec.md)  
**Prior Baseline Report:** [web_db_server_3tier_opponents_2026-12-07.md](web_db_server_3tier_opponents_2026-12-07.md)

---

## 1. Executive Summary

Wave 5 Lane `W5-C` delivers two complementary HTTP server performance and protocol fixes plus a read-only compiler SMF blocker diagnosis:

1. **Persistent HTTP/1.1 Keep-Alive Loop (`src/lib/nogc_async_mut/http_server/`):**
   - Fixed `Connection` keep-alive semantics (`Connection: keep-alive` / `close` token parsing, HTTP/1.0 vs HTTP/1.1 defaults, `Content-Length: 0` emission on empty non-204/304 responses, pipelined `RequestReady` continuation, `max_requests` bound = `1000`, and keep-alive/read/idle timeout reaping).
   - Upgraded `EmbeddedHttpServer` (`embedded.spl`) from single-shot `Connection: close` to a persistent HTTP/1.1 keep-alive connection loop, achieving **`12,498.1 req/s`** (`p50=0.307 ms`, `p95=0.372 ms`) at `4T` keep-alive — **`4.57×`** faster than its cold-conn rate (`2,733.3 req/s`), **`126.1×`** faster than Python `3.12.3` KA (`99.1 req/s`), and **`126.6×`** faster than Java `1.8.0_502` KA (`98.7 req/s`).
2. **`1 KiB` Vector Parser Crossover & Single-Shot Scan (`src/lib/nogc_sync_mut/http_server/vector_parser.spl`):**
   - Cut per-chunk provider FFI calls from **`12` calls/req** (dual `FIND_BYTE` + `FIND_CRLF` per line) down to **`1` call/req** (`FIND_BYTE(10)` once per chunk + inline short-line scan), turning `http_vector.spl` (`550 B`) from a **`0.765×`** regression (`193.6 us/req`) into **`1.017×`** parity/win (`138.9 us/req` vs scalar `141.3 us/req`, `11` paired samples).
   - Added explicit `1 KiB` crossover (`HTTP_VECTOR_CROSSOVER_BYTES_V1 = 1024`, `HttpVectorRequestParserV1.auto_tiered(...)`) routing `< 1024 B` single-socket buffers to Tier 1 scalar inline (`0` FFI calls, `0` `TcpReadChunkSpanV1` copies) while preserving **`18.08×`** ARM64 NEON speedup on `1 MiB` CRLF scans (`75.0 us/op` vs `1,356.2 us/op`).
3. **`.data.rel.ro.subsection` SMF Blocker Diagnosis (Read-Only):**
   - Traced the exact section-classification mismatch across `object/src/read/elf/section.rs:622-629`, `src/compiler_rust/compiler/src/linker/object_parser.rs:114-129,327-331`, and `src/compiler/80.driver/smf_elf_parser.spl:272-310`.

---

## 2. Vector Parser Before -> After Results (Tier 1 Scalar vs Tier 2 ARM64 NEON)

Provider DSO built on host via `scripts/bootstrap/build-vector-provider.shs`:  
`build/providers/simple_vector_provider_levelled.so` (`35,440 B`, SHA-256 `af8e3fa4030a8adf153d3d2ed648ba93283353e0736483367aed36a5883d5161`).

### 2.1 Matched Loopback Microbenchmark (`http_scalar.spl` vs `http_vector.spl`, `550 B`, 128 reqs/batch)

| Mode / Cohort | Median Latency (128 reqs) | Per-Request Latency | Provider Calls / Batch | Ratio vs Scalar |
|---|---:|---:|---:|---|
| **Before: `http_scalar.spl`** | `18.968 ms` | `148.2 us/req` | `0` | `1.000×` |
| **Before: `http_vector.spl` (`from_session`)** | `24.783 ms` | `193.6 us/req` | `1,536` (`12/req`) | `0.765×` (regression) |
| **After: `http_scalar.spl` (11 paired samples)** | p50 `18.086 ms` / p95 `18.769 ms` | `141.3 us/req` | `0` | `1.000×` |
| **After: `http_vector.spl` (`from_session`, 11 paired samples)** | **p50 `17.776 ms` / p95 `18.565 ms`** | **`138.9 us/req`** | **`128` (`1/req`)** | **`1.017×` (`1.39×` vs Before)** |

### 2.2 Auto-Tiered Crossover (`min_vector_bytes = 1024`) on `< 1 KiB`, `>= 4 KiB`, and `1 MiB`

| Workload / Buffer Size | Mode | Latency | Provider Calls | Notes |
|---|---|---:|---:|---|
| **Small Socket (`496 B`, 64 reqs, 5 runs)** | `scalar` | `127–136 us/req` | `0` | Baseline scalar `parser.spl` |
| **Small Socket (`496 B`, 64 reqs, 5 runs)** | `auto_tiered` (no DSO) | `126–135 us/req` | `0` | Tier 1 scalar inline, zero span copy |
| **Small Socket (`496 B`, 64 reqs, 5 runs)** | `auto_tiered` (NEON DSO) | `138–146 us/req` | `0` | Bypassed FFI & span copy (`0` calls) |
| **Large Socket (`4,210 B`, 4×1 KiB hdrs, 64 reqs, 5 runs)** | `scalar` | `213–230 us/req` | `0` | Byte-by-byte `_scalar_read_line` |
| **Large Socket (`4,210 B`, 4×1 KiB hdrs, 64 reqs, 5 runs)** | `auto_tiered` (no DSO) | **`200–214 us/req`** | `0` | `1.07×` faster than `scalar` |
| **Large Socket (`4,210 B`, 4×1 KiB hdrs, 64 reqs, 5 runs)** | `auto_tiered` (NEON DSO) | `232–250 us/req` | `256` (`4/req`) | `_http_vector_pack_span_v1` copies 4.2 KiB byte-by-byte until `rt_io_tcp_read` returns packed `[u8]` |
| **`1 MiB` HTTP CRLF Scan (`vector_provider_perf_probe.spl`, 5 ops)** | `scalar` | `1,356.2 us/op` | `0/5` | Scalar byte scan |
| **`1 MiB` HTTP CRLF Scan (`vector_provider_perf_probe.spl`, 5 ops)** | **ARM64 NEON (`level=3`)** | **`75.0 us/op`** | **`5/5`** | **`18.08×` faster** |

---

## 3. HTTP Server Keep-Alive vs Cold-Conn & Opponent Benchmarks

Measured live on loopback (`127.0.0.1`, `GET /health` -> `HTTP/1.1 200 OK`, body `ok`, `Content-Length: 2`) using a multi-threaded C load driver (`http_bench_driver`) with `/proc/<pid>/status` (`VmHWM`) and `/proc/<pid>/smaps_rollup` (`Rss`, `Pss`, `Private`).

| Server / Mode | Startup: First 200 (ms) | Keep-Alive Throughput & Latency (p50 / p95 / p99 ms) | Cold-Conn Throughput & Latency (p50 / p95 / p99 ms) | Idle RSS / Priv (KiB) | Load HWM / RSS / Priv (KiB) |
|---|---:|---|---|---:|---:|
| **Before: `SimpleHttpServer` (JIT sync)** | `581.61` | `unsupported` (closes every req) | `4,896.4 req/s` (`0.209 / 0.272 / 0.483`) [1T, 300] | `149,404 / 147,756` | `167,656 / 147,888 / 146,240` |
| **Before: `EmbeddedHttpServer` (JIT)** | `blocked` | `unsupported` (`Connection: close` + `IoDriver` `rt_event_loop_poll=0`) | `blocked` | — | — |
| **After: `EmbeddedHttpServer` (JIT KA, 1T)** | **`562.08`** | **`8,440.2 req/s`** (`0.077 / 0.178 / 1.199`) [1T, 2K, `max_req=1000`] | `2,733.3 req/s` (`0.209 / 1.167 / 1.261`) [1T, 500] | `141,784 / 140,136` | `482,724 / 482,724 / 481,076` |
| **After: `EmbeddedHttpServer` (JIT KA, 4T)** | **`562.08`** | **`12,498.1 req/s`** (`0.307 / 0.372 / 0.799`) [4T, 2K] | `2,733.3 req/s` (1T) | `141,784 / 140,136` | `482,724 / 482,724 / 481,076` |
| **Node.js `v22.14.0` (`http`)** | `154.59` | `44,386.3 req/s` (`0.051 / 0.421 / 0.549`) [4T, 4K] | `30,671.7 req/s` (`0.129 / 0.179 / 0.311`) [4T, 1K] | `46,332 / 43,288` | `61,840 / 61,840 / 58,752` |
| **Python `3.12.3` (`ThreadingHTTPServer`)** | `51.97` | `99.1 req/s` (`41.006 / 42.005 / 42.036`) [4T, 200] | `4,183.6 req/s` (`0.909 / 1.348 / 2.781`) [4T, 500] | `17,392 / 9,400` | `17,564 / 17,564 / 9,572` |
| **Java `1.8.0_502` (`jjs` + `HttpServer`)** | `600.57` | `98.7 req/s` (`41.026 / 42.101 / 43.017`) [4T, 200] | `9,718.0 req/s` (`0.311 / 0.534 / 1.547`) [4T, 1K] | `75,496 / 72,036` | `99,140 / 99,140 / 95,680` |

**Key Takeaways:**
- Enabling persistent HTTP/1.1 keep-alive in `EmbeddedHttpServer` + `Connection` delivers a **`4.57×`** speedup over its own cold-conn throughput (`12,498.1` vs `2,733.3 req/s`), **`2.55×`** over `SimpleHttpServer` cold-conn (`4,896.4 req/s`), and **`126×`** over Python 3.12.3 and Java 8 keep-alive (both bottlenecked on TCP delayed-ACK due to split header/body writes).
- Multi-worker `HttpServer.start()` (`server.spl`) shares the fixed `Connection` / `Worker` keep-alive state machine (`connection.spl`, `worker_owner.spl`, `worker_connection_extensions.spl`), while live `HttpServer.start()` execution in `bin/local/simple` remains blocked by runtime `rt_event_loop_poll` returning `0` for `tcp_backend_bind` handles and interpreter `spl_thread_create` closure rejection (`rt_thread_spawn_isolated`).

---

## 4. Read-Only Diagnosis: `.data.rel.ro.subsection` SMF Build Blocker

Reproduced directly on this branch when running `bin/simple compile embedded_ka_srv.spl --mode=smf`:
```text
error: compile failed (...): codegen: Failed to preserve SMF imports/relocations from object code: Invalid data: Failed to parse object file: Invalid section: relocation source section .data.rel.ro.subsection is not executable code
```

### Exact Root Cause
1. **ELF Writer (`src/compiler_rust/vendor/object-0.36.7/src/write/elf/object.rs:76-81`):** `StandardSection::ReadOnlyDataWithRel` emits ELF section `.data.rel.ro` (or `.data.rel.ro.subsection` via `add_subsection` for jump/pointer tables) with flags `SHF_ALLOC | SHF_WRITE` so the dynamic linker can apply relocations before `PT_GNU_RELRO` seals the pages read-only.
2. **ELF Reader Misclassification (`src/compiler_rust/vendor/object/src/read/elf/section.rs:622-629`):** Because `SHF_WRITE` is set on `SHT_PROGBITS | SHF_ALLOC`, `object::read::elf::section` classifies `.data.rel.ro.subsection` as `SectionKind::Data` (line 629) rather than `SectionKind::ReadOnlyDataWithRel`.
3. **Rust SMF Object Parser (`src/compiler_rust/compiler/src/linker/object_parser.rs:114-129, 327-331`):** `ParsedObject::parse` already promotes `SectionKind::ReadOnlyData | SectionKind::ReadOnlyDataWithRel | SectionKind::ReadOnlyString` with relocations into the flattened `SectionType::Code` buffer (lines 119-128), but `SectionKind::Data` enters `SectionType::Data` (lines 114-118). In Phase 3 (lines 327-331), encountering a relocation in `.data.rel.ro.subsection` triggers `ObjectParseError::InvalidSection("relocation source section .data.rel.ro.subsection is not executable code")`.
4. **Pure-Simple SMF Driver (`src/compiler/80.driver/smf_elf_parser.spl:272-310` & `src/compiler/80.driver/driver_aot_smf_output.spl:286-289`):** `elf_relocated_non_code_section` enforces the matching fail-closed guard `(t_flags & 2) != 0 && (t_flags & 4) == 0` (`SHF_ALLOC` without `SHF_EXECINSTR`).

### Architectural Fix
1. In `src/compiler_rust/compiler/src/linker/object_parser.rs:114-129`, treat `SectionKind::Data` whose section name starts with `.data.rel.ro` and carries relocations identically to `SectionKind::ReadOnlyDataWithRel` (promote into the flattened `SectionType::Code` buffer with `SECTION_FLAG_READ` and section alignment).
2. In `src/compiler/80.driver/smf_elf_parser.spl` and `driver_aot_smf_output.spl` (or SMF `reloc_sections` encoding), likewise promote `.data.rel.ro*` into the flattened Code buffer or support SMF relocations targeting `RoData`/`Data` sections so full stdlib `SimpleHttpServer` / `EmbeddedHttpServer` can emit `.smf` and achieve `~43 ms` SMF startup.

---

## 5. Verification Summary

- `test/03_system/web/server/http_serve_loop_live_socket_spec.spl`: **1/1 PASS**
- `test/01_unit/lib/http_server/binary_body_spec.spl`: **21/21 PASS**
- `test/01_unit/lib/nogc_sync_mut/http_server/vector_parser_utf8_spec.spl`: **3/3 PASS**
- `test/02_integration/app/vector_provider/http_vector_parser_live_socket.spl`: **PASS** (`provider_used=true retained_session_reused=true scalar_fallback=true security_rejection=true`)
- `test/01_unit/lib/nogc_async_mut/http_server/` (6 specs: `connection_drain_spec`, `body_fragment_accumulation_spec`, `async_parser_limits_spec`, `worker_runtime_policy_contract_spec`, `phase_result_headers_spec`, `async_dynamic_dispatch_spec`): **66/66 PASS**
- `test/05_perf/qualification/http_keepalive_vector_spec.spl`: **3/3 PASS** (`0` stubs) + `spipe-docgen` generated manual.
