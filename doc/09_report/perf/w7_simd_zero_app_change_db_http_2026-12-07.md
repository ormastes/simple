# Wave 7 W7-STDLIB: Zero-App-Code-Change DB & HTTP Auto-Tiered SIMD Report — 2026-12-07

**Lane:** `W7-STDLIB` (`work/perf-w7-simd-db-http-auto-20261207`)  
**Base:** `origin/release/1.0.0` (`e3cafbe2595`)  
**Host Hardware:** Linux `aarch64` (`NVIDIA GB10`), ARM64 NEON/SVE2 DSO (`build/providers/simple_vector_provider_levelled.so`, level=3)  
**Runtime:** `/home/yoon/dev/simple/bin/simple` (`SIMPLE_LIB=src`, Cranelift JIT)  
**SPipe Integration Spec:** [simd_zero_app_change_db_http_spec.spl](../../../test/02_integration/lib/simd_zero_app_change_db_http_spec.spl)  
**Generated Manual:** [simd_zero_app_change_db_http_spec.md](../../06_spec/02_integration/lib/simd_zero_app_change_db_http_spec.md)

---

## 1. Executive Summary

Wave 7 Lane `W7-STDLIB` accelerates standard HTTP parsing and database operations transparently inside stdlib internals with **zero application code changes**, **zero public API breaking changes** (`build-carbon-libs.shs --check-versions`: `version_bump_required: 0`), and **zero `< 1 KiB` latency regression**:

1. **Async HTTP Parser (`src/lib/nogc_async_mut/http_server/parser.spl`):**
   - Keeps spans `< 1024` bytes on the exact scalar `index_of` path (`550 B`: `1,557 us` vs `1,657 us` per 100 reqs — zero regression).
   - For spans `>= 1024` bytes (`_ASYNC_HTTP_SIMD_MIN_BYTES`), routes `rx_has_newline()`, CRLF search (`_async_find_crlf`), and header-block framing (`_async_find_headers_end` + `parse_headers_block_fast`) through `rt_simd_str_search` without intermediate buffer compaction or slice copies.
2. **Sync HTTP Parser (`src/lib/nogc_sync_mut/http_server/parser.spl`):**
   - Keeps socket reads `< 1024` bytes on the byte-by-byte scalar path (`550 B`: `1,880 us` vs `1,877 us` per 20 loopback socket reqs — `0.998×` parity).
   - For chunks `>= 1024` bytes (`_SYNC_HTTP_SIMD_MIN_BYTES`), decodes UTF-8 once per 8 KiB TCP read via `rt_bytes_to_text`, scans newlines via `rt_simd_str_search` / `index_of` directly into slices, and falls back seamlessly to the byte-by-byte scalar path if a non-UTF-8 binary body shares the read chunk. Delivers **`2.06×`** speedup on `4 KiB` (`1,458 us` vs `3,003 us`) and **`2.10×`** speedup on `16 KiB` (`4,149 us` vs `8,707 us`) loopback socket requests.
3. **PureDatabase (`src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/pure_database.spl`):**
   - For text columns `>= 256` bytes (`_PDB_SIMD_MIN_BYTES`), extracts a `LIKE` plan once per query (`_pdb_like_fast_plan`): pure `%literal%` patterns execute directly via `rt_simd_str_search`, while general `%`/`_` wildcard patterns prefilter non-matching long rows via `rt_simd_str_search` before `_like_match`, delivering **`9.36×`** end-to-end speedup on cold `2 KiB` `LIKE` SQL queries (`5,924 us` vs `55,469 us` over 310 rows).
   - Adds `_pdb_escape_fast` / `_pdb_unescape_fast` on `>= 256`-byte persistence/WAL payloads to bypass 5-pass `.contains()` and byte-by-byte `%` scans when clean.
4. **Database Bitmap Index (`src/lib/nogc_sync_mut/database/index.spl`):**
   - Adds auto-tiered bitmap intersection/union on `IndexManager` (`intersect_bitmap_raw_spans`, `union_bitmap_raw_spans`, `intersect_bitmap_words`, `union_bitmap_words`) with an empirically calibrated `4096`-word raw-span crossover (`_INDEX_BITMAP_RAW_CROSSOVER_WORDS`).
   - Small bitmaps (`< 4096` words) run on a 64-bit scalar `rt_ptr_read_i64` / `rt_ptr_write_i64` loop with zero DSO overhead; large bitmaps (`>= 4096` words) lazily admit `build/providers/simple_vector_provider_levelled.so` once and execute `RowBitmapVectorSessionV1.and_raw_span_owned_v1` / `or_raw_span_owned_v1` directly on raw spans (**`4.69×`** AND / **`4.76×`** OR speedup at `32,768` words / `1,048,576` rows), with exact scalar fallback when the DSO is absent.

---

## 2. Paired 31-Sample Host Measurements (Cranelift JIT, `n = 31`)

All timings in microseconds (`us`), measured on `aarch64` (`bin/simple run`, `SIMPLE_LIB=src`) comparing `origin/release/1.0.0` (`e3cafbe2595`) vs `W7-STDLIB`:

| Workload | Batch / Size | Before p50 (p95) | After p50 (p95) | Speedup (p50) | Notes |
|---|---|---:|---:|---:|---|
| **Async `HttpRequestParser` (`550 B`)** | 100 reqs/sample | `1,657` (`1,904`) | **`1,557`** (`1,840`) | **`1.06×`** | `< 1 KiB` scalar path preserved (0 regression) |
| **Async `HttpRequestParser` (`4 KiB`)** | 100 reqs/sample | `4,255` (`4,613`) | **`4,121`** (`4,422`) | **`1.03×`** | Single-pass `\r\n\r\n` framing via `rt_simd_str_search` |
| **Async `HttpRequestParser` (`16 KiB`)** | 100 reqs/sample | `15,041` (`15,854`) | **`14,210`** (`15,022`) | **`1.06×`** | Eliminates intermediate compactions on 16×1 KiB hdrs |
| **Sync `parse_request` Socket (`550 B`)** | 20 reqs/sample | `1,877` (`2,278`) | **`1,880`** (`2,426`) | **`1.00×`** | `< 1 KiB` scalar path preserved (0 regression) |
| **Sync `parse_request` Socket (`4 KiB`)** | 20 reqs/sample | `3,003` (`3,112`) | **`1,458`** (`1,675`) | **`2.06×`** | Single UTF-8 decode + `rt_simd_str_search` line scan |
| **Sync `parse_request` Socket (`16 KiB`)** | 20 reqs/sample | `8,707` (`8,929`) | **`4,149`** (`4,561`) | **`2.10×`** | `207.5 us/req` vs `435.4 us/req` including loopback I/O |
| **`PureDatabase` Cold `LIKE` (`2 KiB`)** | 310 rows, 1 cold query/sample | `55,469` (`56,748`) | **`5,924`** (`6,104`) | **`9.36×`** | Distinct pattern/sample (no select-cache hit) |
| **`IndexManager` Bitmap AND (`32,768` words)** | 100 ops/sample (`1 Mbit`) | `4,215` (`4,279`) | **`898`** (`1,201`) | **`4.69×`** | `8.98 us/op` via ARM64 NEON/SVE2 DSO vs `42.15 us/op` scalar |
| **`IndexManager` Bitmap OR (`32,768` words)** | 100 ops/sample (`1 Mbit`) | `4,211` (`4,221`) | **`885`** (`1,059`) | **`4.76×`** | `8.85 us/op` via ARM64 NEON/SVE2 DSO vs `42.11 us/op` scalar |

### 2.1 Bitmap Raw-Span Crossover Calibration (`100` ops, `IndexManager` vs 64-bit Scalar)

| Word Count | Rows | Scalar 100 ops (`us`) | DSO 100 ops (`us`) | Selected Tier |
|---:|---:|---:|---:|---|
| `64` | `2,048` | `9` | `505` | Scalar (`< 4096`) |
| `512` | `16,384` | `66` | `397` | Scalar (`< 4096`) |
| `1,024` | `32,768` | `134` | `400` | Scalar (`< 4096`) |
| `2,048` | `65,536` | `263` | `507` | Scalar (`< 4096`) |
| **`4,096`** | `131,072` | `526` | **`433`** | **DSO SIMD Crossover (`>= 4096`)** |
| `8,192` | `262,144` | `1,054` | **`574`** | DSO SIMD (`1.84×`) |
| `32,768` | `1,048,576` | `4,253` | **`777`** | DSO SIMD (`5.47×`) |

---

## 3. Verification Summary

- `test/02_integration/lib/simd_zero_app_change_db_http_spec.spl`: **4/4 PASS** (both `--mode=interpreter` and `SIMPLE_JIT_SPEC_ENTRY=1` Cranelift JIT, `0` stubs).
- `test/05_perf/qualification/http_keepalive_vector_spec.spl`: **4/4 PASS**.
- `test/05_perf/qualification/http_db_and_rendering_spec.spl`: **5/5 PASS**.
- `test/01_unit/lib/nogc_async_mut/http_server/{header_block_reassembly_spec,async_parser_limits_spec,body_fragment_accumulation_spec}.spl`: **32/32 PASS** (all 3 files PASS).
- `test/01_unit/lib/http_server/{binary_body_spec,parser_limits_spec,request_framing_strict_spec}.spl`: **PASS**.
- `test/02_integration/storage/dbfs/{pure_db_spec,pure_db_correctness_spec,pure_db_where_semantics_spec}.spl`: **69/69**, **1/1**, **15/15 PASS**.
- `sh scripts/build/build-carbon-libs.shs --check-versions --base "$(git merge-base origin/release/1.0.0 HEAD)"`: **PASS** (`version_bump_required: 0`).
- `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged`: **PASS**.
- `test "$(find doc/06_spec -name '*_spec.spl' | wc -l)" -eq 0`: **PASS** (`0`).
