# CUDA DB Reusable Raw Flat Staging & Vector Bitmap Crossover Report — 2026-12-07

**Lane:** `W5-D` (`work/perf-w5d-cuda-zero-copy-20261207`)  
**Base:** `origin/release/1.0.0` (`df3c02f05a6`)  
**Host Hardware:** Linux `aarch64` (`NVIDIA GB10`, `sm_121`, unified memory, CUDA `13.0.88`)  
**Runtime:** `/home/yoon/dev/simple/bin/simple` (`SIMPLE_LIB=src`, Cranelift JIT)  
**SPipe Specs:**
- [cuda_db_filter_lane_perf_spec.spl](../../../test/05_perf/database/cuda_db_filter_lane_perf_spec.spl)
- [server_db_3tier_gpu_simd_spec.spl](../../../test/05_perf/qualification/server_db_3tier_gpu_simd_spec.spl)
- [server_db_3tier_gpu_simd_spec.md](../../06_spec/05_perf/qualification/server_db_3tier_gpu_simd_spec.md)

---

## 1. Root Causes Identified

1. **Per-Query Input Staging & Boxed Mask Readback (`cuda_db_filter_u32.spl`):**
   - Repeated range queries over the same `u32` column re-ran `rt_write_u32s_to_raw` (`[u32]` -> raw host staging) and `cuda_memcpy_htod` on every query (`428–439 µs` at 262K rows; `6,688–7,118 µs` on current host / `27,474 µs` in Wave 4 at 4M rows).
   - `Hybrid` mode copied back a 4-byte-per-row `[u32]` mask (`16 MiB` at 4M rows), boxed every word via `raw_read_u32s`, and built `[i64]` row IDs in a Simple loop (`15,683 + 13,132 µs` on current host / `41,044 + 68,351 µs` in Wave 4).
2. **DB Bitmap Vector Provider Double-Copy Regression (`vector_provider.spl`, `bitmap_provider_v1.spl`):**
   - For `32,768` `u32` words (`1 MiB` row bitmap), boxed `[u32]` inputs required `3x raw_alloc/raw_free`, `2x rt_write_u32s_to_raw` (`118 µs/op`), the DSO call (`25 µs/op`), and `1x raw_read_u32s` (`108 µs/op`).
   - Total marshalling cost (`226–288 µs/op`, `742.4 µs/op` in Wave 4) exceeded in-place scalar Cranelift JIT (`96.8–98.6 µs/op`; `255.0 µs/op` in Wave 4) across all boxed `[u32]` sizes (`32` to `524,288` words).
   - Meanwhile, invoking the admitted NEON/SVE2 DSO directly on raw `u32` spans with zero boxing took **`8–17 µs/op`** (`6×–13×` faster than scalar JIT).

---

## 2. Implemented Changes

1. **Reusable Device-Resident Raw `u32` Columns & Bulk Readback (`src/lib/gc_async_mut/processing/cuda_db_filter_u32.spl`):**
   - Added `ProcessingDbCudaResidentColumn` + `stage_resident_column` / `stage_resident_raw_column` / `release_resident_column` (tracked and cleaned up on `shutdown()`).
   - Added `execute_resident_strict_rows` & `execute_resident_hybrid` (`input_stage_us = 0`, `upload_us = 0`, `scan_upload_bytes = 0`).
   - Added `ProcessingDbCudaRawResult`, `execute_resident_raw_rows`, and `execute_raw_strict_rows` for zero-boxing bulk `cuda_memcpy_dtoh` row-ID readback (`oracle_us = 0`).
   - Added `processing_scan_u32_bitmask` PTX kernel + `execute_resident_raw_bitmask` for `32×`-smaller packed 1-bit-per-row `u32` bitmask readback (`512 KiB` vs `16 MiB` at 4M rows).
   - Pre-allocated `[0i64; matches]` in `_read_strict_rows` instead of dynamic `push()` growth.
2. **Boxed Crossover Threshold & Direct Raw-Span Path (`src/lib/nogc_sync_mut/db/vector_provider.spl`, `src/lib/nogc_sync_mut/database/pure_sql/bitmap_provider_v1.spl`):**
   - Added `ROW_BITMAP_VECTOR_BOXED_CROSSOVER_WORDS_V1` (`4,194,305`) so boxed `[u32]` calls bypass `raw_alloc` + `2x rt_write_u32s_to_raw` + DSO + `raw_read_u32s` and use the 4×-unrolled scalar JIT loop (`provider_used = false`, honest reporting).
   - Added reusable session-owned staging buffers on `RowBitmapVectorSessionV1` (freed on `row_bitmap_vector_session_close_owned_v1`).
   - Added direct raw-span APIs (`RowBitmapVectorSessionV1.and_raw_span_owned_v1`, `RowBitmapVectorSessionV1.or_raw_span_owned_v1`, and `PureDatabaseVectorBitmapReducerV1.reduce_and_raw_span_owned_v1`) so raw `u32` spans execute on the admitted NEON/SVE2 DSO with zero copy (`provider_used = true`).

---

## 3. Physical GB10 Before -> After Measurements

### 3.1 CUDA `u32` Columnar Filter (`262,144` Rows, 50% & 1% Selectivity)

All timings in microseconds (`µs`, p50):

| Mode / Route | Selectivity | `ir_prepare_us` | `input_stage_us` | `upload_us` | `kernel_us` | `readback_us` | `oracle_us` | `device_time_us` | `total_us` | Speedup vs Before / CPU JIT (`2,597 µs`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **Before: `Hybrid`** | 50% (`131,072`) | `4` | `439` | `31` | `14` | `1,061` | `851` | `1,105` | `2,394` | Baseline (`1.08×` vs CPU) |
| **Before: `StrictRows`** | 1% (`2,560`) | `2` | `428` | `25` | `23` | `17` | `10` | `66` | `506` | Baseline (`5.13×` vs CPU) |
| **After: `Resident Hybrid`** | 50% (`131,072`) | `8` | **`0`** | **`0`** | `33` | `1,185` | `1,561` | `1,219` | `2,811` | Eliminates stage+upload (`[u32]`/`[i64]` boxing remains) |
| **After: `Resident StrictRows`** | 1% (`2,560`) | `2` | **`0`** | **`0`** | `24` | `20` | `41` | `44` | **`88`** | **`5.75×` vs Before `StrictRows`**, **`29.5×` vs CPU JIT** |
| **After: `Resident RawRows`** | 50% (`131,072`) | `2` | **`0`** | **`0`** | `23` | **`20`** | **`0`** | `43` | **`44`** | **`54.4×` vs Before `Hybrid`**, **`59.0×` vs CPU JIT** |
| **After: `Resident RawRows`** | 1% (`2,560`) | `2` | **`0`** | **`0`** | `22` | **`12`** | **`0`** | `34` | **`35`** | **`14.5×` vs Before `StrictRows`**, **`74.2×` vs CPU JIT** |
| **After: `Resident RawBitmask`** | 50% (`131,072`) | `2` | **`0`** | **`0`** | `11` | **`7`** | **`0`** | `18` | **`18`** | **`133.0×` vs Before `Hybrid`**, **`144.3×` vs CPU JIT** |
| **After: `One-Shot Raw StrictRows`** | 50% (`131,072`) | `1` | **`0`** | `25` | `22` | **`22`** | **`0`** | `69` | **`70`** | **`34.2×` vs Before `Hybrid`**, **`37.1×` vs CPU JIT** |

### 3.2 CUDA `u32` Columnar Filter (`4,194,304` Rows, 50% & 1% Selectivity)

All timings in microseconds (`µs`, p50; CPU JIT baseline: `40,013 µs` current / `99,461 µs` Wave 4):

| Mode / Route | Selectivity | `ir_prepare_us` | `input_stage_us` | `upload_us` | `kernel_us` | `readback_us` | `oracle_us` | `device_time_us` | `total_us` | Speedup vs Before / CPU JIT (`40,013 µs`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **Wave 4 Report: `Hybrid`** | 50% (`2,097,152`) | `7` | `27,474` | `309` | `161` | `41,044` | `68,351` | `41,514` | `137,349` | Wave 4 historical baseline |
| **Before (Host): `Hybrid`** | 50% (`2,097,152`) | `6` | `7,118` | `304` | `150` | `15,683` | `13,132` | `16,133` | `36,473` | Current host baseline (`1.10×` vs CPU) |
| **Before (Host): `StrictRows`** | 1% (`40,960`) | `4` | `6,688` | `303` | `362` | `175` | `311` | `845` | `7,836` | Current host baseline (`5.11×` vs CPU) |
| **After: `Resident StrictRows`** | 1% (`40,960`) | `4` | **`0`** | **`0`** | `348` | `101` | `652` | `449` | **`1,138`** | **`6.89×` vs Before `StrictRows`**, **`35.2×` vs CPU JIT** |
| **After: `Resident RawRows`** | 50% (`2,097,152`) | `2` | **`0`** | **`0`** | `432` | **`151`** | **`0`** | `583` | **`584`** | **`62.5×` vs Before `Hybrid`** (**`235×` vs Wave 4**), **`68.5×` vs CPU JIT** |
| **After: `Resident RawRows`** | 1% (`40,960`) | `2` | **`0`** | **`0`** | `347` | **`15`** | **`0`** | `362` | **`363`** | **`21.6×` vs Before `StrictRows`**, **`110.2×` vs CPU JIT** |
| **After: `Resident RawBitmask`** | 50% (`2,097,152`) | `2` | **`0`** | **`0`** | `124` | **`15`** | **`0`** | `140` | **`140`** | **`260.5×` vs Before `Hybrid`** (**`981×` vs Wave 4**), **`285.8×` vs CPU JIT** |
| **After: `One-Shot Raw StrictRows`** | 50% (`2,097,152`) | `1` | **`0`** | `280` | `424` | **`150`** | **`0`** | `853` | **`854`** | **`42.7×` vs Before `Hybrid`**, **`46.9×` vs CPU JIT** |

### 3.3 DB Bitmap AND (`32,768` `u32` Words / `1 Mbit`, `vector_provider_perf_probe.spl`)

| Metric / Mode | Wave 4 Baseline | Host Before Crossover | After Crossover / Raw-Span | Notes |
|---|---:|---:|---:|---|
| `vector_provider_perf_probe.spl db scalar` | `255.0 µs/op` | `98.6 µs/op` | `96.8 µs/op` | Pure scalar JIT loop (`0/5` provider) |
| `vector_provider_perf_probe.spl db avx512` (boxed `[u32]`) | `742.4 µs/op` | `288.2 µs/op` | **`124.0 µs/op`** (`5.99×` faster vs Wave 4; `2.32×` faster vs Host Before) | Hits boxed crossover (`provider_used=0/5`, eliminates `3×` raw alloc + `2×` write + DSO + `1×` readback) |
| `RowBitmapVectorSessionV1.and_raw_span_owned_v1` (raw `u32` span) | — | — | **`17.0 µs/op`** (`5.69×` faster than `96.8 µs/op` scalar JIT) | Direct NEON/SVE2 DSO execution (`level=3`, `provider_used=true`, zero staging copy) |

---

## 4. Verification Results

- `SIMPLE_LIB=src SIMPLE_JIT_SPEC_ENTRY=1 /home/yoon/dev/simple/bin/simple run test/05_perf/database/cuda_db_filter_lane_perf_spec.spl`: **2/2 PASS** (`0` failures, `0` stubs).
- `SIMPLE_LIB=src SIMPLE_JIT_SPEC_ENTRY=1 /home/yoon/dev/simple/bin/simple run test/05_perf/qualification/server_db_3tier_gpu_simd_spec.spl`: **3/3 PASS** (`0` failures, `0` stubs).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple spipe-docgen test/05_perf/qualification/server_db_3tier_gpu_simd_spec.spl --output doc/06_spec --no-index`: **1/1 complete, 0 stubs**.
- `test/03_system/tools/vector_provider_perf_probe.spl`: **PASS** (`db scalar` `96,800 ns/op`, `db avx512` `124,000 ns/op`, `close_status=0`).
