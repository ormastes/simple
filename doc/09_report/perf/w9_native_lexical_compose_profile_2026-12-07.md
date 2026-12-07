# Wave 9 Native C11 22-State Lexical Composition & Index Emission Profile — 2026-12-07

**Lane:** `W9-NATIVE-COMPOSE` (`work/perf-w9-native-lexical-compose-20261207`)  
**Base:** `origin/release/1.0.0` (`cc0b1decba6`)  
**Host Hardware:** Linux `aarch64` (`NVIDIA GB10`, compute capability `sm_121`, Driver `580.173.02`, CUDA `13.0.88`)  
**Provider DSO:** `build/bootstrap/lexical-compose/libsimple_lexical_compose_v1.so` (`-std=c11 -O2 -fPIC -shared`, zero `.init_array`, zero `.ctors`, zero `PT_TLS`/TLS)  
**Specs:**
- [lexical_native_compose_parity_spec.spl](../../../test/02_integration/compiler/lexical_native_compose_parity_spec.spl)
- [lexical_native_compose_parity_spec.md](../../06_spec/02_integration/compiler/lexical_native_compose_parity_spec.md)

---

## 1. Motivation & Delivered Architecture

In Wave 8 (`W8-GPU-PARSER`), the CUDA candidate-mask kernel classified `1 MiB` in `208 µs` (`5.63×` vs C scalar), while Simple's sequential 22-state `lexical_block_summary_scalar_v1` loop (`compose_us`) took `530,565 µs` (`~98.8%` of end-to-end runtime). Wave 9 (`W9-NATIVE-COMPOSE`) moves the 22-state prefix composition and compact `StructuralIndex` emission into a shared freestanding/zero-constructor C11 provider (`simple_lexical_compose_v1`) consumed identically by **CPU SIMD**, **CUDA (`W8-GPU-PARSER`)**, and **Vulkan (`W9-VULKAN-AMD`)**:

1. **C11 22-State Prefix Composition & Index Engine (`src/runtime/providers/vector/lexical_state_compose.{h,c}`):**
   - Consumes `source_bytes`, `file_starts` / `file_lengths`, and optional 12-word/block mask arrays (`LEX_GPU_WORD_*` / `SIMPLE_LEX_BLOCK_WORD_*` `48 B`/block layout) or scans directly when `block_words == NULL`.
   - Fast-skips pure-code blocks (when all 8 special masks `single_quote | double_quote | backslash | hash | newline | slash | star | braces == 0` and incoming state is default `LexicalQuoteKindV1.None`, no pending prefixes) and uninterrupted line-comment blocks directly using the precomputed `structural_delimiters` mask.
   - Advances exact 10-field `LexicalBlockStateV1` byte-by-byte matching `lexical_block_summary_scalar_v1` 1:1 on all other blocks, strictly resetting state at every `file_idx` boundary.
   - Emits packed `SimpleLexicalComposeBlockV1` (`48 B`), `SimpleLexicalComposeFileV1` (`40 B`), and compact `StructuralIndex` `(positions: i64[], kinds: i64[])` via exclusive prefix counts in one linear pass.
2. **Zero-Constructor / Zero-TLS DSO Build Gate (`scripts/bootstrap/build-lexical-compose-provider.shs`):**
   - Compiles with `-std=c11 -O2 -Wall -Wextra -Werror -fPIC -shared -nostartfiles -lc` and verifies zero `.init_array`/`.fini_array`/`.ctors`/`.dtors`/`.tdata`/`.tbss`/`PT_TLS`/`STT_TLS` via `llvm-readobj` / `readelf`.
3. **Simple Bridge (`src/lib/nogc_async_mut/structural/parse/lexical_native_compose_v1.spl`):**
   - Reuses `SourceSnapshot`, `ParseDialect`, `ParseError`, `StructuralIndex`, `StructuralBlockState`, `LexicalBlockStateV1`, `LexicalBlockSummaryV1`, and `lexical_block_summary_scalar_v1`.
   - Exposes `lexical_native_compose_batch_v1`, `lexical_native_build_structural_index_v1`, `lexical_native_compose_and_index_cuda_v1`, and `lexical_native_compose_block_v1`, failing closed under `RequireRequested` and falling back honestly to `lexical_block_summary_scalar_v1` under `AllowCpu` when the DSO is absent.

---

## 2. Paired 31-Sample Compose & End-to-End Speedup (`4 KiB` – `1 MiB` Real `.spl` Corpus)

Measured via `/home/yoon/dev/simple/bin/simple run` (Cranelift JIT, `SIMPLE_LIB=src`) on real `src/compiler/**/*.spl` files, 3 warmups + 31 paired samples per size (`p50` and `p95` reported in microseconds). Bit-exact parity (`0` mismatches on `output_state`, `fallback_bits`, `canonical_usable`, and `StructuralIndex` `positions`) verified at every sample and size (`parity=true`).

### 2.1 Simple Scalar vs Native C11 Compose (`lexical_native_compose_v1`)

| Batch Size | Bytes | Files | Blocks | Structural | Scalar `lexical_block_summary_scalar_v1` `p50` (`p95`) | Native C11 `compose_us` `p50` (`p95`) | Compose Kernel Speedup (`p50`) | Native Batch API Total `p50` (`p95`) | End-to-End API Speedup (`p50`) | Raw WFFI Native `p50` (`p95`) | Raw WFFI Speedup (`p50`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4 KiB` | 4,096 | 3 | 129 | 87 | `458 µs` (`1,192 µs`) | `8 µs` (`9 µs`) | **`57.25×`** | `46 µs` (`52 µs`) | **`9.96×`** | `9 µs` (`10 µs`) | **`50.89×`** |
| `16 KiB` | 16,384 | 6 | 516 | 632 | `3,338 µs` (`7,411 µs`) | `39 µs` (`41 µs`) | **`85.59×`** | `208 µs` (`275 µs`) | **`16.05×`** | `39 µs` (`42 µs`) | **`85.62×`** |
| `64 KiB` | 65,536 | 13 | 2,055 | 2,442 | `20,300 µs` (`42,242 µs`) | `182 µs` (`186 µs`) | **`111.54×`** | `583 µs` (`836 µs`) | **`34.82×`** | `183 µs` (`187 µs`) | **`110.93×`** |
| `256 KiB` | 262,144 | 46 | 8,215 | 9,309 | `101,648 µs` (`173,359 µs`) | `782 µs` (`796 µs`) | **`129.98×`** | `2,112 µs` (`2,347 µs`) | **`48.13×`** | `784 µs` (`797 µs`) | **`129.66×`** |
| `1 MiB` | 1,048,576 | 91 | 32,812 | 38,997 | `437,518 µs` (`809,312 µs`) | `3,215 µs` (`3,266 µs`) | **`136.09×`** | `8,098 µs` (`8,349 µs`) | **`54.03×`** | `3,096 µs` (`3,116 µs`) | **`141.32×`** |

### 2.2 End-to-End CUDA + Native Compose (`lexical_native_compose_and_index_cuda_v1`) vs Simple Scalar

| Batch Size | Fast-Skipped Blocks | Simple Scalar Total `p50` (`p95`) | CUDA + Native `compose_us` `p50` (`p95`) | CUDA + Native Batch API Total `p50` (`p95`) | Batch API Speedup vs Scalar (`p50`) | Raw WFFI CUDA + Native Wall `p50` (`p95`) | Raw WFFI Speedup vs Scalar (`p50`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `4 KiB` | 23 / 129 (`17.8%`) | `458 µs` (`1,192 µs`) | `7 µs` (`7 µs`) | `58 µs` (`68 µs`) | **`7.90×`** | `32 µs` (`34 µs`) | **`14.31×`** |
| `16 KiB` | 63 / 516 (`12.2%`) | `3,339 µs` (`7,411 µs`) | `36 µs` (`37 µs`) | `164 µs` (`193 µs`) | **`20.36×`** | `63 µs` (`67 µs`) | **`53.00×`** |
| `64 KiB` | 267 / 2,055 (`13.0%`) | `20,301 µs` (`42,242 µs`) | `167 µs` (`170 µs`) | `868 µs` (`1,108 µs`) | **`23.39×`** | `206 µs` (`211 µs`) | **`98.55×`** |
| `256 KiB` | 974 / 8,215 (`11.9%`) | `101,650 µs` (`173,360 µs`) | `743 µs` (`755 µs`) | `3,499 µs` (`3,794 µs`) | **`29.05×`** | `821 µs` (`843 µs`) | **`123.81×`** |
| `1 MiB` | 4,500 / 32,812 (`13.7%`) | `437,522 µs` (`809,317 µs`) | `2,914 µs` (`2,942 µs`) | `13,341 µs` (`13,777 µs`) | **`32.79×`** | `3,164 µs` (`3,213 µs`) | **`138.28×`** |

---

## 3. Observations

1. **Elimination of the Wave 8 `compose_us` Bottleneck (`530,565 µs` → `2,914 µs`):**
   - Moving 22-state prefix composition and `StructuralIndex` emission out of Simple's per-block loop into `libsimple_lexical_compose_v1.so` cuts `1 MiB` compose time from **`437,518 µs`** (Simple scalar) / **`530,565 µs`** (Wave 8 hybrid) down to **`3,215 µs`** (CPU native C11, **`136.09×`**) and **`2,914 µs`** (CUDA + mask fast-skip, **`150.14×`**).
   - End-to-end Simple API total wall time at `1 MiB` drops from **`536,985 µs`** (Wave 8) / **`437,522 µs`** (Simple scalar) to **`8,098 µs`** (`lexical_native_compose_batch_v1`, **`54.03×`**) and **`13,341 µs`** (`lexical_native_compose_and_index_cuda_v1`, **`32.79×`** vs scalar, **`40.25×`** vs Wave 8).
   - At the raw zero-copy WFFI boundary (`lexical_native_cuda_compose_raw_bench_v1`), full CUDA mask scan + 22-state composition + `StructuralIndex` emission completes in **`3,164 µs`** (`p95`: `3,213 µs`, **`138.28×`** vs Simple scalar, **`169.72×`** vs Wave 8 end-to-end).
2. **Differential Parity:**
   - All `22 × 32 = 704` admitted state × tricky-block combinations and `24` real compiler `.spl` files passed with **0 mismatches** across `output_state`, `fallback_bits`, `canonical_usable`, and `StructuralIndex` `positions`/`kinds`.
