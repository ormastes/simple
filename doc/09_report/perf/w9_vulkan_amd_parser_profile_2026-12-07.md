# W9-VULKAN-AMD Physical Hardware Crossover Profile (2026-12-07)

- **Target Hardware**: `AMD Radeon(TM) 8065S Graphics` (Vulkan 1.4.349, Windows x86-64)
- **Toolchain**: `llvm-mingw-20260922-ucrt-x86_64` (`clang -std=c11 -O2`)
- **Provider DSO**: `build/bootstrap/gpu-lexical/libsimple_gpu_lexical_vulkan_provider_v1.dll` (zero Vulkan SDK headers; embedded SPIR-V 1.3 binary generated deterministically by `src/runtime/providers/vulkan/gen_lexical_vulkan_spv.c`, built by `scripts/bootstrap/build-gpu-vulkan-lexical-provider.shs`)
- **Runner**: `src/runtime/test/lexical_vulkan_amd_live_test.c` (`--bench` mode against `simple_cpu_lexical_scan_batch_c`)
- **Corpus**: Real `src/compiler/**/*.spl` source bytes (tiled cleanly to target batch sizes up to 16 MiB, verified `diffs=0` at every size)

## 1. Live Parity & Warm Session Summary

| Case | Files | Bytes | Blocks | Structural | Warm Reuse | `h2d_us` | `kern_us` | `d2h_us` | `total_us` | Diffs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `boundaries_cold` | 5 | 160 | 6 | 19 | 0 | 0 | 164 | 0 | 42535 | 0 |
| `boundaries_warm` | 5 | 160 | 6 | 19 | 1 | 0 | 2 | 0 | 100 | 0 |
| `empty_only` | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `compiler_spl_cold_or_grow` | 512 | 7297624 | 228293 | 336952 | 0 | 407 | 723 | 1500 | 7752 | 0 |
| `compiler_spl_warm` | 512 | 7297624 | 228293 | 336952 | 1 | 464 | 1356 | 1704 | 3727 | 0 |
| `post_force_restore_warm` | 5 | 160 | 6 | 19 | 1 | 0 | 935 | 0 | 1120 | 0 |

## 2. Crossover Benchmark (`4 KiB .. 16 MiB`, Steady Warm Buffers)

Each size was measured after a 16 MiB warm-up pass so persistent mapped Vulkan buffers were already at high-water mark (`warm_reuse=1`). Timings report the median across iterations.

| Batch Size | Iters | Vulkan `h2d_us` | Vulkan `kern_us` | Vulkan `d2h_us` | Vulkan `total_us` | CPU `simple_cpu_lexical_scan_batch_c` (`us`) | Speedup (`cpu / gpu`) | Parity Diffs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 KiB (4,096 B) | 15 | 0 | 24 | 0 | 43 | 4 | 0.09x | 0 |
| 16 KiB (16,384 B) | 15 | 10 | 26 | 0 | 57 | 24 | 0.42x | 0 |
| 64 KiB (65,536 B) | 15 | 26 | 28 | 2 | 76 | 106 | 1.39x | 0 |
| 256 KiB (262,144 B) | 9 | 36 | 55 | 8 | 136 | 426 | 3.13x | 0 |
| 1 MiB (1,048,576 B) | 9 | 85 | 151 | 37 | 357 | 1818 | 5.09x | 0 |
| 4 MiB (4,194,304 B) | 5 | 515 | 838 | 376 | 1680 | 7449 | 4.43x | 0 |
| 16 MiB (16,777,216 B) | 5 | 1575 | 1307 | 1528 | 4358 | 30200 | 6.93x | 0 |

## 3. Observations

1. **Crossover threshold**: Vulkan GPU lexical scanning overtakes the C scalar scanner between **16 KiB** (`0.42x`) and **64 KiB** (`1.39x`), reaching **3.13x** at **256 KiB**, **5.09x** at **1 MiB**, and **6.93x** at **16 MiB** (`30.20 ms` CPU -> `4.36 ms` Vulkan).
2. **`min_gpu_bytes` bypass alignment**: The scanner's `GPU_HYBRID_DEFAULT_MIN_BYTES_V1 = 16384` keeps sub-16 KiB batches on CPU with zero `dlopen` overhead (`0.09x–0.42x` region avoided).
3. **APU `HOST_CACHED_BIT` readback optimization**: Preferring `HOST_VISIBLE | HOST_COHERENT | HOST_CACHED` (`0x0E`) over write-combined `DEVICE_LOCAL | HOST_VISIBLE | HOST_COHERENT` (`0x07`) for `buf_out` readback avoids uncached CPU reads on Windows WDDM, keeping 7.3 MiB (`compiler_spl_warm`) `d2h` readback at `1704 us` (`3727 us` total) and 16 MiB `d2h` at `1528 us`.
