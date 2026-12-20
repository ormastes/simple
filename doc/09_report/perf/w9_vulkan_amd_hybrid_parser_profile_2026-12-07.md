# Wave 9 AMD/Portable Vulkan Hybrid Lexical Parser Profile & Crossover Report — 2026-12-07

**Lane:** `W9-VULKAN-AMD` (`work/perf-w9-vulkan-amd-parser-20261207`)  
**Base:** `origin/release/1.0.0` (`cc0b1decba6`)  
**Qualification Scope:** **`functional-non-amd-vulkan`** (host Linux `aarch64` **NVIDIA GB10** `wave32` + **Mesa `llvmpipe`** `portable`); **physical AMD RDNA2/3/4 silicon timing = `pending-physical-amd-qualification`** (no physical AMD GPU on this host).  
**Provider DSO:** `build/bootstrap/vulkan-lexical/libsimple_vulkan_lexical_provider_v1.so` (zero `<vulkan/vulkan.h>`, zero `.init_array`/`.ctors` in object, zero TLS, `dlopen("libvulkan.so.1")`)  
**Specs:**
- [vulkan_amd_parser_contract_spec.spl](../../../test/01_unit/compiler/frontend/vulkan_amd_parser_contract_spec.spl) (`8/8` PASS)
- [vulkan_hybrid_parser_parity_spec.spl](../../../test/02_integration/compiler/vulkan_hybrid_parser_parity_spec.spl) (`5/5` PASS on live NVIDIA GB10 `wave32` + Mesa `llvmpipe` `portable`)
- [vulkan_hybrid_parser_parity_spec.md](../../06_spec/02_integration/compiler/vulkan_hybrid_parser_parity_spec.md)

---

## 1. Architecture & Shared Base Parser Integration

1. **Three Validated GLSL 450 / Vulkan 1.3 SPIR-V Compute Shaders:**
   - `lexical_vulkan_wave32.comp`: `local_size_x = 128` (4 Wave32 subgroups/workgroup, 1×32B block per subgroup, `subgroupBallot(...).x`), tail bytes past `file_end` strictly masked to `0`.
   - `lexical_vulkan_wave64.comp`: AMD GCN/CDNA Wave64 shader (`local_size_x = 128`, 2 Wave64 subgroups/workgroup, 2×32B blocks per subgroup: lanes `0..31` -> `ballot.x` for even block, lanes `32..63` -> `ballot.y` for odd block, clean suppression of inactive odd block when `block_id >= total_blocks`).
   - `lexical_vulkan_portable.comp`: Subgroup-size-agnostic Vulkan 1.1+ shader (1 invocation per 32B block, verified on `llvmpipe` `subgroupSize = 4`).
   - All 3 compile cleanly with `glslangValidator -V --target-env vulkan1.3`, validate with `spirv-val --target-env vulkan1.3`, and embed into `lexical_vulkan_spirv_embedded.h` via `scripts/bootstrap/build-vulkan-lexical-provider.shs`.
2. **Zero-SDK C11 Vulkan 1.3 Provider (`src/runtime/providers/vulkan/lexical_vulkan_provider_v1.{h,c}`):**
   - Loads `libvulkan.so.1` / `vulkan-1.dll` dynamically with minimal inline C11 Vulkan 1.3 ABI definitions, dedicated non-graphics `VK_QUEUE_COMPUTE_BIT` selection, `VK_EXT_subgroup_size_control`, `VkPipelineCache`, `VkQueryPool` GPU timestamps, persistent mapped ReBAR (`DEVICE_LOCAL | HOST_VISIBLE | HOST_COHERENT` > 256 MiB -> `rebar-direct`) vs `staged-copy` (`vkCmdCopyBuffer`), `SIMPLE_VULKAN_DEVICE_INDEX`, and `force_unavailable` seam.
   - Pure selector `simple_vulkan_lexical_select_plan` verified for synthetic AMD `0x1002` RDNA3 (`wave32` + `rebar-direct`), synthetic AMD `0x1002` GCN (`wave64` + `staged-copy`), live NVIDIA GB10 (`0x10de`, `wave32` + `rebar-direct`), and live Mesa `llvmpipe` (`0x10005`, `portable` + `rebar-direct`).
3. **Shared Base Parser Binding (`src/lib/nogc_async_mut/structural/parse/lexical_vulkan_provider_v1.spl`):**
   - Shares the exact `simple_common` + `simple_nogc_async_mut` contracts (`ParseDialect`, `ParseRequest`, `ParseResult`, `ParseRuntime`, `parse_request_cpu_reference`, `parse_results_equal`, `SourceSnapshot`, `StructuralIndex`, `FallbackPolicy`, `LexicalCandidateMasksV1`, `LexicalAdvisoryProviderOfferV1`, `lexical_advisory_scan_v1`).
   - Zero `libvulkan` `dlopen` probes below `min_gpu_bytes` or under `CpuReference`; fail-closed `RequiredModeUnavailable` under `RequireRequested`; truthful receipts (`vendor_id`, `driver_id`, `subgroup_size`, `variant`, `transfer_mode`).

---

## 2. Paired 31-Sample Host Sweep (`4 KiB` – `16 MiB` Real `.spl` Corpus) — `functional-non-amd-vulkan`

Corpus: `2,973` tracked `.spl` files under `src/compiler/` (`43,000,435` total bytes) concatenated into multi-file batches, `3` warmups + `31` paired samples per size (`11` samples on `llvmpipe` for `>= 4 MiB`). Bit-exact parity (`0` block/word mismatches across all 9 masks, `byte_count`, `structural_count`, and `file_idx`) verified at every size on **both** NVIDIA GB10 (`wave32`, `rebar-direct`) and Mesa `llvmpipe` (`portable`, `rebar-direct`).

### 2.1 Candidate-Mask Classification Kernel: C Scalar vs NVIDIA GB10 Vulkan Wave32 vs Mesa `llvmpipe` Portable

| Batch Size | Files | 32B Blocks | C Scalar `p50` (`p95`) | C GB/s | GB10 Cold | GB10 `H2D` `p50` | GB10 `Kernel` `p50` | GB10 `D2H` `p50` | GB10 `Sync` `p50` | GB10 Warm `p50` (`p95`) | GB10 GB/s | Speedup vs C (`p50`) | `llvmpipe` `p50` (`p95`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4 KiB` | 1 | 128 | `6 µs` (`7 µs`) | 0.68 | `391,443 µs` | `1 µs` | `4 µs` | `2 µs` | `32 µs` | `43 µs` (`46 µs`) | 0.10 | **`0.14×` (CPU faster)** | `441 µs` (`3,717 µs`) |
| `16 KiB` | 2 | 513 | `33 µs` (`37 µs`) | 0.50 | `330,286 µs` | `1 µs` | `4 µs` | `4 µs` | `35 µs` | `48 µs` (`58 µs`) | 0.34 | **`0.69×` (CPU faster)** | `520 µs` (`1,101 µs`) |
| `64 KiB` | 8 | 2,051 | `55 µs` (`65 µs`) | 1.19 | `287,845 µs` | `1 µs` | `6 µs` | `5 µs` | `34 µs` | `49 µs` (`51 µs`) | 1.34 | **`1.12×` (GPU faster)** | `584 µs` (`3,267 µs`) |
| `256 KiB` | 44 | 8,213 | `307 µs` (`324 µs`) | 0.85 | `284,701 µs` | `3 µs` | `12 µs` | `19 µs` | `35 µs` | `73 µs` (`145 µs`) | 3.59 | **`4.21×` (GPU faster)** | `1,285 µs` (`4,406 µs`) |
| `1 MiB` | 137 | 32,835 | `2,451 µs` (`2,476 µs`) | 0.43 | `300,530 µs` | `40 µs` | `30 µs` | `138 µs` | `57 µs` | `295 µs` (`382 µs`) | 3.55 | **`8.31×` (GPU faster)** | `3,474 µs` (`6,242 µs`) |
| `4 MiB` | 447 | 131,288 | `9,579 µs` (`9,959 µs`) | 0.44 | `335,858 µs` | `182 µs` | `106 µs` | `489 µs` | `83 µs` | `913 µs` (`983 µs`) | 4.59 | **`10.49×` (GPU faster)** | `11,973 µs` (`20,301 µs`) |
| `16 MiB` | 1,301 | 524,923 | `20,047 µs` (`37,854 µs`) | 0.84 | `310,252 µs` | `704 µs` | `408 µs` | `1,822 µs` | `92 µs` | `3,055 µs` (`3,577 µs`) | 5.49 | **`6.56×` (GPU faster)** | `37,889 µs` (`44,245 µs`) |

### 2.2 Simple Cranelift JIT WFFI Raw Dispatch (`vulkan_hybrid_scan_raw_bench_v1`)

Measured via `/home/yoon/dev/simple/bin/simple run` (`SIMPLE_LIB=src`) calling `simple_vulkan_cpu_lexical_scan_batch_c` vs `simple_vulkan_lexical_scan_batch` (NVIDIA GB10 `wave32`, `3` warmups, `31` samples):

| Batch Size | Files | C Scalar via WFFI `p50` (`p95`) | GB10 Vulkan Warm via WFFI `p50` (`p95`) | Speedup (`p50`) |
|---|---:|---:|---:|---:|
| `4 KiB` | 1 | `7 µs` (`8 µs`) | `44 µs` (`51 µs`) | `0.16×` |
| `16 KiB` | 1 | `34 µs` (`39 µs`) | `52 µs` (`154 µs`) | `0.65×` |
| `64 KiB` | 4 | `145 µs` (`152 µs`) | `59 µs` (`64 µs`) | `2.46×` |
| `256 KiB` | 16 | `586 µs` (`591 µs`) | `90 µs` (`102 µs`) | `6.51×` |
| `1 MiB` | 64 | `2,361 µs` (`2,368 µs`) | `258 µs` (`299 µs`) | `9.15×` |
| `4 MiB` | 256 | `9,390 µs` (`9,409 µs`) | `980 µs` (`1,092 µs`) | `9.58×` |
| `16 MiB` | 1,024 | `37,531 µs` (`37,631 µs`) | `3,389 µs` (`3,632 µs`) | `11.07×` |

---

## 3. Fine-Grained Crossover Point on NVIDIA GB10 (`functional-non-amd-vulkan`)

Fine-grained 31-sample sweep across `16 KiB` – `128 KiB` (`simple_vulkan_cpu_lexical_scan_batch_c` vs warm resident `simple_vulkan_lexical_scan_batch` on NVIDIA GB10):

| Batch Size | Bytes | C Scalar `p50` | GB10 Vulkan Warm `p50` | Speedup | Winner |
|---|---:|---:|---:|---:|---|
| `16 KiB` | 16,384 | `33 µs` | `48 µs` | `0.69×` | CPU |
| `24 KiB` | 24,576 | `16 µs` | `42 µs` | `0.38×` | CPU |
| `32 KiB` | 32,768 | `22 µs` | `44 µs` | `0.50×` | CPU |
| `40 KiB` | 40,960 | `29 µs` | `45 µs` | `0.64×` | CPU |
| `48 KiB` | 49,152 | `34 µs` | `47 µs` | `0.72×` | CPU |
| `56 KiB` | 57,344 | `42 µs` | `48 µs` | `0.88×` | CPU |
| **`64 KiB`** | **65,536** | **`55 µs`** | **`49 µs`** | **`1.12×`** | **Vulkan GPU (Crossover)** |
| `96 KiB` | 98,304 | `228 µs` | `71 µs` | `3.21×` | Vulkan GPU |
| `128 KiB` | 131,072 | `186 µs` | `74 µs` | `2.51×` | Vulkan GPU |

---

## 4. Honest Hardware Qualification & Conclusions

1. **Qualification Status (`functional-non-amd-vulkan` vs `pending-physical-amd-qualification`):**
   - Live Vulkan 1.3 execution, SPIR-V 1.3+ shader validation, ReBAR persistent mapping, `VK_EXT_subgroup_size_control`, and bit-exact 9-mask / 22-state / `ParseResult` / `StructuralIndex` parity are **verified live** on NVIDIA GB10 (`wave32`) and Mesa `llvmpipe` (`portable`).
   - `lexical_vulkan_wave64.comp` is compiled and `spirv-val`-validated, and `simple_vulkan_lexical_select_plan` is unit-verified for synthetic AMD `0x1002` RDNA3 (`wave32` + `rebar-direct`) and AMD GCN (`wave64` + `staged-copy`); **physical AMD RDNA2/3/4 silicon throughput and crossover thresholds remain `pending-physical-amd-qualification`**.
2. **NVIDIA GB10 Vulkan Crossover (`~64 KiB`, `65,536 bytes`):**
   - Vulkan command-pool reset + queue submit + fence wait imposes a `~32–35 µs` warm `sync_us` floor (vs `~21 µs` on CUDA Driver API), placing the warm Vulkan crossover at **`64 KiB`** (`49 µs` vs `55 µs`, `1.12×`) and scaling to **`5.49 GB/s` (`6.56×`–`10.49×` vs C scalar, `11.07×` via WFFI)** at `4 MiB`–`16 MiB`.
   - Cold Vulkan instance/device/pipeline initialization costs `~285–391 ms`, reinforcing the zero-probe `min_gpu_bytes` bypass on small and incremental builds.
