# Carbon Plan — Hybrid GPU Frontend (CUDA & AMD Vulkan) and Portable Cross-ISA SIMD

**Date:** 2026-12-07 KST  
**Branch Base:** `origin/release/1.0.0`  
**Detail Design & Architecture Specification:** [gpu_frontend_and_portable_simd_plan_2026-12-07.md](../../../05_design/compiler/frontend/gpu_frontend_and_portable_simd_plan_2026-12-07.md)  
**Shared CPU/GPU Parser Interface Contract:** [gpu_parser_cpu_shared_interface_carbon_design_v1.md](../../../05_design/compiler/frontend/gpu_parser_cpu_shared_interface_carbon_design_v1.md)  
**Wave 4–8 Carbon Ledger:** [carbon_wave4_gap_and_architecture_ledger_2026-12-07.md](../../../09_report/perf/carbon_wave4_gap_and_architecture_ledger_2026-12-07.md)  
**Cross-ISA SIMD x86/RISC-V Companion Plan:** [simd_x86_riscv_carbon_plan_2026-12-07.md](../perf/simd_x86_riscv_carbon_plan_2026-12-07.md)

---

## 1. Carbon DOD Invariants

1. **Pack ABI & Version Monotonicity (`config/build/carbon_lib_packs.sdn`):**
   - Every PR extending a library pack's public API MUST pass `sh scripts/build/build-carbon-libs.shs --check-versions` cleanly (`version_bump_required: 0`).
   - Private internal bodies and freestanding C provider DSOs require zero pack version bumps unless a `.spl` public struct/fn/enum in the pack changes signature or adds public fields (`compiler_mir 1.2.0 -> 1.3.0` for `W7-COMP`).
2. **Zero Compiler Slowdown & Slim-Core Isolation:**
   - Default tiny/warm SCV/no-op paths MUST execute **zero** GPU `dlopen` probes, zero GPU IPC, and zero extra whole-module AST/MIR scans.
   - Untapped functions in compiler `@simd` lowering hit an O(1) early return (`if not self.has_simd_tag_funcs: return ""`).
   - Heavy SIMD/GPU kernels live behind dynamic provider DSOs or CUDA/Vulkan driver SFFI boundaries so `CLI_MAIN_CLOSURE_CEILING` and `DEFAULT_COMPOSITION_CLOSURE_CEILING` never regress.
3. **Zero Static Constructors, Zero TLS, Honest Placement Receipts:**
   - Every C/CUDA/Vulkan provider object compiles cleanly with zero `.init_array`, `.ctors`, `.CRT$X*`, `.tdata`, `.tbss`, `.tls$`, or ELF/COFF TLS entries.
   - Any request (`on`, `hybrid`, `resident`, `auto`) that falls back to CPU/SIMD MUST emit an honest CPU/SIMD `OffloadDecision` receipt and non-empty `fallback_reason`.
4. **Honest Cross-Target Qualification:**
   - Emulation (`qemu-x86_64`, `qemu-riscv64`) and non-AMD Vulkan / Lavapipe verify **functional parity and ISA encoding**, NEVER physical silicon speed defaults.
   - Missing toolchains/emulators (`wine` on ARM64 Linux, physical AMD GPU on NVIDIA GB10 host) stay explicitly marked `unavailable` / `pending-physical-amd-qualification`.

---

## 2. Landed vs Active Execution Waves

| Wave / Lane | Target / Scope | Status | Primary Evidence |
|---|---|---|---|
| `W6-A` (`#15174`), `W6-B` (`#15177`), `W6-C` (`#15175`), `W6-D` (`#15211`) | `.data.rel.ro*` SMF HTTP (`149,086 req/s`), PureDB Prepared-SQL + WAL (`105 µs`), Minimal `exit` ELF (`3,816 B` < C), `TODO 759` BCE + HTTP scratch reuse (`48,835.5 req/s`, `+0 kB` `VmHWM`) | **MERGED** | Carbon ledger & perf reports under `doc/09_report/perf/` |
| `W7-RVV` (`#15179`) | RISC-V Linux `rv64gcv` RVV 1.0 `text_level_kernels.c`, `http_rvv.c`, `bitmap_rvv.c` | **MERGED** | Live `qemu-riscv64` `vlen=128/256/512/1024` (`151,341` checks each) |
| `W7-X86` (`#15181`) | x86-64 Linux ELF + Windows COFF/PE `.dll` SSE2/AVX2/AVX-512 HTTP, Bitmap, Engine2D + `rt_simd_has_rvv()` | **MERGED** | Live `qemu-x86_64` (`qemu64`/`Haswell`/`max`), `llvm-readobj`/`llvm-objdump` |
| `W7-COMP` (`#15183`) | Zero-overhead `@simd` / `@simd(enable, prefer_scalable)` / `@simd(disable)` HIR→MIR→LLVM metadata | **MERGED** | `opt`/`llc` (`x86_64` Linux/MSVC + `riscv64 +v`), `0 B` non-`@simd` IR bloat |
| `W7-STDLIB` (`#15216`) | Zero-app-code-change DB (`pure_database.spl` `9.36×`, `index.spl` `4.69×`) & HTTP (`parser.spl` `>= 1 KiB` `2.10×`, `550 B` `1.00×–1.06×`) SIMD wiring | **MERGED** | `simd_zero_app_change_db_http_spec` `4/4` PASS + `< 1 KiB` non-regression |
| `W8-LEX-SIMD` (`#15195`) | Cross-ISA 9-mask lexical span kernel (`NEON` `3.41×`, `SSE2`/`AVX2`/`AVX-512BW`/`RVV 1.0`, `< 64 B` bypass) + `lexical_simd_provider_v1.spl` | **MERGED** | Live `qemu-x86_64`, `qemu-riscv64`, Windows COFF, ARM64 NEON parity |
| `W8-GPU-PARSER` (`#15197`) | Hybrid CUDA Driver API warp-ballot lexical scanner (`lexical_gpu_kernel.cu`) + `gpu_hybrid_scanner_v1.spl` | **MERGED** | Live NVIDIA GB10 differential parity + `40 KiB` crossover (`5.63×` at `1 MiB`) |
| `W9-NATIVE-COMPOSE` (`#15235`, `3d7e2ac1b1f`) | Native C11 22-state lexical prefix composition + `StructuralIndex` emission (`lexical_state_compose.{h,c}` + `lexical_native_compose_v1.spl`, zero Rust) | **MERGED** | `1 MiB` compose `437,518 µs -> 3,215 µs` (`136.09×`), CUDA+Native `2,914 µs` (`150.14×`), raw WFFI `3,164 µs` (`138.28×` vs scalar / `169.72×` vs Wave 8); `lexical_native_compose_parity_spec` `5/5` PASS |
| `W9-VULKAN-AMD` (`#15238`, `c103f106d4e`) | **AMD/Portable Vulkan 1.3 + SPIR-V 1.5 hybrid lexical scanner (`wave32`/`wave64`/`portable`, `dlopen("libvulkan.so.1")`, zero Rust)** | **MERGED (`V0`/`V1`); `V2` Open** | **`functional-non-amd-vulkan`** (`vulkan_amd_parser_contract_spec` `8/8` PASS, `vulkan_hybrid_parser_parity_spec` `5/5` PASS on GB10 `64 KiB` crossover `1.12×` / `4 MiB` `10.49×` / `16 MiB` `6.56×` [`11.07×` WFFI] + `llvmpipe`); `V2` physical AMD RDNA2/3/4 **`pending-physical-amd-qualification`** |

---

## 3. AMD GPU Vulkan Compute Plan (`W9-VULKAN-AMD`)

### 3.1 Why Vulkan Compute (Not ROCm-Only) for AMD GPUs
- **Existing Repo Substrate:** Simple already owns production Vulkan SFFI and async session primitives in:
  - [`src/lib/gc_async_mut/gpu/engine2d/sffi_vulkan.spl`](../../../../src/lib/gc_async_mut/gpu/engine2d/sffi_vulkan.spl) (`vulkan_sffi_init`, `vulkan_sffi_compile_spirv`, `vulkan_sffi_selected_device_driver_identity`, `vulkan_sffi_selected_device_driver_identity_hash`, `vulkan_sffi_async_session_*`, fence/timeline quarantine)
  - [`src/lib/gc_async_mut/gpu_lane/vulkan_lane_session.spl`](../../../../src/lib/gc_async_mut/gpu_lane/vulkan_lane_session.spl)
  - [`src/compiler_rust/compiler/src/interpreter_extern/gpu_vulkan_async_ring.rs`](../../../../src/compiler_rust/compiler/src/interpreter_extern/gpu_vulkan_async_ring.rs)
- **Single-Artifact Cross-OS Reach:** Targeting **Vulkan 1.3 + SPIR-V 1.5** works uniformly on Linux **Mesa RADV** / **AMDGPU-PRO** and Windows **AMD Adrenalin (`vulkan-1.dll`)** without requiring ROCm/HIP SDKs on user machines. On GPU-less or non-Vulkan hosts, tiny/default builds never probe `libvulkan.so.1` / `vulkan-1.dll`.

### 3.2 Shared Lex/Structure Kernel ABI (CUDA <-> Vulkan Parity)
Both CUDA (`W8-GPU-PARSER`) and AMD Vulkan (`W9-VULKAN-AMD`) consume the exact same host-facing batch descriptor and emit the exact same per-32B-block output record so `gpu_hybrid_scanner_v1.spl` and `lexical_advisory_wrapper_v1.spl` verify identical semantics:

```text
Input Batch Descriptor (CPU -> Device):
  - concatenated source bytes: [u8] padded to 32-byte blocks per file
  - file span table: (file_id: u32, start_byte: u32, byte_len: u32, start_block: u32, block_count: u32)
  - invariant: each block belongs to strictly ONE file_id; tail lanes >= valid_bytes are zeroed

Per-Block Output Record (40 bytes / 10 x u32, Device -> CPU):
  [0] byte_count (1..32)        [5] newline ('\n')
  [1] single_quote ('\'')       [6] slash ('/')
  [2] double_quote ('"')        [7] star ('*')
  [3] backslash ('\\')          [8] braces ('{' | '}')
  [4] hash ('#')                [9] structural_delimiters ("()[]{}:,")
  + per-block popcount summary word for exclusive prefix-sum token compaction
```

### 3.3 AMD Wave32 / Wave64 Portability & SPIR-V 1.5 Shader Design
AMD GPUs execute compute shaders natively as **Wave32** (RDNA2/RDNA3/RDNA4 under RADV/Adrenalin when enabled) or **Wave64** (GCN, CDNA, or conservative Wave64 mode). The Vulkan compute shader (`src/runtime/providers/vulkan/lexical_vulkan_kernel.comp` -> `lexical_vulkan_kernel.spv` + `.spv.sha256`) handles both explicitly without warp-width assumptions:

| Property | AMD Wave32 Mode (Preferred for 32B Blocks) | AMD Wave64 Fallback Mode |
|---|---|---|
| Vulkan Extension / Query | `VK_EXT_subgroup_size_control`: request `requiredSubgroupSize = 32` when `minSubgroupSize <= 32 <= maxSubgroupSize` | Used automatically when `minSubgroupSize == 64` or `subgroup_size_control` unavailable |
| Local Workgroup Mapping | `[local_size_x = 128]` = `4` Wave32 subgroups per workgroup (`1` 32B block per subgroup) | `[local_size_x = 128]` = `2` Wave64 subgroups per workgroup (`2` 32B blocks per subgroup: lanes `0..31` use `subgroupBallot.x`, lanes `32..63` use `subgroupBallot.xy >> 32` via `uvec4`) |
| Ballot Extraction | `uvec4 b = subgroupBallot(cond);` -> mask is `b.x` (`uint32_t`) | Even block (`lane < 32`) -> `b.x`; Odd block (`lane >= 32`) -> `b.y` (`b` from single `subgroupBallot(cond)`) |
| Pipeline Cache Keying | `vulkan_sffi_selected_device_driver_identity_hash` + `vendorID (0x1002)` + `driverID` + `subgroupSize` + `.spv.sha256` | Same deterministic keying under `build/cache/vulkan_pipelines/` |

### 3.4 AMD Memory Placement, Async Queue & Receipts
1. **Queue Selection:** Prefer a dedicated `VK_QUEUE_COMPUTE_BIT` (non-graphics when available) compute queue with `VK_KHR_timeline_semaphore` for low-overhead submission and bounded overlapped H2D/compute/D2H pipelining.
2. **Memory Tiering (AMD ReBAR/SAM vs Discrete Staging):**
   - Query `VkPhysicalDeviceMemoryProperties`: when `DEVICE_LOCAL | HOST_VISIBLE | HOST_COHERENT` exceeds `256 MiB` (AMD Smart Access Memory / Resizable BAR), write dirty batch spans directly into persistent mapped staging-free device SSBOs and read compact `40 B / 32B` mask outputs directly, recording `transfer_mode = "amd-rebar-direct"`.
   - On non-ReBAR (`256 MiB` BAR) systems, maintain a preallocated ring of pinned `HOST_VISIBLE | HOST_COHERENT` staging buffers paired with `DEVICE_LOCAL` SSBOs (`vkCmdCopyBuffer`), recording `transfer_mode = "staged-copy"`.
3. **Placement Receipt & Guardrails:**
   - Record `vendor_id` (`0x1002` for AMD, `0x10DE` for NVIDIA, `0x8086` for Intel, `0x10005` for Mesa Lavapipe), `driver_id`, `subgroup_size`, `transfer_mode`, `queue_wait_us`, `h2d_us`, `kernel_us`, `d2h_us`, `sync_us`, and `compose_us`.
   - Enforce a static minimum dirty-byte bypass threshold (no Vulkan init on small builds; initialized `0` times on warm SCV/no-op hits and tiny single-file edits).

### 3.5 Staged Delivery & Acceptance Gates (`V0`–`V3`)

| Stage | Deliverable | Exit Acceptance Gate |
|---|---|---|
| **V0 — Shader & Contract** | **DONE (`#15238`):** `src/runtime/providers/vulkan/lexical_vulkan_{wave32,wave64,portable}.comp` + `lexical_vulkan_spirv_embedded.h` + `.spv.sha256` + `vulkan_amd_parser_contract_spec.spl` | **PASSED:** `glslangValidator -V --target-env vulkan1.3` + `spirv-val --target-env vulkan1.3` exit `0`; `8/8` PASS (Wave32, Wave64 `0x1002` selector, Portable). |
| **V1 — Vulkan Provider & Parity** | **DONE (`#15238`):** `lexical_vulkan_provider_v1.{h,c}` (zero-SDK C11) + `lexical_vulkan_provider_v1.spl` sharing `ParseRuntime`/`ParseResult`/`StructuralIndex` contracts | **PASSED (`functional-non-amd-vulkan`):** `5/5` PASS on live NVIDIA GB10 (`wave32`, `rebar-direct`) + Mesa `llvmpipe` (`portable`), `0` divergence blocks across 24 files, `0` `libvulkan` probes `< min_gpu_bytes`. |
| **V2 — Physical AMD Profiling** | **OPEN:** 30-block paired crossover suite on physical AMD RDNA2/3/4 (Linux RADV & Windows Adrenalin) sweeping `4 KiB..16 MiB` vs CPU SIMD (`SSE2`/`AVX2`/`NEON`), measuring cold vs warm session, ReBAR vs staged, and Wave32 vs Wave64. | **`pending-physical-amd-qualification`:** Empirical crossover recorded per GPU SKU in ledger; `auto` promoted ONLY where `>= 1.5x` median speedup at boundary, `>= 10%` end-to-end gain on large cohort, `<= 2%` p95 regression, and `0` regressions on tiny/SCV-hit builds. |
| **V3 — SOSIX Multi-Client Arbitration** | Unified SOSIX GPU lease manager arbitrating concurrent compiler workers over either CUDA (`W8-GPU-PARSER`) or Vulkan (`W9-VULKAN-AMD`) sessions with cancellation, watchdog timeout (`0xDEAD0000`), and idle-memory reclamation. | Concurrent build + interactive edit contention test PASS; clean recovery on cancellation/service restart. |

---

## 4. Verification Protocol for All Active & Planned Work

Every PR implementing any wave above MUST satisfy:
1. `sh scripts/build/build-carbon-libs.shs --check-versions --base "$(git merge-base origin/release/1.0.0 HEAD)"` -> **PASS** (`0` unbumped public ABI changes).
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` -> **PASS**.
3. `find doc/06_spec -name '*_spec.spl' | wc -l` == **`0`** (executable `.spl` specs stay under `test/`).
4. Zero stub assertions (`pass_todo`, `expect(true).to_equal(true)`) and revert any unintended `doc/06_spec/INDEX.md` diffs.
5. Honest hardware separation: QEMU (`qemu-x86_64`, `qemu-riscv64`) and Lavapipe/non-AMD Vulkan test **correctness & ISA/SPIR-V compliance**, while physical speed claims cite physical silicon measurements only.
