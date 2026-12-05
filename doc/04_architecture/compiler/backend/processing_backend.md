<!-- codex-architecture -->
# Processing Backend Architecture

## SimpleOS QEMU and Adreno port composition (2026-08-02)

SimpleOS guest processing composes backend-neutral `ProcessingDevicePort`
adapters below canonical `ProcessingIr`. The QEMU guest probe uses
`CudaHostOffloadAdapter` or `VulkanHostOffloadAdapter` over ivshmem; both retain
their real backend code and require correlated device-origin receipts.
Rendering selection remains independent.

UNO Q uses `AdrenoTurnipAdapter` at the Vulkan device boundary. It shares
Vulkan semantics and evidence policy but not QEMU transport code, and remains
blocked from `simpleos-native` promotion until firmware, MMU/cache, queue,
fence, and device-readback owners exist.

**Date:** 2026-06-14 (reconciled 2026-12-02 for STile / SDN producer selection)
**Status:** Partial — validated `FillU32` vertical slice and host-neutral STile CPU/admission lanes implemented; GB10 Linux / Vulkan device parity (`TL2-H`) deferred to device qualification
**Scope:** Portable compute, STile, draw, tensor, RV64 vector, and FPGA soft-accelerator backend lane.

## 2026-12-02 STile and Processing Execution V1 reconciliation

Tile operations (`ProcessingTileGemmIr`, `TileRegion`) sit beside `ProcessingIr`
(`src/lib/common/processing/tile_ir.spl`, `tile_contracts.spl`, `tile_validation.spl`,
`tile_layout.spl`) and are prepared/submitted through `ConfiguredSosixProcessingExecutor`
(`src/lib/gc_async_mut/processing/configured_sosix.spl`) and `PreparedProcessingPlan`
(`prepared_backend.spl`) over `std.common.contracts.sosix.processing_execution_v1`.

- **SDN producer & backend selection:** `config/var.sdn` and `variants/__init__.spl` own `processing.backend` and `processing.producer` (`native | cutlass_aot | tilelang`). Missing toolchain locks or missing provider capabilities fail closed before submission (`SPL-PROVIDER-ABI-001`).
- **Capability negotiation & planner isolation:** `contracts_v1.spl` and `target_codegen_profile_v1.spl` model `tile.f16_gemm`, `tile.cooperative_matrix`, and `tile.async_copy` as negotiated required/preferred facts; `environment_variant_build_planner_v1.spl` admits explicit output targets independently of build-host capabilities.
- **Typed SFFI admission:** `src/lib/nogc_sync_mut/sffi/tile_aot.spl` owns the typed `rt_tile_aot_gemm_*` struct-pointer extern declarations and pre-mapping signed ABI admission gate; native CUTLASS/TileLang execution remains GB10 Linux AArch64 only, and `TL2-H` (`tile_provider_parity_spec.spl`) device parity remains deferred to GB10 Linux / Vulkan hardware lanes.

## Bottom Line

Simple already has the software-side pieces needed to build a portable
processing backend: CUDA and Vulkan runtime hooks, generated GPU examples,
deep-learning tensor paths, RISC-V cross targets, MDSOC architecture structure,
and a conservative VHDL backend. This is not yet a real RISC-V64 Adreno/Mali-like
GPGPU implementation. Treat the current repository as the base for one:

```text
Simple source
  @kernel / @simd / @vulkan_kernel / @draw / @matops
        |
Processing IR
        |
Backends
  Vulkan/SPIR-V       -> Adreno/Mali/desktop GPU
  CUDA                -> NVIDIA
  LLVM RV64GCV        -> RISC-V64 vector CPU / accelerator
  VHDL/RTL            -> FPGA soft-GPGPU / matmul engine
  CPU fallback        -> correctness oracle and tests
```

## Current State

| Area | Existing repo evidence | Design consequence |
|------|------------------------|--------------------|
| CUDA/Vulkan runtime | `src/compiler_rust/runtime/src/cuda_runtime.rs`, `src/compiler_rust/runtime/src/value/gpu_vulkan/`, `src/compiler_rust/compiler/src/interpreter_extern/gpu.rs` | Reuse runtime handles and fail-closed backend diagnostics. |
| Vulkan compute examples | `src/compiler_rust/lib/std/examples/graphics/vulkan/` | Keep Vulkan/SPIR-V as the first real GPU target. |
| GPU guides | `doc/07_guide/compiler/backends/gpu_programming.md`, `doc/07_guide/lib/gpu_3d/gpu_api.md` | Layer processing below current `std.gpu` and graphics guides. |
| Deep-learning tensors | `doc/07_guide/deep_learning/deep_learning.md`, `src/compiler_rust/runtime/src/value/sffi/pytorch/` | Expose high-level matops above raw kernels. |
| RV64 targets | `doc/04_architecture/hardware/riscv/`, `src/runtime/startup/linux/riscv64/` | Add RV64GCV as a vector backend before soft-GPGPU hardware. |
| VHDL subset | `doc/04_architecture/hardware/vhdl/vhdl_hardware_subset_contract.md` | Start with explicit blocks, not general HLS. |
| MDSOC | `src/compiler/85.mdsoc/`, `doc/04_architecture/compiler/mdsoc/` | Model processing as a capability capsule with strict ownership. |

## To-Be Layer List

```text
src/lib/processing/                         public Simple processing API
src/compiler/00.common/processing/          shared IR contracts and diagnostics
src/compiler/50.mir/processing/             MIR-to-ProcessingIR bridge
src/compiler/70.backend/backend/processing/ backend selection and lowering
src/compiler/70.backend/backend/processing/vulkan/
src/compiler/70.backend/backend/processing/cuda/
src/compiler/70.backend/backend/processing/rv64/
src/compiler/70.backend/backend/processing/vhdl/
src/runtime/processing/                     CPU/Vulkan/CUDA/device scheduling
src/os/driver/gpu/simplegpu/                MMIO, queues, DMA, fences
src/hw/simplegpu64/                         RTL/VHDL soft-GPGPU blocks
```

Tree-private ownership is the default. Common processing contracts belong under
`src/compiler/00.common/processing/`. Backends may consume the common IR but must
not depend on each other's private lowering internals.

## Processing API Shape

The core abstraction is a configuration-backed processing executor, not source-level vendor preference:

```simple:skip
# Backend and producer selection live in config/var.sdn (`processing.backend`, `processing.producer`),
# never in portable .spl kernel or application source.
val executor = ConfiguredSosixProcessingExecutor.open(
    session, processing_selected_backend(), slot_index
)?
val a = gpu.matrix_f16_bits(a_bits, m, k)
val b = gpu.matrix_f16_bits(b_bits, k, n)
val ticket = gpu.gemm(executor, left: a, right: b, relu: false, tile_rows: 16, tile_cols: 16, inner_step: 16)?
val done = executor.take_result(ticket)?
```

*(Historical 2026-06-14 sketch `processing.Device.select(prefer: [...])` is superseded by SDN variant selection.)*

## Processing IR Contract

The executable v2 boundary is
`src/lib/common/processing/{processing_ir,backend_contract}.spl`. Producers
submit `ProcessingIr`; routing returns `ProcessingBackendArtifact`,
`ProcessingCompileEvidence`, and `ProcessingDeviceReadbackEvidence` for a
`ProcessingBackendTarget`. No backend-specific renderer API crosses this
boundary.

`FillRectU32` is row-major with explicit stride and half-open bounds. Operation,
target, value, count, dimensions, stride, and every rectangle coordinate are
part of the semantic key. Compiler, validator, ABI, driver, and device identity
are additional native cache dimensions. Only immutable source/binary artifacts
may be cached; buffers, pipelines, fences, handles, and readback authority stay
transient and backend-owned.

Startup probes report capability only. The hot path validates IR and artifact
identity, submits through the native owner, waits for known completion, captures
typed device readback, and compares it with the CPU oracle. Unsupported
semantics, compiler/validator failure, unknown completion, CPU fallback, missing
device identity, or non-device readback fail closed. External compilation and
repository scans are cold-path operations and forbidden per dispatch.

Operational targets are warm artifact selection below 1 ms and less than 4 MiB
additional steady-state RSS excluding driver-owned allocations.

ProcessingIR is separate from ordinary MIR and only accepts GPU-safe operations:

- Kernel metadata: grid, local size, subgroup size, arguments, resources.
- Memory operations: global, local, constant, image, and DMA copy.
- Control: `if`, static loops, barriers, subgroup barriers, predicated select.
- Math: integer ops, f32/f16/bf16 add/mul/fma, dot, MMA, approximate functions.
- Draw: fill, line, triangle, blend, tile store.
- Tensor: GEMM, conv2d, softmax, layernorm, attention, reduce, scan.

Reject heap allocation, GC, unbounded loops, virtual dispatch, closures, host
pointers, exceptions, ordinary async, unknown aliasing, and recursion. This
matches the current VHDL policy: explicit subset, explicit diagnostics, and no
hidden runtime lowering.

## simplegpu64 Capsule

```text
simplegpu64
  host: MMIO, command ring, descriptor tables, DMA, later IOMMU
  command: RV64IMAC control core, queue scheduler, fences, context state
  clusters: SIMT front end, warp scheduler, scalar lane, vector ALUs
  math: FP32, FP16, BF16, INT8/INT4 dot, tensor/MMA tile unit
  memory: local SRAM, L1 per cluster, shared L2, coalescer, global DMA
  draw: tile binning, triangle setup, raster, blend/writeback
  debug: counters, trace buffer, queue timeline, kernel event records
```

Do not build a normal RV64 CPU and call it a GPU. Use RV64 for command/control
and add SIMT, tensor, tile-local SRAM, barriers, atomics, and coalesced memory
around it. Adreno and Mali are inspiration for tile rendering and unified
shader/compute clusters; Vulkan/SPIR-V remains the compatibility path for real
mobile and desktop GPUs.

## MDSOC Visibility Matrix

| Raw layer | Common processing node | Public to parent | Public to next layer |
|-----------|------------------------|------------------|----------------------|
| `src/lib/processing` | Device, buffer, queue, fence, kernel handles | `std.processing.*` | Compiler sees typed kernel/resource metadata only. |
| `src/compiler/50.mir/processing` | ProcessingIR builder diagnostics | MIR bridge APIs | Backend sees validated ProcessingIR only. |
| `src/compiler/70.backend/backend/processing` | Backend capability records | Processing backend facade | Runtime sees compiled artifact descriptors only. |
| `src/runtime/processing` | Device events and memory handles | Runtime facade | Driver sees MMIO/DMA packets only. |
| `src/os/driver/gpu/simplegpu` | Queue packet ABI | Driver capsule | Hardware sees packet/register ABI only. |
| `src/hw/simplegpu64` | RTL entity contracts | Simulation and synthesis targets | No upward source dependency. |

## Build Stages

1. Define ProcessingIR plus CPU golden backend.
2. Lower `@kernel` and `@vulkan_kernel` to Vulkan/SPIR-V.
3. Add `std.processing` buffers, queues, fences, and events.
4. Add matops: tiled GEMM, reduce, softmax, layernorm.
5. Add draw primitives: fill, line, rect, blend, image blur.
6. Add LLVM RV64GCV vector backend.
7. Add fixed-function VHDL GEMM/reduce/blend blocks.
8. Add full `simplegpu64` SIMT soft-GPGPU after software behavior is stable.

## Acceptance Lane

Start with small deterministic tests:

- `vector_add`
- `saxpy`
- `reduce_sum`
- `matmul_tile`
- `image_blur`
- `fill_rect`
- `alpha_blend`

Every hardware feature must have a CPU oracle and a Vulkan or RV64 software
counterpart before FPGA or SIMT lowering is treated as complete.
