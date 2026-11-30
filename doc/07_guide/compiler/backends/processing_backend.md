# Processing Backend Guide

## 2026-10-11 variation integration

Use the [current Item 5 owner map](../../../05_design/compiler/perf/item5_shared_provider_interfaces_2026-10-09.md#2026-10-11-variation-and-sosix-integration). Existing portable-compute targets include CUDA/HIP/OpenCL/Metal/WebGPU while Vulkan/SPIR-V also has a separate route; metadata reconciliation is pending, not a reason to add a third planner.

Share operation semantics, legality and resource plans; retain API-specific emitters and synchronization. Compile-facet artifacts and runtime device sessions have separate admission/evidence. Generating PTX, SPIR-V or MSL does not establish device execution. Existing environment/SOSIX resource owners govern binding and retirement; do not duplicate a renderer/tensor scheduler or device manager to integrate a backend.

**Status:** Partial — `FillU32` CPU/Vulkan slice available

The processing backend is the planned portable compute layer underneath
`std.gpu`, draw APIs, and ML matops. It should use the current CUDA/Vulkan
runtime hooks, RISC-V cross targets, and conservative VHDL backend without
pretending that the repository already contains a full RISC-V64 mobile-style
GPGPU.

## Target Stack

```text
Simple source
  @kernel / @simd / @vulkan_kernel / @draw / @matops   (@simd: CPU SIMD; cooperative GPU SIMT inside a gpu.tiles domain)
        |
ProcessingIR
        |
CPU reference | Vulkan/SPIR-V | CUDA | LLVM RV64GCV | VHDL/RTL | simplegpu64
```

Use CPU first as the correctness oracle. Use Vulkan/SPIR-V first for real
Adreno, Mali, and desktop GPUs. Use RV64GCV for vector CPU or accelerator mode.
Use VHDL/RTL only for explicit hardware blocks such as GEMM, reductions, DMA,
queues, and blending.

## API Direction

Prefer a device-neutral API:

```simple:skip
val dev = processing.Device.select(
    kind: "auto",
    prefer: ["vulkan", "simplegpu", "cuda", "rv64v", "cpu"]
)
val q = dev.queue()
val a = dev.buffer<f16>(m * k)
val b = dev.buffer<f16>(k * n)
val c = dev.buffer<f16>(m * n)
q.dispatch(matmul_tile, grid: (ceil(m, 16), ceil(n, 16), 1),
    local: (16, 16, 1), args: (a, b, c, m, n, k))
q.wait()
```

## Kernel Subset

Processing kernels may use explicit buffers, local/tile memory, static loops,
barriers, subgroup operations, fixed-shape math, draw primitives, and tensor
ops. They must reject heap allocation, GC, unbounded loops, host pointers,
closures, virtual dispatch, exceptions, ordinary async, unknown aliasing, and
unsupported recursion.

## Implementation Order

1. ProcessingIR and CPU golden backend.
2. Vulkan/SPIR-V lowering for `@kernel` and `@vulkan_kernel`.
3. `std.processing` device, buffer, queue, fence, and event APIs.
4. Matops: GEMM, reduce, softmax, layernorm, attention.
5. Draw compute primitives: fill, line, rect, blend, image blur.
6. LLVM RV64GCV lowering.
7. VHDL fixed-function blocks for GEMM, reduce, blend, queue, and DMA.
8. `simplegpu64` SIMT soft-GPGPU.

## Verification

Every new backend lane needs the same golden scenarios:

- vector add
- saxpy
- reduction
- tiled matmul
- image blur
- fill rect
- alpha blend

Hardware work is not complete until CPU oracle output, software backend output,
and RTL/simulation output agree for the same inputs.

Architecture: `doc/04_architecture/compiler/backend/processing_backend.md`.
