# Processing Backend Guide

## 2026-10-11 variation integration

Use the [current Item 5 owner map](../../../05_design/compiler/perf/item5_shared_provider_interfaces_2026-10-09.md#2026-10-11-variation-and-sosix-integration). Existing portable-compute targets include CUDA/HIP/OpenCL/Metal/WebGPU while Vulkan/SPIR-V also has a separate route; metadata reconciliation is pending, not a reason to add a third planner.

Share operation semantics, legality and resource plans; retain API-specific emitters and synchronization. Compile-facet artifacts and runtime device sessions have separate admission/evidence. Generating PTX, SPIR-V or MSL does not establish device execution. Existing environment/SOSIX resource owners govern binding and retirement; do not duplicate a renderer/tensor scheduler or device manager to integrate a backend.

**Status:** Partial — `FillU32` CPU/Vulkan slice and STile (`ProcessingTileGemmIr`) CPU reference + SDN/capability/SFFI admission available; GB10/CUDA and `TL2-H` (`tile_provider_parity_spec.spl`) device parity remain deferred to GB10 Linux / Vulkan device qualification.

## 2026-12-02 STile and configuration-backed producer reconciliation

Portable processing and STile (`std.gc_async_mut.gpu.tile`) keep backend and producer selection outside application/kernel `.spl` source:

- **Configuration authority (`config/var.sdn` + `variants/__init__.spl`):** `processing.backend` selects `cuda_hybrid|cuda_strict|vulkan_hybrid|vulkan_strict` (default `CpuReference` in `src/lib/gc_async_mut/processing/backend_selection.spl`); `processing.producer` selects `native|cutlass_aot|tilelang` (default `native` in `src/lib/gc_async_mut/processing/producer_selection.spl`).
- **Pre-submission admission (`configured_sosix.spl` + `prepared_backend.spl`):** `ConfiguredSosixProcessingExecutor` admits the configured backend and producer against `BackendProviderDescriptor` capabilities (`tile.route.cutlass_aot`, `tile.route.tilelang`, etc.) and required toolchain locks before submission. Missing lock or capability fails closed with `SPL-PROVIDER-ABI-001`.
- **Negotiated capability rows & host-independent planning:** `contracts_v1.spl` / `target_codegen_profile_v1.spl` negotiate `tile.f16_gemm`, `tile.cooperative_matrix`, and `tile.async_copy` with required vs preferred provenance; `environment_variant_build_planner_v1.spl` (`environment_variant_tile_producer_plan_v1`) admits explicit output targets independently of build-host capabilities.
- **Typed SFFI pre-mapping admission (`sffi/tile_aot.spl`):** `rt_tile_aot_gemm_*` struct-pointer signatures and Ed25519 signed deployments are verified before mapping on CPU (`ConfiguredSosixProcessingExecutor.admit_tile_aot_binding`). Execution of CUTLASS/TileLang AOT images remains **GB10 Linux AArch64 only**.

The processing backend is the portable compute layer underneath
`std.gpu`, draw APIs, and ML matops. It uses the current CUDA/Vulkan
runtime hooks, RISC-V cross targets, and conservative VHDL backend without
pretending that the repository already contains a full RISC-V64 mobile-style
GPGPU.

## Target Stack

```text
Simple source (backend-free portable kernel / library API)
  @kernel / @simd / @vulkan_kernel / @draw / @matops   (@simd: CPU SIMD; cooperative GPU SIMT inside a gpu.tiles domain)
        |
ProcessingIR / Tile IR (ProcessingTileGemmIr, TileRegion)
        |
config/var.sdn (processing.backend + processing.producer) -> ConfiguredSosixProcessingExecutor
        |
CPU reference | Vulkan/SPIR-V | CUDA (native / cutlass_aot / tilelang) | LLVM RV64GCV | VHDL/RTL | simplegpu64
```

Use CPU first as the correctness oracle. Use Vulkan/SPIR-V first for real
Adreno, Mali, and desktop GPUs. Use RV64GCV for vector CPU or accelerator mode.
Use VHDL/RTL only for explicit hardware blocks such as GEMM, reductions, DMA,
queues, and blending.

## API Direction

Keep backend and vendor names out of `.spl` kernel/application code. Select the
profile and producer in `config/var.sdn` (or via `--var-profile`), then submit
through the configured SOSIX executor:

```simple:skip
# Backend/producer selection lives in config/var.sdn (`processing.backend`, `processing.producer`),
# never in portable .spl source.
val executor = ConfiguredSosixProcessingExecutor.open(
    session, processing_selected_backend(), slot_index
)?
val a = gpu.matrix_f16_bits(a_bits, m, k)
val b = gpu.matrix_f16_bits(b_bits, k, n)
val ticket = gpu.gemm(executor, left: a, right: b, relu: true, tile_rows: 16, tile_cols: 16, inner_step: 16)?
val done = executor.take_result(ticket)?
```

Historical 2026-06-14 note: an earlier draft sketched `processing.Device.select(prefer: ["vulkan", "simplegpu", "cuda", ...])`; that source-level vendor preference API is superseded by SDN variant selection (`config/var.sdn`).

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

Run the compiler-produced FillRect qualification on a prepared physical Vulkan
host:

```text
bin/simple test test/02_integration/rendering/vulkan_compiler_fill_rect_live_spec.spl --mode=interpreter
```

The test lowers a fixed 6×5 rectangle through frontend, HIR, MIR, and the
Vulkan backend; runs `spirv-as` and `spirv-val --target-env vulkan1.3`; requires
a discrete or integrated Vulkan device; submits the exact resulting binary;
and compares all 256 raw pixels with the row-major CPU oracle. A software ICD,
CPU mirror, missing device identity, or absent validator is not PASS evidence.

The shared operator sequence is
`processing_backend_host_probe` → `compile_processing_backend_artifact` →
`validate_processing_backend_artifact` →
`run_processing_backend_device_probe` →
`check_processing_backend_oracle_parity`. Artifacts use a v2 semantic key over
operation, target, value, count, dimensions, stride, and rectangle coordinates.
Invalidate on any semantic, ABI, compiler, validator, driver, or device change.
Compilation/validation are cold paths; submission/readback are hot paths and
must not invoke external compilers or scan the tree.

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
