# GPU compute offload is not wired to real SFFI kernel launch (CUDA/HIP/Vulkan)
## Update 2026-12-09 — Verified FIXED on live GB10 CUDA + Vulkan

**Date:** 2026-07-06
**Area:** lib/nogc_async_mut/compute, lib/nogc_sync_mut/text_layout, lib/gpu/engine2d
**Status:** FIXED

## Verification 2026-12-09 (NVIDIA GB10 aarch64, CUDA + Vulkan live SFFI kernels)

- Verified `src/lib/nogc_async_mut/compute/backend_dispatch.spl` executes real device kernels (PTX on CUDA, SPIR-V on Vulkan) with zero `SIMPLE_COMPUTE_GPU_PAYLOAD` env-fake transport left in `src/`.
- `test/03_system/lib/gpu/vulkan_cuda_reduce_offload_spec.spl`: 2/2 PASS (`--mode=interpreter`) AND 2/2 PASS (`SIMPLE_JIT_SPEC_ENTRY=1`), proving all 7 `ReduceOp` ops (`Add, Mul, Min, Max, Xor, And, Or`) execute on live GB10 CUDA (`ran_on_cpu=false`, `backend=cuda`) and live GB10 Vulkan (`ran_on_cpu=false`, `backend=vulkan`) matching CPU fold results including negative inputs.
- `test/01_unit/lib/compute/backend_dispatch_no_env_fake_spec.spl`: 3/3 PASS; `test/01_unit/lib/nogc_async_mut/compute/backend_dispatch_spec.spl`: 9/9 PASS.

## Update 2026-11-22 — HIP/ROCm reduce runs on the device

`dispatch_reduce_i64` on a HIP target now launches a real kernel. The new
`src/lib/gc_async_mut/gpu/rocm/hip_reduce.spl` compiles an exact i64 reduce
with hipRTC and runs it through the ROCm leg of the GPU API
(`hip_compute.spl`, dlopen on demand, no `rt_*` externs). `backend_dispatch.spl`
calls it from `_dispatch_reduce_gpu_sffi` and uses `hip_reduce_device()`
for `gpu_payload_present("hip")`. That runs a file check first (no library load when ROCm is absent), then opens HIP to confirm a device. Before this
change, a resolved HIP target always failed with `hip-reduce-kernel-unavailable`.

Evidence (Windows, AMD Radeon 8065S gfx1151, ROCm 7.2, seed
`C:/dev/seeds/simple-release.exe`):
`test/03_system/lib/gpu/hip_reduce_offload_spec.spl` gives `executed=3
passed=3 failed=0`. The log records `HIP DEVICE: AMD Radeon(TM) 8065S
Graphics`, and the GPU result equals the CPU fold for all 7 ops (for example,
add over n=1000 gives `gpu=-5645093940215 cpu=-5645093940215`). Dispatch
through `std.compute` reports `backend=hip ran_on_cpu=false`. With no ROCm
present, a required HIP target fails closed (`gpu-backend-unavailable:hip`)
and a suggested one falls back to the CPU (`fallback_ran_on_cpu=true`).

Remaining items 1, 2 and 4 below are still open. Item 3 is done for reduce.

Layering, also open: `backend_dispatch.spl` (nogc_async_mut) now imports
`std.gc_async_mut.gpu.rocm.hip_reduce`. The interpreter prints a
`nogc_imports_gc_family` warning, but it is not fatal. The ROCm GPU API
(`hip_compute`) lives only in gc_async_mut. Owner decision: either move a
no-GC HIP launch leg under nogc, or move std.compute dispatch to gc.

## Summary

The `std.compute` offload surface (`src/lib/nogc_async_mut/compute/backend_dispatch.spl`)
is a **payload-gated provenance simulation**: it always computes the CPU reference
and only *reports* GPU provenance when `SIMPLE_COMPUTE_GPU_PAYLOAD == backend_name`.
It never calls a real kernel launch (`rt_cuda_launch_kernel`, `vulkan_sffi_dispatch`,
`rocm_launch_kernel`, …). The font-offload gate
(`src/lib/nogc_sync_mut/text_layout/font_rasterizer.spl`) is likewise a
checksum-verified **env-var payload transport**, honest by construction
(no-payload→CPU, matching→GPU-reported, corrupt→reject) but not a device path.

The only backend with a proven real compile→launch→readback on real hardware is
**Metal**, via `src/lib/nogc_sync_mut/io/metal_sffi.spl` +
`test/05_perf/graphics_2d/metal_readback_proof_spec.spl` (macOS-gated,
`rt_metal_is_available` sentinel). CUDA, HIP/ROCm, and Vulkan have **no**
equivalent real-device readback proof.

## Vulkan compute — contained-wiring assessment (per parity task)

A real ash compute runtime exists (`vulkan_graphics_runtime_compute.rs`, 6
bit-exact kernels) and this host has a Vulkan device. Wiring
`dispatch_reduce_i64` to that runtime is **NOT a contained pure-Simple change**:
`backend_dispatch.spl` has no SFFI seam to `vulkan_sffi_dispatch` /
`compile_spirv` / `copy_from_buffer`; adding one is a new cross-layer bridge
(runtime/seed territory) plus a buffer-transport contract, not an in-place
session extension. Not attempted here — recorded rather than faked.

## Structural note (opposite of the common assumption)

In `src/lib/gc_async_mut/gpu/engine2d/`, the **CUDA / ROCm / OpenCL** sessions
already carry a rich `*SessionEvidence` class with checksum-validated readback
(matched / mismatch / readback-unavailable branches). The **Metal** and
**Vulkan** sessions are minimal (Metal: honest unavailable reasons + lifecycle
only; Vulkan: create/lifecycle only) — they lack that evidence/checksum-readback
structure. Session-evidence parity for Metal/Vulkan is a separate follow-up.

## Done in this change (structure/coverage parity only — NOT device execution)

- Extended the font-offload gate with a **Vulkan** branch (bitmap + vector
  paths in `font_rasterizer.spl`), mirroring the existing CUDA/ROCm/HIP/OpenCL
  env-transport checksum gate. Honest: no-payload→CPU, matching→GPU-reported,
  corrupt-checksum→reject. No device execution claimed.
- Extended `test/02_integration/lib/gpu/gpu_offload_payload_gating_spec.spl` so
  every offload backend (CUDA, OpenCL, ROCm, HIP, Metal, Vulkan) asserts all
  three payload branches + the honest-unavailable
  (`production-gpu-dispatch-not-wired`) reason. 26 examples, 0 failures.

## Remaining work

1. Real CUDA readback proof mirroring the Metal perf spec (`rt_cuda_*` guard).
2. Real Vulkan SPIR-V dispatch+readback via a new `backend_dispatch`→SFFI seam.
3. Real ROCm/HIP hsaco launch+readback (`rt_rocm_*` guard).
4. `*SessionEvidence` + checksum-readback parity for the Metal and Vulkan
   engine2d sessions.

