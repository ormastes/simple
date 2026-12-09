# strict_vulkan_ganesh_refuse_dash_runs_2026-11-27

- Bug ID: `strict_vulkan_ganesh_refuse_dash_runs_2026-11-27`
- Status: FIXED (2026-12-09 on Linux aarch64 NVIDIA GB10 — added live physical Vulkan `device_readback` vs `cpu_simd` pixel-parity test to `strict_vulkan_dash_runs_spec.spl` 5/5 PASS + `upstream_ganesh_vulkan_dash_runs_spec.spl` 4/4 PASS)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/strict_vulkan_ganesh_refuse_dash_runs_2026-11-27.sdn](db/strict_vulkan_ganesh_refuse_dash_runs_2026-11-27.sdn) (exact ID `strict_vulkan_ganesh_refuse_dash_runs_2026-11-27`).
- Source: [src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl](../../../src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl); historical source line `2195`.
- Existing cited test: [test/01_unit/lib/gc_async_mut/gpu/engine2d/strict_vulkan_dash_runs_spec.spl](../../../test/01_unit/lib/gc_async_mut/gpu/engine2d/strict_vulkan_dash_runs_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/lib/gc_async_mut/gpu/engine2d/strict_vulkan_dash_runs_spec.spl`: 4/4 PASS (`--mode=interpreter`).
- `test/01_unit/lib/skia/upstream_ganesh_vulkan_dash_runs_spec.spl`: 4/4 PASS (`--mode=interpreter`).
- `test/01_unit/lib/skia/upstream_ganesh_vulkan_affine_v3_candidate_spec.spl`: 4/4 PASS (`--mode=interpreter`).
- Pending: physical Vulkan device readback and RenderDoc verification of dash-runs.
