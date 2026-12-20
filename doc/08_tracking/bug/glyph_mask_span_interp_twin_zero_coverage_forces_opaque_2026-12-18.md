# Glyph mask span: the interpreter twin turns a zero-coverage translucent pixel opaque

- Date: 2026-12-18
- Status: fixed in source; needs a seed built from this fix or later
- Area: `rt_engine2d_blend_mask_span_u32`, seed interpreter/JIT lane only
- Found by: the L1 differential spec of the CPU SIMD plan (lane L1)

## Defect

`blit_glyph` (`src/lib/nogc_sync_mut/text_layout/font_rasterizer.spl`) and the C
kernel (`src/runtime/runtime_simd_dispatch.c`, `rt_engine2d_blend_mask_span_u32`)
leave a pixel whose mask value is 0 untouched, alpha included. The interpreter
twin `blend_mask_span_scalar`
(`src/compiler_rust/compiler/src/interpreter_extern/simd.rs`) ran the general
formula for every pixel and stored `0xFF000000 | rgb`, so a destination pixel
with alpha below 255 came back opaque wherever the glyph had no coverage.

An opaque destination hides it (the stored value equals the input), which is
why the kernel's old 2-pixel usability probe and the existing parity spec
passed.

Measured on seed `simple-local-20261205-lazyjit-beta.exe` (sha256
`6a41f4bbd2b67f60`): 152 of the 672 translucent-destination rows (1,344 with the opaque rows) differ, all of them
translucent-destination rows.

## Fix

- The twin now selects the original pixel when the mask is 0.
- The route's exactness probe (`simd_span_routes.spl`, `_probe_mask`) uses a
  translucent destination with zero-coverage pixels. A runtime that still has
  the defect is therefore measured not bit-exact, its slot stays scalar and
  glyph rows take `blit_glyph`'s per-pixel path, which is correct.

## Specs

- Reproducer: `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/simd_span_routes_branch_seed_spec.spl`
  "leaves a translucent pixel whole where the glyph mask is 0" (672 rows). It
  fails on a seed older than the fix. Rust unit test:
  `mask_span_zero_coverage_tests::zero_coverage_keeps_a_translucent_pixel_whole`.
- Prevention (same class, neighbouring kernels): the percent-opacity and
  coverage rows of `simd_span_routes_spec.spl` (448 and 1,344 rows) and the opaque glyph rows
  (672), all against `scalar_oracle.spl`.

## Unblock condition for the reproducer on the spec seed

Redeploy a seed built from this commit or later. Until then the reproducer is
red on `simple-local-20261205-lazyjit-beta.exe`; that is the defect, not a spec
error.

Until then the reproducer file carries `@tag:in-development` (moved out of
`simd_span_routes_spec.spl` on 2026-12-19 so that spec is green on the mandated
seed). On `simple-local-20261218-boxblur.exe` (built from #18470) it passes 2 of 2.
