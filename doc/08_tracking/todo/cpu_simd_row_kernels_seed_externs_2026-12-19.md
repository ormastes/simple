# CPU SIMD row kernels: open items (2026-12-19)

Plan: `C:/dev/keep/plans/web-gui/03_cpu_simd_render.md` §4.2 (varied-alpha
src-over, `scale_nearest_row`, `scale_bilinear_row`, `gradient_ramp_span`).

## 1. Seed externs (unblocks `row_kernels_branch_seed_spec`)

The mandated spec seed `simple-local-20261205-lazyjit-beta.exe` has no
interpreter twin for `rt_engine2d_scale_nearest_row_u32`,
`rt_engine2d_scale_bilinear_row_u32` or `rt_engine2d_gradient_ramp_span_u32`.
The first call reports "unknown extern function", so:

- `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/row_kernels_branch_seed_spec.spl`
  carries `@tag:in-development`;
- the routes reach the kernels only with `SIMPLE_2D_ROW_KERNELS=1`.

Unblock: deploy a seed built from the commit that added
`src/compiler_rust/compiler/src/interpreter_extern/simd.rs`
`rt_engine2d_scale_*_row_u32` / `rt_engine2d_gradient_ramp_span_u32`, run the
spec there, then drop the tag. Drop the opt-in only when every deployed runtime
carries the three symbols.

## 2. NEON and RVV bodies

The new kernels have AVX2 bodies only. On aarch64 and riscv64 they run their
scalar loops (exact; no SIMD hit is recorded). The translucent-destination
src-over lanes are vectorized on AVX2 and AVX-512. The NEON and RVV blend bodies
still take the per-lane scalar leaf for a translucent destination. None of these
can execute on the Windows x86_64 host. Owner rule for unavailable hosts: add the
bodies with a model review and the QEMU parity gate
(`test/02_integration/runtime/simd_x86_qemu_parity_spec.spl`,
`check-cpu-simd-engine2d-arch-matrix.shs`).

## 3. Nearest scale: kernel only, no product caller

C bench on this host: the AVX2 nearest row is 1.32x the scalar column-map
loop, below the 2x bar; the runtime route probe decides per host. It is not
wired into `_emu_scale_image_pixels`: that loop would pass the whole source
image on every destination row, and the Rust and interpreter lanes copy the
source per call, a cost the 4-row probe cannot see. Wire it with a
whole-rect kernel (one call per image, repeated rows copied) instead.
Numbers: `doc/10_metrics/ui/cpu_simd/cpu_simd_blur_span_routes_2026-12-18.md`.

## 4. Bilinear has no product caller

`span_route_scale_bilinear_row` and `oracle_scale_bilinear_row` define the new
8.8 rule. No engine2d path draws bilinear images yet. Wire it when an image
smoothing mode exists, against this oracle.
