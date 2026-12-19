# CPU SIMD: span routes and the box blur kernel, before and after (2026-12-18)

Host: Windows 11, x86_64 (AVX2). The host was shared during every run: seven
other compiler processes held one core each, and the same configuration moved
by up to 30% between runs an hour apart. Rows inside one table were run back to
back; do not compare numbers across tables.

## Binaries

| name | path | size | mtime | sha256 (16) | built from |
|---|---|---|---|---|---|
| stock seed | `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe` | 43,175,936 | 2026-12-06 17:26:51 | `6a41f4bbd2b67f60` | not recorded |
| branch seed | `C:/dev/keep/seeds/simple-local-20261218-boxblur.exe` | 46,601,216 | 2026-12-18 22:14:21 | `77c960b112dbddfc` | this branch (`cargo build --profile bootstrap -p simple-driver`) |

Both are Rust seeds run with `SIMPLE_LIB=src`. Neither links
`src/runtime/runtime_simd_dispatch.c`: on a seed an `rt_engine2d_*` extern runs
its interpreter twin (`interpreter_extern/simd.rs`). The C kernels run only in
a natively built binary, and none was built here (a `native-build` of a
40-line probe did not finish in 170 s). C kernel numbers below come from the
standalone C test.

## L0 baseline (tree `d481e589fa5`, stock seed)

`SIMPLE_JIT_SPEC_ENTRY=1 SWEEP_LANE=software SWEEP_FRAMES=20 simple run test/05_perf/graphics_2d/gpu_4k_sweep_probe.spl`, 3840x2160.

| scene | cold ms | median ms | p95 ms | min ms | mismatches |
|---|---|---|---|---|---|
| scene2d | 83.3 | 72.3 | 76.2 | 64.1 | 0 |
| web_sparse | 202.4 | 75.2 | 82.4 | 63.5 | 0 |
| web_text | 1477.3 | 847.6 | 903.1 | 787.5 | 0 |
| web_list | 953.4 | 414.4 | 452.3 | 380.8 | 0 |
| gui | 875.1 | 385.7 | 402.3 | 308.8 | 0 |

| spec | result |
|---|---|
| `scalar_oracle_spec` | 44 of 44 |
| `simd_kernels_spec` | 51 of 51 |
| `simd_parity_spec`, `SIMPLE_2D_SIMD=off`, `sse2`, `avx2`, `auto` | 37 of 37 each |
| `gui_cpu_glass_material_4k_perf_spec` | 2 of 2; flat 155 ms (oracle 2113), noisy 1306 ms (oracle 2091) |
| `gpu_offload_web_perf_spec` | 1 of 1 |
| `bench_ui_draw_ir_pipeline_render` (`E2D_RENDERS=6`) | convert 82 ms, compose warm 3 ms, total 150 ms |
| `simd_isa_provider_spec` | fails at base: child timeout at 900 s |
| `widget_showcase_4k_8k_perf_contract_spec` | fails at base: 2 of 4 (needs a self-hosted binary and a POSIX launcher) |

## Span routes: before and after

One worktree, commits alternated (base, branch, branch, base, base, branch),
stock seed, web_text, 12 frames.

| commit | median ms (3 runs) | min ms (3 runs) |
|---|---|---|
| base `d481e589fa5` | 757.1, 710.4, 768.1 | 661.0, 611.4, 660.4 |
| branch | 782.4, 726.1, 728.3 | 628.7, 664.0, 610.2 |

No difference (means 745.2 and 745.6). Frame hashes are equal on every scene
(web_text `2141269745`, web_list `17095933`, web_sparse `819509098`) and the
mirror reports 0 mismatches.

An earlier comparison across two worktrees leaned 3 to 7% slower for the
branch in five of five pairs. It did not reproduce in one worktree and is not
used.

Micro probe, one process, branch seed, JIT `run` lane, 100 rows of 12 px on a
script-allocated array. The route column is the route call alone: it answered
`[]` (0 native calls) and the probe ran no scalar fallback after it.

| destination length | scalar oracle loop | route call, answers scalar | direct extern |
|---|---|---|---|
| 4,096 | 17 us | 67 us | 56,146 us |
| 65,536 | 81 us | 96 us | 923,274 us |
| 262,144 | 94 us | 164 us | 3,591,749 us |

In this probe the direct extern grows with the destination length and the
route leaves the slot on scalar. Which path the 4K sweep frames take was not
instrumented: at this rate a direct call on a 4K buffer would cost far more
than a whole base frame, so the sweep does not behave like this probe, and the
probe does not explain the unchanged frame time. Under `simple test` the same
slots go native (the route spec counts native hits).

## Box blur kernel

C test `test/09_baselines/engine2d_simd/engine2d_box_blur_kernel_test.c`
(llvm-mingw clang 23.1.2, `-O2`): 2,372,544 pixels checked against an
independent reference, 0 differ; the reciprocal divide is exact for every
reachable sum (n 2..9). 3840x2160, radius 4, p50:

| backdrop | sliding-sum scalar (the oracle's method) | direct scalar | SSE2 | AVX2 |
|---|---|---|---|---|
| noisy | 98.32 ms | 182.14 ms | 35.60 ms | 18.88 ms |
| flat | 101.24 ms | 185.82 ms | 31.06 ms | 18.59 ms |

Against the sliding-sum scalar: SSE2 2.76x, AVX2 5.2x (noisy). NEON and RVV
bodies were not compiled or run here.

Product (glass material at 4K, `gui_cpu_glass_material_4k_perf_spec`, 2 of 2 in
every row):

| tree, seed, `SIMPLE_2D_BOX_BLUR_KERNEL` | flat ms | noisy ms |
|---|---|---|
| base, stock, unset | 127 | 1123 |
| branch, stock, unset | 122 | 1137 |
| branch, branch seed, unset | 103 | 1110 |
| branch, branch seed, `1` | 123 | 1166 |

Unchanged. On a seed the kernel is the interpreter twin, which is slower than
the JIT-compiled oracle (4K, radius 4: 6,298 ms against 1,674 ms; 512x512:
157 ms against 51 ms), so the 2x gate refuses it and the scalar passes run.
Under `simple test` the gate admits it (24 of 24 rects in the route spec, 0
differ). No product number exists for the C kernel.

## Specs after (branch)

| spec | stock seed | branch seed |
|---|---|---|
| `simd_span_routes_spec` (new, 11) | 10 pass, 1 fails | 11 pass; 11 pass with `SIMPLE_2D_BOX_BLUR_KERNEL=1` |
| `scalar_oracle_spec` | 44 of 44 | 44 of 44 |
| `kernel_registry_spec`, `kernel_registry_boundaries_spec` | 10 of 10, 18 of 18 | 10 of 10, 18 of 18 |
| `draw_ir_glass_material_spec` | 6 of 6 | 6 of 6; 6 of 6 with the kernel on |
| `glyph_mask_blend_kernel_parity_spec` | 6 of 6 | 6 of 6 |
| `gpu_cpu_simd_combined_spec`, `simd_kernels_spec` | 3 of 3, 51 of 51 | 3 of 3, 51 of 51 |

The failing example on the stock seed is "leaves a translucent pixel whole
where the glyph mask is 0" (152 of 672 rows differ): the stock seed's mask twin
stores a zero-coverage translucent pixel opaque. See
`doc/08_tracking/bug/glyph_mask_span_interp_twin_zero_coverage_forces_opaque_2026-12-18.md`.
Rust unit tests: 5 of 5 (`box_blur_tests`, `mask_span_zero_coverage_tests`).

## Not measured

- The C kernels in a natively built product binary.
- 4K sweeps on the branch seed without a local edit: a seed built from current
  source rejects `engine2d/engine.spl:4295` (`E-OPTION-UNGUARDED-ASSIGN`,
  `CudaBackend?`), a line this change does not touch.
- `check-c-runtime-compiles-push.shs` over the whole tree: no verdict after 15
  minutes on this host. The changed file compiles with `clang -O2 -Wall`, no
  new warning.
- `check-engine2d-simd-c-kernels.shs`: its older tests do not link on Windows
  (undefined `rt_alloc`, `rt_array_*`), at base as well.

## Row kernels: translucent src-over, scale rows, gradient ramp (2026-12-19)

Branch `work/cpu-simd-kernels2-20261219`, stacked on the #18470 follow-ups.
Host: AMD Ryzen AI Max+ PRO 495 (Zen 5, AVX-512), Windows 11, shared with other
processes. C bench: `test/09_baselines/engine2d_simd/engine2d_row_kernels2_test.c --bench`,
built with llvm-mingw 20260922 UCRT, `clang version 23.1.2 (85ac5602624)`, `-O2`.
"Scalar" is the scalar body (or tail) of the same unit; "vector" is what the
entry dispatches to on this host. Two or three alternated runs each.

| kernel | size | scalar | vector | speedup |
|---|---|---|---|---|
| src-over, opaque dst | 7,680 px | 33.97-39.08 us | 3.59-3.92 us | 9.5-10x |
| src-over, translucent dst | 7,680 px | 50.1-63.7 us | 14.1-17.1 us | 2.95-4.51x |
| scale nearest row | 1,280 -> 3,840 | 1.53 us | 1.16 us | 1.32x |
| scale bilinear row | 1,280 -> 3,840 | 33.04 us | 6.98 us | 4.73x |
| gradient ramp | 3,840 px | 7.95 us | 1.28 us | 6.23x |

Translucent src-over, base runtime (`origin/release/1.0.0` copy of
`runtime_simd_dispatch.c`, per-lane scalar leaf) against the branch, alternated
in one session: base vector 42.22 / 42.11 us (1.15x / 1.20x over scalar),
branch vector 17.05 / 16.99 us (3.34x / 2.95x). The branch is about 2.5x
faster on a translucent destination. The opaque path is unchanged.

Registration: the nearest row (1.32x in C) is below the 2x bar; it has a route
but no product caller (todo §3). Bilinear and the ramp clear 2x in the C bench.
The Simple route probe (`_probe_row_kernel`, best of 5, 640 -> 1,920) decides
at run time. All three routes are opt-in (`SIMPLE_2D_ROW_KERNELS=1`) because the
mandated seed has no interpreter twin for the new externs.

Exactness: 17,219,451 pixels checked against independent references, 0 differ:
- src-over: edge lengths 0..4,096 x alpha pairs {0,1,2,127,128,129,200,254,255},
  plus all `sa, da` in 1..254;
- scale: widths {1,2,3,7,8,9,15,16,17,33,64,100,641,1920} x wy {0,1,127,128,255};
- ramp: rising, falling and flat ends.

`engine2d_recip24` mismatches: 0. Refusal failures: 0.

Specs, mandated seed `simple-local-20261205-lazyjit-beta.exe`
(43,175,936 bytes, 2026-12-06 17:26, sha256 `6a41f4bbd2b67f60...`):

| spec | result |
|---|---|
| `row_kernels_spec` (new) | 6 of 6 |
| `row_kernels_branch_seed_spec` (new, `@tag:in-development`) | 0 of 4: unknown extern `rt_engine2d_scale_nearest_row_u32` (expected) |
| same, branch seed `simple-local-20261220-rowkernels.exe` (46,920,704 bytes, seed sources `ba658f6e567`, sha256 `3f5c924eca6a99f3...`) | 4 of 4; routes 3 of 3 answered natively, 0 pixels differ |
| `simd_span_routes_spec` | 10 of 10 |
| `scalar_oracle_spec`, `kernel_registry_spec` | 44 of 44, 10 of 10 |
| `backend_software_simd_spec`, `backend_software_shape_pixels_spec` | 18 of 18, 16 of 16 |

Rust: `cargo test -p simple-runtime --lib engine2d_simd_ops` 12 of 12;
`cargo check -p simple-compiler --lib` clean.

Not measured:
- NEON and RVV: these kernels have no new vector bodies there, and this host
  cannot run them.
- Routed product frames (scaled image, gradient fill) with the opt-in on a seed
  that carries the externs.

On the branch seed the interpreter twins are Rust code, so the route probe
(Simple oracle against twin) registers all three ops, nearest included. That is
why nearest has no product caller (todo §3).
