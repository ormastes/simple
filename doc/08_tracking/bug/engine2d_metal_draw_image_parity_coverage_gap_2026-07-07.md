# draw_image (kernel_blit_image) had a real Metal dispatch path but ZERO CPU-vs-Metal parity coverage

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.
## Closed 2026-09-16 — Status Closed; draw_image parity coverage added, all gates pass bit-exact

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

## Status
Closed (2026-07-07) — coverage gap, not a live divergence. No fix was needed;
reproduction proved CPU vs Metal already bit-exact for this op.

## Severity
Low (verification gap, not a rendering bug) — but worth tracking: a future
regression on either side (kernel or CPU oracle) would have shipped silently
undetected.

## Summary
Continuing the 2026-07-07 CPU-vs-Metal parity sweep (which landed the
`rounded_rect` fix — see
`engine2d_metal_rounded_rect_kernel_stale_outline_2026-07-07.md`), the sweep
enumerated every real Metal MSL kernel in
`src/lib/gc_async_mut/gpu/engine2d/backend_metal_msl.spl` (the dual-algorithm
surface where CPU and Metal implementations can independently diverge) against
what `engine2d_cpu_metal_parity_run.spl` / `engine2d_gpu_offload_evidence.spl`
actually exercise:

| kernel | parity coverage before this sweep |
|---|---|
| kernel_clear | yes (`clear`) |
| kernel_draw_line | yes (`line`) |
| kernel_draw_circle / kernel_draw_circle_filled | yes (`circle`, `circle_filled_blend`) |
| kernel_draw_gradient_rect | yes (`gradient`, `gradient_rect`) |
| kernel_draw_rect_filled / kernel_draw_rect_outline | yes (`rects`, `rect_blend`) |
| kernel_draw_rounded_rect / kernel_draw_rounded_rect_outline | yes (`rounded_rect`, `rounded_rect_outline`) |
| kernel_draw_triangle_filled | yes (`triangle`, `triangle_filled_blend`) |
| kernel_indexed_fill | yes (`indexed_fill`) |
| kernel_glyph_atlas_blit | yes (`text`, `text_edge`) |
| **kernel_blit_image** | **NO — zero coverage anywhere** |

`draw_image()` in `backend_metal.spl` has had a real GPU dispatch path since
the GPU-offload work landed (`self.mirror.draw_image(...)` always runs first
for the CPU-mirror readback fallback, then `if self.initialized and
self.d_framebuffer != 0 and self.session.pipe_blit != 0:` dispatches
`kernel_blit_image` and flips `gpu_frame_complete`) — but no `it`/scene ever
called `draw_image` on both a `CpuBackend`/`SoftwareBackend` and a
`MetalBackend` and compared the framebuffers. This is exactly the same class
of gap the `rounded_rect` bug was born from (a real dual-algorithm op with no
independent-implementation proof) — it just happened to not have gone wrong
yet.

## Reproduction (2026-07-07 sweep, before adding coverage)
Ad hoc probe (`CpuBackend` vs `MetalBackend`, `draw_image(4,4,8,8,...)` on a
32x32 surface): `IMAGE: MATCH mismatches=0/1024 gpu_ok=true`. Root cause of
"why it was already correct": `kernel_blit_image` (MSL) is a raw, unblended
`fb[dst_idx] = src[src_idx]` write with a `px/py` framebuffer-bounds clip —
and `SoftwareBackend.draw_image` (`backend_software.spl`) is the identical
"clip then raw copy, no blend" row loop. Both sides independently arrived at
the same trivial formula, so there was no divergence to fix.

## What this sweep added (ADDITIVE, no existing assertions touched)
- `backend_capability.spl`: `OP_DRAW_IMAGE = "draw_image"`, exported.
- `backend_metal.spl`: `capability()` now pushes `OP_DRAW_IMAGE` when
  `self.session.pipe_blit != 0` (same "device present AND pipeline actually
  compiled" honesty signal as `OP_DRAW_GRADIENT_RECT`/`OP_DRAW_ROUNDED_RECT`).
- `engine2d_cpu_metal_parity_run.spl`: new `image` scene — a fully
  on-surface blit, a right/bottom-edge-straddling blit, and a
  left/top-edge-straddling blit, all with a per-pixel-varied (non-solid)
  source buffer so a transposition/stride bug would show.
- `engine2d_gpu_offload_evidence.spl`: new `image` stage (`GPU_OFFLOAD_STAGE=image`),
  same scene shape, driven through `Engine2D.draw_image` with a
  `capability().is_accelerated("draw_image")` honesty check.
- `check-engine2d-gpu-offload-evidence.shs`: new `IMG_LINE`/`PROV_IMG` gate
  clauses requiring `MATCH` + `source=device_readback` on both the stage row
  and the provenance line — additive AND-terms, no existing clause weakened.
- `engine2d_shared_raster_parity_spec.spl`: new context "draw_image (blit)
  parity-sweep coverage close" — 4 `it` blocks pin an independent
  Simple-level replica of `kernel_blit_image`'s raw-copy-with-clip formula
  against `SoftwareBackend.draw_image` (on-surface, right/bottom clip,
  left/top clip, and fully-off-surface no-op).

## Verification
- `scripts/check/check-engine2d-cpu-metal-parity-evidence.shs`: new `image`
  row, `MATCH mismatches=0/1024 gpu_ok=true`; all 9 pre-existing scenes
  unchanged (`clear`/`rects`/`gradient`/`line`/`circle`/`rounded_rect`/
  `rounded_rect_outline`/`triangle`/`circle_filled_blend`/
  `triangle_filled_blend`/`degenerate_dims` all still `MATCH`); overall
  `PARITY: pass`, gate `pass (cpu-metal-bitexact)`.
- `scripts/check/check-engine2d-gpu-offload-evidence.shs`: new `image` row,
  `MATCH pixels=3072 source=device_readback`, real Metal checksums
  `cpu_checksum=1935043334 metal_checksum=1935043334` (equal), no
  `capability() under-report` WARN printed; full gate:
  `pass (cpu-metal-bitexact-device-readback)`.
- `test/02_integration/rendering/engine2d_shared_raster_parity_spec.spl`:
  40 examples, 0 failures (was 36; +4 new `it` blocks, zero existing
  assertions edited — the 3 pre-existing intentionally-DIVERGENT rows
  `draw_line (thick)`/`draw_circle r<=0`/`draw_circle_filled r0` are
  unchanged, still correctly flagged).
- `scripts/check/check-ui-backend-isolation.shs`: `ui_backend_isolation_baselined=542
  ui_backend_isolation_current=542 ui_backend_isolation_new=0 ok=true`.
- `scripts/check/check-cpu-hotloop-idiom.shs`: `cpu_lane_hotloop_baselined=393
  cpu_lane_hotloop_current=393 cpu_lane_hotloop_new=0 ok=true`.

## Note on the rest of the dual-algorithm surface
This closes the last real MSL-kernel op that had zero parity coverage.
Combined with the pre-existing coverage (table above) and the 2026-07-07
`rounded_rect` fix, every `kernel_draw_*`/`kernel_blit_image`/
`kernel_indexed_fill`/`kernel_glyph_atlas_blit` in `backend_metal_msl.spl` is
now both dispatched-and-proven bit-exact against its CPU oracle. The many
other `draw_*` methods on `MetalBackend` (`draw_ellipse`, `draw_arc`,
`draw_bezier`, `draw_polygon_filled`, `draw_polyline`, `draw_rect_thick`,
`draw_circle_thick`, `draw_gradient_rect_h`, `draw_radial_gradient`,
`draw_rect_blend`, `draw_image_blend/scaled/transform`,
`draw_triangle_outline`, `draw_blur_rect`, `draw_shadow_rect`,
`draw_rect_blend_mode`) all delegate unconditionally to `self.mirror.<method>`
— they have no Metal kernel at all, so they are single-algorithm (not
dual-algorithm) and outside this parity class by construction; nothing to
prove there.


## 2026-11-12 fix attempt (release/1.0.0 — coverage regression found and fixed)

The 2026-07-07 `image` scene in
`test/02_integration/rendering/engine2d_cpu_metal_parity_run.spl` — added by
this very sweep — was **accidentally dropped on release/1.0.0**: transplant
commit `88aac2ffe28` ("rebase(main): transplant current main tree onto
release/1.0", 2026-11-04) replaced the 480-line harness with a 260-line
version missing the `image`, `rect_blend`, `circle_filled_blend`,
`triangle_filled_blend`, `degenerate_dims` and `clip_gpu_only` scenes, the
`assert_uniform` helper, and the `_harness_is_macos` collision workaround
(its replacement, a bare `std.nogc_sync_mut.env.platform.is_macos` import,
is exactly the shadowing hazard the workaround's comment documents). The
parity gate script still greps for `^image: `, so the gate's coverage
silently regressed to "image: none". origin/main carries the same truncated
file (via `bb3f6ab8ab2`); the last good content on both branches is
`ae55a746719`.

Fix (this PR): restored the full harness from `ae55a746719`
(identical on both pre-transplant branches) with one minimal robustness
tweak — `(env_get("OSTYPE") ?? "").lower()` — because `env_get` returns
`text?` and the offload gate runs with `OSTYPE=""` exported.

Verification status: **fix-implemented-verification-pending** — the `image`
scene, `capability()` `OP_DRAW_IMAGE` honesty push, and the
`engine2d_shared_raster_parity_spec.spl` draw_image oracle context are all
confirmed present in source; native re-run of
`check-engine2d-cpu-metal-parity-evidence.shs` (now matching its `image: `
gate clause again) and `check-engine2d-gpu-offload-evidence.shs` awaits the
admitted compiler from the in-flight bootstrap. `sh -n` / audit-guard
checks pass; no other file touched.

## Verification 2026-11-25 (release/1.0.0, Windows x86_64, worktree wt-p3-baj)

Code-inspection re-verification of the 2026-11-12 restore on branch
`work/p3-baj-20261125`:

- **measured** The restore commit `2dfa58617ae` ("fix(engine2d): restore
  parity harness scenes dropped by release transplant") is in this branch's
  history and `test/02_integration/rendering/engine2d_cpu_metal_parity_run.spl`
  is tracked and present; it contains the `image` scene
  (`compare("image", c12, m12.read_pixels(), m12.gpu_frame_complete)` at
  line 470).
- **measured** Both gate scripts carry the `image` clauses again:
  `check-engine2d-cpu-metal-parity-evidence.shs:165` greps `^image: `, and
  `check-engine2d-gpu-offload-evidence.shs:177,183,206-208` gates `IMG_LINE`
  on `MATCH` + `source=device_readback`.
- **measured** `OP_DRAW_IMAGE = "draw_image"` is exported from
  `backend_capability.spl:111-113` and pushed by `backend_metal.spl:940`;
  `engine2d_shared_raster_parity_spec.spl` still carries the
  "draw_image (blit) parity-sweep coverage close" context (line 922).

**Limit:** the dynamic Metal evidence re-run
(`check-engine2d-cpu-metal-parity-evidence.shs` /
`check-engine2d-gpu-offload-evidence.shs`) requires a macOS Metal host and is
not runnable on this Windows x86_64 worktree; the CPU-vs-Metal bit-exactness
claim therefore remains verified by code inspection only, exactly as the
2026-11-12 note left it. The coverage regression itself (missing `image`
scene / gate clause) is confirmed repaired in source.
