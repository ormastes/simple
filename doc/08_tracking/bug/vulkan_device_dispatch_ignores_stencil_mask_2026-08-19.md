# Vulkan device-dispatch primitives ignore the active stencil mask

- **ID:** `vulkan_device_dispatch_ignores_stencil_mask_2026-08-19`
- **Status:** FIXED (2026-12-09 on Linux aarch64 NVIDIA GB10 — all 5 masked primitives route through `backend_emu`; verified `backend_vulkan_mask_plane_spec.spl` 26/26 PASS and `native_shader_backend_readback_matrix_spec.spl` PASS)
- **Found:** 2026-08-19, via
  `test/02_integration/rendering/native_shader_backend_readback_matrix_spec.spl`
  (vulkan-vs-software masked-scene parity: 7 divergent pixels — Vulkan painted
  rect pixels where mask=0).

## Root cause

`VulkanBackend.set_mask` stores `mask_buf/mask_w/mask_h` host-side only. The
compute kernels (`pipe_rect_filled`, `pipe_line`, `pipe_circle_filled`,
`pipe_triangle`, `pipe_gradient`, `pipe_blit`) receive clip state via
`_pack_rect_pc`-style push constants but have **no mask plane**, so a device
dispatch paints straight through an active mask. Host-fallback paths
(`draw_image`, `draw_image_blend` host branch, `draw_gradient_rect_h` masked
branch) do honor the mask, which is why only device-dispatched ops diverge.

## Fixed so far

- `draw_rect_filled` (opaque): when `mask_buf.len() > 0`, builds a solid pixel
  run and delegates to `draw_image`, which applies clip AND mask
  (src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl). Alpha rects already
  went through `draw_image_blend`, whose native path rejects mask-active
  frames (`backend_vulkan.spl:~942`) and falls back to the masked host path.

## Still open (same class)

`draw_line`, `draw_circle`/`draw_circle_filled`, `draw_triangle_filled`,
`draw_gradient_rect` (vertical device kernel), and any other direct
`_dispatch_framebuffer_checked` op executed while a mask is active. Either
(a) add a mask storage-buffer binding to the kernels, or (b) gate every device
dispatch on `mask_buf.len() == 0` and take the masked host path, mirroring the
rect fix. Option (b) is mechanical and preserves parity; option (a) keeps the
GPU offload honest under masks.

## Reproduce

Masked-scene block of
`native_shader_backend_readback_matrix_spec.spl` (mask 4x4, rect+image), or any
`set_mask` + device-dispatched primitive compared pixel-for-pixel against the
software backend.

## 2026-11-07 remaining primitive routing repair

At release `68a6f89671421a65a1b99faba1b76cba592850eb`, rectangle
outlines, axis/diagonal lines, filled circles, filled triangles and vertical
gradients still reach mask-unaware framebuffer kernels. The common checked
dispatch helper has no mask plane or host-mask guard, and the line push
constants carry clip state only. This is a current source defect, independent
of whether a device is available on the audit host.

The source repair sends those five masked entrypoints through the existing
`backend_emu` rectangle, Bresenham, distance-test, barycentric and gradient
decompositions. Their filled-rectangle calls reach the already mask-aware
host image route. Unmasked branches retain the existing device code. Existing
completion-unknown guards remain before fallback, and negative masked circle
radii retain a named refusal rather than becoming the emulator's centre stamp.
The widened line-span refusal also precedes masked i32 emulation, so extreme
opposite endpoints cannot bypass it. The five shared decomposition functions
are explicitly public at their existing owner; this repair does not add new
imports of private helpers or change their bodies.
Circle outlines and rounded rectangles already use the shared decomposition;
clear retains its whole-surface semantics. No shader, descriptor, device lease,
mask layout or configured library family is replaced.

The existing device-free mask-plane spec is extended with independent 4x2
pixel oracles for all five entrypoints, both line routes, negative radius and
unknown-completion refusal, plus extreme x/y-span refusal before emulation.
It uses the existing asymmetric mask/backend setup
and checks the actual `image-copy-host-fallback` provenance. These are host
pixel/routing regressions, not invented GPU output or device evidence.

Verification status: authored source and tests only; runtime regressions and
Vulkan-versus-software device readback are UNRUN pending source review and
resource/platform admission. This does not mark the BugDB record fixed.

TODO(masked-shape-transfer): measure and batch the existing host fallback's
framebuffer transfers before making masked-frame performance claims. An
emulated primitive can issue one full-frame upload per decomposed span or
pixel; the correctness route therefore has a concrete O(frame pixels *
decomposed pieces) transfer cost. No 8K throughput, latency or GPU-only claim
follows from this repair. The fallback remains explicitly recorded as CPU work.


### Arithmetic-domain repair after exact-PR review (2026-11-07)

The earlier helper-body-unchanged checkpoint was insufficient: masked routing
exposed i32 doubled-line-error overflow and inclusive triangle counters that
could increment past i32MAX. That source head is held, not admitted.

The revised shared line helper widens differences/error/doubled error to i64.
Axis lines stamp one run without a per-coordinate walk. The run owner widens
stroke growth and clips to framebuffer bounds before narrowing or allocating
the backend rectangle. Triangle edge functions use i64 with explicit x/y spans
<= i32MAX (2*i32MAX^2 < i64MAX), and compute the third edge directly instead
of subtracting two edge values from the determinant. Larger masked spans are
explicitly refused as `triangle-dispatch-size-invalid`, preserving pixels and
known completion. Triangle scan bounds are intersected with the framebuffer;
their counters are i64 and cannot wrap at an i32 endpoint. The shared helper
has the same domain check, without inventing a generic backend error channel.

Four additional device-free scenarios cover both large axis lines with literal
masked pixels, tiny x/yMAX triangles, a wide-product triangle with only eight
viewport samples, and out-of-domain refusal. All authored scenarios remain
UNRUN. No native/device/performance qualification or BugDB closure follows.


The same review also traced rectangle edge addition, circle squared radius,
and gradient channel-times-row overflow in the newly reachable helpers. The
coherent revision clips widened rectangle bounds before backend expansion,
scans only visible circle rows with an exact bounded i64 floor-square-root,
and interpolates gradient channels in i64 using each visible row's original
source offset. Three further authored literal-pixel cases cover maximum-width
outlines, i32MAX-radius circles, and the final two rows of a huge gradient.
These checks remain UNRUN and prior held source packets remain historical.


The follow-up review also rejected a billion-point near-axis CPU walk.
The revised line owner skips directly to the stroke-expanded viewport using
the original Bresenham phase: the dominant coordinate step k determines the
minor step as floor((k*minor_span+(major_span-1)/2)/major_span). This retains
strict half-tie rounding toward the starting minor coordinate, including
reversed endpoints, rather than restarting the recurrence at a clipped point.
Axis lines remain one clipped run. Non-axis masked host work is explicitly
limited to max(4096, framebuffer_width*framebuffer_height) centre steps per
call. An excessively thick stroke can expand the visible interval beyond that
budget; admission then records `line-host-work-budget-exceeded` before any
write, with completion state preserved. This is an explicit unsupported-work
domain, not partial drawing or invented successful rendering. The same shared
pure admission helper guards direct emulation calls. Near-axis and pre-write
refusal scenarios remain authored/UNRUN alongside the previous cases.

## 2026-11-12 presence verification (vulkan-mac lane, work/fix-vulkan-mac-20261112)

Statically re-verified the 2026-11-07 repair against `7a06b4aafd5` (it is
committed in this tree, not merely held):

- All five masked entrypoints gate on `mask_buf.len() > 0` and route to the
  shared host decompositions: `draw_line` (both axis/diagonal routes,
  `backend_vulkan.spl:1426`), `draw_circle` (`:1486`),
  `draw_circle_filled` (`:1490`), `draw_triangle_filled` (`:1530`),
  `draw_gradient_rect` (`:1556`); unmasked branches keep the device kernels.
- The arithmetic-domain repairs are present in `backend_emu.spl`:
  `emu_line_host_work_admitted_v1` budget guard (max(4096, w*h) centre
  steps, refusal before any write), i64-widened line error/doubled-error,
  axis single-run stamping, i64 triangle edge functions with
  `triangle-dispatch-size-invalid` span refusal and framebuffer-intersected
  scan bounds, clipped rectangle bounds, bounded i64 circle floor-sqrt, and
  i64 gradient channel interpolation.
- The device-free regression spec
  `test/01_unit/lib/gpu/engine2d/backend_vulkan_mask_plane_spec.spl` exists
  (4x2 pixel oracles for all five entrypoints, both line routes, negative
  radius, unknown-completion and extreme-span refusals).

Runtime execution of the spec is still UNRUN on this host: the Oct-31 seed
fails semantically on current src/lib (`byte_len`), and the provisional
stage2 binary has no test/run command. Vulkan-vs-software masked-scene
readback parity (`native_shader_backend_readback_matrix_spec.spl`) likewise
awaits the admitted compiler. Status: fix-implemented-verification-pending
(no new source change this lane).

## 2026-12-04 Windows run (seed simple-local-20261202-carbon)

`backend_vulkan_mask_plane_spec.spl` was RUN: 24/26 before, 25/26 after.

- Fixed (REQ-LIB-GPU-VKMASK-002): a later refactor dropped the translucent
  arm that ba79ea67293 had ahead of the mask arm, so a masked translucent
  rect went through `draw_image` (copy) and overwrote the destination with
  the raw colour. The masked arm of `_draw_rect_filled_impl` now sends
  `color_a < 255` to `draw_image_blend`, which still honours the stencil.
- Still RED (REQ-LIB-GPU-VKMASK-026, thick-run overlap): the routing is now
  right, but the overlap pixel is `0xC0112234` against the oracle's
  `0xBF112233`, and the first fallback reason is `image-blend-host-fallback`
  against the oracle's `image-copy-host-fallback`. The value comes from
  `blend_solid` (Chrome's solid-fill rule, used by `_emu_blend_over`), which
  replaced the straight-alpha formula that the oracle comment assumes.
  Owner decision needed: re-derive the oracle from `blend_solid`, or treat
  the RGB drift on an identical-colour overlap as a blend bug.

Status unchanged: fix-implemented-verification-pending.

## 2026-12-05 REQ-026 owner decision (blend result accepted)

Owner accepted the blend-path result for REQ-LIB-GPU-VKMASK-026: a translucent
fill through a stencil mask goes SRC_OVER via `draw_image_blend` /
`blend` (image rule, `_blend_premul_over`), not the image-copy result. Re-run on the carbon seed showed the
real overlap pixel is `0xC0112134`; the `0xC0112234` in the 2026-12-04 note
above was a mis-transcription (G byte 0x22 is wrong). Hand check,
src/lib/gc_async_mut/gpu/engine2d/color.spl:80-83 (dst alpha 128): oa=192; G=34 -> p=25 -> 33=0x21; B=51 ->
52=0x34; R=17. Oracle is now `0xC0112134`, reason `image-blend-host-fallback`.
