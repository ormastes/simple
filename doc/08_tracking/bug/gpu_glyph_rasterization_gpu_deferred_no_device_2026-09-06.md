# GPU glyph rasterization is NOT-STARTED on Vulkan and Metal; deferred for want of a device

Date: 2026-09-06
Status: DEFERRED (no device on the reference host) — re-confirmed 2026-11-11 (lane ne11); deferral still stands, see addendum
Area: lib / gc_async_mut / gpu / engine2d — font offload

All `file:line` below were read at `origin/main` `461e48379ff` (2026-09-06).
Re-anchor by symbol before trusting a line number on a later tip.

## Symptom

Neither the Vulkan nor the Metal 2D backend rasterizes glyphs on the GPU. Both
rasterize on the CPU and then move already-lit pixels to the device:

| backend | what actually happens | file:line |
|---|---|---|
| Vulkan, bitmap default font | `text_blit_buffer` CPU raster, then `draw_image_blend` | `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl` `me draw_text` / `me draw_text_bg` |
| Metal, hi-res text | host `_hires_glyph_coverage` raster, then blit | `src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl` `me draw_text_hires` |
| both, atlas lane | atlas **lookup + composite**, not rasterization | `src/lib/common/gpu/font_atlas_composite.spl` `font_atlas_subrect_pixels` |

**The atlas blit is a lookup, not a raster.** `kernel_glyph_atlas_blit`
(`backend_metal.spl:708`, `:1914`) samples an atlas the host already filled and
composites coverage; it computes no outline, no coverage, no scan conversion.
Conflating the two is the recurring reading error this record exists to stop —
"Metal blits glyphs on the GPU" is true and is *not* "Metal rasterizes glyphs on
the GPU".

## What already exists, so the gap is narrower than "no GPU glyph work"

- **Bitmap glyph raster on the generated-kernel lane is real and present** for
  three providers: `cuda_session.spl:394`, `opencl_session.spl:417`,
  `rocm_session.spl:242`, each `me bitmap_glyph_raster_kernel(width, height,
  args_ptr)`. That is a genuine GPU rasterizer for the 5x7 bitmap font.
- **Metal blits bitmap glyphs on-GPU** through the atlas kernel above.
- **Vulkan's font-atlas composite lane is real** (`backend_vulkan_font.spl`,
  fenced dispatch), and `Engine2D.draw_text` already routes TTF/vector text into
  it (`engine.spl` `me draw_text` -> `draw_text_configured` ->
  `_draw_font_batch_staged` -> `_draw_font_batch_plan`). PR #422 (OPEN as of
  2026-09-06) adds the bitmap 5x7 path to that same lane.

The missing piece is therefore specifically: **a GPU *vector* (outline ->
coverage) rasterizer for Vulkan and Metal.** Nothing else.

## Why it is deferred rather than built

1. **No GPU device on this host.** A rasterizer is a pixel-correctness claim;
   every device-free proof available here (word-layout parity, frame-contract
   predicates, CPU twins) pins the *plumbing*, never a rasterized pixel. Building
   one and shipping it green from device-free specs would manufacture exactly the
   class of false evidence PR #410 was opened to remove.
2. **No Metal device evidence exists on this machine at all** — see the DirectX
   record's sibling note and the wiki entry; `build/test-macos-metal-render-log-pass/capture.env`
   is a hand-written fixture (literal `macos_metal_gpu_capture_artifact_magic=XCODE-GPUTRACE`,
   with `-fail`, `-bad-capture-magic`, `-missing-inputs` sibling fixture dirs),
   and `doc/08_tracking/test/test_result.md` records both Metal perf specs as
   `unknown`, never a pass.
3. The narrower verifiable step (bitmap text -> existing Vulkan atlas lane) was
   taken instead, in PR #422.

The existing `# TODO: [gpu]` markers for this gap **stay TODOs**. Deferred is not
done; do not convert them to NOTE (`.claude/rules/code-style.md`).

## Closing evidence (what flips Status)

A real GPU device that rasterizes glyphs, with a captured trace:

- a Vulkan or Metal host that executes an outline -> coverage kernel, and
- a captured frame trace from that device (RenderDoc `.rdc` / Xcode `.gputrace`
  produced by the tool, **not** a hand-written `capture.env`), and
- readback whose provenance is `device_readback` — not `cpu_fallback`,
  `host_cache_after_device_copy`, `completion_unknown` or `readback_failed`
  (`backend_vulkan.spl:1468-1519` emits all five literals), and
- a pixel diff against the CPU rasterizer for the same face/size, recorded.

Anything short of all four leaves this record OPEN.

---

## 2026-11-11 addendum — lane ne11 (P3 traverse, batch ne11)

**Verdict: DEFERRED re-confirmed — keep OPEN (hardware-gated, BLOCKED on this lane).**

- The gap is unchanged by design: no GPU *vector* (outline -> coverage) glyph
  rasterizer exists for Vulkan or Metal on the current tip; CPU raster + device
  blit remains the architecture (`engine2d/backend_vulkan.spl` `draw_text`,
  `backend_metal.spl` `draw_text_hires`, `font_atlas_composite.spl`).
- This Windows P3 lane has no Vulkan/Metal device evidence path; the four-part
  closing evidence (executed outline->coverage kernel, tool-produced
  `.rdc`/`.gputrace`, `device_readback` provenance, recorded pixel diff vs CPU)
  cannot be manufactured here, and this record explicitly forbids device-free
  closure.
- Grant: a lane with a real GPU — Linux Vulkan host under RenderDoc
  (`sh scripts/check/check-gui-vulkan-window.shs`-class capture + a new
  outline->coverage kernel spec), or a macOS Metal host producing an Xcode
  `.gputrace` — owns closure. Until then the `# TODO: [gpu]` markers correctly
  stay TODO per `.claude/rules/code-style.md`.


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: DEFERRED re-confirmed — unchanged from the 2026-11-11 ne11 addendum.
No GPU *vector* (outline -> coverage) glyph rasterizer for Vulkan or Metal
exists at this tip; CPU raster + device blit remains the architecture, and the
four-part closing evidence (executed outline->coverage kernel, tool-produced
`.rdc`/`.gputrace`, `device_readback` provenance, recorded pixel diff vs CPU)
cannot be manufactured on this device-free Windows lane. The `# TODO: [gpu]`
markers correctly remain TODOs. Grant unchanged: a real-GPU lane (Linux
Vulkan under RenderDoc, or macOS Metal producing an Xcode `.gputrace`) owns
closure.

## 2026-12-09 Apple M4 Status Note

- CPU `sfnt_glyf` glyph outline rasterization + GPU atlas upload/blit remains the active implementation (`test/02_integration/rendering/sfnt_glyf_bungee_native_probe.spl` passes natively on Apple M4 with `sfnt_glyf_bungee_native_status=pass width=62 height=72 pixels=4464`).
- No GPU outline-to-coverage compute/fragment glyph rasterizer or Xcode `.gputrace` capture exists on this branch; **recommended DB status: remain `open`**.
