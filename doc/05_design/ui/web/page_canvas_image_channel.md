# Page `<canvas>` image channel (2026-12-03)

Goal: a `<canvas>` drawn by page script paints in Simple web frames, on
cpu_simd and Vulkan byte-identically, and matches Chrome 159's CPU raster
(the owner's reference since 2026-12-03).

## How `<img>` gets pixels today

- Layout Draw IR: `_html_draw_ir_image_command`
  (`simple_web_html_layout_renderer_paint_layout.spl`) emits a
  `DRAW_IR_COMMAND_IMAGE` with `image_uri = src` for `<img>` / `<video poster>`,
  and ONLY when that uri is in the caller's `[SimpleOsHostGpuImageResource]`
  list. Otherwise it emits nothing (the frame is unchanged).
- Execution: `engine2d_draw_ir_adv_composition_with_images`
  (`engine2d/draw_ir_adv.spl`) resolves the uri against the same list. A
  1:1 image goes to `engine.draw_image_blend` (CPU: `emu_draw_image_blend`;
  Vulkan: the native SRC_OVER image composite, host emu on fallback). A
  clipped image is cropped (nearest) on the CPU first.
- The list is a caller input. The `with_images` / readback entries thread it
  (`simple_web_layout_render_html_readback_engine2d_result_at_device_scale`
  passes it to layout AND execution); the plain 1x / at_device_scale pixel
  entries and `_web_draw_ir_choose_route` pass `[]`.

So the channel already exists. No new Draw IR command kind is needed.

## Design (smallest change)

1. **Draw IR.** `<canvas>` reuses `_html_draw_ir_image_command` with
   `image_uri = "simple-canvas:<n>"`, `n` = the canvas' ordinal among
   `<canvas>` nodes in document order. No resource => no command, so a
   script-less canvas (catalog `animation.html`) stays transparent and every
   page without a scripted canvas is byte-identical.
2. **JS bridge.** The session DOM shim (`browser_session.spl`,
   `__simple_dom_install`) gives a `CANVAS` element `getContext('2d')`, which
   returns a JS recorder. Each draw call appends one op line to the element;
   draw ops first record the style state they use (fillStyle, strokeStyle,
   lineWidth, join/cap/miter, globalAlpha, font), since property assignment
   cannot be intercepted. A gradient is a JS object with its stops,
   serialized into the op that uses it. Other kinds return `null`.
3. **Snapshot.** After `open_html` (scripts done, no rAF), one
   `eval_script("__simple_canvas_snapshot()")` returns every canvas in
   document order (`width`, `height`, ops). `page_canvas_replay.spl` replays
   the ops on a fresh `CanvasContext2D` (public API only), reads
   the dense ARGB bitmap (`to_argb_pixels`), and builds one resource
   per drawn canvas.
4. **Device scale.** Chrome keeps the bitmap at `width x height` and the
   compositor upscales it bilinearly (measured: an integer `fillRect` edge at
   DPR 4 is the ramp 1/8, 3/8, 5/8, 7/8 over device px 62..65, i.e.
   pixel-centre bilinear, clamped at the bitmap edge). The bridge does that
   resample ONCE on the CPU in premultiplied space, giving a
   `(w*k) x (h*k)` resource. The scaled command is then `(w*k) x (h*k)`
   too, so both backends only do a 1:1 SRC_OVER blit of identical bytes.
   At k = 1 the bitmap is used as is.
5. **Entries.** BrowserSession's own renders (`render`, `render_to_pixels`,
   `simple_web_render_html_with_scripts_to_rgba_pixels`) add the snapshot
   resources at 1x. For HTML-only callers (`web_render_page_ppm.spl`),
   `page_canvas_bridge.spl` runs a session, then a `_with_images` entry that
   also feeds the `SIMPLE_WEB_GPU_PAINT` route. All gate on `<canvas`.

## Byte identity, CPU vs Vulkan

Resampling and the canvas raster both run in shared Simple code, before the
backend. The backend sees one 1:1 SRC_OVER image blend and no GPU sampler or
filtering. Measured: Vulkan (nvidia ICD, strict) equals cpu_simd byte for
byte on the probe page (`page_canvas_render_chrome_spec.spl`).

## Limits (stated, not closed)

- Snapshot is the state after load: no rAF or timers, no live repaint.
- A canvas created by `createElement` after load is matched by document
  order, so it is correct only if it is not inserted before an existing canvas.
- CSS that resizes a canvas off its bitmap aspect falls to the executor's
  nearest crop, not bilinear.
- measureText sums ASCII hmtx advances that Simple installs in JS
  (`__simple_canvas_metrics`); other code points measure upem / 2.
- Edge AA inside the bitmap is `CanvasContext2D`'s, not Skia's. Earlier
  canvas PRs measured the residual.
- A canvas page re-replays its ops and skips the document cache per frame;
  `simple_web_layout_render_html_readback` (gpu-first presenter) takes no images.
