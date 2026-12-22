# Metal 2D and web rendering: correctness and performance plan (2026-12-22)

Extends `../metal_2d_web_gui_gpu_offload_roadmap.md` (M0-M4); that document's
frozen contracts are unchanged.

## Baseline (Apple M4, native LLVM build, `6bbfd89f48a`)

One 3840x2160 frame, clear plus shapes, GPU-only mode:

| Step | Time |
|---|---|
| Draw, submit, wait | 1.4 ms |
| Download from shared buffer | 0.9 ms |
| Checksum | 0.5 ms |
| Build `[u32]` from raw | 13.6 ms |
| Upload pack (`rt_write_u32s_to_raw`) | 145 ms |
| `read_pixels()` in total | 455 ms |

About 440 ms of the readback was a compiler-inserted element copy, not GPU work.

After phase 1, same probe and machine (a bootstrap build was running alongside,
so these are upper bounds); frame checksums are unchanged:

| Step | Before | After |
|---|---|---|
| `read_pixels()` 3840x2160 | 455 ms | 14.9 ms |
| `read_pixels()` 1920x1080 | 113 ms | 3.7 ms |
| Upload pack 3840x2160 | 145 ms | 28.9 ms |

## Phase 1: host-side cost (this change)

- Readback no longer returns the pixel array in a tuple.
- `rt_write_u32s_to_raw` validates the array once, not per element.
- All three pixel uploads share one packer. Bulk copy is the default
  (`SIMPLE_ONE_CALL_UPLOAD=0` opts out). An array longer than the staging buffer
  takes the counted loop; the bulk copy would have written past the buffer.
- `draw_image_scaled` and `draw_image_scaled_blend` send only the destination
  block instead of reading back and re-uploading the whole frame.

Check: `test/02_integration/rendering/engine2d_cpu_metal_parity_run.spl`
(native build; the Metal provider refuses interpreter mode).

## Phase 2: full-frame CPU round trips still on the Draw IR path

Ordered by use in the web/GUI Draw IR executor. Vulkan already has a device path
for each of the first four.

1. Blurred `draw_shadow_rect`: **in this change** (`kernel_shadow_rect`).
2. Translucent layers: **in this change** (`draw_layer_device`, existing composite
   kernel, layer framebuffer as the source). A layer partly outside the frame is
   now drawn; the readback path rejected it.
3. CSS opacity groups: **in this change** (`kernel_css_group_restore`, same entry
   point as item 2). Still open: lift the Metal exclusion in
   `_engine2d_draw_ir_retained_layer_batch` once damaged replay is proven on the
   device.
4. Radial and multi-stop gradients: port the gradient-table kernel.
5. Rounded-clip masks (`set_mask`): the mirror is authoritative while a mask is set.
6. Low use, keep on the CPU for now: ellipse, arc, bezier, polygon, polyline,
   image transform, blend modes.

## Phase 3: submission cost

Image, composite and atlas-text operations each use their own command buffer and
wait. Put them in the existing shape batch so a frame is one submit and one wait.

## Phase 4: present without readback

Present from the Metal buffer or texture directly (roadmap M3/M4). At 4K, even
the fixed readback costs about 15 ms, most of a 16.7 ms frame.

## Exit criteria

- Parity harness prints `PARITY: pass` for every scene, with no CPU fallback.
- Metal rows in `test/05_perf/gui/gpu_offload_perf_budgets.sdn` re-measured on
  the M4 and tightened.
- TODO-325 stays open until its trusted Stage-3 manifest exists.
