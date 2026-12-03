# On-device present path: design and 1.0.0 verdict (2026-12-01)

Replan item 5 (`gpu_offload_replan_for_fable_2026-12-01.md`): "an on-device
present path that skips readback — readback is the whole frame cost from 1080p
up" (`doc/10_metrics/ui/gpu_offload/jit_size_sweep_2026-12-01.md`).

**Verdict.** The device-side path already exists and is proven here at 0 px.
The one hop that still reads every frame back only to re-upload it — a GUI
content window into the Vulkan-window compositor — is **not wired in 1.0.0**:
its only consumer is the hosted WM on a real window swapchain, and no ICD on
the GPU host exposes a window surface extension (evidence below). This
change lands the design and two specs that pin the proven parts. No product
code changes.

## Where a GPU frame reaches the screen today

| hop | code | readback? |
|---|---|---|
| Engine2D `present()` | `VulkanBackend.present` (`backend_vulkan.spl`) | yes — it is a host-cache refresh (`_refresh_host_full` / `_refresh_host_damage`), not a present |
| compositor -> screen, default | `hosted_entry.spl` `hosted_winit_present_pure_simple_pixels` | yes, and required: the consumer is a CPU blit (`rt_winit_window_present_staged`) |
| compositor -> screen, `SIMPLE_GUI_BACKEND=vulkan-window` | `Engine2dCompositorBackend.render_draw_ir_composition_resources_window_revision_damaged` -> `present_window_device` | **no** — swapchain present with damage regions, receipt `no_readback` |
| embedded surface inside one Draw IR composition | `draw_ir_adv.spl` -> `Engine2D.draw_ir_composite_device_milli` | **no** on Vulkan / cuda_vulkan |
| GUI content window -> compositor | `GuiContentEngineCache.render_selected` (`gui_content_renderer.spl`), called per window per frame from `host_compositor_core.spl` | **yes, always**: full render + full readback into `WmContentFrame.pixels`, checksum, copy, then re-upload as `simpleos_host_gpu_image_resource(..., frame.pixels)` |

So the swapchain present is done. The remaining round trip is the last row,
and only when the compositor itself is on the device (third row). With the
default CPU compositor the readback is the product: a CPU consumer needs
pixels.

Two smaller facts found on the way:

- `Engine2D.read_pixels_region` on Vulkan is one whole-frame read plus a host
  crop (`engine.spl`, "D9 seam"). "Read back only the damage rects" is true
  for `present()`'s mirror refresh, not for a region read.
- The content window is re-rendered and read back on every compositor frame,
  changed or not.

## Design: the smallest correct path

Same device is by construction: the runtime holds one device
(`vulkan_graphics_runtime_swapchain.rs`, `STATE.device`; window present must
initialise "before Vulkan resources"), and `VulkanBackend.init_shared` engines
allocate on it. The headless spec asserts equal device identity.

1. **Producer.** In the `executor.window_present_enabled()` branch only, a GUI
   content window renders on its retained engine with no readback
   (`engine2d_draw_ir_adv_composition_owner_with_images(..., false, ...)`,
   then `finalize_compute_frame_no_readback`). The frame it hands over is
   pixel-free: window id, size, revisions, framebuffer handle, device
   identity, and its own provenance label (`device_resident`, never
   `device_readback`). The GPU lane is proven by
   `_gui_gpu_lane_failure_reason(..., false)` plus the finalize receipt.
2. **Consumer.** The compositor draws that window's image command with
   `draw_image_layer_device(handle, x, y, w, h, 1000)` — the same SRC_OVER
   kernel `draw_image_blend` uses for an uploaded image — inside the same
   compositor frame, before the cache can release the engine.
3. **Readback on demand.** `read_pixels_with_source()` on the retained content
   engine reseeds the host mirror from the device (the finalize invalidated
   it), so evidence capture, oracles and tests still get exact pixels.
4. **Fallback.** A CPU compositor, a different device, a scaled or cropped
   image, an `engine_ok == false` frame, or any device decline keeps today's
   pixel path. Nothing is inferred; the fallback is the existing code.

## Why it is not wired in 1.0.0

- **The pixel contract is everywhere on that path.** `WmContentFrame`
  admission requires `pixels.len() == w*h` and
  `checksum == wm_content_frame_checksum(pixels)` (`host_compositor_core.spl`,
  three sites); `SimpleOsHostGpuImageResource` and
  `Engine2dResolvedDrawIrImage` are validated, opacity-scanned and
  damage-cropped from `pixels` (`draw_ir_adv.spl`
  `_engine2d_draw_ir_valid_resolved_image`,
  `_engine2d_draw_ir_materialize_image_damage`); the retained-window key
  compares resources (`engine2d_window_revision_exact_match`). A device
  handle has to be admitted at each of them, fail closed.
- **No window swapchain can be created on the GPU host.** The consumer
  exists only with `SIMPLE_GUI_BACKEND=vulkan-window`, which builds an Xlib
  surface (`Surface::new_xlib`, both the runtime-owned and the external
  window entry points). Under the Xvfb at `:99`, `vulkaninfo` lists no
  `VK_KHR_xlib_surface` or `VK_KHR_xcb_surface` for either ICD (NVIDIA:
  `VK_KHR_surface`, `VK_EXT_display_surface_counter`; lavapipe:
  `VK_KHR_surface`, `VK_EXT_headless_surface`), and
  `Engine2D.create_vulkan_window_present` aborts with `Unable to load
  create_xlib_surface_khr` (rc 134; filed as
  `doc/08_tracking/bug/vulkan_window_present_panics_without_xlib_surface_2026-12-01.md`).
  The NVIDIA ICD also rejects the headless swapchain: `VK_EXT_headless_surface
  was not enabled by this Vulkan instance`. The hosted WM itself was not
  launched. Changing a fail-closed WM admission contract with no end-to-end
  run is how a blank or stale window ships.

Order for the follow-up (post-1.0.0, or earlier once a window swapchain runs):
device-layer variant of the resolved image + executor arm (unit-testable on
the GPU host), pixel-free content frame admission, then the compositor branch,
with the hosted WM evidence run as the gate.

## What is proven now

`test/05_perf/gui/gpu_offload_ondevice_present_spec.spl` — two
retained engines on one device; host round trip (full readback +
`draw_image_blend` re-upload) against device-resident handover
(`draw_ir_composite_device_milli` + `finalize_compute_frame_no_readback`).
Receipt `device-retained`, `no_readback`; on-demand readback
`device_readback`, 0 px against the software round trip at every size.

`test/03_system/gpu/vulkan_headless_present_device_layer_spec.spl` — a
swapchain owner presents a shared-session layer: same device identity,
receipt `headless-swapchain`, `device_present`, `no_readback`, 0 readback
bytes, and 0 px on demand. Runs on lavapipe; prints `not exercised` on an ICD
without `VK_EXT_headless_surface`.

Measured numbers: `doc/10_metrics/ui/gpu_offload/ondevice_present_handover_2026-12-01.md`.

## Update 2026-12-03: producer and consumer hop wired (R8)

Steps 1-4 of the design exist as product code on `GuiContentEngineCache`
(`gui_content_renderer.spl`), additive to `render_selected`:

- `render_device_resident(...)` -> `GuiContentDeviceFrame`: renders on the
  window's retained Vulkan engine through
  `engine2d_draw_ir_adv_composition_owner_device_resident_with_images` (no
  present, no readback), finalizes with `finalize_compute_frame_no_readback`
  and admits the frame only on a `device-retained`, `no_readback` receipt.
  The frame carries no pixels; its provenance is `device_resident`.
- `composite_device_frame(frame, target, x, y)`: SRC_OVER, unscaled, through
  `draw_ir_composite_device_milli`. Declines, leaving the target untouched,
  for a CPU consumer, a different device, a frame superseded by a newer one
  on its engine (receipt frame index), or a released producer.
- `read_device_frame(frame)`: readback on demand, `device_readback`.
- Only a concrete `vulkan` selection is admitted. `cuda_vulkan` declines (its
  engine exposes no frame receipt to bind the handover to).

Still open, unchanged from "Why it is not wired": the compositor branch in
`host_compositor_core.spl` (pixel-free `WmContentFrame` admission and the
device-layer arm of the window executor). It runs only with a window
swapchain, which this host cannot create (todo row 518).

Evidence: `test/05_perf/gui/gui_content_ondevice_present_hop_spec.spl`;
numbers in `doc/10_metrics/ui/gpu_offload/ondevice_present_handover_2026-12-01.md`.
