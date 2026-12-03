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

## Update 2026-12-03: the hop is wired for an offscreen Vulkan compositor (R8)

The hosted compositor has a consumer on the device that needs no window
swapchain: `HostCompositor.render_frame_engine2d` with a Vulkan
`Engine2dCompositorBackend` executes the WM Draw IR on an offscreen Vulkan
engine and reads the finished desktop back once for its CPU presenter. Before
this change each GUI window was read back and re-uploaded on the way into
that engine. Now, in that case only:

1. **Producer.** `_taskbar_render_input` calls
   `GuiContentEngineCache.render_device_resident` (no present, no readback,
   `finalize_compute_frame_no_readback`, admitted only on a `device-retained`,
   `no_readback` receipt on the executor's device).
2. **Pixel-free frame.** The window's `WmContentFrame` has no pixels,
   `engine2d_status == "device_resident"`, and the producer's frame token
   where a pixel frame carries its checksum
   (`wm_gui_content_frame_device_resident`). It is admitted only through
   `wm_content_frame_device_resident_valid`, by the Draw IR composition
   builder and by `shared_wm_top_device_content_frame_index`. Every pixel
   consumer still requires pixels and a matching checksum.
3. **Consumer.** The image command resolves to
   `engine2d_resolved_draw_ir_device_image(uri, w, h, layer)` and the executor
   composites the layer with `draw_ir_composite_device_milli`, clipped as the
   pixel path crops. A GUI frame starts with an opaque surface fill, so
   SRC_OVER equals the pixel path's replace.
4. **Fail closed.** A producer decline, a device mismatch or a superseded
   frame keeps `render_selected`. An executor that cannot draw a device image
   reports `image-device-layer`, the frame is rejected, the compatibility
   renderer draws it from pixels, and the hop is stopped for that compositor
   (`gui_content_device_hop_off`, logged once). Only a concrete `vulkan`
   selection is admitted; `cuda_vulkan` declines.

Still open: the window swapchain executor (`window_present_enabled()`) keeps
the pixel path. Its resource snapshot (`SimpleOsHostGpuImageResource`) is
built from pixels and it cannot run on this host (todo row 518).

Evidence: `test/05_perf/gui/gui_content_ondevice_present_hop_spec.spl`;
numbers in `doc/10_metrics/ui/gpu_offload/ondevice_present_handover_2026-12-01.md`.
