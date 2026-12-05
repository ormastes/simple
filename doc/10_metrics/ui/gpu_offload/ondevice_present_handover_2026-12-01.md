# On-device handover vs host round trip, two engines on one device (2026-12-01)

**Question:** when the consumer of a GPU frame is on the same device, what does
keeping the frame there save over reading it back and re-uploading it? Replan
item 5; design `doc/03_plan/ui/gpu_offload/ondevice_present_path_2026-12-01.md`.

## Setup

- Seed `/home/yoon/.cache/cargo-target-gpu-w6-interpvk/release/simple`,
  sha256 `fde4833268c47bdf`, `SIMPLE_JIT_SPEC_ENTRY=1 simple run`
  (cranelift JIT), `systemd-run --user --scope -p MemoryMax=12G`, under the
  shared GPU perf lock.
- GB10 (aarch64), NVIDIA ICD, tree `origin/release/1.0.0` at `222994913cd`
  (before the readback in-place lane, `work/vulkan-readback-inplace-20261201`).
- Spec `test/05_perf/gui/gpu_offload_ondevice_present_spec.spl`: a producer
  engine draws a translucent layer; a consumer engine clears to an opaque
  colour and receives it. Both retained, both Vulkan, one device.
  - host round trip: `read_pixels_with_source()` on the producer,
    `draw_image_blend` on the consumer;
  - device resident: `draw_ir_composite_device_milli` on the consumer.
  Both arms end when the consumer's `finalize_compute_frame_no_readback()`
  returns (batch submitted, fence waited). The proof readback is outside the
  timed span.
- Median of 5 frames per arm after one warm frame; the arm that runs first
  alternates every frame. Three exercised runs.

## Result (median ms per frame)

| size | host round trip | device resident | ratio |
|---|---|---|---|
| 256x256 | 0.46 / 0.55 / 0.60 | 0.25 / 0.25 / 0.37 | 0.45-0.61x |
| 1920x1080 | 15.5 / 17.0 / 17.2 | 0.49 / 0.50 / 0.62 | 0.029-0.036x |
| 3840x2160 | 591 / 227 / 411 | 1.21 / 1.18 / 1.13 | 0.002-0.005x |

Every frame of both arms, at every size: on-demand readback of the consumer is
`device_readback` and **0 px** against the software round trip. The
device-resident frame's receipt is `device-retained`, `no_readback`, 0 readback
bytes.

The device-resident time is flat in the frame size (0.25 -> 1.2 ms for 127x
the pixels); the host round trip is the readback, and at 4K it is also
unstable (227-591 ms), the same host-mirror copy the size sweep found
(`jit_size_sweep_2026-12-01.md`). The in-place readback lane will lower the
host column; it cannot reach the device column, which transfers no pixels.

## Swapchain consumer

`test/03_system/gpu/vulkan_headless_present_device_layer_spec.spl`, lavapipe
(`lvp_icd.json`), 256x256, JIT and interpreter: shared-session layer and
swapchain owner report the same device; `present_headless_device` receipt is
`headless-swapchain`, `device_present`, `no_readback`, 262144 bytes copied
device-to-swapchain, 0 readback bytes; on-demand readback 0 px. Not timed
(lavapipe is a CPU rasteriser).

## Not measured

- `cuda_vulkan` under the JIT: not exercised in any run (`shared CUDA session
  failed`, then `vkCreateDevice ... VK_ERROR_INITIALIZATION_FAILED`). It ran
  once under the interpreter at 256x256: 0 px both arms, 7.6 ms host round
  trip, 3.9 ms device resident (Vulkan in the same run: 12.3 / 5.9 ms). It has
  no Vulkan frame receipt, so its receipt fields are not asserted.
- 4 of 7 runs exercised no GPU lane: `vkCreateDevice` failed all 5 attempts
  on the shared GB10. The spec printed `not exercised`, asserted nothing for
  the lane, and still reported 1 passed. The three runs above are the three
  that ran.
- A window swapchain on the NVIDIA device: none could be created on this host
  (see the design note).
- The hosted WM end to end: the device-resident content-window path is not
  wired.

## 2026-12-03: the product hop (GUI content window -> offscreen Vulkan compositor)

Replan item R8. With a Vulkan `Engine2dCompositorBackend`,
`HostCompositor.render_frame_engine2d` leaves each GUI window on its retained
engine and the Draw IR executor composites the device layer (design update in
`doc/03_plan/ui/gpu_offload/ondevice_present_path_2026-12-01.md`). Spec
`test/05_perf/gui/gui_content_ondevice_present_hop_spec.spl`.

- Binary `bin/local/simple`, seed rev `0ddecf0d828a`, features `vulkan,cuda`,
  sha256 `ea197a5440096eb5`, 54,272,768 bytes, cranelift JIT
  (`SIMPLE_JIT_SPEC_ENTRY=1`), NVIDIA ICD, `MemoryMax=12G`, tree
  `origin/release/1.0.0` at `c88dd46de64` plus this change. One run each; the
  4K timing under the shared GPU perf lock.
- Scene: headless host, 1280x800 desktop, one GUI window with a 592x464
  content rect (label, two buttons, checkbox toggled every frame). The control
  is a second host with the hop switched off (`gui_content_device_hop_off`).

| check | device hop | pixel hop (control) |
|---|---|---|
| full-surface readbacks, 8 frames (`vulkan_readback_count`) | 8 | 16 |
| other device->host copies, 8 frames (`vulkan_host_mirror_refresh_count`; a bare `present()` moves it by 1) | 0 | 0 |
| window receipt | `device_resident`, 0 pixels | `device_readback` |
| content rect vs one-shot software render | 0 px | 0 px |
| whole desktop, device host vs control host | 0 px | |
| churn, 40 frames: array capacity per frame | 2,277 KB | 2,277 KB |
| churn, 40 frames: RSS per frame, summed over the render calls | 8.6 MB | 8.4 MB |
| churn, 300 frames: array capacity / RSS per frame | 2,332 KB / 8.7 MB | 2,277 KB / 8.4 MB |
| device memory over the 300-frame churn (`nvidia-smi`, sampled every 2 s) | 346 MiB at all 12 samples | 346 MiB at all 11 samples |
| 3840x2160 desktop, 3760x2000 window, whole frame, median of 5, arms alternated, two runs | 248.7 ms, 376.1 ms | 486.5 ms, 430.0 ms |

The 4K runs shared the host with other jobs; the second ran beside a lint
batch. The one readback per frame that remains is the compositor's own result for
its CPU presenter; the window no longer adds one. The per-frame capacity and
RSS growth of this lane is the same on both hops (it predates this change;
capacity is recorded in
`doc/08_tracking/bug/host_compositor_draw_ir_frame_residue_2026-12-03.md`).

Unchanged paths, base `c88dd46de64` against this change: the desktop above
the taskbar (the taskbar holds a clock) has the same FNV-1a over all pixels
on the direct lane, the software executor and the Vulkan executor, for four
frames each with the checkbox alternated, and on both executors again with a
second window over the first and a third hanging off the desktop edge (20
lines compared, identical). On
the Vulkan executor that compares the device hop with the base's pixel hop.

`SIMPLE_ARRAY_FREE_QUARANTINE=1`: 4 examples, 0 failures, rc 0, no HIT line.

Re-creating a content engine (resize) grows array capacity by about 59 MB on
either hop; filed as
`doc/08_tracking/bug/gui_content_engine_recreate_array_capacity_growth_2026-12-03.md`.

Not covered: a window swapchain executor (`window_present_enabled()`) keeps
the pixel path; it cannot run on this host (todo row 518).
