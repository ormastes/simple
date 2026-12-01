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
