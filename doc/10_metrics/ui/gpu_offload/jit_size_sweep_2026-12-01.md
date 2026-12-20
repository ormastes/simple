# GPU offload JIT size sweep, 2D scene (2026-12-01)

**Question:** under the JIT (the product path), does any GPU lane beat the CPU
software renderer, and at what frame size? Replan item 1
(`doc/03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md`).

## Setup

- Seed `/home/yoon/.cache/cargo-target-gpu-w6-interpvk/release/simple`,
  sha256 `fde4833268c47bdf`, `--features vulkan,cuda`, run with `simple run`
  (cranelift JIT, `gpu_perf_engine()` = `jit`).
- GB10 (aarch64), NVIDIA ICD, tree `origin/release/1.0.0` at the time of the
  run, `systemd-run --user --scope -p MemoryMax=14G`.
- Scene: the `gpu_offload_2d_perf_spec.spl` scene (clear, filled / alpha /
  rounded rects, circle, triangle, gradient, two 32x32 images) with every
  coordinate scaled by `W/256`, `H/256`.
- Per lane: one retained engine, one warm frame, then the median of 5 frames
  of `draw_scene` + `read_pixels_with_source()`, i.e. **including** the full
  readback. Every GPU frame is `device_readback` and **0 px** against the
  software frame of the same size.
- One run each, two runs for 720p / 1080p / 4K (second run in reverse size
  order). The probe is not committed (one-off measurement).

## Result (median ms per frame, ratio = GPU / software)

| size | software | vulkan | cuda | cuda_vulkan |
|---|---|---|---|---|
| 256x256 | 0.45 | 0.27 (0.61x) | 1.44 (3.2x) | 0.72 (1.6x) |
| 512x512 | 2.02 | **0.50 (0.25x)** | 5.30 (2.6x) | 0.61 (0.30x) |
| 1280x720 | 4.46 / 4.87 | **1.19 / 1.79 (0.27-0.37x)** | 18.4 / 15.5 (3.2-4.1x) | 6.85 / 5.17 (1.1-1.5x) |
| 1920x1080 | 12.0 / 11.3 | 12.2 / 12.6 (1.0-1.1x) | 49.2 / 50.1 (4.1-4.4x) | 11.5 / 11.9 (0.96-1.05x) |
| 3840x2160 | 53.7 / 55.7 | 307 / 302 (5.4-5.7x) | 450 / 936 (8-17x) | 44 / 568 (0.8-10x) |

**There is a crossover, and it is not monotonic.** Vulkan beats software 2.7-4x
from 512x512 to 1280x720, ties at 1080p, and loses 5.5x at 4K. CUDA loses at
every size. cuda_vulkan is unstable at 4K (44 vs 568 ms between runs).

## Why GPU stops winning at 1080p: readback, not the GPU

Phase split, Vulkan, one engine, median of 3:

| size | clear + readback | draw (record) | readback after draw |
|---|---|---|---|
| 1920x1080 | 11.7 ms | 0.73 ms | 11.9 ms |
| 3840x2160 | 238 ms | 0.88 ms | 232 ms |

Drawing is under 1 ms at every size; the frame is the readback. Instrumenting
`VulkanBackend.read_pixels_with_source` (`backend_vulkan.spl`) on the full-frame
path:

| step | 1080p | 4K |
|---|---|---|
| `vulkan_sffi_readback_u32_alloc` (gated off under the JIT, returns `[]`) | 0 | 0 |
| `pixels = [0u32; w*h]` | 2.7-4.6 ms | 1.6-20.7 ms |
| native fill `vulkan_sffi_readback_u32_into` | 0.69 ms | 2.9-3.0 ms |
| **`self.host_buf = pixels`** | **2.0-4.5 ms** | **28-278 ms** |

The native download is fast (3 ms for 33 MB at 4K). The cost is the host
mirror store: binding the fresh `pixels` local into the `host_buf` field is a
PLACE bind of an array, which the seed JIT lowers to a full `rt_array_copy`
(value semantics) and never frees the previous mirror (the S2 gap in
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`, same class
as `doc/08_tracking/bug/2026-11-24_native_struct_array_field_read_leaks_copy.md`).
That copy grows superlinearly with size and with process RSS.

Filed: `doc/08_tracking/bug/vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`.

## What this means for "perf faster"

- Under the JIT, Vulkan 2D already beats software for 512x512 .. 1280x720
  frames (with readback every frame), and GUI windows on every GPU lane
  (#13176: vulkan 3.60x, cuda_vulkan 3.76x, cuda 2.64x).
- Above 1080p every lane is bound by the host-side copy of the readback, not by
  the GPU. Removing that copy (or not reading back at all when the frame is
  presented on the device) is the next perf item, ahead of any GPU kernel work.
- CUDA's 2D lane is 3-17x slower than software at every size; its per-op
  launch/sync cost was not split here (split: `cuda_2d_frame_split_2026-12-01.md`).

## Update 2026-12-01: readback copy removed in the backend (partial fix)

`doc/08_tracking/bug/vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`
(fix, ownership rule, full before/after). The attribution above was
incomplete: the cost is what a FRESH frame-sized array costs (66 MB at 4K:
2-340 ms on a busy host, mechanism not located; filling an existing one is a
flat 2.4 ms), and the old readback made two per frame. The backend now makes
one, hands it to the caller, and seeds its mirror in place.

`test/05_perf/graphics_2d/vulkan_readback_large_frame_perf_spec.spl`, same seed
(`fde4833268c47bdf`), JIT, lane order alternated, 12 frames after 6 warm,
0 px and `device_readback` on every frame. Ratio = Vulkan median / fastest
software frame of the same run.

| size, caller | software (fastest frame) | vulkan median | cuda_vulkan median |
|---|---|---|---|
| 1920x1080, frames released (4 runs) | 8.2-9.8 ms | 3.7-4.4 ms (0.38-0.50x) | 2.7 ms |
| 3840x2160, frames released (4 runs) | 31.3-51.0 ms | 9.2-10.8 ms (0.19-0.32x) | 7.4-10.1 ms |
| 1920x1080, frames kept (2 runs) | 14.2 / 8.3 ms | 8.0 / 8.8 ms (0.56x / 1.06x) | 2.5 / 7.2 ms |
| 3840x2160, frames kept (3 runs) | 65.8 / 347 / 50.2 ms | 344 / 28.8 / 285 ms (5.2x / 0.08x / 5.7x) | 351 / 440 / 263 ms |

The crossover is gone only for a caller that RELEASES each frame
(`rt_array_free`); no product caller does today. A caller that keeps every
frame still pays one fresh array per readback, so 4K remains erratic and
loses to software in two of three runs -- the open item in the bug record
(seed S2, or consumers releasing the frame they replace).
