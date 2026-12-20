# Plain-CUDA Engine2D 2D frame split under the JIT (2026-12-01)

**Question:** where does a plain `cuda` Engine2D 2D frame spend its time, and
is there one cheap change that cuts it? Replan item 6
(`doc/03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md`).

**Answer:** not in CUDA. Kernel launches, stream sync, H2D and D2H together are
1-2% of the frame. 98% is host work after the download, in this order: the
readback checksum (65-79%), building the `[u32]` from the host buffer
(17-26%), the host-mirror store (2-11%). No single cheap change inside the CUDA
lane reaches the bar, so **no product change**; `cuda` stays a correctness
lane and `cuda_vulkan` is the perf lane.

## Setup

- Seed `/home/yoon/.cache/cargo-target-gpu-w6-interpvk/release/simple`,
  sha256 `fde4833268c47bdf08fc4a7f053c7a1989a1a4c6672ab5982079fc15f841558e`,
  `--features vulkan,cuda`, `SIMPLE_JIT_SPEC_ENTRY=1 simple run`
  (`gpu_perf_engine()` = `jit`).
- GB10 (aarch64), tree `origin/release/1.0.0` at `bb47476e4a4`,
  `systemd-run --user --scope -p MemoryMax=12G`, all runs serialized under the
  shared GPU perf lock. Host load was 11-15 from other lanes when sampled (around the late runs).
- Scene: the scaled `gpu_offload_2d_perf_spec.spl` scene of
  `jit_size_sweep_2026-12-01.md` (13 device ops per frame, two 32x32 images).
- One retained engine, one warm frame, 5 frames of `draw_scene` +
  `read_pixels_with_source()`. Every counted frame is `device_readback` and
  **0 px** against the software frame. Runs where the CUDA context did not come
  up (4 of 13, all at 4K) are not counted.
- Split: the existing `cuda_timing_*` per-op table of `backend_cuda.spl`, plus
  temporary sub-timers inside `read_pixels_with_source` and
  `_launch_image_kernel` (sync, D2H, `_read_u32_pixels_from_host`, mirror
  store, `engine2d_readback_with_identity`). The sub-timers and the probe are
  not committed. Timed pass first in one run and second in another at each
  size. 1080p and 4K columns show both runs. The 512x512 column is the one
  quiet run; the other three 512x512 runs, under load, gave 9.8, 49 and 70 ms
  frames with the same CUDA-side numbers.

## Split (ms per frame)

| step | 512x512 | 1920x1080 | 3840x2160 |
|---|---|---|---|
| software frame, same process | 1.7 | 10.2 / 10.3 | 43 / 52 |
| **cuda frame** | **5.4** | **48.5 / 52.2** | **133-165** |
| 11 kernel launches (clear, rects, circles, triangle, gradient) | 0.06 | 0.06 | 0.07 |
| 2 image draws (device alloc + H2D 4 KB + launch + sync + free) | 0.05 | 0.6 | 0.8 |
| stream sync, all calls (`img.sync` + readback sync) | 0.005 | 0.009 | 0.011 |
| D2H `cuda_memcpy_dtoh` of the frame | 0.03 | 0.15 | 0.56 |
| `_read_u32_pixels_from_host` (`rt_u32s_from_raw`, native) | 0.94 | 11.6 / 12.5 | 34 |
| mirror store `self.mirror.buf = pixels` | 0.13 | 5.3 / 6.2 | 8.5 |
| `engine2d_readback_with_identity` (pixel checksum, Simple) | 4.3 | 32.6 / 32.0 | 103 |

Everything CUDA does (launches, sync, H2D, D2H) is 0.14 ms at 512x512,
0.8 ms at 1080p and 1.4 ms at 4K. The rest is host code that runs after the
pixels are already in host memory.

## Findings

- **Launch and sync are not the cost.** A launch is about 5 us. The readback
  sync is about 1 us because the kernels have already finished. Batching the
  two per-image syncs into one per frame would save under 0.02 ms.
- **The checksum is 65-79% of the frame.** `engine2d_readback_rows` runs
  `engine2d_pixel_checksum` in Simple over every pixel: 12-16 ns per pixel
  under the JIT. The Vulkan lane does not pay it: its native readback
  (`vulkan_sffi_readback_u32_into`) returns the checksum.
- **The ratios compare unequal work.** `gpu_offload_2d_perf_spec.spl` and this
  probe time the software lane with `read_pixels()`, which computes no
  checksum, and the GPU lanes with `read_pixels_with_source()`, which does.
  The sweep's 12 ms software frame at 1080p is consistent with the same shape
  (the checksum alone is 32 ms there). Most of the "2.6-17x slower" is that
  checksum.
- **4K is not steady state.** In the run with the timed pass second, the same
  engine went from 138 ms to 866 ms per frame (checksum 497 ms, mirror store
  219 ms, array build 149 ms). In the other order, frames after the timed pass
  were 1503 / 133 / 114 / 114 / 402 ms. This is the drift already filed for
  Vulkan (the PLACE bind of an array into a field copies it and the old copy is
  not freed):
  `doc/08_tracking/bug/vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`.
  It explains the 450 vs 936 ms spread of the sweep.
- Under host load the two allocation-heavy steps spike (512x512 frames of
  10-166 ms in two loaded runs); the CUDA steps do not move.

## Candidates and decision

Bar: one change local to the CUDA lane that cuts the
1080p frame by at least 20% at 0 px. Only the row-width candidate was run as an A/B (same
pixels, both orders); the sync and mirror-store savings are read off the
sub-timers.

| candidate | 1080p saving | verdict |
|---|---|---|
| one sync per frame instead of one per image | < 0.02 ms (0.04%) | no |
| pass the real row width to the checksum (`row_len = w`, not 0) | 2.6-2.9 ms of 33 (5% of frame); checksums equal | no |
| drop the mirror store on readback, download lazily | 5-6 ms (11%) | no: below the bar, and a CPU-path op after a readback would pay a new download (GUI cuda glass) |
| native checksum over the host buffer | about 32 ms (65%) | not cheap: needs a new seed extern (`rt_write_u32s_to_raw_checksum` uses a different formula) |
| checksum-free `CudaBackend.read_pixels()` (today it is `read_pixels_with_source().pixels`: computes the checksum and drops it) | 0 for this frame, which needs `source`; up to 65% for `Engine2D.read_pixels()` callers | not measured: follow-up, see below |

**No product change.** Even with a native checksum the 1080p frame would be
about 18 ms against software's 10 ms, because the native array build alone is
12 ms. Plain CUDA beats software only when the frame is not read back to a
Simple array at all, which is the on-device present path
(`doc/03_plan/ui/gpu_offload/ondevice_present_path_2026-12-01.md`); `cuda_vulkan`
reads back through the Vulkan native path.

**Follow-up, not done here:** `Engine2D.read_pixels()` is documented as the
checksum-free readback, but on the `cuda` lane it still pays the checksum.
Callers exist outside tests (`web_render_engine2d_surface.spl`,
`bridge_drawing_compositor.spl`, `render_scene/engine2d_executor.spl`). Which
of them run per frame on a cuda GUI, web or IDE lane was not traced, so the
gain is unmeasured.

`cuda` is kept as a correctness lane: 0 px and `device_readback` stay asserted,
and the existing `*_cuda_*permille` rows in
`test/05_perf/gui/gpu_offload_perf_budgets.sdn` stay as regression ratchets.
