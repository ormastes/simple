# GPU offload JIT size sweep, Simple Web page (2026-12-01)

**Question:** under the JIT (the product path), at what page size does a GPU
lane beat the CPU software renderer for a Simple Web page, and what does a
small-page frame spend its time on? Replan items 3 and 4
(`doc/03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md`).
The 2D-scene sweep is `jit_size_sweep_2026-12-01.md`.

**Answer:**

- **It depends on the page, not only on the size.** On a text-heavy page
  `vulkan` and `cuda_vulkan` win from 1280x720 up (0.53-0.73x software) and tie
  at 320x200. On a sparse page `cuda_vulkan` wins from 1280x720 up (0.5-0.95x)
  and plain `vulkan` never wins (0.95-1.2x at every size up to 1080p).
- **Plain `cuda` loses or ties at every size** (correctness lane).
- **A small page is bound by host work that every lane pays:** executing the
  text commands is 40-60% of a 320x200 frame on software, `vulkan` and
  `cuda_vulkan`. GPU submit, fence and download together are under 15%.
- **`vulkan` loses to `cuda_vulkan` because of one host loop:** the font
  evidence pass after every Vulkan readback walks the whole frame twice in
  Simple (8.0 ms at 1280x720, 38% of the sparse-page frame).
- **At 3840x2160 software is not steady state** (frames of 64-2160 ms in one
  process as RSS grows), `vulkan` is steady at 100-104 ms, `cuda_vulkan` is
  27-30 ms in one run and 34-422 ms in the other, and the text-heavy page
  cannot be rendered on `vulkan` / `cuda_vulkan` inside 12 GB.

## Setup

- Seed `/home/yoon/dev/simple/bin/local/simple`, sha256
  `966cc231b23a79b8b8252444285787fdad47bdcd4efae37a923ab39735aeac89`
  (53039776 B, `--features vulkan,cuda`, the #13241 redeploy), checked before
  and after every run. `SIMPLE_JIT_SPEC_ENTRY=1 simple run <probe>`
  (`gpu_perf_engine()` = `jit`). An earlier pass on seed `eece4cb598572b8f`
  was discarded when the seed was swapped; no number below comes from it.
- GB10 (aarch64), NVIDIA ICD, tree `origin/release/1.0.0` at `6e99d96f116`,
  `systemd-run --user --scope -p MemoryMax=12G`, every run serialized under the
  shared GPU perf lock. Host load 4-7 from other lanes.
- Entry: `simple_web_render_html_to_readback_with_engine2d_backend(html, w, h,
  lane)`, the same call on every lane. The resolved backend equals the
  requested lane at every size.
- Pages:
  - **sparse**: the page of `gpu_offload_web_perf_spec.spl` (heading, one
    paragraph, a box, two list items, a button; 321 B of HTML). It does not
    grow with the viewport: 50 draw commands at 320x200, 106 at 1280x720, 5
    text runs at every size; 14% of pixels differ from the background at
    320x200 and 0.1% at 4K.
  - **list**: a heading and 120 list rows of about 60 characters with
    alternating row backgrounds (12950 B). It fills the viewport at every
    size: 9 text runs / 90 commands at 320x200, 37 / 726 at 1280x720; 52-95%
    of pixels differ from the background.
- One process per lane ("isolated"): one software frame (the parity oracle and
  the cold document), one first frame on the lane, then the median of 7 frames.
  Two runs per cell, lane order reversed for the second pass. A second set runs
  all four lanes in one process in both orders ("same process").
- **What a steady frame contains.** The parsed, styled and laid-out document is
  cached after the first frame (`doc_cache_hits` rose by one per frame, misses
  stayed at 1), so a steady frame is: backend name resolve, cache lookup,
  Draw IR execution on a retained engine, `submit_batch`,
  `read_pixels_with_source()`. Layout is not in it. Frames are kept by the
  caller exactly as the product entry returns them (nothing is released by
  hand).
- Every counted GPU frame is `device_readback` and **0 px** against the
  software frame of the same run. CUDA came up in every run of this pass.
- The probe is not committed (one-off measurement).

## Result: isolated lanes (median ms per frame, run 1 / run 2)

Sparse page:

| size | software | vulkan | cuda_vulkan | cuda |
|---|---|---|---|---|
| 320x200 | 7.5 / 7.7 | 7.1 / 9.3 (0.9-1.2x) | 7.8 / 6.9 (0.9-1.0x) | 28.5 / 25.4 (3.3-3.8x) |
| 1280x720 | 19.8 / 18.2 | 21.1 / 20.1 (1.1x) | 9.4 / 17.3 (0.5-0.95x) | 43.7 / 44.3 (2.2-2.4x) |
| 1920x1080 | 27.5 / 30.3 | 31.2 / 31.5 (1.0-1.1x) | **14.0 / 16.4 (0.5x)** | 54.6 / 61.2 (2.0x) |
| 3840x2160 | 307 / 92 | 102 / 102 | 29 / 242 | 136 / 324 |

List page:

| size | software | vulkan | cuda_vulkan | cuda |
|---|---|---|---|---|
| 320x200 | 12.2 / 11.9 | 12.9 / 13.4 (1.1x) | 12.4 / 9.4 (0.8-1.0x) | 30.1 / 32.6 (2.5-2.7x) |
| 1280x720 | 89.5 / 97.2 | **65.2 / 61.3 (0.63-0.73x)** | **50.7 / 51.5 (0.53-0.57x)** | 95.3 / 95.6 (1.0x) |
| 1920x1080 | 153 / 151 | **104 / 100 (0.66-0.68x)** | **86.5 / 85.0 (0.56x)** | 149 / 147 (0.97x) |
| 3840x2160 | 409 / 477 | killed at 12 GB (2 of 2) | killed at 12 GB (2 of 2) | 938 / 387 |

The same-process runs agree up to 1080p (software / vulkan / cuda_vulkan /
cuda, order A then order B):

| page, size | order A | order B |
|---|---|---|
| sparse 320x200 | 7.3 / 9.4 / 8.6 / 25.9 | 7.8 / 9.7 / 11.8 / 29.2 |
| sparse 1280x720 | 17.1 / 22.2 / 12.6 / 39.0 | 17.0 / 19.5 / 12.5 / 39.1 |
| sparse 1920x1080 | 29.7 / 33.5 / 14.9 / 52.6 | 26.0 / 32.9 / 16.6 / 60.6 |
| sparse 3840x2160 | 70 / 143 / 58 / 817 | 1566 / 117 / 49 / 144 |
| list 320x200 | 14.6 / 14.3 / 10.1 / 30.6 | 12.1 / 10.5 / 10.0 / 28.8 |
| list 1280x720 | 86.6 / 56.1 / 45.8 / 97.0 | 87.6 / 60.0 / 50.2 / 97.3 |
| list 1920x1080 | 160 / 102 / 80.2 / 147 | 157 / 105 / 76.0 / 148 |
| list 3840x2160 | 642, then killed at 12 GB | 925 (cuda), then killed |

A 24-row list at 320x200 (the size of the pre-fix reference point; that probe
page was not kept, so the two are not the same page): software 14.0 / 13.1,
vulkan 9.6 / 15.9, cuda_vulkan 10.8 / 12.1, cuda 31.0 / 28.0 ms. The pre-fix
point was software 3.9 ms, vulkan 1040, cuda 3169, cuda_vulkan 1315 permille;
here vulkan is 690-1210, cuda 2140-2210, cuda_vulkan 770-920 permille.

## First frame and memory

First frame on a lane, after the software oracle frame of the same process
(so the document is already cached; the GPU first frame is device, pipeline and
glyph setup). `cold` is the first software frame of the process, which includes
parse, style and layout. ms, isolated runs:

| page, size | software cold | vulkan first | cuda_vulkan first | cuda first |
|---|---|---|---|---|
| sparse 320x200 | 23 | 23 / 27 | 26 / 29 | 58 / 57 |
| sparse 1280x720 | 36 | 45 / 36 | 36 / 58 | 77 / 82 |
| sparse 1920x1080 | 40 | 47 / 47 | 38 / 42 | 142 / 100 |
| sparse 3840x2160 | 91 | 123 / 134 | 56 / 78 | 392 / 407 |
| list 320x200 | 93 | 35 / 44 | 38 / 25 | 93 / 98 |
| list 1280x720 | 193 | 132 / 117 | 155 / 149 | 285 / 287 |
| list 1920x1080 | 277 | 187 / 155 | 131 / 173 | 342 / 330 |

The uncached document pipeline alone is 7-12 ms for the sparse page and
150-180 ms for the list page at 1280x720.

RSS growth per steady frame (MB, isolated runs; one 4-byte frame is 0.24 MB at
320x200, 3.5 MB at 720p, 7.9 MB at 1080p, 31.6 MB at 4K):

| page, size | software | vulkan | cuda_vulkan | cuda |
|---|---|---|---|---|
| sparse 320x200 | 1.5 / 0.9 | <0 / <0 | 0.3 / 0.5 | <0 / <0 |
| sparse 1280x720 | 22 / 8 | 11 / <0 | 1.5 / 8 | <0 / 21 |
| sparse 1920x1080 | 38 / 36 | 8.1 / 7.5 | 9.5 / 10.0 | 16 / 39 |
| sparse 3840x2160 | 300 / 323 | 65 / 74 | 67 / 73 | 163 / 156 |
| list 320x200 | 1.7 / <0 | 8.2 / 10.0 | 9.1 / 2.8 | 2.4 / 10.2 |
| list 1280x720 | 21 / 45 | 19 / 16 | 15 / 18 | 14 / 16 |
| list 1920x1080 | 89 / 93 | 39 / 25 | 24 / 39 | 57 / 37 |
| list 3840x2160 | 500 / 499 | killed | killed | 252 / 238 |

Every lane still grows by about one frame or more per frame from 1080p up; the
software lane grows by 5-16 frames per frame (38 MB at 1080p, 300-500 MB at
4K). That is why software is erratic at 4K: two sparse-page software series,
each in its own process, were 70, 70, 84, 68, 69, 64, 483 ms and 75, 82, 81,
308, 984, 715, 771 ms. `vulkan` at 4K is flat (98-104 ms over both isolated
runs); `cuda_vulkan` was flat in one run (27-30 ms) and 34-422 ms in the
other; `cuda` was 131-143 ms in one run and 131-1290 ms in the other. Frame-sized arrays that the JIT does not
release are the seed S2 class
(`doc/08_tracking/bug/vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`);
the #13241 seed did not remove it on this path.

The list page at 3840x2160 on `vulkan` and `cuda_vulkan` was killed by the
12 GB cap about 25 s after the oracle frame, before the lane printed a result,
in 4 of 4 isolated runs (and in both same-process runs). Filed:
`doc/08_tracking/bug/web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`.

## Phase split (temporary timers, not committed)

Timers inside `_engine2d_draw_ir_adv_composition_owner_with_images` and
`_engine2d_draw_ir_render_command_plan` (`draw_ir_adv.spl`), same seed, steady
frames, ms per frame (range over 4-6 frames):

Sparse page, 320x200 (5 text commands, 45 others):

| step | software | vulkan | cuda_vulkan | cuda |
|---|---|---|---|---|
| text commands | 3.1-4.4 | 3.5-5.3 | 3.8-11.5 | 20.6-24.3 |
| other commands | 1.7-1.9 | 1.7-1.8 | 1.8 | 2.0 |
| occlusion / bounds pre-pass | 0.2 | 0.2 | 0.2-0.3 | 0.5 |
| `submit_batch` | 0 | 0.23-0.34 | 0.15-0.32 | 0 |
| `read_pixels_with_source` | 1.2-1.4 | 0.7-1.0 | 0.2-0.4 | 2.0-2.2 |

List page, 1280x720 (37 text commands, 689 others):

| step | software | vulkan | cuda_vulkan |
|---|---|---|---|
| text commands | 33.6-41.6 | 26.9-30.0 | 21.7-23.1 |
| other commands | 14.9-16.7 | 15.5-15.9 | 16.1-16.2 |
| occlusion / bounds pre-pass | 3.5-4.3 | 4.0-4.3 | 4.4-4.6 |
| `submit_batch` | 0 | 2.2-2.3 | 0.7-1.0 |
| `read_pixels_with_source` | 27.3-29.5 | 10.5-10.8 | 2.1-3.8 |

Backend resolve is 1-30 us per frame (0.2-2 ms on `cuda` from 720p up).

`read_pixels_with_source` on the `vulkan` lane, split in
`Engine2D.read_pixels_with_source` (`engine.spl`):

| size | pending-compute flush | backend readback | `vulkan_font_promote_flushed_batch` |
|---|---|---|---|
| 320x200 | 0.001 | 0.27-0.45 | 0.56 |
| 1280x720, sparse | 0.001 | 3.5-4.2 | 8.0-8.2 |
| 1280x720, list | 0.001 | 2.4-4.3 | 8.0 |

A bare `clear` + `read_pixels_with_source` on a fresh engine of the same size
(no page), for reference: 320x200 software 0.34, vulkan 0.21, cuda_vulkan
0.37, cuda 0.85 ms; 1280x720 4.2 / 2.7 / 3.2 / 15.2 ms; 1920x1080 11.0 / 5.0 /
5.4 / 28.1 ms.

## Findings

1. **Text command execution is the biggest small-page cost, on every lane.**
   40-60% of the 320x200 frame on software, vulkan and cuda_vulkan, 85% on
   cuda. It is host work in `_engine2d_draw_ir_render_text_into_state` ->
   `Engine2D.select_font_identity` + `draw_text_with_advances`. Per run on
   software: 0.18-0.26 ms for a 4-10 character run, 0.8-2.7 ms for the
   11-character 32 px heading and 1.0-2.7 ms for the 36-character paragraph,
   plus 0.15-0.54 ms of `select_font_identity` on each of the two runs that
   change face. On vulkan the short runs cost more (0.29-0.57 ms) and the long
   ones the same. The GPU lanes do not make text cheaper at this size; the
   device only pays off once there are many runs (list page at 720p: 34-42 ms
   on software, 22-30 ms on the device lanes).
2. **Non-text commands cost 22-37 us each on every lane**, the same on
   software and on the device (1.7 ms for 45, 15.5 ms for 689). That is the
   executor's per-command host work (style lookup, clip, bounds), not pixels.
3. **The software readback checksum is a third of a filled software frame.**
   `read_pixels_with_source` is 28 ms of the 87 ms list frame at 720p
   (30 ns per pixel in Simple; a flat frame is cheaper because equal rows are
   reused). It is where the device lanes gain most: 10.5 ms on vulkan, 2-4 ms
   on cuda_vulkan.
4. **On `vulkan`, two thirds of the readback step is font evidence, not
   readback.** After a queued font batch, `vulkan_font_promote_flushed_batch`
   (`backend_vulkan_font.spl`) runs `vulkan_font_pixels_checksum` and a
   non-blank pixel count over the whole frame in Simple on every readback:
   8.7 ns per pixel, 0.56 ms at 320x200, 8.0 ms at 1280x720 (38% of the
   21 ms sparse-page frame), about 18 ms extrapolated to 1080p and 72 ms to
   4K. `cuda_vulkan` does not take that arm, which accounts for the gap
   between the two lanes on the sparse page (720p: 21 vs 9-17 ms; 1080p: 31 vs
   14-16 ms; 4K: 102 vs 27-30 ms in the steady `cuda_vulkan` run).
5. **GPU submit, fence and download are small:** 0.2-0.5 ms submit plus
   0.3-0.5 ms backend readback at 320x200, about 10% of the frame.
6. **Plain `cuda` text is 5-6x software** (21-24 ms for 5 runs) and its
   readback pays the Simple checksum with no row reuse; consistent with
   `cuda_2d_frame_split_2026-12-01.md`.

## What this means for item 4 (cut small-page per-frame overhead)

Ordered by measured size on a small page; none is implemented here.

| cut | where | measured share |
|---|---|---|
| text run execution (reuse a run's rasterized glyphs across frames; no face re-select per run) | `draw_ir_adv.spl` text path, `Engine2D.draw_text_with_advances`, `select_font_identity` | 3.1-5.3 ms of a 7-9 ms frame at 320x200 on software / vulkan / cuda_vulkan |
| Vulkan font evidence pass per readback (fold into the native readback checksum, or compute only when a caller asks for font evidence) | `vulkan_font_promote_flushed_batch` | 0.56 ms at 320x200; 8.0 ms at 720p; would put `vulkan` level with `cuda_vulkan` |
| per-command executor overhead | `_Engine2dDrawIrLoopState.execute_valid_command` | 1.7 ms per 45 commands |
| software readback checksum in Simple | `engine2d_pixel_checksum` via `SoftwareBackend.read_pixels_with_source` | 1.2 ms at 320x200, 28 ms at 720p on a filled page |

The second row is the cheapest in code, but it changes what the web result's
`vector_font_device_checksum` / `vector_font_readback_nonblank_pixels` carry,
so it needs its consumers traced first; it was not done in this lane.
