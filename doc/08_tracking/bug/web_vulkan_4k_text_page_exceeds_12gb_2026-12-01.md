# Web text-heavy page at 3840x2160 on vulkan / cuda_vulkan exceeds 12 GB (2026-12-01)

**Status:** the kill is fixed (root cause and fix below). Residual 1 (one host
composite per glyph on Vulkan for a single batch above the glyph cap) is fixed
2026-12-03, see "2026-12-03" at the end; the host composite still costs one
frame per glyph for the other rejected or unavailable font batches. Residuals
2 and 3 (per-frame growth) stay open under todo row 511. **Severity:** P2.

## Symptom

`simple_web_render_html_to_readback_with_engine2d_backend(html, 3840, 2160,
lane)` for a page of 120 list rows (about 60 characters each, alternating row
backgrounds, 12950 B of HTML) under the JIT:

| lane | result |
|---|---|
| software | 8 frames, 409-477 ms median, RSS +500 MB per frame |
| cuda | 8 frames, 387-938 ms median, RSS +240-250 MB per frame |
| vulkan | killed by `MemoryMax=12G` (exit 137) about 25 s after the software oracle frame, before the first lane result, 2 of 2 runs |
| cuda_vulkan | same, 2 of 2 runs |

The same page at 1920x1080 runs on every lane (vulkan 100-104 ms, +25-39 MB
per frame). A sparse page at 3840x2160 runs on every lane (vulkan 102 ms,
+65-74 MB per frame).

## Reproduce

One software frame, then one first frame and seven steady frames on the lane,
in one process: seed sha256 `966cc231b23a79b8` (`--features vulkan,cuda`),
`SIMPLE_JIT_SPEC_ENTRY=1 simple run <probe>`, NVIDIA ICD, tree
`origin/release/1.0.0` at `6e99d96f116`, inside
`systemd-run --user --scope -p MemoryMax=12G`. Setup and the full table:
`doc/10_metrics/ui/gpu_offload/web_jit_size_sweep_2026-12-01.md`.

## Root cause (2026-12-01)

Not the size: the glyph count. `VulkanBackend._composite_font_batch_impl`
(`backend_vulkan_font.spl`) records at most `VULKAN_FONT_FRAME_GLYPH_CAP` =
4096 glyphs into one pending frame command and REJECTED every later batch of
the frame with `font-frame-glyph-cap-exceeded`. The list page has 58 glyphs
per row, so the cap is crossed at about 70 visible rows: 1920x1080 shows about
60 rows (under the cap), 1920x1440 about 80, 3840x2160 all 120.

A rejected batch goes to the engine's `cpu` target,
`Engine2D._draw_font_batch_cpu_suffix` (`engine.spl`), which reads the
destination back once per glyph (`read_pixels_region`). `VulkanBackend` has no
region read, so the `RenderBackend` default runs (`backend.spl`): flush, one
whole-framebuffer download, host crop. Under the seed JIT that frame is never
freed (clearing `full.pixels = []` before the return frees nothing either,
measured). The seed gap, isolated below, is that an array a function receives
from a call is not released when the function returns.

Measured on the unpatched tree, `vulkan`, seed `966cc231b23a79b8`, RSS around
each draw command and each glyph:

| size (120 rows) | result |
|---|---|
| 1920x1080, 2560x1080 | +20-35 MB per frame |
| 2560x1440 with 40 rows | +15-45 MB per frame |
| 1920x1440 | +1,270-1,330 MB per frame: ONE text command (the first past the cap), 58 glyphs x 22.5 MB (1920 x 1440 x 8 B) |
| 2560x1440 | +1,700 MB per frame |

Only the first run past the cap pays at these sizes because its readback flush
empties the pending command, so the following runs fit again. At 3840x2160 a
frame is 66 MB as a JIT array, so one rejected run is 3.8 GB and the page has
several: the 12 GB cap is reached inside the first lane frame, as observed.

## Fix

When a batch fits the cap on its own but not behind the glyphs already
recorded, the lane now submits the pending frame command
(`_flush_pending_compute_at("font-frame-glyph-cap")`) and records the batch on
the device. A single batch above 4096 glyphs is still rejected with the same
reason; the cap and the packed layout are unchanged. A failed cap flush is
reported as `font-frame-glyph-cap-flush-submit-failed` /
`-completion-unknown`; the latter poisons the lane like the atlas-transition
flush (`engine2d_vulkan_font_evidence_destructive`).

Spec: `test/05_perf/browser/web_vulkan_glyph_cap_rss_spec.spl` (JIT only, 120
rows at 640x1440, `vulkan` and `cuda_vulkan`): before 127 frames of RSS growth
per frame on `vulkan` (458 MB; `cuda_vulkan` did not come up in that process),
after 6-8 (`vulkan`) and 9-10 (`cuda_vulkan`); 0 px against software and
`device_readback` on every frame, before and after.

Same page at 1920x1440, isolated lanes, median of 5 steady frames, unpatched
`86fa3f298a0` against the fix, under the shared GPU perf lock:

| lane | before | after |
|---|---|---|
| vulkan | 3,557 ms, +1,313 MB per frame | 130 ms, +42 MB per frame |
| cuda_vulkan | 4,788 ms, +1,312 MB per frame | 112 ms, +35 MB per frame |

0 px against software and `device_readback` in all four runs.

The reproduce above after the fix (one run per lane, isolated, 12 GB cap):

| lane | first | median of 7 | RSS per frame | px vs software |
|---|---|---|---|---|
| vulkan | 352 ms | 253 ms | +101 MB | 0 |
| cuda_vulkan | 305 ms | 181 ms | +109 MB | 0 |
| software | 414 ms | 628 ms (407-1745) | +508 MB | oracle |

## Open

1. **The host composite on Vulkan still costs one frame per glyph** whenever
   it is reached (a single batch above the cap, or any other `rejected` /
   `unavailable` font batch). Two independent remedies:
   - library: a `VulkanBackend.read_pixels_region` that downloads only the
     region rows (`vulkan_sffi_readback_u32_alloc(handle, width, byte_offset)`
     per row, as `_refresh_host_frame_damage` does) for a clean device
     surface, falling back to the default otherwise;
   - seed JIT: release a call-returned array when its last holder goes out of
     scope. Isolated on seed `966cc231b23a79b8`, `SIMPLE_JIT_SPEC_ENTRY=1`,
     1,000,000-element `[u32]` (8 MB as a JIT array), 20 calls each, two runs:

     ```simple
     class Frame:
         pixels: [u32]
         source: text
     fn make_bare(n: i64) -> [u32]: [7u32; n]
     fn make_struct(n: i64) -> Frame: Frame(pixels: [7u32; n], source: "x")
     fn rd(b: [u32], i: i64) -> i64: b[i] as i64
     fn use_bare_idx(n: i64) -> i64:      # +8,192 KB per call
         val px = make_bare(n)
         px[5] as i64
     fn use_struct_idx(n: i64) -> i64:    # +8,192 KB per call
         val full = make_struct(n)
         (full.pixels[5] as i64) + full.source.len()
     fn use_bare(n: i64) -> i64:          # +5,063-5,373 KB per call
         val px = make_bare(n)
         rd(px, 5)
     fn use_struct(n: i64) -> i64:        # +7,372-7,878 KB per call
         val full = make_struct(n)
         rd(full.pixels, 5) + full.source.len()
     ```

     **Bare rows fixed in the seed (2026-12-01, slice S3,
     `work/seed-jit-s3-20261201`,
     `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md` section
     5b): the caller releases a local bound to the result of a free function
     that returns a fresh scalar array on every path. Same probe, base seed
     `00dcf451f1d4cf9e` against `8ef66ef9979587d6`: `use_bare_idx` +5,454 to
     +409 KB per call, `use_bare` +8,192 to -144 KB (both allocator noise;
     the spec row `jit_block_array_release_s3_spec.spl` measures 0 KB over 20
     calls). The two STRUCT rows are unchanged (+5,396 / +7,795 KB per call):
     an array held by a struct that a call returns is not covered, and neither
     is any result of a method. The readback frames of this bug come from
     methods inside structs, so S3 does not change the host composite cost.**

     One array per call stays allocated whether the result is a bare array
     or a struct field, and whether it is indexed or passed on. Not separated:
     whether the callee's `[v; n]` or the caller's binding holds it. S2
     (#13241) did not remove it. Same family as
     `seed_jit_array_copy_never_freed_2026-10-19.md`.
2. **Software grows 16 frames per frame at 4K (+508 MB), 9-11 at 1080p.** One
   instrumented 1080p run (57 text and 1069 other commands, +40-85 MB per
   frame): about one JIT frame (17 MB) before the command plan starts, 13-64 MB
   inside it spread over rect and text commands with no single command above
   4 MB, and 2-40 MB in the readback. No single allocation site; it is the
   frame-sized-array class of
   `vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`.
3. The GPU lanes grow +101-109 MB per frame at 4K: 1.5 JIT arrays of 66 MB
   (3 frames in the 4-byte unit of the sweep table). One of them is the frame
   the caller keeps. Unchanged by seed slice S3: the sparse page at
   3840x2160 on `vulkan` holds 83,784 KB of array capacity per frame on the
   base seed and 82,975 KB on the S3 seed (`rt_heap_array_capacity_bytes`;
   RSS per frame varied 31-66 MB between runs of one binary).

## 2026-12-01: frame memory (branch `work/gpu-frame-memory-20261201`)

Seed `db800f2d82523104`, JIT, array capacity per frame, 8 frames at
3840x2160 (one frame 64,800 KB). "keeps" = the caller never frees its frame;
"releases" = it frees each one; "+ atlas" = lane plus
`work/font-atlas-switch-20261201` (`d7a57a87c75`).

| scenario | base, keeps | lane, keeps | lane, releases | + atlas, releases |
|---|---|---|---|---|
| sparse (5 rows), vulkan | 82,992 | 82,992 | 18,192 | 1,808 |
| sparse (5 rows), cuda_vulkan | 82,978 | 82,978 | 18,178 | 1,794 |
| 120 rows, software | 477,757 | 99,486 | 34,686 | 18,302 |

Software lost 5.9 frames per frame: the readback checksum's row copies and
block slices (`engine2d_pixel_checksum`), the fill scratch of every clear and
rect (`sw_fill_raw_span`), and the legacy writeback snapshot
(`_engine2d_draw_ir_adv_composition_owner_with_images`); each is now released
at the site where it is the call's only holder. The GPU lanes had no
frame-sized leak inside the library: their growth is the caller's frame plus
two 1024x1024 font-atlas copies on a face switch (~17 MB, owned by the
font-atlas lane). What stays (2.2 MB static, 4.4 MB alternating on vulkan,
6.2 MB software at 1080p) does not scale with the frame: layout and Draw IR.
Spec: `test/05_perf/browser/web_frame_memory_spec.spl` (1920x1080,
software / vulkan / cuda_vulkan, 30 frames, bound half a frame): red on base
(101,566 / 21,445 / 21,413 KB), lane 23,399 / 21,445 / 21,413, lane + atlas
6,469 / 4,515 / 4,483 (green). Software frame median at 1080p: 39-48 ms lane,
64-118 ms base (alternated, 3 rounds).

## 2026-12-03: one batch above the glyph cap stays on the device

Branch `work/gpu-offload-r6-web-20261203`, seed `a02ac5abb6f2b5db`.

Count first: with a print on the engine's `cpu` font target, the sparse, text
and 120-row list pages at 3840x2160 on `vulkan` reach the host composite 0
times in 3 frames each. The cap flush already keeps a frame of many batches on
the device. The path that was still reachable is ONE overlap-free batch of more
than `VULKAN_FONT_FRAME_GLYPH_CAP` (4096) glyphs: `composite_font_batch`
rejected it (`font-frame-glyph-cap-exceeded`) and the engine redrew all of it
with one whole-framebuffer download per glyph. A batch whose quads overlap is
split into overlap-free dispatches first and did not reach the cap in the
probes (4200 glyphs 3 px apart: 4 buckets).

Fix: `VulkanBackend._composite_font_batch_capped` composites such a batch as
consecutive slices of at most 4096 quads. Each slice goes through
`_composite_font_batch_impl`, whose cap flush submits the pending frame command
before the next slice is recorded; only the first slice carries `dirty_rects`.
The cap constant and the packed pool are unchanged.

Red to green, `test/05_perf/gui/offload_4k/vulkan_font_over_cap_batch_spec.spl`
(one run of 4200 glyphs 12 px apart on a 50500x16 surface, JIT):

| case | before | after |
|---|---|---|
| grayscale | `cpu` (`vulkan:font-frame-glyph-cap-exceeded`, `cpu:success`), 282-352 ms, 0 px | `vulkan` (`queued-packed-font-batch`), 22 ms, 0 px |
| LCD | `cpu`, 272-294 ms, 0 px | `vulkan`, 23 ms, 0 px |
| LCD, 3 px apart (overlapping) | `vulkan`, 438 ms, 0 px | `vulkan`, 399 ms, 0 px (unchanged route) |

Not changed: an LCD batch that takes the one-dispatch chain
(`precompiled-spirv`, overlapping quads) and is itself above the cap is still
rejected by the impl. No probe reached that route; it keeps the old, correct
and slow behaviour until one does. The library remedy for the remaining
rejected batches (a `VulkanBackend.read_pixels_region` that downloads only the
region rows) is still open.
