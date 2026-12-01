# Web small-page overhead: Vulkan font evidence walk cut, text cost located (2026-12-01)

Item 4 of `doc/03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md`,
scoped by `web_jit_size_sweep_2026-12-01.md`.

## What changed

- `vulkan_font_promote_flushed_batch` walked the whole readback twice on the
  host after every Vulkan readback (checksum, then non-zero count). It now
  walks it once, with the same two values.
- An owner that returns no font evidence can turn the walk off
  (`Engine2D.set_vulkan_font_frame_evidence(false)`); the two fields are then
  0 and every other field is published as before. The web entries that return
  only a readback or pixels do this per frame:
  `simple_web_layout_render_html_readback_engine2d` (and so
  `simple_web_render_html_to_readback_with_engine2d_backend`) and the direct
  branch of `_simple_web_layout_execute_pixels_from_result`.
- Not changed: entries that return the evidence
  (`..._readback_engine2d_result*`, `..._engine2d_result*`), the
  `_web_draw_ir_choose_route` branch of the pixels entries, and every
  non-web Vulkan caller (GUI, 2D). They walk the frame once instead of twice;
  that case was not timed here.
- The Draw IR result's font evidence fields were garbage under the JIT before
  this change (`doc/08_tracking/bug/jit_typed_binding_of_option_struct_reads_garbage_2026-12-01.md`);
  with the binding fixed they are the engine's values.

Pinned by pixel count, not wall time:
`test/05_perf/browser/web_vulkan_font_evidence_walk_spec.spl` (0 pixels walked
on the readback-only entry; exactly one frame of pixels and the unchanged
values on the result entry and on an engine no owner configured) and
`test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font_flush_promotion_spec.spl`.
Red before the fix: 384000 pixels walked over 3 readback-only frames at
320x200 (expected 0), 128000 per result frame (expected 64000).

## Before / after

Seed `/home/yoon/dev/simple/bin/local/simple` sha256 `966cc231b23a79b8`
(checked after every run), `SIMPLE_JIT_SPEC_ENTRY=1 simple run`, NVIDIA ICD,
`MemoryMax=12G`, every run under the shared GPU perf lock, host load 4-7 with
other lanes' runs between these. Before = `2c9911f3024`, after = this change,
each in its own worktree. One process per run: software oracle frame, first
frame per lane, median of 7 steady frames of
`simple_web_render_html_to_readback_with_engine2d_backend`. Three runs; lane
order reversed and tree order swapped for run 2. Every counted GPU frame was
`device_readback` and 0 px against the software frame; the software frame
hash is identical before and after in every cell.

Sparse page (the page of `gpu_offload_web_perf_spec.spl`), median ms, run 1 / 2 / 3:

| size | lane | before | after |
|---|---|---|---|
| 320x200 | software | 7.1 / 9.7 / 7.7 | 7.4 / 9.3 / 7.8 |
| 320x200 | vulkan | 8.3 / 9.0 / 9.8 | 8.0 / 8.0 / 8.8 |
| 320x200 | cuda_vulkan | 8.8 / 10.3 / 10.8 | 9.1 / 6.6 / 9.7 |
| 1280x720 | software | 33.3 / 19.4 / 17.0 | 22.4 / 18.2 / 16.3 |
| 1280x720 | vulkan | 31.3 / 19.4 / 18.3 | **13.1 / 10.8 / 11.5** |
| 1280x720 | cuda_vulkan | 19.7 / 11.8 / 11.7 | 12.2 / 9.1 / 14.1 |
| 1920x1080 | software | 28.5 / 26.4 / 27.4 | 32.3 / 28.2 / 33.4 |
| 1920x1080 | vulkan | 31.1 / 32.5 / 30.3 | **13.3 / 16.4 / 12.8** |
| 1920x1080 | cuda_vulkan | 15.0 / 14.2 / 13.7 | 13.8 / 17.8 / 12.5 |

`vulkan` is now level with `cuda_vulkan` at 720p and 1080p. Software and
`cuda_vulkan` did not take the changed arm; their spread is run noise (the
720p run 1 was slow on both sides). At 320x200 the walk was 0.56 ms of an
8-10 ms frame, inside the run spread.

List page (120 rows), one run, median ms:

| size | lane | before | after |
|---|---|---|---|
| 1280x720 | software | 98.6 | 83.1 |
| 1280x720 | vulkan | 95.1 | 45.7 |
| 1280x720 | cuda_vulkan | 80.9 | 46.7 |
| 1920x1080 | software | 165.9 | 150.3 |
| 1920x1080 | vulkan | 91.8 | 71.7 |
| 1920x1080 | cuda_vulkan | no result line | 74.3 |

One run per side: the software and `cuda_vulkan` rows moved by 15-40%
although neither takes the changed arm, so only the direction of the `vulkan`
row is evidence here.

RSS growth per steady frame (kB, sparse page, run 1 / 2 / 3), unchanged within
spread: vulkan 720p 16316 / 13750 / 15288 before, 18265 / 11909 / 17183 after;
vulkan 1080p 36482 / 27785 / 37053 before, 32558 / 29165 / 38299 after.

The `web_vulkan_jit_permille` ratchet row (320x200) is not tightened: the
change is inside its run spread at that size.

## Text command cost (target b): located, not cut

No safe source-level win was found. The split (software, 320x200, temporary
timers) puts the largest part in one statement: restoring a parked glyph
atlas on a face switch, 0.6-1.7 ms per switch, two switches per frame on this
page. Every run is already a kept-run hit; no glyph is rastered. Three other
forms of the store cost the same. Filed with the full split and two fix
options:
`doc/08_tracking/bug/font_atlas_restore_copies_atlas_per_face_switch_2026-12-01.md`.
