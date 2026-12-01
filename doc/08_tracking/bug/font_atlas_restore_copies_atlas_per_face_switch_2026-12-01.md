# Restoring a parked glyph atlas costs 0.6-1.7 ms on every face switch (2026-12-01)

**Status:** open. **Severity:** P2 (perf; no wrong pixels). Found while
splitting the small-page text cost for item 4 of
`doc/03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md`.

## Symptom

A steady Simple Web frame whose text runs use two faces (the 320x200 page of
`test/05_perf/browser/gpu_offload_web_perf_spec.spl`: a bold heading, then
regular text) spends 1.1-3.4 ms per frame restoring parked glyph atlases, on
every lane. That is the largest part of the 3.1-5.3 ms "text commands" row of
`doc/10_metrics/ui/gpu_offload/web_jit_size_sweep_2026-12-01.md`, in a frame
of 7-9 ms.

## Where

`FontRenderer._switch_font_atlas`
(`src/lib/nogc_sync_mut/text_layout/font_renderer.spl`), the statement

```
self.atlas_pixels = park.pixels
```

The atlas is always 1024x1024 `u32` (4 MB). Under the JIT this one store
costs 0.6-1.7 ms; a copy of the whole array would cost about that, but the
copy itself was not observed, only the time.

## Measurement

Seed `/home/yoon/dev/simple/bin/local/simple` sha256 `966cc231b23a79b8`,
`SIMPLE_JIT_SPEC_ENTRY=1`, software lane, 320x200, temporary microsecond
timers (not committed), steady frames after the first.

Per frame, 5 text commands (5 frames, summed and divided):

| step | us per frame |
|---|---|
| style lookups, clip, LCD flag before the face select | 86 |
| `Engine2D.select_font_identity` | 476 |
| advance and style preparation | 179 |
| `font_execution_plan_into` | 124 |
| `FontRenderer.stage_text_with_advances_configured` | 1480-2880 |
| `_draw_font_batch_staged` (the blit) | 709 |

Inside the staging call every run is a kept-run hit (25 of 25,
`_restage_kept_run`); no glyph is rastered. `_restage_kept_run` was 5759,
13648 and 17691 us over 5 frames in three runs (host load 4-7); in the two
runs with a timer on it, `_switch_font_atlas` was 12794 and 16876 us of that
(10 switches, 2 per frame). Everything else in the hit path is under 30 us per
run.

Inside `_switch_font_atlas` (10 switches): parking the outgoing atlas 4 us in
total, the park key 32 us, the remaining restore assignments 60 us, the
`atlas_pixels` store 14023 us (1.4 ms per switch).

Forms of the store that cost the same (6 switches each, one run):

| form | us per switch |
|---|---|
| `self.atlas_pixels = park.pixels` (loop variable) | 1510 |
| `self.atlas_pixels = self.atlas_parks[i].pixels` | 1200 |
| take the park list off the field, clear `atlas_pixels`, then store | 1630 |
| `val px = park.pixels` then `self.atlas_pixels = px` | 1880 read + 2510 store (first run, includes cold switches) |

No source-level form tried was cheaper.

## Fix options

1. Seed: move (or share copy-on-write) an array on a field store from another
   field. Same class as the frame-sized copies in
   `doc/08_tracking/bug/vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`.
2. Renderer: keep one live atlas per owner and switch an index, so a face
   switch stores no pixel array. This changes the park / restore ownership
   rules in `_switch_font_atlas` and the consumers of `atlas_pixels`.

Neither was done in the lane that found this.
