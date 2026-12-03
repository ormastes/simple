# GUI 4K on software: the window glass, not the engine (2026-12-01)

**Question (owner, 2026-12-01):** the 4K sweep
(`4k_sweep_2026-12-01.md`) measured a retained 4K GUI window at 1.12-1.15 s a
frame on software against 55-142 ms on the GPU lanes, and said the CPU path
builds a fresh 4K engine every frame. Which path bypasses the retained
engine, what is the rest of the cost, and where may `auto` now pick a GPU at
3840x2160?

## The engine is retained

`GuiContentEngineCache.render_selected` with `"software"`/`"cpu"`/`"auto"`
renders on the window's retained CPU engine. Over N software 4K frames the
cache reports `engines_created=1 released=0 live=1` (phase probe, seed JIT).
All three production callers (`compositor.spl`, `host_compositor_core.spl`,
`shell_runtime_methods.spl`) go through `render_selected`. No steady-state
path bypasses the cache; the sweep's "fresh engine" attribution was wrong.
The only one-shot CPU engine left is the CPU re-render after a GPU frame
fails (`render_selected` fallback), which is not on the steady path.

## Phase split (software, 3840x2160, seed JIT, before the fix)

| phase | ms |
|---|---|
| `submit_widget_draw_ir` (12 commands, 1 batch) | 1-2 |
| `clear` | 3-4 |
| Draw IR execution | 1,085-1,101 |
| of which: the full-surface window glass rect (one command) | 1,062 |
| of which: `engine2d_draw_ir_glass_material_pixels` alone | 955-963 |
| every other command (incl. text, readback copy each) | ~19-27 each |

Glass split by knobs (one call, flat 4K backdrop): all on 956 ms; blur 0
289 ms; saturation 1000 865 ms; gradient off 862 ms; all off 131 ms. The box
blur's per-pixel average/pack was ~670 ms, saturate ~90, gradient ~95. A plain
read pass over the 8.3 M pixels is 14 ms, so the cost was per-pixel helper
calls, not memory traffic.

## Fix

`draw_ir_glass_material.spl`, exact reuse only (all inputs equal ⇒ output
equal): the horizontal window keeps its average when the entering and leaving
pixels are equal; a column keeps its vertical sums when the leaving and
entering rows are equal there; the blurred pixel is reused for equal column
sums and valid-row count; the saturate/blend tail is reused for an equal
blurred pixel and row gradient tint. No new allocation.

Spec `test/05_perf/gui/gui_cpu_glass_material_4k_perf_spec.spl` keeps the old
filter verbatim as the oracle: 0 px over 108 configs (blur 0/1/4, radius
0/18, gradient off/layered/plain, saturation 1000/1700, three rects including
one clipped at the framebuffer edge) on a non-uniform backdrop, and 0 px at
4K flat and noisy. Red before the fix (permille 1000 vs budget), green after.

| 4K glass call (seed `db800f2d82523104`) | oracle ms | product ms | permille |
|---|---|---|---|
| flat backdrop | 955 | 135 | 141 |
| noisy backdrop | 953 | 702 | 737 |
| flat, seed `2452139b6d7fa17e`, load ~60 | 1471 | 201 | 137 |
| noisy, seed `2452139b6d7fa17e`, load ~60 | 1243 | 804 | 646 |

## Before / after: retained GUI window, 3840x2160, software

Probe `test/05_perf/graphics_2d/gpu_4k_sweep_probe.spl` (`gui`, 8 timed
frames), seed sha256 `2452139b6d7fa17e`, before = tree `bd6bbcf2049`, after =
`ef38f28a90b` (same base + the fix), run order B A / A B / B A, every cell
under the GPU perf lock. The host was at load 46-55 from other lanes, so
absolute times are high; compare within a round.

| round | before median / first ms | after median / first ms |
|---|---|---|
| 1 (B, A) | 1695 / 2973 | 314 / 329 |
| 2 (A, B) | 1761 / 3690 | 533 / 938 |
| 3 (B, A) | 1155 / 2799 | 618 / 451 |

0 px against the software oracle on every frame; `cap_kb_per_frame` 659 on
both sides in every run (memory unchanged); RSS per frame is noise
(-2567..+1568 KB both sides). On an idle host earlier the same day (seed
`db800f2d82523104`) the phase probe gave 1,118-1,121 ms before and 310-316 ms
after.

## `auto` at 3840x2160 (after the fix, seed `2452139b6d7fa17e`)

Three rounds, lane order alternated, load 52-77, 0 px, GPU frames
`device_readback`:

| scene | software median | vulkan median | vulkan/software | software first | vulkan first |
|---|---|---|---|---|---|
| scene2d r1 | 95.1 | 40.4 | 0.42 | 1215 | 2720 |
| scene2d r2 | 58.0 | 44.8 | 0.77 | 185 | 2506 |
| scene2d r3 | 112.9 | 27.6 | 0.24 | 859 | 761 |
| gui r1 | 421 | 136 | 0.32 | 1283 | 1762 |
| gui r2 | 695 | 228 | 0.33 | 2352 | 4237 |
| gui r3 | 771 | 144 | 0.19 | 806 | 2732 |

Rule change (`auto_lane.spl`): the 2D band now ends at 3840x2160
(`ENGINE2D_AUTO_2D_MAX_PIXELS`); vulkan wins steady in every round, and its
device start is repaid after 0-180 frames. Web keeps its 1920x1080 cap
(`ENGINE2D_AUTO_WEB_MAX_PIXELS`): at 4K the sparse page wins but the text page
loses and the list page ties (`4k_sweep_2026-12-01.md`), and "web" is one
workload. GUI stays on software in the rule: compositor GUI content does not
read the rule (`"auto"` renders on CPU by contract in
`gui_content_renderer.spl`), and the rule's only GUI reader is the IDE, which
was not measured at 4K. Moving compositor GUI `auto` to a GPU at 4K is an
owner decision (vulkan 0.19-0.33x software above). `cuda` is never picked;
explicit pins are unchanged.

The 152x84 GUI ratchet (`gpu_offload_gui_perf_spec`) after the fix: vulkan
526, cuda 1221, cuda_vulkan 1192 permille (before, same seed: 1257 / 1275 /
554), all within budget; at 152x84 the glass is a small share and these
single runs are load noise (52-77), not a ranking.

End to end with `SWEEP_LANE=auto` (scene2d, 3840x2160, 20 frames, seed
`2452139b6d7fa17e`): after the rule change `resolved=vulkan`, median 36.2 ms,
first frame 1,907 ms, `device_readback`, 0 px, capacity 41 KB/frame; before,
`resolved=software`, median 66.0 ms, first 553 ms, `cpu_mirror`, 4,305
KB/frame. Callers that create an unpinned 2D engine above 1920x1080 (for
example `Engine2D.create`, the Skia bridge with backend ""/"auto") now get
vulkan when the device proves viable, and software otherwise.

## 2026-12-03 — R7: GUI `auto` at 4K, CPU first frame + deferred device (decision D1)

Binary: deployed seed `bin/local/simple` sha256 `ea197a5440096eb5`, 54,272,768 B, 2026-12-03 09:04
(vulkan,cuda). Probe: `test/05_perf/graphics_2d/gpu_4k_sweep_probe.spl`, 3840x2160, 10 timed
frames, frames released, NVIDIA ICD, flock-serialised, alternated order, host load 33-62.
`auto` = shipped unpinned request (the band is off, so CPU). `auto_gpu` = `auto` with the D1 band
on: the first frame comes from the window's CPU engine, then `start_deferred_devices()` runs, timed
apart as `device_start`.

| scene | lane | first ms | steady median ms | p95 ms | ratio vs sw | rss_total MB | hwm MB | px diff |
|---|---|---|---|---|---|---|---|---|
| gui | software (3 rounds) | 546 / 487 / 752 | 296 / 300 / 302 | 298-475 | 1 | -76..133 | 2272-2331 | 0 |
| gui | auto (shipped) | 630 | 305 | 575 | 1.03 | -14 | 2341 | 0 |
| gui | auto_gpu (3 rounds) | 974 / 318 / 931 (CPU) | 125 / 129 / 114 | 148-195 | 0.42 / 0.43 / 0.38 | 224-261 | 2238-2358 | 0 |
| gui_form2 | software (3 rounds) | 948 / 1243 / 674 | 338 / 329 / 324 | 441-614 | 1 | -96..471 | 2242-2439 | 0 |
| gui_form2 | auto (shipped) | 528 | 328 | 631 | 0.97 | -160 | 2288 | 0 |
| gui_form2 | auto_gpu (3 rounds) | 828 / 351 / 975 (CPU) | 127 / 126 / 133 | 134-154 | 0.38 / 0.38 / 0.41 | 134-281 | 2255-2343 | 0 |
| ide (retained) | software / vulkan (3 rounds) | 709-860 / 973-3683 | 56 / 56 / 36 vs 43 / 40 / 60 | — | 0.76 / 0.70 / 1.69 | — | 2208-2396 | 0 |
| ide_oneshot | software / vulkan | 78 / 608 | 63 / 64 | — | 1.02 | 448 / 598 | 2435 / 2647 | 0 |

Deferred device start (off the first-frame path): 0.39-6.3 s per window, six runs.

The `auto_gpu` first frame runs the same CPU code path as software. It differs from software by
-169 to +428 ms across rounds, which is load noise; in two of three rounds it was under 300 ms.

Verdict: steady vulkan is at or below 0.5x software on two forms. The IDE frame is not (0.70-1.69x
retained, about 1.0x one-shot), so the D1 bar is **not met**. The band is opt-in
(`SIMPLE_GUI_AUTO_GPU=4k`; unset or `off` is the default, any other value is reported as an
error and leaves it off). The IDE does not use the GUI window band:
it resolves `auto` through `engine2d_auto_lane("gui", 960, 600)`.

Band keying: `SIMPLE_GUI_AUTO_GPU=4k` keys the band on the compositor output (3840x2160 pixels or
more) plus a window floor of 3840x1920 (7,372,800 px). A maximized hosted window on a 3840x2160
output has 3832x2020 content (7,740,640 px), so it is in the band. Smaller windows were not
measured and stay on CPU.
