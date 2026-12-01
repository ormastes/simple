# Unpinned ("auto") lane: before / after the measured size rule (2026-12-01)

Item 8 of `doc/03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md`:
the default lane must never be slower than software.

## What changed

An unpinned request (backend unset or `auto`) now follows
`engine2d_auto_lane(workload, width, height)` in
`src/lib/gc_async_mut/gpu/engine2d/auto_lane.spl`:

| workload | size | lane |
|---|---|---|
| 2D (`Engine2D.create`, `Engine2D.create_auto_lane`) | 512x512 .. 1920x1080 | vulkan |
| web page (web renderer `auto` / unset) | 1280x720 .. 1920x1080 | vulkan |
| GUI (compositor `SIMPLE_GUI_BACKEND` unset / `auto`, `simple ide` frame) | any | software |
| anything else, any other size | | software |

- A CPU pick creates the software engine and probes no GPU.
- A Vulkan refusal returns the software engine with the reason in the receipt
  (`Engine2DAutoLane.fallback_reason`, the web resolver's reason, and one
  `[engine2d] auto lane vulkan unavailable, using software: <why>` line), and
  is not retried in that process.
- An explicit backend is never changed: `SIMPLE_GUI_BACKEND=<name>`,
  `--backend <name>`, `SIMPLE_2D_BACKEND=<name>`, any named create.
- The rule applies on hosted Linux, where it was measured. Other platforms
  keep the Engine2D probe order.

Before, `Engine2D.create()` and the web `auto` resolver walked the probe order
(metal, cuda, ..., vulkan, ..., cpu) and took the first backend that
initialized. On this host that was `cuda` at every size. The compositor and
the IDE frame were already software when unset; `SIMPLE_GUI_BACKEND=auto` was
an unknown backend name there and fell to `cpu` with a refusal line.

Thresholds come from `jit_size_sweep_2026-12-01.md`,
`web_jit_size_sweep_2026-12-01.md`, `web_small_page_font_evidence_cut_2026-12-01.md`,
`cuda_2d_frame_split_2026-12-01.md` and the `gui_*_jit_permille` rows of
`test/05_perf/gui/gpu_offload_perf_budgets.sdn`.

## Method

Seed `/home/yoon/dev/simple/bin/local/simple` sha256 `966cc231b23a79b8`
(recorded on every run), `SIMPLE_JIT_SPEC_ENTRY=1 simple run <probe>`, NVIDIA
ICD, `MemoryMax=12G`, every run under the shared GPU perf lock, host load 6-10.
Before = `96213826ccd` (release/1.0.0), after = this change, each in its own
worktree. One process per size and order: a 2D scene (7 scaled primitives,
`submit_batch`, `read_pixels_with_source` every frame) on a pinned software
engine and on `Engine2D.create(w, h)`; then the sparse page of
`gpu_offload_web_perf_spec.spl` and a 120-row list page through
`simple_web_render_html_to_readback_with_engine2d_backend` with `software` and
with `auto`. Median of 7 steady frames; order A runs software first, order B
runs `auto` first. The probe is not committed. Every `auto` frame was 0 px
against the software frame of the same process.

## 320x200: `auto` is now the software lane

Median ms, order A / B.

| | software | `auto` before (cuda) | `auto` after (software) |
|---|---|---|---|
| 2D engine create | - | 317 / 367 | 0.04 / 0.04 |
| 2D first frame | - | 9.9 / 39.6 | 2.4 / 2.4 |
| 2D steady frame | 2.2 / 2.2 | 3.0 / 2.9 (1.3x) | 2.3 / 2.2 (1.0x) |
| web sparse, first frame | 7.4 / 10.7 | 55.7 / 89.6 | 9.4 / 6.6 |
| web sparse, steady | 8.8 / 8.6 | 26.0 / 27.5 (3.0-3.2x) | 8.9 / 7.2 (1.0x) |
| web list, steady | 11.1 / 11.6 | 28.8 / 28.0 (2.4-2.6x) | 13.7 / 11.8 (1.0x) |

The software column is the before tree; in the after tree it was 2.3 / 2.2,
8.5 / 7.1 and 13.9 / 12.4.

## 1280x720 and 1920x1080: `auto` is now Vulkan

Median ms. After: order A / B. Before 1280x720: order A only.

| | software (after tree) | `auto` before (cuda) | `auto` after (vulkan) |
|---|---|---|---|
| 1280x720 2D engine create | - | 301 | 341 / 328 |
| 1280x720 2D first frame | - | 71.1 | 9.4 / 12.0 |
| 1280x720 2D steady | 21.5 / 24.3 | 37.5 (1.5x of 24.8) | 2.7 / 3.5 (0.13-0.14x) |
| 1280x720 web sparse, steady | 17.7 / 19.1 | 39.4 (2.2x of 18.3) | 12.8 / 12.7 (0.66-0.72x) |
| 1280x720 web list, steady | 75.0 / 78.5 | 88.2 (1.1x of 76.8) | 55.3 / 50.9 (0.65-0.74x) |
| 1920x1080 2D engine create | - | 304 / 303 | 326 / 319 |
| 1920x1080 2D first frame | - | 85.8 / 84.2 | 13.2 / 13.7 |
| 1920x1080 2D steady | 44.2 / 44.6 | 78.5 / 76.3 (1.7x of 47.3 / 44.8) | 6.2 / 5.4 (0.12-0.14x) |
| 1920x1080 web sparse, steady | 24.4 / 23.4 | 53.8 / 52.3 (2.2x of 25.0 / 23.6) | 14.3 / 14.0 (0.59-0.60x) |
| 1920x1080 web list, steady | 132 / 133 | 488 / 128 (3.6x / 0.63x of 136 / 203) | 79.5 / 79.7 (0.60x) |

The before column's ratios are against the software median of the same before
run (in parentheses). Before 1920x1080 is order A / B, re-run: the first pair
ran while a spec sweep of this lane was outside the perf lock and is
discarded. The before list page at 1920x1080 is not steady on either lane
late in a process (software 136 then 203 ms, cuda 488 then 128 ms).

### Evidence-returning web entry

`simple_web_render_html_to_readback_result_with_engine2d_backend` returns the
font evidence, so its Vulkan frame keeps the host evidence walk that the
readback-only entry dropped (`web_small_page_font_evidence_cut_2026-12-01.md`).
`web_render_pixel_backend.spl` calls it with `auto`. Measured after the change
in one process per size, software and `auto` frames interleaved (10 each, order
swapped every pair), two runs:

| page, size | software | `auto` (vulkan) |
|---|---|---|
| sparse 1280x720 | 21.3 / 25.2 | 17.2 / 19.0 (0.75-0.81x) |
| list 1280x720 | 76.8 / 79.6 | 49.6 / 53.0 (0.65-0.67x) |
| sparse 1920x1080 | 34.2 / 35.0 | 20.8 / 21.8 (0.61-0.62x) |
| list 1920x1080 | 163 / 136 | 80.4 / 76.0 (0.49-0.56x) |

## Limits

- **First Vulkan engine of a process: about 330 ms.** `auto` at 1280x720 and
  above pays it once (before the change `auto` paid 200-370 ms for the CUDA
  engine at every size). A process that draws only a few large frames is
  slower than software end to end: the create is repaid after about 9 2D
  frames at 1920x1080 and about 17 at 1280x720. The rule does not know how
  many frames a caller will draw.
- **Above 1920x1080 `auto` is software.** Kept-frame 3840x2160 2D lost to
  software in two of three runs and no steady 3840x2160 web run exists
  (`jit_size_sweep_2026-12-01.md`, `web_jit_size_sweep_2026-12-01.md`).
- **256x256 2D is left on software** although both measurements there favor
  Vulkan (0.61x in the sweep, 318 permille in the ratchet): frames are under
  0.5 ms and the 330 ms create dominates.
- **`cuda_vulkan` is never picked** although it is the fastest lane on sparse
  pages: its context creation fails intermittently on this host and its
  3840x2160 runs are bimodal.
- **Other platforms keep the probe order**, which lists `cuda` before
  `vulkan`. Nothing was measured there.
- **GUI stays on software at every size.** The one measured form (152x84)
  ties on Vulkan. `ide_vulkan_jit_permille` (472 at 1120x720) is a retained
  engine; `simple ide --gui-frame-once` draws one 960x600 frame, which the
  330 ms create would dominate.
- `test/03_system/gui/web_showcase_full_gpu_offload_spec.spl` renders 96x72
  with `auto`, so on Linux its receipts are now `CPU LANE`.

## Specs

- `test/01_unit/lib/gc_async_mut/gpu/engine2d/auto_lane_spec.spl` — the rule:
  sizes and workloads to lane, explicit names unchanged, no cuda lane.
- `test/02_integration/gpu/engine2d_auto_lane_spec.spl` — 320x200 2D and web
  resolve to software with no auto GPU create attempt and no Vulkan device in
  the process; 1280x720 2D is `vulkan`, `device_readback`, 0 px against
  software (`not exercised` without Vulkan; `SIMPLE_GPU_REQUIRED=1` makes that
  a failure); a forced Vulkan create fault returns software with the reason
  and is not retried.
