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
  `SIMPLE_2D_BACKEND=auto` names no backend and is unpinned like unset.
- The web resolver trusts Vulkan only after the deep viability probe
  (`Engine2D.probe_backend_viable`: fill, clipped fill and blit read back from
  the device), once per process. An engine that merely initialized does not
  count.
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

Seed `/home/yoon/dev/simple/bin/local/simple` sha256 `db800f2d82523104`
(recorded on every run; the same set was first taken on `966cc231b23a79b8`
before the seed was swapped, with the same outcome in every row except where
noted), `SIMPLE_JIT_SPEC_ENTRY=1 simple run <probe>`, NVIDIA ICD,
`MemoryMax=12G`, every run under the shared GPU perf lock. Before =
`96213826ccd` (release/1.0.0), after = this change, each in its own worktree,
before and after alternated. One process per size and order: a 2D scene (7
scaled primitives, `submit_batch`, `read_pixels_with_source` every frame) on a
pinned software engine and on `Engine2D.create(w, h)`; then the sparse page of
`gpu_offload_web_perf_spec.spl` and a 120-row list page through
`simple_web_render_html_to_readback_with_engine2d_backend` with `software` and
with `auto`. Median of 7 steady frames; order A runs software first, order B
runs `auto` first. The probes are not committed. Every `auto` frame was 0 px
against the software frame of the same process.

Ratios are against the software median of the same run.

## 320x200: `auto` is now the software lane

Median ms, order A / B.

| | software (before tree) | `auto` before (cuda) | `auto` after (software) |
|---|---|---|---|
| 2D engine create | - | 307 / 305 | 0.04 / 0.04 |
| 2D first frame | - | 11.1 / 11.3 | 7.4 / 2.3 |
| 2D steady frame | 2.2 / 2.3 | 3.0 / 2.8 (1.3-1.4x) | 2.2 / 2.3 (1.0x) |
| web sparse, first frame | 6.5 / 7.6 | 58.2 / 59.4 | 9.0 / 7.3 |
| web sparse, steady | 8.0 / 9.5 | 26.7 / 26.1 (2.7-3.4x) | 8.0 / 8.1 (1.0x) |
| web list, steady | 11.6 / 12.0 | 28.7 / 29.8 (2.5x) | 11.6 / 11.8 (0.9-1.0x) |

Software in the after tree: 2.2 / 2.3, 7.9 / 8.4, 12.0 / 13.3.

## 1280x720 and 1920x1080: `auto` is now Vulkan

Median ms, order A / B. Software is the same run's software lane.

| | before: software | before: `auto` (cuda) | after: software | after: `auto` (vulkan) |
|---|---|---|---|---|
| 1280x720 2D engine create | - | 310 / 306 | - | 324 / 340 |
| 1280x720 2D first frame | - | 63.9 / 65.0 | - | 9.4 / 11.1 |
| 1280x720 2D steady | 21.6 / 23.7 | 37.6 / 38.1 (1.6-1.7x) | 21.5 / 23.2 | 2.1 / 2.1 (0.09-0.10x) |
| 1280x720 web sparse, steady | 20.1 / 17.4 | 39.9 / 41.7 (2.0-2.4x) | 18.4 / 28.6 | 12.2 / 9.2 (0.32-0.67x) |
| 1280x720 web list, steady | 80.9 / 77.2 | 87.6 / 91.5 (1.1-1.2x) | 77.8 / 248 | 52.6 / 107 (0.43-0.68x) |
| 1920x1080 2D engine create | - | 303 / 308 | - | 300 / 320 |
| 1920x1080 2D first frame | - | 84.4 / 84.6 | - | 13.5 / 12.4 |
| 1920x1080 2D steady | 44.9 / 49.2 | 79.6 / 93.2 (1.8-1.9x) | 42.9 / 44.9 | 6.2 / 6.7 (0.14-0.15x) |
| 1920x1080 web sparse, steady | 25.0 / 26.4 | 56.4 / 180 (2.3-6.8x) | 25.0 / 25.2 | 14.1 / 15.0 (0.57-0.59x) |
| 1920x1080 web list, steady | 464 / 181 | 543 / 139 (0.77-1.2x) | 133 / 186 | 346 / 75.8 (2.6x / 0.41x) |

**The list page is not steady in this probe at 1280x720 and above, on any
lane and in either tree.** It is the fifth and sixth lane of a process that
has already kept dozens of large frames, and whichever lane runs later can
take 2-4x longer (software 464 ms before, 248 ms after; `auto` 346 ms in
order A at 1920x1080, which is the one cell where `auto` is slower than
software). On seed `966cc231b23a79b8` the same cell was 79.5 / 79.7 ms
against 132 / 133. The interleaved measurement below removes the position
effect and is the evidence for the list page.

### Software and `auto` interleaved

`simple_web_render_html_to_readback_result_with_engine2d_backend`, the entry
`web_render_pixel_backend.spl` calls with `auto`. It returns the font
evidence, so its Vulkan frame keeps the host evidence walk that the
readback-only entry dropped (`web_small_page_font_evidence_cut_2026-12-01.md`).
After the change, one process per size, software and `auto` frames
interleaved (10 each, order swapped every pair), two runs:

| page, size | software | `auto` (vulkan) |
|---|---|---|
| sparse 1280x720 | 21.0 / 17.9 | 14.1 / 13.6 (0.67-0.76x) |
| list 1280x720 | 76.5 / 77.6 | 49.2 / 48.1 (0.62-0.64x) |
| sparse 1920x1080 | 32.6 / 25.3 | 20.4 / 19.7 (0.63-0.78x) |
| list 1920x1080 | 137 / 131 | 85.0 / 86.2 (0.62-0.66x) |

### First web frame of a fresh process, 1280x720 sparse page

The tables above create a Vulkan engine in the 2D section first, so their web
"first frame" does not include device start. One process, one lane, two runs:

| | first frame | second frame |
|---|---|---|
| software | 32.9 / 31.2 | 18.5 / 14.8 |
| `auto` before (cuda) | 353 / 386 | 40.7 / 40.5 |
| `auto` after (vulkan) | 370 / 392 | 12.9 / 18.1 |

### Fallback and the CPU pick

- `SIMPLE_2D_CREATE_FAULT=vulkan`, 1280x720 page with `auto`, fresh process:
  full frame (921600 px), 0 px against software, `cpu_mirror`, on the first
  and the second frame.
- The CPU pick is `software`, not `cpu_simd` (which the probe order tried
  first). Interleaved, 0 px: 2D 2.4 vs 3.1 ms at 320x200 and 42.8 vs 62.0 ms
  at 1920x1080; sparse page 7.5 vs 7.8 ms and 24.8 vs 31.0 ms. `cpu_simd` is
  slower on this host (aarch64 GB10).

## Limits

- **Device start: about 300-340 ms once per process.** `auto` at 1280x720 and
  above pays it on its first frame (before the change `auto` paid about
  300 ms for the CUDA engine at every size, so this is not new). A process
  that draws only a few large frames is slower than software end to end: a
  single 1280x720 page is 370-392 ms against 31-33 ms, and the start is
  repaid after about 9 2D frames at 1920x1080, 17 at 1280x720, and 30-60 web
  frames. The rule does not know how many frames a caller will draw; whether
  one-shot renders should stay on software is an owner decision.
- **Above 1920x1080 `auto` is software.** Kept-frame 3840x2160 2D lost to
  software in two of three runs and no steady 3840x2160 web run exists
  (`jit_size_sweep_2026-12-01.md`, `web_jit_size_sweep_2026-12-01.md`).
- **256x256 2D is left on software** although both measurements there favor
  Vulkan (0.61x in the sweep, 318 permille in the ratchet): frames are under
  0.5 ms and the device start dominates.
- **`cuda_vulkan` is never picked** although it is the fastest lane on sparse
  pages: its context creation fails intermittently on this host and its
  3840x2160 runs are bimodal.
- **Other platforms keep the probe order**, which lists `cuda` before
  `vulkan`. Nothing was measured there.
- **GUI stays on software at every size.** The one measured form (152x84)
  ties on Vulkan. `ide_vulkan_jit_permille` (472 at 1120x720) is a retained
  engine; `simple ide --gui-frame-once` draws one 960x600 frame, which the
  device start would dominate.
- `test/03_system/gui/web_showcase_full_gpu_offload_spec.spl` renders 96x72,
  below the web band. Its evidence examples now pin `vulkan` when Vulkan is
  viable (13 `GPU-PROVEN` receipts on this host) and one example stays on
  `auto` and asserts the CPU pick.

## Specs

- `test/01_unit/lib/gc_async_mut/gpu/engine2d/auto_lane_spec.spl` — the rule:
  sizes and workloads to lane, explicit names unchanged, no cuda lane.
- `test/02_integration/gpu/engine2d_auto_lane_spec.spl` — 320x200 2D and web
  resolve to software with no auto GPU create attempt and no Vulkan device in
  the process; 1280x720 2D is `vulkan`, `device_readback`, 0 px against
  software (`not exercised` without Vulkan; `SIMPLE_GPU_REQUIRED=1` makes that
  a failure); a 1280x720 page with `auto` is `device_readback` and 0 px;
  `SIMPLE_2D_BACKEND=auto` resolves by the rule; a forced Vulkan create fault
  returns software with the reason and is not retried, while an explicit
  `vulkan` request is still honored; the refusal state is reset at the end.
