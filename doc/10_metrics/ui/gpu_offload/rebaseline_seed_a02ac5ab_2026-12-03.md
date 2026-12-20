# GPU offload re-baseline on the deployed seed (2026-12-03)

**Question (replan R2):** the committed GPU-offload tables were taken on seeds
`db800f2d`, `2452139b`, `966cc231` and `fde48332`. What do the same specs and
the 4K probe say on the deployed seed, do the ratchets still hold, and what do
the 96 px flake and row 514 look like over 50 runs?

**Short answer:** 0 px on every counted frame (446 logged cells). No GPU lane
with a recorded absolute time is slower than in the committed tables, but on
the small scenes the software lane is 2.3-6.8x faster, so six ratio ratchets
are over budget. At 4K the GUI numbers match the last committed table
(vulkan 0.25-0.27x software) and hold on a second form; the IDE frame at 4K
does not gain from the GPU. Row 514 is closed (0 wrong pixels in 50 runs);
rows 511 and 512 stay open.

## Setup

- Seed: a pinned copy, `/home/yoon/.cache/seed-r2-pinned/simple`, sha256
  `a02ac5abb6f2b5db3ecbb0fec46d5f5db45c6113a84f8673afa54b484561b17e`
  (64,474,944 B, `--features vulkan,cuda`, deployed 2026-12-02 12:44). The
  sha was recorded in the header of every cell. `strace` confirmed the pinned
  binary reads `src/lib` from the measuring worktree, not the shared clone.
- Tree: a private worktree of `release/1.0.0`. Two tree states were measured
  and are labelled in every table:
  - **tree A** `48c233b9502`, before #13842 (IDE leak fix);
  - **tree B** `e8dc225f2b2`, after it.
- Host: GB10 (aarch64), NVIDIA ICD. One process per cell under
  `systemd-run --user --scope -p MemoryMax=12G`, every cell under the shared
  GPU perf lock. JIT cells are `SIMPLE_JIT_SPEC_ENTRY=1 simple run`;
  interpreter cells are `simple test --no-session-daemon`.
- Load: tree A cells ran at load 13-33 with other sessions using the same
  Vulkan device outside the lock (their processes were visible in
  `nvidia-smi`). Tree B cells ran at load 4-11 on a quiet host.
  All numbers are **seed JIT** or seed interpreter, not compiled Simple.
- Every A/B pair alternates run order (pass 1 software -> auto, pass 2 the
  reverse).

## Provenance rule: a fallback is not a result

A cell that names `vulkan`, `cuda` or `cuda_vulkan` and is rendered on the CPU
is **not exercised**. It is written `n.e.` below and never tabulated as the
lane. A cell whose first frame came from the CPU mirror while the timed frames
came from the device is written `(cpu)` in the first-frame table.

- No spec or ratchet passed on such a cell: every perf spec asserts
  `device_readback` on each timed frame, so a fallback fails the spec.
- The hole was in `gpu_4k_sweep_probe.spl` (a probe, not a spec): it printed
  an ordinary line with `rendered=cpu`. Of 109 sweep cells, 1 was wholly on
  the CPU, 4 reported the CPU as the backend of their first frame and read
  the timed frames from the device (counted `n.e.` here, conservatively),
  and 5 more had only a CPU-mirror first frame.
- `web_text` on `cuda` had a CPU-mirror first frame in 3 of 3 tree A cells
  with no logged device or context failure, and in 0 of 3 tree B cells. It
  was not attributed and is not filed; the verdict line flags it if it
  returns.
- Fixed in this change: `gpu_perf_lane_verdict`
  (`test/helpers/gpu_offload_perf_ratchet.spl`) and
  `test/05_perf/gui/offload_4k/gpu_offload_lane_verdict_spec.spl` (red 0 of 5, green 5 of
  5); the probe now prints `verdict=exercised` or
  `verdict=not exercised (<reason>)`.

## Ratchets: the over-budget rows are ratios, and the software lane got faster

All rows in `test/05_perf/gui/gpu_offload_perf_budgets.sdn` are ratios: the GPU
lane's steady median as permille of the software median of the same process.
None is in absolute time. The table gives both sides in absolute time, before
(the committed comment or PR) and now (tree B, load 6-8, three runs).

JIT rows:

| row | budget | now (3 runs) | software before -> now | GPU lane before -> now | verdict |
|---|---|---|---|---|---|
| `engine2d_vulkan_jit` | 636 | 1069 / 1488 / 1101 | 2.8-3.0 ms -> 0.60-0.62 ms | ~0.9 ms -> 0.66-0.89 ms | **over**, ratio only |
| `engine2d_cuda_jit` | 2094 | 743 / 766 / 751 | same | ~3.0 ms -> 0.45-0.46 ms | within |
| `engine2d_cuda_vulkan_jit` | 456 | 933 / 956 / 1288 | same | ~0.66 ms -> 0.57-0.78 ms | **over**, ratio only |
| `web_vulkan_jit` | 1956 | 1196 / 1382 / 1203 | 5.4 ms -> 2.5-2.8 ms | ~5.3 ms -> 3.3-3.5 ms | within |
| `web_cuda_jit` | 5096 | 3935 / 4283 / 3864 | same | 25-26 ms -> 10.7-10.8 ms | within |
| `web_cuda_vulkan_jit` | 1798 | 1229 / 1810 / 1436 | same | ~4.9 ms -> 3.4-4.5 ms | 1 of 3 over by 12 |
| `gui_vulkan_jit` | 1942 | 1091 / 1480 / 1428 | 5.4-5.7 ms -> 2.3 ms | 4.5-6.0 ms -> 2.5-3.4 ms | within |
| `gui_cuda_jit` | 2782 | 1405 / 1454 / 1473 | same | 7.7-7.9 ms -> 3.2-3.4 ms | within |
| `gui_cuda_vulkan_jit` | 2882 | 2286 / 2563 / 2073 | same | 4.9-8.3 ms -> 4.8-5.9 ms | within |
| `ide_vulkan_jit` | 944 | 1221 / 1262 / 1254 | 13.6-15.7 ms -> 5.9-6.4 ms | 6.3-7.9 ms -> 7.5-7.9 ms | **over**, ratio only |
| `ide_cuda_jit` | 3914 | 3344 / 3676 / 3232 | same | not recorded -> 19.8-21.9 ms | within |
| `ide_cuda_vulkan_jit` | 1782 | 1908 / 2154 / 1931 | same | not recorded -> 11.8-12.8 ms | **over** |

- "GPU lane before" is the committed permille times the committed software
  median where the comment gives no absolute time (marked `~`). The IDE
  before-numbers are from PR #13199.
- `ide_cuda_vulkan_jit` has no committed absolute time for the lane, so "ratio
  only" cannot be shown for it. Its ratio rose 2.2x while software got 2.3x
  faster, which is consistent with an unchanged lane but is not proof.
- On tree A under load 18-25 the same rows read: engine2d vulkan 772 / 934 /
  2535, cuda_vulkan 740 / 943 / 777; web vulkan 1839 / 2430 / 1642, cuda 4323
  / 6283 / 2354, cuda_vulkan 2441 / 1410 / 1332; gui vulkan 600 / 1131 / 1134,
  cuda 1050 / 1191 / 1139, cuda_vulkan 983 / 2437 / 1636; ide vulkan 9263 /
  1876 / 2291, cuda 8236 / 3611 / 3670, cuda_vulkan 2900 / 3783 / 2740. With 3
  or 4 timed frames of 1-10 ms each these are too noisy to rank under that
  load; the tree B runs are the ones to read.

Interpreter rows (tree A, load 13-21, three runs):

| row | budget | now | software before -> now | GPU lane before -> now | verdict |
|---|---|---|---|---|---|
| `engine2d_vulkan` | 112 | 57 / 50 / 58 | 1.32 s -> 0.54-0.65 s | ~74 ms -> 31-33 ms | within |
| `engine2d_cuda` | 98 | 50 / 123 / 50 | same | ~65 ms -> 28-80 ms | 1 of 3 over |
| `engine2d_cuda_vulkan` | 22 | 14 / 19 / 13 | same | ~15 ms -> 7-13 ms | within |
| `web_vulkan` | 2712 | 1004 / 910 / 882 | 158 ms -> 148-155 ms | ~214 ms -> 134-153 ms | within |
| `web_cuda` | 1714 | n.e. / 828 / 791 | same | ~135 ms -> 122-123 ms | within |
| `web_cuda_vulkan` | 1856 | 920 / 911 / 866 | same | ~147 ms -> 134-140 ms | within |
| `gui_vulkan` | 162 | 253 / 257 / 256 | 3.6 s -> 0.53-0.54 s | ~290 ms -> 136-137 ms | **over**, ratio only |
| `gui_cuda` | 1830 | n.e. / 864 / 867 | same | ~3.4 s -> 0.46 s | within |
| `gui_cuda_vulkan` | 152 | n.e. / 216 / 209 | same | ~270 ms -> 112-115 ms | **over**, ratio only |
| `ide_vulkan` | 66 | 55 / 29 / 29 | not recorded -> 4.2 s | not recorded -> 122-231 ms | within |
| `ide_cuda` | 144 | n.e. / 72 / 72 | same | not recorded -> 302-305 ms | within |
| `ide_cuda_vulkan` | 68 | 55 / 30 / 30 | same | not recorded -> 127-234 ms | within |

**No budget row was changed.** The rows may only go down, and the six
over-budget rows are filed as todo row 800 with these numbers so the owner can
re-baseline them with both sides recorded. Until then
`gpu_offload_2d_perf_spec` and `gpu_offload_ide_perf_spec` fail under the JIT
and `gpu_offload_gui_perf_spec` fails under the interpreter, at 0 px.

Where the software speed-up comes from: it is not the deployed seed's JIT. An
alternated A/B of a software-only split probe on the older seed
`00dcf451f1d4cf9e` and on `a02ac5ab`, same tree, gave the same times (256x256:
draw 144-149 us vs 109-116 us, `read_pixels_with_source` 141-143 us vs 127
us). The committed 2.8-3.0 ms was measured on seed `966cc231` and tree
`6e99d96f116`; the change landed between that pair and `00dcf451`. It was not
bisected further.

Other specs, tree A: `gpu_offload_gui_cuda_parity_spec` 3 of 3 (JIT) and 3 of
3 (interpreter), 0 px; `gpu_offload_ondevice_present_spec` 3 of 3, 0 px, 4K
host round trip 70-71 ms against 1.1-1.4 ms device resident on vulkan;
`browser_session_jit_click_spec` 1 of 1 and
`jit_nested_enum_pattern_co_compiled_spec` 2 of 2, which is the deployed-seed
proof for the nested-enum fix.

## 4K sweep, frames released by the caller (tree A)

`gpu_4k_sweep_probe.spl`, 3840x2160, 20 timed frames, median / p95 ms, pass 1 ;
pass 2 (; pass 3 where a cell was re-run). `n.e.` = not exercised.

| scene | software | vulkan | cuda | cuda_vulkan | auto (resolved) |
|---|---|---|---|---|---|
| scene2d | 45.7/52 ; 45.1/46 ; 43.5/50 | 27.8/36 ; n.e. ; 25.9/27 | 50.8/52 ; 51.6/57 | 30.3/44 ; 21.5/22 | 25.7/28 (vulkan) ; 45.1/46 (software) ; 26.3/29 (vulkan) |
| web_sparse | 35.0/38 ; 35.6/38 | 28.4/42 ; 27.3/31 | 67.8/122 ; 64.2/76 | 33.8/42 ; 26.9/29 | 36.2/41 ; 36.2/44 (software) |
| web_text | 80.9/95 ; 80.1/93 | 62.4/81 ; 55.1/63 | 298/334 ; 295/314 | 98.3/137 ; 53.2/68 | 79.1/94 ; 77.9/92 (software) |
| web_list | 168/466 ; 160/217 | 197/302 ; 135/184 | 150/392 ; 170/308 | 194/253 ; 143/245 | 167/225 ; 166/211 (software) |
| gui | 284/294 ; 289/291 | 71.4/76 ; 77.4/98 | n.e. ; 444/667 | 61.7/103 ; 60.5/99 | 283/291 ; 289/328 (cpu) |
| gui_form2 | 319/325 ; 314/321 | 92.7/138 ; 74.8/82 | 452/478 ; 448/453 | 96.9/316 ; 65.3/69 | 318/353 ; 313/317 (cpu) |

Against `4k_sweep_2026-12-01.md` (seed `db800f2d`):

- **GUI at 4K matches the last committed table.** Software 284-289 ms, vulkan
  71-77 ms, ratio **0.25-0.27**. `gui_4k_software_glass_2026-12-01.md` already
  recorded the glass fix (software 1,118-1,121 ms -> 310-316 ms on an idle
  host, vulkan/software 0.19-0.33 under load 52-77); the 1,122-1,154 ms of
  `4k_sweep_2026-12-01.md` predates it. cuda went 2,120-2,668 ms -> 444 ms
  and is still slower than software.
- **The second GUI form agrees**: software 314-319 ms, vulkan 75-93 ms
  (0.24-0.29), cuda_vulkan 65-97 ms (0.21-0.30), 0 px.
- **Web text now wins on vulkan**: 55-62 ms against 80-81 ms software (it was
  152-257 ms against 123-149 ms). cuda_vulkan is 53-98 ms. Web list is a tie
  inside the run spread; web sparse wins by 20-25 %.
- `scene2d auto` resolved to vulkan in two passes and to software in one,
  after `vkCreateDevice` failed in that process.

First frame on the lane, ms (pass 1 ; pass 2 ; pass 3), with the software cold
frame of the same process for scale:

| scene | software lane first | vulkan first | cuda first | cuda_vulkan first |
|---|---|---|---|---|
| scene2d | 834 ; 49 ; 46 | 2968 ; n.e. ; 399 | 1421 ; 5133 | 3926 ; 621 |
| web_sparse | 191 ; 37 | (cpu) ; 837 | 1549 ; 521 | 3996 ; 10887 |
| web_text | 416 ; 205 | 1421 ; 2975 | (cpu) ; (cpu) | 1560 ; 3346 |
| web_list | 167 ; 363 | 12721 ; 4950 | 5784 ; 4593 | (cpu) ; 1723 |
| gui | 295 ; 471 | 7545 ; 478 | n.e. ; 1450 | 9715 ; 944 |
| gui_form2 | 1088 ; 331 | 653 ; 1219 | 5115 ; 1512 | 2053 ; 717 |

The Vulkan first frame was 0.0-7.3 s slower than the software lane's first
frame in these cells; the multi-second ones logged `vkCreateDevice` retries.
The "software first" column is the first frame on the software lane after the
oracle frame of the same process, so it is a warm frame, not a cold start.

GUI at 4K again on tree B, quiet host (load 4-6), two alternated passes:

| scene | software median / first ms | vulkan median / first ms | vulkan/software | capacity KB per frame |
|---|---|---|---|---|
| gui | 278/743 ; 283/295 | 70.2/1951 ; 70.2/523 | 0.25 ; 0.25 | 639 / 589 |
| gui_form2 | 307/869 ; 310/320 | 75.2/8358 ; 73.2/398 | 0.24 ; 0.24 | 774 / 716 |

The first-frame gap with the device free was 1.2 s and 0.23 s on `gui`, 7.5 s
(two failed `rt_vulkan_init` before it came up) and 0.08 s on `gui_form2`.

## Memory: array capacity growth per released frame (KB; identical in every pass)

| scene | software | vulkan | cuda | cuda_vulkan | before (software / vulkan / cuda / cuda_vulkan) |
|---|---|---|---|---|---|
| scene2d | 4,242 | 82 | **0** | 1 | 4,305 / 41 / 64,800 / 1 |
| web_sparse | 147 | 182 | 89 | 163 | 2,019 / 1,766 / 66,501 / 1,753 |
| web_text | 2,880 | 2,664 | 1,374 | 2,656 | 58,647 / 45,838 / 109,701 / 45,831 |
| web_list | 7,385 | 4,681 | 2,029 | 4,423 | 24,687 / 5,517 / 68,441 / 5,384 |
| gui | 639 | 589 | 577 | 589 | 821 / 566 / 259,777 / 566 |
| gui_form2 | 774 | 716 | 627 | 715 | not measured |

- The cuda lane no longer retains a frame per frame (64,800 -> 0), and the
  web text page dropped 17-20x on every lane.
- Growth is **not zero**: 0.6-0.8 MB per GUI frame, 2.7 MB per web text frame
  and 4.4-4.7 MB per web list frame on the GPU lanes, 4.2 MB per 2D frame on
  software. It is the same on every pass, so it is retained arrays, not
  noise. Row 511 therefore stays open, narrowed to these numbers.

## IDE frame at 3840x2160

Tree A (before #13842), one-shot `ide_render_gui_frame`, released frames:

| lane | median / p95 ms (pass 1 ; pass 2) | capacity KB per frame |
|---|---|---|
| software | 1417/2486 ; 654/1353 | 155,025 |
| vulkan | 1269/2332 ; 861/1701 | 150,099 |
| cuda | n.e. ; 1301/2474 | 150,086 |
| cuda_vulkan | 1247/2277 ; 983/1739 | 150,119 |

Tree B (after #13842), two alternated passes, load 8-11:

| path | lane | median / p95 ms | first ms | capacity KB per frame |
|---|---|---|---|---|
| retained `IdeGuiFrameEngine` | software | 35.5/40 ; 36.1/42 | 42 ; 47 | 522 |
| retained | vulkan | 31.6/39 ; 31.3/38 | 355 ; 316 | 367 |
| retained | cuda | 94.2/100 ; 94.2/96 | 425 ; 423 | 342 |
| retained | cuda_vulkan | 33.5/40 ; 35.4/41 | 1548 ; 595 | 366 |
| one-shot `ide_render_gui_frame` | software | 62.4/741 ; 38.6/47 | 40 ; 45 | 65,347 |
| one-shot | vulkan | 49.4/322 ; 43.0/61 | 326 ; 326 | 65,188 |
| one-shot | cuda | 115/924 ; 112/728 | 420 ; 417 | 65,176 |
| one-shot | cuda_vulkan | 253/356 ; 53.1/63 | 616 ; 610 | 65,208 |

- #13842 took the software IDE frame at 4K from 0.65-1.4 s to 36 ms and the
  growth from 150 MB to 0.5 MB per frame on the retained path.
- **At 4K the IDE does not gain from the GPU**: vulkan is 0.87-0.89x software
  and cuda_vulkan 0.94-0.98x, with a first frame 0.27-1.5 s slower. cuda is
  2.6x slower.
- The one-shot path still retains one whole frame (65 MB) per frame on every
  lane: the dead engine's buffers are not freed after `shutdown()`. That is
  row 611 (a), heap fields of a freed instance.

New spec `test/05_perf/gui/offload_4k/gpu_offload_4k_cells_perf_spec.spl` (JIT only),
red `budget-missing` first, then green 2 of 2 in two runs:

| row | budget | measured | software median | lane median |
|---|---|---|---|---|
| `ide4k_vulkan_jit_permille` | 1722 | 861 / 932 / 187 | 34-36 ms (167 ms in run 3) | 31-32 ms |
| `ide4k_cuda_vulkan_jit_permille` | 1966 | 983 / 1101 / 218 | same | 35-38 ms |
| `gui4k_form2_vulkan_jit_permille` | 522 | 261 / 394 / 223 | 0.34-0.65 s (tree A) | 95-146 ms |
| `gui4k_form2_cuda_vulkan_jit_permille` | 632 | 236 / 324 / 316 | same | 86-207 ms |

## Kept frames (caller keeps every frame, 6 timed frames, tree A)

Median / p95 ms ; capacity KB per frame. A kept 4K frame is 64,800 KB.

| scene | software | vulkan | cuda | cuda_vulkan |
|---|---|---|---|---|
| scene2d | 142/315 ; 69,043 | 119/174 ; 64,883 | 52.0/52 ; 64,801 | 277/366 ; 64,802 |
| web_sparse | 105/149 ; 64,948 | 28.8/158 ; 64,983 | 64.2/66 ; 64,890 | 136/315 ; 64,964 |
| web_text | 170/263 ; 67,681 | 53.1/62 ; 67,465 | 303/440 ; 66,176 | 299/466 ; 67,457 |
| web_list | 253/941 ; 72,186 | 194/288 ; 69,482 | 285/453 ; 66,830 | 231/491 ; 69,224 |
| gui | 289/454 ; 65,440 | 75.8/155 ; 65,391 | 586/623 ; 65,378 | 117/245 ; 65,390 |
| gui_form2 | 310/368 ; 65,576 | 84.8/191 ; 65,517 | n.e. | 69.5/117 ; 65,516 |

Kept scene2d, vulkan against software, median ms, alternated pairs:

| tree, load | pairs (vulkan vs software) | vulkan <= software |
|---|---|---|
| A, 13-36 | 119 vs 142 ; 54.3 vs 134 ; 168 vs 174 | 3 of 3 |
| B, 5-6 | 27.3 vs 57.9 ; 24.6 vs 45.1 ; 377 vs 45.0 ; 118 vs 46.0 ; 24.7 vs 46.0 ; 24.7 vs 44.7 | 4 of 6 |

Kept frames add exactly one frame of capacity on every lane (the cuda lane
used to add two). The vulkan kept path is bimodal: a frame takes 23-25 ms or
250-800 ms (per-cell min 23.2-24.4 ms, max 25.5-802 ms), so a 6-frame median
lands on either side. Software shows the same tail (p95 255-474 ms).

## Flake loops (tree A, 50 fresh processes each, counts)

| loop | runs | result |
|---|---|---|
| `gpu_offload_web_vulkan_first_frame_spec` (the 96 px flake, as planned) | 50 | 50 of 50 frame 0 `device_readback`, **0 of 50** differ from the oracle |
| dpr4 `anim01` on vulkan (`html_layout_compare --suite animation --device-scale 4`, where the 96 px was seen) | 50 | 200 of 200 frames `device_readback`, **0 of 50** runs differ at t=0, 0 px on all frames |
| `vulkan_readback_large_frame_perf_spec`, vulkan 1920x1080 (row 514) | 50 | **0 wrong px**: 600 fresh first frames after a different-colour download, 2,500 frames whose colour changes every frame, 600 steady frames |
| same, vulkan 3840x2160 | 50 | 0 wrong px over the same counts |
| same, cuda_vulkan, both sizes | 43 exercised, 7 n.e. | 0 wrong px |
| fresh process naming `cuda` (256x256, 2 frames) | 50 | 34 on cuda, **16 not exercised** (fell back to the CPU) |
| fresh process naming `cuda_vulkan` | 25 | 18 on cuda_vulkan, **7 not exercised** |

- Load 6-24, GPU utilisation at most 7 % at cell start, other sessions
  creating devices during the loops (13 of 50 first-frame runs logged a failed
  `rt_vulkan_init` and still read frame 0 from the device).
- The 96 px flake did not occur in 100 fresh processes. The original
  occurrence was under 96 % foreign GPU utilisation, which these loops did not
  reproduce, so the bug record stays open with these counts.
- Row 514's fix (`f9b35498843`, the staging host-read barrier) is an ancestor
  of the seed base `04c67a0a3cd`. The base rate before the fix was 2 of 10
  runs; 50 clean runs on frames built to expose a stale readback meet the bar.
- The same spec's **time** gates failed in 23 of 50 runs at 0 px. Vulkan at
  1080p was slower than software in 8 of 50 (median 881 permille; vulkan
  5.6-9.7 ms, software 7.2-8.7 ms). Filed as row 802.
- `chrome_event_animation_gpu_compare_spec`: 3 runs, every GPU lane frame
  `device_readback` and 0 px against the oracle in all three; the spec failed
  2 of 3 on the Chrome side (`[chrome-suites] FAIL UnknownVizError`, the
  `ev01_scroll_0` capture is missing in all three). Filed as row 803.

## Device and context creation on the shared host

- `vkCreateDevice` returned `VK_ERROR_INITIALIZATION_FAILED` after its 5
  attempts at least once in 66 of 388 tree A cells, while other sessions were
  creating devices, and in 1 of 58 tree B cells, on a quiet host (load 5.6;
  that cell's first frame took 8.4 s and came from the device). A lane that
  named `vulkan` then either recovered on a later attempt (first frame up to
  12.7 s) or ran on the CPU. The link to other sessions is a correlation, not
  a shown cause. Filed as row 801.
- CUDA context creation still fails after the bounded retry of #13309 and
  #13404: 16 of 50 and 7 of 25 fresh processes above, and 5 lanes across the 36
  spec runs printed `not exercised`. Row 512 stays open with these counts.

## Software GUI window growth (152x84, 50 frames, retained engine, tree A)

| lane, frames | capacity KB per frame | RSS KB per frame |
|---|---|---|
| software, kept (frame is 102 KB) | 296 ; 296 | 625 ; 587 |
| software, released | 197 ; 197 | 475 ; 518 |
| vulkan, kept | 358 ; 358 | 544 ; 633 |

RSS growth is 0.47-0.63 MB per frame, down from about 1.1 MB, and it is not
flat: about 0.2 MB of array capacity per frame is retained after the caller
releases its frame, on software and on vulkan alike. The bug
`gui_content_software_window_rss_growth_26mb_per_frame_2026-11-30.md` stays
open.

## What this changes

- **D1 (GUI `auto` at 4K): the recommended default "not today" stands, with
  one input changed.** Against the plan's two conditions:
  - Steady vulkan <= 0.5x software at 0 px on two forms and the IDE frame:
    met on both forms (0.25-0.27 and 0.24-0.29), **not met on the IDE frame**
    (0.87-0.89 on the retained path). The GUI ratio is the same as the last
    committed table (0.19-0.33); the second form confirms it; the IDE result
    is new and means a 4K GPU pick should not include the IDE.
  - First-frame diff under 300 ms: met in 2 of 4 runs with the device free
    (0.08, 0.23, 1.2 and 7.5 s), and never guaranteed, because
    `vkCreateDevice` can fail or retry for seconds. The plan's remedy (first
    frame on the CPU engine, device started afterwards) is still required
    and now also needs a fallback when the device never comes up.
- **R5 stays before R6.** Kept-frame 2D on vulkan beat software in 7 of 9
  alternated pairs but was 2.6-8.4x slower in the other two, so R5's bar is
  not met; the kept path is erratic, not slow. R6's first bar "web text at 4K
  on vulkan <= software" is already met with released frames (55-62 ms
  against 80-81 ms, two passes), so R6 reduces to the small-page host cost
  and the web `auto` cap.
- **R3 order confirmed for (a).** The one-shot IDE path retains a whole 4K
  frame per frame on every lane after `shutdown()`: heap fields of a freed
  instance. That is the largest per-frame growth measured here.
- **New work ahead of R7**: device creation (row 801) and CUDA context
  creation (row 512) make any automatic GPU pick unreliable on a shared
  device.

## Not covered

- Compiled Simple (row 520): every number is the seed JIT or interpreter.
- The 96 px flake under 96 % foreign GPU utilisation.
- Tree A cells were not repeated on tree B except the IDE cells, the three
  small-scene JIT specs and two scene2d cells.
- Raw logs: `/home/yoon/.cache/gpu-r2-logs/` on the measuring host (not
  committed).
