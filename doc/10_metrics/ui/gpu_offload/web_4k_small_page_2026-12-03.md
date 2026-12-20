# Web at 4K and small-page host cost (R6), 2026-12-03

Lane `work/gpu-offload-r6-web-20261203`, item R6 of
`doc/03_plan/ui/gpu_offload/gpu_offload_replan_for_fable_2026-12-01.md`.

- Seed: `~/.cache/seed-r6-pinned/simple`, a copy of the deployed seed taken at
  the start, sha256 `a02ac5abb6f2b5db3ecbb0fec46d5f5db45c6113a84f8673afa54b484561b17e`
  (64,474,944 B, `vulkan,cuda`, seed rev `04c67a0a3cd`). Every number below is
  from that binary, `SIMPLE_JIT_SPEC_ENTRY=1`, NVIDIA GB10,
  `VK_ICD_FILENAMES=nvidia_icd.json`, 12 GB cgroup.
- Trees: "before" = `0f65e24c020` (release/1.0.0 after #13860), "after" = this
  branch. Both in their own worktrees, runs alternated.
- Host: shared, load 7-16, other lanes on the same device (several
  `vkCreateDevice` retries and first frames of 0.6-10 s). GPU timing runs held
  the GPU perf lock.

## Result in one paragraph

Two host cuts make every lane's text and readback cheaper: the software
glyph-quad memo key (7.1-7.9 us -> 4.2-4.9 us per glyph) and the readback
checksum (1.63 ms -> 0.71 ms at 1280x720). Both are 0 px against the tree
before. They move the software frame more than the vulkan frame, and that
decides the 4K question the other way: before the cuts vulkan won all three
web pages at 3840x2160, after them only the text page wins (the sparse and the
list page tie), so the web `auto` band is **not** raised and stays at 1920x1080. One
batch above the Vulkan glyph cap no longer falls to the per-glyph host
composite.

## (a) 3840x2160: vulkan against software

`test/05_perf/gui/offload_4k/gpu_offload_web_4k_perf_spec.spl`: three pages,
three rounds per page in one process with the lane order alternated, 3 warm
and 5 timed frames per lane per round, every frame released, 0 px against the
software frame and `device_readback` on every timed vulkan frame (15 of 15
per page per run, `gpu_perf_lane_verdict` = `exercised`). Permille = vulkan
median / software median.

Before the host cuts (tree with only the over-cap fix; two process runs):

| page | rounds, run 1 | rounds, run 2 | software ms | vulkan ms |
|---|---|---|---|---|
| sparse | 825 / 911 / 815 | 758 / 815 / 794 | 34.3-34.9 | 28.0-31.2 |
| text | 637 / 612 / 664 | 633 / 739 / 674 | 78.1-85.9 | 49.8-57.0 |
| list | 931 / 548 / 784 | 913 / 776 / 856 | 152-270 | 137-176 |
| list, 2560x1440 | 929 / 860 / 840 | 809 / 1596 / 920 | 94-126 | 78-151 |

That is the R2 result again (text 55-62 ms against 80-81 ms): 23 of 24 rounds
at or below software.

After the host cuts (the shipped tree; four process runs. Runs 2 and 4 were
the quiet ones; runs 1 and 3 had load 13-16 and other lanes on the device):

| page | run 1 | run 2 | run 3 | run 4 | software ms (runs 2, 4) | vulkan ms (runs 2, 4) |
|---|---|---|---|---|---|---|
| sparse | 1089 / 1200 / 1588 | 974 / 1087 / 1135 | 937 / 1273 / 1091 | 1063 / 894 / 987 | 24.7-31.0 | 27.3-28.5 |
| text | 1532 / 1224 / 910 | 889 / 917 / 914 | 698 / 1559 / 661 | 794 / 858 / 826 | 59.4-69.3 | 52.9-57.7 |
| list | 1237 / 809 / 883 | 1581 / 693 / 1104 | 1337 / 969 / 934 | 1010 / 942 / 864 | 137-220 | 136-216 |
| list, 2560x1440 | 1452 / 1440 / 1166 | 1240 / 1343 / 907 | 1069 / 1528 / 1400 | 743 / 1128 / 906 | 91-139 | 91-136 |

- Software got faster at 4K (sparse 34.5 -> 25-31 ms, text 78-86 -> 59-69 ms):
  the readback checksum alone is 6.2-6.8 ms of a 4K frame now (measured; about
  15 ms before, extrapolated from 1.8 ns per pixel), and the memo key is the
  rest of the text page's gain.
- Vulkan did not move at 4K (sparse 28-31 -> 27-28 ms, text 50-57 -> 53-58 ms).
  In the code its device readback carries its own checksum
  (`backend_vulkan.spl`, not `engine2d_readback_rows`) and its glyphs are
  composited by the device kernel, not the memo; why the 1280x720 text page
  on vulkan still dropped 3 ms (below) was not traced.
- Verdict per page on the shipped tree, rounds at or below software: text 9
  of 12 (0.79-0.92 in the quiet runs); sparse 4 of 12 (0.89-1.14 in the quiet
  runs, a tie); list 7 of 12 (a tie); the 2560x1440 list page 3 of 12.
- **Cap decision:** "web" is one workload and the rule gives a GPU lane only
  where it is at or below software; a tie stays on the CPU. Only the text page
  wins, so `ENGINE2D_AUTO_WEB_MAX_PIXELS` stays 1920x1080 and `auto` at 4K
  stays on software (asserted by the spec, 0 px). The spec prints the three
  medians and the band verdict on every run (run 4 printed `true`, runs 1-3
  `false`); its ratchet rows (`web4k_*_vulkan_jit_permille`,
  `web1440_list_vulkan_jit_permille`) bound the worst round at 2.0 x the
  median of the 9 rounds of runs 1-3.
- Kept frames (`WEB4K_KEEP=1`, text page): before the cuts 552 / 415 / 806
  and 491 / 427 / 782 (the software lane paid 106-227 ms per kept frame);
  after, in the loaded run 1, 1537 / 1414 / 1753 (vulkan 257-389 ms against
  software 167-222 ms). The kept path is erratic on both lanes; R5 owns it.

What would raise the band: the vulkan frame at 4K is now bounded by its own
readback (download, mirror copy), which is R5's subject, not by drawing.

### In-band sizes after the cuts

The band itself (1280x720 to 1920x1080) rests on
`web_jit_size_sweep_2026-12-01.md` (vulkan 0.40-0.73x on the sparse and the
text page, older seed). `gpu_4k_sweep_probe.spl`, 20 timed frames, median ms,
two passes with the lane order swapped (software ; vulkan):

| page | 1920x1080 before | 1920x1080 after | 1280x720 before | 1280x720 after |
|---|---|---|---|---|
| sparse | 13.2, 13.5 ; 18.5, 16.9 | 9.9, 9.1 ; 14.4, 13.9 | 8.0, 7.6 ; 7.1, 7.9 | 6.8, 6.2 ; 8.4, 9.5 |
| text | 37.7, 33.5 ; 21.7, 25.7 | 24.9, 21.7 ; 20.5, 23.2 | 18.2, 18.9 ; 14.8, 14.3 | 11.7, 13.9 ; 11.4, 11.2 |
| list | 67.1, 69.5 ; 64.7, 67.8 | 53.0, 62.1 ; 58.9, 64.2 | 36.6, 37.2 ; 36.1, 43.0 | 32.3, 36.2 ; 41.7, 40.6 |

- The sparse page already lost on vulkan at 1920x1080 **before** this change
  (1.25-1.40x) on seed `a02ac5ab`; it loses by more after (1.45-1.53x).
- The text page was the band's win (0.58-0.77x at 1080p, 0.76-0.81x at 720p
  before); after the cuts it is a tie (0.82-1.07x and 0.81-0.97x).
- The list page ties at 1080p and loses at 720p (1.12-1.29x after).
- So on this seed no web page has a clear vulkan win anywhere in the band.
  The band is **not changed here**: it is the rule's lower edge, pinned by
  `engine2d_auto_lane_spec` and `auto_lane_spec`, and shrinking it is the
  owner decision D5 extended downwards. Filed as todo row 860. An unpinned
  in-band page is not slower than before in absolute time (the vulkan frame
  did not move); it is slower than the software lane it could now take.

## (a) Per-glyph host composite on Vulkan

Counted, not read: with a print on the engine's `cpu` font target, the three
4K pages reach the host composite 0 times in 3 frames each on `vulkan`. The
reachable case was one overlap-free batch above `VULKAN_FONT_FRAME_GLYPH_CAP`
(4096): rejected, then one whole-framebuffer download per glyph. It is now
composited on the device in slices of at most 4096 quads
(`VulkanBackend._composite_font_batch_capped`).

`test/05_perf/gui/offload_4k/vulkan_font_over_cap_batch_spec.spl`, one run of
4200 glyphs 12 px apart on a 50500x16 surface:

| case | before | after |
|---|---|---|
| grayscale | route `cpu` (`vulkan:font-frame-glyph-cap-exceeded`), 282-352 ms, 0 px | route `vulkan` (`queued-packed-font-batch`), 22 ms, 0 px |
| LCD | route `cpu`, 272-294 ms, 0 px | route `vulkan`, 23 ms, 0 px |
| LCD, 3 px apart (overlapping, already split into 4 dispatches) | `vulkan`, 438 ms | `vulkan`, 399 ms |

Record and what stays open:
`doc/08_tracking/bug/web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`.

## (b) Small-page host cost

### Profile (before tree, temporary timers, not committed)

Software lane, steady frames, microseconds per frame:

| page, size | frame | text commands | of which `draw_text_with_advances` | readback checksum |
|---|---|---|---|---|
| sparse 320x200 (5 text commands) | 2,500-2,700 | 920-1,110 | 700-800 | 112 |
| text 320x200 (7) | 2,480-2,590 | 1,600-1,730 | | 112 |
| list 320x200 (12) | 5,210-5,290 | 2,290-2,350 | | 112 |
| sparse 1280x720 (5) | 6,700-7,000 | 1,270-1,320 | | 1,630-1,650 |
| text 1280x720 (18) | 17,300-18,600 | 10,700-11,700 | 10,000-10,600 | 1,630-1,650 |
| list 1280x720 (41) | 35,800-36,500 | 14,200-14,800 | 12,400-13,000 | 1,630-1,650 |

- The older figures (text commands 3.1-5.3 ms of a 7-9 ms frame at 320x200,
  checksum 28 ms at 720p) are stale: the font-atlas holder switch and the
  one-pass checksum already landed. Text commands are still the largest part
  (37-63 %); the checksum is 4-24 %.
- Inside a text command on the software lane the time is the glyph blit, not
  staging: text page at 720p, per frame: plan 0.4 ms, stage 1.4 ms, draw
  8.7 ms for about 1,500 glyphs (5.8 us per glyph).
- Inside one memoized glyph (`Engine2D._draw_glyph_quad_memo`, every glyph of
  a steady frame is a hit), microseconds per glyph: destination read 0.55,
  uniform-background compare 0.45, cell copy 0.4, span draw 0.6, and the
  lookup **4.5-5.9**, of which the dict lookup and cell compare are 0.44. The
  rest is building the key: an interpolated text of seven fields,
  `"{lcd}:{w}:{h}:{ax}:{ay}:{color}:{bg}"`. Isolated: 2,906 ns per lookup with
  the text key against 154 ns with an integer key (`Dict<i64, i64>`, 100,000
  lookups over 300 entries, same hits).

### Cut 1: integer memo key (the biggest)

The key is an integer mix of the same seven fields; the slot keeps the fields
(five words) and they are compared exactly, then the cells as before. A
collision of the mix can only miss, never serve another entry's pixels. Limit,
eviction and validation are unchanged.

`test/05_perf/browser/glyph_memo/web_software_glyph_memo_perf_spec.spl` (one 100-glyph
LCD run on a software engine, 40 draws x 5 rounds, clear-only time subtracted,
fastest round; unit = 1000 pixels summed in a JIT loop of the same process),
three alternated pairs:

| | glyph ns (fastest round) | permille of the unit | spec |
|---|---|---|---|
| before | 7,270 / 7,945 / 7,101 | 4,521 / 4,931 / 4,466 | fails (row 3,900) |
| after | 4,859 / 4,326 / 4,248 | 3,019 / 2,697 / 2,656 | passes |

The steady frame equals the cold-memo frame pixel for pixel (asserted).

### Cut 2: readback checksum, eight pixels per iteration

`engine2d_pixel_checksum` on compiled lanes sums eight pixels per loop
iteration (the seed JIT pays per iteration). Same value: an i64 sum of values
below 2^32 is exact in any order, and
`engine2d_pixel_checksum_lanes_spec.spl` now also checks every tail length
0-33 against the plain sum (JIT and interpreter). Measured on the frame the
web page produced, best of 5: 112 -> 47-48 us at 320x200, 1,618-1,651 ->
697-725 us at 1280x720, 3,741-3,801 -> 1,588-1,659 us at 1920x1080, and
6,182-6,780 us at 3840x2160 after (not measured before).

### Before / after, whole frames

`gpu_4k_sweep_probe.spl` (it now prints a position-sensitive `frame_hash` of
one more frame, and the checksum time), 20 timed frames, median ms, pass 1
(before first) ; pass 2 (after first):

| page, size | software before | software after | vulkan before | vulkan after |
|---|---|---|---|---|
| sparse 320x200 | 3.1 ; 2.8 | 2.9 ; 2.2 | 3.4 ; 4.0 | 3.6 ; 4.4 |
| text 320x200 | 2.9 ; 2.6 | 2.2 ; 2.0 | 3.2 ; 2.4 | 3.2 ; 2.4 |
| list 320x200 | 5.1 ; 4.9 | 5.1 ; 4.5 | 5.6 ; 5.5 | 5.7 ; 5.2 |
| sparse 1280x720 | 8.0 ; 7.6 | 6.8 ; 6.2 | 7.1 ; 7.9 | 8.4 ; 9.5 |
| text 1280x720 | 18.2 ; 18.9 | 11.7 ; 13.9 | 14.8 ; 14.3 | 11.4 ; 11.2 |
| list 1280x720 | 36.6 ; 37.2 | 32.3 ; 36.2 | 36.1 ; 43.0 | 41.7 ; 40.6 |

- **0 px against before:** the `frame_hash` and the readback checksum are
  identical between the two trees on all 12 cells in both passes (24 of 24),
  and each cell is 0 px against its in-process software frame.
- Software: -7 to -23 % at 320x200 (list: 0 to -8 %), -15 to -18 % on the
  sparse page and -26 to -36 % on the text page at 1280x720.
- Vulkan sparse 1280x720 read slower after in both passes. Seven more
  alternated runs (30 frames each): before 9.1 / 6.7 / 6.4 / 7.3, after 10.6 /
  6.8 / 8.0 / 8.4, and after with the Vulkan font file reverted 6.5 / 8.3 /
  6.7 against 7.3 / 6.5 / 7.7. The cell moves 6.4-10.6 ms in both trees with
  the other device users; no change is attributable.
- Vulkan text 1280x720: 14.3-14.8 -> 11.2-11.4 ms in both passes.

### Existing ratchets on the shipped tree

Three alternated pairs, before and after (`gpu_offload_{2d,web,gui,ide}_perf_spec`),
load 13-16:

| row | budget | before | after |
|---|---|---|---|
| `engine2d_vulkan_jit` | 636 | 2138 / 916 | 1289 / 1571 / 2520 |
| `engine2d_cuda_vulkan_jit` | 456 | 859 / 1161 / 1055 | 1381 / 1579 / 2459 |
| `web_vulkan_jit` | 1956 | 1878 / 1456 / 774 | 1088 / 1784 / 1157 (and 1304 / 1714 / 1953) |
| `web_cuda_jit` | 5096 | 4272 / 3179 / 2458 | 2028 / 4035 (and 4570 / 11612 / 3698) |
| `web_cuda_vulkan_jit` | 1798 | 1624 / 1595 / 742 | 720 / 2943 (and 1291 / 3086 / 1093) |
| `gui_vulkan_jit` | 1942 | 1085 / 1302 / 1151 | 2775 / 769 / 1248 |
| `ide_vulkan_jit` | 944 | 1658 / 1612 / 1209 | 1370 / 1699 (and 1127) |
| `ide4k_*`, `gui4k_form2_*` | 1722-1966, 522-632 | | 243 / 246, 234 / 194 |

No budget was changed. The two `engine2d_*` rows were already over in R2
(`rebaseline_seed_a02ac5ab_2026-12-03.md`). `ide_vulkan_jit` is over in every
run of both trees today (software 6.2-6.8 ms on both, vulkan 8.7-11.6 ms): a
row to re-take on a quiet host, not an effect of this change. The outliers
(`web_cuda_jit` 11612, `web_cuda_vulkan_jit` 2943 / 3086, `gui_vulkan_jit`
2775) are single runs with a slow GPU lane (cuda 40 ms against its usual
11-13 ms) while another lane held the device.

`web_cuda_vulkan_jit` was checked again after the rebase onto `cc4bd63a809`
(base = that commit, four alternated pairs, absolute steady medians): cuda_vulkan
3,142 / 4,569 / 6,054 us before against 3,714 / 3,857 / 3,398 / 3,316 us after;
cuda 11,142 / 23,186 against 11,821 / 11,823 / 21,398 / 11,452; software
2,922-3,524 against 2,545-2,943. The GPU lanes sit inside their base range;
the earlier over-budget runs were slow-device runs.

On the rebased head (`cc4bd63a809` + this change) the 4K spec passes with
sparse 972 / 1062 / 1105, text 876 / 822 / 909, list 1099 / 985 / 816,
2560x1440 list 677 / 1186 / 1081 (band verdict `false`), and the memo spec
with 2,561 (4,124 ns per glyph). The tables above predate that rebase, which
brought unrelated Draw IR and canvas changes.

Also on the shipped tree: `web_vulkan_glyph_cap_rss_spec`,
`web_software_glyph_scratch_memory_spec`, `engine2d_auto_lane_spec`
(interpreter), `auto_lane_spec` and `engine2d_pixel_checksum_lanes_spec`
(JIT and interpreter) pass. `engine_lcd_text_paint_small_spec` fails 2 of 2
under the interpreter on both trees (not caused here).

## Open

- The web `auto` band: 4K stays out; no page has a clear vulkan win inside
  the band either (todo row 860, "In-band sizes" above).
- Vulkan 4K frame is readback-bound (R5).
- A memo hit is still 4.2-4.9 us per glyph: read, uniform compare, cell copy
  and span draw are four array round trips per glyph.
- `VulkanBackend.read_pixels_region` (region rows only) for the font batches
  that are still rejected.
