# GPU offload: replan for Fable review (2026-12-01)

**Status: written by Opus, REVIEWED by Fable 2026-12-01** (verdict at the end;
it supersedes the order below).

Origin: owner goal for agy session 530eb419 — "simple gui, simple web, simple 2d
gpu offloading impl. 1. vulkan backend. 2. cuda/vulkan backend. never lower
quality. perf faster. possible lower memory on app. startup minimum diff. test
with chrome/simple web compare app ... event handling and animation. research
with carbon. prepare metal offload rendering. first offload 2d, then web, then
gui. ... modern sspec test to check perf, and feature working with simple ide."

## Landed on release/1.0.0 (2026-11-30 .. 12-01)

| PR | What |
|----|------|
| #12978 | (agy) W1 2D offload: vulkan / cuda / cuda_vulkan Engine2D |
| #13099, #13101 | W2 web offload; compare gate requires device provenance; oracle = engine2d software |
| #13105, #13128 | GUI content frames on Vulkan; hosted compositor follows SIMPLE_GUI_BACKEND |
| #13114, #13123, #13132 | CUDA web on device; v14 .ui.sdn on every lane; CUDA LCD text kernel |
| #13131 | seed: package `export f` binding fixed -> CUDA code runs under the JIT |
| #13136 | cuda_vulkan proven under the JIT; compare app fully JIT |
| #13140 | one retained Engine2D per GPU GUI window (36 -> 2 ms/frame, +3.2 GB -> +27 MB / 50 frames); perf SSpecs + ratchets |
| #13149, #13162 | Chrome event/animation goldens per lane (Electron, dpr4, near12 ratchet) + review fixes |
| #13176 | CUDA GUI content parity fixed (glass composited on CPU for cuda lanes); gui cuda budget rows |
| #13180 | sfnt parse leak workaround (27.6 -> ~20 MB/frame software GUI) |
| #13191 | one retained CPU engine per GUI window, SimpleOS compositor + desktop shell (23 -> 1.1 MB/frame JIT) |
| #13199 | Simple IDE on vulkan / cuda / cuda_vulkan: 0 px, ide_*_permille ratchets; `simple ide --gui-frame-once` follows SIMPLE_GUI_BACKEND (and `--backend`) |
| #13160 | seed: interpreter serves every handle-bound rt_vulkan_* from one device -> cuda_vulkan under `simple test` |

Other sessions landed Metal offload for 2D / web layout+text / GUI
(`01250e047ff`, `2c5c7752f7b`, `4a84f8be93e`, "Carbon" lanes) and a #13149
spec hardening (`ce5ad9e4eca`).

## The honest perf picture

Interpreter (`simple test`): GPU lanes beat software by 14.5-71x in the
initial 2026-11-30 2D measurements (`engine2d_vulkan` 69 permille ..
`engine2d_cuda_vulkan` 14 permille; 17.9-90.9x under the 2026-12-01
corrected harness). That is not a product claim — software is
interpreted there.

JIT (the product path): on the small 320x200 web JIT lane (`test/05_perf/gui/gpu_offload_perf_budgets.sdn:59-61`), `web_vulkan` (median `978` permille) and `web_cuda_vulkan` (median `899` permille) marginally beat software (`1000`), while `web_cuda` (median `1860` permille) and the 2D 256x256 JIT lanes (`engine2d_vulkan` `1470`, `engine2d_cuda` `3084`, `engine2d_cuda_vulkan` `1223`) lose; on the web compare pages (`~320-800 px`), software wins every lane (`38-49 ms` vs vulkan `64-374`, cuda `69-618`, cuda_vulkan `51-658`). GUI windows beat software on every GPU lane after `#13176` (`gui_vulkan` `278` = `3.60x`, `gui_cuda_vulkan` `266` = `3.76x`, `gui_cuda` `379` = `2.64x`). **2D JIT crossover measured 2026-12-01** (`doc/10_metrics/ui/gpu_offload/jit_size_sweep_2026-12-01.md`):
Vulkan wins 2.7-4x from 512x512 to 720p, ties at 1080p, loses 5.5x at 4K;
above 1080p every lane is bound by the host-mirror copy of the readback
(`vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`), not the GPU.

**Corrected 2026-12-01 (item 3 below):** the 2D and GUI permille figures in the
paragraph above compared unequal work (software without the readback checksum
in 2D; a one-shot software engine in GUI) and its budget-file line numbers are
stale. With equal work: 2D 256x256 JIT vulkan 318, cuda_vulkan 228, cuda 1047
permille; GUI form JIT vulkan 971, cuda 1391, cuda_vulkan 1441 permille.

## Proposed order (Fable to confirm)

1. **JIT size sweep** — DONE 2D 2026-12-01 (metrics doc above); web page sweep DONE 2026-12-01 (`doc/10_metrics/ui/gpu_offload/web_jit_size_sweep_2026-12-01.md`).
   320x200, 1280x720, 1920x1080, 3840x2160; 2D scene + a web page; software
   vs vulkan / cuda / cuda_vulkan; steady median+p95, first frame, RSS,
   0 px. Phase split: record/submit, device time, readback, host copy. Find the
   crossover or prove there is none. Doc under `doc/10_metrics/`.
2. **Cut per-frame GPU overhead** driven by (1): suspected per-op submit +
   fence wait, full-frame readback where a dirty rect would do, per-frame
   pipeline/descriptor setup. Each fix: red perf spec first, 0 px kept,
   before/after with binary identity.
3. **Seed redeploy** — owner approved 2026-12-01 but NOT done: `.claude/rules/bootstrap.md` forbids pointing `bin/simple` at a hand-built cargo seed; needs a sanctioned bootstrap with GPU features. Original item: with `--features vulkan,cuda` (owner decision: replaces
   the shared `bin/simple`). Until then plain `bin/simple test` cannot run any
   of the GPU specs.
4. **CUDA GUI parity bug** — DONE #13176 (`0` px diff on GUI cuda/cuda_vulkan lanes in `test/05_perf/gui/gpu_offload_perf_budgets.sdn:53-55`). Original item: (7764 of 12768 px wrong with a clean device label,
   `doc/08_tracking/bug/cuda_gui_content_parity_7764px_2026-11-30.md`). A
   wrong-pixel frame labelled device_readback is a correctness hole; above perf.
5. **Software GUI window leak** — reduced to ~1.1 MB/frame (#13180, #13191, owner chose CPU engine reuse); rest is the seed JIT S2 reclamation gap, bug open P2. Original item: (~26 MB/frame,
   `gui_content_software_window_rss_growth_26mb_per_frame_2026-11-30.md`) —
   the "lower memory" item.
6. **In-guest SimpleOS GUI offload** — owner 2026-12-01: deferred to Fable. Original item: — needs a host-GPU protocol design; the
   guest refuses GPU backends today. Board-runnable rule applies.
7. **IDE** — DONE #13199 (owner chose: IDE renders on GPU; JIT vulkan 472, cuda_vulkan 891, cuda 1957 permille). Original item: decide whether "feature working with simple ide" means an IDE
   run-test action or rendering the IDE itself on the GPU path (then: one
   spec, 0 px vs software, a budget row). VS Code can already run the perf specs.
8. **Seed JIT nested enum pattern miss** — remove the `# ponytail:` workaround
   in `browser_session_runtime.spl` once fixed
   (`seed_jit_nested_enum_pattern_miss_2026-12-01.md`).

## Known flake / host facts

- CUDA context creation fails intermittently on the shared GB10 inside specs
  (measured 1 of 2 runs on both old and new seed). Specs report `not
  exercised (<reason>)`, never pass. Alternate seeds in one window before
  calling a regression.
- One Vulkan first frame differed by 96 px under 96% foreign GPU load; not
  reproduced (`vulkan_first_frame_96px_parity_flake_2026-12-01.md`).
- Root filesystem ran out of space twice on 2026-12-01 (3.7 TB, mostly other
  sessions); a full worktree is ~3.4 GB.

## Process notes

- #13099 was admin-merged before its required check finished; the check then
  failed (stale private-import rows, fixed by #13101). Every later PR waited.
- #13149 landed without an independent review; the post-merge Opus review
  found real vacuous-pass holes, fixed in #13162.
- Reviews after Opus credits ran out (2026-12-01) were done by Sonnet (#13160).

## Fable verdict (2026-12-01)

Basis: this doc and the 2D size sweep; no code read, nothing re-measured.

**Order**

1. **Kill the Vulkan readback host-mirror copy** (new, first) — 28–278 ms of a
   ~300 ms 4K frame; draw is <1 ms.
2. **Seed redeploy via sanctioned bootstrap, nested-enum fix (old 8) batched in**
   (up) — until then plain `bin/simple test` runs no GPU spec; every ratchet is
   unenforced.
3. **Web page sweep** — DONE 2026-12-01
   (`doc/10_metrics/ui/gpu_offload/web_jit_size_sweep_2026-12-01.md`, seed
   `966cc231b23a79b8`, JIT, 0 px and `device_readback` on every counted frame).
   The crossover depends on the page: on a text-heavy page `vulkan` and
   `cuda_vulkan` win from 1280x720 up (0.53-0.73x software) and tie at
   320x200; on a sparse page `cuda_vulkan` wins from 1280x720 up (0.5-0.95x)
   and plain `vulkan` never wins (0.95-1.2x). `cuda` loses or ties everywhere.
   At 3840x2160 software is not steady state (+300-500 MB RSS per frame,
   64-2160 ms frames), `vulkan` is steady but slow (100-104 ms on the sparse
   page), and the text-heavy page is killed at 12 GB on `vulkan` /
   `cuda_vulkan`
   (`doc/08_tracking/bug/web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`).
   (One pre-fix point, JIT 320x200, 24-row list page, 0 px all lanes:
   software 3.9 ms, vulkan 1040, cuda 3169, cuda_vulkan 1315 permille. That
   probe page was not kept; a 24-row list now gives vulkan 690-1210, cuda
   2140-2210, cuda_vulkan 770-920 permille.)
   **Ratchet harness corrected in the same change:** the 2D spec timed
   software without the readback checksum and the GUI spec timed software on
   a one-shot engine. With every lane doing the product's work, JIT 2D
   256x256 is vulkan 318, cuda_vulkan 228, cuda 1047 permille (was 1470 / 1223
   / 3084), and the JIT GUI form is vulkan 971, cuda 1391, cuda_vulkan 1441
   permille (was 278 / 379 / 266). **The "GUI windows beat software 2.6-3.8x"
   claim above was the one-shot software engine; against the retained CPU
   engine the compositor uses since #13191 no GPU lane clearly wins on that
   152x84 form.** Interpreter rows did not move.
4. **Cut small-page per-frame overhead** — part done
   (`doc/10_metrics/ui/gpu_offload/web_small_page_font_evidence_cut_2026-12-01.md`):
   sub-item 2 is cut for the web entries that return only pixels or a
   readback (`vulkan` sparse page 18-31 -> 11-13 ms at 720p, 30-33 -> 13-16 ms
   at 1080p; evidence-returning entries keep the same values in one pass);
   sub-item 1 is located but not cut (a parked glyph atlas restore of
   0.6-1.7 ms on every face switch,
   `doc/08_tracking/bug/font_atlas_restore_copies_atlas_per_face_switch_2026-12-01.md`).
   Sub-items 3 and 4 are not started. Measured
   on the 320x200 page (phase split in the sweep doc), in this order:
   1. Text command execution, host work on every lane
      (`_engine2d_draw_ir_render_text_into_state` -> `select_font_identity` +
      `draw_text_with_advances`): 3.1-5.3 ms of a 7-9 ms frame on software,
      vulkan and cuda_vulkan; 21-24 ms on cuda. **The biggest small-page
      cost.** The device does not reduce it until a page has tens of runs.
   2. Vulkan font evidence pass on every readback
      (`vulkan_font_promote_flushed_batch`: checksum + non-blank count over
      the whole frame in Simple): 0.56 ms at 320x200, 8.0 ms at 1280x720
      (38% of the sparse-page frame). It is the whole gap between `vulkan`
      and `cuda_vulkan` (also 4K: 102 vs 27-30 ms). Cheapest in code, but
      the two values feed the font evidence fields (`font_device_checksum`,
      `font_readback_nonblank_pixels` and their `vector_` forms), which 10
      files reference today (3 in `src/lib`, 1 in `src/app`, 6 specs); settle
      what they must carry first.
   3. Per-command executor overhead: 22-37 us per non-text command on every
      lane (1.7 ms per 45 commands).
   4. Software readback checksum in Simple: 1.2 ms at 320x200, 28 ms at
      1280x720 on a filled page. Cutting it makes software faster, so it
      moves every ratio up.
   GPU submit + fence + download are 0.5-1.0 ms (about 10%): not the target.
   Each fix: red perf spec first, 0 px kept, before/after with binary identity.
5. **Add: on-device present path that skips readback** — readback is the whole
   frame cost from 1080p up.
   (Design + verdict 2026-12-01, `ondevice_present_path_2026-12-01.md`: the
   swapchain present and the device layer composite exist and are proven at
   0 px, 1080p 16 ms -> 0.5 ms, 4K 230-590 ms -> 1.2 ms; the GUI content
   window -> compositor hop is not wired in 1.0.0.)
6. **CUDA 2D: cut tuning** — DONE #13233 (`doc/10_metrics/ui/gpu_offload/cuda_2d_frame_split_2026-12-01.md`): launch + sync + copies are 1-2% of the frame, the host checksum and array build are 98%; no product change. `cuda` is a correctness lane (0 px, existing budget rows kept as ratchets); `cuda_vulkan` is the perf lane.
7. **Software GUI leak remainder: move out** — it is seed JIT S2, a compiler bug.
8. **Add last: default lane never slower than software** — DONE 2026-12-01
   (`doc/10_metrics/ui/gpu_offload/auto_lane_before_after_2026-12-01.md`).
   An unpinned request (unset or `auto`) now follows one rule,
   `engine2d_auto_lane` in `src/lib/gc_async_mut/gpu/engine2d/auto_lane.spl`:
   `vulkan` for a 2D target from 512x512 to 1920x1080 and for a web page from
   1280x720 to 1920x1080; `software` for everything else, GUI windows and the
   IDE frame included. The CPU pick probes no GPU. A Vulkan refusal returns
   the software engine with the reason in the receipt and is not retried in
   that process. An explicit backend (`SIMPLE_GUI_BACKEND`, `--backend`,
   `SIMPLE_2D_BACKEND`, any named create) is never changed.
   Before this, `Engine2D.create()` and the web `auto` resolver walked the
   probe order and picked `cuda` on this host at every size: 1.3x software on
   a 320x200 2D frame, 3x on a 320x200 page, after a 300 ms create.
   Not picked, on purpose: `cuda` (loses or ties everywhere); `cuda_vulkan`
   (context creation fails intermittently on the GB10, 3840x2160 is bimodal);
   any GPU lane above 1920x1080 (kept-frame 4K loses two runs of three, no
   steady 4K web run); any GPU lane for GUI (the one measured form ties).
   Follow-ups, not done:
   - **One-shot entries should pin `software` at the call site.** Device
     start costs 300-340 ms once per process, so a process that draws one
     frame is slower than software end to end (one 1280x720 page: 370-392 ms
     against 31-33 ms; repaid after about 9 2D frames at 1920x1080, 17 at
     1280x720). The rule cannot know the frame count; the CLI entries that
     render once and exit (`web_render_pixel_backend.spl` callers,
     `simple ide --gui-frame-once` already is software) can.
   - **Platforms other than hosted Linux keep the old probe order**, which
     still lists `cuda` before `vulkan`. Nothing was measured there.

**Next now:** fill retained `host_buf` in place, drop the fresh `pixels` + PLACE
bind in `VulkanBackend.read_pixels_with_source`. Acceptance (red perf spec
first): JIT Vulkan 3840x2160 ≤ software and 1920x1080 < software; 0 px,
`device_readback`; RSS flat over 50 frames; 3 runs alternated order, binary sha
recorded; re-run `cuda_vulkan` 4K. (In progress 2026-12-01, Fable lane
`work/vulkan-readback-inplace-20261201`; must not let a held frame's pixels
alias the mirror.)

**In-guest SimpleOS offload: cut from 1.0.0.** Needs a host-GPU protocol that
does not exist; QEMU-only would break the board-runnable rule; no measured guest
win. Keep the guest's explicit GPU-backend refusal and its retained CPU engine
(#13191) under test. Deferred post-1.0.0, blocked on the protocol design.


## Fable verdict (2026-12-03)

Replaces the order above where they differ. Read-only review at
`d368380e638`; nothing re-measured (every number is a seed-JIT figure quoted
from a committed doc). Full replan text lives outside the repo; this is the
summary.

State against the owner goal: 2D, web, GUI (explicit pin), Chrome compare,
perf sspec and ratchets, IDE (small size), Metal prep, never-slower default
lane, fonts (#13303, #13361), pixel-buffer trait and the extern-collision lint
are DONE. Frame memory is mostly done (kept-frame callers open). CUDA context
creation is MITIGATED (#13309, #13404; cause outside the repo). Web at 4K and
the GUI default lane stay open.

Order of what remains:

- R1 tracking sync (this change): close 513 (#13303). 511, 512 and 514 close
  only on R2 evidence. File the rows that had none (796, 797, 798).
- R2 re-baseline on the deployed seed: the one measuring lane (511/512/514).
- R3 row 611: finish JIT release (feeds the memory goal).
- R4 small fixes: 526 (spec setup) and 516 (probe order), this change.
- R5 kept-frame 4K: product callers release or reuse the frame.
- R6 web at 4K and small-page host cost. R7 GUI on the GPU at 4K (after D1).
  R8 on-device present without readback. R9 self-hosted deploy (row 520), once,
  after R3.

Owner decisions and defaults:

- D1 GUI `auto` at 4K: keep software; `SIMPLE_GUI_BACKEND=vulkan` stays opt-in.
  Flip (vulkan only, 3840x2160 or larger, never `cuda`) when R2 shows steady
  vulkan <= 0.5x software on two forms and the IDE frame, and first-frame diff
  is under 300 ms.
- D2 row 515: close with the recorded evidence; no code change.
- D3 row 516: apply, vulkan before cuda off Linux (done in R4).
- D4 row 520: one run after R3. D5 web `auto` at 4K: software until R6.
- D6 `cuda` tuning: stop; it is a correctness lane. D7 in-guest GPU (517): cut.

## Progress 2026-12-06: R10 bootstrap triaged — deploy blocked by a new P1

The R10 self-hosted bootstrap (todo 879, the last open item gating the
self-hosted GPU-toolchain deploy) ran unattended from 2026-12-05. Stage 1+2
built and admitted (candidate `b8004a63c5b2`, pin `a58f16192e14` = release
`d9c2d48b1fb` + #14367), but the Stage 2 compiler-test matrix row
`compiler_cli_build` FAILED deterministically: the file-worker pool owner
exits 1 with no error text after its first 64-module HIR shard (978 modules
BLOCKED as cascade), reproduced across two ~12 h attempts. All other rows
(compiler_version, test_runner_build) passed; per-module diagnostic re-runs
pass, so this is a compiler/pool defect, not module sources or memory.
No deploy happened. Todo 879 is closed via its triage path; the blocker is
filed as `stage2_cli_build_file_worker_silent_exit_2026-12-06` (P1). The R10
worktree `/home/yoon/dev/simple-r10-boot` and `build/r10-out-2` evidence are
preserved for the fix lane; rerun the R10 driver after the fix lands.
