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
| #13199 | Simple IDE on vulkan / cuda / cuda_vulkan: 0 px, ide_*_permille ratchets; `simple ide` follows SIMPLE_GUI_BACKEND |
| #13160 | seed: interpreter serves every handle-bound rt_vulkan_* from one device -> cuda_vulkan under `simple test` |

Other sessions landed Metal offload for 2D / web layout+text / GUI
(`01250e047ff`, `2c5c7752f7b`, `4a84f8be93e`, "Carbon" lanes) and a #13149
spec hardening (`ce5ad9e4eca`).

## The honest perf picture

Interpreter (`simple test`): GPU lanes beat software by 20-70x in 2D
(cuda_vulkan 14 permille). That is not a product claim — software is
interpreted there.

JIT (the product path): on the small 320x200 web JIT lane (`test/05_perf/gui/gpu_offload_perf_budgets.sdn:59-61`), `web_vulkan` (median `978` permille) and `web_cuda_vulkan` (median `899` permille) marginally beat software (`1000`), while `web_cuda` (median `1860` permille) and the 2D 256x256 JIT lanes (`engine2d_vulkan` `1470`, `engine2d_cuda` `3084`, `engine2d_cuda_vulkan` `1223`) lose; on the web compare pages (`~320-800 px`), software wins every lane (`38-49 ms` vs vulkan `64-374`, cuda `69-618`, cuda_vulkan `51-658`). GUI windows beat software on every GPU lane after `#13176` (`gui_vulkan` `278` = `3.60x`, `gui_cuda_vulkan` `266` = `3.76x`, `gui_cuda` `379` = `2.64x`). **2D JIT crossover measured 2026-12-01** (`doc/10_metrics/ui/gpu_offload/jit_size_sweep_2026-12-01.md`):
Vulkan wins 2.7-4x from 512x512 to 720p, ties at 1080p, loses 5.5x at 4K;
above 1080p every lane is bound by the host-mirror copy of the readback
(`vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`), not the GPU.

## Proposed order (Fable to confirm)

1. **JIT size sweep** — DONE 2D 2026-12-01 (metrics doc above); web page sweep still open.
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
3. **Web page sweep** (after 1) — before 1 it re-measures the same copy.
   (One pre-fix point, JIT 320x200, 24-row list page, 0 px all lanes:
   software 3.9 ms, vulkan 1040, cuda 3169, cuda_vulkan 1315 permille.)
4. **Cut small-page per-frame overhead** (keep, driven by 3).
5. **Add: on-device present path that skips readback** — readback is the whole
   frame cost from 1080p up.
   (Design + verdict 2026-12-01, `ondevice_present_path_2026-12-01.md`: the
   swapchain present and the device layer composite exist and are proven at
   0 px, 1080p 16 ms -> 0.5 ms, 4K 230-590 ms -> 1.2 ms; the GUI content
   window -> compositor hop is not wired in 1.0.0.)
6. **CUDA 2D: cut tuning** — DONE 2026-12-01 (`doc/10_metrics/ui/gpu_offload/cuda_2d_frame_split_2026-12-01.md`): launch + sync + copies are 1-2% of the frame, the host checksum and array build are 98%; no product change. `cuda` is a correctness lane (0 px, existing budget rows kept as ratchets); `cuda_vulkan` is the perf lane.
7. **Software GUI leak remainder: move out** — it is seed JIT S2, a compiler bug.
8. **Add last: default lane never slower than software** — size-based pick after 1–5.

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

