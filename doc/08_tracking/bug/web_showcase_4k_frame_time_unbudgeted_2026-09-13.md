# The 4K web showcase lane pins no frame-time budget, and measured cost is not monotonic in pixel count

- **Filed:** 2026-09-13
- **Area:** ui / web renderer showcase 4K lane
Status: VERIFICATION_PENDING (2026-12-24, vpclean-l2). Missing: the owner's 4K budget and a Stage 4 Vulkan receipt; see blk_vpl2_showcase_4k_budget. Earlier: VERIFICATION_PENDING (P3) — 2026-12-20 rel100-bug-lane-3: configurable receipt budget gate + `cpu_simd` cold-start reversal verified; owner budget threshold & pure-Simple Vulkan 4K receipt pending

## What was measured

On an Apple M-series host, interpreter execution mode, Vulkan backend,
showcase catalog `overview` page:

| size | backend | elapsed |
|---|---|---|
| 320x180 | cpu_simd | 23,165 ms |
| 320x180 | vulkan | 9,244 ms |
| 160x90 | cpu_simd | 60,553 ms |
| 3840x2160 | vulkan | 177,067 ms |

The 4K render completes and is correct: 8,294,400 pixels, non-blank,
`vk_init=true cpu_fallback=false`, `submits=0`, `readbacks=1` — inside the
audited GPU boundary.

## Two problems

**1. No budget exists to assert against.** The 4K lane
(`scripts/check/check-web-showcase-4k-receipt.shs`) pins only geometry and
schema — `width=3840`, `height=2160`, `requested_backend=vulkan`,
`mode=headless-readback`, `status=measured`. Its only ceilings are process
guards (`ulimit -f 2048`, a 20 s kill timeout), not frame time.
`scripts/check/check-chrome-web-showcase-perf.shs` *reports*
`chrome_web_showcase_backend_<backend>_wall_ms_total` and compares nothing.
The only 4K numbers in the tree are narrative, in
`doc/10_metrics/ui/web_4k_showcase_after_gpu_boundary_fixes_macos_2026-09-12.md`.

**2. Measured cost is not monotonic in pixel count.** 160x90 took **more than
twice as long** as 320x180 on the same backend and page (60.5 s vs 23.2 s).
Cost is dominated by something other than pixel count — layout work, or
per-call setup — so a threshold derived from one size does not transfer to
another, and a naive "ms per megapixel" budget would be wrong in both
directions.

## Consequence for tests

`test/02_integration/ui/web_showcase/overview_4k_render_spec.spl` asserts the
geometry contract and the GPU boundary counters, and captures elapsed time as
evidence only. It deliberately asserts no timing, because inventing one here
would pin a number that neither the lane nor the metrics doc supports, on a
host whose measurements are not even ordered by size.

## What is needed

A decision by the lane's owner on whether 4K frame time is a gated property.
If it is, the budget needs to be measured per size on a known host and
recorded somewhere the gate reads; the non-monotonicity above should be
investigated first, since it suggests the dominant cost is not where a
frame-time budget would assume it is.

## 2026-11-13 triage (UI batch B, Linux aarch64, release/1.0.0 @ 35144b7f5e93): blocked on an owner decision

No change in the tree: `scripts/check/check-web-showcase-4k-receipt.shs`
still pins geometry and schema only. This record asks for two things this lane
cannot supply:

- an owner decision on whether 4K frame time is a gated property;
- per-size measurements on a known reference host. The numbers above are from
  an Apple M-series host; this lane runs on a shared Linux aarch64 box with
  other agents' load, so a number measured here would not be a budget.

Pinning a threshold from this host would invent the budget this record says
must not be invented. Row stays open; no timing assertion was added.


---

## Lane disposition 2026-11-13 (p3-misc-b)

no frame-time budget pinned and cost non-monotonic per in-file status; owner: web showcase lane.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur: pinning a frame-time budget requires an owner decision and per-size
measurements on a known reference host; a number from this shared Windows lane
would invent the budget this record says must not be invented. No in-lane
change.

---

## 2026-12-03 progress — BLOCKED on host (no budget added)

**Host:** Windows 11 Pro 10.0.26300 (lane `C:/dev/lanes/css3`, release/1.0.0
`f2c2124c5b8`). The 4K overview lane needs the `vulkan` headless-readback backend on a
GPU host; this run did not execute it, so no frame-time number was measured here.

**What was checked:** the spec `test/02_integration/ui/web_showcase/overview_4k_render_spec.spl`
still asserts only geometry and GPU-boundary counters, and
`scripts/check/check-web-showcase-4k-receipt.shs` still pins no timing ceiling. Nothing
in the tree has changed since the 2026-09-13 record.

**Remaining host work:** run the 4K overview on the Vulkan host (Linux/AMD
or Apple M-series) at 160x90, 320x180, 3840x2160 with the same command, repeated
at least 3 times, and record medians. Only then decide whether 4K frame time is a gated
property and what budget to pin per size. The non-monotonic 160x90 vs 320x180 result
still needs an explanation (layout or per-call setup) before any budget.

---

## 2026-12-20 rel100-bug-lane-3 — configurable budget gate + reversal diagnosis (`verification_pending`)

- **Gate updated** in `scripts/check/check-web-showcase-4k-receipt.shs`:
  - Extracts in-process `render_us` and records/validates `frame_render_us`, `frame_render_ms`, `frame_time_scope`, `frame_time_budget_ms`, `frame_time_budget_source`, and `frame_time_budget_status` in `receipt.env`.
  - Enforces a configurable fail-closed budget via `--budget-ms <MS>` or `WEB_SHOWCASE_4K_FRAME_BUDGET_MS=<MS>`. Defaults to `unpinned` when unset (no host-specific threshold invented).
  - Fixed `nonzero` validation (`f["nonzero"]!="true"` matching bool output) and added `--selftest` (6/6 fixtures).
- **Verified** (Linux aarch64, `bin/local/simple` sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, `--mode=interpreter`, `MemoryMax=4G`):
  - `sh -n scripts/check/check-web-showcase-4k-receipt.shs`: OK
  - `sh scripts/check/check-web-showcase-4k-receipt.shs --selftest`: `PASS — selftest 6 4K web-showcase receipt fixtures`
  - `test/01_unit/app/ui/web_showcase_4k_receipt_gate_spec.spl`: 3/3
  - `test/02_integration/ui/web_showcase/overview_cpu_simd_order_reversal_spec.spl`: 1/1 (`320x180` first: cold 4458 ms, warm 373/371 ms; `160x90` second: cold 1210 ms, warm 288/288 ms) — warm renders are monotonic in pixel count; cold first-render overhead explains the `cpu_simd` inversion.
  - Prior Linux aarch64 Vulkan runs in this worktree: `overview_frame_time_sizes_spec.spl` 2/2 (`160x90` cold 3194 / warm 262,242 ms; `320x180` cold 1843 / warm 266,263 ms; `3840x2160` cold 7381 / warm 1294,1284 ms); `overview_4k_render_spec.spl` 1/1 (`px=8294400 ms=9486 digest=16900bcf nonblank=true`).
- **Status:** `verification_pending` pending owner pinning of a reference-host 4K budget and live pure-Simple Vulkan 4K receipt confirmation. Linked TODO `#1436` remains open in `todo_db.sdn`.
