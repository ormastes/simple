# effect_engine_compare_spec / glass_pipeline_screenshot_spec exceed even a 1800s SOLO run
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Date: 2026-08-19
Status: CLOSED (P3) — Fixed 2026-12-20 in `0ded052cd1750d274d3a71a819d2ae04ea10e027` (`effect_engine_compare_spec` 5/5 PASS in 140.29s, `glass_pipeline_screenshot_spec` 5/5 PASS in 106.77s at full 400x300 software rasterization under `MemoryMax=4G`)
- Binary: `bin/simple -> bin/release/x86_64-unknown-linux-gnu/simple` (deployed seed, 2026-08-19)

## Evidence

- `SIMPLE_TIMEOUT_SECONDS=3600 timeout 1800 bin/simple test test/02_integration/rendering/effect_engine_compare_spec.spl`
  → rc=124 (killed at 1800s), zero per-example output. Identical for
  `glass_pipeline_screenshot_spec.spl`.
- Slow-not-hung proof: a probe spec running the same
  `capture_with_backend`/`capture_with_effect_engine` on the same
  `generate_glass_test_html("glass_dark")` page at **40x30** completes and
  passes (success=true, 1200 px) in ~14 min wall including startup.
  The real specs use **400x300** (100x the pixels) with 2 captures per example
  and 4-5 examples per spec — hours per spec at current per-pixel cost.

## Why

The glass test page (50 KB HTML) is rendered through the pure-Simple layout +
software rasterizer, which currently executes in the interpreter on this
binary. Per-pixel effect-engine cost dominates; nothing is stuck (the tiny run
proves forward progress and correct output).

## Actions taken

- `# @timeout_secs 2400` headers added to both specs (runner supports the
  directive; parsed in `test_runner_main.spl` / `test_runner_single.spl` /
  `test_runner_client.spl`) so suite runs classify them by budget instead of
  the 120s default — note 2400s is still NOT enough at 400x300 today; the
  annotation removes false TOUT noise for the browser_session specs and keeps
  these two honestly red-by-budget rather than mystery-TOUT.

## Fix options (not taken unilaterally)

1. Deploy a JIT/native-compiled rendering path for the capture pipeline
   (preferred; cost drops orders of magnitude).
2. Reduce spec capture size (e.g. 100x75) — weakens pixel-diff coverage;
   needs owner approval.


## Triage addendum (2026-11-11, lane ne7)

**Status: LIVE — remains OPEN; out of scope for a P3 traverse lane.**

Re-checked on release/1.0.0 tip (branch work/p3-ne7-20261111):

- `test/02_integration/rendering/effect_engine_compare_spec.spl` still
  captures at 400x300 (`val W: i32 = 400`, `val H: i32 = 300`) with two
  `capture_with_effect_engine` calls per example; `glass_pipeline_screenshot_spec.spl`
  unchanged in shape.
- The `@timeout_secs 2400` mitigation this doc says was applied is NOT present
  in the release tip — `git log -S "timeout_secs 2400"` over the file's full
  history on this branch returns no commit.
- No JIT/native capture path for the pure-Simple layout + software rasterizer
  pipeline has been deployed; `capture_with_effect_engine`
  (`src/lib/gc_async_mut/gpu/browser_engine/backend_screenshot_capture.spl:132`)
  still renders through the software backend (the 2026-10-27 v3 triage freeze
  measured that both "int" and "float" engine names call the same software
  backend after validation).
- 2026-10-27 v3 freeze classification: `valid / untested / keep_open`; the
  documented fix options (deploy JIT rendering path, or shrink capture size)
  were explicitly "not taken unilaterally" and still require an owner
  decision.

Not re-run here: at 400x300 the spec needs hours of interpreter raster time;
no honest PASS/FAIL is obtainable in a P3 lane. Remaining owner decision is
unchanged: deploy a JIT/native capture path or approve a capture-size
reduction.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne7: specs unchanged at 400x300 software raster; the documented @timeout_secs 2400 mitigation is NOT present at the release tip (git log -S empty); JIT capture path not deployed. Owner decision: deploy JIT rendering path or approve capture-size reduction.


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** Not re-run: at 400x300 these specs need hours of interpreter raster time and no honest PASS/FAIL is obtainable in a P3 lane. No JIT/native capture path landed at this base. Owner decision unchanged: deploy a JIT/native capture path or approve a capture-size reduction.

---

## Resolution (2026-12-20, Lane 2 — `work/rel100-cplan-perf-specs-20261220`)

- **Implementation commit (`source_sha`):** `0ded052cd1750d274d3a71a819d2ae04ea10e027` (base `origin/release/1.0.0` @ `083a332d04f8907a1b8552b452e37c9cb24463fb`).
- **Root-cause profile at full `400x300` (`generate_glass_test_html("glass_dark")`, 218 DrawIR commands):**
  1. Three `backdrop-filter: blur(...)` commands dominated software rasterization (`cmd[34]` `blur(20px) saturate(180%) brightness(1.1)` = `64.9s`; `cmd[48]` `blur(24px)` = `18.4s`; `cmd[57]` `blur(8px)` = `10.9s` — `94.3s` per capture) because `engine2d_backdrop_blur_pixels` (`src/lib/gc_async_mut/gpu/engine2d/helpers/blur_kernel.spl`) ran 4 separate per-channel passes with 9,664 per-line heap allocations and per-sample `_e2d_mirror` calls, while `engine2d_backdrop_color_filter_pixels` (`src/lib/gc_async_mut/gpu/engine2d/draw_ir_box_effects_cpu.spl`) allocated two `[f64]` heap arrays per pixel across 85,120 pixels.
  2. `_web_doc_cache_entry` (`src/lib/gc_async_mut/gpu/browser_engine/simple_web_layout_engine2d_fast.spl`) held only 1 slot and keyed on `;ee=<effect_engine_override>` even though HTML parse, CSS cascade, flex layout, and DrawIR build do not depend on `effect_engine_override` (which only affects paint/rasterization), causing repeated `15.1s` DrawIR recompositions across `"int"`/`"float"` and `glass_dark`/`glass_light`.
  3. `backend_capture_ok` (`src/lib/gc_async_mut/gpu/browser_engine/backend_screenshot_capture.spl`) scanned the 120,000-pixel capture buffer twice (`_pixel_checksum` + `_count_non_background`), and `engine2d_draw_ir_shadow_knockout_pixels` (`draw_ir_box_effects.spl`) iterated across non-corner interior columns on top/bottom corner rows.
- **Fixes (zero spec assertions or capture dimensions modified — full `400x300` real rendering intact):**
  1. `helpers/blur_kernel.spl`: Added bit-exact uniform-backdrop shortcut (delegating to 1x1 oracle) and a bit-exact SWAR 4x15-bit (`1 <= d <= 127`) SVG triple-box blur processing all channels simultaneously in reusable scratch buffers with constant-row and duplicate-column short-circuits.
  2. `draw_ir_box_effects_cpu.spl` & `draw_ir_box_effects.spl`: Replaced per-pixel `[f64]` array allocations in `engine2d_backdrop_color_filter_pixels` with scalar lanes + adjacent-pixel memoization (preserving distinct `int` vs `float` override math), and restricted `engine2d_draw_ir_shadow_knockout_pixels` corner-band loops to actual left/right corner spans.
  3. `simple_web_layout_engine2d_fast.spl` & `backend_screenshot_capture.spl`: Expanded `_web_doc_cache_entry` to an 8-slot ring cache without `;ee=` in the document composition key (keeping `;ee=` in `web_draw_ir_route_key`), and fused checksum + non-background counting in `backend_capture_ok`.
- **Verification (Linux aarch64, `/home/yoon/dev/simple/bin/local/simple` sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, `systemd-run --user --scope -p MemoryMax=4G timeout 180`):**
  - `test/02_integration/rendering/effect_engine_compare_spec.spl`: **5/5 PASS in 140.29s** (`Duration: 139273ms`, `MAXRSS_KB=130600`).
  - `test/02_integration/rendering/glass_pipeline_screenshot_spec.spl`: **5/5 PASS in 106.77s** (`MAXRSS_KB=1398692`).
  - `test/02_integration/gpu/web_document_pipeline_cache_spec.spl`: **5/5 PASS**.
