# famous_site_corpus_spec pins chrome `textClientRects` width 91.96875 but committed baseline `site_0_google/chrome_metrics.json` has 104.0625

**Bug ID:** `famous_site_corpus_chrome_metrics_baseline_drift_2026-12-16`
**Status:** closed (P3)
**Created:** 2026-12-16
**Updated:** 2026-12-18
**File:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (line 447)
**Reproducible by:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl`
**Shard:** `doc/08_tracking/bug/db/famous_site_corpus_chrome_metrics_baseline_drift_2026-12-16.sdn`

## Description

Split from `simple_web_layout_corpus_perf_2026-05-31`.
Spec constant (`91.96875`) vs `test/09_baselines/famous_site_corpus/site_0_google/chrome_metrics.json` (`104.0625` / `89.8125`) drift; needs a Chrome re-capture decision via the Edge oracle — never re-pin without it.

## Root Cause & Oracle Verification

1. Across the entire repository (`test/09_baselines/`, `src/`, `tools/`), `91.96875` appeared only in `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl:447` (and its `.md` spec mirrors).
2. Committed `test/09_baselines/famous_site_corpus/site_0_google/chrome_metrics.json` records `textClientRects` widths `[104.0625, 89.8125, 88.03125, 43.578125]` and `canvasTextMetrics[0].width = 104.0625`; `report.production.sdn` records `chrome_first_canvas_width: "104.0625"`; and `analyze_ppm_delta.js` over `chrome.ppm` vs `simple.production.ppm` confirms line-1 ink extends to `x=111` (matching `8 + 104.0625`).
3. Independently verified against both live headless **Google Chrome** and **Microsoft Edge** (`--headless --disable-gpu --dump-dom`) on `site_0_google` (`width:120px;height:40px;font-family:Arial,sans-serif;font-size:16px`, `"Google search deterministic compatibility fixture"`): both browsers returned `{"rects":[104.0625,89.8125,88.03125,43.578125],"canvasWidth":104.0625,"ascent":12,"fontAscent":14}` — an exact match to `chrome_metrics.json`.

## Fix

- Updated `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (and its `doc/06_spec` mirrors) to assert `"width": 104.0625` and `"width": 89.8125`, reconciling the stale spec pin against the verified Chrome/Edge baseline (`CODE_SHA=6ba3b86d53b724e4306835064eb6326e4ce5f489`).

## Verification Evidence

- Headless Google Chrome & Microsoft Edge DOM/Canvas oracle capture: `rects=[104.0625,89.8125,88.03125,43.578125]`, `canvasWidth=104.0625`, `ascent=12`, `fontAscent=14`.
- `simple.exe test test/03_system/gui/wm_compare/famous_site_corpus_spec.spl`: `SPEC FILE VERDICT: ... outcome=OK declared>=45 executed=45 passed=45 failed=0 skipped=0 blocked=0 dropped=0`.

## Investigation Log

- **2026-12-16 (c1-web-layout):** Reproducer `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (`executed=45`, `passed=43`, `failed=2` on Windows seed interpreter). Not yet triaged against an Edge oracle capture.
- **2026-12-18 (rel100-corpus-guard-wiring-20261218):** Verified committed `site_0_google/chrome_metrics.json` (`104.0625` / `89.8125`) against live headless Chrome and Edge (`--headless --dump-dom`), reconciled `famous_site_corpus_spec.spl` + `doc/06_spec` mirrors (`CODE_SHA=6ba3b86d53b724e4306835064eb6326e4ce5f489`), and verified `famous_site_corpus_spec.spl` passes `45/45` (`failed=0`). Closed under Tracking v2 §9.
