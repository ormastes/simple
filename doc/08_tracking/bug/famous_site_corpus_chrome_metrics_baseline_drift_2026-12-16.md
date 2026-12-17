# famous_site_corpus_spec pins chrome `textClientRects` width 91.96875 but committed baseline `site_0_google/chrome_metrics.json` has 104.0625

**Bug ID:** `famous_site_corpus_chrome_metrics_baseline_drift_2026-12-16`
**Status:** open (P3)
**Created:** 2026-12-16
**Updated:** 2026-12-16
**File:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (line 0)
**Reproducible by:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl`
**Shard:** `doc/08_tracking/bug/db/famous_site_corpus_chrome_metrics_baseline_drift_2026-12-16.sdn`

## Description

Split from `simple_web_layout_corpus_perf_2026-05-31`.
Spec constant (`91.96875`) vs `test/09_baselines/famous_site_corpus/site_0_google/chrome_metrics.json` (`104.0625` / `89.8125`) drift; needs a Chrome re-capture decision via the Edge oracle — never re-pin without it.

## Investigation Log

- **2026-12-16 (c1-web-layout):** Reproducer `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (`executed=45`, `passed=43`, `failed=2` on Windows seed interpreter). Not yet triaged against an Edge oracle capture.
