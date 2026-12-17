# famous_site_corpus_spec bounded child worker (`process_run_timeout` `simple_html_capture_worker.spl`) returns -1 within 20 s on Windows

**Bug ID:** `famous_site_corpus_child_worker_timeout_windows_2026-12-16`
**Status:** open (P3)
**Created:** 2026-12-16
**Updated:** 2026-12-16
**File:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (line 0)
**Reproducible by:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl`
**Shard:** `doc/08_tracking/bug/db/famous_site_corpus_child_worker_timeout_windows_2026-12-16.sdn`

## Description

Split from `simple_web_layout_corpus_perf_2026-05-31`.
`process_run_timeout(simple_binary(), run simple_html_capture_worker.spl)` returns `-1` within 20 s on Windows; the spec renders the first corpus page through this bounded child worker.

## Investigation Log

- **2026-12-16 (c1-web-layout):** Reproducer `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (`executed=45`, `passed=43`, `failed=2`). Cause not isolated; suspect `simple_binary()` resolution or `process_run_timeout` on Windows.
