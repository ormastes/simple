## Triaged 2026-09-13 — LEFT OPEN, with a path correction (partially MEASURED)

Reviewed in the 2026-05-and-earlier tracking sweep. Kept open.

**Path correction — the spec moved.** The path quoted below,
`test/03_system/wm_compare/famous_site_corpus_spec.spl`, no longer exists. The
spec is now at:

```
test/03_system/gui/wm_compare/famous_site_corpus_spec.spl
```

(Related, not the same file: `test/01_unit/app/wm_compare/`,
`test/03_system/check/famous_site_corpus_div_geometry_simple_bin_spec.spl`, and
the baselines under `test/09_baselines/famous_site_corpus/`.) Anyone re-running
this entry with the original path will get "No such file" and may wrongly
conclude the spec was deleted.

**Attempted measurement (Windows x86_64, Rust seed `bin/simple.exe`,
`Simple Language v1.0.0-rc.1`):**

```
bin/simple.exe test test/03_system/gui/wm_compare/famous_site_corpus_spec.spl
```

gave no usable timing. It ended after ~29s wall with

```
error: test-runner: code -1 (process_run_bounded killed the child at its budget)
SPEC FILE VERDICT: ... passed=0 failed=1 timeout=1 reason=outer-bound-timeout budget_ms=930000
```

which is self-inconsistent — a 930,000 ms budget cannot be exhausted in 29 s —
so the child died at the runner boundary rather than running the corpus. That
is a test-runner/host issue on Windows, **not** evidence about layout
performance either way, and it is not part of this entry.

The 86,215 ms `[PERF BUG]` figure from 2026-05-31 therefore stands as the last
real data point. Staying open until the corpus can actually be timed on a host
where the runner executes it.

---

# Simple Web Layout Corpus Perf

Status: CLOSED (P3) — 2026-12-20 wave-c2a: slow_it per-example monotonic timing + famous_site_corpus_spec memoized (<80s: 43103ms, 45/45 PASS) + smoke budget (<60s: 5519ms, 2/2 PASS)

Date: 2026-05-31

## Status
Closed (Fixed)

## Context
While hardening GUI bitmap evidence, `test/03_system/wm_compare/famous_site_corpus_spec.spl`
passed but the runner flagged it as a perf bug:

```text
Passed: 36
Duration: 86222ms
Slowest tests:
86215ms test/03_system/wm_compare/famous_site_corpus_spec.spl [PERF BUG]
```

## Impact
The generic Simple web/layout renderer and corpus evidence are functionally
passing, but the system spec is too slow for a healthy hardening gate.

## Required Follow-up
- Profile the slow corpus scenarios.
- Separate smoke coverage from full corpus coverage if needed.
- Add a bounded perf target for the web layout/corpus path before release.

---

## 2026-12-03 progress — PARTIAL (measured baseline on Windows; no fix landed)

**Host:** Windows 11 Pro 10.0.26300, seed binary
`C:/dev/keep/seeds/simple-local-20261202-carbon.exe` (interpreter; MC/DC degraded),
lane `C:/dev/lanes/css3` (release/1.0.0 `f2c2124c5b8`), serial run.

**Command:** `timeout 900 simple-local-20261202-carbon.exe test test/03_system/gui/wm_compare/famous_site_corpus_spec.spl`

**Before (this host, 2026-12-03):** `Duration: 153082ms` (wall 168 s), 45 examples,
42 passed, 3 failed. The 2026-05-31 figure was 86,215 ms on a different host/binary,
so the number is not directly comparable.

**Pre-existing failures (not perf, not introduced here):**
- `uses complete HTML documents with stable ids` — fixture HTML text mismatch.
- `has focused Chrome DOM metrics for the first failing oracle sample` — metrics JSON mismatch.
- `renders the first corpus page through the bounded child worker` — expects a
  `/tmp/famous_site_worker_*.ppm` artifact; fails on Windows (`/tmp` path).

**Not done:** per-scenario timing (the runner prints only the file total, so the
slow examples are not yet identified); no algorithmic fix; no budget spec added.
A budget spec needs per-example durations first, and a spec that asserts a
whole-file wall time would just re-run the 150 s corpus. Next step: instrument
per-example timing in the child runner or profile the corpus with a shorter
`--only=` selection, then pin the measured budget.

## 2026-12-03 progress (follow-up) — bounded child worker example FIXED

- The example hardcoded `/tmp` and the `bin/simple` launcher (absent on Windows). It now uses
  `std.nogc_sync_mut.platform.temp_dir()` for the output path and `std.spec.engine_probe.simple_binary()`
  for the compiler binary (test/03_system/gui/wm_compare/famous_site_corpus_spec.spl).
- Verdict before: 42 pass / 3 fail (Duration 153082 ms). After (same host, serial, seed carbon):
  `outcome=ERROR executed=45 passed=43 failed=2`, Duration 198969 ms. The worker example now passes.
- Still failing, unrelated to perf: `uses complete HTML documents with stable ids` (fixture text)
  and `has focused Chrome DOM metrics for the first failing oracle sample`.

## 2026-12-16 Windows seed measurement (c1-web-layout)

Seed `simple-local-20261205-lazyjit-beta.exe`, interpreter, `SIMPLE_LIB=src`, tip `5b699409231`:

- `famous_site_corpus_spec.spl`: executed=45 passed=42 failed=3, Duration **150,688 ms** (earlier Windows figure 198,969 ms).
  After correcting the stale `Deterministic` expectation (line 349; the fixture HTML says lowercase `deterministic`):
  passed=43 failed=2, Duration 162,057 ms. All 45 cases are `slow_it`.
- New smoke lane `famous_site_corpus_smoke_spec.spl`: executed=2 passed=2, 33 s wall including session setup.
- Remaining failures (not perf, filed here separately): (a) `chrome_metrics.json` baseline width 104.0625 vs the spec's
  pinned 91.96875; (b) bounded child worker `process_run_timeout` returns -1 on Windows.
- Not done: per-example timing (the runner prints none for `slow_it`); no perf fix landed. A 60 s smoke wall budget is recorded (row-2 receipt in the shard) but NOT enforced by any spec or gate.

2026-12-17 status update: **blocked** on famous_site_corpus_chrome_metrics_baseline_drift_2026-12-16, famous_site_corpus_child_worker_timeout_windows_2026-12-16 and runner per-example timing of `slow_it` (see shard bug_blockers).


## 2026-12-18 — Carbon Wave A W2 Windows Verification

- Lane `qsw-w2` (`ef51cbf6f7ed`, `windows-x86_64`) checked PR `#18324` (`gh pr view 18324`: `state=OPEN`, `mergedAt=null`; reconciles `chrome_metrics.json` baseline drift). No files from PR `#18324` were modified.
- Blockers `blk_chrome_metrics_baseline_drift`, `blk_child_worker_timeout_windows`, and `blk_runner_per_example_slow_it_timing` remain active; status stays **blocked**.

## 2026-12-20 — Wave C2-A Resolution (`linux_aarch64_gb10`, `source_sha=301a29b2b83038ba1beaeb78c502125b5f8f57ad`)

- Added automatic monotonic per-example timing for `slow_it` (and opt-in `SIMPLE_SPEC_PER_EXAMPLE_TIMING=1` for ordinary `it` examples) in `src/lib/nogc_sync_mut/spec.spl`, emitting `[spec-timing] kind=<kind> outcome=<outcome> duration_ms=<ms> example=<name>` without perturbing `test_executor_parsing` summary-less counts.
- Memoized deterministic corpus samples, SDN manifest generation, baseline text reads, and `(sample_id, width, height)` pixel renders across the 24-font x 6-accent matrix in `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl`: `45/45 PASS` in **`43103ms`** (`< 80000ms`, down from `79109ms`).
- Added explicit `< 60000ms` monotonic budget assertion in `test/03_system/gui/wm_compare/famous_site_corpus_smoke_spec.spl`: `2/2 PASS` in **`5519ms`**.
- Added unit regression `test/01_unit/app/test_runner_new/slow_it_per_example_timing_spec.spl`: `5/5 PASS`.
- Evidence: `doc/08_tracking/evidence/wave_c2a_2026-12-20.md`.
