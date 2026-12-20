# U4.4/U4.5 layout+paint-primitive line coverage gap: real measurements now exist, targets still far unmet

- **Date:** 2026-08-07
- **Severity:** medium (planning/tracking, not a product defect) — U4.4/U4.5 of
  `doc/03_plan/ui/testing/wm_gui_web_system_test_coverage_plan_2026-08-07.md`
Status: OPEN (P3) — 2026-12-20 rel100-bug-lane-3: bounded closure slice added (27/27 passing, sabotage-verified); coverage NOT re-measured

## What changed this session

The prior gate on these units (`simple_web_html_layout_renderer_coverage_spec.spl`
hitting the test runner's 120s hard per-file timeout, see
`doc/09_report/ui/testing/wm_gui_web_coverage_baseline_2026-08-07.md` §"U4.4 /
U4.5 closure") is now resolved: commit
`423c0c46b834f4caec6a7fd7a479806515b7b6f0` fixed the daemon lane's
`slow_it`-timeout floor, and marking one heavy `it` block in the spec as
`slow_it` verifiably raises the ceiling to 600s (measured wall time ~3m45s,
well inside it). Real, artifact-backed line-coverage numbers now exist for
all four target files for the first time. See the report's "U4.4 / U4.5 —
timeout unblocked" section (session 2, appended 2026-08-07) for full detail
and evidence.

## The gap that remains

| File | Measured | Target | Gap |
|---|---|---|---|
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout.spl` | 40% (658/1634 measured lines) | >=90% | 50 points |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl` | 54% (1123/2075 measured lines) | >=90% | 36 points |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_layout.spl` | 42% (610/1432 measured lines) | >=85% | 43 points |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives.spl` | 35% (319/907 measured lines) | >=85% | 50 points |

One closure example was landed this session
(`"enters fb_outline_clip via a box with a CSS outline set"` in
`simple_web_html_layout_renderer_coverage_spec.spl`, sabotage-verified, moved
`paint_primitives.spl` 34%->35%) as a proof that the now-unblocked methodology
works. Closing the remaining ~40-50 points per file across ~7,000 combined
measured lines is out of scope for a single session; treat as several further
closure units at the same granularity as U4.1-U4.3/U4.6.

## Unblock condition

None remaining for *measurement* — the timeout is fixed and verified. What
remains is ordinary coverage-closure authoring work: per the plan's Wave 4
method (§ "Method for every unit, executable verbatim"), diff the
`SIMPLE_COVERAGE_OUTPUT` artifact's hit-lines against each file's function
regions, enumerate uncovered function clusters, and write targeted
`<module>_coverage_closure_spec.spl` examples with real oracle assertions
(pixel-content or return/state values, never assertion-free calls), one
sabotage-verified example per closure unit.

## Notes for the next pass

- `fb_border` / `fb_border_sides` in `simple_web_html_layout_renderer_paint_primitives.spl`
  are confirmed **dead code** (zero callers anywhere under
  `src/lib/gc_async_mut/gpu/browser_engine/`, verified by grep) — do not spend
  closure effort trying to reach them; if truly dead, deleting them (separate,
  out-of-scope change) would also raise the file's coverage percentage
  honestly by shrinking the denominator.
- Many large uncovered regions are gated behind rendering modes not exercised
  by the current spec's fixtures (e.g. `fb_text_underline` requires the
  `widget_mode` chrome-text branch in `_paint_layout.spl`, not plain paragraph
  text — a probe with `<p style="text-decoration:underline">` does NOT reach
  it; confirmed via `bin/simple run` probe, distinct-color count stayed at 2
  with no underline color present). Map these mode gates before guessing
  fixtures.
- Coverage collector's instrumentable-line denominator is smaller than raw
  `wc -l` per file (e.g. `_layout.spl`: 2613 raw vs 1634 measured) — always
  quote the measured denominator from the `coverage:` banner / artifact, not
  `wc -l`.

## Triage 2026-09-13 (BUGFIX-10 fanout)

This is a coverage-closure tracking unit, not a discrete defect: the record
itself states closing the ~40-50 point gap per file is "out of scope for a
single session" and describes an ongoing multi-unit authoring effort
(U4.4/U4.5 of the wm_gui_web plan). No single fix applies here within a
45-minute bugfix-lane budget. Left OPEN, unchanged.
## Triage 2026-09-13

Explicitly recorded as "planning/tracking, not a product defect" --
a coverage-target tracking row (layout/paint-primitive line coverage
gap), not a bug to fix. Leaving OPEN as a tracking item.


## 2026-12-03 progress (PARTIAL, no closure this pass)

- Re-checked the dead-code note. `fb_border` and `fb_border_sides` no longer
  appear anywhere under `src/lib/gc_async_mut/gpu/browser_engine/` (word-match
  grep returns nothing), so that item is already resolved and nothing is left
  to delete.
- No coverage closure was authored in this pass. Each file still needs
  function-cluster closure specs with sabotage-verified oracles, and the
  measured gap (about 35 to 50 points per file across roughly 7,000 lines) is
  multi-session work. Existing closure specs are under
  `test/01_unit/lib/gc_async_mut/gpu/browser_engine/`
  (`*_coverage_closure_spec.spl`).
- Remaining: closure units U4.4 and U4.5 per the plan's Wave 4 method, with
  fresh `SIMPLE_COVERAGE_OUTPUT` measurements before and after each unit.

## 2026-12-16 closure slice (c1-web-layout)

Added `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives_coverage_closure_spec.spl`
(6 examples over `fb_put`, `fb_clear`, `clip_intersect`, `fb_rect_clip`, `fb_fill_rows_const`,
`fb_blend_const_row_opacity`). Seed interpreter: executed=6 passed=6. Sabotage-verified: flipping the `fb_put` bound
and the `clip_intersect` comparison failed 2 of 6; source reverted. Coverage was not re-measured, so the 40/54/42/35 %
figures above still stand and none of the 90/90/85/85 % targets is claimed. 2026-12-17 status update: **deferred** (planning/tracking, not a product defect; see shard bug_blockers).

## 2026-12-20 rel100-bug-lane-3 closure slice (stays `open`, coverage NOT re-measured)

Added 4 sabotage-verified closure specs (27 passing examples, Linux aarch64, `bin/local/simple` sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, `--mode=interpreter`, `MemoryMax=4G`):

- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_sparse_and_prune_coverage_closure_spec.spl`: 10/10
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_closure_spec.spl`: 4/4
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_layout_draw_ir_coverage_closure_spec.spl`: 6/6
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives_borders_coverage_closure_spec.spl`: 7/7

Coverage percentages were **not** re-measured in this lane because `bin/local/simple` is the Rust bootstrap seed (no `SIMPLE_COVERAGE` probe emission). The last measured figures (40/54/42/35% vs 90/90/85/85% targets) remain unchanged, and no target is claimed. Linked TODO `#1395` remains open in `todo_db.sdn`.
