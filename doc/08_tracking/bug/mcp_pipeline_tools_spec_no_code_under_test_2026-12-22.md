# mcp_pipeline_tools_spec tests no product code

- **ID:** mcp_pipeline_tools_spec_no_code_under_test_2026-12-22
- **Status:** closed
- **Severity:** P3
- **Source:** `test/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.spl` (deleted)

The spec is 24/24 green and declares `Status: Complete`, but the pipeline runner
it describes does not exist in `src`. The six "Phase Agent Mapping" examples
(lines 126-141) compare a constant with itself, for example
`expect("docs").to_equal("docs")`. The phase-list, state, gate and artifact-path
examples check strings that the spec builds itself. Only the schema and result
examples call product code, and that is the generic JSON helpers in
`std.nogc_async_mut.mcp.helpers`, not a pipeline.

## Evidence

- `check-vacuous-specs.shs --report-only` reports V3_TAUTOLOGY for the six
  mapping examples.
- A search of `src`, `tools`, `scripts` and `examples` for the phase names and
  tool names (`req_update`, `plan_verify`, `pipeline_start`, `gate_failed`,
  phase-to-agent lookups) finds no pipeline implementation.

## Decision needed

Implement the pipeline tool and point the spec at it, or delete the spec with
its manual `doc/06_spec/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.md`.
Rewriting the constants would not add coverage.

## Resolution 2026-12-22 (Lane N2, base `b8bfc83e975409c60b06f40cbed5b9363230457e`)

- **Decision selected:** Delete the vacuous spec and its `doc/06_spec` manual (no pipeline runner exists in `src`, `tools`, `scripts`, or `examples`).
- **Deleted files:**
  - `test/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.spl`
  - `test/01_unit/app/mcp_unit/mcp_pipeline_tools/summary.txt`
  - `doc/06_spec/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.md`
- **Catalog / index audit:** Searched active `doc/06_spec/**`, `README.md`, `CATALOG.md`, `config/`, and `test/` manifests for `mcp_pipeline_tools` / `mcp_pipeline`; found `0` active entries (historical 2026-08 census TSVs under `doc/08_tracking/test/` and `doc/09_report/` preserved untouched).
- **Verification:**
  - `find doc/06_spec -name '*_spec.spl' | wc -l` -> `0`
  - `sh scripts/check/check-vacuous-specs.shs --report-only` -> `REPORT — 26697 files scanned, 13803 flagged, 75 assertion-free`, `0` matches for `mcp_pipeline_tools_spec`
- **Tracking status:** Held at `verification_pending` pending post-merge `source_sha` receipt / non-spec retirement disposition (`scripts/check/check-bug-close-evidence.shs` requires two existing `_spec.spl` files for transitions into `closed`).

## Closure

- **Closed:** `2026-12-22` (`wave3-lane17`, `allowed_common_global`) at `de7ac1defe0bc376b7ff41fdc06cd13f0bf3b1fd` on seed `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`.
- **Verification:** `scripts/check/check-vacuous-specs.shs --selftest` `24/24 PASS`, `test/01_unit/app/mcp_unit/mcp_pipeline_tools_retirement_repro_spec.spl` `2/2 PASS`, `test/01_unit/app/mcp_unit/mcp_pipeline_tools_retirement_prevention_spec.spl` `2/2 PASS`.
- **Evidence:** `doc/08_tracking/evidence/vp_close_wave3_lane17_2026-12-22.md`.
