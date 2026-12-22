# mcp_pipeline_tools_spec tests no product code

- **ID:** mcp_pipeline_tools_spec_no_code_under_test_2026-12-22
- **Status:** open
- **Severity:** P3
- **Source:** `test/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.spl`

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
