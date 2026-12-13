---
name: design
description: "Codex design skill (Step 4 in cooperative pipeline). Architecture evaluation, pattern selection, MDSOC application, system test design with SPipe BDD. Self-sufficient — does UI design if Gemini step was skipped, does research if missing."
---

# Design — Codex (Cooperative Step 4)

**Cooperative Phase:** Step 4 — Architecture + System Test Design
**Self-sufficient.** If research/requirements missing, does them first. If Gemini (Step 3) UI design was skipped, does UI design inline.

## Tools

- **Simple MCP** — query codebase structure, module graph
- **Simple LSP MCP** — symbol lookup, type checking, references
- **Context7 MCP** — external library documentation
- **Playwright CLI** — reference architecture research

## Prerequisites Check

Consume the retained feature-plus-layer knowledge receipt before architecture
or test design. Reject stale path coverage and MDSOC+/ECS on kernel/drivers.

| Artifact | Path | If missing |
|----------|------|-----------|
| Requirements | `doc/02_requirements/feature/<feature>.md` | Run research first |
| NFR | `doc/02_requirements/nfr/<feature>.md` | Run research first |
| UI Design (optional) | `doc/05_design/<feature>_tui.md` | Do inline (Gemini Step 3 skipped) |

## Phase 1: UI Design (if applicable and Gemini Step 3 skipped)

- TUI layout: `doc/05_design/<feature>_tui.md`
- GUI layout: `doc/05_design/<feature>_gui.md`
- Capture plan for UI-facing specs:
  - TUI specs should capture text or ANSI output under `build/test-artifacts/<spec-relative-path>/`.
  - GUI specs should capture screenshots/goldens/diffs under `doc/06_spec/image/<spec-relative-path>/`.
  - Generated `doc/06_spec/...` docs must embed these paths through
    `**Screenshots:**` or `**TUI Captures:**` metadata.
- Skip if feature has no UI component

## Phase 2: Architecture Evaluation

- Evaluate candidate patterns for the feature
- Apply MDSOC (virtual capsules, feature transforms) where appropriate
- Check alignment with existing `doc/04_architecture/` ADRs
- Identify cross-cutting concerns for MDSOC weaving

Output: `doc/04_architecture/<feature>.md`

### MDSOC Application Checklist

- Does the feature cross module boundaries? -> Virtual capsule candidate
- Does the feature add cross-cutting behavior? -> Feature transform candidate
- Does the feature need runtime composition? -> Adapter pattern candidate
- See `src/compiler/85.mdsoc/` for existing MDSOC infrastructure

## Phase 3: System Test Design

- SPipe BDD tests with **built-in matchers only**
- Every REQ-NNN must have at least one test
- Include edge cases and error paths
- For scenario-oriented specs, design the generated `doc/06_spec/...` output as
  a hand-written-quality manual: primary user/operator/system flows visible,
  setup scenarios expanded silently through `@prev`, reusable setup hidden via
  `@inline`, detailed edge/matrix/stress cases folded or skipped by policy, and
  executable SPipe folded by default.
- For TUI/GUI behavior, include visible-state capture assertions or capture
  artifact generation so the generated SSPEC doc shows the interface state.
- Capture is typed evidence, not just screenshots. Use or plan the appropriate
  kind: `tui`, `gui`, `text`, `api`, `protocol`, `exec`, `binary`, `log`, or
  `artifact`. Built-in/root capture default is off; bare `@capture` means
  after-step capture with default kind `tui`.

Output:
- Test specs: `test/<mirrored-test-path>/<feature>_spec.spl`
- Generated/manual spec docs: `doc/06_spec/<mirrored-test-path>/<feature>_spec.md`
- Test plan: `doc/03_plan/sys_test/<feature>.md`

Generated/manual SPipe docs mirror executable test paths after stripping the
leading `test/` segment. Example: `test/03_system/feature/usage/math_blocks_spec.spl`
maps to `doc/06_spec/03_system/feature/usage/math_blocks_spec.md`.
Never create executable `.spl` files under `doc/06_spec`; verify with
`find doc/06_spec -name '*_spec.spl' | wc -l` and require `0`.

### Canonical Matchers

```
to_equal(expected)        # Exact equality
to_be(expected)           # Identity/reference equality
to_be_nil()               # Nil check
to_contain(item)          # Collection/string contains
to_start_with(prefix)     # String prefix
to_end_with(suffix)       # String suffix
to_be_greater_than(val)   # Numeric comparison
to_be_less_than(val)      # Numeric comparison
```

- Do not use `to_be_true()` / `to_be_false()`; assert concrete values, or use
  `to_be(true/false)` only when the boolean itself is the behavior.
- Compatibility helpers may exist in older specs, but new specs should use only
  this canonical matcher set.

### SPipe Test Template

```simple
use std.spec

describe "<Feature>":
    describe "REQ-001: <requirement name>":
        it "should <expected behavior>":
            val result = <invoke feature>
            expect(result).to_equal(<expected>)

        it "should handle edge case: <description>":
            val result = <invoke with edge input>
            expect(result).to_equal(<expected>)

        it "should return error for invalid input":
            val result = <invoke with bad input>
            expect(result.error?).to_equal(true)
```

### Scenario Manual Review Loop

For user-facing, MCP/tooling, system, protocol, UI, hardware, and environmental
specs:

1. Write executable scenarios and step/checker helpers.
2. Generate the mirrored doc with `bin/simple spipe-docgen <spec> --output doc/06_spec --no-index`.
3. Read the result as a manual, not as a test report.
4. Update `@step`, `@capture`, `@inline`, `@prev`, helper/checker names, and
   manual visibility until the primary flow is understandable without opening
   the source test and the generator reports `0 stubs`.

Reference: `doc/07_guide/infra/sspec_scenario_manual.md`.

## Phase 4: Detail Design

- Data structures, algorithms, module interactions, error handling
- Output: `doc/05_design/<feature>.md`
- Agent tasks: `doc/03_plan/agent_tasks/<feature>.md`
- Agent-task docs for broad lanes must list lower-model sidecar lanes or `N/A`,
  such as Codex Spark, Claude Haiku, or Claude Sonnet for parallel exploration,
  plus merge owner and final best available normal/highest-capability reviewer.
  Before those sidecars start, the primary/best-model pass defines shared interface names,
  manual `step("...")` flow helper names, setup/checker helper names, and placeholder
  fail-fast helpers
  (`assert(false)` or `fail(...)`) that sidecars must target.

## Phase 5: Quality Check

- Verify every REQ-NNN has test coverage
- Check SPipe quality: real assertions, edge cases, error paths
- Check generated-manual quality for scenario-oriented specs before accepting
  the design. A doc that exposes raw test mechanics as the primary flow is not
  design-complete.
- If design changes workflow/tooling, evidence wrappers, generated spec shape,
  or verification contracts, update matching `doc/07_guide`, `doc/06_spec`,
  `.codex/skills/`, `.agents/skills/`, `.claude/skills/`,
  `.claude/agents/spipe/`, and `.gemini/commands/` instructions before implementation handoff.
- Verify architecture alignment with MDSOC rules
- Ask user if architecture/design needs changes

## Artifacts Produced

| Artifact | Path |
|----------|------|
| Architecture | `doc/04_architecture/<feature>.md` |
| System test specs | `test/<mirrored-test-path>/<feature>_spec.spl` |
| Generated spec docs | `doc/06_spec/<mirrored-test-path>/<feature>_spec.md` |
| Test plan | `doc/03_plan/sys_test/<feature>.md` |
| Detail design | `doc/05_design/<feature>.md` |
| Agent tasks | `doc/03_plan/agent_tasks/<feature>.md` with sidecar lanes/`N/A`, merge owner, and final reviewer |
| UI design (if applicable) | `doc/05_design/<feature>_tui.md` |

## Multi-LLM Collaboration

- If Claude (Step 1) or Codex (Step 2) produced research, build on it
- If Gemini (Step 3) produced UI design, incorporate it — do not overwrite
- For broad design lanes, the primary/highest-capability model defines shared
  interface names, manual `step("...")` text, setup/checker helper names, and
  fail-fast SSpec placeholders before lower-model sidecars fan out.
- Lower-model sidecars such as Codex Spark, Claude Haiku, or Claude Sonnet may
  research or draft independent slices, but the primary/highest-capability model
  must review and accept the merged design before handoff.
- Tag Codex-produced artifacts with `<!-- codex-design -->` comment

## Rules

- If requirements missing, do research first — never design without requirements
- If another LLM already created artifacts, review and extend — never overwrite
- Every REQ-NNN must have test coverage
- All code in `.spl` — no Python, no Bash
- Generics use `<>` not `[]`
- NO inheritance — use composition, traits, mixins
- Use `Result<T, E>` + `?` for error handling
- For MCP, LSP, and tool servers, explicitly review startup path, hot request paths, cache or index strategy, and invalidation strategy
- Call out full-tree scans, repeated file reads, and per-request subprocesses as design risks unless the operation is explicitly maintenance or reindex work
- Define startup and representative request-latency budgets for performance-sensitive features
- Require an observability plan for perf-sensitive paths: timings, counters, or debug diagnostics

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
