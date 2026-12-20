# Windows Redirected Stack Marker Specification

> Tests covering Windows redirected child process-local stack marker.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Windows Redirected Stack Marker Specification

## Scenarios

### Windows redirected child process-local stack marker

#### omits a nonempty canonical marker and retains its parent value

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
boundary_probe("_SIMPLE_STACK_SET", "parent-only", "canonical")
```

</details>

#### omits a mixed-case marker and retains its parent value

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
boundary_probe("_SiMpLe_StAcK_SeT", "mixed-parent", "mixed")
```

</details>

#### omits an explicitly empty marker without treating it as absent

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
boundary_probe("_SIMPLE_STACK_SET", "", "empty")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/02_integration/lib/io/windows_redirected_stack_marker_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Windows redirected child process-local stack marker.
- Windows redirected child process-local stack marker

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e05f21857dd04ec04de3fb6b5e33711bbe08f45ffad31f7d6a89dee043e35024`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e05f21857dd04ec04de3fb6b5e33711bbe08f45ffad31f7d6a89dee043e35024`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e05f21857dd04ec04de3fb6b5e33711bbe08f45ffad31f7d6a89dee043e35024`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **84/100**; effective score: **84/100**; blockers: **0**.

SSpec documentization score: 84/100
source: 02_integration/lib/io/windows_redirected_stack_marker_spec.spl
mirror: doc/06_spec/02_integration/lib/io/windows_redirected_stack_marker_spec.md (current)
findings: 9 blockers: 0
  narrative=80 structure=70 oracle=100
  traceability=80 evidence=100 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/lib/io/windows_redirected_stack_marker_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
02_integration/lib/io/windows_redirected_stack_marker_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/lib/io/windows_redirected_stack_marker_spec.spl:1:1: warning SSDOC-NAR-001 [narrative] (-20): missing authored purpose and audience
  why: Readers need scope, audience, and intent before executable detail.
  improve: Add authored purpose, scope, and audience facts.
02_integration/lib/io/windows_redirected_stack_marker_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
02_integration/lib/io/windows_redirected_stack_marker_spec.spl:77:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'omits a nonempty canonical marker and retains its parent value' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
02_integration/lib/io/windows_redirected_stack_marker_spec.spl:79:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'omits a mixed-case marker and retains its parent value' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
02_integration/lib/io/windows_redirected_stack_marker_spec.spl:81:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'omits an explicitly empty marker without treating it as absent' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/02_integration/lib/io/windows_redirected_stack_marker_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/02_integration/lib/io/windows_redirected_stack_marker_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, traceability, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
