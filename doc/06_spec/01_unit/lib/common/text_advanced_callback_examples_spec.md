# Text callback documentation regression

> The callbacks receive one text argument. Their documentation must name that argument even when the example only counts invocations. A zero-argument lambda fails before either count assertion can establish correct iteration.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Text callback documentation regression

The callbacks receive one text argument. Their documentation must name that argument even when the example only counts invocations. A zero-argument lambda fails before either count assertion can establish correct iteration.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Requirements | doc/08_tracking/bug/text_advanced_callback_doctest_arity_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/lib/common/text_advanced_callback_examples_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The callbacks receive one text argument. Their documentation must name that
argument even when the example only counts invocations. A zero-argument lambda
fails before either count assertion can establish correct iteration.

## Purpose and audience

Library maintainers can check that the each_char and each_line documentation
examples execute with the one-argument callbacks their APIs require.

## Scope and requirements

The existing owner identities TEXT-P2-016 and TEXT-P2-017 cover character and
line iteration. This regression executes only their two actual examples;
it does not repeat the other 28 previously passing text doctests.
This documentation correction uses the existing unit contract REQ-SSPEC-UNIT
No new feature design or research is needed: callback signatures and function
bodies remain unchanged, and the frozen campaign supplies the reproducer.

## Preconditions

Run from the repository root with SIMPLE_BINARY naming the selected compiler
and SIMPLE_LIB pointing to its source library. The compiler must execute
Simple source, and the host temporary directory must be writable.

## Operator workflow

Run the selected compiler with `test test/01_unit/lib/common/text_advanced_callback_examples_spec.spl --no-db --no-session-daemon --mode=interpreter`.
For each scenario, read the owner source, select the named example, and run
that example after the full owner source in a separate compiler process.

## Expected outcome and evidence

Both child processes exit zero after their original count assertions: five
characters for hello and three lines for a, b, c. Require two executed cases,
two passes, and zero failures. The test reports child diagnostics on failure.

## Examples

The character scenario selects the each_char example, invokes its callback
once for every character in hello, and requires count five.
The line scenario selects the each_line example, invokes its callback once
for a, b, and c, and requires count three. Both use the private implementation
from the actual owner file rather than copied helper functions.

## Compatibility and limitations

Same-file composition preserves private-function visibility and module-level
callback state. This interpreter regression does not qualify native code,
provide MC/DC probes, or claim a complete text-library test run.

## Troubleshooting

A missing compiler or unwritable temporary directory is a harness error.
Too many arguments to lambda means an example lost its callback parameter;
inspect the selected example rather than changing the production callback API.

## Generation history

Authored on 2026-11-30 for bug text_advanced_callback_doctest_arity_2026_11_30.
Generate the mirrored manual with SPipe docgen; the retained focused run
records two executed examples, two passes, and no failures.

## Scenarios

### Text callback documentation

<details>
<summary>Advanced: executes the each_char callback example</summary>

#### executes the each_char callback example

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
# Owner identity: TEXT-P2-016
check_callback_example("each_char")
```

</details>


</details>

<details>
<summary>Advanced: executes the each_line callback example</summary>

#### executes the each_line callback example

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
# Owner identity: TEXT-P2-017
check_callback_example("each_line")
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/08_tracking/bug/text_advanced_callback_doctest_arity_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `14957b34dff21147c41551cab76dfb4f6c021fa515be7865da71d653cca87c1e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `14957b34dff21147c41551cab76dfb4f6c021fa515be7865da71d653cca87c1e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `14957b34dff21147c41551cab76dfb4f6c021fa515be7865da71d653cca87c1e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **96/100**; effective score: **96/100**; blockers: **0**.

SSpec documentization score: 96/100
source: 01_unit/lib/common/text_advanced_callback_examples_spec.spl
mirror: doc/06_spec/01_unit/lib/common/text_advanced_callback_examples_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=80 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/common/text_advanced_callback_examples_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/common/text_advanced_callback_examples_spec.spl:111:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'executes the each_char callback example' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/text_advanced_callback_examples_spec.spl:116:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'executes the each_line callback example' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
<!-- sspec-maintain:scorecard:end -->
