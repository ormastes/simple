# Prompt canary literal example

> The example distinguishes literal prompt-template data from Simple string interpolation, then checks the actual canary-appending result.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Prompt canary literal example

The example distinguishes literal prompt-template data from Simple string interpolation, then checks the actual canary-appending result.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Requirements | doc/08_tracking/bug/prompt_canary_doctest_literal_interpolation_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The example distinguishes literal prompt-template data from Simple string
interpolation, then checks the actual canary-appending result.

## Purpose and audience

Security-library maintainers can verify that the canary example preserves a
literal prompt-template placeholder while appending the documented canary.

## Scope and requirements

This focused example uses the existing unit contract REQ-SSPEC-UNIT
and executes only the inject_canary example from its real owner source.
The four previously passing sanitizer examples are not repeated.

## Preconditions and operator workflow

Run from the repository root with SIMPLE_BINARY selecting the compiler,
SIMPLE_LIB pointing at its library, and a writable temporary directory. Run
`test test/01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.spl --no-db --no-session-daemon --mode=interpreter`.

## Examples

The supplied prompt contains a literal user placeholder and the example
injects CANARY_abc123 without declaring an interpolation variable.

## Expected outcome and evidence

The child runs the owner source and extracted example in the same module.
Its result preserves the literal placeholder text and appends exactly one
newline and the requested canary marker. Require one executed passing case.

## Compatibility and limitations

This is a documentation-literal correction. It does not change sanitization
or prove that an external language model will honor a canary instruction.

## Troubleshooting

An unresolved user name means the example is interpolating its placeholder.
A missing compiler or temporary directory is a harness error.

## Generation history

Authored for prompt_canary_doctest_literal_interpolation_2026_11_30 on 2026-11-30.

## Scenarios

### Prompt canary documentation

<details>
<summary>Advanced: preserves literal prompt braces in the original canary example</summary>

#### preserves literal prompt braces in the original canary example

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
val (stdout, stderr, code) = run_original_canary_example()
if code != 0:
    print "canary same-owner example failed: {stdout}{stderr}"
expect(code).to_equal(0)  # oracle: successful execution of both snippet assertions
expect(stdout).to_contain("canary-example-ok")
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/08_tracking/bug/prompt_canary_doctest_literal_interpolation_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `a48635a62b6a059af2b0456c46838893e3bdd59f6075c47d4a268278ac2838d1`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a48635a62b6a059af2b0456c46838893e3bdd59f6075c47d4a268278ac2838d1`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a48635a62b6a059af2b0456c46838893e3bdd59f6075c47d4a268278ac2838d1`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=90 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.spl:92:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'preserves literal prompt braces in the original canary example' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
<!-- sspec-maintain:scorecard:end -->
