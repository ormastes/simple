# Source doctest staging context

> REQ-SOURCE-DOCTEST-CONTEXT-001 preserves the existing test privileges of a positive source-owner example without granting them to generic product code. REQ-SOURCE-DOCTEST-NEGATIVE-002 prevents owner-prefix privacy failures from satisfying an intended should_fail example without actual body confirmation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Source doctest staging context

REQ-SOURCE-DOCTEST-CONTEXT-001 preserves the existing test privileges of a positive source-owner example without granting them to generic product code. REQ-SOURCE-DOCTEST-NEGATIVE-002 prevents owner-prefix privacy failures from satisfying an intended should_fail example without actual body confirmation.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/08_tracking/bug/core_interpreter_cross_module_hook_visibility_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/app/test_runner_new/source_doctest_context_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

REQ-SOURCE-DOCTEST-CONTEXT-001 preserves the existing test privileges of a
positive source-owner example without granting them to generic product code.
REQ-SOURCE-DOCTEST-NEGATIVE-002 prevents owner-prefix privacy failures from
satisfying an intended should_fail example without actual body confirmation.

## Purpose and audience

Test-runner maintainers use this focused regression to validate generated
source identity and meaningful negative failure provenance.

## Scope and requirements

Four real controls execute tiny physical fixture modules: a sibling-private
positive source example, an intended should_fail privacy example, a different
negative assertion blocked by its owner prefix, and a generic product denial.
The two ambiguous private negatives confirm the exact body in product context
within their remaining original block budget. A small pure diagnostic parser
case rejects warning-only and unknown fatal visibility text.

## Preconditions

Run at repository root with SIMPLE_BINARY naming the exact producer and
SIMPLE_LIB selecting this source tree. Fixtures have no host I/O or tool
prerequisites. SIMPLE_VISIBILITY_EVIDENCE_DIR may select a private writable
evidence folder; otherwise build/verify/source-doctest-context is used.

## Operator workflow

Run `simple test test/01_unit/app/test_runner_new/source_doctest_context_spec.spl --no-db --no-session-daemon --mode=interpreter`.
Five parent scenarios run six real tiny child programs. Retain all raw block
stdout/stderr and counts, plus the generic child's actual exit status, before
asserting results. Inspect the last meaningful failure rather than a warning
prefix. Do not rerun passing scenarios without a relevant source change.

## Expected outcome and evidence

The positive source example computes42 and passes. The intended private
negative passes only after its exact body independently yields the same fatal
symbol/provider. The blocked-prelude negative is Error/unverified, never pass.
The generic product child exits1 with the named private sibling diagnostic.
Parser controls reject warning-only visibility and preserve unknown as unverified.

## Examples

The private sibling computes a+b; its owner example asserts19+23==42. A separate
negative assertion6*7==0 must not pass because a prepended private import failed
first. Confirmation exposes that different assertion failure.

## Compatibility and limitations

Generic, Markdown and should_fail staging retain their existing product path.
Only positive same-file source doctests opt into the recognized test path.
Compiler privacy policy and private implementation hooks remain unchanged.
P1 results do not qualify native execution or MC/DC; original core examples
are separate changed-harness repros run only after this focused regression passes.

## Failure and recovery

Never expose package-private provider functions to make this test green.
Timeout, infrastructure, unknown/different private diagnostics or lack of
confirmation budget are unverified Error results, not expected passes. Retain
both primary and confirmation output and include both in elapsed duration.

## Generation history

Authored2026-11-30 after reverting the superseded provider-publicity experiment.
Canonical documentization records the companion manual source provenance.

## Scenarios

### Source doctest staging context

#### executes a source owner's private sibling under source test context

- Run a real canonical source example that imports its private sibling
   - Expected: extracted.len() equals `1`
   - Expected: extracted[0].should_fail is false
   - Expected: result.total equals `1`
   - Expected: result.passed equals `1`
   - Expected: result.failed equals `0`
   - Expected: result.errors equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-DOCTEST-CONTEXT-001
step("Run a real canonical source example that imports its private sibling")
val owner = "test/fixtures/test_runner/source_doctest_context/owner.spl"
val extracted = extract_doctests(owner)
expect(extracted.len()).to_equal(1)
expect(extracted[0].should_fail).to_equal(false)
val result = run_spl_doctests_same_file(owner, 90000, source_context_binary_v1())
retain_source_context_result_v1("positive", result)
expect(result.total).to_equal(1)
expect(result.passed).to_equal(1)
expect(result.failed).to_equal(0)
expect(result.errors).to_equal(0)
expect(result.blocks[0].stdout).to_contain("source-owner-private-ok")
```

</details>

#### confirms an actual should_fail privacy body in unchanged product context

- Extract should_fail and independently confirm the same fatal private symbol and provider
   - Expected: extracted.len() equals `1`
   - Expected: extracted[0].should_fail is true
   - Expected: result.total equals `1`
   - Expected: result.passed equals `1`
   - Expected: result.failed equals `0`
   - Expected: result.errors equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-DOCTEST-NEGATIVE-002
step("Extract should_fail and independently confirm the same fatal private symbol and provider")
val owner = "test/fixtures/test_runner/source_doctest_context/private_negative.spl"
val extracted = extract_doctests(owner)
expect(extracted.len()).to_equal(1)
expect(extracted[0].should_fail).to_equal(true)
val result = run_spl_doctests_same_file(owner, 90000, source_context_binary_v1())
retain_source_context_result_v1("intended-negative", result)
expect(result.total).to_equal(1)
expect(result.passed).to_equal(1)
expect(result.failed).to_equal(0)
expect(result.errors).to_equal(0)
expect(result.blocks[0].stderr).to_contain("private fn `sibling_add`")
expect(result.blocks[0].stderr).to_contain("exact negative-body confirmation")
expect(result.blocks[0].stderr).to_contain("exit=1")
```

</details>

#### records a blocked owner prelude as unverified instead of an expected pass

- Compare a private prelude failure with the exact body's different assertion failure
   - Expected: extracted.len() equals `1`
   - Expected: extracted[0].should_fail is true
   - Expected: result.total equals `1`
   - Expected: result.passed equals `0`
   - Expected: result.failed equals `0`
   - Expected: result.errors equals `1`
   - Expected: result.blocks[0].status equals `BlockStatus.Error`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-DOCTEST-NEGATIVE-002
step("Compare a private prelude failure with the exact body's different assertion failure")
val owner = "test/fixtures/test_runner/source_doctest_context/blocked_negative.spl"
val extracted = extract_doctests(owner)
expect(extracted.len()).to_equal(1)
expect(extracted[0].should_fail).to_equal(true)
val result = run_spl_doctests_same_file(owner, 90000, source_context_binary_v1())
retain_source_context_result_v1("blocked-negative", result)
expect(result.total).to_equal(1)
expect(result.passed).to_equal(0)
expect(result.failed).to_equal(0)
expect(result.errors).to_equal(1)
expect(result.blocks[0].status).to_equal(BlockStatus.Error)
expect(result.blocks[0].error).to_contain("unverified")
expect(result.blocks[0].stderr).to_contain("exact negative-body confirmation")
```

</details>

#### keeps ordinary generic children outside test privilege

- Require the default generic product route to deny a real private sibling import
   - Expected: file_atomic_write(path + "/generic-product.stdout", child.stdout) is true
   - Expected: file_atomic_write(path + "/generic-product.stderr", child.stderr) is true
   - Expected: file_atomic_write(path + "/generic-product.sdn", "exit_code: {child.exit_code}\n") is true
   - Expected: child.infrastructure_error equals ``
   - Expected: child.exit_code equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-DOCTEST-CONTEXT-001
step("Require the default generic product route to deny a real private sibling import")
val code = "use test.fixtures.test_runner.source_doctest_context.sibling_private.{{sibling_add}}\nprint sibling_add(6, 7)\n"
val child = execute_doctest_child_v1(code, source_context_binary_v1(), 90000)
val path = source_context_evidence_v1()
expect(file_atomic_write(path + "/generic-product.stdout", child.stdout)).to_equal(true)
expect(file_atomic_write(path + "/generic-product.stderr", child.stderr)).to_equal(true)
expect(file_atomic_write(path + "/generic-product.sdn", "exit_code: {child.exit_code}\n")).to_equal(true)
expect(child.infrastructure_error).to_equal("")
# oracle: semantic private-import rejection uses the CLI's concrete exit1.
expect(child.exit_code).to_equal(1)
expect(child.stderr).to_contain("private fn `sibling_add`")
expect(child.stderr).to_contain("source_doctest_context.sibling_private")
```

</details>

#### requires actual fatal visibility syntax rather than warning text

- Keep warning-only and unknown private messages outside verified negative keys
   - Expected: _dt_private_import_fatal_key_v1("", fatal) equals `hidden\nfixture.provider`
   - Expected: _dt_private_import_fatal_key_v1("", warning) equals ``
   - Expected: _dt_private_import_fatal_key_v1("", "error: private field hidden is not visible") equals `?`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-DOCTEST-NEGATIVE-002
step("Keep warning-only and unknown private messages outside verified negative keys")
val fatal = "error: semantic: private fn `hidden` of module `fixture.provider` (provider.spl) is not visible to snippet.spl"
expect(_dt_private_import_fatal_key_v1("", fatal)).to_equal("hidden\nfixture.provider")
val warning = "[visibility-warning] hidden is a private fn of module fixture.provider"
expect(_dt_private_import_fatal_key_v1("", warning)).to_equal("")
expect(_dt_private_import_fatal_key_v1("", "error: private field hidden is not visible")).to_equal("?")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/08_tracking/bug/core_interpreter_cross_module_hook_visibility_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SOURCE-DOCTEST-CONTEXT-001`
- `REQ-SOURCE-DOCTEST-NEGATIVE-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `00a9ca610d79c04338e7cce527c786b0ea8aae34c2ca004c65d2d470ab957d72`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `00a9ca610d79c04338e7cce527c786b0ea8aae34c2ca004c65d2d470ab957d72`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `00a9ca610d79c04338e7cce527c786b0ea8aae34c2ca004c65d2d470ab957d72`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **87/100**; effective score: **87/100**; blockers: **0**.

SSpec documentization score: 87/100
source: 01_unit/app/test_runner_new/source_doctest_context_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/source_doctest_context_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=75
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/source_doctest_context_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/app/test_runner_new/source_doctest_context_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/test_runner_new/source_doctest_context_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 16 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/test_runner_new/source_doctest_context_spec.spl:113:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'executes a source owner's private sibling under source test context' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/source_doctest_context_spec.spl:128:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'confirms an actual should_fail privacy body in unchanged product context' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/source_doctest_context_spec.spl:145:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'records a blocked owner prelude as unverified instead of an expected pass' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
