# No-GC async auth file-read results

> The two no-GC async auth owners must compile their original source examples and handle fallible synchronous file reads without substituting another auth provider. Optional credential lookup and fail-fast template parsing remain different contracts.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# No-GC async auth file-read results

The two no-GC async auth owners must compile their original source examples and handle fallible synchronous file reads without substituting another auth provider. Optional credential lookup and fail-fast template parsing remain different contracts.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Security |
| Status | Active |
| Requirements | doc/08_tracking/bug/nogc_async_auth_file_reads_split_result_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/02_integration/security/nogc_async_auth_file_read_results_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The two no-GC async auth owners must compile their original source examples
and handle fallible synchronous file reads without substituting another auth
provider. Optional credential lookup and fail-fast template parsing remain
different contracts.

## Purpose and audience

Auth and configured-provider maintainers check the remaining physical owners.
This regression complements the earlier GC and no-GC sync owner checks;
it does not rerun those four previously passing owners.

## Scope and requirements

REQ-SECURITY-AUTH-FILE-RESULT preserves absent/unreadable credentials as
absence and environment-template read failures as Err. Only these two
owners change. Their synchronous File import is an explicit internal
boundary to the defining one-shot File API, not global family selection.

## Preconditions

Run at repository root with SIMPLE_BINARY naming the exact compiler and
SIMPLE_LIB pointing to the source library. A private writable TEMP is needed.
All credential values are synthetic. Source examples run with isolated HOME
and their known-missing environment key cleared, then both values restored.

## Operator workflow

Run `simple test test/02_integration/security/nogc_async_auth_file_read_results_spec.spl --no-db --no-session-daemon --mode=interpreter`.
Require four executed parent scenarios. The first two each run both actual
source-doc blocks through the canonical same-file doctest executor. The last
two prepend the exact owner source to the existing real-file contract fixtures.

## Expected outcome and evidence

Both original examples per owner pass: four source examples total, no errors
or failures. Contract children print their completion markers after checking
missing files, invalid UTF-8, valid values, and parsed defaults. No real
credential is read or printed. Parent counts and child summaries are distinct.

## Examples

An unreadable credentials file yields absence and no usable handle. The same
read failure in an environment template returns a descriptive Err. A valid
credentials file yields a valid opaque handle, and valid templates preserve
required-variable names and optional defaults.

## Compatibility and limitations

Source prepending preserves private owner helpers and top-level example scope.
P1 interpreter results do not prove native execution, configured resolver parity,
MC/DC probes, or production-runtime qualification.

## Failure and recovery

Any missing owner, fixture, compiler, child completion, or example count is a
failure. Inspect retained child diagnostics before editing an assertion.
Do not turn infrastructure errors into expected development failures.

## Generation history

Authored 2026-11-30 for the remaining no-GC async physical owner pair. Generate
the mirrored manual and provenance with canonical SSpec documentization.

## Scenarios

### No-GC async auth file-read results

#### executes both original credential-store source examples

- Run the exact async credential owner source examples with isolated environment inputs


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SECURITY-AUTH-FILE-RESULT
step("Run the exact async credential owner source examples with isolated environment inputs")
verify_async_auth_owner_examples("src/lib/nogc_async_mut/security/auth/credential_store.spl")
```

</details>

#### executes both original environment-config source examples

- Run the exact async template owner source examples without provider substitution


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SECURITY-AUTH-FILE-RESULT
step("Run the exact async template owner source examples without provider substitution")
verify_async_auth_owner_examples("src/lib/nogc_async_mut/security/auth/env_config.spl")
```

</details>

#### preserves optional credential absence and valid opaque handles

- Exercise missing, invalid UTF-8, and valid credential files on the async owner


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SECURITY-AUTH-FILE-RESULT
step("Exercise missing, invalid UTF-8, and valid credential files on the async owner")
verify_async_auth_file_contract(
    "src/lib/nogc_async_mut/security/auth/credential_store.spl",
    "test/fixtures/security/auth_file_read_results/credential_contract.spl",
    "auth-credential-read-contract-ok"
)
```

</details>

#### preserves template read errors and valid defaults

- Exercise missing, invalid UTF-8, and valid templates on the async owner


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SECURITY-AUTH-FILE-RESULT
step("Exercise missing, invalid UTF-8, and valid templates on the async owner")
verify_async_auth_file_contract(
    "src/lib/nogc_async_mut/security/auth/env_config.spl",
    "test/fixtures/security/auth_file_read_results/env_contract.spl",
    "auth-env-read-contract-ok"
)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/08_tracking/bug/nogc_async_auth_file_reads_split_result_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SECURITY-AUTH-FILE-RESULT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `011cd0442a34314e3c2b54aa672c6b048a159c11352a9f25a35def46f45888f1`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `011cd0442a34314e3c2b54aa672c6b048a159c11352a9f25a35def46f45888f1`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `011cd0442a34314e3c2b54aa672c6b048a159c11352a9f25a35def46f45888f1`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 02_integration/security/nogc_async_auth_file_read_results_spec.spl
mirror: doc/06_spec/02_integration/security/nogc_async_auth_file_read_results_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=75
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/security/nogc_async_auth_file_read_results_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
02_integration/security/nogc_async_auth_file_read_results_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/security/nogc_async_auth_file_read_results_spec.spl:118:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'executes both original credential-store source examples' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/security/nogc_async_auth_file_read_results_spec.spl:123:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'executes both original environment-config source examples' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/security/nogc_async_auth_file_read_results_spec.spl:128:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves optional credential absence and valid opaque handles' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
