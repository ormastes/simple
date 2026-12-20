# bdd_all_skipped_result_spec

> Parent result mapping must retain explicitly skipped BDD examples as SKIP,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 15 | 15 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# bdd_all_skipped_result_spec

Parent result mapping must retain explicitly skipped BDD examples as SKIP,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Parent result mapping must retain explicitly skipped BDD examples as SKIP,
never PASS, while refusing uncorroborated, malformed, debt or transport output.
Audience: test-runner maintainers.

## Workflow and limitations
The captured child transcript is immutable fixture data, not a replay of a
native child or an offline rewrite of its original ERROR receipt. Exercise
actual make_result_from_output and central outcome/presentation APIs. Declared
counts are lower bounds, so dynamic table expansion remains admissible.

## Recovery and verification
Require fifteen new criteria with exact skip/pass/error oracles. Preserve
canonical summary precedence and every error/transport guard. No platform or
in-development tags are introduced. REQ-BDD-EXPLICIT-SKIP-RESULT.

## Scenarios

### Strict explicit BDD body skips

#### maps the actual immutable four-skip capture to SKIP not PASS

- maps the actual immutable four-skip capture to SKIP not PASS
   - Expected: result.passed equals `0`
   - Expected: result.failed equals `0`
   - Expected: result.skipped equals `4`
   - Expected: result.feature_gated equals ``
   - Expected: test_file_result_outcome_class(result) equals `SKIP`
   - Expected: test_file_outcome_tag(result) equals `SKIP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("maps the actual immutable four-skip capture to SKIP not PASS")
val result = map_skip(skip_capture(), skip_stderr(), 0)
expect(result.passed).to_equal(0)
expect(result.failed).to_equal(0)
expect(result.skipped).to_equal(4)
expect(result.feature_gated).to_equal("")
expect(test_file_result_outcome_class(result)).to_equal("SKIP")
expect(test_file_outcome_tag(result)).to_equal("SKIP")
print_result_default(result)
print_result_doc(result)
```

</details>

#### accepts dynamic expansion above the declared lower bound

- accepts dynamic expansion above the declared lower bound
   - Expected: result.passed equals `0`
   - Expected: result.skipped equals `4`
   - Expected: test_file_result_outcome_class(result) equals `SKIP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("accepts dynamic expansion above the declared lower bound")
val result = map_skip(skip_capture().replace("declared>=4", "declared>=1"), "", 0)
expect(result.passed).to_equal(0)
expect(result.skipped).to_equal(4)
expect(test_file_result_outcome_class(result)).to_equal("SKIP")
```

</details>

#### never converts nonzero or transport exit codes into skips

- never converts nonzero or transport exit codes into skips


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("never converts nonzero or transport exit codes into skips")
for code in [1, 124, -1, 139]:
    reject_skip(skip_capture(), "", code)
```

</details>

#### preserves truncation semantic error and crash diagnostics

- preserves truncation semantic error and crash diagnostics


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("preserves truncation semantic error and crash diagnostics")
for error in ["[output truncated: 20 bytes omitted]", "semantic: independent failure", "fatal runtime error: stack overflow"]:
    reject_skip(skip_capture(), error)
```

</details>

#### rejects empty and summary-only zero execution output

- rejects empty and summary-only zero execution output


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("rejects empty and summary-only zero execution output")
reject_skip("")
reject_skip("0 examples, 0 failures\n")
reject_skip("unrelated application output\n")
```

</details>

#### rejects zero declared executed and skipped counts

- rejects zero declared executed and skipped counts


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("rejects zero declared executed and skipped counts")
val out = skip_capture().replace("declared>=4", "declared>=0").replace("executed=4", "executed=0").replace("skipped=4", "skipped=0")
reject_skip(out)
```

</details>

#### rejects loose skip events without a terminal verdict

- rejects loose skip events without a terminal verdict


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("rejects loose skip events without a terminal verdict")
reject_skip(skip_capture().replace(capture_verdict(), ""))
```

</details>

#### requires both anchored BDD summary and skip events

- requires both anchored BDD summary and skip events


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("requires both anchored BDD summary and skip events")
reject_skip(capture_verdict() + "\n")
reject_skip(skip_capture().replace("0 examples, 0 failures", "not a BDD summary"))
reject_skip("0 examples, 0 failures\n" + capture_verdict() + "\n")
```

</details>

#### rejects malformed duplicate missing unknown and overflowing fields

- rejects malformed duplicate missing unknown and overflowing fields


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("rejects malformed duplicate missing unknown and overflowing fields")
for value in ["x", "-1", "9223372036854775808", "4x"]:
    reject_skip(skip_capture().replace("executed=4", "executed=" + value))
reject_skip(skip_capture().replace("executed=4", "executed=4 executed=4"))
reject_skip(skip_capture().replace("executed=4 ", ""))
reject_skip(skip_capture().replace("dropped=0", "dropped=0 mystery=0"))
```

</details>

#### rejects event executed skipped and lower-bound mismatches

- rejects event executed skipped and lower-bound mismatches


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("rejects event executed skipped and lower-bound mismatches")
reject_skip(skip_capture().replace("declared>=4", "declared>=5"))
reject_skip(skip_capture().replace("executed=4", "executed=3"))
reject_skip(skip_capture().replace("skipped=4", "skipped=3"))
```

</details>

#### rejects wrong file duplicate verdict and later contradictory summaries

- rejects wrong file duplicate verdict and later contradictory summaries


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("rejects wrong file duplicate verdict and later contradictory summaries")
reject_skip(skip_capture().replace(TARGET, "test/other_spec.spl"))
reject_skip(skip_capture() + capture_verdict() + "\n")
reject_skip(skip_capture() + "1 example, 0 failures\n")
```

</details>

#### preserves debt and canonical summary precedence

- preserves debt and canonical summary precedence
   - Expected: canonical.passed equals `3`
   - Expected: canonical.failed equals `0`
   - Expected: test_file_result_outcome_class(canonical) equals `OK`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("preserves debt and canonical summary precedence")
for field in ["failed=1", "blocked=1", "dropped=1", "pending=1", "in_development=1", "unsupported=1"]:
    val key = field.split("=")[0]
    var out = skip_capture()
    if key == "failed" or key == "blocked" or key == "dropped":
        out = out.replace(key + "=0", field)
    else:
        out = out + ""
        out = out.replace("dropped=0", "dropped=0 " + field)
    reject_skip(out)
reject_skip(skip_capture().replace("outcome=OK", "outcome=ERROR"))
val canonical = map_skip(skip_capture() + "Results: 3 total, 3 passed, 0 failed\n", "", 0)
expect(canonical.passed).to_equal(3)
expect(canonical.failed).to_equal(0)
expect(test_file_result_outcome_class(canonical)).to_equal("OK")
```

</details>

#### accepts a single explicit skip with ANSI and CRLF normalization

- accepts a single explicit skip with ANSI and CRLF normalization
   - Expected: result.passed equals `0`
   - Expected: result.skipped equals `1`
   - Expected: test_file_result_outcome_class(result) equals `SKIP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("accepts a single explicit skip with ANSI and CRLF normalization")
var event = ""
for line in skip_capture().split("\n"):
    if event == "" and line.contains("(skip in body)"):
        event = line
val verdict = capture_verdict().replace("declared>=4", "declared>=1").replace("executed=4", "executed=1").replace("skipped=4", "skipped=1")
val out = event + "\r\n0 examples, 0 failures\r\n" + verdict + "\r\n"
val result = map_skip(out, "", 0)
expect(result.passed).to_equal(0)
expect(result.skipped).to_equal(1)
expect(test_file_result_outcome_class(result)).to_equal("SKIP")
```

</details>

#### uses byte offsets for the exact non-ASCII expected file path

- Map the retained verdict using the exact non-ASCII expected path
   - Expected: target.byte_len() - target.len() equals `2)  # oracle: one three-byte UTF-8 code point`
   - Expected: result.passed equals `0`
   - Expected: result.failed equals `0`
   - Expected: result.skipped equals `4`
   - Expected: test_file_result_outcome_class(result) equals `SKIP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("Map the retained verdict using the exact non-ASCII expected path")
val target = "test/02_integration/compiler/backend/测_owner_native_spec.spl"
expect(target.byte_len() - target.len()).to_equal(2)  # oracle: one three-byte UTF-8 code point
val out = skip_capture().replace(TARGET, target)
val result = make_result_from_output(target, out, "", 0, 5, 900)
expect(result.passed).to_equal(0)
expect(result.failed).to_equal(0)
expect(result.skipped).to_equal(4)
expect(test_file_result_outcome_class(result)).to_equal("SKIP")
```

</details>

#### ignores prose headings while rejecting actual contradictory BDD summaries

- Distinguish ordinary words from anchored numeric BDD summaries
   - Expected: result.passed equals `0`
   - Expected: result.skipped equals `4`
   - Expected: test_file_result_outcome_class(result) equals `SKIP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BDD-EXPLICIT-SKIP-RESULT
step("Distinguish ordinary words from anchored numeric BDD summaries")
val out = "Skipped examples without failures\n" + skip_capture()
val result = map_skip(out, "", 0)
expect(result.passed).to_equal(0)
expect(result.skipped).to_equal(4)
expect(test_file_result_outcome_class(result)).to_equal("SKIP")
reject_skip(out + "1 example, 0 failures\n")
reject_skip(out + "0 examples, 0 failures\n")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 15 |
| Active scenarios | 15 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-BDD-EXPLICIT-SKIP-RESULT.`
- `REQ-BDD-EXPLICIT-SKIP-RESULT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e2316f3e6afebba453a6dc34f64342062f4f20d2de7c895a78e1a41bae0666f5`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e2316f3e6afebba453a6dc34f64342062f4f20d2de7c895a78e1a41bae0666f5`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e2316f3e6afebba453a6dc34f64342062f4f20d2de7c895a78e1a41bae0666f5`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **82/100**; effective score: **82/100**; blockers: **0**.

SSpec documentization score: 82/100
source: 01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl
mirror: doc/06_spec/01_unit/lib/test_runner/bdd_all_skipped_result_spec.md (current)
findings: 8 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=55 coverage=100 maintainability=55
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 14 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl:50:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'maps the actual immutable four-skip capture to SKIP not PASS' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl:63:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts dynamic expansion above the declared lower bound' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl:71:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'never converts nonzero or transport exit codes into skips' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/test_runner/bdd_all_skipped_result_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/lib/test_runner/bdd_all_skipped_result_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
