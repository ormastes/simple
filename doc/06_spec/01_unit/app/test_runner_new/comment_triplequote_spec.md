# Comment triple quotes in source doctest extraction

> REQ-SOURCE-COMMENT-QUOTES-001 prevents comment text from changing actual docstring state or silently dropping source-doctest code. Canonical extraction must preserve multiline and paired-inline triple-quoted comment code, prose quotes and triple-slash fences, while retaining real docstring behavior.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Comment triple quotes in source doctest extraction

REQ-SOURCE-COMMENT-QUOTES-001 prevents comment text from changing actual docstring state or silently dropping source-doctest code. Canonical extraction must preserve multiline and paired-inline triple-quoted comment code, prose quotes and triple-slash fences, while retaining real docstring behavior.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/08_tracking/bug/source_comment_doctest_triple_quote_fence_omission_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/app/test_runner_new/comment_triplequote_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

REQ-SOURCE-COMMENT-QUOTES-001 prevents comment text from changing actual
docstring state or silently dropping source-doctest code. Canonical extraction
must preserve multiline and paired-inline triple-quoted comment code, prose
quotes and triple-slash fences, while retaining real docstring behavior.

## Purpose and audience

Source-test maintainers use five tiny physical files to verify the real
extract_doctests implementation. No parser implementation is copied into tests.

## Scope and requirements

Each fixture contains one intended runnable block. Tests require the exact
line, code and should_fail flag. Real function docstrings remain distinct from
comment-delimited code fences. Only the newly uncovered real mod line78 is
selected and recorded; old92/104 passed cases are never executed here.

## Preconditions

Run at repository root with the defining canonical Simple test-runner source.
All fixture files are tracked inside this worktree. No host tools or native
JIT qualification is needed for these parser-only criteria.

## Operator workflow

Run `simple test test/01_unit/app/test_runner_new/comment_triplequote_spec.spl --no-db --no-session-daemon --mode=interpreter`.
Five parent scenarios extract five real files. Each stores raw extracted code
and line metadata before checking exact bytes. Evidence uses
SIMPLE_COMMENT_EVIDENCE_DIR or build/verify/comment-triplequote.

## Expected outcome and evidence

Each fixture yields one code block at its authored fence line. Triple quotes
and the two-space inner string indentation survive exactly. Inline quoted
assignment lines are not skipped. The real docstring yields its original
assertion and excludes the surrounding docstring/function body.

## Examples

Comment multiline source retains val body followed by a triple-quoted string.
Inline source retains its entire triple-quoted assignment. Comment prose that
mentions a delimiter does not swallow the next runnable fence.

## Compatibility and limitations

This is extraction evidence, not a claim about native JIT, ABI or MC/DC.
The original mod owner first fence is a separate bounded execution receipt;
its exact code and real owner prefix must be used without rewriting.
No old green source examples or whole121source inventory are rerun.

## Failure and recovery

Preserve extracted bytes and metadata. A newly uncovered execution failure
must remain a real failure, not an automatic in-development classification.
Do not normalize away valid quote syntax or copy a simplified parser.

## Generation history

Authored2026-11-30 after the independent source-staging context repair landed.
Canonical documentization records the companion manual source provenance.

## Scenarios

### Comment triple quotes in canonical source extraction

#### preserves multiline string code and indentation in hash comments

- Extract the physical hash-comment multiline-string fixture exactly


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-COMMENT-QUOTES-001
step("Extract the physical hash-comment multiline-string fixture exactly")
val q = "\"\"\""
verify_quote_fixture_v1("comment_multiline", 1, "val body = " + q + "\n  hello\n" + q + "\nassert body.trim() == \"hello\"")
```

</details>

#### preserves a paired-inline triple-string assignment instead of skipping it

- Extract the complete inline triple-quoted assignment and assertion


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-COMMENT-QUOTES-001
step("Extract the complete inline triple-quoted assignment and assertion")
val q = "\"\"\""
verify_quote_fixture_v1("comment_inline", 1, "val body = " + q + "hello" + q + "\nassert body == \"hello\"")
```

</details>

#### keeps quote prose from hiding the following comment fence

- Ignore delimiter text in prose while selecting the following real fence


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-COMMENT-QUOTES-001
step("Ignore delimiter text in prose while selecting the following real fence")
verify_quote_fixture_v1("comment_prose", 2, "assert 2 + 3 == 5")
```

</details>

#### preserves multiline string code in triple-slash doc comments

- Extract triple-slash comment code without toggling real docstring state


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-COMMENT-QUOTES-001
step("Extract triple-slash comment code without toggling real docstring state")
val q = "\"\"\""
verify_quote_fixture_v1("slash_multiline", 1, "val body = " + q + "\n  hello\n" + q + "\nassert body.trim() == \"hello\"")
```

</details>

#### retains actual function-docstring extraction behavior

- Extract the real function-docstring assertion without its surrounding body


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SOURCE-COMMENT-QUOTES-001
step("Extract the real function-docstring assertion without its surrounding body")
verify_quote_fixture_v1("real_docstring", 3, "assert docstring_fixture(4) == 5")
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

- **Requirements:** `doc/08_tracking/bug/source_comment_doctest_triple_quote_fence_omission_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SOURCE-COMMENT-QUOTES-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `22a79513c0002c8175feff36723a98af77f961eb010972e59d04ef2c4d254e10`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `22a79513c0002c8175feff36723a98af77f961eb010972e59d04ef2c4d254e10`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `22a79513c0002c8175feff36723a98af77f961eb010972e59d04ef2c4d254e10`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/app/test_runner_new/comment_triplequote_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/comment_triplequote_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=75
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/comment_triplequote_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/app/test_runner_new/comment_triplequote_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/test_runner_new/comment_triplequote_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves multiline string code and indentation in hash comments' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/comment_triplequote_spec.spl:102:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves a paired-inline triple-string assignment instead of skipping it' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/test_runner_new/comment_triplequote_spec.spl:108:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps quote prose from hiding the following comment fence' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
