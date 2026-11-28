# PERF-SCAN: where the detector must stay quiet, and the level switch

> The sibling spec shows the lint firing on the shapes it was written for. A perf

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 23 | 23 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# PERF-SCAN: where the detector must stay quiet, and the level switch

The sibling spec shows the lint firing on the shapes it was written for. A perf

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The sibling spec shows the lint firing on the shapes it was written for. A perf
lint that cries wolf gets disabled, so this spec pins the other side: the text
shapes that look like a slice comparison but are not one (a one-character test,
a literal bound, a string or comment that merely contains the text), how the
loop state machine opens, closes and resets, and how the
`SIMPLE_LINT_LINEAR_SCAN` switch maps onto `off`, `warning` and `error`.

Audience: compiler-tooling maintainers tuning the heuristics. Each scenario
feeds one source line or one small fixture and states the expected verdict.

## Scenarios

### slice comparison shapes

#### flags a slice compared on either side of the operator

- recv[a:b] == x, x == recv[a:b], and !=
   - Expected: slice_compared_for_equality("if s[i:i + n] == sub:") is true
   - Expected: slice_compared_for_equality("if sub == s[i:i + n]:") is true
   - Expected: slice_compared_for_equality("if s[i:j] != other:") is true
   - Expected: slice_compared_for_equality("if f(x)[i:j] == other:") is true
   - Expected: slice_compared_for_equality("if grid[r][i:j] == other:") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-LINT-PERF-SCAN
step("recv[a:b] == x, x == recv[a:b], and !=")
expect(slice_compared_for_equality("if s[i:i + n] == sub:")).to_equal(true)
expect(slice_compared_for_equality("if sub == s[i:i + n]:")).to_equal(true)
expect(slice_compared_for_equality("if s[i:j] != other:")).to_equal(true)
expect(slice_compared_for_equality("if f(x)[i:j] == other:")).to_equal(true)
expect(slice_compared_for_equality("if grid[r][i:j] == other:")).to_equal(true)
```

</details>

#### does not flag a one-character test against a one-character literal

- an escape counts as one character
   - Expected: slice_compared_for_equality("if s[i:i + 1] == \"\\n\":") is false
   - Expected: slice_compared_for_equality("if \"\\n\" == s[i:i + 1]:") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("if s[i:i + 1] == \"*\":")).to_equal(false)
expect(slice_compared_for_equality("if \"*\" == s[i:i + 1]:")).to_equal(false)
expect(slice_compared_for_equality("if s[i:i + 1] == '*':")).to_equal(false)
step("an escape counts as one character")
expect(slice_compared_for_equality("if s[i:i + 1] == \"\\n\":")).to_equal(false)
expect(slice_compared_for_equality("if \"\\n\" == s[i:i + 1]:")).to_equal(false)
```

</details>

#### still flags a one-wide slice compared with something longer or non-literal

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("if s[i:i + 1] == \"ab\":")).to_equal(true)
expect(slice_compared_for_equality("if s[i:i + 1] == other:")).to_equal(true)
expect(slice_compared_for_equality("if \"ab\" == s[i:i + 1]:")).to_equal(true)
expect(slice_compared_for_equality("if other == s[i:i + 1]:")).to_equal(true)
```

</details>

#### ignores lines that only look like a slice comparison

- literal bounds, no colon, no comparison, comparison inside text or after a comment
   - Expected: slice_compared_for_equality("if s[2:5] == x:") is false
   - Expected: slice_compared_for_equality("if s[i] == x:") is false
   - Expected: slice_compared_for_equality("val t = s[i:j]") is false
   - Expected: slice_compared_for_equality("val t = \"s[i:j] == x\"") is false
   - Expected: slice_compared_for_equality("val t = 'a[i:j] == x'") is false
   - Expected: slice_compared_for_equality("val t = 1 # s[i:j] == x") is false
   - Expected: slice_compared_for_equality("if [i:j] == x:") is false
   - Expected: slice_compared_for_equality("if s[i:j == x:") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("literal bounds, no colon, no comparison, comparison inside text or after a comment")
expect(slice_compared_for_equality("if s[2:5] == x:")).to_equal(false)
expect(slice_compared_for_equality("if s[i] == x:")).to_equal(false)
expect(slice_compared_for_equality("val t = s[i:j]")).to_equal(false)
expect(slice_compared_for_equality("val t = \"s[i:j] == x\"")).to_equal(false)
expect(slice_compared_for_equality("val t = 'a[i:j] == x'")).to_equal(false)
expect(slice_compared_for_equality("val t = 1 # s[i:j] == x")).to_equal(false)
expect(slice_compared_for_equality("if [i:j] == x:")).to_equal(false)
expect(slice_compared_for_equality("if s[i:j == x:")).to_equal(false)
```

</details>

#### reads past escapes and quotes inside a string before the slice

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("val a = \"q\\\"uote\" + s[i:j] == t")).to_equal(true)
expect(slice_compared_for_equality("val a = \"x\\\\\" + s[i:j] == t")).to_equal(true)
expect(slice_compared_for_equality("if s[\"a:b\" + i:j] == t:")).to_equal(true)
expect(slice_compared_for_equality("if s[\"a\\\"b\" + i:j] == t:")).to_equal(true)
```

</details>

#### treats a call or index result as a receiver but a bare bracket as a list literal

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("val a = [x:y] == z")).to_equal(false)
expect(slice_compared_for_equality("if m[k][i:j] == t:")).to_equal(true)
expect(slice_compared_for_equality("if s[(i):(j)] == t:")).to_equal(true)
```

</details>

### loop state machine

<details>
<summary>Advanced: flags a scan in a for body and not before or after the loop</summary>

#### flags a scan in a for body and not before or after the loop

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(xs, ys):\n    ys.contains(1)\n    for x in xs:\n        ys.contains(x)\n    ys.contains(2)\n"
expect(codes(src)).to_equal(["PERF-SCAN-001@4"])
```

</details>


</details>

<details>
<summary>Advanced: tracks nesting: a scan after the inner loop is still inside the outer loop</summary>

#### tracks nesting: a scan after the inner loop is still inside the outer loop

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(xs, ys):\n    for x in xs:\n        for y in ys:\n            pass\n        ys.index_of(x)\n    ys.index_of(1)\n"
expect(codes(src)).to_equal(["PERF-SCAN-001@5"])
```

</details>


</details>

#### resets at every function header kind

- a loop left open in one function must not capture calls in the next
   - Expected: codes(src) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("a loop left open in one function must not capture calls in the next")
for header in ["fn g():", "me g():", "pub fn g():"]:
    val src = "fn f(xs, ys):\n    for x in xs:\n        pass\n" + header + "\n        ys.contains(1)\n"
    expect(codes(src)).to_equal([])
```

</details>

<details>
<summary>Advanced: ignores blank and comment lines inside a loop body</summary>

#### ignores blank and comment lines inside a loop body

- a scan after the blank line and the comment is still inside the loop, and the comment itself is not reported
   - Expected: codes(src) equals `["PERF-SCAN-001@5"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("a scan after the blank line and the comment is still inside the loop, and the comment itself is not reported")
val src = "fn f(xs, ys):\n    for x in xs:\n\n        # ys.contains(x)\n        ys.contains(x)\n"
expect(codes(src)).to_equal(["PERF-SCAN-001@5"])
```

</details>


</details>

<details>
<summary>Advanced: reports a while loop whose condition compares a slice, once per header</summary>

#### reports a while loop whose condition compares a slice, once per header

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(s, n, sub):\n    while s[i:i + n] == sub:\n        i = i + 1\n"
expect(codes(src)).to_equal(["PERF-SCAN-002@2"])
```

</details>


</details>

#### does not report a slice comparison in a for header, but does inside a body

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val header = "fn f(s, n, sub):\n    for i in 0..n:\n        pass\n"
expect(codes(header)).to_equal([])
val body = "fn f(s, n, sub):\n    for i in 0..n:\n        if s[i:i + n] == sub:\n            return i\n"
expect(codes(body)).to_equal(["PERF-SCAN-002@3"])
```

</details>

#### reports one finding per line even when several primitives appear

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = "fn f(xs):\n    for x in xs:\n        xs.contains(x) and xs.index_of(x)\n"
expect(codes(src)).to_equal(["PERF-SCAN-001@3"])
```

</details>

#### knows every primitive it claims to detect

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for p in linear_scan_primitives():
    val src = "fn f(xs):\n    for x in xs:\n        val a = xs" + (if p.starts_with("."): p else: "." + p) + "\n"
    expect(codes(src).len()).to_equal(1)
```

</details>

### level switch

#### maps every spelling of the switch and defaults to warning

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(linear_scan_lint_mode(Some("off"))).to_equal("off")
expect(linear_scan_lint_mode(Some(" ALLOW "))).to_equal("off")
expect(linear_scan_lint_mode(Some("0"))).to_equal("off")
expect(linear_scan_lint_mode(Some("error"))).to_equal("error")
expect(linear_scan_lint_mode(Some("Deny"))).to_equal("error")
expect(linear_scan_lint_mode(Some("warning"))).to_equal("warning")
expect(linear_scan_lint_mode(Some("loud"))).to_equal("warning")
expect(linear_scan_lint_mode(None)).to_equal("warning")
```

</details>

#### skips the scan when off and raises the level when error

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val unit = LintUnit(path: "t.spl", content: "fn f(xs):\n    for x in xs:\n        xs.contains(x)\n")
expect(linear_scan_findings_for_mode("off", unit).len()).to_equal(0)
val warn = linear_scan_findings_for_mode("warning", unit)
expect(warn.len()).to_equal(1)
expect(warn[0].level == StaticLintLevel.Warn).to_equal(true)
val deny = linear_scan_findings_for_mode("error", unit)
expect(deny[0].level == StaticLintLevel.Deny).to_equal(true)
```

</details>

<details>
<summary>Advanced: exposes itself as the linear_scan_in_loop rule</summary>

#### exposes itself as the linear_scan_in_loop rule

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(linear_scan_in_loop_lint_rule().rule_id).to_equal("linear_scan_in_loop")
```

</details>


</details>

### line edges and character classes

#### recognizes upper-case, underscore and other bytes around a receiver

- identifier bytes before the bracket decide whether it indexes something
   - Expected: slice_compared_for_equality("if Buf_1[i:j] == x:") is true
   - Expected: slice_compared_for_equality("if }[i:j] == x:") is false
   - Expected: slice_compared_for_equality("if s[I:J] == x:") is true
   - Expected: slice_compared_for_equality("if s[_a:b] == x:") is true
   - Expected: slice_compared_for_equality("if s[a:|] == x:") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("identifier bytes before the bracket decide whether it indexes something")
expect(slice_compared_for_equality("if Buf_1[i:j] == x:")).to_equal(true)
expect(slice_compared_for_equality("if }[i:j] == x:")).to_equal(false)
expect(slice_compared_for_equality("if s[I:J] == x:")).to_equal(true)
expect(slice_compared_for_equality("if s[_a:b] == x:")).to_equal(true)
expect(slice_compared_for_equality("if s[a:|] == x:")).to_equal(true)
```

</details>

#### handles a slice that starts or ends the line

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("s[i:j] + z")).to_equal(false)
expect(slice_compared_for_equality("abc[i:j] + z")).to_equal(false)
expect(slice_compared_for_equality("== s[i:j]")).to_equal(true)
expect(slice_compared_for_equality("s[i:j] == ")).to_equal(true)
expect(slice_compared_for_equality("[i:j] == x")).to_equal(false)
expect(slice_compared_for_equality("x == obj.s[i:j]")).to_equal(true)
```

</details>

#### handles truncated literals next to a one-wide slice

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("if s[i:i + 1] == \"a")).to_equal(true)
expect(slice_compared_for_equality("if s[i:i + 1] == \"\n")).to_equal(true)
expect(slice_compared_for_equality("\"\" == s[i:i + 1]")).to_equal(true)
```

</details>

#### handles nested brackets, extra colons and an open lower bound

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("if s[a[0]:j] == t:")).to_equal(true)
expect(slice_compared_for_equality("if s[(a:b)] == t:")).to_equal(false)
expect(slice_compared_for_equality("if s[a:b:c] == t:")).to_equal(true)
expect(slice_compared_for_equality("if s[:j] == t:")).to_equal(true)
expect(slice_compared_for_equality("if s[:j + 1] == \"a\":")).to_equal(true)
```

</details>

### receiver and literal endings

#### accepts an upper-case or underscore byte right before the bracket

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("if BUF[i:j] == x:")).to_equal(true)
expect(slice_compared_for_equality("if buf_[i:j] == x:")).to_equal(true)
```

</details>

#### flags a slice compared with a longer literal on the left, and an empty-string prefix

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(slice_compared_for_equality("\"abc\" == s[i:i + 1]")).to_equal(true)
expect(slice_compared_for_equality("x\"\" == s[i:i + 1]")).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 23 |
| Active scenarios | 23 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-LINT-PERF-SCAN`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e7ef7ff4b39bfa46d7be579db202b2272102ce889e16c49330e3a90eb3898034`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e7ef7ff4b39bfa46d7be579db202b2272102ce889e16c49330e3a90eb3898034`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e7ef7ff4b39bfa46d7be579db202b2272102ce889e16c49330e3a90eb3898034`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **78/100**; effective score: **78/100**; blockers: **0**.

SSpec documentization score: 78/100
source: 01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/linear_scan_in_loop_edges_spec.md (current)
findings: 12 blockers: 0
  narrative=100 structure=60 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 3 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:31:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'flags a slice compared on either side of the operator' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:40:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not flag a one-character test against a one-character literal' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:48:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'still flags a one-wide slice compared with something longer or non-literal' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'ignores lines that only look like a slice comparison' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:65:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'reads past escapes and quotes inside a string before the slice' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:71:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'treats a call or index result as a receiver but a bare bracket as a list literal' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/linear_scan_in_loop_edges_spec.spl:77:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'flags a scan in a for body and not before or after the loop' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/compiler/lint/linear_scan_in_loop_edges_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/lint/linear_scan_in_loop_edges_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
