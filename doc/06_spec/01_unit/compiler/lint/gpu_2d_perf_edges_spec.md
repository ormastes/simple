# G2DP: where the 2D/GPU per-frame cost lint must stay quiet, and how it parses

> The sibling spec proves the rule fires on the three measured shapes. A lint that

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 19 | 19 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G2DP: where the 2D/GPU per-frame cost lint must stay quiet, and how it parses

The sibling spec proves the rule fires on the three measured shapes. A lint that

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | doc/02_requirements/nfr/engine2d_vulkan_2d_perf.md NFR-2DP-001 |
| Plan | N/A |
| Design | doc/05_design/compiler/simd/simd_lint_design.md (line-oriented lint style) |
| Research | doc/01_research/local/2d_rendering_perf_dma_alignment_soa_async.md |
| Source | `test/01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The sibling spec proves the rule fires on the three measured shapes. A lint that
cries wolf gets switched off, so this spec pins the other half: the text shapes
that resemble a tuple-with-array return, an element copy or a 1x1 draw but are
not one, plus how the line walker opens and closes loops. Audience: compiler
tooling maintainers tuning the heuristics.

Each scenario feeds one signature, one assignment line or one small fixture to
the real parser helpers and states the exact verdict.

## Scenarios

### return type extraction

#### reads the type after the arrow for every function header kind

- fn, pub fn, me and an annotation prefix
   - Expected: _g2d_return_type("fn f() -> ([u8], i64):") equals `([u8], i64)`
   - Expected: _g2d_return_type("pub fn f() -> ([u8], i64):") equals `([u8], i64)`
   - Expected: _g2d_return_type("me f() -> ([u8], i64):") equals `([u8], i64)`
   - Expected: _g2d_return_type("@allow(gpu_2d_perf) fn f() -> ([u8], i64):") equals `([u8], i64)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
# oracle: a header may be fn, pub fn, me or an annotation line; all carry a return type
step("fn, pub fn, me and an annotation prefix")
expect(_g2d_return_type("fn f() -> ([u8], i64):")).to_equal("([u8], i64)")
expect(_g2d_return_type("pub fn f() -> ([u8], i64):")).to_equal("([u8], i64)")
expect(_g2d_return_type("me f() -> ([u8], i64):")).to_equal("([u8], i64)")
expect(_g2d_return_type("@allow(gpu_2d_perf) fn f() -> ([u8], i64):")).to_equal("([u8], i64)")
```

</details>

#### treats any line that merely starts with fn as a header

- Feed a header whose first token is fn( rather than fn
   - Expected: _g2d_return_type("fn(x) -> ([u8], i64)") equals `([u8], i64)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
# oracle: the guard is a prefix test, so `fn(` style text reaches the arrow search
step("Feed a header whose first token is fn( rather than fn ")
expect(_g2d_return_type("fn(x) -> ([u8], i64)")).to_equal("([u8], i64)")
```

</details>

#### returns empty for non-headers and for headers without an arrow

- a plain statement, a header with no return type
   - Expected: _g2d_return_type("val x = 1") equals ``
   - Expected: _g2d_return_type("fn f():") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("a plain statement, a header with no return type")
expect(_g2d_return_type("val x = 1")).to_equal("")
expect(_g2d_return_type("fn f():")).to_equal("")
```

</details>

#### strips every trailing colon and tolerates an empty type

- Strip a doubled colon, then a colon-only remainder
   - Expected: _g2d_return_type("fn f() -> i64::") equals `i64`
   - Expected: _g2d_return_type("fn f() -> :") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
# oracle: the colon loop must stop at an empty remainder instead of reading before the text
step("Strip a doubled colon, then a colon-only remainder")
expect(_g2d_return_type("fn f() -> i64::")).to_equal("i64")
expect(_g2d_return_type("fn f() -> :")).to_equal("")
```

</details>

### tuple-carries-array predicate

#### accepts only a closed tuple containing an array

- closed tuple with array, scalar tuple, bare array, unclosed tuple
   - Expected: _g2d_tuple_carries_array("([u32], i64)") is true
   - Expected: _g2d_tuple_carries_array("(i64, i64)") is false
   - Expected: _g2d_tuple_carries_array("[u32]") is false
   - Expected: _g2d_tuple_carries_array("([u32], i64") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("closed tuple with array, scalar tuple, bare array, unclosed tuple")
expect(_g2d_tuple_carries_array("([u32], i64)")).to_equal(true)
expect(_g2d_tuple_carries_array("(i64, i64)")).to_equal(false)
expect(_g2d_tuple_carries_array("[u32]")).to_equal(false)
expect(_g2d_tuple_carries_array("([u32], i64")).to_equal(false)
```

</details>

### copy-loop pair parser

#### reports the destination and source containers of a same-index copy

- Parse a plain and an offset-index copy
   - Expected: _g2d_copy_loop_pair("copy[i] = self.host_buf[i]") equals `copy = self.host_buf`
   - Expected: _g2d_copy_loop_pair("a[i + 1] = b[i + 1]") equals `a = b`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("Parse a plain and an offset-index copy")
expect(_g2d_copy_loop_pair("copy[i] = self.host_buf[i]")).to_equal("copy = self.host_buf")
expect(_g2d_copy_loop_pair("a[i + 1] = b[i + 1]")).to_equal("a = b")
```

</details>

#### returns empty when the line is not an element assignment

- no `] = `, a right side that is not an index, a right side with no bracket
   - Expected: _g2d_copy_loop_pair("val x = 1") equals ``
   - Expected: _g2d_copy_loop_pair("dst[i] = x + 1") equals ``
   - Expected: _g2d_copy_loop_pair("dst[i] = f(x)") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("no `] = `, a right side that is not an index, a right side with no bracket")
expect(_g2d_copy_loop_pair("val x = 1")).to_equal("")
expect(_g2d_copy_loop_pair("dst[i] = x + 1")).to_equal("")
expect(_g2d_copy_loop_pair("dst[i] = f(x)")).to_equal("")
```

</details>

#### returns empty when a bracket is missing on either side

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
# oracle: `x] = y]` satisfies the `] = ` and `]` tests but has no opening bracket on a side
expect(_g2d_copy_loop_pair("x] = y[i]")).to_equal("")
expect(_g2d_copy_loop_pair("x[i] = y]")).to_equal("")
```

</details>

#### returns empty when a container name is missing or both sides name the same one

- empty destination, empty source, in-place self copy
   - Expected: _g2d_copy_loop_pair("[i] = src[i]") equals ``
   - Expected: _g2d_copy_loop_pair("dst[i] = [i]") equals ``
   - Expected: _g2d_copy_loop_pair("a[i] = a[i]") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("empty destination, empty source, in-place self copy")
expect(_g2d_copy_loop_pair("[i] = src[i]")).to_equal("")
expect(_g2d_copy_loop_pair("dst[i] = [i]")).to_equal("")
expect(_g2d_copy_loop_pair("a[i] = a[i]")).to_equal("")
```

</details>

#### returns empty for an empty or differing index, and for a literal digit index

- empty index, different index, single-digit literal, multi-digit literal
   - Expected: _g2d_copy_loop_pair("dst[] = src[]") equals ``
   - Expected: _g2d_copy_loop_pair("dst[i] = src[j]") equals ``
   - Expected: _g2d_copy_loop_pair("dst[7] = src[7]") equals ``
   - Expected: _g2d_copy_loop_pair("dst[10] = src[10]") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("empty index, different index, single-digit literal, multi-digit literal")
expect(_g2d_copy_loop_pair("dst[] = src[]")).to_equal("")
expect(_g2d_copy_loop_pair("dst[i] = src[j]")).to_equal("")
expect(_g2d_copy_loop_pair("dst[7] = src[7]")).to_equal("")
expect(_g2d_copy_loop_pair("dst[10] = src[10]")).to_equal("")
```

</details>

#### still reports an index that sorts below the digits

- Parse negative and parenthesised indexes
   - Expected: _g2d_copy_loop_pair("dst[-1] = src[-1]") equals `dst = src`
   - Expected: _g2d_copy_loop_pair("dst[(i)] = src[(i)]") equals `dst = src`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
# oracle: only an index starting in 0..9 is treated as a constant; -1 and (i) are expressions
step("Parse negative and parenthesised indexes")
expect(_g2d_copy_loop_pair("dst[-1] = src[-1]")).to_equal("dst = src")
expect(_g2d_copy_loop_pair("dst[(i)] = src[(i)]")).to_equal("dst = src")
```

</details>

### indent and unit-draw helpers

#### counts leading spaces only

- indented text, unindented text, an all-space line, a tab
   - Expected: _g2d_indent("    x") equals `4`
   - Expected: _g2d_indent("x") equals `0`
   - Expected: _g2d_indent("   ") equals `3`
   - Expected: _g2d_indent("\tx") equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("indented text, unindented text, an all-space line, a tab")
# oracle: indent is the count of leading space characters only; a tab is not a space
expect(_g2d_indent("    x")).to_equal(4)
expect(_g2d_indent("x")).to_equal(0)
expect(_g2d_indent("   ")).to_equal(3)
expect(_g2d_indent("\tx")).to_equal(0)
```

</details>

#### recognises a 1x1 draw_rect_filled and nothing else

- the 1x1 form, a wider run, a different call with the same arguments
   - Expected: _g2d_is_unit_draw("core.draw_rect_filled(x, y, 1, 1, c)") is true
   - Expected: _g2d_is_unit_draw("core.draw_rect_filled(x, y, w, 1, c)") is false
   - Expected: _g2d_is_unit_draw("core.draw_pixel(x, y, 1, 1, c)") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("the 1x1 form, a wider run, a different call with the same arguments")
expect(_g2d_is_unit_draw("core.draw_rect_filled(x, y, 1, 1, c)")).to_equal(true)
expect(_g2d_is_unit_draw("core.draw_rect_filled(x, y, w, 1, c)")).to_equal(false)
expect(_g2d_is_unit_draw("core.draw_pixel(x, y, 1, 1, c)")).to_equal(false)
```

</details>

### line walker

#### ignores blank lines and comments

- Feed blanks and commented-out offending lines
   - Expected: lint_gpu_2d_perf_lines(LANE, lines).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("Feed blanks and commented-out offending lines")
val lines = ["", "# fn f() -> ([u8], i64):", "    ", "# dst[i] = src[i]"]
# oracle: blank lines and comments never open a loop or match a rule, so zero findings
expect(lint_gpu_2d_perf_lines(LANE, lines).len()).to_equal(0)
```

</details>

<details>
<summary>Advanced: flags a 1x1 draw in a for loop and stops flagging after the loop ends</summary>

#### flags a 1x1 draw in a for loop and stops flagging after the loop ends

- draw inside the for body, same draw after the dedent
   - Expected: gpu_2d_perf_codes(LANE, src) equals `["G2DP003"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("draw inside the for body, same draw after the dedent")
val src = "fn f(core: B, n: i32):\n    for i in 0..n:\n        core.draw_rect_filled(i, 0, 1, 1, 0)\n    core.draw_rect_filled(0, 0, 1, 1, 0)\n"
expect(gpu_2d_perf_codes(LANE, src)).to_equal(["G2DP003"])
```

</details>


</details>

<details>
<summary>Advanced: keeps the outer loop open across a nested loop</summary>

#### keeps the outer loop open across a nested loop

- Draw after an inner loop closes inside an outer while
   - Expected: gpu_2d_perf_codes(LANE, src) equals `["G2DP003"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
# oracle: the inner loop must not replace the outer indent, so a draw after the inner loop is still in the outer one
step("Draw after an inner loop closes inside an outer while")
val src = "fn f(core: B, n: i32):\n    while n > 0:\n        for j in 0..n:\n            pass\n        core.draw_rect_filled(0, 0, 1, 1, 0)\n"
expect(gpu_2d_perf_codes(LANE, src)).to_equal(["G2DP003"])
```

</details>


</details>

#### reports nothing for a header whose return type is a plain scalar

- scalar and bare-array return types reach the tuple predicate and are rejected
   - Expected: gpu_2d_perf_codes(LANE, "fn f() -> i64:\n") equals `[]`
   - Expected: gpu_2d_perf_codes(LANE, "fn f() -> [u32]:\n") equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("scalar and bare-array return types reach the tuple predicate and are rejected")
expect(gpu_2d_perf_codes(LANE, "fn f() -> i64:\n")).to_equal([])
expect(gpu_2d_perf_codes(LANE, "fn f() -> [u32]:\n")).to_equal([])
```

</details>

#### returns nothing outside the lane even for offending text

- same offending lines under a non-lane path
   - Expected: lint_gpu_2d_perf_lines("src/app/cli/main.spl", lines).len() equals `0`
   - Expected: gpu_2d_perf_in_scope("src/lib/common/ui/x.spl") is true
   - Expected: gpu_2d_perf_in_scope("src/lib/nogc_sync_mut/gpu/x.spl") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("same offending lines under a non-lane path")
val lines = ["fn f() -> ([u8], i64):", "dst[i] = src[i]"]
# oracle: scope gating returns before any line is read, so zero findings
expect(lint_gpu_2d_perf_lines("src/app/cli/main.spl", lines).len()).to_equal(0)
expect(gpu_2d_perf_in_scope("src/lib/common/ui/x.spl")).to_equal(true)
expect(gpu_2d_perf_in_scope("src/lib/nogc_sync_mut/gpu/x.spl")).to_equal(true)
```

</details>

#### reports the three codes with one-based line numbers

- one fixture that triggers G2DP001, G2DP002 and G2DP003
   - Expected: summary equals `["G2DP001@1", "G2DP002@3", "G2DP003@4"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NFR-2DP-001
step("one fixture that triggers G2DP001, G2DP002 and G2DP003")
val lines = ["fn f(c: B) -> ([u8], i64):", "    while true:", "        dst[i] = src[i]", "        c.draw_rect_filled(0, 0, 1, 1, 0)"]
val ws = lint_gpu_2d_perf_lines(LANE, lines)
var summary: [text] = []
for w in ws:
    summary.push("{w.code}@{w.line}")
expect(summary).to_equal(["G2DP001@1", "G2DP002@3", "G2DP003@4"])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 19 |
| Active scenarios | 19 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/nfr/engine2d_vulkan_2d_perf.md NFR-2DP-001`
- **Design:** `doc/05_design/compiler/simd/simd_lint_design.md (line-oriented lint style)`
- **Research:** `doc/01_research/local/2d_rendering_perf_dma_alignment_soa_async.md`


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f44ea5eca206077d06a751554703dc7101d38c055be0cd04738c7f06430d6d39`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f44ea5eca206077d06a751554703dc7101d38c055be0cd04738c7f06430d6d39`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f44ea5eca206077d06a751554703dc7101d38c055be0cd04738c7f06430d6d39`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **79/100**; effective score: **79/100**; blockers: **0**.

SSpec documentization score: 79/100
source: 01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/gpu_2d_perf_edges_spec.md (current)
findings: 10 blockers: 0
  narrative=100 structure=90 oracle=70
  traceability=80 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 6 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:30:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reads the type after the arrow for every function header kind' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:39:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'treats any line that merely starts with fn as a header' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:45:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns empty for non-headers and for headers without an arrow' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/gpu_2d_perf_edges_spec.spl:81:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'returns empty when a bracket is missing on either side' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/compiler/lint/gpu_2d_perf_edges_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/lint/gpu_2d_perf_edges_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
