# missing_reserve_spec

> Executable specification of PERF-RESERVE-001 (`missing_reserve`), the lint for

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# missing_reserve_spec

Executable specification of PERF-RESERVE-001 (`missing_reserve`), the lint for

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/missing_reserve_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of PERF-RESERVE-001 (`missing_reserve`), the lint for
an array grown in a loop whose trip count is known, for compiler-tooling
maintainers. Scope: an array declared empty that a range or collection `for`
loop grows with an unconditional push, and the look-alikes that must stay
silent (unknown trip count, conditional push, early exit, an array that did
not start empty here). Out of scope: CLI level mapping and table registration.
## Operator workflow
Run: `<seed> test test/01_unit/compiler/lint/missing_reserve_spec.spl`. Each
scenario feeds a short source text to `check_missing_reserve` and asserts the
finding count, and for positives the code and line (the loop header).
## Compatibility and limitations
Line-based source pattern: a named iterable is assumed to be a sized
collection, `push` is assumed to be the array append, and aliasing is
unresolved; the message says so. The suggested fix,
`ArrayBuilder.with_capacity(n)` from std.nogc_sync_mut.src.array_builder, was
checked to run on the seed before it was named in the hint.
## Verification guidance and troubleshooting
A failure names one contract: a known-trip growth was missed, a loop whose
final size is not known fired, or the finding lost its code, line or
unresolved-facts note.

## Scenarios

### PERF-RESERVE-001 missing reserve

#### Reported shapes

#### reports an empty array grown once per range iteration

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a range loop that pushes one element per step
   - Expected: found.len() equals `1)  # oracle: one array, one loop`
   - Expected: found[0].code equals `"PERF-RESERVE-001")  # oracle: the rule's pinned code`
   - Expected: found[0].line_num equals `3)  # oracle: the finding points at the loop header`
   - Expected: found[0].message contains `unresolved`
   - Expected: found[0].hint contains `ArrayBuilder.with_capacity`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a range loop that pushes one element per step")
val found = check_missing_reserve(src(["fn squares(n: i64) -> [i64]:", "    var out: [i64] = []", "    for i in 0..n:", "        out.push(i * i)", "    out"]), "f.spl")
expect(found.len()).to_equal(1)  # oracle: one array, one loop
expect(found[0].code).to_equal("PERF-RESERVE-001")  # oracle: the rule's pinned code
expect(found[0].line_num).to_equal(3)  # oracle: the finding points at the loop header
expect(found[0].message.contains("unresolved")).to_equal(true)  # oracle: the source-pattern limits are stated
expect(found[0].hint.contains("ArrayBuilder.with_capacity")).to_equal(true)  # oracle: the fix names the capacity API
```

</details>

<details>
<summary>Advanced: reports collection loops and a loop still open at end of file, not nested-loop growth</summary>

#### reports collection loops and a loop still open at end of file, not nested-loop growth

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a collection loop holding an inner range loop, and a final loop that runs to end of file
   - Expected: n equals `2)  # oracle: a and c grow once per outermost iteration; b grows in a nested ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a collection loop holding an inner range loop, and a final loop that runs to end of file")
val n = found_in(["fn f(self, xs: [i64]):", "    var a = []", "    var b = []", "    var c = []", "    for x in self.items:", "        a.push(x)", "        a.push(x + 1)", "        for j in 0..=3:", "            b.push(j)", "    for x in xs:", "        c.push(x)", "        for y in xs:", "            print y"])
expect(n).to_equal(2)  # oracle: a and c grow once per outermost iteration; b grows in a nested loop whose total the rule does not track
```

</details>


</details>

<details>
<summary>Advanced: classifies declarations and loop headers</summary>

#### classifies declarations and loop headers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Check the empty-declaration and known-trip classifiers directly
   - Expected: missing_reserve_empty_decl("    var out = []") equals `"out")  # oracle: an untyped empty literal`
   - Expected: missing_reserve_empty_decl("val out = []") equals `"")  # oracle: a val cannot grow`
   - Expected: missing_reserve_empty_decl("var out = [1]") equals `"")  # oracle: not empty`
   - Expected: missing_reserve_known_trip("for x in f():") is false
   - Expected: missing_reserve_known_trip("for x in :") is false
   - Expected: missing_reserve_known_trip("for (a, b) zip:") is false
   - Expected: missing_reserve_known_trip("for x in xs") is false
   - Expected: missing_reserve_known_trip("while x:") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Check the empty-declaration and known-trip classifiers directly")
expect(missing_reserve_empty_decl("    var out = []")).to_equal("out")  # oracle: an untyped empty literal
expect(missing_reserve_empty_decl("val out = []")).to_equal("")  # oracle: a val cannot grow
expect(missing_reserve_empty_decl("var out = [1]")).to_equal("")  # oracle: not empty
expect(missing_reserve_known_trip("for x in f():")).to_equal(false)  # oracle: a call result has no visible size
expect(missing_reserve_known_trip("for x in :")).to_equal(false)  # oracle: no iterable
expect(missing_reserve_known_trip("for (a, b) zip:")).to_equal(false)  # oracle: no ` in `
expect(missing_reserve_known_trip("for x in xs")).to_equal(false)  # oracle: not a block header
expect(missing_reserve_known_trip("while x:")).to_equal(false)  # oracle: a while loop
```

</details>


</details>

#### Silent shapes

<details>
<summary>Advanced: stays silent when the final size is not known before the loop</summary>

#### stays silent when the final size is not known before the loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a while loop, a call-result loop and a conditional push
   - Expected: n equals `0)  # oracle: none of the three final sizes is known up front`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a while loop, a call-result loop and a conditional push")
val n = found_in(["fn f(xs: [i64]):", "    var a = []", "    var b = []", "    var c = []", "    while a.len() < 3:", "        a.push(1)", "    for x in make():", "        b.push(x)", "    for x in xs:", "        if x > 0:", "            c.push(x)"])
expect(n).to_equal(0)  # oracle: none of the three final sizes is known up front
```

</details>


</details>

<details>
<summary>Advanced: stays silent on loops with an early exit</summary>

#### stays silent on loops with an early exit

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed loops that break, continue, or return from an inner loop
   - Expected: n equals `0)  # oracle: an early exit makes the final size unknown`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed loops that break, continue, or return from an inner loop")
val n = found_in(["fn f(xs: [i64]) -> [i64]:", "    var a = []", "    var b = []", "    var c = []", "    for x in xs:", "        a.push(x)", "        if x > 9:", "            break", "    for x in xs:", "        b.push(x)", "        continue", "    for x in xs:", "        c.push(x)", "        for y in xs:", "            return c", "    var d = []", "    for x in xs:", "        d.push(x)", "        if x > 1:", "            return", "    c"])
expect(n).to_equal(0)  # oracle: an early exit makes the final size unknown
```

</details>


</details>

#### stays silent on one-line conditional pushes and one-line exits

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed pushes behind a one-line if or inside an expression, and loops left by one-line break, continue and return
   - Expected: n equals `0)  # oracle: either the push is conditional or the loop can end early`
- Check a later unconditional push in the same function is still reported
   - Expected: found_in(["fn f(xs: [i64]):", "    var a = []", "    for x in xs:", "        if x > 0: print x", "        a.push(x)"]) equals `1)  # oracle: a one-line if without an exit does not hide the push`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed pushes behind a one-line if or inside an expression, and loops left by one-line break, continue and return")
val n = found_in(["fn f(xs: [i64]) -> [i64]:", "    var a = []", "    var b = []", "    var c = []", "    var d = []", "    var e = []", "    var g = []", "    for x in xs:", "        if x > 0: a.push(x)", "        val k = keep(b.push(x))", "    for x in xs:", "        c.push(x)", "        if x > 9: break", "    for x in xs:", "        d.push(x)", "        if x < 0: continue", "    for x in xs:", "        e.push(x)", "        if x == 3: return", "    for x in xs:", "        g.push(x)", "        if x == 4:", "            print x", "        else: return g", "    g"])
expect(n).to_equal(0)  # oracle: either the push is conditional or the loop can end early
step("Check a later unconditional push in the same function is still reported")
expect(found_in(["fn f(xs: [i64]):", "    var a = []", "    for x in xs:", "        if x > 0: print x", "        a.push(x)"])).to_equal(1)  # oracle: a one-line if without an exit does not hide the push
```

</details>

<details>
<summary>Advanced: reports only a loop that starts its array from empty</summary>

#### reports only a loop that starts its array from empty

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed an array pushed before its loop, one fed by two loops in a row, and one extended first
   - Expected: n equals `1)  # oracle: only v's first loop starts from empty; w, u and v's second loop... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed an array pushed before its loop, one fed by two loops in a row, and one extended first")
val n = found_in(["fn f(xs: [i64], ys: [i64]):", "    var w = []", "    w.push(0)", "    for x in xs:", "        w.push(x)", "    var v = []", "    for x in xs:", "        v.push(x)", "    for y in ys:", "        v.push(y)", "    var u = []", "    u.extend(ys)", "    for x in xs:", "        u.push(x)"])
expect(n).to_equal(1)  # oracle: only v's first loop starts from empty; w, u and v's second loop do not
```

</details>


</details>

#### stays silent on arrays that did not start empty in this function

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed pushes to a parameter, a capacity builder, a loop-local array and another function's array
   - Expected: n equals `0)  # oracle: no pushed array was declared empty at this function's top level`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed pushes to a parameter, a capacity builder, a loop-local array and another function's array")
val n = found_in(["fn f(out: [i64], xs: [i64]):", "    var b = ArrayBuilder.with_capacity(xs.len())", "    for x in xs:", "        out.push(x)", "        b.push(x)", "        var tmp = []", "        tmp.push(x)", "        self.items.push(x)", "        print \"out.push(x)\"", "", "fn g(xs: [i64]):", "    for x in xs:", "        out.push(x)"])
expect(n).to_equal(0)  # oracle: no pushed array was declared empty at this function's top level
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-010`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ade84edd5059ad435c17eac05230b8f747a1cbb1281e97e088597ad6178b56e5`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ade84edd5059ad435c17eac05230b8f747a1cbb1281e97e088597ad6178b56e5`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ade84edd5059ad435c17eac05230b8f747a1cbb1281e97e088597ad6178b56e5`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/lint/missing_reserve_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/missing_reserve_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/missing_reserve_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/lint/missing_reserve_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
