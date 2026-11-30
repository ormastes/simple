# multiple_enumeration_spec

> Executable specification of PERF-ENUM-001 (`multiple_enumeration`), the lint

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# multiple_enumeration_spec

Executable specification of PERF-ENUM-001 (`multiple_enumeration`), the lint

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/multiple_enumeration_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of PERF-ENUM-001 (`multiple_enumeration`), the lint
for a deferred iterator/generator value enumerated more than once, for
compiler-tooling maintainers. Scope: a local bound to a std deferred producer
and consumed twice (`for .. in`, `iter_collect`, `take`), and the look-alikes
that must stay silent (an eager array iterated twice, a single consumption, a
re-binding between consumptions). Out of scope: CLI level mapping and table
registration.
## Operator workflow
Run: `<seed> test test/01_unit/compiler/lint/multiple_enumeration_spec.spl`.
Each scenario feeds a short source text to `check_multiple_enumeration` and
asserts the finding count, and for positives the code and line.
## Compatibility and limitations
Line-based source pattern: a binding is deferred when its line calls a
producer NAME, so a shadowing local function is reported; step-function cost
and effects are unresolved, and the message says so.
## Verification guidance and troubleshooting
A failure names one contract: a second pass over a deferred value was missed,
an eager or re-bound value fired, or the finding lost its code, line or the
unresolved-facts note.

## Scenarios

### PERF-ENUM-001 multiple enumeration

#### Reported shapes

<details>
<summary>Advanced: reports a generator iterated by two for loops</summary>

#### reports a generator iterated by two for loops

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a range generator consumed by two loops
   - Expected: found.len() equals `1)  # oracle: one finding on the second pass`
   - Expected: found[0].code equals `"PERF-ENUM-001")  # oracle: the rule's pinned code`
   - Expected: found[0].line_num equals `5)  # oracle: the second loop header is line five`
   - Expected: found[0].message contains `unresolved`
   - Expected: found[0].hint contains `iter_collect(seq)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a range generator consumed by two loops")
val found = check_multiple_enumeration(src(["fn f(n: i64):", "    val seq = generate_range(0, n)", "    for x in seq:", "        print x", "    for y in seq:", "        print y"]), "f.spl")
expect(found.len()).to_equal(1)  # oracle: one finding on the second pass
expect(found[0].code).to_equal("PERF-ENUM-001")  # oracle: the rule's pinned code
expect(found[0].line_num).to_equal(5)  # oracle: the second loop header is line five
expect(found[0].message.contains("unresolved")).to_equal(true)  # oracle: the source-pattern limits are stated
expect(found[0].hint.contains("iter_collect(seq)")).to_equal(true)  # oracle: the fix materialises once
```

</details>


</details>

#### reports iter_collect and take consumptions and every producer name

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a stepped iterator collected, taken and iterated, and a reassigned generator consumed twice
   - Expected: n equals `2)  # oracle: `it` reports once (on its second use), and the re-bound `g` rep... (full value in folded executable source)`
   - Expected: multiple_enumeration_producers().len() equals `7)  # oracle: seven std deferred producers`
   - Expected: multiple_enumeration_consumes("for x in seq:", "seq") is true
   - Expected: multiple_enumeration_consumes("take(seq)", "seq") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a stepped iterator collected, taken and iterated, and a reassigned generator consumed twice")
val n = found_in(["fn f():", "    val it = iter_from_function(0, step)", "    val e = take(xs, 2)", "    for z in xs:", "        print z", "    val a = iter_collect(it)", "    val b = take(it, 3)", "    for x in it:", "        print x", "    var g = generate_repeat(1)", "    g = iter_take(g, 2)", "    val c = iter_collect(g)", "    val d = iter_collect(g)"])
expect(n).to_equal(2)  # oracle: `it` reports once (on its second use), and the re-bound `g` reports once
expect(multiple_enumeration_producers().len()).to_equal(7)  # oracle: seven std deferred producers
expect(multiple_enumeration_consumes("for x in seq:", "seq")).to_equal(true)  # oracle: a for loop consumes
expect(multiple_enumeration_consumes("take(seq)", "seq")).to_equal(false)  # oracle: take without a count is not the std form
```

</details>

#### Silent shapes

#### stays silent on an eager array iterated twice and a deferred value consumed once

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed an array literal iterated twice and a generator collected once
   - Expected: n equals `0)  # oracle: stored elements are not recomputed, and g is consumed once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed an array literal iterated twice and a generator collected once")
val n = found_in(["fn f():", "    val xs = [1, 2, 3]", "    for x in xs:", "        print x", "    for x in xs:", "        print x", "    val g = generator(0, step)", "    val items = iter_collect(g)"])
expect(n).to_equal(0)  # oracle: stored elements are not recomputed, and g is consumed once
```

</details>

#### stays silent after a re-binding to an eager value and across functions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a generator re-bound to its collected array, then a same-named generator in another function
   - Expected: n equals `0)  # oracle: the second pass reads an eager array, and h never bound a defer... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a generator re-bound to its collected array, then a same-named generator in another function")
val n = found_in(["fn f():", "    var g = generator_from_step(0, step)", "    for x in g:", "        print x", "    g = iter_collect(generator_from_coroutine(co))", "    g = [1]", "    for x in g:", "        print x", "fn h():", "    for x in g:", "        print x", "    print \"for x in g:\""])
expect(n).to_equal(0)  # oracle: the second pass reads an eager array, and h never bound a deferred g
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


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-010`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `be1ff749c91ccc04e2d3a0ceace633b96df33f3289f3f9c72af290e5e3151c12`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `be1ff749c91ccc04e2d3a0ceace633b96df33f3289f3f9c72af290e5e3151c12`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `be1ff749c91ccc04e2d3a0ceace633b96df33f3289f3f9c72af290e5e3151c12`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/lint/multiple_enumeration_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/multiple_enumeration_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/multiple_enumeration_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/lint/multiple_enumeration_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
