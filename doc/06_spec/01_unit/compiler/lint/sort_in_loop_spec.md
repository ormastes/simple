# sort_in_loop_spec

> Executable specification of COLL013 (`sort_in_loop`), the sort-inside-a-loop

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sort_in_loop_spec

Executable specification of COLL013 (`sort_in_loop`), the sort-inside-a-loop

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/sort_in_loop_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of COLL013 (`sort_in_loop`), the sort-inside-a-loop
perf lint, for compiler-tooling maintainers. Scope: which sort calls inside a
`for` / `while` body are reported, and the look-alikes that must stay silent
(a sort outside a loop, a sort of per-iteration data declared in the loop,
text in a string or a comment). Out of scope: the CLI level mapping and the
static-table registration, which `static_rule_dispatch_identity_spec` pins.
## Operator workflow
Run: `<seed> test test/01_unit/compiler/lint/sort_in_loop_spec.spl`. Each
scenario feeds a short source text to `check_sort_in_loop` and asserts the
finding count, and for positives the code and line.
## Compatibility and limitations
Line-based source pattern, no types: the receiver's type, whether the loop
mutates it between sorts, the comparator's effects and aliasing are
unresolved, and every finding message says so.
## Verification guidance and troubleshooting
A failure names one contract: a sort in a loop was missed (count 0), a sort of
loop-local data or a sort outside any loop fired (count above 0), or the
finding lost its code, line or unresolved-facts note.

## Scenarios

### COLL013 sort inside a loop

#### Reported shapes

#### reports sorting a long-lived array on every iteration

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a loop that inserts and re-sorts a parameter each step
   - Expected: found.len() equals `1)  # oracle: one sort call inside the loop`
   - Expected: found[0].code equals `"COLL013")  # oracle: the rule's pinned code`
   - Expected: found[0].line_num equals `4)  # oracle: the sort sits on the fourth line`
- Check the finding names the receiver and what is unresolved
   - Expected: found[0].message contains ``sorted``
   - Expected: found[0].message contains `unresolved`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a loop that inserts and re-sorts a parameter each step")
val found = check_sort_in_loop(src(["fn add_all(sorted: [i64], xs: [i64]):", "    for x in xs:", "        sorted.push(x)", "        sorted.sort()"]), "f.spl")
expect(found.len()).to_equal(1)  # oracle: one sort call inside the loop
expect(found[0].code).to_equal("COLL013")  # oracle: the rule's pinned code
expect(found[0].line_num).to_equal(4)  # oracle: the sort sits on the fourth line
step("Check the finding names the receiver and what is unresolved")
expect(found[0].message.contains("`sorted`")).to_equal(true)  # oracle: the receiver is named
expect(found[0].message.contains("unresolved")).to_equal(true)  # oracle: the source-pattern limits are stated
```

</details>

<details>
<summary>Advanced: reports every sort method name, in while loops and nested loops</summary>

#### reports every sort method name, in while loops and nested loops

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed sort, sorted, sort_by and sort_by_key calls under while and nested for loops
   - Expected: found.len() equals `4)  # oracle: four sorts, each inside a loop body`
   - Expected: sort_in_loop_method_names().len() equals `4)  # oracle: the rule matches exactly the four spellings`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed sort, sorted, sort_by and sort_by_key calls under while and nested for loops")
val found = check_sort_in_loop(src(["fn f(self, xs: [i64]):", "    while self.dirty:", "        self.items.sort()", "        val ys = xs.sorted()", "    for a in xs:", "        for b in xs:", "            xs.sort_by(\\p, q: p < q)", "        xs.sort_by_key(\\p: p)"]), "f.spl")
expect(found.len()).to_equal(4)  # oracle: four sorts, each inside a loop body
expect(sort_in_loop_method_names().len()).to_equal(4)  # oracle: the rule matches exactly the four spellings
```

</details>


</details>

#### Silent shapes

<details>
<summary>Advanced: stays silent on a sort outside any loop and after the loop closes</summary>

#### stays silent on a sort outside any loop and after the loop closes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a function that sorts once before and once after its loop
   - Expected: found.len() equals `0)  # oracle: each sort runs once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a function that sorts once before and once after its loop")
val found = check_sort_in_loop(src(["fn f(xs: [i64]):", "    xs.sort()", "    for x in xs:", "        print x", "    xs.sort()"]), "f.spl")
expect(found.len()).to_equal(0)  # oracle: each sort runs once
```

</details>


</details>

<details>
<summary>Advanced: stays silent on a sort of data declared inside the loop</summary>

#### stays silent on a sort of data declared inside the loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed loops that sort a row declared in the same or an enclosing loop body
   - Expected: found.len() equals `0)  # oracle: fresh per-iteration data must be sorted per iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed loops that sort a row declared in the same or an enclosing loop body")
val found = check_sort_in_loop(src(["fn f(rows: [[i64]]):", "    for r in rows:", "        var row = r", "        row.sort()", "        for c in r:", "            row.sort()"]), "f.spl")
expect(found.len()).to_equal(0)  # oracle: fresh per-iteration data must be sorted per iteration
```

</details>


</details>

<details>
<summary>Advanced: stays silent on a sort of the loop's own bound names</summary>

#### stays silent on a sort of the loop's own bound names

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed loops that sort the element they bind, including a tuple binding
   - Expected: found.len() equals `1)  # oracle: each bound element is fresh per iteration; only the outer `rows... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed loops that sort the element they bind, including a tuple binding")
val found = check_sort_in_loop(src(["fn f(rows: [[i64]], pairs: [([i64], [i64])]):", "    for row in rows:", "        row.sort()", "    for (k, v) in pairs:", "        v.sort()", "        k.sort()", "    for ever:", "        rows.sort()"]), "f.spl")
expect(found.len()).to_equal(1)  # oracle: each bound element is fresh per iteration; only the outer `rows` sort repeats
```

</details>


</details>

<details>
<summary>Advanced: forgets loop-local names once their loop closes</summary>

#### forgets loop-local names once their loop closes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed loop-local row and cell values, then sorts of same-named parameters after their loops close
   - Expected: found.len() equals `2)  # oracle: both sorts reach a parameter once the loop that declared the lo... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed loop-local row and cell values, then sorts of same-named parameters after their loops close")
val found = check_sort_in_loop(src(["fn f(rows: [[i64]], row: [i64], cell: [i64]):", "    for r in rows:", "        var row = r", "    for r in rows:", "        row.sort()", "        for c in r:", "            var cell = c", "        cell.sort()"]), "f.spl")
expect(found.len()).to_equal(2)  # oracle: both sorts reach a parameter once the loop that declared the local has closed
```

</details>


</details>

#### stays silent on sort text in strings and comments, and resets at function headers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a loop whose sort appears only in a literal and a comment, then a new function
   - Expected: found.len() equals `0)  # oracle: no code sort inside a loop, and g's sort is outside any loop`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a loop whose sort appears only in a literal and a comment, then a new function")
val found = check_sort_in_loop(src(["fn f(xs: [i64]):", "    for x in xs:", "        print \"xs.sort()\"", "        # xs.sort()", "", "        .sort()", "fn g(xs: [i64]):", "    xs.sort()"]), "f.spl")
expect(found.len()).to_equal(0)  # oracle: no code sort inside a loop, and g's sort is outside any loop
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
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

- Canonical SPipe generation for source `dcb8a5bb4232cea159042806ce4386a98397252ef1bacc2d6ba9bf8c0be0d0d5`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `dcb8a5bb4232cea159042806ce4386a98397252ef1bacc2d6ba9bf8c0be0d0d5`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `dcb8a5bb4232cea159042806ce4386a98397252ef1bacc2d6ba9bf8c0be0d0d5`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/lint/sort_in_loop_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/sort_in_loop_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/sort_in_loop_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/lint/sort_in_loop_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
