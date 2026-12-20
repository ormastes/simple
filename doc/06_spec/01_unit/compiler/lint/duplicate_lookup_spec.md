# duplicate_lookup_spec

> Executable specification of PERF-LOOKUP-001 (`duplicate_lookup`), the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# duplicate_lookup_spec

Executable specification of PERF-LOOKUP-001 (`duplicate_lookup`), the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/duplicate_lookup_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of PERF-LOOKUP-001 (`duplicate_lookup`), the
duplicate associative lookup lint, for compiler-tooling maintainers. Scope:
a membership probe followed by a read of the same key, two reads of the same
key, and the look-alikes that must stay silent (probe then write, a lookup
after the receiver or key changed, a read after the probe's block closed).
Out of scope: CLI level mapping and table registration.
## Operator workflow
Run: `<seed> test test/01_unit/compiler/lint/duplicate_lookup_spec.spl`. Each
scenario feeds a short source text to `check_duplicate_lookup` and asserts the
finding count, and for positives the code and line.
## Compatibility and limitations
Line-based source pattern: receiver and key are compared as text. The
receiver's type (an array `contains(v)` then `xs[v]` is a different key
space), lookup effects and aliasing are unresolved, and the message says so.
A probe and a read on the SAME line are not paired.
## Verification guidance and troubleshooting
A failure names one contract: a repeated lookup was missed, a probe-then-write
or an invalidated pair fired, or the finding lost its code, line or the
unresolved-facts note.

## Scenarios

### PERF-LOOKUP-001 duplicate lookup

#### Reported shapes

#### reports has(k) followed by d[k] inside the probe's branch

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed the probe-then-index idiom
   - Expected: found.len() equals `1)  # oracle: one second lookup`
   - Expected: found[0].code equals `"PERF-LOOKUP-001")  # oracle: the rule's pinned code`
   - Expected: found[0].line_num equals `3)  # oracle: the read sits on the third line`
   - Expected: found[0].message contains `unresolved`
   - Expected: found[0].hint contains `d.get(k)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed the probe-then-index idiom")
val found = check_duplicate_lookup(src(["fn f(d: Dict<text, i64>, k: text) -> i64:", "    if d.has(k):", "        return d[k]", "    0"]), "f.spl")
expect(found.len()).to_equal(1)  # oracle: one second lookup
expect(found[0].code).to_equal("PERF-LOOKUP-001")  # oracle: the rule's pinned code
expect(found[0].line_num).to_equal(3)  # oracle: the read sits on the third line
expect(found[0].message.contains("unresolved")).to_equal(true)  # oracle: the source-pattern limits are stated
expect(found[0].hint.contains("d.get(k)")).to_equal(true)  # oracle: the fix names the single lookup
```

</details>

#### reports each probe spelling followed by get(), and two get() reads

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed contains_key, has_key and contains probes, a guard-return probe, and two gets
   - Expected: n equals `4)  # oracle: three probe-then-read pairs and one get-then-get pair`
   - Expected: duplicate_lookup_probe_names().len() equals `4)  # oracle: four probe spellings`
   - Expected: duplicate_lookup_mutator_names().len() equals `4)  # oracle: four mutating methods invalidate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed contains_key, has_key and contains probes, a guard-return probe, and two gets")
val n = found_in(["fn f(self, m: Dict<text, i64>, k: text):", "    if m.contains_key(k):", "        val a = m.get(k)", "    if self.m.has_key(k):", "        val b = self.m.get(k)", "    if not m.contains(k):", "        return", "    val c = m[k]", "fn g(m: Dict<text, i64>, k: text):", "    val x = m.get(k)", "    tmp = 3", "    val y = m.get(k)"])
expect(n).to_equal(4)  # oracle: three probe-then-read pairs and one get-then-get pair
expect(duplicate_lookup_probe_names().len()).to_equal(4)  # oracle: four probe spellings
expect(duplicate_lookup_mutator_names().len()).to_equal(4)  # oracle: four mutating methods invalidate
```

</details>

#### Silent shapes

#### stays silent on probe-then-write and on a first-and-only lookup

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed the probe-then-insert idiom and a lone get
   - Expected: n equals `0)  # oracle: the write is not a second read, and the other keys differ`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed the probe-then-insert idiom and a lone get")
val n = found_in(["fn f(d: Dict<text, i64>, k: text):", "    if not d.has(k):", "        d[k] = 0", "    val v = d.get(other)", "    val u = d.get(k3)", "    val w = d[k2] == 1"])
expect(n).to_equal(0)  # oracle: the write is not a second read, and the other keys differ
```

</details>

#### stays silent after the receiver is mutated or the key is re-bound

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed probes separated from their read by insert, remove, set, clear, a write, a reassignment and a key change
   - Expected: n equals `0)  # oracle: each read may see different contents than its probe`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed probes separated from their read by insert, remove, set, clear, a write, a reassignment and a key change")
val n = found_in(["fn f(d: Dict<text, i64>, k: text):", "    if d.has(k):", "        d.insert(k, 1)", "        val a = d[k]", "    if d.has(k):", "        d = {{}}", "        val b = d[k]", "    if d.has(k):", "        d[j] = 2", "        val c = d.get(k)", "    if d.has(k):", "        k = next(k)", "        val e = d[k]", "    if d.has(k):", "        var d = load()", "        val g = d[k]"])
expect(n).to_equal(0)  # oracle: each read may see different contents than its probe
```

</details>

#### stays silent once the probe's block has closed and across functions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed a probe inside a nested branch and a read after the branch, then a read in another function
   - Expected: n equals `0)  # oracle: the probe's block closed before the read`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed a probe inside a nested branch and a read after the branch, then a read in another function")
val n = found_in(["fn f(d: Dict<text, i64>, k: text, flag: bool):", "    if flag:", "        val p = d.has(k)", "    val q = d[k]", "fn g(d: Dict<text, i64>, k: text):", "    val r = d[k]"])
expect(n).to_equal(0)  # oracle: the probe's block closed before the read
```

</details>

#### stays silent on lookups in strings, comments, field chains and unclosed calls

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Feed probes and reads that are not real code lookups
   - Expected: n equals `0)  # oracle: none of these is a probe followed by a same-key read`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Feed probes and reads that are not real code lookups")
val n = found_in(["fn f(d: Dict<text, i64>, k: text):", "    print \"d.has(k) d[k]\"", "    # d.has(k)", "    val a = d[k]", "    if d.has(k):", "        val z = d[", "        val b = x.d[k]", "    val c = (", "        d.has(", "    val e = .has(k)"])
expect(n).to_equal(0)  # oracle: none of these is a probe followed by a same-key read
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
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

- Canonical SPipe generation for source `6fa1cad676c561548d6970f423318ec163cf3a86a4472c65819c87807803332c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `6fa1cad676c561548d6970f423318ec163cf3a86a4472c65819c87807803332c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `6fa1cad676c561548d6970f423318ec163cf3a86a4472c65819c87807803332c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/lint/duplicate_lookup_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/duplicate_lookup_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/duplicate_lookup_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/lint/duplicate_lookup_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
