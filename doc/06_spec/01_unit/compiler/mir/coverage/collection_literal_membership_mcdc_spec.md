# collection_literal_membership_mcdc_spec

> A membership test on a small dict literal can be lowered to a guarded linear scan, but

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_literal_membership_mcdc_spec

A membership test on a small dict literal can be lowered to a guarded linear scan, but

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/coverage/collection_literal_membership_mcdc_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
A membership test on a small dict literal can be lowered to a guarded linear scan, but
only when every key is a bounded integer literal, the probe is a 64-bit integer, the
target is admitted and the scratch budget fits. Otherwise the original runtime lookup is
kept and the reason is recorded. This spec decides the key rule directly and drives the
lowering from parsed source for each probe and key shape. Readers are MIR authors who
change the literal membership rewrite.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/mir/coverage/collection_literal_membership_mcdc_spec.spl
## Compatibility and limitations
Lowering diagnostics are not asserted: some Original-path sources report a lowering error
on the interpreter seed (the existing membership spec counts them); this spec reads only
the serialised MIR and the recorded plan report.
## Verification guidance and troubleshooting
A RED scenario prints the serialised MIR; look for typed_mir=consumed or typed_mir=original
and for the rejection reason in the plan report.

## Scenarios

### Literal dict key rule

#### admits up to eight bounded integer keys

- Offer empty, small, eight and nine entries
- Verify the size bound


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer empty, small, eight and nine entries")
var eight: [(HirExpr, HirExpr)] = []
for i in 0..8:
    eight.push(entry(int_key(i, None)))
var nine = eight
nine.push(entry(int_key(9, None)))
step("Verify the size bound")
expect(collection_literal_keys([])).to_be(true)
expect(collection_literal_keys([entry(int_key(1, None))])).to_be(true)
expect(collection_literal_keys(eight)).to_be(true)
expect(collection_literal_keys(nine)).to_be(false)  # oracle: more than eight entries are never scanned linearly
```

</details>

#### refuses out-of-range keys, foreign suffixes and non-literal keys

- Offer the range edges, an i64 suffix, a u8 suffix and a variable key
- Verify the 61-bit window and the suffix rule


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer the range edges, an i64 suffix, a u8 suffix and a variable key")
val low = -1152921504606846976
val high = 1152921504606846975
val variable = HirExpr(kind: HirExprKind.UnitLit, has_type_: true,
    type_: HirType(kind: HirTypeKind.Unit, span: Span.default()), span: Span.default())
step("Verify the 61-bit window and the suffix rule")
expect(collection_literal_keys([entry(int_key(low, None))])).to_be(true)
expect(collection_literal_keys([entry(int_key(high, None))])).to_be(true)
expect(collection_literal_keys([entry(int_key(low - 1, None))])).to_be(false)  # oracle: one below the 61-bit window
expect(collection_literal_keys([entry(int_key(high + 1, None))])).to_be(false)
expect(collection_literal_keys([entry(int_key(1, Some("i64")))])).to_be(true)
expect(collection_literal_keys([entry(int_key(1, Some("u8")))])).to_be(false)
expect(collection_literal_keys([entry(variable)])).to_be(false)
```

</details>

### Literal membership lowering

#### consumes a bounded scan for an integer parameter probe

- Lower a two-key dict probed by an i64 parameter within budget
- Verify the guarded scan and its report


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Lower a two-key dict probed by an i64 parameter within budget")
val mir = lowered("fn pick(key: i64) -> bool:\n    {1: 10, 2: 20}.contains_key(key)\n", 384)
step("Verify the guarded scan and its report")
expect(mir).to_contain("typed_mir=consumed")
expect(mir).to_contain("collection_linear")
expect(mir).to_contain("selected=linear")
```

</details>

#### keeps the original lookup when the budget, level or target does not admit the rewrite

- Lower the same source with a one-byte-short budget, no budget and level zero
- Verify the original runtime lookup is kept each time


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Lower the same source with a one-byte-short budget, no budget and level zero")
val source = "fn pick(key: i64) -> bool:\n    {1: 10, 2: 20}.contains_key(key)\n"
val short = lowered(source, 383)
val none = lowered(source, -1)
val level_zero = lowered(source, 1024, 0)
step("Verify the original runtime lookup is kept each time")
for mir in [short, none, level_zero]:
    expect(mir).to_contain("rt_dict_contains")
    expect(mir).to_contain("typed_mir=original")
```

</details>

#### keeps the original lookup for non-integer probes, text keys, large dicts and out-of-range keys

- Lower a text probe, text keys, a nine-entry dict and an oversize key
- Verify the original lookup each time


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Lower a text probe, text keys, a nine-entry dict and an oversize key")
val text_probe = lowered("fn pick(key: text) -> bool:\n    {1: 10}.contains_key(key)\n", 1024)
val text_keys = lowered("fn pick(key: text) -> bool:\n    {\"x\": 10}.contains_key(key)\n", 1024)
val big = lowered("fn pick(key: i64) -> bool:\n    {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0, 7: 0, 8: 0, 9: 0}.contains_key(key)\n", 4096)
val oversize = lowered("fn pick(key: i64) -> bool:\n    {2305843009213693952: 0}.contains_key(key)\n", 1024)
step("Verify the original lookup each time")
for mir in [text_probe, text_keys, big, oversize]:
    expect(mir.contains("typed_mir=consumed")).to_be(false)  # oracle: the guarded scan is never emitted for these shapes
```

</details>

#### does not consume a probe that is not a 64-bit integer

- Probe with a call returning text
- Verify the guarded scan is not emitted


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Probe with a call returning text")
val text_call = lowered("fn word() -> text:\n    \"a\"\nfn pick(a: i64) -> bool:\n    {1: 10}.contains_key(word())\n", 384)
step("Verify the guarded scan is not emitted")
expect(text_call.contains("typed_mir=consumed")).to_be(false)  # oracle: a non-integer probe never reaches the guarded scan
```

</details>

#### records each key and value shape in the plan site identity

- Lower a dict whose keys and values are literals, variables and calls
- Verify the site names the shapes it saw


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Lower a dict whose keys and values are literals, variables and calls")
val mir = lowered("fn five() -> i64:\n    5\nfn pick(a: i64, b: i64) -> bool:\n    {1: a, 2: five(), 3: b + 1}.contains_key(b)\n", 4096)
step("Verify the site names the shapes it saw")
expect(mir).to_contain("dict-membership")
expect(mir).to_contain("i64=1")
expect(mir).to_contain("var=a")
expect(mir).to_contain("call=five/argc=0")
expect(mir).to_contain("other")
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

- `REQ-PSC-005`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `01a353635ab65f1cb6ee2fd42a0e91ee450ed31b22182e43446b4ea790aaa1cf`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `01a353635ab65f1cb6ee2fd42a0e91ee450ed31b22182e43446b4ea790aaa1cf`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `01a353635ab65f1cb6ee2fd42a0e91ee450ed31b22182e43446b4ea790aaa1cf`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **94/100**; effective score: **94/100**; blockers: **0**.

SSpec documentization score: 94/100
source: 01_unit/compiler/mir/coverage/collection_literal_membership_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir/coverage/collection_literal_membership_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/mir/coverage/collection_literal_membership_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
doc/06_spec/01_unit/compiler/mir/coverage/collection_literal_membership_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/mir/coverage/collection_literal_membership_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
