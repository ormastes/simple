# Parser: array and dict literals accept an unbounded number of elements

> Executable spec of the self-hosted parser's array and dict literal parsing, for

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Parser: array and dict literals accept an unbounded number of elements

Executable spec of the self-hosted parser's array and dict literal parsing, for

## At a Glance

| Field | Value |
|-------|-------|
| Category | Syntax / Self-hosted frontend parity |
| Status | Active |
| Source | `test/01_unit/compiler/parser/large_collection_literal_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Executable spec of the self-hosted parser's array and dict literal parsing, for
the compiler engineers who own
`src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl`. It pins that a
literal is no longer capped at 10000 commas: a 10050-element array and a
10050-pair dict, spelled out in this file, must parse and keep every element
and pair, including those past the old bound.

## Operator workflow

1. Run `simple test test/01_unit/compiler/parser/large_collection_literal_spec.spl`.
2. The two fixtures (`BIG_ARRAY`, `BIG_DICT`) are parsed when the spec file is
   loaded, so a regression can also surface as a parse error naming the comma
   at the old bound. Both scenarios must pass.

## Compatibility and limitations

Covers the self-hosted frontend only; seed parser parity is the subject of the
bug record named in the manual below. The bound was on commas, not elements, so
the accepted size differed by one depending on a trailing comma.

## Verification guidance and troubleshooting

A length failure means elements were dropped at the old bound. A value failure
at index 10000 or later means elements past the bound were parsed into the
wrong slot. A load-time `expected ]` error means the literal cap is back.

## Scenarios

### large collection literals

#### keeps every element of an array literal past the old comma bound

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the length and the elements around the old 10000-comma bound from the parsed array literal
   - Expected: BIG_ARRAY.len() equals `10050)  # oracle: the fixture spells exactly 10050 elements, 50 past the old ... (full value in folded executable source)`
   - Expected: BIG_ARRAY[0] equals `0)  # oracle: each element holds its own index, so index 0 holds 0`
   - Expected: BIG_ARRAY[10000] equals `10000)  # oracle: each element holds its own index, and index 10000 sits on t... (full value in folded executable source)`
   - Expected: BIG_ARRAY[10001] equals `10001)  # oracle: index 10001 lies past the old bound and still holds its own... (full value in folded executable source)`
   - Expected: BIG_ARRAY[10049] equals `10049)  # oracle: the last fixture index, 10049, holds its own index`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("Read the length and the elements around the old 10000-comma bound from the parsed array literal")
expect(BIG_ARRAY.len()).to_equal(10050)  # oracle: the fixture spells exactly 10050 elements, 50 past the old 10000-comma bound
expect(BIG_ARRAY[0]).to_equal(0)  # oracle: each element holds its own index, so index 0 holds 0
expect(BIG_ARRAY[10000]).to_equal(10000)  # oracle: each element holds its own index, and index 10000 sits on the old bound
expect(BIG_ARRAY[10001]).to_equal(10001)  # oracle: index 10001 lies past the old bound and still holds its own index
expect(BIG_ARRAY[10049]).to_equal(10049)  # oracle: the last fixture index, 10049, holds its own index
```

</details>

#### keeps every pair of a dict literal past the old comma bound

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the key count and the values around the old 10000-comma bound from the parsed dict literal
   - Expected: BIG_DICT.keys().len() equals `10050)  # oracle: the fixture spells exactly 10050 pairs, 50 past the old 100... (full value in folded executable source)`
   - Expected: BIG_DICT[0] equals `0)  # oracle: key k maps to 2k, so key 0 maps to 0`
   - Expected: BIG_DICT[10000] equals `20000)  # oracle: key 10000 maps to 2 * 10000`
   - Expected: BIG_DICT[10001] equals `20002)  # oracle: key 10001 maps to 2 * 10001, past the old bound`
   - Expected: BIG_DICT[10049] equals `20098)  # oracle: the last fixture key, 10049, maps to 2 * 10049`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("Read the key count and the values around the old 10000-comma bound from the parsed dict literal")
expect(BIG_DICT.keys().len()).to_equal(10050)  # oracle: the fixture spells exactly 10050 pairs, 50 past the old 10000-comma bound
expect(BIG_DICT[0]).to_equal(0)  # oracle: key k maps to 2k, so key 0 maps to 0
expect(BIG_DICT[10000]).to_equal(20000)  # oracle: key 10000 maps to 2 * 10000
expect(BIG_DICT[10001]).to_equal(20002)  # oracle: key 10001 maps to 2 * 10001, past the old bound
expect(BIG_DICT[10049]).to_equal(20098)  # oracle: the last fixture key, 10049, maps to 2 * 10049
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-COMPILER`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9b701fd9996c73f3178881d95d872f7396fe9f18b753e2fb1f81ee7de19dc021`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9b701fd9996c73f3178881d95d872f7396fe9f18b753e2fb1f81ee7de19dc021`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9b701fd9996c73f3178881d95d872f7396fe9f18b753e2fb1f81ee7de19dc021`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/parser/large_collection_literal_spec.spl
mirror: doc/06_spec/01_unit/compiler/parser/large_collection_literal_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/parser/large_collection_literal_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
