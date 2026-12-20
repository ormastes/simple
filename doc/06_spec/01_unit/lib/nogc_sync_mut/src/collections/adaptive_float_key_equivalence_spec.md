# adaptive_float_key_equivalence_spec

> Executable contract that float keys keep IEEE equality semantics inside the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_float_key_equivalence_spec

Executable contract that float keys keep IEEE equality semantics inside the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_float_key_equivalence_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract that float keys keep IEEE equality semantics inside the
adaptive containers: positive and negative zero are equal keys, hash to the
same value, and replace each other consistently in linear, hash and ordered
maps. It is written for the adaptive-collection maintainers who own
`src/lib/nogc_sync_mut/src/collections/adaptive_map.spl` and the float hash
implementation.
Requirement: REQ-PSC-002 (runtime equivalence across representations).
## Operator workflow
Run: bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_float_key_equivalence_spec.spl
Keys are built from raw bit patterns (`f32_from_bits`, `f64_from_bits`) so the
sign of zero is explicit and independent of literal parsing.
## Compatibility and limitations
The spec carries the in-development tag: it tracks the merge fallout recorded in
doc/08_tracking/bug/pr1870_pr1830_unreviewed_merge_fallout_2026-09-28.md and is
skipped in whole-suite runs. Only signed zero is pinned here; NaN keys and other
float edge cases are not covered.
## Verification guidance and troubleshooting
A failing hash comparison means the float hash distinguishes the two zeros. A
failing replacement scenario means one representation treats negative and
positive zero as distinct keys, leaving two entries or keeping the wrong key
bits after the replacement.

## Scenarios

### adaptive float keys preserve equality and replacement semantics

#### hashes equal positive and negative zeros identically

- Build positive and negative zero in f32 and f64 from their raw bit patterns
- Verify the equal zeros compare equal and hash to the same value
   - Expected: positive_f32.hash() equals `negative_f32.hash()`
   - Expected: positive_f64.hash() equals `negative_f64.hash()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Build positive and negative zero in f32 and f64 from their raw bit patterns")
val positive_f32 = f32_from_bits(0u32)
val negative_f32 = f32_from_bits(0x80000000u32)
val positive_f64 = f64_from_bits(0u64)
val negative_f64 = f64_from_bits(0x8000000000000000u64)
step("Verify the equal zeros compare equal and hash to the same value")
expect(positive_f32 == negative_f32).to_be(true)
expect(positive_f64 == negative_f64).to_be(true)
expect(positive_f32.hash()).to_equal(negative_f32.hash())
expect(positive_f64.hash()).to_equal(negative_f64.hash())
```

</details>

#### replaces an equal key consistently in linear, hash, and ordered maps

- Put negative zero and then positive zero into a map under each of the three representations
- Verify the second put replaces the first so one entry remains with the original key bits
   - Expected: map.len() equals `1)  # oracle: -0.0 and +0.0 are equal keys, so the second put replaces the fi... (full value in folded executable source)`
   - Expected: map.get(negative_zero) ?? "" equals `positive`
   - Expected: entries.len() equals `1)  # oracle: -0.0 and +0.0 are equal keys, so the second put replaces the fi... (full value in folded executable source)`
   - Expected: f64_to_bits(entries[0].key) equals `0u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
val negative_zero = f64_from_bits(0x8000000000000000u64)
val positive_zero = f64_from_bits(0u64)
var map: AdaptiveMap<f64, text> = AdaptiveMap.new()
step("Put negative zero and then positive zero into a map under each of the three representations")
for algorithm in [AdaptiveSetAttribute.Linear, AdaptiveSetAttribute.Hash, AdaptiveSetAttribute.Ordered]:
    map.clear()
    map.set_attribute(algorithm)
    expect(map.put(negative_zero, "negative")).to_be(true)
    expect(map.put(positive_zero, "positive")).to_be(false)
    step("Verify the second put replaces the first so one entry remains with the original key bits")
    expect(map.len()).to_equal(1)  # oracle: -0.0 and +0.0 are equal keys, so the second put replaces the first and one entry remains
    expect(map.get(negative_zero) ?? "").to_equal("positive")
    val entries = map.entries()
    expect(entries.len()).to_equal(1)  # oracle: -0.0 and +0.0 are equal keys, so the second put replaces the first and one entry remains
    expect(f64_to_bits(entries[0].key)).to_equal(0u64)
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

- `REQ-PSC-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `3cc86778b105ba69775a0e922388277f5eff5884739e6e03d7a9b214e78d651a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `3cc86778b105ba69775a0e922388277f5eff5884739e6e03d7a9b214e78d651a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `3cc86778b105ba69775a0e922388277f5eff5884739e6e03d7a9b214e78d651a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/lib/nogc_sync_mut/src/collections/adaptive_float_key_equivalence_spec.spl
mirror: src/collections/adaptive_float_key_equivalence_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=80 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/adaptive_float_key_equivalence_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/adaptive_float_key_equivalence_spec.spl:41:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'hashes equal positive and negative zeros identically' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
src/collections/adaptive_float_key_equivalence_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'replaces an equal key consistently in linear, hash, and ordered maps' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
