# Profile-switchable ordered-map operation counts

> For the collection owners of `src/lib/nogc_sync_mut/src/collections/ordered_map.spl`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Profile-switchable ordered-map operation counts

For the collection owners of `src/lib/nogc_sync_mut/src/collections/ordered_map.spl`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/collections/profile_switchable_ordered_operation_count_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
For the collection owners of `src/lib/nogc_sync_mut/src/collections/ordered_map.spl`.
Performance requirement REQ-PSC-008 asks for scaling evidence before production
readiness; this spec supplies the ordered representation part (NFR-PSC-002).

It inserts sorted integer keys into a production `OrderedMap` at 128, 256, 512
and 1024 entries. The update counter records equality and native-order
comparisons made by the real insertion and removal paths, and the lookup
counter uses the same search path as `get` and `contains_key`. At every size
it checks contents and length, a fixed logarithmic height limit, insertion
comparisons below four times that limit plus a constant, hit and miss
comparisons below twice that limit plus a constant, and removal comparisons
below six times that limit plus a constant. It removes and reinserts a key and
requires allocated node slots to stay at the prior peak live size.

## Operator workflow
Run `bin/simple test test/05_perf/collections/profile_switchable_ordered_operation_count_spec.spl`.
The result is accepted only from a qualified source-matched pure-Simple runtime;
the general collection benchmark scripts do not substitute for this spec.

## Compatibility and limitations
These are operation-count and node-slot bounds for the ordered representation
only. The slot check is an internal storage proxy and does not measure allocator
calls or retained bytes. Linear comparisons, hash probes, copied bytes, RSS,
warm latency and every target profile have separate gates. Both counters include
the constant-time native key validation checks.

## Verification guidance and troubleshooting
A failure means the tree height or a comparison count left its logarithmic
bound as the size doubled, a removed key was still found, or node slots grew
after a remove and reinsert. The height limit is the first value to read.

## Scenarios

### profile-switchable ordered-map operation counts

#### keeps lookup and update comparisons logarithmic as size doubles

- Insert n sorted keys and track the peak update comparisons
- Check length, node slots, logarithmic height and the comparison bounds
   - Expected: map.len() equals `size`
   - Expected: map.allocated_slots() equals `size`
   - Expected: map.get((size - 1) as i64) ?? -1 equals `size - 1`
- Remove the middle key, then reinsert a key and check node slots are reused
   - Expected: map.remove((size / 2) as i64) ?? -1 equals `size / 2`
   - Expected: map.len() equals `size - 1`
   - Expected: map.allocated_slots() equals `size - 1`
   - Expected: map.len() equals `size`
   - Expected: map.allocated_slots() equals `size`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-PSC-008: ordered map scaling is verified before production readiness
val sizes = [128, 256, 512, 1024]
val exclusive_height_limits = [13, 15, 17, 19]
for sample in 0..sizes.len():
    val size = sizes[sample]
    val height_limit = exclusive_height_limits[sample]
    step("Insert n sorted keys and track the peak update comparisons")
    var map: OrderedMap<i64, i64> = OrderedMap.new()
    var peak_insert_comparisons: i64 = 0
    for key in 0..size:
        expect(map.put(key as i64, key as i64)).to_be(true)
        val comparisons = map.update_comparisons()
        if comparisons > peak_insert_comparisons:
            peak_insert_comparisons = comparisons
    step("Check length, node slots, logarithmic height and the comparison bounds")
    expect(map.len()).to_equal(size)
    expect(map.allocated_slots()).to_equal(size)
    expect(map.tree_height()).to_be_less_than(height_limit)
    expect(peak_insert_comparisons).to_be_less_than(4 * height_limit + 3)
    expect(map.lookup_comparisons((size - 1) as i64)).to_be_less_than(2 * height_limit + 2)
    expect(map.lookup_comparisons(size as i64)).to_be_less_than(2 * height_limit + 2)
    expect(map.get((size - 1) as i64) ?? -1).to_equal(size - 1)
    expect(map.get(size as i64)).to_be_nil()
    step("Remove the middle key, then reinsert a key and check node slots are reused")
    expect(map.remove((size / 2) as i64) ?? -1).to_equal(size / 2)
    expect(map.update_comparisons()).to_be_less_than(6 * height_limit + 3)
    expect(map.contains_key((size / 2) as i64)).to_be(false)
    expect(map.len()).to_equal(size - 1)
    expect(map.allocated_slots()).to_equal(size - 1)
    expect(map.put(size as i64, size as i64)).to_be(true)
    expect(map.len()).to_equal(size)
    expect(map.allocated_slots()).to_equal(size)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-008`
- `REQ-PSC-008:`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e2125ff6d0eea80a4aab672ffb4d5430a8063ae29ba2233922a99ceaf9474910`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e2125ff6d0eea80a4aab672ffb4d5430a8063ae29ba2233922a99ceaf9474910`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e2125ff6d0eea80a4aab672ffb4d5430a8063ae29ba2233922a99ceaf9474910`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **96/100**; effective score: **96/100**; blockers: **0**.

SSpec documentization score: 96/100
source: 05_perf/collections/profile_switchable_ordered_operation_count_spec.spl
mirror: doc/06_spec/05_perf/collections/profile_switchable_ordered_operation_count_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=90 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
05_perf/collections/profile_switchable_ordered_operation_count_spec.spl:50:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps lookup and update comparisons logarithmic as size doubles' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/05_perf/collections/profile_switchable_ordered_operation_count_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
