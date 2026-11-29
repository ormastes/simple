# Profile-switchable linear lookup operation counts

> For the collection owners of the adaptive set and map containers under

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Profile-switchable linear lookup operation counts

For the collection owners of the adaptive set and map containers under

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/collections/profile_switchable_linear_operation_count_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
For the collection owners of the adaptive set and map containers under
`src/lib/nogc_sync_mut/src/collections`. Performance requirement REQ-PSC-008
asks for scaling evidence before production readiness; this spec supplies the
linear lookup part (NFR-PSC-002).

It forces linear storage separately for the text set, text map, generic map and
delegated generic set. At 32, 64, 128 and 256 entries it checks that an empty
miss makes zero equality checks, a hit on the last inserted key and a miss each
make exactly n, and a hit on the first key makes one. It also checks
membership, returned map values and length so the counters cannot pass while
the lookup result is wrong. The counter is updated by the production lookup
path and resets on each lookup.

## Operator workflow
Run `bin/simple test test/05_perf/collections/profile_switchable_linear_operation_count_spec.spl`.

## Compatibility and limitations
It measures equality calls on linear lookups only, not insertion or removal
comparisons, hash probes, ordered operations, allocation, copied bytes, RSS,
warm latency or target-profile behavior. Those remain separate gates before
NFR-PSC-002 or NFR-PSC-005 can pass. Tagged in-development, so no performance
PASS is claimed until an admitted source-matched pure-Simple runtime has run it.

## Verification guidance and troubleshooting
A failure means a linear lookup compared more keys than the container holds,
the counter did not reset between lookups, or a lookup returned a wrong
result. The scenario name states which container family broke.

## Scenarios

### profile-switchable linear lookup operation counts

#### compares at most n text-set keys at n, 2n, 4n, and 8n

- Force linear storage on a fresh container and check an empty miss compares nothing
   - Expected: set.linear_lookup_comparisons() equals `0)  # oracle: an empty container holds no keys, so a miss makes no equality c... (full value in folded executable source)`
- Insert n distinct keys
- Look up the last key, an absent key and the first key and read the comparison counter
   - Expected: set.len() equals `size`
   - Expected: set.linear_lookup_comparisons() equals `size`
   - Expected: set.linear_lookup_comparisons() equals `size`
   - Expected: set.linear_lookup_comparisons() equals `1)  # oracle: the first inserted key is at slot 0, so a linear scan stops aft... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-PSC-008: linear lookup scaling is verified before production readiness
step("Force linear storage on a fresh container and check an empty miss compares nothing")
for size in [32, 64, 128, 256]:
    var set = AdaptiveTextSet.new()
    set.set_attribute(AdaptiveSetAttribute.Linear)
    expect(set.contains("absent")).to_be(false)
    expect(set.linear_lookup_comparisons()).to_equal(0)  # oracle: an empty container holds no keys, so a miss makes no equality checks
    step("Insert n distinct keys")
    for key in 0..size:
        set.insert("key-{key}")
    val last = size - 1
    step("Look up the last key, an absent key and the first key and read the comparison counter")
    expect(set.len()).to_equal(size)
    expect(set.contains("key-{last}")).to_be(true)
    expect(set.linear_lookup_comparisons()).to_equal(size)
    expect(set.contains("absent")).to_be(false)
    expect(set.linear_lookup_comparisons()).to_equal(size)
    expect(set.contains("key-0")).to_be(true)
    expect(set.linear_lookup_comparisons()).to_equal(1)  # oracle: the first inserted key is at slot 0, so a linear scan stops after one equality check
```

</details>

#### compares at most n text-map keys at n, 2n, 4n, and 8n

- Force linear storage on a fresh container and check an empty miss compares nothing
   - Expected: map.linear_lookup_comparisons() equals `0)  # oracle: an empty container holds no keys, so a miss makes no equality c... (full value in folded executable source)`
- Insert n distinct keys
- Look up the last key, an absent key and the first key and read the comparison counter
   - Expected: map.len() equals `size`
   - Expected: map.get("key-{last}") ?? "" equals `value-{last}`
   - Expected: map.linear_lookup_comparisons() equals `size`
   - Expected: map.linear_lookup_comparisons() equals `size`
   - Expected: map.linear_lookup_comparisons() equals `1)  # oracle: the first inserted key is at slot 0, so a linear scan stops aft... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-PSC-008: linear lookup scaling is verified before production readiness
step("Force linear storage on a fresh container and check an empty miss compares nothing")
for size in [32, 64, 128, 256]:
    var map = AdaptiveTextMap.new()
    map.set_attribute(AdaptiveSetAttribute.Linear)
    expect(map.get("absent")).to_be_nil()
    expect(map.linear_lookup_comparisons()).to_equal(0)  # oracle: an empty container holds no keys, so a miss makes no equality checks
    step("Insert n distinct keys")
    for key in 0..size:
        map.put("key-{key}", "value-{key}")
    val last = size - 1
    step("Look up the last key, an absent key and the first key and read the comparison counter")
    expect(map.len()).to_equal(size)
    expect(map.get("key-{last}") ?? "").to_equal("value-{last}")
    expect(map.linear_lookup_comparisons()).to_equal(size)
    expect(map.get("absent")).to_be_nil()
    expect(map.linear_lookup_comparisons()).to_equal(size)
    expect(map.contains_key("key-0")).to_be(true)
    expect(map.linear_lookup_comparisons()).to_equal(1)  # oracle: the first inserted key is at slot 0, so a linear scan stops after one equality check
```

</details>

#### compares at most n generic-map keys at n, 2n, 4n, and 8n

- Force linear storage on a fresh container and check an empty miss compares nothing
   - Expected: map.linear_lookup_comparisons() equals `0)  # oracle: an empty container holds no keys, so a miss makes no equality c... (full value in folded executable source)`
- Insert n distinct keys
- Look up the last key, an absent key and the first key and read the comparison counter
   - Expected: map.len() equals `size`
   - Expected: map.get((size - 1) as i64) ?? -1 equals `size - 1`
   - Expected: map.linear_lookup_comparisons() equals `size`
   - Expected: map.linear_lookup_comparisons() equals `size`
   - Expected: map.linear_lookup_comparisons() equals `1)  # oracle: the first inserted key is at slot 0, so a linear scan stops aft... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-PSC-008: linear lookup scaling is verified before production readiness
step("Force linear storage on a fresh container and check an empty miss compares nothing")
for size in [32, 64, 128, 256]:
    var map: AdaptiveMap<i64, i64> = AdaptiveMap.new()
    map.set_attribute(AdaptiveSetAttribute.Linear)
    expect(map.get(-1)).to_be_nil()
    expect(map.linear_lookup_comparisons()).to_equal(0)  # oracle: an empty container holds no keys, so a miss makes no equality checks
    step("Insert n distinct keys")
    for key in 0..size:
        map.put(key as i64, key as i64)
    step("Look up the last key, an absent key and the first key and read the comparison counter")
    expect(map.len()).to_equal(size)
    expect(map.get((size - 1) as i64) ?? -1).to_equal(size - 1)
    expect(map.linear_lookup_comparisons()).to_equal(size)
    expect(map.contains_key(-1)).to_be(false)
    expect(map.linear_lookup_comparisons()).to_equal(size)
    expect(map.contains_key(0)).to_be(true)
    expect(map.linear_lookup_comparisons()).to_equal(1)  # oracle: the first inserted key is at slot 0, so a linear scan stops after one equality check
```

</details>

#### counts delegated generic-set comparisons once per key

- Force linear storage on a fresh container and check an empty miss compares nothing
   - Expected: set.linear_lookup_comparisons() equals `0)  # oracle: an empty container holds no keys, so a miss makes no equality c... (full value in folded executable source)`
- Insert n distinct keys
- Look up the last key, an absent key and the first key and read the comparison counter
   - Expected: set.len() equals `size`
   - Expected: set.linear_lookup_comparisons() equals `size`
   - Expected: set.linear_lookup_comparisons() equals `size`
   - Expected: set.linear_lookup_comparisons() equals `1)  # oracle: the first inserted key is at slot 0, so a linear scan stops aft... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-PSC-008: linear lookup scaling is verified before production readiness
step("Force linear storage on a fresh container and check an empty miss compares nothing")
for size in [32, 64, 128, 256]:
    var set: AdaptiveSet<i64> = AdaptiveSet.new()
    set.set_attribute(AdaptiveSetAttribute.Linear)
    expect(set.contains(-1)).to_be(false)
    expect(set.linear_lookup_comparisons()).to_equal(0)  # oracle: an empty container holds no keys, so a miss makes no equality checks
    step("Insert n distinct keys")
    for key in 0..size:
        set.insert(key as i64)
    step("Look up the last key, an absent key and the first key and read the comparison counter")
    expect(set.len()).to_equal(size)
    expect(set.contains((size - 1) as i64)).to_be(true)
    expect(set.linear_lookup_comparisons()).to_equal(size)
    expect(set.contains(-1)).to_be(false)
    expect(set.linear_lookup_comparisons()).to_equal(size)
    expect(set.contains(0)).to_be(true)
    expect(set.linear_lookup_comparisons()).to_equal(1)  # oracle: the first inserted key is at slot 0, so a linear scan stops after one equality check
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

- `REQ-PSC-008`
- `REQ-PSC-008:`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `08c6daa7f919b67b1dbd7a7e09ede6c7638980aeb4d686402ff9785576d7cd47`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `08c6daa7f919b67b1dbd7a7e09ede6c7638980aeb4d686402ff9785576d7cd47`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `08c6daa7f919b67b1dbd7a7e09ede6c7638980aeb4d686402ff9785576d7cd47`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 05_perf/collections/profile_switchable_linear_operation_count_spec.spl
mirror: doc/06_spec/05_perf/collections/profile_switchable_linear_operation_count_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
05_perf/collections/profile_switchable_linear_operation_count_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'compares at most n text-set keys at n, 2n, 4n, and 8n' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
05_perf/collections/profile_switchable_linear_operation_count_spec.spl:75:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'compares at most n text-map keys at n, 2n, 4n, and 8n' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
05_perf/collections/profile_switchable_linear_operation_count_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'compares at most n generic-map keys at n, 2n, 4n, and 8n' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/05_perf/collections/profile_switchable_linear_operation_count_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
