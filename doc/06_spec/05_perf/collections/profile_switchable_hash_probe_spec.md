# Profile-switchable hash probe counts

> For the collection owners of the adaptive set and map containers under

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Profile-switchable hash probe counts

For the collection owners of the adaptive set and map containers under

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/collections/profile_switchable_hash_probe_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
For the collection owners of the adaptive set and map containers under
`src/lib/nogc_sync_mut/src/collections` and of the bounded capture in
`sffi/collection_capture.spl`. Performance requirement REQ-PSC-008 asks for
scaling evidence before production readiness; this spec supplies the hash
probe part (NFR-PSC-002 and NFR-PSC-003).

At 32, 64, 128 and 256 entries it forces hash storage in the text set, text
map, generic map and delegated generic set. Each container gets a distinct
`ast://` site and runs n successful plus n unsuccessful lookups. It checks the
results and that the captured per-site `lookup_count` is exactly 2n, the probe
total lies from 2n through 16n, and collisions do not exceed probes.

## Operator workflow
Run `bin/simple test test/05_perf/collections/profile_switchable_hash_probe_spec.spl`.
The metric rows come from the existing bounded execution-owned capture path.

## Compatibility and limitations
The upper probe bound is a fixture-specific scaling guard for these keys, not a
deterministic worst-case guarantee for hash tables. The spec does not measure
insertion or removal probes, allocations, copied bytes, RSS, warm latency or
adversarial collision distributions. Robust and critical policies must keep
rejecting unbounded hash selection independently. Tagged in-development, so
no performance PASS is claimed until an admitted source-matched pure-Simple
runtime has run it.

## Verification guidance and troubleshooting
A failure means a hash container returned a wrong membership result or a false
positive, the captured lookup count differs from 2n, or probes or collisions
left their bound. Read the captured site rows for the failing size first.

## Scenarios

### profile-switchable hash probe counts

#### records bounded probes and collisions at n, 2n, 4n, and 8n

- Configure a policy that allows hash storage
- Build four containers forced to hash storage at distinct sites
   - Expected: text_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: text_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: generic_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: generic_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
- Run n successful and n unsuccessful lookups on every container
   - Expected: text_set_hits equals `size`
   - Expected: text_map_hits equals `size`
   - Expected: generic_map_hits equals `size`
   - Expected: generic_set_hits equals `size`
   - Expected: false_positives equals `0)  # oracle: every probed key was absent, so no lookup may report membership`
- Finish the capture and check lookup, probe and collision rows for each site


<details>
<summary>Executable SSpec</summary>

Runnable source: 66 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-PSC-008: hash probe scaling is verified before production readiness
val target = "x86_64-v3"
step("Configure a policy that allows hash storage")
val policy = AdaptiveSetProfile(
    linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
for size in [32, 64, 128, 256]:
    expect(collection_capture_begin(target)).to_be(true)
    val text_set_site = "ast://perf/hash/text-set/{size}#stable"
    val text_map_site = "ast://perf/hash/text-map/{size}#stable"
    val generic_map_site = "ast://perf/hash/generic-map/{size}#stable"
    val generic_set_site = "ast://perf/hash/generic-set/{size}#stable"
    step("Build four containers forced to hash storage at distinct sites")
    var text_set = AdaptiveTextSet.with_site_and_target(policy, text_set_site, target)
    var text_map = AdaptiveTextMap.with_site_and_target(policy, text_map_site, target)
    var generic_map: AdaptiveMap<i64, i64> = AdaptiveMap.with_site_and_target(
        policy, generic_map_site, target)
    var generic_set: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(
        policy, generic_set_site, target)
    text_set.set_attribute(AdaptiveSetAttribute.Hash)
    text_map.set_attribute(AdaptiveSetAttribute.Hash)
    generic_map.set_attribute(AdaptiveSetAttribute.Hash)
    generic_set.set_attribute(AdaptiveSetAttribute.Hash)
    for key in 0..size:
        text_set.insert("key-{key}")
        text_map.put("key-{key}", "value-{key}")
        generic_map.put(key as i64, key as i64)
        generic_set.insert(key as i64)
    expect(text_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
    expect(text_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
    expect(generic_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
    expect(generic_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
    step("Run n successful and n unsuccessful lookups on every container")
    var text_set_hits: i64 = 0
    var text_map_hits: i64 = 0
    var generic_map_hits: i64 = 0
    var generic_set_hits: i64 = 0
    var false_positives: i64 = 0
    for key in 0..size:
        if text_set.contains("key-{key}"):
            text_set_hits = text_set_hits + 1
        if text_map.get("key-{key}") != nil:
            text_map_hits = text_map_hits + 1
        if generic_map.contains_key(key as i64):
            generic_map_hits = generic_map_hits + 1
        if generic_set.contains(key as i64):
            generic_set_hits = generic_set_hits + 1
        if text_set.contains("missing-{key}"):
            false_positives = false_positives + 1
        if text_map.contains_key("missing-{key}"):
            false_positives = false_positives + 1
        if generic_map.contains_key((size + key) as i64):
            false_positives = false_positives + 1
        if generic_set.contains((size + key) as i64):
            false_positives = false_positives + 1
    expect(text_set_hits).to_equal(size)
    expect(text_map_hits).to_equal(size)
    expect(generic_map_hits).to_equal(size)
    expect(generic_set_hits).to_equal(size)
    expect(false_positives).to_equal(0)  # oracle: every probed key was absent, so no lookup may report membership
    step("Finish the capture and check lookup, probe and collision rows for each site")
    val body = collection_capture_finish() ?? ""
    val lookups = 2 * size
    require_hash_site(body, text_set_site, lookups)
    require_hash_site(body, text_map_site, lookups)
    require_hash_site(body, generic_map_site, lookups)
    require_hash_site(body, generic_set_site, lookups)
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

- Canonical SPipe generation for source `e38ea541be482fc448e10f6479114c443f112083b1ce3eb7600acfc3d5768378`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e38ea541be482fc448e10f6479114c443f112083b1ce3eb7600acfc3d5768378`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e38ea541be482fc448e10f6479114c443f112083b1ce3eb7600acfc3d5768378`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 05_perf/collections/profile_switchable_hash_probe_spec.spl
mirror: doc/06_spec/05_perf/collections/profile_switchable_hash_probe_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/05_perf/collections/profile_switchable_hash_probe_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
