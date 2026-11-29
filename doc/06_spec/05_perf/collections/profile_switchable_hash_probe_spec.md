# Profile Switchable Hash Probe Specification

> Tests covering profile-switchable hash probe counts.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Profile Switchable Hash Probe Specification

## Scenarios

### profile-switchable hash probe counts

#### records bounded probes and collisions at n, 2n, 4n, and 8n

<details>
<summary>Executable SSpec</summary>

Runnable source: 61 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val target = "x86_64-v3"
val policy = AdaptiveSetProfile(
    linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
for size in [32, 64, 128, 256]:
    expect(collection_capture_begin(target)).to_be(true)
    val text_set_site = "ast://perf/hash/text-set/{size}#stable"
    val text_map_site = "ast://perf/hash/text-map/{size}#stable"
    val generic_map_site = "ast://perf/hash/generic-map/{size}#stable"
    val generic_set_site = "ast://perf/hash/generic-set/{size}#stable"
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
    expect(false_positives).to_equal(0)
    val body = collection_capture_finish() ?? ""
    val lookups = 2 * size
    require_hash_site(body, text_set_site, lookups)
    require_hash_site(body, text_map_site, lookups)
    require_hash_site(body, generic_map_site, lookups)
    require_hash_site(body, generic_set_site, lookups)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/collections/profile_switchable_hash_probe_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering profile-switchable hash probe counts.
- profile-switchable hash probe counts

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `de640824ff14e2326db3ce9c0ad97bb3996c6e190f3d7b35f90d70f288f51275`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `de640824ff14e2326db3ce9c0ad97bb3996c6e190f3d7b35f90d70f288f51275`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `de640824ff14e2326db3ce9c0ad97bb3996c6e190f3d7b35f90d70f288f51275`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **84/100**; effective score: **84/100**; blockers: **0**.

SSpec documentization score: 84/100
source: 05_perf/collections/profile_switchable_hash_probe_spec.spl
mirror: doc/06_spec/05_perf/collections/profile_switchable_hash_probe_spec.md (current)
findings: 8 blockers: 0
  narrative=80 structure=90 oracle=90
  traceability=80 evidence=85 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
05_perf/collections/profile_switchable_hash_probe_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
05_perf/collections/profile_switchable_hash_probe_spec.spl:1:1: warning SSDOC-NAR-001 [narrative] (-20): missing authored purpose and audience
  why: Readers need scope, audience, and intent before executable detail.
  improve: Add authored purpose, scope, and audience facts.
05_perf/collections/profile_switchable_hash_probe_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
05_perf/collections/profile_switchable_hash_probe_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
05_perf/collections/profile_switchable_hash_probe_spec.spl:35:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'records bounded probes and collisions at n, 2n, 4n, and 8n' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/05_perf/collections/profile_switchable_hash_probe_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/05_perf/collections/profile_switchable_hash_probe_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/05_perf/collections/profile_switchable_hash_probe_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, traceability, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
