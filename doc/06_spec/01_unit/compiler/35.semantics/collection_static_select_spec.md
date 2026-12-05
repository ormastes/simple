# collection_static_select_spec

> Executable spec of static container selection from SDN `data_policy.rules` (B1).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_static_select_spec

Executable spec of static container selection from SDN `data_policy.rules` (B1).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/collection_static_select_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of static container selection from SDN `data_policy.rules` (B1).
Owners are the semantic-analysis maintainers of
`src/compiler/35.semantics/perf/collection_static_select_v1.spl`; readers are
compiler authors who pin a container representation per creation site without
editing source. One entry point composes the existing W1 pieces (the SDN rule
loader, `resolved_collection_policy_for_site_v1`, `collection_policy_decide_v1`
and `collection_policy_apply_*_v1`) at a container creation site. The feature
is off by default: an empty SDN source returns the container untouched.
## Operator workflow
Run: bin/simple test test/01_unit/compiler/35.semantics/collection_static_select_spec.spl
Each scenario builds the origin of the `symbols` map in `compiler.resolve`,
writes an SDN rule text with `sdn_for`, and applies it to a fresh `AdaptiveMap`
or `AdaptiveSet`, then reads the algorithm attribute back.
## Compatibility and limitations
Only maps and sets are covered, and only the `site` and `algorithm` keys with
`pin: true`. Populated containers need runtime hooks the seed interpreter lacks
and are covered by the populated companion spec.
## Verification guidance and troubleshooting
A failure in the first two scenarios means selection is no longer off by
default or a rule leaks to another site. A failure in the third means a pinned
representation was not applied to one of the container kinds. A failure in the
last means a malformed rule or unknown algorithm was accepted instead of
returning an error.

## Scenarios

### static container selection from SDN rules

#### is off by default: an empty SDN source leaves the container untouched

- Apply an empty SDN source to a fresh map at the symbols site and read its algorithm attribute
   - Expected: attr_name(out.algorithm_attribute()) equals `auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Apply an empty SDN source to a fresh map at the symbols site and read its algorithm attribute")
val map: AdaptiveMap<text, i64> = AdaptiveMap.new()
val out = collection_static_select_map_v1(map, site_origin(), "", "config/data_policy.sdn", "compiler.resolve", "next_instance").unwrap()
expect(attr_name(out.algorithm_attribute())).to_equal("auto")
```

</details>

#### a rule for another site changes nothing

- Apply a hash pin written for a different site and read the algorithm attribute
   - Expected: attr_name(out.algorithm_attribute()) equals `auto`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Apply a hash pin written for a different site and read the algorithm attribute")
val map: AdaptiveMap<text, i64> = AdaptiveMap.new()
val sdn = sdn_for("ast://compiler/other#x#9", "hash")
val out = collection_static_select_map_v1(map, site_origin(), sdn, "config/data_policy.sdn", "compiler.resolve", "next_instance").unwrap()
expect(attr_name(out.algorithm_attribute())).to_equal("auto")
```

</details>

#### an SDN site pin flips an AdaptiveMap and an AdaptiveSet to the pinned representation

- Pin each of linear, hash and ordered for the symbols site and apply it to a map and a set
   - Expected: attr_name(m.algorithm_attribute()) equals `algorithm`
   - Expected: attr_name(s.algorithm_attribute()) equals `algorithm`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pin each of linear, hash and ordered for the symbols site and apply it to a map and a set")
for algorithm in ["linear", "hash", "ordered"]:
    val sdn = sdn_for("ast://compiler/resolve#symbols#1", algorithm)
    val map: AdaptiveMap<text, i64> = AdaptiveMap.new()
    val set: AdaptiveSet<text> = AdaptiveSet.new()
    val m = collection_static_select_map_v1(map, site_origin(), sdn, "config/data_policy.sdn", "compiler.resolve", "next_instance").unwrap()
    val s = collection_static_select_set_v1(set, site_origin(), sdn, "config/data_policy.sdn", "compiler.resolve", "next_instance").unwrap()
    expect(attr_name(m.algorithm_attribute())).to_equal(algorithm)
    expect(attr_name(s.algorithm_attribute())).to_equal(algorithm)
```

</details>

#### fails closed with a message on a malformed rule or an unknown algorithm

- Apply a rule naming the unknown algorithm btree and a rule with an unsupported attribute key, and require errors
   - Expected: collection_static_select_map_v1(map, site_origin(), bad, "config/data_policy.sdn", "compiler.resolve", "next_instance").is_err() is true
   - Expected: collection_static_select_map_v1(map, site_origin(), unsupported, "config/data_policy.sdn", "compiler.resolve", "next_instance").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Apply a rule naming the unknown algorithm btree and a rule with an unsupported attribute key, and require errors")
val map: AdaptiveMap<text, i64> = AdaptiveMap.new()
val bad = "data_policy:\n    rules:\n        symbols:\n            site: \"ast://compiler/resolve#symbols#1\"\n            algorithm: \"btree\"\n            pin: true\n"
expect(collection_static_select_map_v1(map, site_origin(), bad, "config/data_policy.sdn", "compiler.resolve", "next_instance").is_err()).to_equal(true)
val unsupported = "data_policy:\n    rules:\n        symbols:\n            site: \"ast://compiler/resolve#symbols#1\"\n            attribute: \"hash\"\n"
expect(collection_static_select_map_v1(map, site_origin(), unsupported, "config/data_policy.sdn", "compiler.resolve", "next_instance").is_err()).to_equal(true)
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

- `REQ-PSC-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `819a56ad95c2c1c480a6c7f3d1b73672fe3b5562444e830642606c69b9802674`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `819a56ad95c2c1c480a6c7f3d1b73672fe3b5562444e830642606c69b9802674`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `819a56ad95c2c1c480a6c7f3d1b73672fe3b5562444e830642606c69b9802674`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/35.semantics/collection_static_select_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/collection_static_select_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/collection_static_select_spec.spl:58:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'is off by default: an empty SDN source leaves the container untouched' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/35.semantics/collection_static_select_spec.spl:64:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'a rule for another site changes nothing' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/35.semantics/collection_static_select_spec.spl:70:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'an SDN site pin flips an AdaptiveMap and an AdaptiveSet to the pinned representation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/35.semantics/collection_static_select_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
