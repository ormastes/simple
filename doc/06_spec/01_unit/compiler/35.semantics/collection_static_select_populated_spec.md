# collection_static_select_populated_spec

> Executable spec of static container selection for populated containers (B1).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_static_select_populated_spec

Executable spec of static container selection for populated containers (B1).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/collection_static_select_populated_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of static container selection for populated containers (B1).
Owners are the semantic-analysis maintainers of
`src/compiler/35.semantics/perf/collection_static_select_v1.spl`; readers are
compiler authors who need proof that pinning a representation through SDN
`data_policy.rules` does not change what a map returns once it holds keys.
## Operator workflow
Run: bin/simple test test/01_unit/compiler/35.semantics/collection_static_select_populated_spec.spl
The scenario builds a baseline map with no rule, then maps pinned to each of
linear, hash and ordered, puts the same two keys in each, and compares length
and lookups with the baseline.
## Compatibility and limitations
Blocked on the seed host: the seed interpreter has no backing for
`spl_ordered_key_cmp` or `spl_collection_capture_*`, so any populated
AdaptiveMap fails there (the same limit as adaptive_policy_adapter_spec). The
spec is tagged in-development and runs on a runtime that links them.
## Verification guidance and troubleshooting
A failure on a capable runtime means a pinned representation returns a
different length, value or absence answer than the default representation,
which breaks runtime equivalence. A failure on the seed host is the known
missing-backing limit, not a regression.

## Scenarios

### static container selection, populated containers

#### keeps lookup results the same under every selected representation

- Build a baseline map with an empty rule source and put two keys in it
- Repeat with the symbols site pinned to each representation and compare length and lookups with the baseline
   - Expected: map.len() equals `base.len()`
   - Expected: map.get("a") == base.get("a") is true
   - Expected: map.get("b") == base.get("b") is true
   - Expected: map.get("z").is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Build a baseline map with an empty rule source and put two keys in it")
val sdn_off = ""
var base: AdaptiveMap<text, i64> = collection_static_select_map_v1(AdaptiveMap.new(), site_origin(), sdn_off, "p", "o", "next_instance").unwrap()
base.put("b", 2)
base.put("a", 1)
step("Repeat with the symbols site pinned to each representation and compare length and lookups with the baseline")
for algorithm in ["linear", "hash", "ordered"]:
    val sdn = sdn_for("ast://compiler/resolve#symbols#1", algorithm)
    var map: AdaptiveMap<text, i64> = collection_static_select_map_v1(AdaptiveMap.new(), site_origin(), sdn, "p", "o", "next_instance").unwrap()
    map.put("b", 2)
    map.put("a", 1)
    expect(map.len()).to_equal(base.len())
    expect(map.get("a") == base.get("a")).to_equal(true)
    expect(map.get("b") == base.get("b")).to_equal(true)
    expect(map.get("z").is_none()).to_equal(true)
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

- `REQ-PSC-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `5e49faca7536424e17d8861e109176c467e6ab3ddf0f2754ad448752ce9ca801`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `5e49faca7536424e17d8861e109176c467e6ab3ddf0f2754ad448752ce9ca801`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `5e49faca7536424e17d8861e109176c467e6ab3ddf0f2754ad448752ce9ca801`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **96/100**; effective score: **96/100**; blockers: **0**.

SSpec documentization score: 96/100
source: 01_unit/compiler/35.semantics/collection_static_select_populated_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/collection_static_select_populated_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=90 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/collection_static_select_populated_spec.spl:56:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps lookup results the same under every selected representation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/35.semantics/collection_static_select_populated_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
