# data_authority_census_spec

> Census of the existing names the data-attribute plan builds on: the frozen

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# data_authority_census_spec

Census of the existing names the data-attribute plan builds on: the frozen

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/data_authority_census_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Census of the existing names the data-attribute plan builds on: the frozen
storage layout vocabulary, the `@collection_algorithm` values, the deferred
AOP field selectors, the frozen trace event kinds and the accepted `.sprof`
schema versions. Readers are anyone changing one of those owners; this spec is
GREEN today and goes RED on drift, so the change updates the plan in the same PR.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
(W0, section 17.3). Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/data_authority_census_spec.spl
## Compatibility and limitations
Characterization only: it asserts current behavior and adds none. The
`@collection_algorithm` values are checked through the real statement parser.
## Verification guidance and troubleshooting
A RED here is expected exactly when an owner renames or extends one of these
names; update the plan section that relies on it, then this census.

## Scenarios

### Data authority census

#### pins the current layout, collection, selector and trace names this plan builds on

- Read the storage layout vocabulary and the trace event kind table
- Validate the deferred field selectors
- Parse @collection_algorithm with each documented value and one unknown value
- Load a sprof-v2 header through the profile loader
- Verify every pinned name is unchanged
   - Exec capture: after_step
   - Evidence: execution result verified by 11 expected checks
   - Expected: layout_count equals `8)  # oracle: StorageLayoutKind AoS..ExternalFixed`
   - Expected: kinds[i] equals `i)  # oracle: frozen V1 ordinals 0..7 in declaration order`
   - Expected: storage_layout_kind_valid(8) is false
   - Expected: last_code equals `10)  # oracle: Completion is the last frozen V1 kind`
   - Expected: kind_eleven.is_err() is true
   - Expected: get_sel equals ``
   - Expected: set_sel equals ``
   - Expected: accepted.len() equals `4)  # oracle: auto, linear, hash, ordered`
   - Expected: accepted[3] equals `ordered`
   - Expected: loaded.schema_version equals `sprof-v2`
   - Expected: loaded.diagnostic_count equals `0)  # oracle: sprof-v2 is a compatible schema`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Read the storage layout vocabulary and the trace event kind table")
val layout_count = STORAGE_LAYOUT_KIND_COUNT
val last_code = trace_event_kind_code_v1(TraceEventKindV1.Completion)
val kind_eleven = trace_event_kind_from_code_v1(11)
step("Validate the deferred field selectors")
val get_sel = validate_predicate("get(field)")
val set_sel = validate_predicate("set(field)")
step("Parse @collection_algorithm with each documented value and one unknown value")
var accepted: [text] = []
for name in ["auto", "linear", "hash", "ordered", "swiss"]:
    parser_init("@collection_algorithm(\"" + name + "\")\nvar chosen = AdaptiveTextSet.new()")
    parse_statement()
    if not parser_has_errors():
        accepted.push(name)
step("Load a sprof-v2 header through the profile loader")
val loaded = sprof_load_profile_text("header;schema=sprof-v2;module=m;workload=w", "m", "w")
step("Verify every pinned name is unchanged")
expect(layout_count).to_equal(8)  # oracle: StorageLayoutKind AoS..ExternalFixed
val kinds = [storage_layout_kind_to_u8(StorageLayoutKind.AoS), storage_layout_kind_to_u8(StorageLayoutKind.SoA),
    storage_layout_kind_to_u8(StorageLayoutKind.AoSoA), storage_layout_kind_to_u8(StorageLayoutKind.Grouped),
    storage_layout_kind_to_u8(StorageLayoutKind.Tiled), storage_layout_kind_to_u8(StorageLayoutKind.Packed),
    storage_layout_kind_to_u8(StorageLayoutKind.FactoredIndex), storage_layout_kind_to_u8(StorageLayoutKind.ExternalFixed)]
for i in 0..8:
    expect(kinds[i]).to_equal(i)  # oracle: frozen V1 ordinals 0..7 in declaration order
expect(storage_layout_kind_valid(8)).to_equal(false)
expect(last_code).to_equal(10)  # oracle: Completion is the last frozen V1 kind
expect(kind_eleven.is_err()).to_equal(true)
expect(get_sel).to_equal("")
expect(set_sel).to_equal("")
expect(accepted.len()).to_equal(4)  # oracle: auto, linear, hash, ordered
expect(accepted[3]).to_equal("ordered")
expect(loaded.schema_version).to_equal("sprof-v2")
expect(loaded.diagnostic_count).to_equal(0)  # oracle: sprof-v2 is a compatible schema
```

</details>

#### rejects a trace event kind outside the frozen V1 range

- Decode the kind codes just outside the frozen V1 range
- Verify neither boundary is accepted as a kind
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: trace_event_kind_from_code_v1(0).is_err() is true
   - Expected: trace_event_kind_from_code_v1(11).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Decode the kind codes just outside the frozen V1 range")
step("Verify neither boundary is accepted as a kind")
expect(trace_event_kind_from_code_v1(0).is_err()).to_equal(true)
expect(trace_event_kind_from_code_v1(11).is_err()).to_equal(true)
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

- `REQ-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `83307c47a42f08535e65ebc3f8aa853d0e47f4a7707b030c7a47f2a8b4278aa8`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `83307c47a42f08535e65ebc3f8aa853d0e47f4a7707b030c7a47f2a8b4278aa8`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `83307c47a42f08535e65ebc3f8aa853d0e47f4a7707b030c7a47f2a8b4278aa8`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/data/data_authority_census_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/data_authority_census_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/data/data_authority_census_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
