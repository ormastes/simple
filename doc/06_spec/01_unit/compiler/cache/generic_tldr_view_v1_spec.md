# Concrete generic TLDR view (plan slice P3, acceptance G-01, laws T1/T5)

> Purpose: pin the generic template TLDR section produced from real source

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Concrete generic TLDR view (plan slice P3, acceptance G-01, laws T1/T5)

Purpose: pin the generic template TLDR section produced from real source

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/cache/generic_tldr_view_v1_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: pin the generic template TLDR section produced from real source
and its identity laws: digest-verified round trip, corruption rejection,
alpha invariance, guard-root participation in TemplateId, and the E3
identity negative controls (declaring module, bucket collisions).

Audience: compiler engineers on the generic-instance TLDR lane (plan slice
P3, acceptance G-01) and reviewers of its cache keys.

Scope: section codec over projected templates, the module TLDR companion
producer, guard roots, and concrete key identity. Decision-level MC/DC of
the codec is in `coverage/generic_tldr_view_v1_mcdc_spec.spl`.

## Assumptions and preconditions

Templates are projected from in-memory declarations or parsed source; no
disk is touched.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/cache/generic_tldr_view_v1_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/generic_rr_hir_variant_obj.md
Plan: doc/03_plan/generic_formal_verification_hardening_plan_tldr.md
Architecture: doc/04_architecture/generic_rr_hir_variant_obj.md
Design: doc/05_design/compiler/cache/generic_instance_tldr_trace.md

## Compatibility and limitations

Unsupported: native evidence. This is interpreter-lane evidence only; the
native consumer/object path is UNRUN.

## Verification guidance and troubleshooting

A TemplateId or ConcreteTldrKey that collides across modules or argument
orders is a cache-poisoning defect; read the E3 scenarios first. Recovery is
to restore the declaring module and full canonical key into the identity,
never to widen a bucket match.

Requirement ids: REQ-GENERIC-TLDR-P3-001 through REQ-GENERIC-TLDR-P3-005 and
REQ-GENERIC-TLDR-E3-001 through REQ-GENERIC-TLDR-E3-003, one per scenario.

## Scenarios

### generic TLDR view: indexed section codec

#### round-trips the section and verifies its digest

- Given the scenario: round-trips the section and verifies its digest
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: d.ok is true
   - Expected: d.section.digest equals `s.digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-P3-001
step("Given the scenario: round-trips the section and verifies its digest")
val s = std_section()
val bytes = generic_template_section_encode_v1(s)
val d = generic_template_section_decode_v1(bytes)
step("Then the observed values match the oracle")
expect(d.ok).to_equal(true)
expect(d.section.digest).to_equal(s.digest)
expect(generic_template_section_lookup_v1(d.section, "pkg_b.Box")).to_be_greater_than(-1)
```

</details>

#### rejects a corrupted section

- Given the scenario: rejects a corrupted section
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_section_decode_v1(bad).ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-P3-002
step("Given the scenario: rejects a corrupted section")
val bytes = generic_template_section_encode_v1(std_section())
val bad = bytes.replace("pkg_b", "pkg_c")
step("Then the observed values match the oracle")
expect(generic_template_section_decode_v1(bad).ok).to_equal(false)
```

</details>

#### is alpha-invariant: renaming binders keeps the template digest (T4)

- Given the scenario: is alpha-invariant: renaming binders keeps the template digest (T4)
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_id_v1(a) equals `generic_template_id_v1(b)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-P3-003
step("Given the scenario: is alpha-invariant: renaming binders keeps the template digest (T4)")
val a = project_generic_template_v1(pair_decl()).unwrap()
val b = project_generic_template_v1(decl("pkg_a", "Pair", ["A", "B"],
    [field_in("first", "A"), field_in("second", "B")])).unwrap()
step("Then the observed values match the oracle")
expect(generic_template_id_v1(a)).to_equal(generic_template_id_v1(b))
```

</details>

### generic TLDR view: produced by the module TLDR companion

#### emits one verified generic-template section for the generic struct only

- Given the scenario: emits one verified generic-template section for the generic struct only
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: section.entries.len() equals `1)  # oracle: only the generic struct gets a template entry`
   - Expected: section.entries[0].symbol_id equals `pkg_a.Pair`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-P3-004
step("Given the scenario: emits one verified generic-template section for the generic struct only")
val section = produced_section()
step("Then the observed values match the oracle")
expect(section.entries.len()).to_equal(1)  # oracle: only the generic struct gets a template entry
expect(section.entries[0].symbol_id).to_equal("pkg_a.Pair")
```

</details>

### generic TLDR view: active guard root (guard_id_v1)

#### puts the template's guard root into TemplateId

- Given the scenario: puts the template's guard root into TemplateId
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_id_v1(a) == generic_template_id_v1(b) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-P3-005
step("Given the scenario: puts the template's guard root into TemplateId")
val a = project_generic_template_v1(pair_decl()).unwrap()
var b = a
b.active_guard_root = guard_root(true, true).root_digest
step("Then the observed values match the oracle")
expect(generic_template_id_v1(a) == generic_template_id_v1(b)).to_equal(false)
```

</details>

### generic TLDR view: E3 identity negative controls

#### same display name in a different declaring module gives a different TemplateId

- Project Box<T> declared in pkg_a and Box<T> declared in pkg_b
- Confirm both share the display name Box and differ only by module
   - Expected: a.symbol_id == b.symbol_id is false
- Confirm the TemplateIds differ
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_id_v1(a) == generic_template_id_v1(b) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-E3-001
step("Project Box<T> declared in pkg_a and Box<T> declared in pkg_b")
val a = project_generic_template_v1(box_decl("pkg_a")).unwrap()
val b = project_generic_template_v1(box_decl("pkg_b")).unwrap()
step("Confirm both share the display name Box and differ only by module")
expect(a.symbol_id).to_end_with(".Box")
expect(b.symbol_id).to_end_with(".Box")
expect(a.symbol_id == b.symbol_id).to_equal(false)
step("Confirm the TemplateIds differ")
expect(generic_template_id_v1(a) == generic_template_id_v1(b)).to_equal(false)
```

</details>

#### two ConcreteTldrKeys colliding under a constant bucket hash stay distinct

- Build ConcreteTldrKeys for Pair<i64, f64> and Pair<f64, i64>
- Confirm the deliberately constant bucket hash collides them
   - Expected: constant_bucket_hash_e3(k1) equals `constant_bucket_hash_e3(k2)`
- Confirm the full canonical keys are distinct SHA-256 identities
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: k1 == k2 is false
   - Expected: digest_v1_identity_ok(digest_v1_parse(k1).unwrap()) is true
   - Expected: digest_v1_identity_ok(digest_v1_parse(k2).unwrap()) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-E3-002
step("Build ConcreteTldrKeys for Pair<i64, f64> and Pair<f64, i64>")
val k1 = concrete_key_e3(["i64", "f64"])
val k2 = concrete_key_e3(["f64", "i64"])
step("Confirm the deliberately constant bucket hash collides them")
expect(constant_bucket_hash_e3(k1)).to_equal(constant_bucket_hash_e3(k2))
step("Confirm the full canonical keys are distinct SHA-256 identities")
expect(k1 == k2).to_equal(false)
expect(k1).to_start_with("sha256:")
expect(digest_v1_identity_ok(digest_v1_parse(k1).unwrap())).to_equal(true)
expect(digest_v1_identity_ok(digest_v1_parse(k2).unwrap())).to_equal(true)
```

</details>

#### full-key verification rejects the wrong entry in a shared bucket

- Place only the Pair<i64, f64> view in the shared bucket
- Look up the colliding Pair<f64, i64> key and expect a miss
   - Expected: bucket_lookup_e3(bucket, k2) equals ``
- Look up the matching key and expect the stored view
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: bucket_lookup_e3(bucket, k1) equals `view:pair_i64_f64`
- Add the second view and confirm each key returns its own entry
   - Expected: bucket_lookup_e3(both, k2) equals `view:pair_f64_i64`
   - Expected: bucket_lookup_e3(both, k1) equals `view:pair_i64_f64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GENERIC-TLDR-E3-003
step("Place only the Pair<i64, f64> view in the shared bucket")
val k1 = concrete_key_e3(["i64", "f64"])
val k2 = concrete_key_e3(["f64", "i64"])
val bucket = [BucketEntryE3(full_key: k1, payload: "view:pair_i64_f64")]
step("Look up the colliding Pair<f64, i64> key and expect a miss")
expect(bucket_lookup_e3(bucket, k2)).to_equal("")
step("Look up the matching key and expect the stored view")
expect(bucket_lookup_e3(bucket, k1)).to_equal("view:pair_i64_f64")
step("Add the second view and confirm each key returns its own entry")
val both = [BucketEntryE3(full_key: k1, payload: "view:pair_i64_f64"),
    BucketEntryE3(full_key: k2, payload: "view:pair_f64_i64")]
expect(bucket_lookup_e3(both, k2)).to_equal("view:pair_f64_i64")
expect(bucket_lookup_e3(both, k1)).to_equal("view:pair_i64_f64")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-GENERIC-TLDR-P3-001`
- `REQ-GENERIC-TLDR-P3-005`
- `REQ-GENERIC-TLDR-E3-001`
- `REQ-GENERIC-TLDR-E3-003`
- `REQ-GENERIC-TLDR-P3-002`
- `REQ-GENERIC-TLDR-P3-003`
- `REQ-GENERIC-TLDR-P3-004`
- `REQ-GENERIC-TLDR-E3-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `12c41d125fe72b30561208388e52e179cfeb6ef1887feea340586cc1d170c0f6`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `12c41d125fe72b30561208388e52e179cfeb6ef1887feea340586cc1d170c0f6`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `12c41d125fe72b30561208388e52e179cfeb6ef1887feea340586cc1d170c0f6`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/cache/generic_tldr_view_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/cache/generic_tldr_view_v1_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
