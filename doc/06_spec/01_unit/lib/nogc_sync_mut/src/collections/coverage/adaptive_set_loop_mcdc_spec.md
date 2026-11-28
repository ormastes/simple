# adaptive_set_loop_mcdc_spec

> adaptive_set_for_each_observed visits a sorted text-set snapshot and reports how

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_set_loop_mcdc_spec

adaptive_set_for_each_observed visits a sorted text-set snapshot and reports how

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_loop_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
adaptive_set_for_each_observed visits a sorted text-set snapshot and reports how
many callback entries completed. Readers are authors of loop-trip profiling who
need to know when a trip count is reported and when the call is refused.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_loop_mcdc_spec.spl
## Compatibility and limitations
The trip-count overflow guard is unreachable in practice (it needs 2^63 entries).
## Verification guidance and troubleshooting
A RED trip-count scenario usually means the Break entry stopped being counted.

## Scenarios

### Observed set loop

#### counts every completed callback entry

- Visit a three-key set whose body always continues
- Verify the trip count equals the cardinality and identity is copied
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: seen.trips equals `3)  # oracle: one entry per key`
   - Expected: seen.site_id equals `ast://loop#1`
   - Expected: seen.target_profile_id equals `x86_64-v3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Visit a three-key set whose body always continues")
val seen = adaptive_set_for_each_observed(sited(["c", "a", "b"]), always_continue).unwrap()
step("Verify the trip count equals the cardinality and identity is copied")
expect(seen.trips).to_equal(3)  # oracle: one entry per key
expect(seen.site_id).to_equal("ast://loop#1")
expect(seen.target_profile_id).to_equal("x86_64-v3")
```

</details>

#### counts the entry that breaks

- Visit a, b, c with a body that breaks at b
- Verify a and the breaking b are counted but c is not
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: seen.trips equals `2)  # oracle: a continues, b breaks, c never entered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Visit a, b, c with a body that breaks at b")
val seen = adaptive_set_for_each_observed(sited(["a", "b", "c"]), break_at_b).unwrap()
step("Verify a and the breaking b are counted but c is not")
expect(seen.trips).to_equal(2)  # oracle: a continues, b breaks, c never entered
```

</details>

#### completes an empty source with zero trips

- Visit an empty set
- Verify a measured zero
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: seen.trips equals `0)  # oracle: nothing to visit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Visit an empty set")
val seen = adaptive_set_for_each_observed(sited([]), always_continue).unwrap()
step("Verify a measured zero")
expect(seen.trips).to_equal(0)  # oracle: nothing to visit
```

</details>

#### returns no observation when the body fails

- Visit a, b, c with a body that fails at b
- Verify the reason from the body is returned
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: outcome.unwrap_err() equals `body refused b`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Visit a, b, c with a body that fails at b")
val outcome = adaptive_set_for_each_observed(sited(["a", "b", "c"]), fail_at_b)
step("Verify the reason from the body is returned")
expect(outcome.unwrap_err()).to_equal("body refused b")
```

</details>

#### refuses a source without site or target identity

- Use a set with no site, then one with a site and no target
- Verify both are refused
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Use a set with no site, then one with a site and no target")
var no_site = AdaptiveTextSet.new()
no_site.insert("a")
var no_target = AdaptiveTextSet.with_site(adaptive_set_default_profile(), "ast://loop#2")
no_target.insert("a")
step("Verify both are refused")
expect(adaptive_set_for_each_observed(no_site, always_continue).unwrap_err()).to_contain("site and target identities")
expect(adaptive_set_for_each_observed(no_target, always_continue).is_err()).to_be(true)
```

</details>

#### refuses an incomplete or duplicated snapshot

- Corrupt size negative, size larger, and duplicate the stored key
- Verify the three refusals
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Corrupt size negative, size larger, and duplicate the stored key")
var negative = sited(["a"])
negative.size = -1
var larger = sited(["a"])
larger.size = 2
var dup = sited([])
dup.linear_values = ["a", "a"]
dup.size = 2
step("Verify the three refusals")
expect(adaptive_set_for_each_observed(negative, always_continue).unwrap_err()).to_contain("incomplete")
expect(adaptive_set_for_each_observed(larger, always_continue).unwrap_err()).to_contain("incomplete")
expect(adaptive_set_for_each_observed(dup, always_continue).unwrap_err()).to_contain("not a sorted set")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `a5ea846da1c6043ab0b52df9f4d56e02d3a469a7ebf73c0bcdb26dd290907775`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a5ea846da1c6043ab0b52df9f4d56e02d3a469a7ebf73c0bcdb26dd290907775`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a5ea846da1c6043ab0b52df9f4d56e02d3a469a7ebf73c0bcdb26dd290907775`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_loop_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_set_loop_mcdc_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_set_loop_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_set_loop_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
<!-- sspec-maintain:scorecard:end -->
