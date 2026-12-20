# adaptive_set_filter_mcdc_spec

> adaptive_set_filter_observed filters a sorted text set through a fallible

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_set_filter_mcdc_spec

adaptive_set_filter_observed filters a sorted text set through a fallible

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_filter_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
adaptive_set_filter_observed filters a sorted text set through a fallible
predicate and returns completed selectivity counts. Readers are authors of the
collection-profile capture path who must know exactly when an observation is
produced and when the whole operation is refused.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_filter_mcdc_spec.spl
## Compatibility and limitations
Overflow and materialization-failure guards cannot be reached through the public
set API: keys are unique after the sortedness check and counts stay far below i64 max.
## Verification guidance and troubleshooting
A RED identity scenario means the source set lost its site or target identity;
a RED snapshot scenario means the set size field and its stored values diverged.

## Scenarios

### Observed set filter

#### keeps accepted keys and reports raw evaluated and accepted counts

- Build a three-key set bound to a site and target
- Filter it with a predicate that accepts b and c
- Verify the result holds only accepted keys and the observation carries raw counts
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: outcome.result.snapshot_values() equals `["b", "c"]`
   - Expected: seen.evaluated equals `3)  # oracle: the predicate runs once per source key`
   - Expected: seen.accepted equals `2)  # oracle: b and c pass, a does not`
   - Expected: seen.site_id equals `ast://filter#1`
   - Expected: seen.target_profile_id equals `x86_64-v3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Build a three-key set bound to a site and target")
val source = sited(["c", "a", "b"])
step("Filter it with a predicate that accepts b and c")
val outcome = adaptive_set_filter_observed(source, keep_b_and_c).unwrap()
step("Verify the result holds only accepted keys and the observation carries raw counts")
expect(outcome.result.snapshot_values()).to_equal(["b", "c"])
val seen = outcome.observation.unwrap()
expect(seen.evaluated).to_equal(3)  # oracle: the predicate runs once per source key
expect(seen.accepted).to_equal(2)  # oracle: b and c pass, a does not
expect(seen.site_id).to_equal("ast://filter#1")
expect(seen.target_profile_id).to_equal("x86_64-v3")
```

</details>

#### returns no observation for an empty source because selectivity is undefined

- Filter an empty set that still has a site and target
- Verify the result is empty and no observation is produced
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: outcome.result.len() equals `0)  # oracle: nothing to accept`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Filter an empty set that still has a site and target")
val outcome = adaptive_set_filter_observed(sited([]), keep_b_and_c).unwrap()
step("Verify the result is empty and no observation is produced")
expect(outcome.result.len()).to_equal(0)  # oracle: nothing to accept
expect(outcome.observation.is_none()).to_be(true)
```

</details>

#### refuses a source that lacks a site or a target identity

- Build one set with no site and one with a site but no target
- Verify both are refused with the identity message
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Build one set with no site and one with a site but no target")
var no_site = AdaptiveTextSet.new()
no_site.insert("a")
var no_target = AdaptiveTextSet.with_site(adaptive_set_default_profile(), "ast://filter#2")
no_target.insert("a")
step("Verify both are refused with the identity message")
val first = adaptive_set_filter_observed(no_site, keep_b_and_c)
val second = adaptive_set_filter_observed(no_target, keep_b_and_c)
expect(first.is_err()).to_be(true)
expect(second.is_err()).to_be(true)
expect(first.unwrap_err()).to_contain("site and target identities")
```

</details>

#### refuses a source whose snapshot disagrees with its size

- Corrupt the size field of a one-key set to a negative value, then to a larger one
- Verify both are refused as incomplete
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Corrupt the size field of a one-key set to a negative value, then to a larger one")
var negative = sited(["a"])
negative.size = -1
var larger = sited(["a"])
larger.size = 2
step("Verify both are refused as incomplete")
expect(adaptive_set_filter_observed(negative, keep_b_and_c).unwrap_err()).to_contain("incomplete")
expect(adaptive_set_filter_observed(larger, keep_b_and_c).unwrap_err()).to_contain("incomplete")
```

</details>

#### refuses duplicated backing storage even when the cardinality matches

- Store the same key twice while the size field says two
- Verify the sortedness check rejects it
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Store the same key twice while the size field says two")
var dup = sited([])
dup.linear_values = ["a", "a"]
dup.size = 2
step("Verify the sortedness check rejects it")
expect(adaptive_set_filter_observed(dup, keep_b_and_c).unwrap_err()).to_contain("not a sorted set")
```

</details>

#### discards the partial result when the predicate fails

- Filter a, b, c with a predicate that fails on c
- Verify the failure reason is propagated and no result is returned
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: outcome.unwrap_err() equals `predicate refused c`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Filter a, b, c with a predicate that fails on c")
val outcome = adaptive_set_filter_observed(sited(["a", "b", "c"]), fail_on_c)
step("Verify the failure reason is propagated and no result is returned")
expect(outcome.is_err()).to_be(true)
expect(outcome.unwrap_err()).to_equal("predicate refused c")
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

- Canonical SPipe generation for source `6e31dea5ac3faed1d5c40e3a5d8c319fbaf24e8eac0d344d3c6ac6d4e8a11a6c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `6e31dea5ac3faed1d5c40e3a5d8c319fbaf24e8eac0d344d3c6ac6d4e8a11a6c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `6e31dea5ac3faed1d5c40e3a5d8c319fbaf24e8eac0d344d3c6ac6d4e8a11a6c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_set_filter_mcdc_spec.spl
mirror: src/collections/coverage/adaptive_set_filter_mcdc_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
src/collections/coverage/adaptive_set_filter_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
src/collections/coverage/adaptive_set_filter_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
<!-- sspec-maintain:scorecard:end -->
