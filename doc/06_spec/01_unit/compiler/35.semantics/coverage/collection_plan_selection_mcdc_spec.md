# collection_plan_selection_mcdc_spec

> collection_plan_select chooses a physical collection algorithm only when every

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_selection_mcdc_spec

collection_plan_select chooses a physical collection algorithm only when every

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/35.semantics/coverage/collection_plan_selection_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
collection_plan_select chooses a physical collection algorithm only when every
semantic, target and policy guard holds, and otherwise keeps the original while
naming the reason and the rejection of each candidate. Readers are compiler
authors who extend the planner and need each guard pinned one at a time.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/35.semantics/coverage/collection_plan_selection_mcdc_spec.spl
## Compatibility and limitations
The spec starts from one fully proven fact set and breaks a single field per case, so
each reason string identifies exactly one guard.
## Verification guidance and troubleshooting
A RED case prints the reason the planner returned; compare it with the guard order in
collection_plan_select, since an earlier guard wins.

## Scenarios

### Collection plan input validation

#### starts from a fail-closed fact set

- Select over the unproven starting facts
- Verify the original is kept because the kind is unknown
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `unsupported-collection-kind`
   - Expected: decision.evidence equals `none`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select over the unproven starting facts")
val decision = collection_plan_select(collection_plan_unproven_facts())
step("Verify the original is kept because the kind is unknown")
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("unsupported-collection-kind")
expect(decision.evidence).to_equal("none")
```

</details>

#### accepts set and map and refuses any other kind

- Select for kinds set, map and list
- Verify only set and map pass the kind guard
   - Expected: why(list) equals `unsupported-collection-kind`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select for kinds set, map and list")
var map = ready()
map.collection_kind = "map"
var list = ready()
list.collection_kind = "list"
step("Verify only set and map pass the kind guard")
expect(why(map)).to_not_equal("unsupported-collection-kind")
expect(why(ready())).to_not_equal("unsupported-collection-kind")
expect(why(list)).to_equal("unsupported-collection-kind")
```

</details>

#### refuses an unknown attribute and each unknown policy

- Break the attribute, then the policy, and try every valid name
- Verify the two refusals and that every valid name passes
   - Expected: why(bad_attribute) equals `invalid-collection-attribute`
   - Expected: why(bad_policy) equals `invalid-complexity-policy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Break the attribute, then the policy, and try every valid name")
var bad_attribute = ready()
bad_attribute.attribute = "btree"
var bad_policy = ready()
bad_policy.policy = "lax"
step("Verify the two refusals and that every valid name passes")
expect(why(bad_attribute)).to_equal("invalid-collection-attribute")
expect(why(bad_policy)).to_equal("invalid-complexity-policy")
for name in ["auto", "linear", "hash", "ordered"]:
    var f = ready()
    f.attribute = name
    expect(why(f)).to_not_equal("invalid-collection-attribute")
for name in ["moderate", "strict", "robust", "critical"]:
    var f = ready()
    f.policy = name
    expect(why(f)).to_not_equal("invalid-complexity-policy")
```

</details>

#### refuses each impossible static cost, memory and profile fact

- Break one numeric fact at a time
- Verify the static, memory and profile refusals
   - Expected: why(f) equals `invalid-static-cost-facts`
   - Expected: why(f) equals `invalid-memory-facts`
   - Expected: why(profile_size) equals `invalid-profile-facts`
   - Expected: why(profile_lookups) equals `invalid-profile-facts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Break one numeric fact at a time")
var limit = ready()
limit.linear_size_limit = -1
var promotion = ready()
promotion.lookup_promotion_count = 0
var size = ready()
size.static_size = -2
var lookups = ready()
lookups.static_lookups = -2
var bound = ready()
bound.hard_size_bound = -2
var budget = ready()
budget.memory_budget_bytes = -2
var linear_mem = ready()
linear_mem.linear_extra_memory_bytes = -2
var hash_mem = ready()
hash_mem.hash_extra_memory_bytes = -2
var ordered_mem = ready()
ordered_mem.ordered_extra_memory_bytes = -2
var profile_size = ready()
profile_size.profile_admitted = true
profile_size.profile_size_p95 = -1
profile_size.profile_lookups_p95 = 5
var profile_lookups = ready()
profile_lookups.profile_admitted = true
profile_lookups.profile_size_p95 = 5
profile_lookups.profile_lookups_p95 = -1
step("Verify the static, memory and profile refusals")
for f in [limit, promotion, size, lookups, bound]:
    expect(why(f)).to_equal("invalid-static-cost-facts")
for f in [budget, linear_mem, hash_mem, ordered_mem]:
    expect(why(f)).to_equal("invalid-memory-facts")
expect(why(profile_size)).to_equal("invalid-profile-facts")
expect(why(profile_lookups)).to_equal("invalid-profile-facts")
```

</details>

#### refuses sizes that contradict the proven upper bound

- Offer a static size above the bound, an admitted profile above it, and an unadmitted profile above it
- Verify the first two contradict and a stale unadmitted profile is ignored
   - Expected: why(static_over) equals `contradictory-size-bound`
   - Expected: why(profile_over) equals `contradictory-size-bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer a static size above the bound, an admitted profile above it, and an unadmitted profile above it")
var static_over = ready()
static_over.hard_size_bound = 10
var profile_over = ready()
profile_over.hard_size_bound = 10
static_over.static_size = 50
profile_over.static_size = 5
profile_over.profile_admitted = true
profile_over.profile_size_p95 = 50
profile_over.profile_lookups_p95 = 5
var stale = ready()
stale.hard_size_bound = 10
stale.static_size = 5
stale.profile_size_p95 = 50
step("Verify the first two contradict and a stale unadmitted profile is ignored")
expect(why(static_over)).to_equal("contradictory-size-bound")
expect(why(profile_over)).to_equal("contradictory-size-bound")
expect(why(stale)).to_not_equal("contradictory-size-bound")
```

</details>

#### refuses inconsistent profile hash probe and collision facts

- Offer a half-measured pair, a pair below the sentinel, collisions above probes and probes without a profile
- Verify all five are refused
   - Expected: why(f) equals `invalid-profile-hash-facts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer a half-measured pair, a pair below the sentinel, collisions above probes and probes without a profile")
var half = ready()
half.profile_admitted = true
half.profile_size_p95 = 5
half.profile_lookups_p95 = 5
half.profile_hash_probes_p95 = 5
var below = ready()
below.profile_admitted = true
below.profile_size_p95 = 5
below.profile_lookups_p95 = 5
below.profile_hash_probes_p95 = -2
below.profile_hash_collisions_p95 = -2
var below_collisions = ready()
below_collisions.profile_admitted = true
below_collisions.profile_size_p95 = 5
below_collisions.profile_lookups_p95 = 5
below_collisions.profile_hash_probes_p95 = -1
below_collisions.profile_hash_collisions_p95 = -2
var inverted = ready()
inverted.profile_admitted = true
inverted.profile_size_p95 = 5
inverted.profile_lookups_p95 = 5
inverted.profile_hash_probes_p95 = 3
inverted.profile_hash_collisions_p95 = 4
var orphan = ready()
orphan.profile_hash_probes_p95 = 5
orphan.profile_hash_collisions_p95 = 2
step("Verify all five are refused")
for f in [half, below, below_collisions, inverted, orphan]:
    expect(why(f)).to_equal("invalid-profile-hash-facts")
```

</details>

### Collection plan proof gates

#### keeps the original until correctness, semantics and memory are proven

- Withdraw each proof in turn
- Verify the reason for each
   - Expected: why(p0) equals `p0-correctness-gate`
   - Expected: why(f) equals `semantic-proof-missing`
   - Expected: why(budget) equals `memory-budget-unproven`
   - Expected: collection_plan_select(p0).linear_rejection equals `p0-correctness-gate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Withdraw each proof in turn")
var p0 = ready()
p0.p0_correctness_ready = false
var pure = ready()
pure.equality_pure = false
var dup = ready()
dup.duplicate_semantics_preserved = false
var order = ready()
order.order_insensitive = false
var epoch = ready()
epoch.mutation_epoch_stable = false
var budget = ready()
budget.memory_budget_bytes = -1
step("Verify the reason for each")
expect(why(p0)).to_equal("p0-correctness-gate")
for f in [pure, dup, order, epoch]:
    expect(why(f)).to_equal("semantic-proof-missing")
expect(why(budget)).to_equal("memory-budget-unproven")
expect(collection_plan_select(p0).linear_rejection).to_equal("p0-correctness-gate")
```

</details>

### Explicit attribute selection

#### honours an explicit linear request unless a robust policy lacks a bound or memory fails

- Request linear under moderate, under robust with and without a bound, and with bad memory
- Verify the selections and refusals
   - Expected: collection_plan_select(moderate).selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: why(moderate) equals `explicit-linear`
   - Expected: why(robust_unbound) equals `explicit-linear-bound-unproven`
   - Expected: why(critical_big) equals `explicit-linear-bound-unproven`
   - Expected: why(robust_bound) equals `explicit-linear`
   - Expected: why(unproven_memory) equals `explicit-linear-rejected`
   - Expected: collection_plan_select(unproven_memory).linear_rejection equals `memory-estimate-unproven`
   - Expected: collection_plan_select(over_budget).linear_rejection equals `memory-budget-exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Request linear under moderate, under robust with and without a bound, and with bad memory")
var moderate = ready()
moderate.attribute = "linear"
var robust_unbound = ready()
robust_unbound.attribute = "linear"
robust_unbound.policy = "robust"
var critical_big = ready()
critical_big.attribute = "linear"
critical_big.policy = "critical"
critical_big.hard_size_bound = 100
var robust_bound = ready()
robust_bound.attribute = "linear"
robust_bound.policy = "robust"
robust_bound.hard_size_bound = 4
robust_bound.static_size = 4
var unproven_memory = ready()
unproven_memory.attribute = "linear"
unproven_memory.linear_extra_memory_bytes = -1
var over_budget = ready()
over_budget.attribute = "linear"
over_budget.linear_extra_memory_bytes = 5000
step("Verify the selections and refusals")
expect(collection_plan_select(moderate).selected).to_equal(CollectionPlanAlgorithm.Linear)
expect(why(moderate)).to_equal("explicit-linear")
expect(why(robust_unbound)).to_equal("explicit-linear-bound-unproven")
expect(why(critical_big)).to_equal("explicit-linear-bound-unproven")
expect(why(robust_bound)).to_equal("explicit-linear")
expect(why(unproven_memory)).to_equal("explicit-linear-rejected")
expect(collection_plan_select(unproven_memory).linear_rejection).to_equal("memory-estimate-unproven")
expect(collection_plan_select(over_budget).linear_rejection).to_equal("memory-budget-exceeded")
```

</details>

#### honours an explicit hash request unless the key, target, policy or memory forbids it

- Request hash and withdraw one capability at a time
- Verify the reasons
   - Expected: why(ok) equals `explicit-hash`
   - Expected: collection_plan_select(ok).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select(key).hash_rejection equals `key-not-hashable`
   - Expected: collection_plan_select(target).hash_rejection equals `target-hash-unavailable`
   - Expected: collection_plan_select(robust).hash_rejection equals `unbounded-hash-worst-case`
   - Expected: collection_plan_select(memory).hash_rejection equals `memory-budget-exceeded`
   - Expected: why(robust) equals `explicit-hash-rejected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Request hash and withdraw one capability at a time")
var ok = ready()
ok.attribute = "hash"
var key = ok
key.key_hashable = false
var target = ready()
target.attribute = "hash"
target.target_has_hash = false
var robust = ready()
robust.attribute = "hash"
robust.policy = "robust"
var memory = ready()
memory.attribute = "hash"
memory.hash_extra_memory_bytes = 5000
step("Verify the reasons")
expect(why(ok)).to_equal("explicit-hash")
expect(collection_plan_select(ok).selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(collection_plan_select(key).hash_rejection).to_equal("key-not-hashable")
expect(collection_plan_select(target).hash_rejection).to_equal("target-hash-unavailable")
expect(collection_plan_select(robust).hash_rejection).to_equal("unbounded-hash-worst-case")
expect(collection_plan_select(memory).hash_rejection).to_equal("memory-budget-exceeded")
expect(why(robust)).to_equal("explicit-hash-rejected")
```

</details>

#### honours an explicit ordered request unless the key, target, update bound or memory forbids it

- Request ordered and withdraw one capability at a time
- Verify the reasons
   - Expected: why(ok) equals `explicit-ordered`
   - Expected: collection_plan_select(key).ordered_rejection equals `key-not-orderable`
   - Expected: collection_plan_select(target).ordered_rejection equals `target-ordered-unavailable`
   - Expected: collection_plan_select(bound).ordered_rejection equals `ordered-update-bound-unproven`
   - Expected: collection_plan_select(memory).ordered_rejection equals `memory-budget-exceeded`
   - Expected: why(key) equals `explicit-ordered-rejected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Request ordered and withdraw one capability at a time")
var ok = ready()
ok.attribute = "ordered"
var key = ready()
key.attribute = "ordered"
key.key_orderable = false
var target = ready()
target.attribute = "ordered"
target.target_has_ordered = false
var bound = ready()
bound.attribute = "ordered"
bound.ordered_update_bound_proven = false
var memory = ready()
memory.attribute = "ordered"
memory.ordered_extra_memory_bytes = 5000
step("Verify the reasons")
expect(why(ok)).to_equal("explicit-ordered")
expect(collection_plan_select(key).ordered_rejection).to_equal("key-not-orderable")
expect(collection_plan_select(target).ordered_rejection).to_equal("target-ordered-unavailable")
expect(collection_plan_select(bound).ordered_rejection).to_equal("ordered-update-bound-unproven")
expect(collection_plan_select(memory).ordered_rejection).to_equal("memory-budget-exceeded")
expect(why(key)).to_equal("explicit-ordered-rejected")
```

</details>

### Automatic selection

#### picks linear for a small quiet collection from static or admitted-profile evidence

- Offer a small quiet static collection and a small quiet admitted profile
- Verify linear with the matching evidence label
   - Expected: collection_plan_select(static_small).selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: collection_plan_select(static_small).evidence equals `static`
   - Expected: collection_plan_select(profiled).evidence equals `admitted-profile`
   - Expected: why(profiled) equals `small-quiet-collection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer a small quiet static collection and a small quiet admitted profile")
var static_small = ready()
static_small.static_size = 4
static_small.static_lookups = 4
var profiled = ready()
profiled.profile_admitted = true
profiled.profile_size_p95 = 4
profiled.profile_lookups_p95 = 4
step("Verify linear with the matching evidence label")
expect(collection_plan_select(static_small).selected).to_equal(CollectionPlanAlgorithm.Linear)
expect(collection_plan_select(static_small).evidence).to_equal("static")
expect(collection_plan_select(profiled).evidence).to_equal("admitted-profile")
expect(why(profiled)).to_equal("small-quiet-collection")
```

</details>

#### explains why linear was not taken

- Offer a collection that is big, one under lookup pressure, one with unknown cost, one over memory and one lacking a hard bound
- Verify each linear rejection
   - Expected: collection_plan_select(big).linear_rejection equals `size-exceeds-linear-limit`
   - Expected: collection_plan_select(pressure).linear_rejection equals `lookup-pressure`
   - Expected: collection_plan_select(unknown).linear_rejection equals `insufficient-cost-evidence`
   - Expected: collection_plan_select(memory).linear_rejection equals `memory-budget-exceeded`
   - Expected: collection_plan_select(robust).linear_rejection equals `hard-size-bound-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer a collection that is big, one under lookup pressure, one with unknown cost, one over memory and one lacking a hard bound")
var big = ready()
var pressure = ready()
pressure.static_size = 4
var unknown = ready()
unknown.static_size = -1
unknown.static_lookups = -1
var memory = ready()
memory.static_size = 4
memory.static_lookups = 4
memory.linear_extra_memory_bytes = 5000
var robust = ready()
robust.policy = "robust"
robust.static_size = 4
robust.static_lookups = 4
step("Verify each linear rejection")
expect(collection_plan_select(big).linear_rejection).to_equal("size-exceeds-linear-limit")
expect(collection_plan_select(pressure).linear_rejection).to_equal("lookup-pressure")
expect(collection_plan_select(unknown).linear_rejection).to_equal("insufficient-cost-evidence")
expect(collection_plan_select(memory).linear_rejection).to_equal("memory-budget-exceeded")
expect(collection_plan_select(robust).linear_rejection).to_equal("hard-size-bound-unproven")
```

</details>

#### keeps the original when nothing shows pressure

- Offer unknown cost under a moderate policy
- Verify the original is kept for lack of evidence
   - Expected: collection_plan_select(unknown).selected equals `CollectionPlanAlgorithm.Original`
   - Expected: why(unknown) equals `insufficient-cost-evidence`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer unknown cost under a moderate policy")
var unknown = ready()
unknown.static_size = -1
unknown.static_lookups = -1
step("Verify the original is kept for lack of evidence")
expect(collection_plan_select(unknown).selected).to_equal(CollectionPlanAlgorithm.Original)
expect(why(unknown)).to_equal("insufficient-cost-evidence")
```

</details>

#### takes ordered under a robust policy when it is available and keeps the original when it is not

- Select under robust and critical policies with and without an orderable key
- Verify the bounded choice and the fallback
   - Expected: collection_plan_select(robust).selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: why(robust) equals `bounded-lookup-policy`
   - Expected: collection_plan_select(critical).selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: why(unorderable) equals `bounded-algorithm-unavailable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Select under robust and critical policies with and without an orderable key")
var robust = ready()
robust.policy = "robust"
var critical = ready()
critical.policy = "critical"
var unorderable = ready()
unorderable.policy = "robust"
unorderable.key_orderable = false
step("Verify the bounded choice and the fallback")
expect(collection_plan_select(robust).selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(why(robust)).to_equal("bounded-lookup-policy")
expect(collection_plan_select(critical).selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(why(unorderable)).to_equal("bounded-algorithm-unavailable")
```

</details>

#### prefers ordered when admitted profile data shows hash collision pressure

- Offer a profile with many probes and many collisions, then with few collisions, then one lacking an orderable key
- Verify ordered only under real pressure with both candidates available
   - Expected: why(collide) equals `hash-collision-pressure`
   - Expected: collection_plan_select(collide).hash_rejection equals `profile-hash-collisions`
   - Expected: why(calm) equals `lookup-or-size-pressure`
   - Expected: collection_plan_select(calm).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select(no_order).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select(few_probes).selected equals `CollectionPlanAlgorithm.Hash)  # oracle: 10 probes are below the promotion co... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer a profile with many probes and many collisions, then with few collisions, then one lacking an orderable key")
var collide = ready()
collide.profile_admitted = true
collide.profile_size_p95 = 100
collide.profile_lookups_p95 = 100
collide.profile_hash_probes_p95 = 100
collide.profile_hash_collisions_p95 = 50
var calm = ready()
calm.profile_admitted = true
calm.profile_size_p95 = 100
calm.profile_lookups_p95 = 100
calm.profile_hash_probes_p95 = 100
calm.profile_hash_collisions_p95 = 5
var no_order = collide
no_order.key_orderable = false
var few_probes = ready()
few_probes.profile_admitted = true
few_probes.profile_size_p95 = 100
few_probes.profile_lookups_p95 = 100
few_probes.profile_hash_probes_p95 = 10
few_probes.profile_hash_collisions_p95 = 9
step("Verify ordered only under real pressure with both candidates available")
expect(why(collide)).to_equal("hash-collision-pressure")
expect(collection_plan_select(collide).hash_rejection).to_equal("profile-hash-collisions")
expect(why(calm)).to_equal("lookup-or-size-pressure")
expect(collection_plan_select(calm).selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(collection_plan_select(no_order).selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(collection_plan_select(few_probes).selected).to_equal(CollectionPlanAlgorithm.Hash)  # oracle: 10 probes are below the promotion count 32
```

</details>

#### falls back to ordered when hash is unavailable and to the original when neither is

- Offer a key that cannot hash, then a key that can neither hash nor order
- Verify the fallback chain
   - Expected: collection_plan_select(no_hash).selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: why(no_hash) equals `hash-unavailable`
   - Expected: collection_plan_select(neither).selected equals `CollectionPlanAlgorithm.Original`
   - Expected: why(neither) equals `no-proven-candidate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Offer a key that cannot hash, then a key that can neither hash nor order")
var no_hash = ready()
no_hash.key_hashable = false
var neither = ready()
neither.key_hashable = false
neither.key_orderable = false
step("Verify the fallback chain")
expect(collection_plan_select(no_hash).selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(why(no_hash)).to_equal("hash-unavailable")
expect(collection_plan_select(neither).selected).to_equal(CollectionPlanAlgorithm.Original)
expect(why(neither)).to_equal("no-proven-candidate")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `7cdf206836c50fdf01df8b64a55ba2cf25393dbec2e53256d86a2a56217291bf`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `7cdf206836c50fdf01df8b64a55ba2cf25393dbec2e53256d86a2a56217291bf`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `7cdf206836c50fdf01df8b64a55ba2cf25393dbec2e53256d86a2a56217291bf`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/compiler/35.semantics/coverage/collection_plan_selection_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_plan_selection_mcdc_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/35.semantics/coverage/collection_plan_selection_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
doc/06_spec/01_unit/compiler/35.semantics/coverage/collection_plan_selection_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
