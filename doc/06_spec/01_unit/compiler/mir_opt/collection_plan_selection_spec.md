# collection_plan_selection_spec

> Executable spec of the guarded collection physical plan selector for the MIR

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 31 | 31 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_selection_spec

Executable spec of the guarded collection physical plan selector for the MIR

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir_opt/collection_plan_selection_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the guarded collection physical plan selector for the MIR
optimizer maintainers who own
`src/compiler/60.mir_opt/mir_opt/collection_plan_selection.spl`. Given a
`CollectionSelectionFacts` record (collection kind, semantic proofs, target
capabilities, policy, attribute, static and profile cost evidence, hard size
bound and memory bounds) `collection_plan_select` returns a
`CollectionPlanDecision`: Original, Linear, Hash or Ordered, with a reason, the
evidence used, and one rejection reason per refused candidate. The contract is
fail closed: with a missing semantic proof, an unmet P0 correctness gate, an
unknown or malformed memory fact, or a contradictory size bound the selector
keeps Original and says why.

## Operator workflow
Run: `simple test test/01_unit/compiler/mir_opt/collection_plan_selection_spec.spl`
from the repository root. `safe_collection_facts()` builds a fully proven set
(linear limit 8, lookup promotion count 32, budget 1024 bytes, Hash bound 256,
Ordered bound 128, Linear bound 0); each scenario changes one fact and reads
the decision. Scenarios sweep the four policies (moderate, strict, robust,
critical) and four attributes (auto, linear, hash, ordered) where the rule
must hold for all of them.

## Compatibility and limitations
Memory fixtures are independent upper bounds on peak extra live bytes of the
candidate above Original; -1 means unknown and values below -1 are invalid.
They feed the real selector and are not measurements of concrete container
allocations. Compiler cost production, actual lowering and runtime memory
evidence stay outside this spec. Authored in two stages: the memory admission
cases were committed test-first (`0131dfae5bf`) before the selector change
(`69043e3fd64`); the older non-memory fixtures now supply explicit bounds so
their semantic and policy assertions stay meaningful.

## Verification guidance and troubleshooting
A decision that is not Original when it should be means a proof or admission
gate opened without evidence. A wrong `reason` string names the rule that
fired first, so check the order: correctness gate, semantic proof, memory
validity, size bound contradiction, then cost evidence. A wrong
`hash_rejection`, `ordered_rejection` or `linear_rejection` means the per
candidate rejection lost its cause. A failure only at the largest byte counts
points to arithmetic overflow in the budget comparison.

## Scenarios

### guarded collection physical plan selection

#### requires a memory budget for every policy and attribute

- Remove the memory budget for every policy and attribute pair and run the selector
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `memory-budget-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Remove the memory budget for every policy and attribute pair and run the selector")
# @req REQ-PSC-005
for policy in ["moderate", "strict", "robust", "critical"]:
    for attribute in ["auto", "linear", "hash", "ordered"]:
        var facts = safe_collection_facts()
        facts.policy = policy
        facts.attribute = attribute
        facts.memory_budget_bytes = -1
        facts.static_size = 2
        facts.static_lookups = 3
        facts.hard_size_bound = 2
        val decision = collection_plan_select(facts)
        expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
        expect(decision.reason).to_equal("memory-budget-unproven")
```

</details>

#### does not let a profile supply a missing memory budget

- Admit a hot profile while the memory budget stays unknown
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `memory-budget-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a hot profile while the memory budget stays unknown")
var facts = safe_collection_facts()
facts.memory_budget_bytes = -1
facts.profile_admitted = true
facts.profile_size_p95 = 1000
facts.profile_lookups_p95 = 10000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("memory-budget-unproven")
```

</details>

#### retains semantic and correctness blockers before an unknown memory budget

- Break equality purity and then the P0 correctness gate while the budget is unknown
   - Expected: collection_plan_select(facts).reason equals `semantic-proof-missing`
   - Expected: collection_plan_select(facts).reason equals `p0-correctness-gate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Break equality purity and then the P0 correctness gate while the budget is unknown")
var facts = safe_collection_facts()
facts.memory_budget_bytes = -1
facts.equality_pure = false
expect(collection_plan_select(facts).reason).to_equal("semantic-proof-missing")
facts.p0_correctness_ready = false
expect(collection_plan_select(facts).reason).to_equal("p0-correctness-gate")
```

</details>

#### rejects every malformed negative memory fact

- Set each memory fact below the -1 unknown marker in turn and run the selector
   - Expected: collection_plan_select(facts).reason equals `invalid-memory-facts`
   - Expected: collection_plan_select(facts).reason equals `invalid-memory-facts`
   - Expected: collection_plan_select(facts).reason equals `invalid-memory-facts`
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `invalid-memory-facts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Set each memory fact below the -1 unknown marker in turn and run the selector")
var facts = safe_collection_facts()
facts.attribute = "hash"
facts.memory_budget_bytes = -2
expect(collection_plan_select(facts).reason).to_equal("invalid-memory-facts")
facts.memory_budget_bytes = 1024
facts.linear_extra_memory_bytes = -2
expect(collection_plan_select(facts).reason).to_equal("invalid-memory-facts")
facts.linear_extra_memory_bytes = 0
facts.hash_extra_memory_bytes = -2
expect(collection_plan_select(facts).reason).to_equal("invalid-memory-facts")
facts.hash_extra_memory_bytes = 256
facts.ordered_extra_memory_bytes = -2
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("invalid-memory-facts")
```

</details>

#### rejects explicit algorithms whose memory estimate is unknown

- Pin each algorithm by attribute while its own memory estimate is unknown
   - Expected: linear.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: linear.reason equals `explicit-linear-rejected`
   - Expected: linear.linear_rejection equals `memory-estimate-unproven`
   - Expected: hashed.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: hashed.hash_rejection equals `memory-estimate-unproven`
   - Expected: ordered.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: ordered.ordered_rejection equals `memory-estimate-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pin each algorithm by attribute while its own memory estimate is unknown")
var facts = safe_collection_facts()
facts.attribute = "linear"
facts.linear_extra_memory_bytes = -1
val linear = collection_plan_select(facts)
expect(linear.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(linear.reason).to_equal("explicit-linear-rejected")
expect(linear.linear_rejection).to_equal("memory-estimate-unproven")
facts.attribute = "hash"
facts.hash_extra_memory_bytes = -1
val hashed = collection_plan_select(facts)
expect(hashed.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(hashed.hash_rejection).to_equal("memory-estimate-unproven")
facts.attribute = "ordered"
facts.ordered_extra_memory_bytes = -1
val ordered = collection_plan_select(facts)
expect(ordered.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(ordered.ordered_rejection).to_equal("memory-estimate-unproven")
```

</details>

#### accepts zero and exact memory bounds but rejects one byte over for explicit algorithms

- Set each candidate bound to the budget and then to one byte over for zero and 256 bytes
   - Expected: collection_plan_select(facts).selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: collection_plan_select(facts).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select(facts).selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.hash_rejection equals `memory-budget-exceeded`
   - Expected: decision.ordered_rejection equals `memory-budget-exceeded`
   - Expected: collection_plan_select(facts).linear_rejection equals `memory-budget-exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Set each candidate bound to the budget and then to one byte over for zero and 256 bytes")
for budget in [0, 256]:
    var facts = safe_collection_facts()
    facts.memory_budget_bytes = budget
    facts.linear_extra_memory_bytes = budget
    facts.hash_extra_memory_bytes = budget
    facts.ordered_extra_memory_bytes = budget
    facts.attribute = "linear"
    expect(collection_plan_select(facts).selected).to_equal(CollectionPlanAlgorithm.Linear)
    facts.attribute = "hash"
    expect(collection_plan_select(facts).selected).to_equal(CollectionPlanAlgorithm.Hash)
    facts.attribute = "ordered"
    expect(collection_plan_select(facts).selected).to_equal(CollectionPlanAlgorithm.Ordered)
    facts.linear_extra_memory_bytes = budget + 1
    facts.hash_extra_memory_bytes = budget + 1
    facts.ordered_extra_memory_bytes = budget + 1
    for attribute in ["linear", "hash", "ordered"]:
        facts.attribute = attribute
        val decision = collection_plan_select(facts)
        expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
        expect(decision.hash_rejection).to_equal("memory-budget-exceeded")
        expect(decision.ordered_rejection).to_equal("memory-budget-exceeded")
    facts.attribute = "linear"
    expect(collection_plan_select(facts).linear_rejection).to_equal("memory-budget-exceeded")
```

</details>

#### falls back to a fitting ordered candidate when hash exceeds the memory cap

- Use a hot static set whose hash bound exceeds a 128 byte budget under moderate and strict policy
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: decision.hash_rejection equals `memory-budget-exceeded`
   - Expected: decision.ordered_rejection equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Use a hot static set whose hash bound exceeds a 128 byte budget under moderate and strict policy")
for policy in ["moderate", "strict"]:
    var facts = safe_collection_facts()
    facts.policy = policy
    facts.static_size = 100
    facts.static_lookups = 1000
    facts.memory_budget_bytes = 128
    val decision = collection_plan_select(facts)
    expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
    expect(decision.hash_rejection).to_equal("memory-budget-exceeded")
    expect(decision.ordered_rejection).to_equal("")
```

</details>

#### keeps original when every pressured candidate exceeds the memory cap

- Use a hot static set with a zero budget so no candidate fits
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `no-proven-candidate`
   - Expected: decision.hash_rejection equals `memory-budget-exceeded`
   - Expected: decision.ordered_rejection equals `memory-budget-exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Use a hot static set with a zero budget so no candidate fits")
var facts = safe_collection_facts()
facts.static_size = 100
facts.static_lookups = 1000
facts.memory_budget_bytes = 0
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("no-proven-candidate")
expect(decision.hash_rejection).to_equal("memory-budget-exceeded")
expect(decision.ordered_rejection).to_equal("memory-budget-exceeded")
```

</details>

#### does not invent alternative cost pressure when small quiet linear memory is unknown

- Make a small quiet set whose linear estimate is unknown
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `insufficient-cost-evidence`
   - Expected: decision.linear_rejection equals `memory-estimate-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Make a small quiet set whose linear estimate is unknown")
var facts = safe_collection_facts()
facts.static_size = 2
facts.static_lookups = 3
facts.linear_extra_memory_bytes = -1
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("insufficient-cost-evidence")
expect(decision.linear_rejection).to_equal("memory-estimate-unproven")
```

</details>

#### enforces ordered memory caps under bounded policies even with admitted profiles

- Admit a hot profile under robust and critical policy with a zero budget
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `bounded-algorithm-unavailable`
   - Expected: decision.ordered_rejection equals `memory-budget-exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a hot profile under robust and critical policy with a zero budget")
for policy in ["robust", "critical"]:
    var facts = safe_collection_facts()
    facts.policy = policy
    facts.profile_admitted = true
    facts.profile_size_p95 = 1000
    facts.profile_lookups_p95 = 10000
    facts.memory_budget_bytes = 0
    val decision = collection_plan_select(facts)
    expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
    expect(decision.reason).to_equal("bounded-algorithm-unavailable")
    expect(decision.ordered_rejection).to_equal("memory-budget-exceeded")
```

</details>

#### does not select a collision-driven ordered alternative above the memory cap

- Admit collision heavy hash metrics while the ordered bound is one byte over the budget
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: decision.ordered_rejection equals `memory-budget-exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit collision heavy hash metrics while the ordered bound is one byte over the budget")
var facts = safe_collection_facts()
facts.profile_admitted = true
facts.profile_size_p95 = 100
facts.profile_lookups_p95 = 1000
facts.profile_hash_probes_p95 = 100
facts.profile_hash_collisions_p95 = 40
facts.memory_budget_bytes = 256
facts.ordered_extra_memory_bytes = 257
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(decision.ordered_rejection).to_equal("memory-budget-exceeded")
```

</details>

#### compares maximum i64 byte counts without overflow

- Compare the maximum i64 hash bound with an equal budget and with a budget one byte smaller
   - Expected: collection_plan_select(facts).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.hash_rejection equals `memory-budget-exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compare the maximum i64 hash bound with an equal budget and with a budget one byte smaller")
var facts = safe_collection_facts()
facts.attribute = "hash"
facts.memory_budget_bytes = 9223372036854775807
facts.hash_extra_memory_bytes = 9223372036854775807
expect(collection_plan_select(facts).selected).to_equal(CollectionPlanAlgorithm.Hash)
facts.memory_budget_bytes = 9223372036854775806
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.hash_rejection).to_equal("memory-budget-exceeded")
```

</details>

#### rejects a static-only contradiction without an admitted profile

- Set a static size of 100 against a hard bound of 2 under critical policy
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `contradictory-size-bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Set a static size of 100 against a hard bound of 2 under critical policy")
var facts = safe_collection_facts()
facts.policy = "critical"
facts.static_size = 100
facts.hard_size_bound = 2
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("contradictory-size-bound")
```

</details>

#### rejects static sizes contradicting a hard bound before attributes or profiles

- Sweep policies and attributes with a static size above the hard bound and a profile that agrees with it
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `contradictory-size-bound`
   - Expected: decision.evidence equals `none`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Sweep policies and attributes with a static size above the hard bound and a profile that agrees with it")
for policy in ["moderate", "strict", "robust", "critical"]:
    for attribute in ["auto", "linear", "hash", "ordered"]:
        var facts = safe_collection_facts()
        facts.policy = policy
        facts.attribute = attribute
        facts.static_size = 100
        facts.hard_size_bound = 2
        facts.profile_admitted = true
        facts.profile_size_p95 = 2
        facts.profile_lookups_p95 = 3
        val decision = collection_plan_select(facts)
        expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
        expect(decision.reason).to_equal("contradictory-size-bound")
        expect(decision.evidence).to_equal("none")
```

</details>

#### rejects admitted profile sizes above a hard bound

- Sweep policies and attributes with an admitted profile size above the hard bound
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `contradictory-size-bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Sweep policies and attributes with an admitted profile size above the hard bound")
for policy in ["moderate", "strict", "robust", "critical"]:
    for attribute in ["auto", "linear", "hash", "ordered"]:
        var facts = safe_collection_facts()
        facts.policy = policy
        facts.attribute = attribute
        facts.static_size = 2
        facts.hard_size_bound = 2
        facts.profile_admitted = true
        facts.profile_size_p95 = 100
        facts.profile_lookups_p95 = 3
        val decision = collection_plan_select(facts)
        expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
        expect(decision.reason).to_equal("contradictory-size-bound")
```

</details>

#### accepts exact and zero hard bounds with consistent evidence

- Make static and profile sizes equal to a hard bound of zero and of two
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: decision.reason equals `small-quiet-collection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Make static and profile sizes equal to a hard bound of zero and of two")
for size in [0, 2]:
    var facts = safe_collection_facts()
    facts.policy = "critical"
    facts.static_size = size
    facts.static_lookups = 3
    facts.hard_size_bound = size
    facts.profile_admitted = true
    facts.profile_size_p95 = size
    facts.profile_lookups_p95 = 3
    val decision = collection_plan_select(facts)
    expect(decision.selected).to_equal(CollectionPlanAlgorithm.Linear)
    expect(decision.reason).to_equal("small-quiet-collection")
```

</details>

#### ignores stale unadmitted profile sizes when validating the hard bound

- Leave an oversized profile unadmitted next to a consistent static size
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: decision.evidence equals `static`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Leave an oversized profile unadmitted next to a consistent static size")
var facts = safe_collection_facts()
facts.policy = "critical"
facts.static_size = 2
facts.static_lookups = 3
facts.hard_size_bound = 2
facts.profile_size_p95 = 100
facts.profile_lookups_p95 = 1000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Linear)
expect(decision.evidence).to_equal("static")
```

</details>

#### refuses all substitutions before P0 correctness gates

- Pin hash by attribute while the P0 correctness gate is not ready
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `p0-correctness-gate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pin hash by attribute while the P0 correctness gate is not ready")
var facts = safe_collection_facts()
facts.p0_correctness_ready = false
facts.attribute = "hash"
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("p0-correctness-gate")
```

</details>

#### requires semantic proof even when profile heat is high

- Admit a hot profile while equality purity is unproven
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `semantic-proof-missing`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a hot profile while equality purity is unproven")
var facts = safe_collection_facts()
facts.equality_pure = false
facts.profile_admitted = true
facts.profile_size_p95 = 1000
facts.profile_lookups_p95 = 10000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("semantic-proof-missing")
```

</details>

#### selects hash from an admitted hot profile under moderate policy

- Admit a profile of 1000 elements and 10000 lookups under moderate policy
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: decision.evidence equals `admitted-profile`
   - Expected: decision.linear_rejection equals `size-exceeds-linear-limit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a profile of 1000 elements and 10000 lookups under moderate policy")
var facts = safe_collection_facts()
facts.profile_admitted = true
facts.profile_size_p95 = 1000
facts.profile_lookups_p95 = 10000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(decision.evidence).to_equal("admitted-profile")
expect(decision.linear_rejection).to_equal("size-exceeds-linear-limit")
```

</details>

#### uses measured hash collision pressure only for automatic selection

- Admit a profile with 40 collisions in 100 probes and select automatically
   - Expected: automatic.selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: automatic.reason equals `hash-collision-pressure`
   - Expected: automatic.hash_rejection equals `profile-hash-collisions`
   - Expected: explicit.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select(facts).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select(facts).selected equals `CollectionPlanAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a profile with 40 collisions in 100 probes and select automatically")
var facts = safe_collection_facts()
facts.profile_admitted = true
facts.profile_size_p95 = 100
facts.profile_lookups_p95 = 1000
facts.profile_hash_probes_p95 = 100
facts.profile_hash_collisions_p95 = 40
val automatic = collection_plan_select(facts)
expect(automatic.selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(automatic.reason).to_equal("hash-collision-pressure")
expect(automatic.hash_rejection).to_equal("profile-hash-collisions")
facts.attribute = "hash"
val explicit = collection_plan_select(facts)
expect(explicit.selected).to_equal(CollectionPlanAlgorithm.Hash)
facts.attribute = "auto"
facts.profile_hash_collisions_p95 = 4
expect(collection_plan_select(facts).selected).to_equal(CollectionPlanAlgorithm.Hash)
facts.profile_hash_collisions_p95 = 40
facts.target_has_ordered = false
expect(collection_plan_select(facts).selected).to_equal(CollectionPlanAlgorithm.Hash)
```

</details>

#### rejects incomplete or contradictory paired hash metrics

- Supply probes without collisions and then collisions above probes
   - Expected: collection_plan_select(facts).reason equals `invalid-profile-hash-facts`
   - Expected: collection_plan_select(facts).reason equals `invalid-profile-hash-facts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Supply probes without collisions and then collisions above probes")
var facts = safe_collection_facts()
facts.profile_admitted = true
facts.profile_size_p95 = 100
facts.profile_lookups_p95 = 1000
facts.profile_hash_probes_p95 = 10
expect(collection_plan_select(facts).reason).to_equal("invalid-profile-hash-facts")
facts.profile_hash_collisions_p95 = 11
expect(collection_plan_select(facts).reason).to_equal("invalid-profile-hash-facts")
```

</details>

#### uses linear storage for a measured small quiet set

- Admit a profile of two elements and three lookups
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Linear`
   - Expected: decision.reason equals `small-quiet-collection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a profile of two elements and three lookups")
var facts = safe_collection_facts()
facts.profile_admitted = true
facts.profile_size_p95 = 2
facts.profile_lookups_p95 = 3
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Linear)
expect(decision.reason).to_equal("small-quiet-collection")
```

</details>

#### does not invent cost evidence when static and profile facts are absent

- Run the selector on fully proven facts with no cost evidence
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `insufficient-cost-evidence`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the selector on fully proven facts with no cost evidence")
val decision = collection_plan_select(safe_collection_facts())
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("insufficient-cost-evidence")
```

</details>

#### uses the ordered candidate in critical mode and rejects hash

- Use a hot static set under critical policy
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: decision.hash_rejection equals `unbounded-hash-worst-case`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Use a hot static set under critical policy")
var facts = safe_collection_facts()
facts.policy = "critical"
facts.static_size = 100
facts.static_lookups = 1000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(decision.hash_rejection).to_equal("unbounded-hash-worst-case")
```

</details>

#### rejects explicit hash in critical mode instead of silently changing intent

- Pin hash by attribute under critical policy
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `explicit-hash-rejected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pin hash by attribute under critical policy")
var facts = safe_collection_facts()
facts.policy = "critical"
facts.attribute = "hash"
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("explicit-hash-rejected")
```

</details>

#### does not treat a small p95 as a hard critical bound

- Admit a tiny profile under critical policy without a hard size bound
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: decision.reason equals `bounded-lookup-policy`
   - Expected: decision.linear_rejection equals `hard-size-bound-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a tiny profile under critical policy without a hard size bound")
var facts = safe_collection_facts()
facts.policy = "critical"
facts.profile_admitted = true
facts.profile_size_p95 = 2
facts.profile_lookups_p95 = 3
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(decision.reason).to_equal("bounded-lookup-policy")
expect(decision.linear_rejection).to_equal("hard-size-bound-unproven")
```

</details>

#### rejects explicit linear storage without a proved critical size bound

- Pin linear by attribute under critical policy without a hard size bound
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `explicit-linear-bound-unproven`
   - Expected: decision.linear_rejection equals `hard-size-bound-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pin linear by attribute under critical policy without a hard size bound")
var facts = safe_collection_facts()
facts.policy = "critical"
facts.attribute = "linear"
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("explicit-linear-bound-unproven")
expect(decision.linear_rejection).to_equal("hard-size-bound-unproven")
```

</details>

#### rejects the sorted-vector ordered candidate when updates need a hard bound

- Withdraw the ordered update bound proof under critical policy
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.ordered_rejection equals `ordered-update-bound-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Withdraw the ordered update bound proof under critical policy")
var facts = safe_collection_facts()
facts.policy = "critical"
facts.ordered_update_bound_proven = false
facts.static_size = 100
facts.static_lookups = 1000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.ordered_rejection).to_equal("ordered-update-bound-unproven")
```

</details>

#### falls back to ordered only when a hash candidate is unavailable

- Make the key unhashable for a hot static set
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: decision.hash_rejection equals `key-not-hashable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Make the key unhashable for a hot static set")
var facts = safe_collection_facts()
facts.key_hashable = false
facts.static_size = 100
facts.static_lookups = 1000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(decision.hash_rejection).to_equal("key-not-hashable")
```

</details>

#### keeps the original algorithm when no safe candidate exists

- Make the key neither hashable nor orderable for a hot static set
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: decision.reason equals `no-proven-candidate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Make the key neither hashable nor orderable for a hot static set")
var facts = safe_collection_facts()
facts.key_hashable = false
facts.key_orderable = false
facts.static_size = 100
facts.static_lookups = 1000
val decision = collection_plan_select(facts)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(decision.reason).to_equal("no-proven-candidate")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 31 |
| Active scenarios | 31 |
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

- Canonical SPipe generation for source `b2492fb6b5c39a5c83153b895c4c263b7f5789d99d7e33a4e428269009820a9c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `b2492fb6b5c39a5c83153b895c4c263b7f5789d99d7e33a4e428269009820a9c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `b2492fb6b5c39a5c83153b895c4c263b7f5789d99d7e33a4e428269009820a9c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/mir_opt/collection_plan_selection_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir_opt/collection_plan_selection_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/mir_opt/collection_plan_selection_spec.spl:84:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'requires a memory budget for every policy and attribute' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir_opt/collection_plan_selection_spec.spl:100:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not let a profile supply a missing memory budget' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir_opt/collection_plan_selection_spec.spl:111:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains semantic and correctness blockers before an unknown memory budget' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/mir_opt/collection_plan_selection_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
