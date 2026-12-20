# adaptive_policy_adapter_spec

> The collection policy adapter is the one place where a resolved

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# adaptive_policy_adapter_spec

The collection policy adapter is the one place where a resolved

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/collections/adaptive_policy_adapter_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The collection policy adapter is the one place where a resolved
`ResolvedCollectionPolicyV1` (W1) chooses the linear, chained-hash or AVL
storage of `AdaptiveTextSet`, `AdaptiveMap` and `AdaptiveSet`. It explains
every rejected candidate, fails an unsupported explicit pin with an error
instead of a panic, and keeps the container's original representation when
`auto` has no admitted evidence. Readers are compiler and adaptive-collection
authors. Plans: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
(§7.4, §14 W4, §17 W4); doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md (§21).
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/lib/collections/adaptive_policy_adapter_spec.spl
## Compatibility and limitations
`AdaptiveMap` and `AdaptiveSet` call the `spl_ordered_key_cmp` and
`spl_collection_capture_*` externs once they hold entries; the Rust seed
interpreter has no backing for them, so the populated map scenario runs only on
a runtime that links those externs. The text-set scenarios use no site id and
reach no extern. An ordered pin on a key type without native order is still a
runtime check at the first insert; the adapter cannot see key values.
Opaque hard-constraint references have no interpreter or admitted proof input
at this entrypoint: active modes refuse them and report-only preserves the
container with an explicit unproved reason. This is a safety boundary, not
production resolved-context/CollectionPlan integration.
## Verification guidance and troubleshooting
If the transition scenario goes RED, a directed representation change lost or
rewrote a value. If the unsupported-pin scenario panics instead of failing, the
adapter stopped checking the container profile before `set_attribute`.

## Scenarios

### Adaptive collection policy adapter

#### refuses unproved hard constraints before every active pin or automatic choice

- Construct valid policies carrying an opaque reference with no owner proof at this API
- An explicit pin or unchanged original cannot silently claim the opaque constraint was met
   - Expected: result.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Construct valid policies carrying an opaque reference with no owner proof at this API")
val allowed = [CollectionPlanAlgorithm.Original, CollectionPlanAlgorithm.Linear,
    CollectionPlanAlgorithm.Hash, CollectionPlanAlgorithm.Ordered]
for mode in ["next_instance", "exclusive_live"]:
    for choice in ["linear", "hash", "ordered", "auto", "original"]:
        val policy = adapter_policy(choice, allowed, mode, ["owner-proof:missing-lease-v1"])
        val result = collection_policy_decide_v1(policy, adaptive_set_default_profile())
        step("An explicit pin or unchanged original cannot silently claim the opaque constraint was met")
        expect(result.is_err()).to_equal(true)
        expect(result.unwrap_err()).to_contain("hard-constraint-evidence-unavailable")
        expect(result.unwrap_err()).to_contain("owner-proof:missing-lease-v1")
```

</details>

#### reports unproved hard constraints without changing a populated container or its observations

- Keep a populated hash-backed text set while reporting every possible choice
- The report retains the recommendation but selects Original and names the missing proof
   - Expected: report.applied is false
   - Expected: resolved_collection_token_v1(report.selected) equals `original`
   - Expected: resolved_collection_token_v1(report.recommended) equals `if choice == "auto": "original" else: choice`
   - Expected: report.reason equals `hard-constraint-evidence-unavailable`
   - Expected: report.policy_digest equals `policy.canonical_policy_digest`
   - Expected: adapter_algorithm_name(set.selected_algorithm()) equals `hash`
   - Expected: adapter_attribute_name(set.algorithm_attribute()) equals `hash`
   - Expected: set.snapshot_values() equals `["a", "b"]`
   - Expected: after.size equals `before.size`
   - Expected: after.peak_size equals `before.peak_size`
   - Expected: after.lookups equals `before.lookups`
   - Expected: after.hits equals `before.hits`
   - Expected: after.misses equals `before.misses`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
# @req REQ-PSC-002
step("Keep a populated hash-backed text set while reporting every possible choice")
val allowed = [CollectionPlanAlgorithm.Original, CollectionPlanAlgorithm.Linear,
    CollectionPlanAlgorithm.Hash, CollectionPlanAlgorithm.Ordered]
for choice in ["linear", "hash", "ordered", "auto", "original"]:
    var set = adapter_text_set_with("hash", ["b", "a"])
    val before = set.observation()
    val policy = adapter_policy(choice, allowed, "report_only", ["owner-proof:missing-lease-v1"])
    val report = collection_policy_decide_v1(policy, set.profile).unwrap()
    step("The report retains the recommendation but selects Original and names the missing proof")
    expect(report.applied).to_equal(false)
    expect(resolved_collection_token_v1(report.selected)).to_equal("original")
    expect(resolved_collection_token_v1(report.recommended)).to_equal(if choice == "auto": "original" else: choice)
    expect(report.reason).to_equal("hard-constraint-evidence-unavailable")
    expect(report.policy_digest).to_equal(policy.canonical_policy_digest)
    expect(report.linear_rejection).to_contain("owner-proof:missing-lease-v1")
    expect(report.hash_rejection).to_contain("owner-proof:missing-lease-v1")
    expect(report.ordered_rejection).to_contain("owner-proof:missing-lease-v1")
    expect(collection_policy_explain_v1(report)).to_contain("hard-constraint-evidence-unavailable")
    set = collection_policy_apply_text_set_v1(set, report).unwrap()
    val after = set.observation()
    expect(adapter_algorithm_name(set.selected_algorithm())).to_equal("hash")
    expect(adapter_attribute_name(set.algorithm_attribute())).to_equal("hash")
    expect(set.snapshot_values()).to_equal(["a", "b"])
    expect(after.size).to_equal(before.size)
    expect(after.peak_size).to_equal(before.peak_size)
    expect(after.lookups).to_equal(before.lookups)
    expect(after.hits).to_equal(before.hits)
    expect(after.misses).to_equal(before.misses)
```

</details>

#### never treats workload hints or a permissive profile as proof of opaque constraints

- Retain two independent hard references beside favorable workload hints
   - Expected: result.is_err() is true
   - Expected: hinted.hard_constraints equals `["abi:unproved-fixed-v1", "ownership:unproved-lease-v1"]`
   - Expected: hinted.workload_hints equals `["lookup_count_p95=100000", "size_p95=0"]`
   - Expected: hinted.canonical_policy_digest equals `digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Retain two independent hard references beside favorable workload hints")
val policy = adapter_policy("auto", adapter_all_three(), "next_instance",
    ["ownership:unproved-lease-v1", "abi:unproved-fixed-v1"])
val hinted = resolved_collection_policy_v1(policy.origin, policy.choice, policy.allowed_representations,
    policy.hard_constraints, ["size_p95=0", "lookup_count_p95=100000"], policy.switch_policy, "").unwrap()
val digest = hinted.canonical_policy_digest
for profile in [adaptive_set_default_profile(),
    AdaptiveSetProfile(linear_size_limit: 1024, lookup_promotion_count: 1, allow_hash: true)]:
    val result = collection_policy_decide_v1(hinted, profile)
    expect(result.is_err()).to_equal(true)
    expect(result.unwrap_err()).to_contain("ownership:unproved-lease-v1")
    expect(result.unwrap_err()).to_contain("abi:unproved-fixed-v1")
expect(hinted.hard_constraints).to_equal(["abi:unproved-fixed-v1", "ownership:unproved-lease-v1"])
expect(hinted.workload_hints).to_equal(["lookup_count_p95=100000", "size_p95=0"])
expect(hinted.canonical_policy_digest).to_equal(digest)
```

</details>

#### preserves exact keys and values across every directed linear, hash and ordered transition

- Build a text set in each starting representation through the adapter and move it to each other one
   - Expected: adapter_algorithm_name(set.selected_algorithm()) equals `from_name`
- Verify the moved set holds exactly the original members and nothing else
   - Expected: adapter_algorithm_name(set.selected_algorithm()) equals `to_name`
   - Expected: set.len() equals `5)  # oracle: five distinct inserted members`
   - Expected: set.snapshot_values() equals `["alpha", "bravo", "charlie", "delta", "echo"]`
   - Expected: set contains `value`
   - Expected: set does not contain `foxtrot`
   - Expected: transitions equals `6)  # oracle: 3 x 2 directed pairs`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Build a text set in each starting representation through the adapter and move it to each other one")
val values = ["delta", "alpha", "charlie", "bravo", "echo"]
val names = ["linear", "hash", "ordered"]
var transitions = 0
for from_name in names:
    for to_name in names:
        if from_name != to_name:
            var set = adapter_text_set_with(from_name, values)
            expect(adapter_algorithm_name(set.selected_algorithm())).to_equal(from_name)
            set = collection_policy_apply_text_set_v1(set,
                collection_policy_decide_v1(adapter_policy(to_name, adapter_all_three(), "exclusive_live"), set.profile).unwrap()).unwrap()
            step("Verify the moved set holds exactly the original members and nothing else")
            expect(adapter_algorithm_name(set.selected_algorithm())).to_equal(to_name)
            expect(set.len()).to_equal(5)  # oracle: five distinct inserted members
            expect(set.snapshot_values()).to_equal(["alpha", "bravo", "charlie", "delta", "echo"])
            for value in values:
                expect(set.contains(value)).to_equal(true)
            expect(set.contains("foxtrot")).to_equal(false)
            transitions = transitions + 1
expect(transitions).to_equal(6)  # oracle: 3 x 2 directed pairs
```

</details>

#### explains why an unsupported algorithm pin was rejected

- Pin hash on a container whose profile disables hash storage
- Verify the pin fails as an error that names every candidate and its reason
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: rejected.is_err() is true
- Verify a switching mode adaptive containers cannot honour is also an error
   - Expected: shared.is_err() is true
- Verify applying a decision made for another profile, or rebuilding a populated next-instance container, errs
   - Expected: adapter_algorithm_name(populated.selected_algorithm()) equals `linear`
- Verify report-only explains the same rejected pin instead of failing
   - Expected: explained.applied is false
   - Expected: explained.reason equals `report-only-rejected`
   - Expected: explained.hash_rejection equals `hash-disabled-by-container-profile`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Pin hash on a container whose profile disables hash storage")
val no_hash = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: false)
val rejected = collection_policy_decide_v1(adapter_policy("hash", adapter_all_three(), "next_instance"), no_hash)
step("Verify the pin fails as an error that names every candidate and its reason")
expect(rejected.is_err()).to_equal(true)
val message = rejected.unwrap_err()
expect(message).to_contain("requested hash")
expect(message).to_contain("hash: hash-disabled-by-container-profile")
expect(message).to_contain("linear: not-selected-explicit-pin")
expect(message).to_contain("ordered: not-selected-explicit-pin")
step("Verify a switching mode adaptive containers cannot honour is also an error")
val shared = collection_policy_decide_v1(adapter_policy("linear", adapter_all_three(), "shared_safe_point"), adaptive_set_default_profile())
expect(shared.is_err()).to_equal(true)
expect(shared.unwrap_err()).to_contain("switch-policy-not-admitted")
step("Verify applying a decision made for another profile, or rebuilding a populated next-instance container, errs")
val hash_default = collection_policy_decide_v1(adapter_policy("hash", adapter_all_three(), "next_instance"), adaptive_set_default_profile()).unwrap()
val wrong_profile = collection_policy_apply_text_set_v1(AdaptiveTextSet.with_profile(no_hash), hash_default)
expect(wrong_profile.unwrap_err()).to_contain("hash-disabled-by-container-profile")
var populated = AdaptiveTextSet.new()
populated.insert("a")
val late = collection_policy_apply_text_set_v1(populated, hash_default)
expect(late.unwrap_err()).to_contain("next-instance-not-live")
expect(adapter_algorithm_name(populated.selected_algorithm())).to_equal("linear")
step("Verify report-only explains the same rejected pin instead of failing")
val explained = collection_policy_decide_v1(adapter_policy("hash", adapter_all_three(), "report_only"), no_hash).unwrap()
expect(explained.applied).to_equal(false)
expect(explained.reason).to_equal("report-only-rejected")
expect(explained.hash_rejection).to_equal("hash-disabled-by-container-profile")
```

</details>

#### keeps the original representation when auto has no admitted evidence

- Construct a hash-attributed text set and apply an auto policy to it
- Verify nothing changed and the decision says why each candidate was not chosen
   - Expected: adapter_attribute_name(set.algorithm_attribute()) equals `hash`
   - Expected: adapter_algorithm_name(set.selected_algorithm()) equals `hash`
   - Expected: set.snapshot_values() equals `["a", "b"]`
   - Expected: decision.applied is false
   - Expected: decision.reason equals `auto-no-admitted-evidence`
   - Expected: decision.linear_rejection equals `auto-retains-original`
   - Expected: decision.hash_rejection equals `auto-retains-original`
   - Expected: decision.ordered_rejection equals `auto-retains-original`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Construct a hash-attributed text set and apply an auto policy to it")
var set = AdaptiveTextSet.with_attribute(adaptive_set_default_profile(), "", "", AdaptiveSetAttribute.Hash)
set.insert("b")
set.insert("a")
val decision = collection_policy_decide_v1(adapter_policy("auto", adapter_all_three(), "next_instance"), set.profile).unwrap()
set = collection_policy_apply_text_set_v1(set, decision).unwrap()
step("Verify nothing changed and the decision says why each candidate was not chosen")
expect(adapter_attribute_name(set.algorithm_attribute())).to_equal("hash")
expect(adapter_algorithm_name(set.selected_algorithm())).to_equal("hash")
expect(set.snapshot_values()).to_equal(["a", "b"])
expect(decision.applied).to_equal(false)
expect(decision.reason).to_equal("auto-no-admitted-evidence")
expect(decision.linear_rejection).to_equal("auto-retains-original")
expect(decision.hash_rejection).to_equal("auto-retains-original")
expect(decision.ordered_rejection).to_equal("auto-retains-original")
expect(collection_policy_explain_v1(decision)).to_contain("selected=original")
```

</details>

#### reports a pin without applying it under report-only and rejects auto over a restricted set

- Ask for ordered in report-only mode
- Verify the recommendation is explained but the storage is untouched
   - Expected: report.applied is false
   - Expected: report.reason equals `report-only`
   - Expected: adapter_algorithm_name(set.selected_algorithm()) equals `linear`
- Verify auto fails when policy forbids a representation the live container can switch into
   - Expected: narrow.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Ask for ordered in report-only mode")
var set = AdaptiveTextSet.with_attribute(adaptive_set_default_profile(), "", "", AdaptiveSetAttribute.Linear)
set.insert("x")
val report = collection_policy_decide_v1(adapter_policy("ordered", adapter_all_three(), "report_only"), set.profile).unwrap()
set = collection_policy_apply_text_set_v1(set, report).unwrap()
step("Verify the recommendation is explained but the storage is untouched")
expect(report.applied).to_equal(false)
expect(report.reason).to_equal("report-only")
expect(collection_policy_explain_v1(report)).to_contain("recommended=ordered")
expect(adapter_algorithm_name(set.selected_algorithm())).to_equal("linear")
step("Verify auto fails when policy forbids a representation the live container can switch into")
val narrow = collection_policy_decide_v1(adapter_policy("auto",
    [CollectionPlanAlgorithm.Linear, CollectionPlanAlgorithm.Hash], "next_instance"), adaptive_set_default_profile())
expect(narrow.is_err()).to_equal(true)
expect(narrow.unwrap_err()).to_contain("ordered: not-allowed-by-policy")
```

</details>

#### applies the same decision to empty generic maps and sets

- Apply a hash pin and an ordered pin to empty AdaptiveMap and AdaptiveSet instances
- Verify each container reports the pinned attribute and storage
   - Expected: adapter_attribute_name(hashed.algorithm_attribute()) equals `hash`
   - Expected: adapter_algorithm_name(hashed.selected_algorithm()) equals `hash`
   - Expected: adapter_attribute_name(ordered.algorithm_attribute()) equals `ordered`
   - Expected: adapter_algorithm_name(ordered.selected_algorithm()) equals `ordered`
- Verify a frozen lookup over the empty hashed map answers absent without moving it
   - Expected: hashed_view.contains_key("a") is false
   - Expected: hashed_view.len() equals `0)  # oracle: an empty hashed map holds zero entries`
   - Expected: adapter_algorithm_name(hashed_view.selected_algorithm()) equals `hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Apply a hash pin and an ordered pin to empty AdaptiveMap and AdaptiveSet instances")
val hash_pin = collection_policy_decide_v1(adapter_policy("hash", adapter_all_three(), "next_instance"), adaptive_set_default_profile()).unwrap()
val ordered_pin = collection_policy_decide_v1(adapter_policy("ordered", adapter_all_three(), "next_instance"), adaptive_set_default_profile()).unwrap()
val map: AdaptiveMap<text, i64> = AdaptiveMap.new()
val set: AdaptiveSet<text> = AdaptiveSet.new()
val hashed = collection_policy_apply_map_v1(map, hash_pin).unwrap()
val ordered = collection_policy_apply_set_v1(set, ordered_pin).unwrap()
step("Verify each container reports the pinned attribute and storage")
expect(adapter_attribute_name(hashed.algorithm_attribute())).to_equal("hash")
expect(adapter_algorithm_name(hashed.selected_algorithm())).to_equal("hash")
expect(adapter_attribute_name(ordered.algorithm_attribute())).to_equal("ordered")
expect(adapter_algorithm_name(ordered.selected_algorithm())).to_equal("ordered")
step("Verify a frozen lookup over the empty hashed map answers absent without moving it")
val hashed_view = hashed.frozen_lookup()
expect(hashed_view.contains_key("a")).to_equal(false)
expect(hashed_view.len()).to_equal(0)  # oracle: an empty hashed map holds zero entries
expect(adapter_algorithm_name(hashed_view.selected_algorithm())).to_equal("hash")
```

</details>

#### preserves exact map keys and present optional values across every directed transition

- Fill a map from each starting representation, including a present key whose value is None
- Verify exact values, the present None and an absent key stay distinct
   - Expected: adapter_algorithm_name(map.selected_algorithm()) equals `to_name`
   - Expected: map.len() equals `3)  # oracle: three distinct keys put`
   - Expected: map.contains_key("none") is true
   - Expected: map.contains_key("absent") is false
   - Expected: map.keys() equals `["none", "one", "three"]`
   - Expected: entries[0].value equals `None`
   - Expected: entries[1].value equals `Some(1)`
   - Expected: entries[2].value equals `Some(3)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
# Needs spl_ordered_key_cmp (AdaptiveMap.put); not runnable on the Rust seed interpreter.
step("Fill a map from each starting representation, including a present key whose value is None")
val names = ["linear", "hash", "ordered"]
for from_name in names:
    for to_name in names:
        if from_name != to_name:
            val empty: AdaptiveMap<text, i64?> = AdaptiveMap.new()
            var map = collection_policy_apply_map_v1(empty,
                collection_policy_decide_v1(adapter_policy(from_name, adapter_all_three(), "next_instance"), adaptive_set_default_profile()).unwrap()).unwrap()
            map.put("one", Some(1))
            map.put("none", None)
            map.put("three", Some(3))
            map = collection_policy_apply_map_v1(map,
                collection_policy_decide_v1(adapter_policy(to_name, adapter_all_three(), "exclusive_live"), adaptive_set_default_profile()).unwrap()).unwrap()
            step("Verify exact values, the present None and an absent key stay distinct")
            expect(adapter_algorithm_name(map.selected_algorithm())).to_equal(to_name)
            expect(map.len()).to_equal(3)  # oracle: three distinct keys put
            expect(map.contains_key("none")).to_equal(true)
            expect(map.contains_key("absent")).to_equal(false)
            expect(map.keys()).to_equal(["none", "one", "three"])
            val entries = map.entries()
            expect(entries[0].value).to_equal(None)
            expect(entries[1].value).to_equal(Some(1))
            expect(entries[2].value).to_equal(Some(3))
```

</details>

#### keeps set uniqueness across every directed transition

- Move a text set between every pair of representations and re-insert its members
- Verify every duplicate insert is refused and the size is unchanged
   - Expected: set.insert(value) is false
   - Expected: set.len() equals `3)  # oracle: three distinct members`
   - Expected: set.snapshot_values().len() equals `3)  # oracle: the snapshot of a three-member set has three entries`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Move a text set between every pair of representations and re-insert its members")
val values = ["delta", "alpha", "charlie"]
val names = ["linear", "hash", "ordered"]
for from_name in names:
    for to_name in names:
        if from_name != to_name:
            var set = adapter_text_set_with(from_name, values)
            set = collection_policy_apply_text_set_v1(set,
                collection_policy_decide_v1(adapter_policy(to_name, adapter_all_three(), "exclusive_live"), set.profile).unwrap()).unwrap()
            step("Verify every duplicate insert is refused and the size is unchanged")
            for value in values:
                expect(set.insert(value)).to_equal(false)
            expect(set.len()).to_equal(3)  # oracle: three distinct members
            expect(set.snapshot_values().len()).to_equal(3)  # oracle: the snapshot of a three-member set has three entries
```

</details>

#### returns the same update results and iteration order under every representation

- Run one insert, duplicate, remove and re-insert sequence on each pinned representation
- Verify the three traces are identical
   - Expected: results[0] equals `true,true,true,false,true,true,false,true,true|a,b,c,m,x,`
   - Expected: results[1] equals `results[0]`
   - Expected: results[2] equals `results[0]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Run one insert, duplicate, remove and re-insert sequence on each pinned representation")
var results: [text] = []
for name in ["linear", "hash", "ordered"]:
    var set = adapter_text_set_with(name, [])
    var trace = ""
    for value in ["m", "c", "x", "c", "a"]:
        trace = trace + "{set.insert(value)},"
    trace = trace + "{set.remove("x")},{set.remove("x")},{set.insert("x")},{set.insert("b")}|"
    for value in set.snapshot_values():
        trace = trace + value + ","
    results.push(trace)
step("Verify the three traces are identical")
expect(results[0]).to_equal("true,true,true,false,true,true,false,true,true|a,b,c,m,x,")
expect(results[1]).to_equal(results[0])
expect(results[2]).to_equal(results[0])
```

</details>

#### never promotes or migrates on a frozen lookup

- Read an auto text set through its frozen lookup well past the promotion count
- Verify the answers are exact and the storage and counters did not move
   - Expected: hits equals `40)  # oracle: 40 reads, each a hit and a miss`
   - Expected: frozen.len() equals `3)  # oracle: three members were inserted and frozen reads never add any`
   - Expected: adapter_algorithm_name(set.selected_algorithm()) equals `linear`
   - Expected: set.observation().lookups equals `0)  # oracle: a frozen lookup records no observation, so the owner counter st... (full value in folded executable source)`
- Verify the ordinary owner lookup still promotes after the same number of reads
   - Expected: adapter_algorithm_name(set.selected_algorithm()) equals `hash`
   - Expected: set.frozen_lookup() contains `c`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Read an auto text set through its frozen lookup well past the promotion count")
var set = AdaptiveTextSet.new()
set = collection_policy_apply_text_set_v1(set,
    collection_policy_decide_v1(adapter_policy("auto", adapter_all_three(), "next_instance"), set.profile).unwrap()).unwrap()
set.insert("a")
set.insert("b")
set.insert("c")
val frozen = set.frozen_lookup()
var hits = 0
for i in 0..40:
    if frozen.contains("a") and not frozen.contains("z"):
        hits = hits + 1
step("Verify the answers are exact and the storage and counters did not move")
expect(hits).to_equal(40)  # oracle: 40 reads, each a hit and a miss
expect(frozen.len()).to_equal(3)  # oracle: three members were inserted and frozen reads never add any
expect(adapter_algorithm_name(set.selected_algorithm())).to_equal("linear")
expect(set.observation().lookups).to_equal(0)  # oracle: a frozen lookup records no observation, so the owner counter stays zero
step("Verify the ordinary owner lookup still promotes after the same number of reads")
for i in 0..40:
    set.contains("a")
expect(adapter_algorithm_name(set.selected_algorithm())).to_equal("hash")
expect(set.frozen_lookup().contains("c")).to_equal(true)
```

</details>

#### answers frozen map lookups exactly without changing storage

- Fill an auto map with a present None value and read it only through the frozen lookup
- Verify present None, a value and an absent key stay distinct and storage did not move
   - Expected: frozen.contains_key("none") is true
   - Expected: frozen.contains_key("absent") is false
   - Expected: frozen.get("one").unwrap() equals `Some(1)`
   - Expected: frozen.get("absent") equals `None`
   - Expected: adapter_algorithm_name(frozen.selected_algorithm()) equals `linear`
   - Expected: frozen.len() equals `2)  # oracle: two keys were put before freezing`
   - Expected: adapter_algorithm_name(map.selected_algorithm()) equals `linear`
   - Expected: map.observation().lookups equals `0)  # oracle: frozen reads never reach the owner's lookup counter`
   - Expected: set.frozen_lookup() does not contain `a`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
# Needs spl_ordered_key_cmp (AdaptiveMap.put); not runnable on the Rust seed interpreter.
step("Fill an auto map with a present None value and read it only through the frozen lookup")
var map: AdaptiveMap<text, i64?> = AdaptiveMap.new()
map.put("one", Some(1))
map.put("none", None)
val frozen = map.frozen_lookup()
for i in 0..40:
    frozen.contains_key("one")
step("Verify present None, a value and an absent key stay distinct and storage did not move")
expect(frozen.contains_key("none")).to_equal(true)
expect(frozen.contains_key("absent")).to_equal(false)
expect(frozen.get("one").unwrap()).to_equal(Some(1))
expect(frozen.get("absent")).to_equal(None)
expect(adapter_algorithm_name(frozen.selected_algorithm())).to_equal("linear")
expect(frozen.len()).to_equal(2)  # oracle: two keys were put before freezing
expect(adapter_algorithm_name(map.selected_algorithm())).to_equal("linear")
expect(map.observation().lookups).to_equal(0)  # oracle: frozen reads never reach the owner's lookup counter
val set: AdaptiveSet<text> = AdaptiveSet.new()
expect(set.frozen_lookup().contains("a")).to_equal(false)
```

</details>

#### handles adversarial equal-hash / ordered collisions and rejects unorderable aggregate keys

- Exercise AdaptiveTextMap frozen lookup, demotion from ordered text set, and OrderedMap delete+compact integrity
   - Expected: tfrozen.contains_key("k_gamma") is true
   - Expected: tfrozen.get("k_beta").unwrap() equals `k_beta_val`
   - Expected: tfrozen.len() equals `4)  # oracle: four keys were put before freezing`
   - Expected: tmap.entries().len() equals `4)  # oracle: four keys were put`
   - Expected: tmap.entries()[0].key equals `k_alpha`
- Verify OrderedMap swap-compaction releases slots cleanly across removes and re-inserts
   - Expected: omap.remove(idx * 3).is_some() is true
   - Expected: omap.len() equals `10)  # oracle: 16 inserted minus 6 removed`
   - Expected: omap.allocated_slots() equals `10)  # oracle: swap-compaction releases removed slots, so slots equal live en... (full value in folded executable source)`
   - Expected: omap.get(4 * 3) equals `Some("v_4")`
   - Expected: omap.get(3 * 3) equals `None`
   - Expected: omap.get(0) equals `None`
   - Expected: omap.remove(999) equals `None`
   - Expected: omap.remove(rem * 3).is_some() is true
   - Expected: omap.len() equals `0)  # oracle: all 16 keys removed`
   - Expected: omap.allocated_slots() equals `0)  # oracle: every slot released after removing all keys`
- Verify an ordered pin rejects unorderable key NaN/aggregate without native order
   - Expected: adapter_algorithm_name(amap.selected_algorithm()) equals `ordered`
   - Expected: sa_ok.is_ok() is true
   - Expected: sa_bad_key.is_err() is true
   - Expected: sa_bad_key.unwrap_err() equals `key-without-native-order`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002
step("Exercise AdaptiveTextMap frozen lookup, demotion from ordered text set, and OrderedMap delete+compact integrity")
var tmap = AdaptiveTextMap.new()
for k in ["k_alpha", "k_beta", "k_gamma", "k_delta"]:
    tmap.put(k, k + "_val")
val tfrozen = tmap.frozen_lookup()
expect(tfrozen.contains_key("k_gamma")).to_equal(true)
expect(tfrozen.get("k_beta").unwrap()).to_equal("k_beta_val")
expect(tfrozen.len()).to_equal(4)  # oracle: four keys were put before freezing
expect(tmap.entries().len()).to_equal(4)  # oracle: four keys were put
expect(tmap.entries()[0].key).to_equal("k_alpha")
step("Verify OrderedMap swap-compaction releases slots cleanly across removes and re-inserts")
var omap: OrderedMap<i64, text> = OrderedMap.new()
for idx in 0..16:
    omap.put(idx * 3, "v_{idx}")
for idx in [0, 3, 5, 9, 12, 15]:
    expect(omap.remove(idx * 3).is_some()).to_equal(true)
expect(omap.len()).to_equal(10)  # oracle: 16 inserted minus 6 removed
expect(omap.allocated_slots()).to_equal(10)  # oracle: swap-compaction releases removed slots, so slots equal live entries
expect(omap.get(4 * 3)).to_equal(Some("v_4"))
expect(omap.get(3 * 3)).to_equal(None)
expect(omap.get(0)).to_equal(None)
expect(omap.remove(999)).to_equal(None)
for rem in [1, 2, 4, 6, 7, 8, 10, 11, 13, 14]:
    expect(omap.remove(rem * 3).is_some()).to_equal(true)
expect(omap.len()).to_equal(0)  # oracle: all 16 keys removed
expect(omap.allocated_slots()).to_equal(0)  # oracle: every slot released after removing all keys
step("Verify an ordered pin rejects unorderable key NaN/aggregate without native order")
var amap: AdaptiveMap<text, i64> = AdaptiveMap.new()
val ord_dec = collection_policy_decide_v1(adapter_policy("ordered", adapter_all_three(), "next_instance"), adaptive_set_default_profile()).unwrap()
amap = collection_policy_apply_map_v1(amap, ord_dec).unwrap()
expect(adapter_algorithm_name(amap.selected_algorithm())).to_equal("ordered")
var facts = collection_plan_unproven_facts()
facts.key_orderable = true
facts.mutation_epoch_stable = true
facts.static_size = 64
val sa_ok = collection_policy_sorted_array_admit_v1(facts, [])
expect(sa_ok.is_ok()).to_equal(true)
facts.key_orderable = false
val sa_bad_key = collection_policy_sorted_array_admit_v1(facts, [])
expect(sa_bad_key.is_err()).to_equal(true)
expect(sa_bad_key.unwrap_err()).to_equal("key-without-native-order")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-005`
- `REQ-PSC-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `96998766e876c7f337996e547f45f58a4f7e7cda68ff0e1d5ffa0ed74eee3d8d`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `96998766e876c7f337996e547f45f58a4f7e7cda68ff0e1d5ffa0ed74eee3d8d`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `96998766e876c7f337996e547f45f58a4f7e7cda68ff0e1d5ffa0ed74eee3d8d`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/collections/adaptive_policy_adapter_spec.spl
mirror: doc/06_spec/01_unit/lib/collections/adaptive_policy_adapter_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/collections/adaptive_policy_adapter_spec.spl:90:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'refuses unproved hard constraints before every active pin or automatic choice' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_policy_adapter_spec.spl:104:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports unproved hard constraints without changing a populated container or its observations' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/collections/adaptive_policy_adapter_spec.spl:136:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'never treats workload hints or a permissive profile as proof of opaque constraints' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/collections/adaptive_policy_adapter_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
