# sprof_collection_profile_spec

> Executable spec of `.sprof` v2 collection feedback and the bridge from that

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 22 | 22 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sprof_collection_profile_spec

Executable spec of `.sprof` v2 collection feedback and the bridge from that

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/optimize/sprof_collection_profile_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of `.sprof` v2 collection feedback and the bridge from that
feedback into guarded container-plan selection. Owners are the maintainers of
`src/app/optimize/sprof_collection_profile.spl` and
`src/app/optimize/collection_plan_profile_bridge.spl`; readers are compiler and
tooling authors who persist, merge, load and consume measured container load.
The first seventeen scenarios cover source identity without perturbing parser
state, attribute-switch identity that keeps path and code distinctions, generic
integer map and set and text-map observations, automatic attributed construction
feedback, embedded-target isolation, distinct marginal p95 samples, measured
profile round trip with exact-site selection, rejection of other target or
workload feedback, prepared prior admission only for automatic matching
instances, provable set metrics, merging runs with distinct samples and
counters, file persistence, malformed and ambiguous record rejection,
nearest-rank p95, admitted-profile bridge selection, and paired hash and
collision metrics through prepared and one-off selectors. The next two cover
named P6 metric persistence with distribution summaries and rejection of
malformed metrics or duplicate sample identities.
Three memory admission scenarios use a shared fixture with proved semantic and
target facts and a population bound of 100. Its memory values are proof-owner
upper bounds on peak extra bytes across the full supported population,
including simultaneous candidate storage. They are not total RSS, average
allocation, a measured peak for one sample, or values derived from profile p95
cardinality: a hot profile refines workload cost but cannot supply or relax a
memory proof.
| Scenario | Fixture | Required observable result |
|---|---|---|
| Unknown memory budget through any bridge | Admitted site profile with size 100 and lookups 1000; budget -1; finite linear, hash and ordered bounds | One-off, prepared-profile and prepared-metrics selectors all return Original with `memory-budget-unproven` |
| Exact supplied memory bounds | Linear 32, hash 512, ordered 768 extra bytes; budget 512 then 511 | Hash fits exactly for static-only and admitted-profile automatic choice and all three explicit-hash bridge paths; budget 511 rejects explicit hash with `memory-budget-exceeded` and automatic choice returns Original |
| Candidate memory estimate | Explicit hash, budget 512, unknown hash cost -1 then malformed -2 | All three bridges keep `memory-estimate-unproven`; the one-off selector reports `invalid-memory-facts` for the malformed cost |
The scenarios call real serialization, parsing, indexing and production
selector APIs and never synthesize decisions. The bridge copies the supplied
facts and resets only profile fields, so these scenarios protect memory facts
against loss or accidental replacement by profile data.
## Operator workflow
Run: bin/simple test test/01_unit/app/optimize/sprof_collection_profile_spec.spl
Scenarios build profile text in memory with `sprof_serialize_collection_profile*`
and load it with `sprof_load_collection_profile_text`; two write a temporary
`.sprof` file under the platform temp directory and delete it.
## Compatibility and limitations
The spec is tagged in-development and tracks the merge fallout in the linked bug
report, so whole-suite runs skip it. It does not prove collection lowering,
profile provenance, cross-engine parity, memory estimation or performance;
those belong to the system and performance specs under the same requirement.
## Verification guidance and troubleshooting
A failure in an identity or load scenario means a profile can be applied to the
wrong module, workload, target or site, or a corrupt record was admitted. A
failure in a selection scenario means measured feedback relaxed a proof
obligation (memory, order, duplicates) or a rejection reason changed. Read the
named reason string in the failing expectation first.

## Scenarios

### sprof v2 collection feedback

#### computes source identity without changing an active parser

- Start parsing one source, compute the source identity of another text, then resume the first parse
   - Expected: stmt_get_name(parse_statement()) equals `first`
   - Expected: stmt_get_name(parse_statement()) equals `second`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Start parsing one source, compute the source identity of another text, then resume the first parse")
parser_init("val first = 1\nval second = 2\n")
expect(stmt_get_name(parse_statement())).to_equal("first")
val identity = sprof_source_module_identity_from_text(
    "profiled.spl", "@collection_algorithm(\"auto\")\nval chosen = AdaptiveTextSet.new()\n"
)
expect(identity).to_start_with("source-fnv64-collection-v2:")
parser_skip_newlines()
expect(stmt_get_name(parse_statement())).to_equal("second")
expect(parser_has_errors()).to_be(false)
```

</details>

#### admits an attribute switch while retaining code and path identity checks

- Compute identities for sources that differ only in the attribute value, the path, the code, a comment or a string literal
   - Expected: sprof_source_module_identity_from_text("app.spl", ordered_source) equals `identity`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compute identities for sources that differ only in the attribute value, the path, the code, a comment or a string literal")
val prefix = "@collection_algorithm(\""
val suffix = "\")\nval chosen = AdaptiveTextSet.new()\n"
val auto_source = prefix + "auto" + suffix
val ordered_source = prefix + "ordered" + suffix
val identity = sprof_source_module_identity_from_text("app.spl", auto_source)
expect(sprof_source_module_identity_from_text("app.spl", ordered_source)).to_equal(identity)
expect(sprof_source_module_identity_from_text("other.spl", ordered_source) == identity).to_be(false)
expect(sprof_source_module_identity_from_text(
    "{cwd_process()}/app.spl", ordered_source)).to_equal(identity)
expect(sprof_source_module_identity_from_text("app.spl", ordered_source + "print(1)\n") == identity).to_be(false)
val comment_auto = auto_source + "# @collection_algorithm(\"auto\")\n"
val comment_ordered = auto_source + "# @collection_algorithm(\"ordered\")\n"
expect(sprof_source_module_identity_from_text("app.spl", comment_auto) ==
    sprof_source_module_identity_from_text("app.spl", comment_ordered)).to_be(false)
val string_auto = auto_source + "val s = \"@collection_algorithm('auto')\"\n"
val string_ordered = auto_source + "val s = \"@collection_algorithm('ordered')\"\n"
expect(sprof_source_module_identity_from_text("app.spl", string_auto) ==
    sprof_source_module_identity_from_text("app.spl", string_ordered)).to_be(false)
```

</details>

#### persists typed integer-key map and set observations together

- Build an integer-key map and set at named sites, exercise them once, and capture their samples and metrics
   - Expected: map.get(7) ?? "" equals `seven`
   - Expected: map_sample.site_id equals `ast://module/int-map#stable`
   - Expected: set_sample.site_id equals `ast://module/int-set#stable`
   - Expected: map_sample.lookup_count_p95 equals `1)  # oracle: the scenario calls map.get(7) once, so one lookup is recorded`
   - Expected: set_sample.hit_count_p95 equals `1)  # oracle: the scenario calls set.contains(3) once and it hits`
   - Expected: sprof_collection_metrics_from_generic_map(map).len() equals `3)  # oracle: generic capture reports three metrics: collection_size, lookup_... (full value in folded executable source)`
   - Expected: sprof_collection_metrics_from_generic_set(set).len() equals `3)  # oracle: generic capture reports three metrics: collection_size, lookup_... (full value in folded executable source)`
   - Expected: sprof_load_collection_profile_text(body, "module-hash", "mixed-workload").profile_count equals `2)  # oracle: the body serializes two samples, one for the map site and one f... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Build an integer-key map and set at named sites, exercise them once, and capture their samples and metrics")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true)
var map: AdaptiveMap<i64, text> = AdaptiveMap.with_site_and_target(policy, "ast://module/int-map#stable", "x86_64-v3")
var set: AdaptiveSet<i64> = AdaptiveSet.with_site_and_target(policy, "ast://module/int-set#stable", "x86_64-v3")
expect(map.put(7, "seven")).to_be(true)
expect(map.get(7) ?? "").to_equal("seven")
expect(set.insert(3)).to_be(true)
expect(set.contains(3)).to_be(true)
val map_sample = sprof_collection_record_from_generic_map(map)
val set_sample = sprof_collection_record_from_generic_set(set)
expect(map_sample.site_id).to_equal("ast://module/int-map#stable")
expect(set_sample.site_id).to_equal("ast://module/int-set#stable")
expect(map_sample.lookup_count_p95).to_equal(1)  # oracle: the scenario calls map.get(7) once, so one lookup is recorded
expect(set_sample.hit_count_p95).to_equal(1)  # oracle: the scenario calls set.contains(3) once and it hits
expect(sprof_collection_metrics_from_generic_map(map).len()).to_equal(3)  # oracle: generic capture reports three metrics: collection_size, lookup_count and distinct_key_count
expect(sprof_collection_metrics_from_generic_set(set).len()).to_equal(3)  # oracle: generic capture reports three metrics: collection_size, lookup_count and distinct_key_count
val body = sprof_serialize_collection_profile("module-hash", "mixed-workload", [], [map_sample, set_sample])
expect(sprof_load_collection_profile_text(body, "module-hash", "mixed-workload").profile_count).to_equal(2)  # oracle: the body serializes two samples, one for the map site and one for the set site
```

</details>

#### captures a text map with the same admitted site and target metrics

- Put and get one key in a text map and capture its sample and metric names
   - Expected: map.get("key") ?? "" equals `value`
   - Expected: sample.size_p95 equals `1)  # oracle: one key was put into the text map`
   - Expected: sample.lookup_count_p95 equals `1)  # oracle: the scenario calls map.get("key") once`
   - Expected: metrics.len() equals `3)  # oracle: capture reports three metrics: collection_size, lookup_count an... (full value in folded executable source)`
   - Expected: metrics[0].name equals `collection_size`
   - Expected: metrics[1].name equals `lookup_count`
   - Expected: metrics[2].name equals `distinct_key_count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Put and get one key in a text map and capture its sample and metric names")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var map = AdaptiveTextMap.with_site_and_target(policy, "ast://module/map#stable", "x86_64-v3")
map.put("key", "value")
expect(map.get("key") ?? "").to_equal("value")
val sample = sprof_collection_record_from_map(map)
expect(sample.size_p95).to_equal(1)  # oracle: one key was put into the text map
expect(sample.lookup_count_p95).to_equal(1)  # oracle: the scenario calls map.get("key") once
val metrics = sprof_collection_metrics_from_map(map)
expect(metrics.len()).to_equal(3)  # oracle: capture reports three metrics: collection_size, lookup_count and distinct_key_count
expect(metrics[0].name).to_equal("collection_size")
expect(metrics[1].name).to_equal("lookup_count")
expect(metrics[2].name).to_equal("distinct_key_count")
```

</details>

#### automatically replays admitted load at an attributed construction site

- Serialize a hot site profile, install it as feedback, and construct auto, cold and explicit instances at the sites
   - Expected: hot.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: cold.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: explicit.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: hot.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: cold.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: explicit.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: hot.observation().target_profile_id equals `x86_64-v3`
   - Expected: hot.observation().lookups equals `0)  # oracle: a freshly attributed instance has observed no lookups yet; only... (full value in folded executable source)`
   - Expected: after_rejection.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: after_rejection.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Serialize a hot site profile, install it as feedback, and construct auto, cold and explicit instances at the sites")
val prior = AdaptiveSetWorkloadProfile(site_id: "ast://module/hot#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 100, lookup_count_p95: 500, hit_count_p95: 250, miss_count_p95: 250)
val body = sprof_serialize_collection_profile("module-hash", "lookup-workload", [], [prior])
expect(sprof_load_and_install_collection_feedback_text(body, "module-hash", "lookup-workload", "x86_64-v3")).to_be(true)
var hot = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.new(), "auto", "ast://module/hot#stable")
var cold = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.new(), "auto", "ast://module/cold#stable")
var explicit = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.new(), "ordered", "ast://module/hot#stable")
expect(hot.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(cold.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(explicit.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
hot.insert("alpha")
cold.insert("alpha")
explicit.insert("alpha")
expect(hot.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(cold.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(explicit.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
expect(hot.observation().target_profile_id).to_equal("x86_64-v3")
expect(hot.observation().lookups).to_equal(0)  # oracle: a freshly attributed instance has observed no lookups yet; only inserts ran
expect(sprof_load_and_install_collection_feedback_text(body, "module-hash", "different-workload", "x86_64-v3")).to_be(false)
expect(sprof_load_and_install_collection_feedback_text(body, "module-hash", "lookup-workload", "aarch64-neon")).to_be(false)
var after_rejection = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.new(), "auto", "ast://module/hot#stable")
expect(after_rejection.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
after_rejection.insert("alpha")
expect(after_rejection.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
adaptive_set_clear_feedback()
```

</details>

#### keeps embedded target feedback isolated from a different installed catalog

- Install a catalog for target-a, then construct instances of all four container kinds for target-b
   - Expected: text_set.observation().target_profile_id equals `target-b`
   - Expected: text_map.observation().target_profile_id equals `target-b`
   - Expected: generic_map.observation().target_profile_id equals `target-b`
   - Expected: generic_set.observation().target_profile_id equals `target-b`
   - Expected: text_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: text_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: generic_map.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: generic_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Install a catalog for target-a, then construct instances of all four container kinds for target-b")
val sites = [
    "ast://module/embedded-text-set#stable", "ast://module/embedded-text-map#stable",
    "ast://module/embedded-generic-map#stable", "ast://module/embedded-generic-set#stable"
]
var catalog: [AdaptiveSetWorkloadProfile] = []
for site in sites:
    catalog.push(AdaptiveSetWorkloadProfile(
        site_id: site, target_profile_id: "target-a", sample_count: 1,
        size_p95: 100, lookup_count_p95: 500,
        hit_count_p95: 250, miss_count_p95: 250
    ))
val body = sprof_serialize_collection_profile("module-hash", "catalog-a", [], catalog)
expect(sprof_load_and_install_collection_feedback_text(
    body, "module-hash", "catalog-a", "target-a")).to_be(true)
val text_set = AdaptiveTextSet.attributed_with_prior_at_site(
    AdaptiveTextSet.new(), "auto", sites[0], "target-b", 1, 0, 0, 0, 0, -1, -1)
val text_map = AdaptiveTextMap.attributed_with_prior_at_site(
    AdaptiveTextMap.new(), "auto", sites[1], "target-b", 1, 0, 0, 0, 0, -1, -1)
val generic_map: AdaptiveMap<i64, text> = AdaptiveMap.attributed_with_prior_at_site(
    AdaptiveMap.new(), "auto", sites[2], "target-b", 1, 0, 0, 0, 0, -1, -1)
val generic_set: AdaptiveSet<i64> = AdaptiveSet.attributed_with_prior_at_site(
    AdaptiveSet.new(), "auto", sites[3], "target-b", 1, 0, 0, 0, 0, -1, -1)
expect(text_set.observation().target_profile_id).to_equal("target-b")
expect(text_map.observation().target_profile_id).to_equal("target-b")
expect(generic_map.observation().target_profile_id).to_equal("target-b")
expect(generic_set.observation().target_profile_id).to_equal("target-b")
expect(text_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(text_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(generic_map.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
expect(generic_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
adaptive_set_clear_feedback()
```

</details>

#### accepts distinct marginal p95 values from multiple valid samples

- Serialize a hit-only and a miss-only run for one site and replay the installed feedback on an auto instance
   - Expected: replay.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Serialize a hit-only and a miss-only run for one site and replay the installed feedback on an auto instance")
val hit_run = AdaptiveSetWorkloadProfile(site_id: "ast://module/mixed#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 2, lookup_count_p95: 100, hit_count_p95: 100, miss_count_p95: 0)
val miss_run = AdaptiveSetWorkloadProfile(site_id: "ast://module/mixed#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 2, lookup_count_p95: 100, hit_count_p95: 0, miss_count_p95: 100)
val body = sprof_serialize_collection_profile("module-hash", "mixed-workload", [], [hit_run, miss_run])
expect(sprof_load_and_install_collection_feedback_text(body, "module-hash", "mixed-workload", "x86_64-v3")).to_be(true)
var replay = AdaptiveTextSet.attributed_at_site(AdaptiveTextSet.new(), "auto", "ast://module/mixed#stable")
replay.insert("alpha")
expect(replay.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
adaptive_set_clear_feedback()
```

</details>

#### round trips measured load and selects the exact container site

- Measure lookups on a text set, serialize them with a function counter, then load and apply the profile to the exact site
   - Expected: legacy.status equals `loaded`
   - Expected: legacy.function_count equals `1)  # oracle: the body carries the single function counter fn:lookup`
   - Expected: loaded.status equals `loaded`
   - Expected: loaded.profile_count equals `1)  # oracle: the body carries the single measured collection sample`
   - Expected: replay.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: replay.observation().lookups equals `0)  # oracle: the replay instance only inserted, so its own lookup count star... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Measure lookups on a text set, serialize them with a function counter, then load and apply the profile to the exact site")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 2, allow_hash: true)
var measured = AdaptiveTextSet.with_site_and_target(policy, "ast://module/lookup#stable", "x86_64-v3")
measured.insert("alpha")
expect(measured.contains("alpha")).to_be(true)
expect(measured.contains("absent")).to_be(false)
val sample = sprof_collection_record_from_set(measured)
val counters = [sprof_counter_record("function", "fn:lookup", "", 2)]
val body = sprof_serialize_collection_profile("module-hash", "lookup-workload", counters, [sample])
expect(body).to_contain("schema=sprof-v2")
val legacy = sprof_load_profile_text(body, "module-hash", "lookup-workload")
expect(legacy.status).to_equal("loaded")
expect(legacy.function_count).to_equal(1)  # oracle: the body carries the single function counter fn:lookup
val loaded = sprof_load_collection_profile_text(body, "module-hash", "lookup-workload")
expect(loaded.status).to_equal("loaded")
expect(loaded.profile_count).to_equal(1)  # oracle: the body carries the single measured collection sample
val selected = sprof_collection_profile_for_site(loaded, "ast://module/lookup#stable", "x86_64-v3")
expect(selected.found).to_be(true)
var replay = AdaptiveTextSet.with_site_and_target(policy, "ast://module/lookup#stable", "x86_64-v3")
expect(replay.apply_workload_profile(selected.profile)).to_be(true)
replay.insert("alpha")
expect(replay.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
expect(replay.observation().lookups).to_equal(0)  # oracle: the replay instance only inserted, so its own lookup count starts at 0
```

</details>

#### does not apply feedback to another target or workload

- Load one collection record and ask for another target and for a different workload
   - Expected: stale.status equals `ignored`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Load one collection record and ask for another target and for a different workload")
val body = "header;schema=sprof-v2;module=module-hash;workload=lookup-workload\ncollection;sample=0;site=ast://module/lookup#stable;target=x86_64-v3;samples=1;size_p95=1;lookup_p95=40;hits_p95=0;misses_p95=40"
val loaded = sprof_load_collection_profile_text(body, "module-hash", "lookup-workload")
expect(sprof_collection_profile_for_site(loaded, "ast://module/lookup#stable", "aarch64-neon").found).to_be(false)
val stale = sprof_load_collection_profile_text(body, "module-hash", "different-workload")
expect(stale.status).to_equal("ignored")
expect(sprof_collection_profile_for_site(stale, "ast://module/lookup#stable", "x86_64-v3").found).to_be(false)
```

</details>

#### applies prepared prior load only to an automatic matching instance

- Build a prepared index from one site profile and adapt automatic, forced and other-target instances
   - Expected: automatic.selected_algorithm() equals `AdaptiveSetAlgorithm.Hash`
   - Expected: forced.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`
   - Expected: other_target.selected_algorithm() equals `AdaptiveSetAlgorithm.Linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build a prepared index from one site profile and adapt automatic, forced and other-target instances")
val prior = AdaptiveSetWorkloadProfile(site_id: "ast://module/lookup#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 100, lookup_count_p95: 500, hit_count_p95: 250, miss_count_p95: 250)
val body = sprof_serialize_collection_profile("module-hash", "lookup-workload", [], [prior])
val loaded = sprof_load_collection_profile_text(body, "module-hash", "lookup-workload")
val index = sprof_build_collection_set_index(loaded)
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var automatic = sprof_adapt_text_set_with_prepared_profile(AdaptiveTextSet.with_site_and_target(policy, "ast://module/lookup#stable", "x86_64-v3"), index)
automatic.insert("a")
expect(automatic.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Hash)
var forced = sprof_adapt_text_set_with_prepared_profile(AdaptiveTextSet.attributed(AdaptiveTextSet.with_site_and_target(policy, "ast://module/lookup#stable", "x86_64-v3"), "linear"), index)
forced.insert("a")
expect(forced.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
var other_target = sprof_adapt_text_set_with_prepared_profile(AdaptiveTextSet.with_site_and_target(policy, "ast://module/lookup#stable", "aarch64-neon"), index)
other_target.insert("a")
expect(other_target.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Linear)
```

</details>

#### captures only provable set metrics after inserts, lookups, and removals

- Insert, look up and remove on a text set, serialize its metrics, and read their statistics directly and through an index
   - Expected: metrics.len() equals `3)  # oracle: capture reports three metrics: collection_size, lookup_count an... (full value in folded executable source)`
   - Expected: loaded.status equals `loaded`
   - Expected: sprof_collection_metric_stats(loaded, "ast://module/set#stable", "x86_64-v3", "collection_size").max equals `2)  # oracle: two inserts ran before the remove, so the peak recorded size is 2`
   - Expected: sprof_collection_metric_stats(loaded, "ast://module/set#stable", "x86_64-v3", "lookup_count").max equals `1)  # oracle: the scenario calls set.contains("a") once`
   - Expected: sprof_collection_metric_stats(loaded, "ast://module/set#stable", "x86_64-v3", "distinct_key_count").max equals `1)  # oracle: the single lookup used one distinct key`
   - Expected: sprof_indexed_collection_metric_stats(index, "ast://module/set#stable", "x86_64-v3", "collection_size").max equals `2)  # oracle: the prepared index reports the same peak size as the loaded pro... (full value in folded executable source)`
   - Expected: sprof_indexed_collection_metric_stats(index, "ast://module/set#stable", "x86_64-v3", "lookup_count").max equals `1)  # oracle: the prepared index reports the same single lookup as the loaded... (full value in folded executable source)`
   - Expected: sprof_indexed_collection_metric_stats(index, "ast://module/set#stable", "x86_64-v3", "distinct_key_count").max equals `1)  # oracle: the prepared index reports the same single distinct key as the ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Insert, look up and remove on a text set, serialize its metrics, and read their statistics directly and through an index")
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 100, allow_hash: true)
var set = AdaptiveTextSet.with_site_and_target(policy, "ast://module/set#stable", "x86_64-v3")
set.insert("a")
set.insert("b")
expect(set.contains("a")).to_be(true)
expect(set.remove("b")).to_be(true)
val metrics = sprof_collection_metrics_from_set(set)
expect(metrics.len()).to_equal(3)  # oracle: capture reports three metrics: collection_size, lookup_count and distinct_key_count
val body = sprof_serialize_collection_profile_with_metrics("module-hash", "set-workload", [], [sprof_collection_record_from_set(set)], metrics)
val loaded = sprof_load_collection_profile_text(body, "module-hash", "set-workload")
expect(loaded.status).to_equal("loaded")
expect(sprof_collection_metric_stats(loaded, "ast://module/set#stable", "x86_64-v3", "collection_size").max).to_equal(2)  # oracle: two inserts ran before the remove, so the peak recorded size is 2
expect(sprof_collection_metric_stats(loaded, "ast://module/set#stable", "x86_64-v3", "lookup_count").max).to_equal(1)  # oracle: the scenario calls set.contains("a") once
expect(sprof_collection_metric_stats(loaded, "ast://module/set#stable", "x86_64-v3", "distinct_key_count").max).to_equal(1)  # oracle: the single lookup used one distinct key
val index = sprof_build_collection_metric_index(loaded)
expect(sprof_indexed_collection_metric_stats(index, "ast://module/set#stable", "x86_64-v3", "collection_size").max).to_equal(2)  # oracle: the prepared index reports the same peak size as the loaded profile (2 inserts)
expect(sprof_indexed_collection_metric_stats(index, "ast://module/set#stable", "x86_64-v3", "lookup_count").max).to_equal(1)  # oracle: the prepared index reports the same single lookup as the loaded profile
expect(sprof_indexed_collection_metric_stats(index, "ast://module/set#stable", "x86_64-v3", "distinct_key_count").max).to_equal(1)  # oracle: the prepared index reports the same single distinct key as the loaded profile
```

</details>

#### merges separate valid runs into distinct site samples and keeps counters

- Serialize two runs of one site with different load, merge them, and load the merged text
   - Expected: loaded.status equals `loaded`
   - Expected: loaded.profile_count equals `2)  # oracle: two runs with distinct sample identities merge into two samples`
   - Expected: loaded.metrics.len() equals `2)  # oracle: each run contributed one lookup_count metric row`
   - Expected: sprof_collection_profile_for_site(loaded, site, "x86_64-v3").profile.lookup_count_p95 equals `100)  # oracle: the second run measured 100 lookups and the p95 of the two ru... (full value in folded executable source)`
   - Expected: sprof_collection_metric_stats(loaded, site, "x86_64-v3", "lookup_count").p95 equals `100)  # oracle: nearest-rank p95 of the two metric values 3 and 100 is 100`
   - Expected: sprof_load_profile_text(merged, "module-hash", "lookup-workload").merged_count equals `5)  # oracle: function counters 2 and 3 from the two runs add to 5`
   - Expected: sprof_merge_collection_profile_text(first, second, "other-module", "lookup-workload") equals ``
   - Expected: sprof_merge_collection_profile_text(first, "header;schema=sprof-v2;module=module-hash;workload=lookup-workload\nmetric;sample=0;site=bad;target=x86_64-v3;name=lookup_count;value=1", "module-hash", "lookup-workload") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Serialize two runs of one site with different load, merge them, and load the merged text")
val site = "ast://module/set#stable"
val first_profile = AdaptiveSetWorkloadProfile(
    site_id: site, target_profile_id: "x86_64-v3", sample_count: 1,
    size_p95: 4, lookup_count_p95: 3, hit_count_p95: 2, miss_count_p95: 1
)
val second_profile = AdaptiveSetWorkloadProfile(
    site_id: site, target_profile_id: "x86_64-v3", sample_count: 1,
    size_p95: 80, lookup_count_p95: 100, hit_count_p95: 70, miss_count_p95: 30
)
val first = sprof_serialize_collection_profile_with_metrics(
    "module-hash", "lookup-workload",
    [sprof_counter_record("function", "fn:lookup", "", 2)], [first_profile],
    [SprofCollectionMetric(site_id: site, target_profile_id: "x86_64-v3", name: "lookup_count", value: 3)]
)
val second = sprof_serialize_collection_profile_with_metrics(
    "module-hash", "lookup-workload",
    [sprof_counter_record("function", "fn:lookup", "", 3)], [second_profile],
    [SprofCollectionMetric(site_id: site, target_profile_id: "x86_64-v3", name: "lookup_count", value: 100)]
)
val merged = sprof_merge_collection_profile_text(first, second, "module-hash", "lookup-workload")
val loaded = sprof_load_collection_profile_text(merged, "module-hash", "lookup-workload")
expect(loaded.status).to_equal("loaded")
expect(loaded.profile_count).to_equal(2)  # oracle: two runs with distinct sample identities merge into two samples
expect(loaded.metrics.len()).to_equal(2)  # oracle: each run contributed one lookup_count metric row
expect(sprof_collection_profile_for_site(loaded, site, "x86_64-v3").profile.lookup_count_p95).to_equal(100)  # oracle: the second run measured 100 lookups and the p95 of the two runs is the larger value
expect(sprof_collection_metric_stats(loaded, site, "x86_64-v3", "lookup_count").p95).to_equal(100)  # oracle: nearest-rank p95 of the two metric values 3 and 100 is 100
expect(sprof_load_profile_text(merged, "module-hash", "lookup-workload").merged_count).to_equal(5)  # oracle: function counters 2 and 3 from the two runs add to 5
expect(sprof_merge_collection_profile_text(first, second, "other-module", "lookup-workload")).to_equal("")
expect(sprof_merge_collection_profile_text(first, "header;schema=sprof-v2;module=module-hash;workload=lookup-workload\nmetric;sample=0;site=bad;target=x86_64-v3;name=lookup_count;value=1", "module-hash", "lookup-workload")).to_equal("")
```

</details>

#### persists and reloads the v2 collection profile file

- Measure a text set, write its profile to a temporary file, and load it back
   - Expected: loaded.status equals `loaded`
   - Expected: loaded.profile_count equals `1)  # oracle: the file was written from one measured sample`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Measure a text set, write its profile to a temporary file, and load it back")
val path = get_temp_dir() + "/simple_collection_profile_{rt_getpid()}_{time_now_unix_micros()}.sprof"
val policy = AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 2, allow_hash: true)
var measured = AdaptiveTextSet.with_site_and_target(policy, "ast://module/lookup#stable", "x86_64-v3")
measured.insert("alpha")
expect(measured.contains("alpha")).to_be(true)
expect(measured.contains("absent")).to_be(false)
val sample = sprof_collection_record_from_set(measured)
expect(sprof_write_collection_profile_file(path, "module-hash", "lookup-workload", [], [sample])).to_be(true)
val loaded = sprof_load_collection_profile_file(path, "module-hash", "lookup-workload")
expect(loaded.status).to_equal("loaded")
expect(loaded.profile_count).to_equal(1)  # oracle: the file was written from one measured sample
expect(file_delete(path)).to_be(true)
```

</details>

#### rejects ambiguous and malformed collection records

- Load profile texts with duplicate, zero-sample, inconsistent, malformed, duplicate-field and wrong-schema records
   - Expected: duplicate.status equals `invalid`
   - Expected: duplicate.profile_count equals `0)  # oracle: a duplicated record makes the profile invalid, so none is admitted`
   - Expected: invalid.status equals `invalid`
   - Expected: inconsistent.status equals `invalid`
   - Expected: malformed.status equals `invalid`
   - Expected: duplicate_field.status equals `invalid`
   - Expected: duplicate_header_field.status equals `invalid`
   - Expected: duplicate_counter_field.status equals `invalid`
   - Expected: v1.status equals `incompatible`
   - Expected: two_headers.status equals `invalid`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Load profile texts with duplicate, zero-sample, inconsistent, malformed, duplicate-field and wrong-schema records")
val header = "header;schema=sprof-v2;module=module-hash;workload=lookup-workload"
val record = "collection;sample=0;site=ast://module/lookup#stable;target=x86_64-v3;samples=1;size_p95=1;lookup_p95=40;hits_p95=0;misses_p95=40"
val duplicate = sprof_load_collection_profile_text("{header}\n{record}\n{record}", "module-hash", "lookup-workload")
expect(duplicate.status).to_equal("invalid")
expect(duplicate.profile_count).to_equal(0)  # oracle: a duplicated record makes the profile invalid, so none is admitted
val invalid = sprof_load_collection_profile_text("{header}\ncollection;sample=0;site=ast://module/lookup#stable;target=x86_64-v3;samples=0;size_p95=1;lookup_p95=40;hits_p95=0;misses_p95=40", "module-hash", "lookup-workload")
expect(invalid.status).to_equal("invalid")
val inconsistent = sprof_load_collection_profile_text("{header}\ncollection;sample=0;site=ast://module/lookup#stable;target=x86_64-v3;samples=1;size_p95=1;lookup_p95=40;hits_p95=41;misses_p95=0", "module-hash", "lookup-workload")
expect(inconsistent.status).to_equal("invalid")
val malformed = sprof_load_collection_profile_text("{header}\ncollection:broken", "module-hash", "lookup-workload")
expect(malformed.status).to_equal("invalid")
expect(malformed.diagnostics[0]).to_contain("unknown_profile_record")
val duplicate_field = sprof_load_collection_profile_text("{header}\n{record};site=ast://other/site#stable", "module-hash", "lookup-workload")
expect(duplicate_field.status).to_equal("invalid")
val duplicate_header_field = sprof_load_collection_profile_text("{header};module=other", "module-hash", "lookup-workload")
expect(duplicate_header_field.status).to_equal("invalid")
val duplicate_counter_field = sprof_load_collection_profile_text("{header}\nfunction;key=fn:lookup;count=1;count=2", "module-hash", "lookup-workload")
expect(duplicate_counter_field.status).to_equal("invalid")
val v1 = sprof_load_collection_profile_text("header;schema=sprof-v1;module=module-hash;workload=lookup-workload", "module-hash", "lookup-workload")
expect(v1.status).to_equal("incompatible")
val two_headers = sprof_load_collection_profile_text("{header}\n{header}\n{record}", "module-hash", "lookup-workload")
expect(two_headers.status).to_equal("invalid")
```

</details>

#### computes nearest-rank p95 from distinct workload samples

- Serialize 19 small samples and one large sample for one site and load the profile
   - Expected: loaded.status equals `loaded`
   - Expected: loaded.profile_count equals `20)  # oracle: 19 small samples plus one large sample were serialized, 20 in all`
   - Expected: selected.profile.sample_count equals `20)  # oracle: the merged profile retains all 20 samples`
   - Expected: selected.profile.size_p95 equals `1)  # oracle: nearest-rank p95 of 20 samples is the 19th value, a small sampl... (full value in folded executable source)`
   - Expected: selected.profile.lookup_count_p95 equals `2)  # oracle: the 19th ranked sample has lookup_count 2, not the outlier 200`
   - Expected: selected.profile.hit_count_p95 equals `1)  # oracle: the 19th ranked sample has hit count 1, not the outlier 100`
   - Expected: selected.profile.miss_count_p95 equals `1)  # oracle: the 19th ranked sample has miss count 1, not the outlier 100`
   - Expected: index.sample_count equals `20)  # oracle: the prepared index counts the same 20 samples as the loaded pr... (full value in folded executable source)`
   - Expected: prepared.profile.size_p95 equals `selected.profile.size_p95`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Serialize 19 small samples and one large sample for one site and load the profile")
var samples: [AdaptiveSetWorkloadProfile] = []
for i in 0..19:
    samples.push(AdaptiveSetWorkloadProfile(site_id: "ast://module/lookup#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 1, lookup_count_p95: 2, hit_count_p95: 1, miss_count_p95: 1))
samples.push(AdaptiveSetWorkloadProfile(site_id: "ast://module/lookup#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 100, lookup_count_p95: 200, hit_count_p95: 100, miss_count_p95: 100))
val body = sprof_serialize_collection_profile("module-hash", "lookup-workload", [], samples)
val loaded = sprof_load_collection_profile_text(body, "module-hash", "lookup-workload")
expect(loaded.status).to_equal("loaded")
expect(loaded.profile_count).to_equal(20)  # oracle: 19 small samples plus one large sample were serialized, 20 in all
val selected = sprof_collection_profile_for_site(loaded, "ast://module/lookup#stable", "x86_64-v3")
expect(selected.found).to_be(true)
expect(selected.profile.sample_count).to_equal(20)  # oracle: the merged profile retains all 20 samples
expect(selected.profile.size_p95).to_equal(1)  # oracle: nearest-rank p95 of 20 samples is the 19th value, a small sample with size 1, not the outlier 100
expect(selected.profile.lookup_count_p95).to_equal(2)  # oracle: the 19th ranked sample has lookup_count 2, not the outlier 200
expect(selected.profile.hit_count_p95).to_equal(1)  # oracle: the 19th ranked sample has hit count 1, not the outlier 100
expect(selected.profile.miss_count_p95).to_equal(1)  # oracle: the 19th ranked sample has miss count 1, not the outlier 100
val index = sprof_build_collection_set_index(loaded)
expect(index.admitted).to_be(true)
expect(index.sample_count).to_equal(20)  # oracle: the prepared index counts the same 20 samples as the loaded profile
val prepared = sprof_prepared_collection_profile_for_site(index, "ast://module/lookup#stable", "x86_64-v3")
expect(prepared.found).to_be(true)
expect(prepared.profile.size_p95).to_equal(selected.profile.size_p95)
```

</details>

#### feeds only an exact admitted profile into guarded plan selection

- Build a fully proved fact set and ask the plan selector with a matching and a different target profile
   - Expected: matched.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: matched.evidence equals `admitted-profile`
   - Expected: prepared.selected equals `matched.selected`
   - Expected: prepared.evidence equals `matched.evidence`
   - Expected: wrong_target.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: wrong_target.reason equals `insufficient-cost-evidence`
   - Expected: wrong_target_prepared.reason equals `insufficient-cost-evidence`
   - Expected: gated.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: gated.reason equals `p0-correctness-gate`


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Build a fully proved fact set and ask the plan selector with a matching and a different target profile")
val sample = AdaptiveSetWorkloadProfile(site_id: "ast://module/lookup#stable", target_profile_id: "x86_64-v3", sample_count: 1, size_p95: 100, lookup_count_p95: 1000, hit_count_p95: 500, miss_count_p95: 500)
val body = sprof_serialize_collection_profile("module-hash", "lookup-workload", [], [sample])
val loaded = sprof_load_collection_profile_text(body, "module-hash", "lookup-workload")
var facts = collection_plan_unproven_facts()
facts.collection_kind = "set"
facts.equality_pure = true
facts.duplicate_semantics_preserved = true
facts.order_insensitive = true
facts.mutation_epoch_stable = true
facts.key_hashable = true
facts.key_orderable = true
facts.target_has_hash = true
facts.target_has_ordered = true
facts.ordered_update_bound_proven = true
facts.p0_correctness_ready = true
# Independent supplied memory bounds, never derived from profile p95.
facts.memory_budget_bytes = 4096
facts.linear_extra_memory_bytes = 128
facts.hash_extra_memory_bytes = 2048
facts.ordered_extra_memory_bytes = 3072
val matched = collection_plan_select_with_profile(facts, loaded, "ast://module/lookup#stable", "x86_64-v3")
expect(matched.selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(matched.evidence).to_equal("admitted-profile")
val index = sprof_build_collection_set_index(loaded)
val prepared = collection_plan_select_with_prepared_profile(facts, index, "ast://module/lookup#stable", "x86_64-v3")
expect(prepared.selected).to_equal(matched.selected)
expect(prepared.evidence).to_equal(matched.evidence)
val explained = collection_plan_explain_with_prepared_profile(facts, index, "ast://module/lookup#stable", "x86_64-v3")
expect(explained).to_contain("selected=hash")
expect(explained).to_contain("profile.status=admitted")
expect(explained).to_contain("profile.size_p95=100")
val wrong_target = collection_plan_select_with_profile(facts, loaded, "ast://module/lookup#stable", "aarch64-neon")
expect(wrong_target.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(wrong_target.reason).to_equal("insufficient-cost-evidence")
val wrong_target_prepared = collection_plan_select_with_prepared_profile(facts, index, "ast://module/lookup#stable", "aarch64-neon")
expect(wrong_target_prepared.reason).to_equal("insufficient-cost-evidence")
val wrong_target_explanation = collection_plan_explain_with_prepared_profile(facts, index, "ast://module/lookup#stable", "aarch64-neon")
expect(wrong_target_explanation).to_contain("profile.status=not-admitted")
expect(wrong_target_explanation).to_contain("selected=original")
facts.p0_correctness_ready = false
val gated = collection_plan_select_with_profile(facts, loaded, "ast://module/lookup#stable", "x86_64-v3")
expect(gated.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(gated.reason).to_equal("p0-correctness-gate")
```

</details>

#### feeds paired hash metrics into prepared guarded selection

- Serialize a profile whose site measured 100 hash probes and 40 collisions and load it into both index forms
   - Expected: loaded.status equals `loaded`
   - Expected: collection_index.profiles[0].hash_probe_count_p95 equals `100)  # oracle: the fixture supplies hash_probe_count 100`
   - Expected: collection_index.profiles[0].hash_collision_count_p95 equals `40)  # oracle: the fixture supplies hash_collision_count 40`
   - Expected: one_off_profile.profile.hash_probe_count_p95 equals `100)  # oracle: the one-off lookup reads the same hash_probe_count 100 as the... (full value in folded executable source)`
   - Expected: one_off_profile.profile.hash_collision_count_p95 equals `40)  # oracle: the one-off lookup reads the same hash_collision_count 40 as t... (full value in folded executable source)`
   - Expected: runtime_set.selected_algorithm() equals `AdaptiveSetAlgorithm.Ordered`
   - Expected: decision.selected equals `CollectionPlanAlgorithm.Ordered`
   - Expected: decision.reason equals `hash-collision-pressure`
   - Expected: one_off.selected equals `decision.selected`
   - Expected: one_off.reason equals `decision.reason`
   - Expected: prepared_decision.selected equals `decision.selected`
   - Expected: prepared_decision.reason equals `decision.reason`
   - Expected: other_target_decision.reason equals `insufficient-cost-evidence`
   - Expected: unpaired_index.profiles[0].hash_probe_count_p95 equals `-2)  # oracle: -2 is the sentinel for an unpaired hash metric, only the probe... (full value in folded executable source)`
   - Expected: unpaired_index.profiles[0].hash_collision_count_p95 equals `-2)  # oracle: -2 is the sentinel for an unpaired hash metric, only the probe... (full value in folded executable source)`
   - Expected: unpaired_decision.reason equals `invalid-profile-hash-facts`
   - Expected: unmeasured_index.profiles[0].hash_probe_count_p95 equals `-1)  # oracle: -1 is the sentinel for no hash measurement, no hash metrics we... (full value in folded executable source)`
   - Expected: unmeasured_index.profiles[0].hash_collision_count_p95 equals `-1)  # oracle: -1 is the sentinel for no hash measurement, no hash metrics we... (full value in folded executable source)`
   - Expected: zero_index.profiles[0].hash_probe_count_p95 equals `0)  # oracle: an explicit measured zero is distinct from the -1 unmeasured se... (full value in folded executable source)`
   - Expected: zero_index.profiles[0].hash_collision_count_p95 equals `0)  # oracle: an explicit measured zero is distinct from the -1 unmeasured se... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 116 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Serialize a profile whose site measured 100 hash probes and 40 collisions and load it into both index forms")
val site = "ast://module/collision#stable"
val target = "x86_64-v3"
val sample = AdaptiveSetWorkloadProfile(
    site_id: site, target_profile_id: target, sample_count: 1,
    size_p95: 100, lookup_count_p95: 1000,
    hit_count_p95: 500, miss_count_p95: 500
)
val metrics: [SprofCollectionMetric] = [
    SprofCollectionMetric(site_id: site, target_profile_id: target, name: "hash_probe_count", value: 100),
    SprofCollectionMetric(site_id: site, target_profile_id: target, name: "hash_collision_count", value: 40)
]
val body = sprof_serialize_collection_profile_with_metrics(
    "module-hash", "collision-workload", [], [sample], metrics)
val loaded = sprof_load_collection_profile_text(body, "module-hash", "collision-workload")
expect(loaded.status).to_equal("loaded")
val collection_index = sprof_build_collection_set_index(loaded)
val metric_index = sprof_build_collection_metric_index(loaded)
expect(collection_index.profiles[0].hash_probe_count_p95).to_equal(100)  # oracle: the fixture supplies hash_probe_count 100
expect(collection_index.profiles[0].hash_collision_count_p95).to_equal(40)  # oracle: the fixture supplies hash_collision_count 40
val one_off_profile = sprof_collection_profile_for_site(loaded, site, target)
expect(one_off_profile.found).to_be(true)
expect(one_off_profile.profile.hash_probe_count_p95).to_equal(100)  # oracle: the one-off lookup reads the same hash_probe_count 100 as the index
expect(one_off_profile.profile.hash_collision_count_p95).to_equal(40)  # oracle: the one-off lookup reads the same hash_collision_count 40 as the index
var runtime_set = AdaptiveTextSet.with_site_and_target(
    AdaptiveSetProfile(linear_size_limit: 8, lookup_promotion_count: 32, allow_hash: true),
    site, target)
expect(runtime_set.apply_workload_profile(collection_index.profiles[0])).to_be(true)
expect(runtime_set.selected_algorithm()).to_equal(AdaptiveSetAlgorithm.Ordered)
var facts = collection_plan_unproven_facts()
facts.collection_kind = "map"
facts.equality_pure = true
facts.duplicate_semantics_preserved = true
facts.order_insensitive = true
facts.mutation_epoch_stable = true
facts.key_hashable = true
facts.key_orderable = true
facts.target_has_hash = true
facts.target_has_ordered = true
facts.ordered_update_bound_proven = true
facts.p0_correctness_ready = true
# These finite bounds apply across the fixture's collection population.
facts.memory_budget_bytes = 4096
facts.linear_extra_memory_bytes = 128
facts.hash_extra_memory_bytes = 2048
facts.ordered_extra_memory_bytes = 3072
val decision = collection_plan_select_with_prepared_metrics(
    facts, collection_index, metric_index, site, target)
expect(decision.selected).to_equal(CollectionPlanAlgorithm.Ordered)
expect(decision.reason).to_equal("hash-collision-pressure")
val one_off = collection_plan_select_with_profile(facts, loaded, site, target)
expect(one_off.selected).to_equal(decision.selected)
expect(one_off.reason).to_equal(decision.reason)
val explained = collection_plan_explain_with_prepared_metrics(
    facts, collection_index, metric_index, site, target)
expect(explained).to_contain("profile.hash_probes_p95=100")
expect(explained).to_contain("profile.hash_collisions_p95=40")
expect(explained).to_contain("selected=ordered")
facts.profile_hash_probes_p95 = 100
facts.profile_hash_collisions_p95 = 40
val prepared_decision = collection_plan_select_with_prepared_profile(
    facts, collection_index, site, target)
expect(prepared_decision.selected).to_equal(decision.selected)
expect(prepared_decision.reason).to_equal(decision.reason)
val prepared_explained = collection_plan_explain_with_prepared_profile(
    facts, collection_index, site, target)
expect(prepared_explained).to_contain("profile.hash_probes_p95=100")
expect(prepared_explained).to_contain("profile.hash_collisions_p95=40")
expect(prepared_explained).to_contain("selected=ordered")
val other_target_decision = collection_plan_select_with_prepared_profile(
    facts, collection_index, site, "aarch64-neon")
expect(other_target_decision.reason).to_equal("insufficient-cost-evidence")
val unpaired_body = sprof_serialize_collection_profile_with_metrics(
    "module-hash", "collision-workload", [], [sample], [metrics[0]])
val unpaired = sprof_load_collection_profile_text(
    unpaired_body, "module-hash", "collision-workload")
val unpaired_index = sprof_build_collection_set_index(unpaired)
expect(unpaired_index.profiles[0].hash_probe_count_p95).to_equal(-2)  # oracle: -2 is the sentinel for an unpaired hash metric, only the probe count was supplied
expect(unpaired_index.profiles[0].hash_collision_count_p95).to_equal(-2)  # oracle: -2 is the sentinel for an unpaired hash metric, only the probe count was supplied
val unpaired_decision = collection_plan_select_with_prepared_metrics(
    facts, sprof_build_collection_set_index(unpaired),
    sprof_build_collection_metric_index(unpaired), site, target)
expect(unpaired_decision.reason).to_equal("invalid-profile-hash-facts")
expect(collection_plan_select_with_profile(
    facts, unpaired, site, target).reason).to_equal("invalid-profile-hash-facts")
expect(collection_plan_select_with_prepared_profile(
    facts, sprof_build_collection_set_index(unpaired), site, target).reason
).to_equal("invalid-profile-hash-facts")
val unmeasured_body = sprof_serialize_collection_profile_with_metrics(
    "module-hash", "collision-workload", [], [sample], [])
val unmeasured = sprof_load_collection_profile_text(
    unmeasured_body, "module-hash", "collision-workload")
val unmeasured_index = sprof_build_collection_set_index(unmeasured)
expect(unmeasured_index.profiles[0].hash_probe_count_p95).to_equal(-1)  # oracle: -1 is the sentinel for no hash measurement, no hash metrics were supplied
expect(unmeasured_index.profiles[0].hash_collision_count_p95).to_equal(-1)  # oracle: -1 is the sentinel for no hash measurement, no hash metrics were supplied
expect(collection_plan_select_with_prepared_profile(
    facts, unmeasured_index, site, target).selected
).to_equal(CollectionPlanAlgorithm.Hash)
expect(collection_plan_explain_with_prepared_profile(
    facts, unmeasured_index, site, target)
).to_contain("profile.hash_probes_p95=unknown")
val zero_metrics: [SprofCollectionMetric] = [
    SprofCollectionMetric(site_id: site, target_profile_id: target, name: "hash_probe_count", value: 0),
    SprofCollectionMetric(site_id: site, target_profile_id: target, name: "hash_collision_count", value: 0)
]
val zero_body = sprof_serialize_collection_profile_with_metrics(
    "module-hash", "collision-workload", [], [sample], zero_metrics)
val zero_loaded = sprof_load_collection_profile_text(
    zero_body, "module-hash", "collision-workload")
val zero_index = sprof_build_collection_set_index(zero_loaded)
expect(zero_index.profiles[0].hash_probe_count_p95).to_equal(0)  # oracle: an explicit measured zero is distinct from the -1 unmeasured sentinel
expect(zero_index.profiles[0].hash_collision_count_p95).to_equal(0)  # oracle: an explicit measured zero is distinct from the -1 unmeasured sentinel
expect(collection_plan_select_with_prepared_profile(
    facts, zero_index, site, target).selected
).to_equal(CollectionPlanAlgorithm.Hash)
```

</details>

#### admitted feedback cannot supply an unknown memory budget through any bridge

- Load an admitted profile and ask all three selectors with an unknown memory budget
   - Expected: loaded.status equals `loaded`
   - Expected: one_off.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: prepared.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: with_metrics.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: one_off.reason equals `memory-budget-unproven`
   - Expected: prepared.reason equals `memory-budget-unproven`
   - Expected: with_metrics.reason equals `memory-budget-unproven`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Load an admitted profile and ask all three selectors with an unknown memory budget")
val site = "ast://module/memory#stable"
val target = "x86_64-v3"
val sample = AdaptiveSetWorkloadProfile(site_id: site, target_profile_id: target,
    sample_count: 1, size_p95: 100, lookup_count_p95: 1000,
    hit_count_p95: 500, miss_count_p95: 500)
val body = sprof_serialize_collection_profile("memory-module", "memory-workload", [], [sample])
val loaded = sprof_load_collection_profile_text(body, "memory-module", "memory-workload")
expect(loaded.status).to_equal("loaded")
val index = sprof_build_collection_set_index(loaded)
val metrics = sprof_build_collection_metric_index(loaded)
var facts = collection_profile_memory_facts()
facts.memory_budget_bytes = -1
val one_off = collection_plan_select_with_profile(facts, loaded, site, target)
val prepared = collection_plan_select_with_prepared_profile(facts, index, site, target)
val with_metrics = collection_plan_select_with_prepared_metrics(facts, index, metrics, site, target)
expect(one_off.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(prepared.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(with_metrics.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(one_off.reason).to_equal("memory-budget-unproven")
expect(prepared.reason).to_equal("memory-budget-unproven")
expect(with_metrics.reason).to_equal("memory-budget-unproven")
```

</details>

#### profile selection preserves exact supplied memory bounds and rejects one byte over

- Ask the selectors with a budget that fits the hash cost exactly and then one byte below it
   - Expected: loaded.status equals `loaded`
   - Expected: static_only.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: static_only.evidence equals `static`
   - Expected: automatic.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: automatic.evidence equals `admitted-profile`
   - Expected: exact.selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select_with_prepared_profile(facts, index, site, target).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: collection_plan_select_with_prepared_metrics(facts, index, metrics, site, target).selected equals `CollectionPlanAlgorithm.Hash`
   - Expected: over.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: prepared_over.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: metrics_over.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: over.hash_rejection equals `memory-budget-exceeded`
   - Expected: prepared_over.hash_rejection equals `memory-budget-exceeded`
   - Expected: metrics_over.hash_rejection equals `memory-budget-exceeded`
   - Expected: automatic_over.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: automatic_over.hash_rejection equals `memory-budget-exceeded`
   - Expected: automatic_over.ordered_rejection equals `memory-budget-exceeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Ask the selectors with a budget that fits the hash cost exactly and then one byte below it")
val site = "ast://module/memory#stable"
val target = "x86_64-v3"
val sample = AdaptiveSetWorkloadProfile(site_id: site, target_profile_id: target,
    sample_count: 1, size_p95: 100, lookup_count_p95: 1000,
    hit_count_p95: 500, miss_count_p95: 500)
val body = sprof_serialize_collection_profile("memory-module", "memory-workload", [], [sample])
val loaded = sprof_load_collection_profile_text(body, "memory-module", "memory-workload")
expect(loaded.status).to_equal("loaded")
val index = sprof_build_collection_set_index(loaded)
val metrics = sprof_build_collection_metric_index(loaded)
var facts = collection_profile_memory_facts()
val static_only = collection_plan_select_with_profile(facts, loaded, site, "other-target")
expect(static_only.selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(static_only.evidence).to_equal("static")
val automatic = collection_plan_select_with_profile(facts, loaded, site, target)
expect(automatic.selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(automatic.evidence).to_equal("admitted-profile")
facts.attribute = "hash"
val exact = collection_plan_select_with_profile(facts, loaded, site, target)
expect(exact.selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(collection_plan_select_with_prepared_profile(facts, index, site, target).selected).to_equal(CollectionPlanAlgorithm.Hash)
expect(collection_plan_select_with_prepared_metrics(facts, index, metrics, site, target).selected).to_equal(CollectionPlanAlgorithm.Hash)
facts.memory_budget_bytes = 511
val over = collection_plan_select_with_profile(facts, loaded, site, target)
val prepared_over = collection_plan_select_with_prepared_profile(facts, index, site, target)
val metrics_over = collection_plan_select_with_prepared_metrics(facts, index, metrics, site, target)
expect(over.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(prepared_over.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(metrics_over.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(over.hash_rejection).to_equal("memory-budget-exceeded")
expect(prepared_over.hash_rejection).to_equal("memory-budget-exceeded")
expect(metrics_over.hash_rejection).to_equal("memory-budget-exceeded")
facts.attribute = "auto"
val automatic_over = collection_plan_select_with_profile(facts, loaded, site, target)
expect(automatic_over.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(automatic_over.hash_rejection).to_equal("memory-budget-exceeded")
expect(automatic_over.ordered_rejection).to_equal("memory-budget-exceeded")
```

</details>

#### hot feedback cannot invent a candidate memory estimate or repair invalid memory facts

- Ask the selectors for an explicit hash with an unknown and then a malformed hash memory cost
   - Expected: loaded.status equals `loaded`
   - Expected: unknown.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: prepared_unknown.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: metrics_unknown.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: unknown.hash_rejection equals `memory-estimate-unproven`
   - Expected: prepared_unknown.hash_rejection equals `memory-estimate-unproven`
   - Expected: metrics_unknown.hash_rejection equals `memory-estimate-unproven`
   - Expected: invalid.selected equals `CollectionPlanAlgorithm.Original`
   - Expected: invalid.reason equals `invalid-memory-facts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Ask the selectors for an explicit hash with an unknown and then a malformed hash memory cost")
val site = "ast://module/memory#stable"
val target = "x86_64-v3"
val sample = AdaptiveSetWorkloadProfile(site_id: site, target_profile_id: target,
    sample_count: 1, size_p95: 100, lookup_count_p95: 1000,
    hit_count_p95: 500, miss_count_p95: 500)
val body = sprof_serialize_collection_profile("memory-module", "memory-workload", [], [sample])
val loaded = sprof_load_collection_profile_text(body, "memory-module", "memory-workload")
expect(loaded.status).to_equal("loaded")
val index = sprof_build_collection_set_index(loaded)
val metrics = sprof_build_collection_metric_index(loaded)
var facts = collection_profile_memory_facts()
facts.attribute = "hash"
facts.hash_extra_memory_bytes = -1
val unknown = collection_plan_select_with_profile(facts, loaded, site, target)
val prepared_unknown = collection_plan_select_with_prepared_profile(facts, index, site, target)
val metrics_unknown = collection_plan_select_with_prepared_metrics(facts, index, metrics, site, target)
expect(unknown.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(prepared_unknown.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(metrics_unknown.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(unknown.hash_rejection).to_equal("memory-estimate-unproven")
expect(prepared_unknown.hash_rejection).to_equal("memory-estimate-unproven")
expect(metrics_unknown.hash_rejection).to_equal("memory-estimate-unproven")
facts.hash_extra_memory_bytes = -2
val invalid = collection_plan_select_with_profile(facts, loaded, site, target)
expect(invalid.selected).to_equal(CollectionPlanAlgorithm.Original)
expect(invalid.reason).to_equal("invalid-memory-facts")
```

</details>

#### persists named P6 samples and summarizes their distribution

- Persist 20 join_output_count samples and compute their statistics directly, through an index and through a stale module
   - Expected: loaded.status equals `loaded`
   - Expected: loaded.metrics.len() equals `20)  # oracle: the loop pushes one metric per value 0..19, 20 rows`
   - Expected: stats.count equals `20)  # oracle: 20 metric values were persisted for this site and target`
   - Expected: stats.min equals `0)  # oracle: the series starts at 0`
   - Expected: stats.max equals `19)  # oracle: the series ends at 19`
   - Expected: stats.mean equals `9.5)  # oracle: values 0..19 sum to 190, and 190 / 20 is 9.5`
   - Expected: stats.p50 equals `9)  # oracle: nearest-rank median of 20 sorted values is index (20*50-1)/100 ... (full value in folded executable source)`
   - Expected: stats.p95 equals `18)  # oracle: nearest-rank p95 of 20 sorted values is index (20*95-1)/100 = ... (full value in folded executable source)`
   - Expected: stats.histogram[0] equals `1)  # oracle: histogram bucket 0 holds only the value 0, and the series has o... (full value in folded executable source)`
   - Expected: index.metric_count equals `20)  # oracle: the admitted index counts all 20 metric rows`
   - Expected: prepared.count equals `stats.count`
   - Expected: prepared.p95 equals `stats.p95`
   - Expected: prepared.histogram[0] equals `stats.histogram[0]`
   - Expected: reloaded.metrics.len() equals `20)  # oracle: the file round trip keeps all 20 metric rows`


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Persist 20 join_output_count samples and compute their statistics directly, through an index and through a stale module")
var metrics: [SprofCollectionMetric] = []
for value in 0..20:
    metrics.push(SprofCollectionMetric(site_id: "ast://module/join#stable", target_profile_id: "x86_64-v3", name: "join_output_count", value: value))
val body = sprof_serialize_collection_profile_with_metrics("module-hash", "join-workload", [], [], metrics)
expect(body).to_contain("metric;sample=0")
val loaded = sprof_load_collection_profile_text(body, "module-hash", "join-workload")
expect(loaded.status).to_equal("loaded")
expect(loaded.metrics.len()).to_equal(20)  # oracle: the loop pushes one metric per value 0..19, 20 rows
val stats = sprof_collection_metric_stats(loaded, "ast://module/join#stable", "x86_64-v3", "join_output_count")
expect(stats.found).to_be(true)
expect(stats.count).to_equal(20)  # oracle: 20 metric values were persisted for this site and target
expect(stats.min).to_equal(0)  # oracle: the series starts at 0
expect(stats.max).to_equal(19)  # oracle: the series ends at 19
expect(stats.mean).to_equal(9.5)  # oracle: values 0..19 sum to 190, and 190 / 20 is 9.5
expect(stats.p50).to_equal(9)  # oracle: nearest-rank median of 20 sorted values is index (20*50-1)/100 = 9, the value 9
expect(stats.p95).to_equal(18)  # oracle: nearest-rank p95 of 20 sorted values is index (20*95-1)/100 = 18, the value 18
expect(stats.histogram[0]).to_equal(1)  # oracle: histogram bucket 0 holds only the value 0, and the series has one zero
expect(sprof_collection_metric_stats(loaded, "ast://module/join#stable", "other-target", "join_output_count").found).to_be(false)
val index = sprof_build_collection_metric_index(loaded)
expect(index.admitted).to_be(true)
expect(index.metric_count).to_equal(20)  # oracle: the admitted index counts all 20 metric rows
val prepared = sprof_indexed_collection_metric_stats(index, "ast://module/join#stable", "x86_64-v3", "join_output_count")
expect(prepared.found).to_be(true)
expect(prepared.count).to_equal(stats.count)
expect(prepared.p95).to_equal(stats.p95)
expect(prepared.histogram[0]).to_equal(stats.histogram[0])
expect(sprof_indexed_collection_metric_stats(index, "ast://module/join#stable", "other-target", "join_output_count").found).to_be(false)
val stale = sprof_load_collection_profile_text(body, "other-module", "join-workload")
expect(sprof_collection_metric_stats(stale, "ast://module/join#stable", "x86_64-v3", "join_output_count").found).to_be(false)
expect(sprof_build_collection_metric_index(stale).admitted).to_be(false)
val path = get_temp_dir() + "/simple_collection_metrics_{rt_getpid()}_{time_now_unix_micros()}.sprof"
expect(sprof_write_collection_profile_file_with_metrics(path, "module-hash", "join-workload", [], [], metrics)).to_be(true)
val reloaded = sprof_load_collection_profile_file(path, "module-hash", "join-workload")
expect(reloaded.metrics.len()).to_equal(20)  # oracle: the file round trip keeps all 20 metric rows
expect(file_delete(path)).to_be(true)
```

</details>

#### rejects malformed named metrics and duplicate sample identities

- Load metric texts with a duplicate identity, a clashing set record, a changed value and an unknown name
   - Expected: sprof_load_collection_profile_text("{header}\n{metric}\n{metric}", "module-hash", "join-workload").status equals `invalid`
   - Expected: sprof_load_collection_profile_text("{header}\n{set_record}\n{metric}", "module-hash", "join-workload").status equals `invalid`
   - Expected: sprof_load_collection_profile_text("{header}\n{metric};value=8", "module-hash", "join-workload").status equals `invalid`
   - Expected: sprof_load_collection_profile_text("{header}\nmetric;sample=0;site=ast://module/join#stable;target=x86_64-v3;name=unknown;value=7", "module-hash", "join-workload").status equals `invalid`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Load metric texts with a duplicate identity, a clashing set record, a changed value and an unknown name")
val header = "header;schema=sprof-v2;module=module-hash;workload=join-workload"
val metric = "metric;sample=0;site=ast://module/join#stable;target=x86_64-v3;name=hash_probe_count;value=7"
expect(sprof_load_collection_profile_text("{header}\n{metric}\n{metric}", "module-hash", "join-workload").status).to_equal("invalid")
val set_record = "collection;sample=0;site=ast://module/join#stable;target=x86_64-v3;samples=1;size_p95=1;lookup_p95=1;hits_p95=1;misses_p95=0"
expect(sprof_load_collection_profile_text("{header}\n{set_record}\n{metric}", "module-hash", "join-workload").status).to_equal("invalid")
expect(sprof_load_collection_profile_text("{header}\n{metric};value=8", "module-hash", "join-workload").status).to_equal("invalid")
expect(sprof_load_collection_profile_text("{header}\nmetric;sample=0;site=ast://module/join#stable;target=x86_64-v3;name=unknown;value=7", "module-hash", "join-workload").status).to_equal("invalid")
val invalid_selectivity = SprofCollectionMetric(site_id: "ast://module/join#stable", target_profile_id: "x86_64-v3", name: "filter_selectivity", value: 1000001)
expect(sprof_collection_metric_valid(invalid_selectivity)).to_be(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 22 |
| Active scenarios | 22 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-004`
- `REQ-PSC-003`
- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `2089e039685fbaafb280241eeee0828e339bea5bb06ba6750d4114c117d61707`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2089e039685fbaafb280241eeee0828e339bea5bb06ba6750d4114c117d61707`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2089e039685fbaafb280241eeee0828e339bea5bb06ba6750d4114c117d61707`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/app/optimize/sprof_collection_profile_spec.spl
mirror: doc/06_spec/01_unit/app/optimize/sprof_collection_profile_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/optimize/sprof_collection_profile_spec.spl:131:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'computes source identity without changing an active parser' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/optimize/sprof_collection_profile_spec.spl:144:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'admits an attribute switch while retaining code and path identity checks' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/optimize/sprof_collection_profile_spec.spl:165:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'persists typed integer-key map and set observations together' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/optimize/sprof_collection_profile_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
