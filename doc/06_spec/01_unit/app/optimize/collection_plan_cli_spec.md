# collection_plan_cli_spec

> Executable spec of the collection explanation command

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_plan_cli_spec

Executable spec of the collection explanation command

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/optimize/collection_plan_cli_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the collection explanation command
(`simple optimize --explain-collection-plan`). Owners are the maintainers of
`src/app/optimize/collection_plan_cli.spl`; readers are compiler and tooling
authors. Requirements: REQ-PSC-006 (explainability) and REQ-PSC-004 (persisted
feedback must pass the same admission in explanation and execution).
The command explains an attributed container using its parser-issued site. It
must distinguish a proved default constructor from a factory whose returned
container may carry a different policy.

| Scenario | Expected outcome |
|---|---|
| Typed `Factory.new()` or `instance.new()` initializer | Initializer remains unproved; its method name is insufficient evidence. |
| Matching `AdaptiveTextSet.new()` with no arguments | Recognized as the default adaptive constructor. |
| Source fixture with auto and forced linear attributes | Four distinct sites retain their declared algorithms. |
| Identical declarations in separate nested functions | Site identities include the respective lexical owners. |
| Attributed class field defaults | Set and map fields retain owner and algorithm identity. |
| Forced ordered attribute on a typed factory | Explanation reports the explicit algorithm and unproved initializer. |
| Requested default site | Explanation names the requested site and discloses disconnected typed MIR. |
| Generic auto map | Explanation includes key-order guards and unsupported-key demotion. |
| Admitted collision-heavy profile | Explanation reports ordered storage with measured probe and collision counts. |
| Incomplete, duplicated or impossible hash measurements | Explanation refuses with one fixed error line. |
## Operator workflow
Run: bin/simple test test/01_unit/app/optimize/collection_plan_cli_spec.spl
Source fixtures are read from `test/02_integration/compiler/`; profile files for
the measurement scenarios are written to the platform temp directory and removed.
## Compatibility and limitations
The spec is tagged in-development and tracks the merge fallout in the linked bug
report, so whole-suite runs skip it. An earlier Phase 1 diagnostic
(doc/03_plan/evidence/seven_plans/windows/item7_initializer_explanation_2026-09-29.md)
recorded the collision scenario reporting 100 collisions instead of 40; the
current run passes all ten scenarios, and this manual is not a production gate.
## Verification guidance and troubleshooting
A failure in the first three scenarios means source-site discovery changed
what counts as a proved constructor or how many sites a file holds. A failure
in the explanation scenarios means the report lost a field a reader depends on:
site, algorithm, evidence, guard or rejection reason. A failure in the last
two means measured hash probe and collision counts are read differently from
the executor.

## Scenarios

### collection explanation uses parser-issued attributed sites

#### keeps typed factory and instance new initializers unproved

- Parse an attributed declaration whose initializer is a factory call and an instance call
   - Expected: sites.len() equals `1)  # oracle: each fixture source holds one attributed declaration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse an attributed declaration whose initializer is a factory call and an instance call")
for initializer in ["Factory.new()", "instance.new()"]:
    val source = "fn main():\n    @collection_algorithm(\"auto\")\n    val chosen: AdaptiveTextSet = " + initializer + "\n"
    val parsed = collection_plan_source_sites(source, "factory_new_collection.spl")
    expect(parsed != nil).to_be(true)
    val sites = parsed.unwrap()
    expect(sites.len()).to_equal(1)  # oracle: each fixture source holds one attributed declaration
    expect(sites[0].direct_new).to_be(false)
```

</details>

#### recognizes the matching zero argument adaptive constructor

- Parse an attributed declaration that calls the matching zero-argument family constructor
   - Expected: parsed.unwrap().len() equals `1)  # oracle: the fixture source holds one attributed declaration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse an attributed declaration that calls the matching zero-argument family constructor")
val source = "fn main():\n    @collection_algorithm(\"auto\")\n    val chosen: AdaptiveTextSet = AdaptiveTextSet.new()\n"
val parsed = collection_plan_source_sites(source, "direct_new_collection.spl")
expect(parsed != nil).to_be(true)
expect(parsed.unwrap().len()).to_equal(1)  # oracle: the fixture source holds one attributed declaration
expect(parsed.unwrap()[0].direct_new).to_be(true)
```

</details>

#### finds each attributed initializer with its source attribute

- Parse the CLI feedback probe source and count its sites by declared attribute
   - Expected: sites.len() equals `4)  # oracle: probe_profile_switchable_cli_feedback.spl declares four attribu... (full value in folded executable source)`
   - Expected: auto_count equals `3)  # oracle: three of the four probe sites declare auto`
   - Expected: linear_count equals `1)  # oracle: the remaining probe site declares linear`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse the CLI feedback probe source and count its sites by declared attribute")
val source = read_file_text(COLLECTION_PLAN_SOURCE)
val parsed = collection_plan_source_sites(source, COLLECTION_PLAN_SOURCE)
expect(parsed != nil).to_be(true)
val sites = parsed.unwrap()
expect(sites.len()).to_equal(4)  # oracle: probe_profile_switchable_cli_feedback.spl declares four attributed initializers
var auto_count = 0
var linear_count = 0
for site in sites:
    expect(site.site_id).to_start_with("ast://")
    expect(site.direct_new).to_be(true)
    if site.attribute == "auto":
        auto_count = auto_count + 1
    elif site.attribute == "linear":
        linear_count = linear_count + 1
expect(auto_count).to_equal(3)  # oracle: three of the four probe sites declare auto
expect(linear_count).to_equal(1)  # oracle: the remaining probe site declares linear
```

</details>

#### includes a named nested function in the attributed local site

- Parse two nested functions that declare an identical attributed local
   - Expected: sites.len() equals `2)  # oracle: one site per nested function, left and right`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse two nested functions that declare an identical attributed local")
val source = "fn outer():\n    fn left():\n        @collection_algorithm(\"auto\")\n        val chosen = AdaptiveTextSet.new()\n    fn right():\n        @collection_algorithm(\"auto\")\n        val chosen = AdaptiveTextSet.new()\n"
val parsed = collection_plan_source_sites(source, "nested_collection_owner.spl")
expect(parsed != nil).to_be(true)
val sites = parsed.unwrap()
expect(sites.len()).to_equal(2)  # oracle: one site per nested function, left and right
var left = ""
var right = ""
for site in sites:
    if site.site_id.contains("/outer/left/local/chosen#"):
        left = site.site_id
    if site.site_id.contains("/outer/right/local/chosen#"):
        right = site.site_id
expect(left).to_start_with("ast://")
expect(right).to_start_with("ast://")
expect(left == right).to_be(false)
```

</details>

#### includes attributed class field defaults

- Parse the attributed field fixture and look for the set and map holder fields


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse the attributed field fixture and look for the set and map holder fields")
val source = read_file_text(COLLECTION_PLAN_FIELD_SOURCE)
val parsed = collection_plan_source_sites(source, COLLECTION_PLAN_FIELD_SOURCE)
expect(parsed != nil).to_be(true)
var set_field = false
var map_field = false
for site in parsed.unwrap():
    if site.site_id.contains("/AttributedHolder/items#"):
        set_field = site.collection_type == "AdaptiveTextSet" and site.attribute == "ordered"
    if site.site_id.contains("/AttributedMapHolder/items#"):
        map_field = site.collection_type == "AdaptiveTextMap" and site.attribute == "ordered"
expect(set_field).to_be(true)
expect(map_field).to_be(true)
```

</details>

#### explains a forced algorithm on a typed factory initializer

- Parse the field fixture and locate the factory-initialized holder site
   - Expected: site.attribute equals `ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse the field fixture and locate the factory-initialized holder site")
val source = read_file_text(COLLECTION_PLAN_FIELD_SOURCE)
val parsed = collection_plan_source_sites(source, COLLECTION_PLAN_FIELD_SOURCE)
expect(parsed != nil).to_be(true)
var factory_site = ""
for site in parsed.unwrap():
    if site.site_id.contains("/FactoryAttributedHolder/items#"):
        expect(site.direct_new).to_be(false)
        expect(site.attribute).to_equal("ordered")
        factory_site = site.site_id
expect(factory_site).to_start_with("ast://")
val report = collection_plan_explain_file(
    COLLECTION_PLAN_FIELD_SOURCE, "", "", "x86_64-v3", factory_site)
expect(report).to_contain("selected=ordered")
expect(report).to_contain("evidence=source-attribute")
expect(report).to_contain("guard.initializer=unproved-custom-initializer")
```

</details>

#### explains default initial storage only for the requested site

- Explain the first site of the probe source and read the report for that site


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Explain the first site of the probe source and read the report for that site")
val source = read_file_text(COLLECTION_PLAN_SOURCE)
val parsed = collection_plan_source_sites(source, COLLECTION_PLAN_SOURCE)
expect(parsed != nil).to_be(true)
val sites = parsed.unwrap()
val report = collection_plan_explain_file(
    COLLECTION_PLAN_SOURCE, "", "", "x86_64-v3", sites[0].site_id
)
expect(report).to_contain("site=" + sites[0].site_id)
expect(report).to_contain("selected=linear")
expect(report).to_contain("guard.typed_mir=unconnected")
```

</details>

#### reports the generic key guard and automatic demotion fallback

- Locate the generic auto map site and explain it


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Locate the generic auto map site and explain it")
val source = read_file_text(COLLECTION_PLAN_GENERIC_SOURCE)
val parsed = collection_plan_source_sites(source, COLLECTION_PLAN_GENERIC_SOURCE)
expect(parsed != nil).to_be(true)
var generic_site = ""
for site in parsed.unwrap():
    if site.collection_type == "AdaptiveMap" and site.attribute == "auto":
        generic_site = site.site_id
expect(generic_site).to_start_with("ast://")
val report = collection_plan_explain_file(
    COLLECTION_PLAN_GENERIC_SOURCE, "", "", "x86_64-v3", generic_site)
expect(report).to_contain("guard.key_order=native-order-checked-on-keyed-use")
expect(report).to_contain("forced-ordered-key-error")
expect(report).to_contain("unsupported-key-demotion")
```

</details>

#### explains a measured collision-driven ordered auto choice

- Describe a site with 100 hash probes and 40 collisions and write it as a profile for the first auto site
- Explain the same site against that profile and read the measured evidence


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val source = read_file_text(COLLECTION_PLAN_SOURCE)
val parsed = collection_plan_source_sites(source, COLLECTION_PLAN_SOURCE)
expect(parsed != nil).to_be(true)
var site_id = ""
for site in parsed.unwrap():
    if site.attribute == "auto" and site_id == "":
        site_id = site.site_id
expect(site_id).to_start_with("ast://")
step("Describe a site with 100 hash probes and 40 collisions and write it as a profile for the first auto site")
val target = "x86_64-v3"
val prior = AdaptiveSetWorkloadProfile(
    site_id: site_id, target_profile_id: target, sample_count: 1,
    size_p95: 100, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 20
)
val metrics: [SprofCollectionMetric] = [
    SprofCollectionMetric(site_id: site_id, target_profile_id: target, name: "hash_probe_count", value: 100),
    SprofCollectionMetric(site_id: site_id, target_profile_id: target, name: "hash_collision_count", value: 40)
]
val path = get_temp_dir() + "/simple_collection_explain_{rt_getpid()}_{time_now_unix_micros()}.sprof"
val identity = sprof_source_module_identity_from_text(COLLECTION_PLAN_SOURCE, source)
expect(sprof_write_collection_profile_file_with_metrics(
    path, identity, "collision-workload", [], [prior], metrics)).to_be(true)
step("Explain the same site against that profile and read the measured evidence")
val report = collection_plan_explain_file(
    COLLECTION_PLAN_SOURCE, path, "collision-workload", target, site_id)
expect(report).to_contain("selected=ordered")
expect(report).to_contain("profile.hash_probes_p95=100")
expect(report).to_contain("profile.hash_collisions_p95=40")
expect(report).to_contain("rejected.hash=profile-hash-collisions")
expect(report).to_contain("guard.live_hash_collision=window=32")
expect(file_delete(path)).to_be(true)
```

</details>

#### rejects incomplete and inconsistent hash measurements before explaining

- Write profiles with a missing collision metric, a duplicated probe metric and collisions above probes, then explain each
   - Expected: report equals `error: collection profile has invalid target measurements`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val source = read_file_text(COLLECTION_PLAN_SOURCE)
val parsed = collection_plan_source_sites(source, COLLECTION_PLAN_SOURCE)
expect(parsed != nil).to_be(true)
val site_id = parsed.unwrap()[0].site_id
val target = "x86_64-v3"
val prior = AdaptiveSetWorkloadProfile(
    site_id: site_id, target_profile_id: target, sample_count: 1,
    size_p95: 100, lookup_count_p95: 100,
    hit_count_p95: 80, miss_count_p95: 20
)
val identity = sprof_source_module_identity_from_text(COLLECTION_PLAN_SOURCE, source)
step("Write profiles with a missing collision metric, a duplicated probe metric and collisions above probes, then explain each")
for invalid_case in 0..3:
    var metrics: [SprofCollectionMetric] = [
        SprofCollectionMetric(site_id: site_id, target_profile_id: target,
            name: "hash_probe_count", value: 100)
    ]
    if invalid_case > 0:
        metrics.push(SprofCollectionMetric(site_id: site_id, target_profile_id: target,
            name: "hash_collision_count", value: if invalid_case == 2: 101 else: 40))
    if invalid_case == 1:
        metrics.push(SprofCollectionMetric(site_id: site_id, target_profile_id: target,
            name: "hash_probe_count", value: 100))
    val path = get_temp_dir() + "/simple_collection_invalid_{rt_getpid()}_{time_now_unix_micros()}.sprof"
    expect(sprof_write_collection_profile_file_with_metrics(
        path, identity, "invalid-workload", [], [prior], metrics)).to_be(true)
    val report = collection_plan_explain_file(
        COLLECTION_PLAN_SOURCE, path, "invalid-workload", target, site_id)
    expect(file_delete(path)).to_be(true)
    expect(report).to_equal("error: collection profile has invalid target measurements")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-006`
- `REQ-PSC-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `8cde71a5021ca998679605e72e515c16be723b25e2b65e9ee36879d648a96070`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `8cde71a5021ca998679605e72e515c16be723b25e2b65e9ee36879d648a96070`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `8cde71a5021ca998679605e72e515c16be723b25e2b65e9ee36879d648a96070`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/app/optimize/collection_plan_cli_spec.spl
mirror: doc/06_spec/01_unit/app/optimize/collection_plan_cli_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/optimize/collection_plan_cli_spec.spl:68:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps typed factory and instance new initializers unproved' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/optimize/collection_plan_cli_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'recognizes the matching zero argument adaptive constructor' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/optimize/collection_plan_cli_spec.spl:88:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'finds each attributed initializer with its source attribute' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/optimize/collection_plan_cli_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
