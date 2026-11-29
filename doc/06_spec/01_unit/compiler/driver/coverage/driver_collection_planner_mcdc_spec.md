# driver_collection_planner_mcdc_spec

> The driver owns the collection registry for one request: it replaces the registry

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# driver_collection_planner_mcdc_spec

The driver owns the collection registry for one request: it replaces the registry

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/coverage/driver_collection_planner_mcdc_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The driver owns the collection registry for one request: it replaces the registry
atomically, and publishes pre-MIR analysis snapshots only when every configured binding
is admitted against the retained HIR modules. This spec drives the configuration and
admission refusals that need no typed function body. Readers are driver authors who
change registry configuration or HIR admission.
Plan: doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/driver/coverage/driver_collection_planner_mcdc_spec.spl
## Compatibility and limitations
Bindings that pass the owner, backend and definition checks need a typed function whose
ABI digest equals the registry fingerprint; those admission refusals (receiver, signature,
arity) are covered only through the existing session spec.
## Verification guidance and troubleshooting
A RED scenario prints the driver error list; the first entry is the refusal that stopped
admission, and the collection snapshots are always empty after a refusal.

## Scenarios

### Registry configuration

#### refuses an unparsable registry and remembers the reason

- Configure with empty source
- Verify the error is returned and kept, and the session is configured but empty
   - Expected: driver.collection_registry_error equals `outcome.unwrap_err()`
   - Expected: driver.collection_registries.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Configure with empty source")
var driver = fresh_driver()
val outcome = driver.configure_collection_registry("", [])
step("Verify the error is returned and kept, and the session is configured but empty")
expect(outcome.is_err()).to_be(true)
expect(driver.collection_registry_error).to_equal(outcome.unwrap_err())
expect(driver.collection_registry_configured).to_be(true)
expect(driver.collection_registries.len()).to_equal(0)
```

</details>

#### refuses a binding that names no module and keeps the old evidence cleared

- Configure a valid registry, then reconfigure with a module-less binding
- Verify the first admits one module registry and the second is refused with nothing retained
   - Expected: driver.collection_registries.len() equals `0`
   - Expected: driver.collection_bindings.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Configure a valid registry, then reconfigure with a module-less binding")
var driver = fresh_driver()
val first = driver.configure_collection_registry(registry_source(), [binding("fixture/module.spl")])
val second = driver.configure_collection_registry(registry_source(), [binding("")])
step("Verify the first admits one module registry and the second is refused with nothing retained")
expect(first.is_ok()).to_be(true)
expect(second.unwrap_err()).to_contain("module-missing")
expect(driver.collection_registries.len()).to_equal(0)
expect(driver.collection_bindings.len()).to_equal(0)
```

</details>

#### retains the registry version and source after a successful configuration

- Configure a valid registry with one binding
- Verify the retained state
   - Expected: driver.collection_registry_version equals `fixture-v1`
   - Expected: driver.collection_bindings.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Configure a valid registry with one binding")
var driver = fresh_driver()
driver.configure_collection_registry(registry_source(), [binding("fixture/module.spl")]).unwrap()
step("Verify the retained state")
expect(driver.collection_registry_version).to_equal("fixture-v1")
expect(driver.collection_bindings.len()).to_equal(1)
expect(driver.collection_registries.has("fixture/module.spl")).to_be(true)
```

</details>

### Pre-MIR admission

#### publishes nothing when HIR is not admitted and nothing when no registry is configured

- Analyze with HIR refused, then with an unconfigured session
- Verify the booleans and the empty snapshots
   - Expected: unconfigured.collection_analyses.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Analyze with HIR refused, then with an unconfigured session")
var refused = fresh_driver()
val not_admitted = refused.analyze_collections_before_mir(false)
var unconfigured = fresh_driver()
val skipped = unconfigured.analyze_collections_before_mir(true)
step("Verify the booleans and the empty snapshots")
expect(not_admitted).to_be(false)
expect(skipped).to_be(true)  # oracle: no registry means no collection authority and nothing to refuse
expect(unconfigured.collection_analyses.len()).to_equal(0)
```

</details>

#### refuses analysis after a configuration error

- Configure with a broken registry, then analyze
- Verify admission failed with the configuration error recorded
   - Expected: driver.collection_analyses.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Configure with a broken registry, then analyze")
var driver = fresh_driver()
driver.configure_collection_registry("", [])
val admitted = driver.analyze_collections_before_mir(true)
step("Verify admission failed with the configuration error recorded")
expect(admitted).to_be(false)
expect(driver.collection_analyses.len()).to_equal(0)
```

</details>

#### refuses an incomplete HIR population

- Declare two admitted modules but retain only one
- Verify admission failed
   - Expected: driver.collection_analyses.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Declare two admitted modules but retain only one")
var driver = fresh_driver()
driver.configure_collection_registry(registry_source(), []).unwrap()
driver.ctx.hir_modules["first"] = hir_module("first", "first.spl")
driver.ctx.hir_module_count_value = 2
val admitted = driver.analyze_collections_before_mir(true)
step("Verify admission failed")
expect(admitted).to_be(false)
expect(driver.collection_analyses.len()).to_equal(0)
```

</details>

#### refuses modules with an empty or repeated path

- Retain a module with no path, then two modules with the same path
- Verify both are refused


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Retain a module with no path, then two modules with the same path")
var empty_path = fresh_driver()
empty_path.configure_collection_registry(registry_source(), []).unwrap()
empty_path.ctx.hir_modules["a"] = hir_module("a", "")
empty_path.ctx.hir_module_count_value = 1
var repeated = fresh_driver()
repeated.configure_collection_registry(registry_source(), []).unwrap()
repeated.ctx.hir_modules["a"] = hir_module("a", "same.spl")
repeated.ctx.hir_modules["b"] = hir_module("b", "same.spl")
repeated.ctx.hir_module_count_value = 2
step("Verify both are refused")
expect(empty_path.analyze_collections_before_mir(true)).to_be(false)
expect(repeated.analyze_collections_before_mir(true)).to_be(false)
```

</details>

#### refuses a binding whose module is missing, or whose backend or definition does not match

- Admit a binding with no retained module, then with a module that lacks the definition
- Verify both are refused with no snapshot published
   - Expected: undefined.collection_analyses.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-007
step("Admit a binding with no retained module, then with a module that lacks the definition")
var missing = fresh_driver()
missing.configure_collection_registry(registry_source(), [binding("fixture/module.spl")]).unwrap()
missing.ctx.hir_modules["other"] = hir_module("other", "other.spl")
missing.ctx.hir_module_count_value = 1
var undefined = fresh_driver()
undefined.configure_collection_registry(registry_source(), [binding("fixture/module.spl")]).unwrap()
undefined.ctx.hir_modules["fixture"] = hir_module("fixture", "fixture/module.spl")
undefined.ctx.hir_module_count_value = 1
step("Verify both are refused with no snapshot published")
expect(missing.analyze_collections_before_mir(true)).to_be(false)
expect(undefined.analyze_collections_before_mir(true)).to_be(false)
expect(undefined.collection_analyses.len()).to_equal(0)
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

- `REQ-PSC-007`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `04375476712189b4ad307a99ce9c50d4571d05c26b151d24a4b60d3d8037f228`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `04375476712189b4ad307a99ce9c50d4571d05c26b151d24a4b60d3d8037f228`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `04375476712189b4ad307a99ce9c50d4571d05c26b151d24a4b60d3d8037f228`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/compiler/driver/coverage/driver_collection_planner_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/coverage/driver_collection_planner_mcdc_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/coverage/driver_collection_planner_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/coverage/driver_collection_planner_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 8 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
doc/06_spec/01_unit/compiler/driver/coverage/driver_collection_planner_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
