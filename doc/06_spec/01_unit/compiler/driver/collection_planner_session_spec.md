# collection_planner_session_spec

> Driver-owned collection registry lifecycle and pre-MIR analysis. The compiler

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_planner_session_spec

Driver-owned collection registry lifecycle and pre-MIR analysis. The compiler

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/collection_planner_session_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Driver-owned collection registry lifecycle and pre-MIR analysis. The compiler
driver holds at most one collection operation registry per compilation request
and one analysis snapshot per admitted HIR module. This spec pins the registry
lifecycle (no default authority, one registry shared by every module, snapshots
replaced on reconfiguration or rejected admission, a failed reconfiguration
never reusing the previous registry) and the shared HIR admission boundary (an
incomplete retained HIR map is refused instead of claimed as full analysis).
Readers are the owners of `src/compiler/80.driver/driver_collection_planner.spl`
and of the planner that consumes its snapshots.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/driver/collection_planner_session_spec.spl`.
Scenarios create a `CompilerDriver`, configure an empty-operations registry with
`collection_session_source`, retain hand-built HIR modules and call
`analyze_collections_before_mir` or `stage_collection_analysis`, then read the
registries, analyses and recorded errors back.
## Compatibility and limitations
The empty operations list exercises lifecycle without granting operation
authority, so these scenarios do not establish executable physical plans or
backend parity. Source loading is explicit configuration with bounded parser and
binder validation; no filesystem or environment discovery runs per function.
Nonempty operation analysis through compiled programs, physical lowering,
interpreter and native parity and measured resource limits remain open. An
analysis snapshot is advisory evidence, not authorization to rewrite.
## Verification guidance and troubleshooting
A failure in the lifecycle scenarios means the driver kept or invented a registry
or snapshot it should have cleared, or analyzed with a stale registry version. A
failure in the HIR scenario means admission succeeded over an incomplete module
map, or did not report `collection-analysis-incomplete-hir`.

## Scenarios

### driver collection planning session

#### does not invent a default registry or analysis authority

- Create a driver without configuring a registry, then admit the HIR phase
   - Expected: driver.collection_registry_configured is false
   - Expected: driver.analyze_collections_before_mir(true) is true
   - Expected: driver.collection_registries.len() equals `0)  # oracle: no registry was configured, so none was captured`
   - Expected: driver.collection_analyses.len() equals `0)  # oracle: admission without a registry publishes no analysis snapshots`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a driver without configuring a registry, then admit the HIR phase")
var driver = CompilerDriver.create(driver_core_compile_options_default())
expect(driver.collection_registry_configured).to_equal(false)
expect(driver.analyze_collections_before_mir(true)).to_equal(true)
expect(driver.collection_registries.len()).to_equal(0)  # oracle: no registry was configured, so none was captured
expect(driver.collection_analyses.len()).to_equal(0)  # oracle: admission without a registry publishes no analysis snapshots
```

</details>

#### captures each admitted HIR module using one configured registry

- Configure a valid empty registry, retain two HIR modules and run the pre-MIR analysis
   - Expected: driver.configure_collection_registry(collection_session_source("session-v1"), []).is_ok() is true
   - Expected: driver.analyze_collections_before_mir(true) is true
   - Expected: driver.collection_analyses.len() equals `2)  # oracle: two HIR modules, first and second, were retained`
   - Expected: driver.collection_analyses["first"].facts.registry_version equals `session-v1`
   - Expected: driver.collection_analyses["second"].facts.registry_structurally_valid is true
   - Expected: driver.collection_analyses["first"].plans.len() equals `0)  # oracle: the empty operations list grants no operation authority, so no ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-003
step("Configure a valid empty registry, retain two HIR modules and run the pre-MIR analysis")
var driver = CompilerDriver.create(driver_core_compile_options_default())
expect(driver.configure_collection_registry(collection_session_source("session-v1"), []).is_ok()).to_equal(true)
driver.ctx.hir_modules["first"] = collection_session_module("first")
driver.ctx.hir_modules["second"] = collection_session_module("second")
driver.ctx.hir_module_count_value = 2
expect(driver.analyze_collections_before_mir(true)).to_equal(true)
expect(driver.collection_analyses.len()).to_equal(2)  # oracle: two HIR modules, first and second, were retained
expect(driver.collection_analyses["first"].facts.registry_version).to_equal("session-v1")
expect(driver.collection_analyses["second"].facts.registry_structurally_valid).to_equal(true)
expect(driver.collection_analyses["first"].plans.len()).to_equal(0)  # oracle: the empty operations list grants no operation authority, so no plan is invented
```

</details>

#### replaces snapshots on configuration change and rejected HIR admission

- Analyze with registry version old, reconfigure to new, analyze again, then reject HIR admission
   - Expected: driver.configure_collection_registry(collection_session_source("old"), []).is_ok() is true
   - Expected: driver.analyze_collections_before_mir(true) is true
   - Expected: driver.configure_collection_registry(collection_session_source("new"), []).is_ok() is true
   - Expected: driver.collection_analyses.len() equals `0)  # oracle: reconfiguration immediately clears the earlier snapshots`
   - Expected: driver.analyze_collections_before_mir(true) is true
   - Expected: driver.collection_analyses["first"].facts.registry_version equals `new`
   - Expected: driver.analyze_collections_before_mir(false) is false
   - Expected: driver.collection_analyses.len() equals `0)  # oracle: rejected HIR admission clears the snapshots again`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Analyze with registry version old, reconfigure to new, analyze again, then reject HIR admission")
var driver = CompilerDriver.create(driver_core_compile_options_default())
expect(driver.configure_collection_registry(collection_session_source("old"), []).is_ok()).to_equal(true)
driver.ctx.hir_modules["first"] = collection_session_module("first")
expect(driver.analyze_collections_before_mir(true)).to_equal(true)
expect(driver.configure_collection_registry(collection_session_source("new"), []).is_ok()).to_equal(true)
expect(driver.collection_analyses.len()).to_equal(0)  # oracle: reconfiguration immediately clears the earlier snapshots
expect(driver.analyze_collections_before_mir(true)).to_equal(true)
expect(driver.collection_analyses["first"].facts.registry_version).to_equal("new")
expect(driver.analyze_collections_before_mir(false)).to_equal(false)
expect(driver.collection_analyses.len()).to_equal(0)  # oracle: rejected HIR admission clears the snapshots again
```

</details>

#### invalid reconfiguration cannot reuse the previously admitted registry

- Configure a valid registry, then supply an invalid schema as the new configuration
   - Expected: driver.configure_collection_registry(collection_session_source("valid"), []).is_ok() is true
   - Expected: driver.configure_collection_registry("schema_version: wrong\n", []).is_err() is true
   - Expected: driver.collection_registries.len() equals `0)  # oracle: the failed reconfiguration clears the previously admitted registry`
   - Expected: driver.collection_analyses.len() equals `0)  # oracle: and clears the analysis snapshots that depended on it`
   - Expected: driver.analyze_collections_before_mir(true) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Configure a valid registry, then supply an invalid schema as the new configuration")
var driver = CompilerDriver.create(driver_core_compile_options_default())
expect(driver.configure_collection_registry(collection_session_source("valid"), []).is_ok()).to_equal(true)
expect(driver.configure_collection_registry("schema_version: wrong\n", []).is_err()).to_equal(true)
expect(driver.collection_registries.len()).to_equal(0)  # oracle: the failed reconfiguration clears the previously admitted registry
expect(driver.collection_analyses.len()).to_equal(0)  # oracle: and clears the analysis snapshots that depended on it
expect(driver.collection_registry_error.len()).to_be_greater_than(0)
expect(driver.analyze_collections_before_mir(true)).to_equal(false)
```

</details>

#### collection analysis stage enforces failed configuration first

- Configure an invalid registry, then run the collection analysis stage
   - Expected: driver.configure_collection_registry("invalid", []).is_err() is true
   - Expected: driver.stage_collection_analysis("check").is_some() is true
   - Expected: driver.ctx.has_errors() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Configure an invalid registry, then run the collection analysis stage")
var driver = CompilerDriver.create(driver_core_compile_options_default())
expect(driver.configure_collection_registry("invalid", []).is_err()).to_equal(true)
expect(driver.stage_collection_analysis("check").is_some()).to_equal(true)
expect(driver.ctx.has_errors()).to_equal(true)
```

</details>

#### rejects an incomplete retained HIR map instead of claiming full analysis

- Retain one HIR module while the recorded module count is two, then run the pre-MIR analysis
   - Expected: driver.configure_collection_registry(collection_session_source("valid"), []).is_ok() is true
   - Expected: driver.analyze_collections_before_mir(true) is false
   - Expected: driver.collection_analyses.len() equals `0)  # oracle: an incomplete HIR map publishes no analysis snapshots`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-007
step("Retain one HIR module while the recorded module count is two, then run the pre-MIR analysis")
var driver = CompilerDriver.create(driver_core_compile_options_default())
expect(driver.configure_collection_registry(collection_session_source("valid"), []).is_ok()).to_equal(true)
driver.ctx.hir_modules["first"] = collection_session_module("first")
driver.ctx.hir_module_count_value = 2
expect(driver.analyze_collections_before_mir(true)).to_equal(false)
expect(driver.collection_analyses.len()).to_equal(0)  # oracle: an incomplete HIR map publishes no analysis snapshots
expect(driver.ctx.errors[0]).to_contain("collection-analysis-incomplete-hir")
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

- `REQ-003`
- `REQ-007`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `5c8710f1acfb68c213f08b8d440f1f3337ac06fda080e2310052cc7c1040da59`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `5c8710f1acfb68c213f08b8d440f1f3337ac06fda080e2310052cc7c1040da59`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `5c8710f1acfb68c213f08b8d440f1f3337ac06fda080e2310052cc7c1040da59`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/driver/collection_planner_session_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/collection_planner_session_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/collection_planner_session_spec.spl:61:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not invent a default registry or analysis authority' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/collection_planner_session_spec.spl:69:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'captures each admitted HIR module using one configured registry' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/collection_planner_session_spec.spl:83:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'replaces snapshots on configuration change and rejected HIR admission' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/collection_planner_session_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
