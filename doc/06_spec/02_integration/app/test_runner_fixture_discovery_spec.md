# test_runner_fixture_discovery_spec

> Directory test runs select runnable suite specs. Negative controls below a `fixtures` directory remain available to the harness that explicitly selects that directory or file. Cold walks and cached manifests use the same boundary.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# test_runner_fixture_discovery_spec

Directory test runs select runnable suite specs. Negative controls below a `fixtures` directory remain available to the harness that explicitly selects that directory or file. Cold walks and cached manifests use the same boundary.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | REQ-TESTRUNNER-DISCOVERY-COVERAGE. |
| Plan | N/A; localized repair to the existing discovery boundary. |
| Design | shared pure fixture scope, applied to cold and cached owners. |
| Research | before repair both scenarios returned four paths instead of the |
| Source | `test/02_integration/app/test_runner_fixture_discovery_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Directory test runs select runnable suite specs. Negative controls below a
`fixtures` directory remain available to the harness that explicitly selects
that directory or file. Cold walks and cached manifests use the same boundary.

## Purpose and audience

Purpose: preserve the boundary between runnable suite files and deliberately
failing fixture inputs. Audience: maintainers of both discovery implementations.
Scope: real filesystem walks, populated manifests, explicit fixture requests,
and similarly named ordinary directories.

## Preconditions

The process needs a writable `.simple` directory and the repository's selected
standard-library family. The controlled tree contains two ordinary suite specs
and two negative controls; the controls are discovered but never executed here.

## Operator workflow

Run `simple test test/02_integration/app/test_runner_fixture_discovery_spec.spl`.
Require two executed scenarios and zero failures. Both implementations must
return exactly the ordinary suite files for ancestor scans and retain controls
for explicit directory, nested-directory, and file requests.

## Examples

The `fixtures` tree contains a deliberately false arithmetic expectation.
The `fixtures-shadow` tree contains an ordinary positive spec. A suite scan
must retain the latter without attempting the former as a suite test.

## Requirements and maintenance scope

**Requirements:** REQ-TESTRUNNER-DISCOVERY-COVERAGE.
**Plan:** N/A; localized repair to the existing discovery boundary.
**Design:** shared pure fixture scope, applied to cold and cached owners.
**Research:** before repair both scenarios returned four paths instead of the
two independently runnable suite files.

## Evidence and limitations

The complete observations are the returned path arrays, asserted against the
known controlled tree before cleanup. The retained diagnostic runner report
records two fixture exclusions for each ancestor scan and two passing scenarios.
No process or GUI capture is needed to interpret these filesystem observations.
P1 execution does not prove native or MC/DC qualification.

## Verification and troubleshooting

Check cold and cached selections separately when diagnosing a failure. Keep
the negative controls intact and examine fixture scope before changing a cache.
Temporary trees and manifests are removed before assertions report failures.

## Generation history

Canonical SPipe generates the scenario manual; documentization records the
exact source hash. Requirement comments bind both scenarios to the contract.

## Scenarios

### Fixture discovery boundaries

#### excludes implicit controls on a cold walk and keeps explicit targets

- Create suite specs beside deliberately failing fixture controls
- Discover the ancestor and explicitly selected fixture scopes
- Verify ordinary suite files and explicit negative controls remain selectable
   - Expected: ready is true
   - Expected: suite.len() equals `2)  # oracle: setup writes two ordinary specs beside two fixture controls`
   - Expected: suite contains `root + "/01_unit/owner_spec.spl"`
   - Expected: suite contains `root + "/fixtures-shadow/ordinary_spec.spl"`
   - Expected: app_suite equals `suite`
   - Expected: explicit_dir equals `[root + "/fixtures/control_spec.spl"]`
   - Expected: app_explicit_dir equals `explicit_dir`
   - Expected: explicit_file equals `explicit_dir`
   - Expected: app_explicit_file equals `explicit_file`
   - Expected: nested equals `[root + "/01_unit/fixtures/nested_spec.spl"]`
   - Expected: app_nested equals `nested`
   - Expected: removed is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Create suite specs beside deliberately failing fixture controls")
val root = ".simple/fixture-discovery-cold-{getpid()}"
val manifest = root + ".idx"
val ready = fixture_tree_create(root)
val options = parse_test_args([])
step("Discover the ancestor and explicitly selected fixture scopes")
val suite = discover_test_files_fast_with_manifest_path(root, options, false, manifest)
val app_suite = app_discover_test_files_fast_with_manifest_path(root, options, false, manifest)
val explicit_dir = discover_test_files_fast_with_manifest_path(root + "/fixtures", options, false, manifest)
val app_explicit_dir = app_discover_test_files_fast_with_manifest_path(root + "/fixtures", options, false, manifest)
val explicit_file = discover_test_files_fast_with_manifest_path(root + "/fixtures/control_spec.spl", options, false, manifest)
val app_explicit_file = app_discover_test_files_fast_with_manifest_path(root + "/fixtures/control_spec.spl", options, false, manifest)
val nested = discover_test_files_fast_with_manifest_path(root + "/01_unit/fixtures", options, false, manifest)
val app_nested = app_discover_test_files_fast_with_manifest_path(root + "/01_unit/fixtures", options, false, manifest)
val removed = remove_dir_all(root)
step("Verify ordinary suite files and explicit negative controls remain selectable")
expect(ready).to_equal(true)
expect(suite.len()).to_equal(2)  # oracle: setup writes two ordinary specs beside two fixture controls
expect(suite.contains(root + "/01_unit/owner_spec.spl")).to_equal(true)
expect(suite.contains(root + "/fixtures-shadow/ordinary_spec.spl")).to_equal(true)
expect(app_suite).to_equal(suite)
expect(explicit_dir).to_equal([root + "/fixtures/control_spec.spl"])
expect(app_explicit_dir).to_equal(explicit_dir)
expect(explicit_file).to_equal(explicit_dir)
expect(app_explicit_file).to_equal(explicit_file)
expect(nested).to_equal([root + "/01_unit/fixtures/nested_spec.spl"])
expect(app_nested).to_equal(nested)
expect(removed).to_equal(true)
```

</details>

#### applies the same scope to a populated cached manifest

- Create the same suite tree and a fresh manifest containing all controls
- Read ancestor and explicit fixture scopes through both cached discovery owners
- Verify cached selection excludes implicit controls without losing explicit fixtures
   - Expected: ready is true
   - Expected: suite.len() equals `2)  # oracle: the four-entry manifest has two runnable suite members`
   - Expected: suite contains `root + "/01_unit/owner_spec.spl"`
   - Expected: suite contains `root + "/fixtures-shadow/ordinary_spec.spl"`
   - Expected: app_suite equals `suite`
   - Expected: explicit_dir equals `[root + "/fixtures/control_spec.spl"]`
   - Expected: app_explicit_dir equals `explicit_dir`
   - Expected: nested equals `[root + "/01_unit/fixtures/nested_spec.spl"]`
   - Expected: app_nested equals `nested`
   - Expected: removed_manifest and removed_tree is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
step("Create the same suite tree and a fresh manifest containing all controls")
val root = ".simple/fixture-discovery-cached-{getpid()}"
val manifest = root + ".idx"
val ready = fixture_tree_create(root) and file_write(manifest, fixture_tree_manifest(root))
val options = parse_test_args([])
step("Read ancestor and explicit fixture scopes through both cached discovery owners")
val suite = discover_test_files_fast_with_manifest_path(root, options, true, manifest)
val app_suite = app_discover_test_files_fast_with_manifest_path(root, options, true, manifest)
val explicit_dir = discover_test_files_fast_with_manifest_path(root + "/fixtures/", options, true, manifest)
val app_explicit_dir = app_discover_test_files_fast_with_manifest_path(root + "/fixtures/", options, true, manifest)
val nested = discover_test_files_fast_with_manifest_path(root + "/01_unit/fixtures", options, true, manifest)
val app_nested = app_discover_test_files_fast_with_manifest_path(root + "/01_unit/fixtures", options, true, manifest)
val removed_manifest = file_delete(manifest)
val removed_tree = remove_dir_all(root)
step("Verify cached selection excludes implicit controls without losing explicit fixtures")
expect(ready).to_equal(true)
expect(suite.len()).to_equal(2)  # oracle: the four-entry manifest has two runnable suite members
expect(suite.contains(root + "/01_unit/owner_spec.spl")).to_equal(true)
expect(suite.contains(root + "/fixtures-shadow/ordinary_spec.spl")).to_equal(true)
expect(app_suite).to_equal(suite)
expect(explicit_dir).to_equal([root + "/fixtures/control_spec.spl"])
expect(app_explicit_dir).to_equal(explicit_dir)
expect(nested).to_equal([root + "/01_unit/fixtures/nested_spec.spl"])
expect(app_nested).to_equal(nested)
expect(removed_manifest and removed_tree).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `REQ-TESTRUNNER-DISCOVERY-COVERAGE.`
- **Plan:** `N/A; localized repair to the existing discovery boundary.`
- **Design:** `shared pure fixture scope, applied to cold and cached owners.`
- **Research:** `before repair both scenarios returned four paths instead of the`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-TESTRUNNER-DISCOVERY-COVERAGE.`
- `REQ-TESTRUNNER-DISCOVERY-COVERAGE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `433367adda95ad362a9ac32df39467834415782ee678386df3838c4d01aa8a0b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `433367adda95ad362a9ac32df39467834415782ee678386df3838c4d01aa8a0b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `433367adda95ad362a9ac32df39467834415782ee678386df3838c4d01aa8a0b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **96/100**; effective score: **96/100**; blockers: **0**.

SSpec documentization score: 96/100
source: 02_integration/app/test_runner_fixture_discovery_spec.spl
mirror: doc/06_spec/02_integration/app/test_runner_fixture_discovery_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=80 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/app/test_runner_fixture_discovery_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/app/test_runner_fixture_discovery_spec.spl:93:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'excludes implicit controls on a cold walk and keeps explicit targets' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/app/test_runner_fixture_discovery_spec.spl:124:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'applies the same scope to a populated cached manifest' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
