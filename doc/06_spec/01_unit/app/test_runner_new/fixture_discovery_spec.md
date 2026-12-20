# fixture_discovery_spec

> The discovery boundary recognizes complete directory segments and preserves explicit fixture requests without reading the filesystem.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# fixture_discovery_spec

The discovery boundary recognizes complete directory segments and preserves explicit fixture requests without reading the filesystem.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | REQ-TESTRUNNER-DISCOVERY-COVERAGE. |
| Plan | N/A; localized correction under the existing discovery contract. |
| Design | one shared pure predicate used by both discovery implementations. |
| Research | baseline cold and cached integration scopes selected four files |
| Source | `test/01_unit/app/test_runner_new/fixture_discovery_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The discovery boundary recognizes complete directory segments and preserves
explicit fixture requests without reading the filesystem.

## Purpose and audience

Purpose: prevent deliberately failing fixture controls from becoming unrelated
whole-suite failures. Audience: maintainers of cached and filesystem discovery.
Scope: pure classification of normalized fixture-directory paths.

## Preconditions

The runner must resolve the repository's selected standard-library family.
These reference cases need no filesystem state or external services.

## Operator workflow

Run `simple test test/01_unit/app/test_runner_new/fixture_discovery_spec.spl`.
Require nine executed examples and zero failed examples. Each folded case is
an independent boundary example rather than an end-user workflow.

## Examples

An ancestor request for `test/` excludes `test/fixtures/control_spec.spl`.
Selecting `test/fixtures` preserves that same negative control. Similar names
such as `fixtures-shadow` remain ordinary suite directories.

## Requirements and maintenance scope

**Requirements:** REQ-TESTRUNNER-DISCOVERY-COVERAGE.
**Plan:** N/A; localized correction under the existing discovery contract.
**Design:** one shared pure predicate used by both discovery implementations.
**Research:** baseline cold and cached integration scopes selected four files
where only the two ordinary suite files were runnable suite members.

## Evidence and limitations

Retained P1 diagnostic evidence reports nine real passing examples. The seed
does not emit MC/DC probes; this result does not claim native qualification.
The integration companion exercises real trees and populated manifests.

## Verification and troubleshooting

If a case fails, inspect its candidate path and requested directory before
changing selection rules. Do not change deliberately failing fixture assertions
or mark those controls in-development. Whole-suite evidence remains separate.

## Generation history

Generate the mirrored manual through canonical SPipe, then documentize it to
retain the exact executable-source hash and traceability record.

## Scenarios

### Fixture directory scope

<details>
<summary>Advanced: excludes a fixture from an ancestor directory run</summary>

#### excludes a fixture from an ancestor directory run

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("test/fixtures/control_spec.spl", "test/")).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: keeps an ordinary suite spec</summary>

#### keeps an ordinary suite spec

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("test/01_unit/owner_spec.spl", "test/")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: keeps a fixture when its directory is explicitly selected</summary>

#### keeps a fixture when its directory is explicitly selected

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("test/fixtures/control_spec.spl", "test/fixtures")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: keeps a fixture below an explicitly selected fixture subtree</summary>

#### keeps a fixture below an explicitly selected fixture subtree

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("test/fixtures/group/control_spec.spl", "test/fixtures/group/")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: excludes nested fixture directories from their suite ancestor</summary>

#### excludes nested fixture directories from their suite ancestor

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("test/01_unit/fixtures/control_spec.spl", "test/01_unit")).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: recognizes Windows paths and trailing directory separators</summary>

#### recognizes Windows paths and trailing directory separators

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("C:\\repo\\test\\fixtures\\control_spec.spl", "C:\\repo\\test\\")).to_equal(true)
expect(fixture_is_excluded("C:\\repo\\test\\fixtures\\control_spec.spl", "C:\\repo\\test\\fixtures\\")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: does not classify similar directory names as fixtures</summary>

#### does not classify similar directory names as fixtures

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
for directory in ["fixtures-shadow", "myfixtures", "discovery_fixtures"]:
    expect(fixture_is_excluded("test/{directory}/owner_spec.spl", "test/")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: normalizes current directory segments without widening the fixture exception</summary>

#### normalizes current directory segments without widening the fixture exception

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("./test//fixtures/control_spec.spl", "./test/./")).to_equal(true)
expect(fixture_is_excluded("test/fixtures/control_spec.spl", "./test//fixtures/./")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: does not treat an ancestor reached by parent traversal as an explicit fixture directory</summary>

#### does not treat an ancestor reached by parent traversal as an explicit fixture directory

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
expect(fixture_is_excluded("test/fixtures/control_spec.spl", "test/fixtures/..")).to_equal(true)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `REQ-TESTRUNNER-DISCOVERY-COVERAGE.`
- **Plan:** `N/A; localized correction under the existing discovery contract.`
- **Design:** `one shared pure predicate used by both discovery implementations.`
- **Research:** `baseline cold and cached integration scopes selected four files`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-TESTRUNNER-DISCOVERY-COVERAGE.`
- `REQ-TESTRUNNER-DISCOVERY-COVERAGE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `c691afe329c263b75b27efe10b8e9fb93fb56ab71deb1db17f522fdddc6f6ce1`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `c691afe329c263b75b27efe10b8e9fb93fb56ab71deb1db17f522fdddc6f6ce1`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `c691afe329c263b75b27efe10b8e9fb93fb56ab71deb1db17f522fdddc6f6ce1`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/app/test_runner_new/fixture_discovery_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/fixture_discovery_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=60 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/fixture_discovery_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/test_runner_new/fixture_discovery_spec.spl:65:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'excludes a fixture from an ancestor directory run' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/fixture_discovery_spec.spl:69:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'keeps an ordinary suite spec' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/fixture_discovery_spec.spl:73:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'keeps a fixture when its directory is explicitly selected' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/fixture_discovery_spec.spl:77:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'keeps a fixture below an explicitly selected fixture subtree' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
<!-- sspec-maintain:scorecard:end -->
