# Host-native Markdown discovery paths

> Configured Markdown exclusions must match native Windows directory entries. The canonical runner must retain ordinary guide files and apply custom basename patterns while leaving the existing ignore configuration unchanged.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Host-native Markdown discovery paths

Configured Markdown exclusions must match native Windows directory entries. The canonical runner must retain ordinary guide files and apply custom basename patterns while leaving the existing ignore configuration unchanged.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/08_tracking/bug/sdoctest_windows_ignore_separator_normalization_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Configured Markdown exclusions must match native Windows directory entries.
The canonical runner must retain ordinary guide files and apply custom basename
patterns while leaving the existing ignore configuration unchanged.

## Purpose and audience

Test-runner maintainers can verify host-aware path and pattern normalization
at both glob entrypoints and the real configured-directory discovery boundary.

## Scope and requirements

The existing discovery contract REQ-TESTRUNNER-DISCOVERY-COVERAGE
applies to this regression. It does not add ignore patterns or classify
excluded research files as development failures.

## Preconditions and operator workflow

Run from the repository root with the selected compiler and its source library.
The repository sdoctest configuration and a writable temporary directory are
required. Run `test test/01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl --no-db --no-session-daemon --mode=interpreter`.

## Examples and expected outcome and evidence

Slash paths match the configured research glob. Windows-native path or pattern
spellings match on Windows; off Windows a literal backslash remains a filename
character. Unrelated guides and similarly prefixed research sibling folders
remain nonignored. One actual temporary tree is discovered once using the
repository's ignore patterns and a custom basename pattern, retaining exactly
the eligible guide.

## Compatibility and limitations

The existing cached host-path facade owns conversion; this spec does not spoof
the host platform or execute Markdown fences. Its scope is file selection,
not a claim that every selected document or every supported host passes.

## Troubleshooting and generation history

A selected research file or a missing eligible guide is a selection regression.
A missing configuration or unwritable temporary directory is a harness error.
Authored for sdoctest_windows_ignore_separator_normalization_2026_11_30 on 2026-11-30.

## Scenarios

### Markdown glob host path identity

<details>
<summary>Advanced: matches slash research paths in both entrypoints</summary>

#### matches slash research paths in both entrypoints

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
check_both_matchers("doc/01_research/topic/guide.md", "doc/01_research/**", true)
```

</details>


</details>

<details>
<summary>Advanced: matches native Windows paths without rewriting POSIX filename bytes</summary>

#### matches native Windows paths without rewriting POSIX filename bytes

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
check_both_matchers(r"doc\01_research\topic\guide.md", "doc/01_research/**", host_is_windows_host())
```

</details>


</details>

<details>
<summary>Advanced: matches native Windows patterns on the same host boundary</summary>

#### matches native Windows patterns on the same host boundary

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
check_both_matchers("doc/01_research/topic/guide.md", r"doc\01_research\**", host_is_windows_host())
```

</details>


</details>

<details>
<summary>Advanced: retains nonignored guides and distinct research sibling segments</summary>

#### retains nonignored guides and distinct research sibling segments

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
check_both_matchers("doc/07_guide/guide.md", "doc/01_research/**", false)
check_both_matchers(r"doc\07_guide\guide.md", "doc/01_research/**", false)
check_both_matchers("doc/01_research_extra/guide.md", "doc/01_research/**", false)
check_both_matchers("guide-1.md", "guide-?.md", true)
check_both_matchers("guide-long.md", "guide-?.md", false)
```

</details>


</details>

### Configured Markdown directory selection

<details>
<summary>Advanced: discovers one real tree once with configured exclusions and basename filtering</summary>

#### discovers one real tree once with configured exclusions and basename filtering

<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TESTRUNNER-DISCOVERY-COVERAGE
var config = load_sdoctest_config("config/sdoctest.sdn")
expect(config.ignore.paths).to_contain("doc/01_research/**")
expect(config.ignore.paths).to_contain("doc/05_design/**")
val configured_temp = env_get("TEMP")
val temp_parent = if configured_temp == "": "/tmp" else: configured_temp
val root = host_path_canonical(secure_temp_dir(temp_parent, "sdoctest-ignore-path-").unwrap())
val docs = root + "/doc"
expect(dir_create_all(docs + "/01_research")).to_equal(true)
expect(dir_create_all(docs + "/05_design")).to_equal(true)
val body = "```simple\nval actual = 40 + 1\nexpect(actual).to_equal(41)\n```\n"
expect(file_write(docs + "/01_research/guide-r.md", body)).to_equal(true)
expect(file_write(docs + "/05_design/guide-d.md", body)).to_equal(true)
expect(file_write(docs + "/guide-1.md", body)).to_equal(true)
expect(file_write(docs + "/guide-long.md", body)).to_equal(true)
expect(file_write(docs + "/guide-2.txt", body)).to_equal(true)
var scoped_ignores: [text] = []
for pattern in config.ignore.paths:
    scoped_ignores.push(root + "/" + pattern)
config.sources = [SdoctestSource(path: docs, is_dir: true, pattern: "guide-?.md", init: "", env: "")]
config.ignore = SdoctestIgnore(paths: scoped_ignores, tags: config.ignore.tags)
val selected = discover_sdoctest_files(config, "")
expect(selected).to_equal([docs + "/guide-1.md"])
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/08_tracking/bug/sdoctest_windows_ignore_separator_normalization_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-TESTRUNNER-DISCOVERY-COVERAGE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `2db37e2c1438e9758f5bfb25a6b99e657250700e163a8f6e11ad6cd033f59f6a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2db37e2c1438e9758f5bfb25a6b99e657250700e163a8f6e11ad6cd033f59f6a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2db37e2c1438e9758f5bfb25a6b99e657250700e163a8f6e11ad6cd033f59f6a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl
mirror: doc/06_spec/01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=60 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl:71:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'matches slash research paths in both entrypoints' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl:75:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'matches native Windows paths without rewriting POSIX filename bytes' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl:79:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'matches native Windows patterns on the same host boundary' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/test_runner_new/sdoctest_windows_ignore_paths_spec.spl:83:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'retains nonignored guides and distinct research sibling segments' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
<!-- sspec-maintain:scorecard:end -->
