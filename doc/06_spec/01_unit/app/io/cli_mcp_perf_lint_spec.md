# cli_mcp_perf_lint_spec

> `lint --mcp-perf` Driver Specification

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# cli_mcp_perf_lint_spec

`lint --mcp-perf` Driver Specification

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/io/cli_mcp_perf_lint_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

`lint --mcp-perf` Driver Specification

`simple lint --mcp-perf` and `simple build lint --mcp-perf` both call this
driver; it used to print "unavailable" (or look for a Python script that is
not in the tree). It now:

1. resolves the scan set: each target directory contributes its `.spl`
   files, a target file is read as given (so a wrapper script can be named
   explicitly), a missing target contributes nothing, and no targets at all
   means `mcp_perf_default_targets()`;
2. reads every file and runs MCP001-MCP004 over the MCP-scoped ones;
3. prints one line per warning and a summary line, and returns exit code 1
   when any warning was found, 0 otherwise;
   `cli_run_mcp_perf_lint_warnings` returns the warning count instead, which
   `simple lint` adds to its receipt so the summary and the exit code agree.

The scenarios build a throwaway tree under `build/tmp/` whose MCP part sits
under an `mcp/` directory, the same way real MCP code is recognised.

Run: `bin/simple test test/01_unit/app/io/cli_mcp_perf_lint_spec.spl`.

## Scenarios

### lint --mcp-perf driver

#### expands a directory to its .spl files and keeps a named file as given

- a directory target
   - Expected: from_dir.len() equals `2`
- a wrapper script named directly, plus a target that does not exist
   - Expected: named equals `[root + "/demo_mcp_server"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val root = make_fixture()
step("a directory target")
val from_dir = cli_mcp_perf_collect_files([root + "/mcp"])
expect(from_dir.len()).to_equal(2)
step("a wrapper script named directly, plus a target that does not exist")
val named = cli_mcp_perf_collect_files([root + "/demo_mcp_server", root + "/missing.spl"])
expect(named).to_equal([root + "/demo_mcp_server"])
dir_remove_all(root)
```

</details>

#### falls back to the default MCP scan set when given no targets

- the repository's own MCP sources are found from the default set
   - Expected: files.len() > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("the repository's own MCP sources are found from the default set")
val files = cli_mcp_perf_collect_files([])
expect(files.len() > 0).to_equal(true)
```

</details>

#### reports only MCP-scoped findings but counts every file read

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val root = make_fixture()
val report = cli_mcp_perf_scan([root])
# oracle: three .spl files are read; the two under mcp/ are in scope; only dirty.spl fires
expect(report.scanned.len()).to_equal(3)
expect(report.in_scope.len()).to_equal(2)
expect(report.warnings.len()).to_equal(1)
expect(report.warnings[0].code).to_equal("MCP003")
dir_remove_all(root)
```

</details>

#### flags a named production wrapper that runs source

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val root = make_fixture()
val report = cli_mcp_perf_scan([root + "/demo_mcp_server"])
expect(report.warnings.len()).to_equal(1)
expect(report.warnings[0].code).to_equal("MCP001")
dir_remove_all(root)
```

</details>

#### exits 1 when a warning is found and 0 when the scan is clean

- a scan that finds no files at all is clean, not an error
   - Expected: cli_run_mcp_perf_lint([root + "/missing"]) equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val root = make_fixture()
expect(cli_run_mcp_perf_lint([root + "/mcp/dirty.spl"])).to_equal(1)
expect(cli_run_mcp_perf_lint([root + "/mcp/clean.spl"])).to_equal(0)
step("a scan that finds no files at all is clean, not an error")
expect(cli_run_mcp_perf_lint([root + "/missing"])).to_equal(0)
dir_remove_all(root)
```

</details>

#### returns the warning count that `simple lint` folds into its run receipt

- one MCP003 warning in dirty.spl, none in clean.spl
   - Expected: cli_run_mcp_perf_lint_warnings([root + "/mcp/dirty.spl"]) equals `1u32`
   - Expected: cli_run_mcp_perf_lint_warnings([root + "/mcp"]) equals `1u32`
   - Expected: cli_run_mcp_perf_lint_warnings([root + "/mcp/clean.spl"]) equals `0u32`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val root = make_fixture()
step("one MCP003 warning in dirty.spl, none in clean.spl")
expect(cli_run_mcp_perf_lint_warnings([root + "/mcp/dirty.spl"])).to_equal(1u32)
expect(cli_run_mcp_perf_lint_warnings([root + "/mcp"])).to_equal(1u32)
expect(cli_run_mcp_perf_lint_warnings([root + "/mcp/clean.spl"])).to_equal(0u32)
dir_remove_all(root)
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

- `REQ-SSPEC-LIB`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `83115a8f6c07f592cd70eb693c117e800555ed6bc0d313dbfc4c5a97a8b4b04e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `83115a8f6c07f592cd70eb693c117e800555ed6bc0d313dbfc4c5a97a8b4b04e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `83115a8f6c07f592cd70eb693c117e800555ed6bc0d313dbfc4c5a97a8b4b04e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **83/100**; effective score: **83/100**; blockers: **0**.

SSpec documentization score: 83/100
source: 01_unit/app/io/cli_mcp_perf_lint_spec.spl
mirror: doc/06_spec/01_unit/app/io/cli_mcp_perf_lint_spec.md (current)
findings: 8 blockers: 0
  narrative=100 structure=80 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/io/cli_mcp_perf_lint_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 8 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/io/cli_mcp_perf_lint_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'expands a directory to its .spl files and keeps a named file as given' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/io/cli_mcp_perf_lint_spec.spl:65:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'falls back to the default MCP scan set when given no targets' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/io/cli_mcp_perf_lint_spec.spl:75:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'reports only MCP-scoped findings but counts every file read' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/io/cli_mcp_perf_lint_spec.spl:86:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'flags a named production wrapper that runs source' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/io/cli_mcp_perf_lint_spec.spl:94:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'exits 1 when a warning is found and 0 when the scan is clean' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/io/cli_mcp_perf_lint_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/app/io/cli_mcp_perf_lint_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
