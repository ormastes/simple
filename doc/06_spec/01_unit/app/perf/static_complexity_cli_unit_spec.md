# static_complexity_cli_unit_spec

> Unit specification of the argument handling and exit codes of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# static_complexity_cli_unit_spec

Unit specification of the argument handling and exit codes of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/perf/static_complexity_cli_unit_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Unit specification of the argument handling and exit codes of
`simple perf compare --baseline <file> --current <file> [--format sdn|json|text]`
(`src/app/perf/static_complexity_cli.spl`), for CI owners who gate merges on its
exit status: 0 for a clean comparison, 1 for a source regression, 2 for any
usage or input error. Every refusal must say which argument or file was wrong.

## Operator workflow
Run `<seed> test test/01_unit/app/perf/static_complexity_cli_unit_spec.spl`.
Scenarios write small snapshot files under `build/` and remove them afterwards.

## Compatibility and limitations
Complements `perf_static_compare_cli_spec.spl`, which covers the route into
`run_perf_cli` and the successful formats; this file pins the argument grammar
and each refusal. Snapshot parsing itself is specified in
`complexity_baseline_diff_unit_spec.spl`.

## Verification guidance and troubleshooting
A usage scenario failing means an argument form (`--flag value` or
`--flag=value`) was misread. An input scenario failing means a missing or
malformed snapshot no longer produces exit code 2 with the path in the message.

## Scenarios

### static compare argument detection

#### recognises static compare arguments and leaves database compare alone

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Offer each flag in separate and joined form, with and without database flags
   - Expected: is_static_complexity_compare_args(["--current", "c.sdn"]) is true
   - Expected: is_static_complexity_compare_args(["--current=c.sdn"]) is true
   - Expected: is_static_complexity_compare_args(["--baseline", "b.sdn"]) is true
   - Expected: is_static_complexity_compare_args(["--baseline=b.sdn"]) is true
   - Expected: is_static_complexity_compare_args(["--baseline", "b", "--run", "r"]) is false
   - Expected: is_static_complexity_compare_args(["--baseline", "b", "--run=r"]) is false
   - Expected: is_static_complexity_compare_args(["--baseline", "b", "--db", "x.db"]) is false
   - Expected: is_static_complexity_compare_args(["--baseline", "b", "--db=x.db"]) is false
   - Expected: is_static_complexity_compare_args(["--baseline", "b", "--current", "c", "--run", "r"]) is true
   - Expected: is_static_complexity_compare_args(["subject", "cohort"]) is false
   - Expected: is_static_complexity_compare_args([]) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Offer each flag in separate and joined form, with and without database flags")
expect(is_static_complexity_compare_args(["--current", "c.sdn"])).to_equal(true)
expect(is_static_complexity_compare_args(["--current=c.sdn"])).to_equal(true)
expect(is_static_complexity_compare_args(["--baseline", "b.sdn"])).to_equal(true)
expect(is_static_complexity_compare_args(["--baseline=b.sdn"])).to_equal(true)
expect(is_static_complexity_compare_args(["--baseline", "b", "--run", "r"])).to_equal(false)  # oracle: --run selects the database comparison
expect(is_static_complexity_compare_args(["--baseline", "b", "--run=r"])).to_equal(false)
expect(is_static_complexity_compare_args(["--baseline", "b", "--db", "x.db"])).to_equal(false)  # oracle: --db selects the database comparison
expect(is_static_complexity_compare_args(["--baseline", "b", "--db=x.db"])).to_equal(false)
expect(is_static_complexity_compare_args(["--baseline", "b", "--current", "c", "--run", "r"])).to_equal(true)  # oracle: --current always wins
expect(is_static_complexity_compare_args(["subject", "cohort"])).to_equal(false)
expect(is_static_complexity_compare_args([])).to_equal(false)
```

</details>

### static compare argument parsing

#### refuses a flag that is missing its value, an unknown flag and missing paths

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- End the command line right after each value-taking flag
   - Expected: no_baseline.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: no_current.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: no_format.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
- Pass an unknown flag, no paths, one path, and an unsupported format
   - Expected: unknown.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: none.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: execute_static_complexity_compare(["--baseline=b.sdn"]).0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: execute_static_complexity_compare(["--current=c.sdn"]).0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: bad_format.0 equals `2)  # oracle: exit code 2 is the usage or input error code`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("End the command line right after each value-taking flag")
val no_baseline = execute_static_complexity_compare(["--baseline"])
expect(no_baseline.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(no_baseline.1).to_contain("--baseline requires a file path")
val no_current = execute_static_complexity_compare(["--current"])
expect(no_current.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(no_current.1).to_contain("--current requires a file path")
val no_format = execute_static_complexity_compare(["--format"])
expect(no_format.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(no_format.1).to_contain("--format requires one of sdn|json|text")
expect(no_format.1).to_contain("Usage: simple perf compare")  # oracle: every usage error repeats the usage line
step("Pass an unknown flag, no paths, one path, and an unsupported format")
val unknown = execute_static_complexity_compare(["--bogus"])
expect(unknown.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(unknown.1).to_contain("unrecognized static compare option '--bogus'")
val none = execute_static_complexity_compare([])
expect(none.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(none.1).to_contain("both --baseline and --current file paths are required")
expect(execute_static_complexity_compare(["--baseline=b.sdn"]).0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(execute_static_complexity_compare(["--current=c.sdn"]).0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
val bad_format = execute_static_complexity_compare(["--baseline", "b", "--current", "c", "--format", "xml"])
expect(bad_format.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(bad_format.1).to_contain("unsupported --format 'xml'")
```

</details>

#### refuses snapshot files that are missing or malformed and names the path

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compare with a missing baseline, a missing current, and a malformed file on each side
   - Expected: file_write(good, sc_snapshot(sc_entry("sem-1", 1))) is true
   - Expected: file_write(bad, "not a snapshot: [") is true
   - Expected: missing_base.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: missing_current.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: bad_base.0 equals `2)  # oracle: exit code 2 is the usage or input error code`
   - Expected: bad_current.0 equals `2)  # oracle: exit code 2 is the usage or input error code`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Compare with a missing baseline, a missing current, and a malformed file on each side")
val good = "build/static_cli_unit_good.sdn"
val bad = "build/static_cli_unit_bad.sdn"
sc_cleanup([good, bad])
expect(file_write(good, sc_snapshot(sc_entry("sem-1", 1)))).to_equal(true)
expect(file_write(bad, "not a snapshot: [")).to_equal(true)
val missing_base = execute_static_complexity_compare(["--baseline", "build/static_cli_unit_absent.sdn", "--current", good])
expect(missing_base.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(missing_base.1).to_contain("baseline snapshot file not found: build/static_cli_unit_absent.sdn")
val missing_current = execute_static_complexity_compare(["--baseline", good, "--current", "build/static_cli_unit_absent.sdn"])
expect(missing_current.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(missing_current.1).to_contain("current snapshot file not found")
val bad_base = execute_static_complexity_compare(["--baseline", bad, "--current", good])
expect(bad_base.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(bad_base.1).to_contain("invalid baseline snapshot (build/static_cli_unit_bad.sdn)")
val bad_current = execute_static_complexity_compare(["--baseline", good, "--current", bad])
expect(bad_current.0).to_equal(2)  # oracle: exit code 2 is the usage or input error code
expect(bad_current.1).to_contain("invalid current snapshot (build/static_cli_unit_bad.sdn)")
sc_cleanup([good, bad])
```

</details>

### static compare results

#### accepts joined flag forms and trims values, choosing the format and exit code

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compare an unchanged pair and a regressed pair using --flag=value forms
   - Expected: file_write(base, sc_snapshot(sc_entry("sem-1", 1))) is true
   - Expected: file_write(same, sc_snapshot(sc_entry("sem-1", 1))) is true
   - Expected: file_write(worse, sc_snapshot(sc_entry("sem-2", 2))) is true
   - Expected: clean.0 equals `0)  # oracle: nothing regressed`
   - Expected: regressed.0 equals `1)  # oracle: one source regression is exit code 1`
- Default to SDN when no format is given
   - Expected: default_format.0 equals `0)  # oracle: exit code 0 means no regression`
- Run the printing entry point and read its exit code
   - Expected: run_static_complexity_compare_cli(["--baseline", base, "--current", worse]) equals `1)  # oracle: exit code 1 means a source regression`
   - Expected: run_static_complexity_compare_cli(["--baseline", base, "--current", same]) equals `0)  # oracle: exit code 0 means no regression`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Compare an unchanged pair and a regressed pair using --flag=value forms")
val base = "build/static_cli_unit_base.sdn"
val same = "build/static_cli_unit_same.sdn"
val worse = "build/static_cli_unit_worse.sdn"
sc_cleanup([base, same, worse])
expect(file_write(base, sc_snapshot(sc_entry("sem-1", 1)))).to_equal(true)
expect(file_write(same, sc_snapshot(sc_entry("sem-1", 1)))).to_equal(true)
expect(file_write(worse, sc_snapshot(sc_entry("sem-2", 2)))).to_equal(true)
val clean = execute_static_complexity_compare(["--baseline=" + base, "--current=" + same, "--format=text"])
expect(clean.0).to_equal(0)  # oracle: nothing regressed
expect(clean.1).to_contain("Complexity Baseline Comparison")
val regressed = execute_static_complexity_compare(["--baseline=" + base, "--current", " " + worse + " ", "--format=json"])
expect(regressed.0).to_equal(1)  # oracle: one source regression is exit code 1
expect(regressed.1).to_contain("PERF-COST-002")
step("Default to SDN when no format is given")
val default_format = execute_static_complexity_compare(["--baseline", base, "--current", same])
expect(default_format.0).to_equal(0)  # oracle: exit code 0 means no regression
expect(default_format.1).to_contain("schema_version: 1")
step("Run the printing entry point and read its exit code")
expect(run_static_complexity_compare_cli(["--baseline", base, "--current", worse])).to_equal(1)  # oracle: exit code 1 means a source regression
expect(run_static_complexity_compare_cli(["--baseline", base, "--current", same])).to_equal(0)  # oracle: exit code 0 means no regression
sc_cleanup([base, same, worse])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `d8cf77481e1559233fb68c1ef1c9566960963c8c236b967486f610d4e544383f`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `d8cf77481e1559233fb68c1ef1c9566960963c8c236b967486f610d4e544383f`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `d8cf77481e1559233fb68c1ef1c9566960963c8c236b967486f610d4e544383f`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/app/perf/static_complexity_cli_unit_spec.spl
mirror: doc/06_spec/01_unit/app/perf/static_complexity_cli_unit_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/app/perf/static_complexity_cli_unit_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/app/perf/static_complexity_cli_unit_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
