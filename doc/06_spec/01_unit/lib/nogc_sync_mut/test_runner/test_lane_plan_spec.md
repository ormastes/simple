# Explicit test kind lane selection

> Runner maintainers verify REQ-TEST-KIND-SELECT-001: an explicit test kind

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Explicit test kind lane selection

Runner maintainers verify REQ-TEST-KIND-SELECT-001: an explicit test kind

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Runner maintainers verify REQ-TEST-KIND-SELECT-001: an explicit test kind
selects one category while whole controls discovery scope independently.

## Preconditions and operator workflow

Run from the checkout with SIMPLE_BINARY selecting the admitted compiler.
The unchanged repository test configuration must enable all three lanes.
build/test-artifacts must exist and be writable. Run this spec once through
the canonical interpreter test command, then documentize its manual.

## Verification and evidence

Pure matrices cover every internal kind, whole and list flags, all eight
configuration combinations, and legacy path/documentation semantics.
One actual directory CLI probe reads a real fixture payload in one unit
case. Deliberately failing Markdown and source examples sit beside it;
the unit kind must execute only the real spec and report one passing case.
The probe verifies real loaded configuration, selected-lane diagnostics,
the executed-case verdict, and absence of documentation execution headings.

## Limitations and troubleshooting

This verifies category selection, not whole repository success or native
providers. Prior passing source-doctest receipts are not replayed. A failed
probe retains stdout/stderr; do not disable config lanes or weaken red
complements. No runtime ABI, hardware or MC/DC qualification is implied.

## Traceability and history

Authored 2026-11-30 for test_kind_selector_keeps_configured_lanes_2026_11_30.
Existing no-kind behavior remains authoritative for compatibility.

## Scenarios

### explicit test kind lane selection

#### selects every internal kind independently of whole and enumeration

- Plan explicit categories with all configured complements enabled
   - Expected: spec equals `kind != "sdoctest" and kind != "spl-doctest"`
   - Expected: markdown equals `kind == "sdoctest"`
   - Expected: source equals `kind == "spl-doctest"`
   - Expected: doctest_discovery_scope_path(options) equals ``
   - Expected: doctest_discovery_scope_path(options) equals `test/01_unit`
   - Expected: plan_test_lanes("spl-doctest", bdd, true, true, true, true) equals `(false, false, true)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TEST-KIND-SELECT-001
step("Plan explicit categories with all configured complements enabled")
for kind in ["unit", "integration", "system", "perf", "sdoctest", "spl-doctest"]:
    for flags in [[], ["--whole"], ["--list"], ["--whole", "--list"]]:
        val options = parse_test_args(["test/01_unit"] + flags)
        val (spec, markdown, source) = plan_test_lanes(kind, options, true, true, true, true)
        expect(spec).to_equal(kind != "sdoctest" and kind != "spl-doctest")
        expect(markdown).to_equal(kind == "sdoctest")
        expect(source).to_equal(kind == "spl-doctest")
        if options.whole:
            expect(doctest_discovery_scope_path(options)).to_equal("")
        else:
            expect(doctest_discovery_scope_path(options)).to_equal("test/01_unit")
val bdd = parse_test_args(["test/01_unit/example_spec.spl", "--spl-doctest"])
expect(plan_test_lanes("spl-doctest", bdd, true, true, true, true)).to_equal((false, false, true))
```

</details>

#### preserves each no-kind configuration and named-source default

- Preserve all eight configured combinations without an explicit kind
   - Expected: plan_test_lanes("", directory, spec, markdown, source, false) equals `(spec, markdown, source)`
   - Expected: plan_test_lanes("", named, spec, markdown, source, true) equals `(spec, false, false)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TEST-KIND-SELECT-001
step("Preserve all eight configured combinations without an explicit kind")
for spec in [false, true]:
    for markdown in [false, true]:
        for source in [false, true]:
            val directory = parse_test_args(["test/01_unit"])
            expect(plan_test_lanes("", directory, spec, markdown, source, false)).to_equal((spec, markdown, source))
            val named = parse_test_args(["test/01_unit/example_spec.spl"])
            expect(plan_test_lanes("", named, spec, markdown, source, true)).to_equal((spec, false, false))
```

</details>

#### preserves legacy whole Markdown and source BDD routing

- Keep prior no-kind path and explicit documentation flag semantics
   - Expected: plan_test_lanes("", parse_test_args(["test", "--whole"]), false, false, false, false) equals `(false, true, true)`
   - Expected: plan_test_lanes("", parse_test_args(["guide.md"]), true, false, true, false) equals `(false, true, false)`
   - Expected: plan_test_lanes("", parse_test_args(["test/01_unit", "--sdoctest"]), true, false, true, true) equals `(false, true, false)`
   - Expected: plan_test_lanes("", source, true, true, true, false) equals `(false, false, true)`
   - Expected: plan_test_lanes("", source, true, true, true, true) equals `(true, false, true)`
   - Expected: plan_test_lanes("", all_source, true, true, true, false) equals `(true, false, true)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TEST-KIND-SELECT-001
step("Keep prior no-kind path and explicit documentation flag semantics")
expect(plan_test_lanes("", parse_test_args(["test", "--whole"]), false, false, false, false)).to_equal((false, true, true))
expect(plan_test_lanes("", parse_test_args(["guide.md"]), true, false, true, false)).to_equal((false, true, false))
expect(plan_test_lanes("", parse_test_args(["test/01_unit", "--sdoctest"]), true, false, true, true)).to_equal((false, true, false))
val source = parse_test_args(["example.spl", "--spl-doctest"])
expect(plan_test_lanes("", source, true, true, true, false)).to_equal((false, false, true))
expect(plan_test_lanes("", source, true, true, true, true)).to_equal((true, false, true))
val all_source = parse_test_args(["example.spl", "--spl-doctest", "--all"])
expect(plan_test_lanes("", all_source, true, true, true, false)).to_equal((true, false, true))
```

</details>

#### runs one real unit fixture while red documentation complements remain unexecuted

- Run the actual config-all-true directory CLI with explicit unit kind
   - Expected: config.run_spec_tests is true
   - Expected: config.run_sdoctests is true
   - Expected: config.run_spl_doctests is true
   - Expected: dir_create_all(unit) is true
   - Expected: file_write(input, "lane-selection-input") is true
   - Expected: file_write(unit + "/payload_spec.spl", fixture) is true
   - Expected: file_write(unit + "/red.md", "```simple\nassert(false, \"markdown-complement-ran\")\n```\n") is true
   - Expected: file_write(unit + "/red_source.spl", "\"\"\"\n```simple\nassert(false, \"source-complement-ran\")\n```\n\"\"\"\n") is true
   - Expected: file_write(root + "/stdout.log", stdout) is true
   - Expected: file_write(root + "/stderr.log", stderr) is true
   - Expected: status equals `0`
   - Expected: (stdout + stderr) contains `spec=true markdown=false source=false`
   - Expected: stdout does not contain `=== Running SPL Doctests ===`
   - Expected: stdout does not contain `SDoctest Results`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-TEST-KIND-SELECT-001
step("Run the actual config-all-true directory CLI with explicit unit kind")
val config = load_test_config()
expect(config.run_spec_tests).to_equal(true)
expect(config.run_sdoctests).to_equal(true)
expect(config.run_spl_doctests).to_equal(true)
val root = secure_temp_dir("build/test-artifacts", "kind-lane-probe-").unwrap()
val unit = root + "/01_unit"
expect(dir_create_all(unit)).to_equal(true)
val input = unit + "/input.txt"
expect(file_write(input, "lane-selection-input")).to_equal(true)
val fixture = "use std.spec.*\nuse std.nogc_sync_mut.io.file_ops.*\ndescribe \"kind selection real fixture\":\n    it \"reads and parses the provided payload\":\n        val payload = file_read(\"{input}\") ?? \"\"\n        expect(payload).to_equal(\"lane-selection-input\")\n        expect(payload.split(\"-\").len()).to_equal(3)\n        print \"kind-unit-fixture-ok\"\n"
expect(file_write(unit + "/payload_spec.spl", fixture)).to_equal(true)
expect(file_write(unit + "/red.md", "```simple\nassert(false, \"markdown-complement-ran\")\n```\n")).to_equal(true)
expect(file_write(unit + "/red_source.spl", "\"\"\"\n```simple\nassert(false, \"source-complement-ran\")\n```\n\"\"\"\n")).to_equal(true)
val binary = env_get("SIMPLE_BINARY")
expect(binary.len()).to_be_greater_than(0)
val (stdout, stderr, status) = process_run_bounded(binary, ["src/app/test_runner_new/main.spl", unit, "--kind=unit", "--all", "--no-db", "--no-session-daemon", "--mode=interpreter", "--verbose"], 180000, 1048576)
expect(file_write(root + "/stdout.log", stdout)).to_equal(true)
expect(file_write(root + "/stderr.log", stderr)).to_equal(true)
if status != 0:
    print "Kind probe failed: {stdout}{stderr}"
expect(status).to_equal(0)
# Passing child stdout is intentionally captured by the directory
# runner; its executed-case verdict is the authoritative receipt.
expect(stdout).to_contain("outcome=OK declared>=1 executed=1 passed=1 failed=0")
expect(stdout).to_contain("Results: 1 total, 1 passed, 0 failed")
expect((stdout + stderr).contains("spec=true markdown=false source=false")).to_equal(true)
expect(stdout.contains("=== Running SPL Doctests ===")).to_equal(false)
expect(stdout.contains("SDoctest Results")).to_equal(false)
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

- `REQ-TEST-KIND-SELECT-001:`
- `REQ-TEST-KIND-SELECT-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `07c3b555a04d95a885df26681e63858c649bea65f7b59cbb06a28546d88aa430`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `07c3b555a04d95a885df26681e63858c649bea65f7b59cbb06a28546d88aa430`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `07c3b555a04d95a885df26681e63858c649bea65f7b59cbb06a28546d88aa430`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=100 evidence=70 coverage=100 maintainability=75
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl:50:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'selects every internal kind independently of whole and enumeration' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl:67:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves each no-kind configuration and named-source default' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/test_runner/test_lane_plan_spec.spl:78:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves legacy whole Markdown and source BDD routing' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
