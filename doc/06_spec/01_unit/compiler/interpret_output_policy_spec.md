# Interpret compilation output policy

> REQ-INTERPRET-OUTPUT-001 reserves program stdout while retaining compiler progress, warnings, errors and cache receipts on the diagnostic stream. Native workers retain their existing stdout capture and relay contract.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Interpret compilation output policy

REQ-INTERPRET-OUTPUT-001 reserves program stdout while retaining compiler progress, warnings, errors and cache receipts on the diagnostic stream. Native workers retain their existing stdout capture and relay contract.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | doc/08_tracking/bug/interpret_compiler_diagnostics_pollute_program_stdout_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/compiler/interpret_output_policy_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

REQ-INTERPRET-OUTPUT-001 reserves program stdout while retaining compiler
progress, warnings, errors and cache receipts on the diagnostic stream.
Native workers retain their existing stdout capture and relay contract.

## Purpose and audience

Compiler and CLI maintainers use this focused unit regression before building
an updated producer. It checks real output routing and invocation transport.

## Scope and requirements

The actual shared Interpret option factory selects stderr. The real normalization function used by CompileContext creation preserves
its policy and program args. Full context runtime awaits the rebuilt producer.
Captured actual emitters select the intended descriptor; omitted optional
arguments retain native stdout behavior. There is no process-global toggle.

## Preconditions

Run at repository root with SIMPLE_BINARY identifying the exact child producer
and SIMPLE_LIB pointing to this source tree. The child imports actual compiler
owners, so source/import preparation time is separate from the tested helpers.

## Operator workflow

Run `simple test test/01_unit/compiler/interpret_output_policy_spec.spl --no-db --no-session-daemon --mode=interpreter`.
One parent scenario captures one child. Inspect its real stdout and stderr;
any process, infrastructure, normalization assertion or routing failure fails the case.

## Expected outcome and evidence

The first stdout line is42. Interpreted warning, error, cache marker and build
progress appear only on stderr. Native default warning, error, cache marker
and progress appear on stdout. Both real normalized options assert their selected policy. Full context execution remains pending rebuilt producer checks.

## Examples

Interpreted warning emits `[WARN] interpreted-warning` on stderr. Native worker
warning emits `[WARN] native-warning` on stdout. Progress counts are real;
time fields vary and the test checks their semantic prefix.

## Compatibility and limitations

Unit results do not qualify an immutable released binary. Actual eval and
source-file smoke checks require a rebuilt producer and exact program stdout.
Native event and snapshot publication remain source-identical. Enabled phase
and build traces follow the policy; native phase stderr/stdout twins remain.

## Failure and recovery

Preserve captured child diagnostics. Correct the owning transport/emitter;
do not filter stdout or relax the core runtime smoke oracle. Do not rerun a
passing scenario without a subsequent functional change.

## Generation history

Authored 2026-11-30 for the Windows RC71 exact-output failure. Canonical SSpec
documentization records current source provenance for the companion manual.

## Scenarios

### Interpret compilation output policy

#### preserves invocation options and captures real output routes

- Run actual mode options normalization and emitter functions in one captured child
   - Expected: child.infrastructure_error equals ``
   - Expected: child.exit_code equals `0`
   - Expected: child.stdout.starts_with("42\n") is true
   - Expected: child.stdout does not contain `interpreted-`
   - Expected: child.stderr does not contain `native-warning`
   - Expected: child.stderr does not contain `native-error`
   - Expected: child.stderr does not contain `native-cache`
   - Expected: child.stderr does not contain `phase=native-routing`
   - Expected: child.stdout does not contain `interpreted-phase`
   - Expected: child.stdout does not contain `interpreted-trace`
   - Expected: child.stdout does not contain `no surviving compile context`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INTERPRET-OUTPUT-001
step("Run actual mode options normalization and emitter functions in one captured child")
val binary = env_get("SIMPLE_BINARY") ?? ""
if binary == "": fail("SIMPLE_BINARY must name the exact child producer")
val api = file_read("src/compiler/80.driver/driver_api_interpret.spl") ?? ""
val factory_start = api.index_of("pub fn driver_interpret_compile_options_v1(")
val factory_end = api.index_of("pub fn interpret_file(")
if factory_start < 0 or factory_end <= factory_start: fail("actual Interpret factory is missing")
val stage = file_read("src/compiler/80.driver/driver_stage_hir_v1.spl") ?? ""
val guard_start = stage.index_of("pub fn driver_hir_failure_context_admitted_v1(")
val guard_end = stage.index_of("impl CompilerDriver:")
if guard_start < 0 or guard_end <= guard_start: fail("actual failure admission helper is missing")
val body = file_read("test/fixtures/compiler/interpret_output_policy_contract.spl") ?? ""
val code = api.substring(factory_start, factory_end) + "\n" + stage.substring(guard_start, guard_end) + "\n" + body
if code == "": fail("output policy fixture is missing")
val child = execute_doctest_child_v1(code, binary, 120000)
expect(child.infrastructure_error).to_equal("")
if child.exit_code != 0: fail(child.stderr)
expect(child.exit_code).to_equal(0)
expect(child.stdout.starts_with("42\n")).to_equal(true)
expect(child.stdout.contains("interpreted-")).to_equal(false)
expect(child.stdout).to_contain("[WARN] native-warning")
expect(child.stdout).to_contain("[ERROR] native-error")
expect(child.stdout).to_contain("native-cache")
expect(child.stdout).to_contain("[build] phase=native-routing state=complete")
expect(child.stderr).to_contain("[WARN] interpreted-warning")
expect(child.stderr).to_contain("[ERROR] interpreted-error")
expect(child.stderr).to_contain("interpreted-cache")
expect(child.stderr).to_contain("[build] phase=interpreted-routing state=complete")
expect(child.stderr.contains("native-warning")).to_equal(false)
expect(child.stderr.contains("native-error")).to_equal(false)
expect(child.stderr.contains("native-cache")).to_equal(false)
expect(child.stderr.contains("phase=native-routing")).to_equal(false)
expect(child.stderr).to_contain("interpreted-phase")
expect(child.stderr).to_contain("interpreted-trace")
expect(child.stdout.contains("interpreted-phase")).to_equal(false)
expect(child.stdout.contains("interpreted-trace")).to_equal(false)
expect(child.stderr).to_contain("phase 3 FAILED with no surviving compile context")
expect(child.stdout.contains("no surviving compile context")).to_equal(false)
expect(child.stdout).to_contain("native-phase")
expect(child.stderr).to_contain("native-phase")
expect(child.stdout).to_contain("native-trace")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/08_tracking/bug/interpret_compiler_diagnostics_pollute_program_stdout_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-INTERPRET-OUTPUT-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `551c7db351f50dcfd15ad0543edaf4d6f17dbb2315c1873bcc6d64368a0ae7db`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `551c7db351f50dcfd15ad0543edaf4d6f17dbb2315c1873bcc6d64368a0ae7db`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `551c7db351f50dcfd15ad0543edaf4d6f17dbb2315c1873bcc6d64368a0ae7db`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/interpret_output_policy_spec.spl
mirror: doc/06_spec/01_unit/compiler/interpret_output_policy_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=100 evidence=90 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/interpret_output_policy_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/interpret_output_policy_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/interpret_output_policy_spec.spl:76:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves invocation options and captures real output routes' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
