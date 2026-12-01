# full_cli_native_source_admission_spec

> Full CLI native builds select their actual entry before publishing source authority, and ordinary refresh requests reach the existing coordinator.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# full_cli_native_source_admission_spec

Full CLI native builds select their actual entry before publishing source authority, and ordinary refresh requests reach the existing coordinator.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/full_cli_native_source_admission_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Full CLI native builds select their actual entry before publishing source
authority, and ordinary refresh requests reach the existing coordinator.

## Purpose and audience

Purpose: prevent a src-only snapshot from omitting tracked native entries.
Audience: CLI and source-authority maintainers. These scenarios call the real
CLI owner and canonical selector; no extracted implementation replaces them.

## Preconditions and workflow

Run from the repository root. Execute the unchanged spec from a physical
.simple/test runner so the existing private-test import policy applies.
Inspect named/positional cuts, rejection boundaries, profile ordering and
coordinator routing, then review the owner wiring before authority publication.

## Evidence and limits

The oracle is the concrete selected root list or an explicit refusal, not a
native compiler exit. These source tests do not build native code. The closed
RC71 native diagnostic graph remains 6/6; its admitted-src Hello does not
qualify the original outside-src fixture, the seven ABI cases or full P4.
The actual changed-boundary run executed nine cases: seven passed and two
failed. The later resolver-visibility and literal-oracle repairs were not
re-executed because the combined admission investigation cap reached six.

## Recovery and history

On import/setup failure retain the exact dependency boundary and execute no
replacement formula. On assertion failure repair the CLI owner before retry.
2026-11-30: regressions for actual Windows SCV entry refusals and refresh intent.
Requirement: REQ-004 in doc/02_requirements/feature/scv_full_phase2_2026-10-27.md.

## Scenarios

### Full CLI native source admission

<details>
<summary>Advanced: admits the exact named outside-src entry and finite source parent</summary>

#### admits the exact named outside-src entry and finite source parent

- Select the real tracked Hello before publishing CLI authority
   - Expected: selected equals `["test/04_smoke", entry]`
   - Expected: admitted equals `["src", "test/04_smoke", entry]`
   - Expected: admitted does not contain `test`
   - Expected: admitted does not contain `.`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Select the real tracked Hello before publishing CLI authority")
val entry = "test/04_smoke/bootstrap_hello_world.spl"
val args = ["native-build", "--source", "test/04_smoke", "--entry", entry]
val root = native_admission_checkout()
val selected = native_build_authority_source_roots_v1(args[1:], root)
expect(selected).to_equal(["test/04_smoke", entry])
val admitted = cli_native_build_admission_roots_v1(args, root, []).unwrap()
expect(admitted).to_equal(["src", "test/04_smoke", entry])
expect(admitted.contains("test")).to_equal(false)
expect(admitted.contains(".")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: preserves the positional entry and canonical selected source cut</summary>

#### preserves the positional entry and canonical selected source cut

- Compare named and positional syntax using the actual selector
   - Expected: admitted equals `cli_native_build_admission_roots_v1(named, root, []).unwrap()`
   - Expected: admitted does not contain `test`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Compare named and positional syntax using the actual selector")
val entry = "test/04_smoke/bootstrap_hello_world.spl"
val named = ["native-build", "--entry", entry]
val positional = ["native-build", entry]
val root = native_admission_checkout()
val admitted = cli_native_build_admission_roots_v1(positional, root, []).unwrap()
expect(admitted).to_equal(cli_native_build_admission_roots_v1(named, root, []).unwrap())
expect(admitted).to_contain(entry)
expect(admitted).to_contain("test/04_smoke")
expect(admitted.contains("test")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: refuses an outside-checkout entry or source root without a src fallback</summary>

#### refuses an outside-checkout entry or source root without a src fallback

- Reject unsafe cuts before authority can be published
   - Expected: bad_entry.is_err() is true
   - Expected: bad_source.is_err() is true
   - Expected: whole_repository.is_err() is true
   - Expected: cli_native_build_admission_roots_v1(["native-build", "--entry", entry], "", []).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Reject unsafe cuts before authority can be published")
val root = native_admission_checkout()
val outside = root + "/../outside_native_entry.spl"
val entry = "test/04_smoke/bootstrap_hello_world.spl"
val bad_entry = cli_native_build_admission_roots_v1(["native-build", "--entry", outside], root, [])
expect(bad_entry.is_err()).to_equal(true)
expect(bad_entry.unwrap_err()).to_contain("inside the checkout")
val bad_source = cli_native_build_admission_roots_v1(["native-build", "--source", "..", "--entry", entry], root, [])
expect(bad_source.is_err()).to_equal(true)
val whole_repository = cli_native_build_admission_roots_v1(["native-build", "--source", ".", "--entry", entry], root, [])
expect(whole_repository.is_err()).to_equal(true)
expect(cli_native_build_admission_roots_v1(["native-build", "--entry", entry], "", []).is_err()).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: keeps actual profile order and the unchanged no-profile replay contract</summary>

#### keeps actual profile order and the unchanged no-profile replay contract

- Merge the real declared dev profile without changing its planner
   - Expected: admitted equals `plan.admission_roots`
   - Expected: replay.args equals `plan.args`
   - Expected: replay.admission_roots.len() equals `0`
   - Expected: cli_native_build_admission_roots_v1(replay.args, root, []).unwrap() equals `admitted`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Merge the real declared dev profile without changing its planner")
val entry = "test/04_smoke/bootstrap_hello_world.spl"
val args = ["native-build", "--var-profile", "dev", "--source", "test/04_smoke", "--entry", entry]
val plan = native_build_variant_profile_plan_v1(args).unwrap()
val root = native_admission_checkout()
val admitted = cli_native_build_admission_roots_v1(plan.args, root, plan.admission_roots).unwrap()
expect(admitted).to_equal(plan.admission_roots)
expect(admitted).to_contain(entry)
val replay = native_build_variant_profile_plan_v1(plan.args).unwrap()
expect(replay.args).to_equal(plan.args)
expect(replay.admission_roots.len()).to_equal(0)
expect(cli_native_build_admission_roots_v1(replay.args, root, []).unwrap()).to_equal(admitted)
```

</details>


</details>

<details>
<summary>Advanced: keeps informational native requests available without an entry</summary>

#### keeps informational native requests available without an entry

- Preserve help and optimization inspection without building code
   - Expected: cli_native_build_admission_roots_v1(["native-build", "--help"], root, []).unwrap() equals `["src"]`
   - Expected: cli_native_build_admission_roots_v1(["native-build", "--list-optimizations"], root, []).unwrap() equals `["src"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Preserve help and optimization inspection without building code")
val root = native_admission_checkout()
expect(cli_native_build_admission_roots_v1(["native-build", "--help"], root, []).unwrap()).to_equal(["src"])
expect(cli_native_build_admission_roots_v1(["native-build", "--list-optimizations"], root, []).unwrap()).to_equal(["src"])
```

</details>


</details>

<details>
<summary>Advanced: routes an ordinary one-thread refresh to the existing coordinator</summary>

#### routes an ordinary one-thread refresh to the existing coordinator

- Select coordinator-owned authenticated refresh even with one worker
   - Expected: cli_native_build_uses_coordinator_policy_v1(args, "", "", "", "", "", "") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Select coordinator-owned authenticated refresh even with one worker")
val args = ["native-build", "--threads", "1", "--refresh-source-authority", "--entry", "test/04_smoke/bootstrap_hello_world.spl"]
expect(cli_native_build_uses_coordinator_policy_v1(args, "", "", "", "", "", "")).to_equal(true)
```

</details>


</details>

<details>
<summary>Advanced: does not treat a consumed flag-looking value as refresh intent</summary>

#### does not treat a consumed flag-looking value as refresh intent

- Respect the canonical value-taking option boundary
   - Expected: cli_native_build_uses_coordinator_policy_v1(args, "", "", "", "", "", "") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Respect the canonical value-taking option boundary")
val args = ["native-build", "--threads", "1", "--output", "--refresh-source-authority", "--entry", "test/04_smoke/bootstrap_hello_world.spl"]
expect(cli_native_build_uses_coordinator_policy_v1(args, "", "", "", "", "", "")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: preserves internal-worker and role refusal before ordinary refresh routing</summary>

#### preserves internal-worker and role refusal before ordinary refresh routing

- Keep refresh out of worker and shard dispatch
   - Expected: cli_native_build_uses_coordinator_policy_v1(args, "1", "", "", "", "", "") is false
   - Expected: cli_native_build_uses_coordinator_policy_v1(args, "", "parse-role", "", "", "", "") is false
   - Expected: cli_native_build_uses_coordinator_policy_v1(role, "", "", "", "", "", "") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Keep refresh out of worker and shard dispatch")
val args = ["native-build", "--threads", "1", "--refresh-source-authority", "--entry", "test/04_smoke/bootstrap_hello_world.spl"]
expect(cli_native_build_uses_coordinator_policy_v1(args, "1", "", "", "", "", "")).to_equal(false)
expect(cli_native_build_uses_coordinator_policy_v1(args, "", "parse-role", "", "", "", "")).to_equal(false)
val role = args + ["--file-worker=owned-role"]
expect(cli_native_build_uses_coordinator_policy_v1(role, "", "", "", "", "", "")).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: wires the tested selection and refusal before ordinary authority admission</summary>

#### wires the tested selection and refusal before ordinary authority admission

- Check the real main-flow call order alongside executed root oracles


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Check the real main-flow call order alongside executed root oracles")
val source = file_read("src/app/cli/_CliMain/main_and_help.spl")
val start = source.index_of("var args = cli_clean_log_args(raw_args)") ?? -1
expect(start).to_be_greater_than(0)
val flow = source.substring(start)
val selection = flow.index_of("match cli_native_build_admission_roots_v1(args, root, native_profile_roots):") ?? -1
val publication = flow.index_of("val admission = compiler_entrypoint_admit_v1(admission_roots)") ?? -1
expect(selection).to_be_greater_than(0)
expect(publication).to_be_greater_than(selection)
expect(flow).to_contain("case Ok(roots): admission_roots = roots")
expect(flow).to_contain("return CLI_USAGE_ERROR_EXIT_CODE")
expect(source).to_contain("cli_native_build_uses_coordinator_policy_v1(args, worker_env, parse_shard,")
val coordinator = file_read("src/app/cli/native_build_main.spl")
expect(coordinator).to_contain(r"export use app.io._CliCompile.native_build_snapshot_roots.{native_build_authority_source_roots_v1}")
val output_plan = file_read("src/app/cli/native_build_output_plan.spl")
expect(output_plan).to_contain(r"export use app.io._CliCompile.native_build_snapshot_roots.{native_build_is_value_consuming_flag, native_build_entry_and_sources_v1}")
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


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `24e20ac8e707069d033bdbe408e4f1c3097c04beaecaa1385c8066e1846f4c29`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `24e20ac8e707069d033bdbe408e4f1c3097c04beaecaa1385c8066e1846f4c29`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `24e20ac8e707069d033bdbe408e4f1c3097c04beaecaa1385c8066e1846f4c29`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **89/100**; effective score: **89/100**; blockers: **0**.

SSpec documentization score: 89/100
source: 01_unit/app/cli/full_cli_native_source_admission_spec.spl
mirror: doc/06_spec/01_unit/app/cli/full_cli_native_source_admission_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=100 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/cli/full_cli_native_source_admission_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/cli/full_cli_native_source_admission_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/cli/full_cli_native_source_admission_spec.spl:52:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'admits the exact named outside-src entry and finite source parent' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/cli/full_cli_native_source_admission_spec.spl:65:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves the positional entry and canonical selected source cut' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/cli/full_cli_native_source_admission_spec.spl:78:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'refuses an outside-checkout entry or source root without a src fallback' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/cli/full_cli_native_source_admission_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/app/cli/full_cli_native_source_admission_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
