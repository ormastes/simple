# spy_checked_interpreter_e2e_spec

> System end-to-end verification for `simple spy`: stateful session epochs and idempotency retries

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# spy_checked_interpreter_e2e_spec

System end-to-end verification for `simple spy`: stateful session epochs and idempotency retries

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/spy/feature/spy_checked_interpreter_e2e_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
System end-to-end verification for `simple spy`: stateful session epochs and idempotency retries
across `enable`/`run`/`status`/`findings`/`disable`, live MIR & HIR `--engine` source execution,
concrete `sklee replay --file`, and live-MIR-backed `demo-joint`.

Scope: app.spy.main, app.spy.session_cli_v1, app.compile.spy_mir_interp_runner_v1
Requirements: REQ-SPY-005, REQ-SPY-015, REQ-SAN-002, REQ-SAN-006, REQ-JNT-001
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_interpreter_completion_carbon_plan_2026-12-15.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Writes transient fixture files under `/tmp` with unique microsecond timestamps; requires no daemon or network.
## Operator workflow
Run `bin/simple test test/03_system/app/spy/feature/spy_checked_interpreter_e2e_spec.spl`; every scenario passes.
## Evidence
Asserts persisted control epochs, exit codes, `.spy.evd` decoded frames, replay verdicts, and `demo-joint` output.
## Limitations
Invokes `run_spy_cli_v1` in-process from SSpec; compiled native CLI execution is additionally verified in `simple_spy` native matrix.
## Verification guidance and troubleshooting
Re-run failing subcommands with `--session /tmp/...` to inspect generated `spy/control_state.sdn` and `evidence.spy.evd`.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### runs enable (epoch+idempotency) -> run --engine mir/hir -> status -> findings -> disable lifecycle

_Section: Primary workflow_

- Create temporary session directory, sanitizer profile, and defective/clean .spl targets
- Verify monotonic epoch advance on new request_id and idempotent replay on identical retry
- Execute defective and clean programs under MIR and HIR engines and inspect evidence
   - Expected: rc_en1 equals `rc_exit_ok`
   - Expected: rc_en1_dup equals `rc_exit_ok`
   - Expected: rc_en2 equals `rc_exit_ok`
   - Expected: rc_mir_def equals `rc_exit_ok`
   - Expected: rc_mir_fail equals `rc_exit_defect`
   - Expected: rc_hir_def equals `rc_exit_ok`
   - Expected: rc_ok equals `rc_exit_ok`
   - Expected: rc_stat equals `rc_exit_ok`
   - Expected: rc_find equals `rc_exit_ok`
   - Expected: rc_dis equals `rc_exit_ok`
   - Expected: evd_exists is true
   - Expected: idx_exists is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 52 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-005
# @req REQ-SPY-015
# @req REQ-SAN-006
step("Create temporary session directory, sanitizer profile, and defective/clean .spl targets")
val base = "/tmp/spy-e2e-cli-{time_now_unix_micros()}"
val sess = "{base}/sess"
dir_create_all(sess)
val prof = "{base}/profile.sdn"
file_write(prof, "sanitizer:\n  schema_version: 1\n  mode: launch\n  provider: mir_interpreter\n  families: [\"address\", \"undefined\"]\n")
val bad_spl = "{base}/bad_div.spl"
file_write(bad_spl, "@sanitize(undefined)\nfn main() -> i64:\n    100 / 0\n")
val ok_spl = "{base}/clean.spl"
file_write(ok_spl, "fn main() -> i64:\n    21 + 21\n")

step("Verify monotonic epoch advance on new request_id and idempotent replay on identical retry")
val rc_en1 = run_spy_cli_v1(["enable", "--session", sess, "--profile", prof, "--request-id", "req-a"])
val st1 = file_read("{sess}/spy/control_state.sdn")
val rc_en1_dup = run_spy_cli_v1(["enable", "--session", sess, "--profile", prof, "--request-id", "req-a"])
val st1_dup = file_read("{sess}/spy/control_state.sdn")
val rc_en2 = run_spy_cli_v1(["enable", "--session", sess, "--profile", prof, "--request-id", "req-b"])
val st2 = file_read("{sess}/spy/control_state.sdn")

step("Execute defective and clean programs under MIR and HIR engines and inspect evidence")
val rc_mir_def = run_spy_cli_v1(["run", bad_spl, "--session", sess, "--engine", "mir", "--expect-defect"])
val rc_mir_fail = run_spy_cli_v1(["run", bad_spl, "--engine", "mir"])
val rc_hir_def = run_spy_cli_v1(["run", bad_spl, "--engine", "hir", "--expect-defect", "--format", "json"])
val rc_ok = run_spy_cli_v1(["run", ok_spl, "--engine", "mir", "--format", "tui"])
val rc_stat = run_spy_cli_v1(["status", "--session", sess])
val rc_find = run_spy_cli_v1(["findings", "--session", sess])
val rc_dis = run_spy_cli_v1(["disable", "--session", sess])
val evd_exists = file_exists("{sess}/evidence.spy.evd")
val idx_exists = file_exists("{sess}/run.spy.idx.sdn")

val rc_exit_ok: i64 = 0 # explained: POSIX exit code 0 for successful command
val rc_exit_defect: i64 = 1 # explained: POSIX exit code 1 when defect occurs without --expect-defect
val capture_cli = "mir_def={rc_mir_def}|mir_fail={rc_mir_fail}|hir_def={rc_hir_def}|dis={rc_dis}"
expect(rc_en1).to_equal(rc_exit_ok)
expect(st1).to_contain("map_epoch: 2")
expect(rc_en1_dup).to_equal(rc_exit_ok)
expect(st1_dup).to_contain("map_epoch: 2")
expect(rc_en2).to_equal(rc_exit_ok)
expect(st2).to_contain("map_epoch: 3")
expect(rc_mir_def).to_equal(rc_exit_ok)
expect(rc_mir_fail).to_equal(rc_exit_defect)
expect(rc_hir_def).to_equal(rc_exit_ok)
expect(rc_ok).to_equal(rc_exit_ok)
expect(rc_stat).to_equal(rc_exit_ok)
expect(rc_find).to_equal(rc_exit_ok)
expect(rc_dis).to_equal(rc_exit_ok)
expect(evd_exists).to_equal(true)
expect(idx_exists).to_equal(true)
expect(capture_cli).to_contain("mir_def=0|mir_fail=1")
```

</details>

#### replays a concrete .spl program through sklee replay and executes live MirInterpreter in demo-joint

- Run sklee replay --file through MirInterpreter and demo-joint against a temporary output dir
   - Expected: rc_rep equals `rc_exit_ok`
   - Expected: file_exists("{rep_sess}/run.spy.idx.sdn") is true
   - Expected: rc_joint equals `rc_exit_ok`
   - Expected: file_exists("{base}/joint/run.spy.idx.sdn") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-002
# @req REQ-JNT-001
step("Run sklee replay --file through MirInterpreter and demo-joint against a temporary output dir")
val base = "/tmp/spy-e2e-jnt-{time_now_unix_micros()}"
dir_create_all(base)
val rep_spl = "{base}/rep.spl"
file_write(rep_spl, "fn target(x: i64) -> i64:\n    val arr = [10, 20, 30]\n    arr[x]\n")
val rep_sess = "{base}/rep_sess"
val rc_rep = run_spy_cli_v1(["sklee", "replay", "--file", rep_spl, "--entry", "target", "--arg", "5", "--engine", "mir", "--session", rep_sess])
val rc_joint = run_spy_cli_v1(["demo-joint", "--out-dir", "{base}/joint"])
val rc_exit_ok: i64 = 0 # explained: POSIX exit code 0 for replay and demo-joint
val capture_jnt = "rep={rc_rep}|jnt={rc_joint}"
expect(rc_rep).to_equal(rc_exit_ok)
expect(file_exists("{rep_sess}/run.spy.idx.sdn")).to_equal(true)
expect(rc_joint).to_equal(rc_exit_ok)
expect(file_exists("{base}/joint/run.spy.idx.sdn")).to_equal(true)
expect(capture_jnt).to_contain("rep=0|jnt=0")
```

</details>

#### preserves positional run <file.spl> for standalone simple_spy while stripping driver wrappers

- Verify spy_extract_cli_args_v1 handles standalone binary vs simple driver script invocations
   - Expected: standalone.len() equals `expected_standalone_len`
   - Expected: standalone[0] equals `run`
   - Expected: standalone[1] equals `/tmp/target.spl`
   - Expected: via_run.len() equals `expected_run_len`
   - Expected: via_run[0] equals `run`
   - Expected: via_direct.len() equals `expected_direct_len`
   - Expected: via_direct[0] equals `capabilities`
   - Expected: empty_args.len() equals `expected_empty_len`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-015
step("Verify spy_extract_cli_args_v1 handles standalone binary vs simple driver script invocations")
val standalone = spy_extract_cli_args_v1(["/tmp/simple_spy", "run", "/tmp/target.spl", "--engine", "mir"])
val via_run = spy_extract_cli_args_v1(["bin/simple", "run", "src/app/spy/main.spl", "run", "/tmp/target.spl"])
val via_direct = spy_extract_cli_args_v1(["bin/simple", "src/app/spy/main.spl", "capabilities"])
val empty_args = spy_extract_cli_args_v1([])
val expected_standalone_len: i64 = 4 # explained: ["run", "/tmp/target.spl", "--engine", "mir"]
val expected_run_len: i64 = 2 # explained: ["run", "/tmp/target.spl"]
val expected_direct_len: i64 = 1 # explained: ["capabilities"]
val expected_empty_len: i64 = 0 # explained: empty argv yields empty list
expect(standalone.len()).to_equal(expected_standalone_len)
expect(standalone[0]).to_equal("run")
expect(standalone[1]).to_equal("/tmp/target.spl")
expect(via_run.len()).to_equal(expected_run_len)
expect(via_run[0]).to_equal("run")
expect(via_direct.len()).to_equal(expected_direct_len)
expect(via_direct[0]).to_equal("capabilities")
expect(empty_args.len()).to_equal(expected_empty_len)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/03_system/app/spy/feature/spy_checked_interpreter_e2e_spec.spl`; SHA-256: `86e5dbb61ef1a511178bb2ba80600c65dde3f2f985a8311fe1536ac93d8c7f7b`.
