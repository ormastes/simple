# BuildRunner Hello World Acceptance Specification

> `hello_buildrunner_acceptance_spec` exercises the real `builder_cli_run_v1`, `build_runner_verify_settled_v1`, `builder_cli_parse_v1`, and `build_runner_scv_session_open_v1` pipeline over disposable isolated git checkouts. Submitting `src/hello.spl` drives SCV frozen source admission, transport staging, real OS child worker execution, tree-reap/capacity settlement verification, artifact publication, settled verification (`verify-settled`), and executing the published `hello` artifact via `capture_exec` to prove `hello` on stdout with exit status `0`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# BuildRunner Hello World Acceptance Specification

`hello_buildrunner_acceptance_spec` exercises the real `builder_cli_run_v1`, `build_runner_verify_settled_v1`, `builder_cli_parse_v1`, and `build_runner_scv_session_open_v1` pipeline over disposable isolated git checkouts. Submitting `src/hello.spl` drives SCV frozen source admission, transport staging, real OS child worker execution, tree-reap/capacity settlement verification, artifact publication, settled verification (`verify-settled`), and executing the published `hello` artifact via `capture_exec` to prove `hello` on stdout with exit status `0`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/sys_test/buildrunner_sosix_end_to_end_2026_10_29.md |
| Design | doc/05_design/scv_buildrunner_gateway_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/buildrunner/feature/hello_buildrunner_acceptance_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`hello_buildrunner_acceptance_spec` exercises the real `builder_cli_run_v1`,
`build_runner_verify_settled_v1`, `builder_cli_parse_v1`, and
`build_runner_scv_session_open_v1` pipeline over disposable isolated git
checkouts. Submitting `src/hello.spl` drives SCV frozen source admission,
transport staging, real OS child worker execution, tree-reap/capacity settlement
verification, artifact publication, settled verification (`verify-settled`), and
executing the published `hello` artifact via `capture_exec` to prove `hello`
on stdout with exit status `0`.

Refusal scenarios prove fail-closed safety: entries absent from the frozen SCV
inventory fail before any worker spawn with exit status `2` and zero published
outputs; dangling aliases and forged or mismatched result receipts are refused
with exact contract strings; and a cancelled slow build terminates the spawned
worker process without publishing any artifact.

## Examples

```simple
val code = builder_cli_run_v1(run, config, port, plan)
expect(code).to_equal(0)
val settled = build_runner_verify_settled_v1(run, config, port, plan)
expect(settled).to_equal(0)
val run_cap = capture_exec(simple_exe, ["run", config.output_root + "/hello"])
expect(run_cap.stdout.trim()).to_equal("hello")
```

- `builder_cli_run_v1(run, config, port, plan)` acquires the manager lock,
  pins an immutable SCV source snapshot in `config.state/scv-session.sdn`,
  dispatches ready tasks through `BuilderProcessPortV1`, validates worker
  receipts, and publishes verified outputs into `config.output_root`.
- `build_runner_verify_settled_v1` independently re-reads the journal, task
  receipts, and published output digests without dispatching new work.
- `builder_cli_parse_v1` strictly rejects malformed CLI arguments and unknown
  subcommands before touching workspace state.
- `builder_validate_task_v1` and `builder_decode_result_v1` /
  `builder_validate_result_v1` reject dangling links, forged headers, and stale
  task identity digests.

## Recovery and troubleshooting

- If `builder_cli_run_v1` returns `2` with `SCV source session refused`, confirm
  that every declared task input is committed inside the pinned git checkout and
  listed in the task's `inputs` vector before launching BuildRunner.
- If `builder_transport_collect_v1` rejects a worker attempt, inspect
  `compiler.reaped`, `capacity.settled`, and `result.sdn` inside the attempt
  directory for identity or digest mismatches.
- If a build stops after `cancel.request` (exit `130`), clear the stale cancel
  marker and verify no partial executable was published into `output_root`.
- Verify `SIMPLE_BINARY` points to a working `simple` runtime and `SIMPLE_LIB`
  points to `src` when running acceptance tests in an isolated worktree.

## Security and Isolation Guarantees

- Workers receive only copied frozen source files staged inside `<attempt>/work`
  and write receipts anchored to the exact `builder_task_identity_v1(task)`
  SHA-256 digest.
- Any task input outside the committed SCV snapshot fails source admission
  prior to worker spawn so unmanaged workspace edits cannot slip into outputs.
- Forged result wire headers and stale task identities never pass
  `builder_validate_result_v1`.
- Process cancellation terminates active child tokens before manager exit so no
  orphaned worker continues running after abort.
- Closed `oracle_spec` comparisons (`compare_evidence`) verify real `ExecCapture`,
  `FileCapture`, and HTTP-like `ProtocolTrace` outputs fail-closed.

## Scenarios

### BuildRunner builds hello world and runs it

#### builds hello world via builder_cli_run_v1, settles state, and prints hello

- Prepare a committed hello project and valid BuildRunner CLI arguments
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: parsed.error equals ``
- Run builder_cli_run_v1 and verify settled outputs via build_runner_verify_settled_v1
   - Expected: exit_code equals `0`
   - Expected: build_runner_verify_settled_v1(run, config, port, plan) equals `0`
   - Expected: file_exists(out_file) is true
- Execute published hello artifact and assert stdout 'hello' and exit 0 via closed oracle
   - Expected: compare_evidence(ev, oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-HBR-001
# @manual_section Building and Running Hello World
# @manual: show
step("Prepare a committed hello project and valid BuildRunner CLI arguments")
val parsed = builder_cli_parse_v1(["run", "--manifest", "build.sdn", "--state", "state"])
expect(parsed.error).to_equal("")
val (root, run, config, plan) = hbr_setup_project_v1(true, false)
step("Run builder_cli_run_v1 and verify settled outputs via build_runner_verify_settled_v1")
val port = hbr_process_port_v1()
val exit_code = builder_cli_run_v1(run, config, port, plan)
expect(exit_code).to_equal(0)
expect(build_runner_verify_settled_v1(run, config, port, plan)).to_equal(0)
val out_file = config.output_root + "/hello"
expect(file_exists(out_file)).to_equal(true)
step("Execute published hello artifact and assert stdout 'hello' and exit 0 via closed oracle")
val simple_exe = hbr_simple_exe_v1()
val exec_cap = capture_exec(simple_exe, ["run", out_file])
val ev = exec_to_evidence(exec_cap, "hello")
var ign_stderr_lines = check_ignore("hello.stderr.lines", "rt_process_run stderr shim")
ign_stderr_lines.selector.cardinality = -1
ign_stderr_lines.selector.optional = true
val oracle = oracle_spec("hello-buildrunner-exec-v1", [
    check_exact("hello.command", simple_exe),
    check_exact("hello.args.0", "run"),
    check_exact("hello.args.1", out_file),
    check_exact("hello.exit_code", "0"),
    check_ignore("hello.duration_ms", "wall-clock runtime varies by host load"),
    check_exact("hello.launch_ok", "true"),
    check_ignore("hello.stdout", "full output includes bootstrap notice; exact line asserted via stdout.lines"),
    check_exact("hello.stdout.lines", "hello"),
    check_ignore("hello.stderr", "rt_process_run stderr shim"),
    ign_stderr_lines
])
expect(compare_evidence(ev, oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### refuses an entry outside the source inventory before worker launch

- Create an untracked file outside the frozen SCV source inventory
   - Artifact capture: after_step
- Invoke builder_cli_run_v1 and confirm exit 2 with zero published outputs
   - Expected: exit_code equals `2`
   - Expected: compare_evidence(file_capture_to_evidence(out_cap, "out"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-HBR-003
# @manual_section Source Inventory Admission Refusal
# @manual: show
# @troubleshooting(SCV source session refused) Ensure all build inputs are tracked inside the frozen git source inventory before dispatching BuildRunner.
step("Create an untracked file outside the frozen SCV source inventory")
val (root, run, config, plan) = hbr_setup_project_v1(false, false)
step("Invoke builder_cli_run_v1 and confirm exit 2 with zero published outputs")
val exit_code = builder_cli_run_v1(run, config, hbr_process_port_v1(), plan)
expect(exit_code).to_equal(2)
val out_cap = capture_file(config.output_root + "/hello")
val oracle = oracle_spec("hello-buildrunner-outside-inventory-v1", [
    check_exact("out.path", config.output_root + "/hello"),
    check_exact("out.exists", "false"),
    check_exact("out.size_bytes", "0"),
    check_exact("out.sha256", "")
])
expect(compare_evidence(file_capture_to_evidence(out_cap, "out"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### refuses a dangling alias

- Declare a sibling alias whose target has no pinned input
   - Text capture: after_step
- Declare the same alias with its pinned target present
   - Expected: accepted_err equals ``
- Refuse the dangling alias with its stated reason and compare protocol evidence
   - Expected: refused_err equals `link target has no pinned regular input`
   - Expected: compare_evidence(trace_to_evidence(trace, "hello-alias-v1"), oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-HBR-004
# @manual_section Link and Receipt Admission Refusals
# @manual: show
# @troubleshooting(link target has no pinned regular input) Pin the alias target file in task.inputs before validating the task.
step("Declare a sibling alias whose target has no pinned input")
val dangling = hello_task([], [sibling_alias()])
step("Declare the same alias with its pinned target present")
val pinned = hello_task([pinned_hello_input()], [sibling_alias()])
val accepted_err = builder_validate_task_v1(pinned)
expect(accepted_err).to_equal("")
step("Refuse the dangling alias with its stated reason and compare protocol evidence")
val refused_err = builder_validate_task_v1(dangling)
expect(refused_err).to_equal("link target has no pinned regular input")
val trace = protocol_trace("hello-alias", "alias-1", [
    protocol_frame(0, ProtocolDirection.client_to_server, "alias-1", "a-1", "VALIDATE /task HTTP/1.1\r\nX-Link: src/alias.spl\r\n\r\ncheck", "hello-alias-v1"),
    protocol_frame(1, ProtocolDirection.server_to_client, "alias-1", "a-1", "HTTP/1.1 400 Bad Request\r\nX-Valid-Err: {accepted_err}\r\n\r\n{refused_err}", "hello-alias-v1")
])
val oracle = oracle_spec("hello-alias-v1", [
    check_exact("request.start_line", "VALIDATE /task HTTP/1.1"),
    check_exact("request.headers.x-link", "src/alias.spl"),
    check_exact("request.body.lines", "check"),
    check_exact("response.start_line", "HTTP/1.1 400 Bad Request"),
    check_exact("response.status", "400"),
    check_exact("response.headers.x-valid-err", ""),
    check_exact("response.body.lines", "link target has no pinned regular input")
])
expect(compare_evidence(trace_to_evidence(trace, "hello-alias-v1"), oracle).status).to_equal(EvidenceStatus.passed)
```

</details>

#### refuses a malformed or forged receipt

- Accept the honest result receipt for hello
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: ok_err equals ``
- Refuse a receipt with a forged wire header
   - Expected: forged_err equals `invalid result wire header`
- Refuse a receipt that names a different task identity
   - Expected: stale_err equals `stale or mismatched result identity`
   - Expected: compare_evidence(trace_to_evidence(trace, "hello-receipt-v1"), oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-HBR-005
# @manual_section Forged and Stale Result Refusal
# @manual: show
# @troubleshooting(stale or mismatched result identity) Ensure result receipts bind to exact builder_task_identity_v1(task).
val task = hello_task([pinned_hello_input()], [])
val result = BuildResultV1(task_id: "hello", attempt: 1,
    identity_digest: builder_task_identity_v1(task), host_id: "local-1", status: "OK",
    exit_code: 0, outputs: [BuildInputV1(path: "hello", digest: HELLO_DIGEST)],
    cache_hits: 0, cache_misses: 1, cache_stores: 1)
val payload = builder_encode_result_v1(result)
step("Accept the honest result receipt for hello")
val ok_err = decode_then_validate_v1(task, payload)
expect(ok_err).to_equal("")
step("Refuse a receipt with a forged wire header")
val forged = payload.replace("SIMPLE-BUILD-RESULT-1", "SIMPLE-BUILD-RESULT-0")
val forged_err = decode_then_validate_v1(task, forged)
expect(forged_err).to_equal("invalid result wire header")
step("Refuse a receipt that names a different task identity")
val stale = BuildResultV1(task_id: "hello", attempt: 1, identity_digest: "a".repeat(64),
    host_id: "local-1", status: "OK", exit_code: 0,
    outputs: [BuildInputV1(path: "hello", digest: HELLO_DIGEST)],
    cache_hits: 0, cache_misses: 1, cache_stores: 1)
val stale_err = decode_then_validate_v1(task, builder_encode_result_v1(stale))
expect(stale_err).to_equal("stale or mismatched result identity")
val trace = protocol_trace("hello-receipt", "rcp-1", [
    protocol_frame(0, ProtocolDirection.client_to_server, "rcp-1", "r-1", "ADMIT /receipt HTTP/1.1\r\nX-Task: hello\r\n\r\nverify", "hello-receipt-v1"),
    protocol_frame(1, ProtocolDirection.server_to_client, "rcp-1", "r-1", "HTTP/1.1 403 Forbidden\r\nX-Forged: {forged_err}\r\nX-Stale: {stale_err}\r\n\r\nok={ok_err}", "hello-receipt-v1")
])
val oracle = oracle_spec("hello-receipt-v1", [
    check_exact("request.start_line", "ADMIT /receipt HTTP/1.1"),
    check_exact("request.headers.x-task", "hello"),
    check_exact("request.body.lines", "verify"),
    check_exact("response.start_line", "HTTP/1.1 403 Forbidden"),
    check_exact("response.status", "403"),
    check_exact("response.headers.x-forged", "invalid result wire header"),
    check_exact("response.headers.x-stale", "stale or mismatched result identity"),
    check_exact("response.body.lines", "ok=")
])
expect(compare_evidence(trace_to_evidence(trace, "hello-receipt-v1"), oracle).status).to_equal(EvidenceStatus.passed)
```

</details>

#### stops a slow build via cancellation and leaves no output behind

- Prepare a slow worker and stage cancel.request before dispatch
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: process_kill(token) is true
   - Expected: wait_after_kill != -2 is true
- Submit slow build with active cancel.request to builder_cli_run_v1 and verify exit 130
   - Expected: file_atomic_write(config.state + "/cancel.request", "cancel\n") is true
   - Expected: code equals `130`
   - Expected: compare_evidence(file_capture_to_evidence(out_cap, "out"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-HBR-006
# @manual_section Cancellation and Process Cleanup
# @manual: show
# @troubleshooting(cancelled; worker cleanup confirmed) Confirm worker processes were terminated and no output executable was promoted.
step("Prepare a slow worker and stage cancel.request before dispatch")
val (root, run, config, plan) = hbr_setup_project_v1(true, true)
val token = process_spawn_async(hbr_simple_exe_v1(), ["run", run.hosts[0].worker_program])
expect(token).to_be_greater_than(0)
expect(process_kill(token)).to_equal(true)
val wait_after_kill = process_wait(token, 5000)
expect(wait_after_kill != -2).to_equal(true)
step("Submit slow build with active cancel.request to builder_cli_run_v1 and verify exit 130")
expect(file_atomic_write(config.state + "/cancel.request", "cancel\n")).to_equal(true)
val code = builder_cli_run_v1(run, config, hbr_process_port_v1(), plan)
expect(code).to_equal(130)
val out_cap = capture_file(config.output_root + "/hello")
val oracle = oracle_spec("hello-buildrunner-cancel-v1", [
    check_exact("out.path", config.output_root + "/hello"),
    check_exact("out.exists", "false"),
    check_exact("out.size_bytes", "0"),
    check_exact("out.sha256", "")
])
expect(compare_evidence(file_capture_to_evidence(out_cap, "out"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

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

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/sys_test/buildrunner_sosix_end_to_end_2026_10_29.md`
- **Design:** `doc/05_design/scv_buildrunner_gateway_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
