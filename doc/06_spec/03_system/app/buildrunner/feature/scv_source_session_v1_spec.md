# BuildRunner Frozen Source Session v1 Specification

> `scv_session_v1` binds a BuildRunner execution state directory to an immutable SCV frozen source snapshot (`scv-session.sdn`) and, for managed builds, an atomic managed-compiler binding (`scv-managed-session.sdn`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# BuildRunner Frozen Source Session v1 Specification

`scv_session_v1` binds a BuildRunner execution state directory to an immutable SCV frozen source snapshot (`scv-session.sdn`) and, for managed builds, an atomic managed-compiler binding (`scv-managed-session.sdn`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/sys_test/scv_buildrunner_gateway_phase3_2026-10-27.md |
| Design | doc/05_design/scv_full_phase2_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/buildrunner/feature/scv_source_session_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`scv_session_v1` binds a BuildRunner execution state directory to an immutable
SCV frozen source snapshot (`scv-session.sdn`) and, for managed builds, an
atomic managed-compiler binding (`scv-managed-session.sdn`).

Once the initial source session intent is persisted, any failure in managed
compiler admission leaves `scv-session.sdn` intact so restoring the pinned
compiler binary replays and completes the exact same pinned source session.
Verification mode (`verify = true`) and journaled recovery refuse to synthesize
missing managed bindings, while tampering with the plan, mode, task toolchain
digest, or persisted session authority fails closed.

## Examples

```simple
val session = build_runner_scv_session_open_v1(run, config, plan, false).unwrap().unwrap()
val err = build_runner_scv_task_error_v1(Some(session), task, config.source_root)
```

- `build_runner_scv_session_open_v1(run, config, plan, verify)` captures an
  isolated git checkout and task-context digest into `scv-session.sdn`.
- Managed sessions record per-task compiler binary bindings in
  `scv-managed-session.sdn` and reject digest drift before task dispatch.
- Advancing `build/scv` `CURRENT` after session open does not shift the pinned
  source pointer returned when reopening `config.state`.
- `build_runner_scv_task_error_v1` enforces exact task identity and rejects
  session records edited to escalate `full_artifact_authorized`.

## Recovery and troubleshooting

- If `build_runner_scv_session_open_v1` fails with
  `scv-managed-compiler-digest-differs`, restore the compiler image matching
  the pinned `producer_digest` or reopen in a fresh state directory with an
  updated manifest.
- If `build_runner_scv_session_open_v1` returns
  `scv-managed-retained-binding-missing` during verification or after a
  `journal.sdn` write, do not regenerate the managed record in place; inspect
  the interrupted state or start a clean build directory.
- If `build_runner_scv_session_open_v1` returns
  `scv-managed-retained-subject-differs`, preserve the retained gap record for
  diagnosis rather than overwriting it.
- If `build_runner_scv_task_error_v1` returns `scv-task-identity-drift` or
  `scv-session-binding-changed`, verify that neither task toolchain digests nor
  persisted `.sdn` session files were altered after session open.

## Invariants and Security Boundaries

- Source sessions record an immutable source inventory pointer (`sha256_*`) so
  concurrent `compile_source_inventory_apply_and_publish_v1` updates never leak
  newer files into an in-flight BuildRunner attempt.
- Persisted `scv-session.sdn` files are verified via `capture_file` digests and
  protocol evidence traces (`compare_evidence` against closed oracles) to prove
  exact replay identity across retries.
- Temporary workspaces are created inside `get_temp_dir()` via
  `secure_temp_dir_raw` for cross-platform Windows and POSIX portability.
- Managed sessions refuse replay if `cold_init` or the source plan changes
  between open and verification.
- Source-only sessions remain locked to `full_artifact_authorized: false`.

## Scenarios

### BuildRunner captures one actual frozen source session

#### replays pinned initialization intent after actual managed compiler admission fails

- Prepare a managed task and substitute its physical compiler image
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: file_atomic_write(compiler, "substituted-image\n") is true
- Fail the first open after its immutable source intent is retained
   - Expected: failed.unwrap_err() equals `scv-managed-compiler-digest-differs`
   - Expected: file_exists(source_record) is true
   - Expected: file_exists(managed_record) is false
- Restore exact compiler image, complete pinned replay, and verify file capture
   - Expected: file_atomic_write(compiler, image) is true
   - Expected: recovered.record_payload equals `intent`
   - Expected: recovered.managed.tasks.contains_key("compile") is true
   - Expected: build_runner_scv_task_error_v1(Some(recovered), run.tasks[0], config.source_root) equals ``
   - Expected: reopened.managed.record_payload equals `recovered.managed.record_payload`
   - Expected: compare_evidence(file_capture_to_evidence(cap, "session"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-SOURCE-SESSION-01
# @manual_section Managed Compiler Admission Replay
# @manual: show
# @troubleshooting(scv-managed-compiler-digest-differs) Restore the pinned compiler binary before retrying session open.
step("Prepare a managed task and substitute its physical compiler image")
val (root, run, config, plan) = setup_scv_source_session_fixture(true)
val compiler = config.source_root + "/tools/compiler"
val image = file_read(compiler)
expect(file_atomic_write(compiler, "substituted-image\n")).to_equal(true)
step("Fail the first open after its immutable source intent is retained")
val failed = build_runner_scv_session_open_v1(run, config, plan, false)
expect(failed.unwrap_err()).to_equal("scv-managed-compiler-digest-differs")
val source_record = config.state + "/scv-session.sdn"
val managed_record = config.state + "/scv-managed-session.sdn"
expect(file_exists(source_record)).to_equal(true)
expect(file_exists(managed_record)).to_equal(false)
val intent = file_read(source_record)
step("Restore exact compiler image, complete pinned replay, and verify file capture")
expect(file_atomic_write(compiler, image)).to_equal(true)
val recovered = build_runner_scv_session_open_v1(run, config, plan, false).unwrap().unwrap()
expect(recovered.record_payload).to_equal(intent)
expect(recovered.managed.tasks.contains_key("compile")).to_equal(true)
expect(build_runner_scv_task_error_v1(Some(recovered), run.tasks[0], config.source_root)).to_equal("")
val reopened = build_runner_scv_session_open_v1(run, config, plan, true).unwrap().unwrap()
expect(reopened.managed.record_payload).to_equal(recovered.managed.record_payload)
val cap = capture_file(source_record)
val oracle = oracle_spec("scv-source-session-replay-v1", [
    check_exact("session.path", source_record),
    check_exact("session.exists", "true"),
    check_exact("session.sha256", sha256_text(intent))
])
expect(compare_evidence(file_capture_to_evidence(cap, "session"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### requires retained managed bindings for verification and journaled recovery

- setup: capture a real managed session then remove its retained managed record
   - Expected: file_remove(first.managed.record_path) is true
- assert: verification cannot reconstruct a missing managed binding
   - Expected: build_runner_scv_session_open_v1(run, config, plan, true).unwrap_err() equals `scv-managed-retained-binding-missing`
   - Expected: file_exists(first.managed.record_path) is false
- assert: any scheduler journal also prevents initialization replay
   - Expected: file_atomic_write(config.state + "/journal.sdn", "interrupted scheduler state\n") is true
   - Expected: build_runner_scv_session_open_v1(run, config, plan, false).unwrap_err() equals `scv-managed-retained-binding-missing`
   - Expected: file_exists(first.managed.record_path) is false
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("setup: capture a real managed session then remove its retained managed record")
val (root, run, config, plan) = setup_scv_source_session_fixture(true)
val first = build_runner_scv_session_open_v1(run, config, plan, false).unwrap().unwrap()
expect(file_remove(first.managed.record_path)).to_equal(true)
step("assert: verification cannot reconstruct a missing managed binding")
expect(build_runner_scv_session_open_v1(run, config, plan, true).unwrap_err()).to_equal("scv-managed-retained-binding-missing")
expect(file_exists(first.managed.record_path)).to_equal(false)
step("assert: any scheduler journal also prevents initialization replay")
expect(file_atomic_write(config.state + "/journal.sdn", "interrupted scheduler state\n")).to_equal(true)
expect(build_runner_scv_session_open_v1(run, config, plan, false).unwrap_err()).to_equal("scv-managed-retained-binding-missing")
expect(file_exists(first.managed.record_path)).to_equal(false)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### preserves an existing poisoned managed record during unjournaled initialization replay

- setup: capture a real managed session and retain a different gap record
   - Expected: file_atomic_write(first.managed.record_path, poisoned) is true
- assert: replay refuses the gap and preserves the durable bytes
   - Expected: build_runner_scv_session_open_v1(run, config, plan, false).unwrap_err() equals `scv-managed-retained-subject-differs`
   - Expected: file_read(first.managed.record_path) equals `poisoned`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("setup: capture a real managed session and retain a different gap record")
val (root, run, config, plan) = setup_scv_source_session_fixture(true)
val first = build_runner_scv_session_open_v1(run, config, plan, false).unwrap().unwrap()
var tasks = first.managed.tasks
tasks["compile"] = build_runner_scv_managed_unknown_v1(tasks["compile"], "retained-producer-gap")
val poisoned = build_runner_scv_managed_record_v1(first.managed.source_session_digest, tasks, first.managed.unavailable)
expect(poisoned).to_contain("retained-producer-gap")
expect(file_atomic_write(first.managed.record_path, poisoned)).to_equal(true)
step("assert: replay refuses the gap and preserves the durable bytes")
expect(build_runner_scv_session_open_v1(run, config, plan, false).unwrap_err()).to_equal("scv-managed-retained-subject-differs")
expect(file_read(first.managed.record_path)).to_equal(poisoned)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### reopens the saved immutable inventory pointer after CURRENT advances

- setup: prepare a real tiny checkout and exact task input context
- capture: call the actual compiler authority and V1 snapshot adapter
   - Expected: file_read(first.adapter.legacy.snapshot_root + "/src/main.spl") equals `fn main(): 1\n`
   - Expected: first.bindings["compile"].source_only is true
- exercise: advance CURRENT and reopen the persisted session
   - Expected: advanced.valid is true
   - Expected: advanced.digest == original_pointer is false
- assert: retain the exact original source subject and raw pointer binding
   - Expected: reopened.adapter.snapshot.snapshot_id equals `first.adapter.snapshot.snapshot_id`
   - Expected: reopened.record_payload equals `first.record_payload`
   - Expected: reopened.adapter.source_inventory_digest equals `"sha256_" + original_pointer`
   - Expected: build_runner_scv_task_error_v1(Some(reopened), run.tasks[0], config.source_root) equals ``
   - Expected: build_runner_scv_task_error_v1(Some(reopened), retry, config.source_root) equals ``
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("setup: prepare a real tiny checkout and exact task input context")
val (root, run, config, plan) = setup_scv_source_session_fixture()
step("capture: call the actual compiler authority and V1 snapshot adapter")
val first = build_runner_scv_session_open_v1(run, config, plan, false).unwrap().unwrap()
expect(file_read(first.adapter.legacy.snapshot_root + "/src/main.spl")).to_equal("fn main(): 1\n")
expect(first.bindings["compile"].source_only).to_equal(true)
val cache = config.source_root + "/build/scv"
val original_pointer = compile_source_inventory_read_current_v1(cache).digest
step("exercise: advance CURRENT and reopen the persisted session")
val advanced = compile_source_inventory_apply_and_publish_v1(cache,
    [compile_source_inventory_git_event_v1("create", "src/new.spl", "fn added(): 2\n")])
expect(advanced.valid).to_equal(true)
expect(advanced.digest == original_pointer).to_equal(false)
val reopened = build_runner_scv_session_open_v1(run, config, plan, true).unwrap().unwrap()
step("assert: retain the exact original source subject and raw pointer binding")
expect(reopened.adapter.snapshot.snapshot_id).to_equal(first.adapter.snapshot.snapshot_id)
expect(reopened.record_payload).to_equal(first.record_payload)
expect(reopened.adapter.source_inventory_digest).to_equal("sha256_" + original_pointer)
expect(build_runner_scv_task_error_v1(Some(reopened), run.tasks[0], config.source_root)).to_equal("")
var retry = run.tasks[0]
retry.attempt = 2
expect(build_runner_scv_task_error_v1(Some(reopened), retry, config.source_root)).to_equal("")
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### refuses a changed plan omitted mode changed task and tampered session record

- Capture one real source session
   - Text capture: after_step
- Attempt changed inputs against the retained source session
   - Expected: r_empty_plan.is_err() is true
   - Expected: file_atomic_write(plan, setup_scv_cli_plan_v1().replace("cold_init: false", "cold_init: true")) is true
   - Expected: r_cold_plan.is_err() is true
   - Expected: r_drift equals `scv-task-identity-drift`
- Verify source-only record cannot be edited into artifact authority
   - Expected: file_atomic_write(session.record_path, session.record_payload.replace("full_artifact_authorized: false", "full_artifact_authorized: true")) is true
   - Expected: r_tampered equals `scv-session-binding-changed`
   - Expected: compare_evidence(trace_to_evidence(trace, "scv-source-session-refusal-v1"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-SOURCE-SESSION-03
# @manual_section Negative Refusal Boundaries
# @manual: show
# @troubleshooting(scv-task-identity-drift) Re-open the session when task toolchain digests change.
# @troubleshooting(scv-session-binding-changed) Discard any locally modified scv-session.sdn and capture cleanly.
step("Capture one real source session")
val (root, run, config, plan) = setup_scv_source_session_fixture()
val session = build_runner_scv_session_open_v1(run, config, plan, false).unwrap().unwrap()
step("Attempt changed inputs against the retained source session")
val r_empty_plan = build_runner_scv_session_open_v1(run, config, "", true)
expect(r_empty_plan.is_err()).to_equal(true)
expect(file_atomic_write(plan, setup_scv_cli_plan_v1().replace("cold_init: false", "cold_init: true"))).to_equal(true)
val r_cold_plan = build_runner_scv_session_open_v1(run, config, plan, true)
expect(r_cold_plan.is_err()).to_equal(true)
var changed = run.tasks[0]
changed.toolchain_digest = sha256_text("different toolchain")
val r_drift = build_runner_scv_task_error_v1(Some(session), changed, config.source_root)
expect(r_drift).to_equal("scv-task-identity-drift")
step("Verify source-only record cannot be edited into artifact authority")
expect(file_atomic_write(session.record_path, session.record_payload.replace("full_artifact_authorized: false", "full_artifact_authorized: true"))).to_equal(true)
val r_tampered = build_runner_scv_task_error_v1(Some(session), run.tasks[0], config.source_root)
expect(r_tampered).to_equal("scv-session-binding-changed")
val trace = protocol_trace("scv-source-session", "sess-1", [
    protocol_frame(0, ProtocolDirection.client_to_server, "sess-1", "s-1", "OPEN /session HTTP/1.1\r\nX-Check: negative\r\n\r\nverify", "scv-source-session-refusal-v1"),
    protocol_frame(1, ProtocolDirection.server_to_client, "sess-1", "s-1", "HTTP/1.1 409 Conflict\r\nX-Drift: {r_drift}\r\nX-Tampered: {r_tampered}\r\n\r\nempty_plan_err={r_empty_plan.is_err()};cold_plan_err={r_cold_plan.is_err()}", "scv-source-session-refusal-v1")
])
val oracle = oracle_spec("scv-source-session-refusal-v1", [
    check_exact("request.start_line", "OPEN /session HTTP/1.1"),
    check_exact("request.headers.x-check", "negative"),
    check_exact("request.body.lines", "verify"),
    check_exact("response.start_line", "HTTP/1.1 409 Conflict"),
    check_exact("response.status", "409"),
    check_exact("response.headers.x-drift", "scv-task-identity-drift"),
    check_exact("response.headers.x-tampered", "scv-session-binding-changed"),
    check_exact("response.body.lines", "empty_plan_err=true;cold_plan_err=true")
])
expect(compare_evidence(trace_to_evidence(trace, "scv-source-session-refusal-v1"), oracle).status).to_equal(EvidenceStatus.passed)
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
- **Plan:** `doc/03_plan/sys_test/scv_buildrunner_gateway_phase3_2026-10-27.md`
- **Design:** `doc/05_design/scv_full_phase2_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
