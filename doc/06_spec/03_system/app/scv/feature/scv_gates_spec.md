# SCV Verification Gates and Public Publication Specification

> SCV enforces explicit commit state progression before public export or filesystem remote push: `scv_public_ready` refuses commits that have not passed `test_ok`, `scv_public_export` emits and verifies publish bundles only after `public_ready`, and `scv_public_push` publishes branch refs and verifies remote integrity.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Verification Gates and Public Publication Specification

SCV enforces explicit commit state progression before public export or filesystem remote push: `scv_public_ready` refuses commits that have not passed `test_ok`, `scv_public_export` emits and verifies publish bundles only after `public_ready`, and `scv_public_push` publishes branch refs and verifies remote integrity.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/app/misc/scv.md |
| Design | doc/05_design/app/tools/scv.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_gates_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV enforces explicit commit state progression before public export or
filesystem remote push: `scv_public_ready` refuses commits that have not passed
`test_ok`, `scv_public_export` emits and verifies publish bundles only after
`public_ready`, and `scv_public_push` publishes branch refs and verifies remote
integrity.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/app/misc/scv.md
**Design:** doc/05_design/app/tools/scv.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val err = scv_public_ready(root)
val ok = scv_mark_current_state(root, scv_state_test_ok())
val ready = scv_public_ready(root)
```

## Verification and Troubleshooting

- All scenarios isolate temporary repositories under `get_temp_dir()` via
  `secure_temp_dir`, exercise `scv_dispatch_main_args` and `std.scv.*`
  owners directly, and verify emitted `publish.sdn` and `refs.sdn` files with
  `capture_file` and closed `oracle_spec` comparisons.
- If `scv_public_ready` fails unexpectedly, confirm `scv_mark_current_state`
  marked `test_ok` on the current workspace commit.

## Scenarios

### REQ-007 verification gates

#### requires test_ok before public_ready

_Requirements: `REQ-007`_

- Create an unverified snapshot and verify public-ready fails closed
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/a.txt", "ok\n") is true
- Mark commit test_ok, advance to public_ready, and confirm log state
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an unverified snapshot and verify public-ready fails closed")
val root = _gates_repo("req007")
expect(file_write("{root}/a.txt", "ok\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val bad_out = scv_public_ready(root)
val bad_code = scv_dispatch_main_args(root, ["public-ready"])

step("Mark commit test_ok, advance to public_ready, and confirm log state")
expect(scv_mark_current_state(root, scv_state_test_ok())).to_start_with("state test_ok ")
val ready_code = scv_dispatch_main_args(root, ["public-ready"])
val log_out = scv_log(root)
val ev = canonical_evidence("scv_gates", "scv.gates.state", [
    evidence_node_at("scv.gates.state.bad_err", bad_out.trim(), 0),
    evidence_node_at("scv.gates.state.bad_code", "{bad_code}", 1),
    evidence_node_at("scv.gates.state.ready_code", "{ready_code}", 2),
    evidence_node_at("scv.gates.state.log_ready", if log_out.contains("state=public_ready"): "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("scv.gates.state", [
    check_exact("scv.gates.state.bad_err", "ERROR current commit is not test_ok"),
    check_exact("scv.gates.state.bad_code", "1"),
    check_exact("scv.gates.state.ready_code", "0"),
    check_exact("scv.gates.state.log_ready", "true")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

### REQ-017 public export

#### creates publish artifacts only after public_ready

_Requirements: `REQ-017`_

- Promote commit to public_ready and export publish bundle to output directory
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/a.txt", "payload\n") is true
- Verify publish.sdn on disk via capture_file and check export contents
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Promote commit to public_ready and export publish bundle to output directory")
val root = _gates_repo("export")
val pub_dir = secure_temp_dir(get_temp_dir(), "scv-gates-pub-").unwrap()
expect(file_write("{root}/a.txt", "payload\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
expect(scv_mark_current_state(root, scv_state_test_ok())).to_start_with("state test_ok ")
expect(scv_public_ready(root)).to_start_with("state public_ready ")

val exp_out = scv_public_export(root, pub_dir, "main")
val ver_out = scv_public_export_verify(pub_dir)
val pub_sdn = file_read("{pub_dir}/publish.sdn")
val exp_fi = file_read("{pub_dir}/export.fi")

step("Verify publish.sdn on disk via capture_file and check export contents")
expect(compare_evidence(file_capture_to_evidence(capture_file("{pub_dir}/publish.sdn"), "scv.gates.pubsdn"), oracle_spec("scv.gates.pubsdn", [
    check_exact("scv.gates.pubsdn.path", "{pub_dir}/publish.sdn"),
    check_exact("scv.gates.pubsdn.exists", "true"),
    check_exact("scv.gates.pubsdn.size_bytes", "{pub_sdn.len()}"),
    check_exact("scv.gates.pubsdn.sha256", sha256_text(pub_sdn))
])).status).to_equal(EvidenceStatus.passed)
expect(exp_out).to_contain("public-export {pub_dir}")
expect(ver_out).to_contain("public-export-verify {pub_dir}")
expect(pub_sdn).to_contain("format: scv-public-export-v1")
expect(pub_sdn).to_contain("state: public_ready")
expect(exp_fi).to_contain("commit refs/heads/main")
dir_remove_all(root)
dir_remove_all(pub_dir)
```

</details>

### REQ-018 filesystem public push

#### pushes only public_ready artifacts to a filesystem remote

_Requirements: `REQ-018`_

- Push a public_ready commit to a filesystem remote and verify branch artifacts
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/a.txt", "payload\n") is true
- Verify remote refs.sdn on disk and push verification outputs
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Push a public_ready commit to a filesystem remote and verify branch artifacts")
val root = _gates_repo("push")
val remote = secure_temp_dir(get_temp_dir(), "scv-gates-remote-").unwrap()
expect(file_write("{root}/a.txt", "payload\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
expect(scv_mark_current_state(root, scv_state_test_ok())).to_start_with("state test_ok ")
expect(scv_public_ready(root)).to_start_with("state public_ready ")

val push_out = scv_public_push(root, remote, "main")
val refs_sdn = file_read("{remote}/refs.sdn")
val br_ver = scv_public_export_verify("{remote}/branches/main")
val push_ver = scv_public_push_verify(remote, "main")

step("Verify remote refs.sdn on disk and push verification outputs")
expect(compare_evidence(file_capture_to_evidence(capture_file("{remote}/refs.sdn"), "scv.gates.refs"), oracle_spec("scv.gates.refs", [
    check_exact("scv.gates.refs.path", "{remote}/refs.sdn"),
    check_exact("scv.gates.refs.exists", "true"),
    check_exact("scv.gates.refs.size_bytes", "{refs_sdn.len()}"),
    check_exact("scv.gates.refs.sha256", sha256_text(refs_sdn))
])).status).to_equal(EvidenceStatus.passed)
expect(push_out).to_contain("public-push {remote}")
expect(refs_sdn).to_contain("format: scv-remote-refs-v1")
expect(refs_sdn).to_contain("main|commit_")
expect(br_ver).to_contain("public-export-verify {remote}/branches/main")
expect(push_ver).to_contain("public-push-verify {remote}")
dir_remove_all(root)
dir_remove_all(remote)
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


## Related Documentation

- **Requirements:** `doc/02_requirements/language/tools/scv.md`
- **Plan:** `doc/03_plan/app/misc/scv.md`
- **Design:** `doc/05_design/app/tools/scv.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
