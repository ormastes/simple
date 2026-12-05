# SCV Verified Host Operations V1 Specification

> SCV host operations V1 (`verified_host_operations_v1.spl`) verify source path containment, regular no-follow file admission, SHA-256 content identity, and atomic staged publication. `scv_host_capture_read_v1` admits source bytes into the immutable SCV chunk store, while `scv_host_copy_v1`, `scv_host_move_v1`, and `scv_host_delete_v1` perform staged, SHA-256-verified mutations with no-clobber refusal by default, explicit `--overwrite` opt-in, and pre-delete quarantine archiving.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Verified Host Operations V1 Specification

SCV host operations V1 (`verified_host_operations_v1.spl`) verify source path containment, regular no-follow file admission, SHA-256 content identity, and atomic staged publication. `scv_host_capture_read_v1` admits source bytes into the immutable SCV chunk store, while `scv_host_copy_v1`, `scv_host_move_v1`, and `scv_host_delete_v1` perform staged, SHA-256-verified mutations with no-clobber refusal by default, explicit `--overwrite` opt-in, and pre-delete quarantine archiving.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md |
| Design | doc/05_design/scv_workspace_restore_mutation_owner.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_verified_host_operations_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV host operations V1 (`verified_host_operations_v1.spl`) verify source path
containment, regular no-follow file admission, SHA-256 content identity, and
atomic staged publication. `scv_host_capture_read_v1` admits source bytes into
the immutable SCV chunk store, while `scv_host_copy_v1`, `scv_host_move_v1`,
and `scv_host_delete_v1` perform staged, SHA-256-verified mutations with
no-clobber refusal by default, explicit `--overwrite` opt-in, and pre-delete
quarantine archiving.

**Requirements:** doc/02_requirements/feature/scv_full_phase2_2026-10-27.md
**Plan:** doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md
**Design:** doc/05_design/scv_workspace_restore_mutation_owner.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val cap = scv_host_capture_read_v1(root, "source.bin")
val cp = scv_host_copy_v1(root, "op-1", "source.bin", "dest.bin")
val mv = scv_host_move_v1(root, "op-2", "dest.bin", "moved.bin")
val del = scv_host_delete_v1(root, "op-3", "moved.bin")
```

## Verification and Troubleshooting

- All scenarios isolate workspaces via `secure_temp_dir(get_temp_dir(), ...)` and
  verify content-addressed chunk files and mutated destinations with `capture_file`
  and closed `oracle_spec` assertions.
- If `scv_host_capture_read_v1` fails on Windows for a fresh chunk, ensure
  `_host_entry_exists_v1` handles `PATH_ENTRY_INDETERMINATE` properly.

## Scenarios

### SCV verified host operations V1

#### captures exact source bytes into an immutable SCV chunk

_Requirements: `REQ-SCV-HOST-CAPTURE-01`_

- Write binary source bytes and run scv_host_capture_read_v1
   - Binary capture: after_step
- Verify receipt status, chunk path readback, and non-durability disclosure
   - Binary capture: after_step
   - Evidence: binary artifact verified by 2 expected checks
   - Expected: file_read_bytes("{root}/source.bin") equals `bytes`
   - Expected: file_read_bytes(scv_chunk_path(root, receipt.object_id)) equals `bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write binary source bytes and run scv_host_capture_read_v1")
val root = host_ops_test_root_v1()
val bytes: [u8] = [0u8, 255u8, 10u8, 128u8]
file_write_bytes("{root}/source.bin", bytes)
val receipt = scv_host_capture_read_v1(root, "source.bin")

step("Verify receipt status, chunk path readback, and non-durability disclosure")
val ev = canonical_evidence("scv_host_capture", "scv.host.capture", [
    evidence_node_at("scv.host.capture.status", receipt.status, 0),
    evidence_node_at("scv.host.capture.byte_count", "{receipt.byte_count}", 1),
    evidence_node_at("scv.host.capture.sha_match", if receipt.before_sha256 == receipt.after_sha256: "true" else: "false", 2),
    evidence_node_at("scv.host.capture.detail_honest", if receipt.detail.contains("durability_not_claimed"): "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("scv.host.capture", [
    check_exact("scv.host.capture.status", "captured_not_durable"),
    check_exact("scv.host.capture.byte_count", "4"),
    check_exact("scv.host.capture.sha_match", "true"),
    check_exact("scv.host.capture.detail_honest", "true")
])).status).to_equal(EvidenceStatus.passed)
expect(file_read_bytes("{root}/source.bin")).to_equal(bytes)
expect(file_read_bytes(scv_chunk_path(root, receipt.object_id))).to_equal(bytes)
dir_remove_all(root)
```

</details>

#### formats the bounded capture result through the command adapter

_Requirements: `REQ-SCV-HOST-CAPTURE-01`_

- Invoke scv_host_capture_command_v1 and inspect SDN receipt fields
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: output contains `status: "captured_not_durable"`
   - Expected: output contains `bytes: 2`
   - Expected: output contains `journal_claim: false`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke scv_host_capture_command_v1 and inspect SDN receipt fields")
val root = host_ops_test_root_v1()
file_write_bytes("{root}/source.bin", [70u8, 71u8])
val output = scv_host_capture_command_v1(root, ["host-capture", "source.bin"])
expect(output.contains("status: \"captured_not_durable\"")).to_equal(true)
expect(output.contains("bytes: 2")).to_equal(true)
expect(output.contains("journal_claim: false")).to_equal(true)
dir_remove_all(root)
```

</details>

#### returns the same content identity when the capture is repeated

_Requirements: `REQ-SCV-HOST-CAPTURE-02`_

- Capture the same binary file twice and confirm identical object_id
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: first.status equals `captured_not_durable`
   - Expected: second.status equals `captured_not_durable`
   - Expected: first.object_id equals `second.object_id`
   - Expected: file_read_bytes(scv_chunk_path(root, second.object_id)) equals `bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Capture the same binary file twice and confirm identical object_id")
val root = host_ops_test_root_v1()
val bytes: [u8] = [65u8, 0u8, 66u8]
file_write_bytes("{root}/source.bin", bytes)
val first = scv_host_capture_read_v1(root, "source.bin")
val second = scv_host_capture_read_v1(root, "source.bin")
expect(first.status).to_equal("captured_not_durable")
expect(second.status).to_equal("captured_not_durable")
expect(first.object_id).to_equal(second.object_id)
expect(file_read_bytes(scv_chunk_path(root, second.object_id))).to_equal(bytes)
dir_remove_all(root)
```

</details>

#### fails closed when the content store path has not been prepared

_Requirements: `REQ-SCV-HOST-CAPTURE-06`_

- Invoke scv_host_capture_read_v1 without objects/chunks directory
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: receipt.status equals `failed`
   - Expected: file_read_bytes("{root}/source.bin") equals `bytes`
   - Expected: file_exists("{root}/.scv/objects/chunks") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke scv_host_capture_read_v1 without objects/chunks directory")
val root = secure_temp_dir(get_temp_dir(), "scv-host-store-absent-v1-").unwrap()
dir_create("{root}/.scv", true)
file_write("{root}/.scv/HEAD_OP", "test-operation\n")
val bytes: [u8] = [4u8, 5u8, 6u8]
file_write_bytes("{root}/source.bin", bytes)
val receipt = scv_host_capture_read_v1(root, "source.bin")
expect(receipt.status).to_equal("failed")
expect(file_read_bytes("{root}/source.bin")).to_equal(bytes)
expect(file_exists("{root}/.scv/objects/chunks")).to_equal(false)
dir_remove_all(root)
```

</details>

#### rejects a corrupt preexisting content-addressed chunk

_Requirements: `REQ-SCV-HOST-CAPTURE-07`_

- Pre-seed target chunk path with mismatched bytes and verify capture refuses
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: receipt.status equals `capture_write_failed`
   - Expected: file_read_bytes("{root}/source.bin") equals `source`
   - Expected: file_read_bytes(scv_chunk_path(root, id)) equals `wrong`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pre-seed target chunk path with mismatched bytes and verify capture refuses")
val root = host_ops_test_root_v1()
val source: [u8] = [20u8, 21u8, 22u8]
val wrong: [u8] = [23u8, 24u8, 25u8]
file_write_bytes("{root}/source.bin", source)
val id = scv_content_id_for_u8(source)
file_write_bytes(scv_chunk_path(root, id), wrong)
val receipt = scv_host_capture_read_v1(root, "source.bin")
expect(receipt.status).to_equal("capture_write_failed")
expect(file_read_bytes("{root}/source.bin")).to_equal(source)
expect(file_read_bytes(scv_chunk_path(root, id))).to_equal(wrong)
dir_remove_all(root)
```

</details>

#### executes verified copy, refuses clobber by default, and allows explicit overwrite

_Requirements: `REQ-SCV-HOST-CAPTURE-03`_

- Copy source.bin to fresh sub/copy.bin and verify SHA-256 parity
   - Binary capture: after_step
   - Evidence: binary artifact verified by 3 expected checks
   - Expected: ok_cp.status equals `completed`
   - Expected: ok_cp.after_sha256 equals `ok_cp.before_sha256`
   - Expected: file_read_bytes("{root}/sub/copy.bin") equals `source`
- Refuse clobber on existing destination.bin, then allow explicit overwrite
   - Binary capture: after_step
   - Evidence: binary artifact verified by 4 expected checks
   - Expected: clobber.status equals `refused_clobber`
   - Expected: file_read_bytes("{root}/destination.bin") equals `existing`
   - Expected: overwrite_cp.status equals `completed`
   - Expected: file_read_bytes("{root}/destination.bin") equals `source`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Copy source.bin to fresh sub/copy.bin and verify SHA-256 parity")
val root = host_ops_test_root_v1()
val source: [u8] = [1u8, 2u8, 3u8]
val existing: [u8] = [9u8, 8u8, 7u8]
file_write_bytes("{root}/source.bin", source)
file_write_bytes("{root}/destination.bin", existing)

val ok_cp = scv_host_copy_v1(root, "copy-ok", "source.bin", "sub/copy.bin")
expect(ok_cp.status).to_equal("completed")
expect(ok_cp.after_sha256).to_equal(ok_cp.before_sha256)
expect(file_read_bytes("{root}/sub/copy.bin")).to_equal(source)

step("Refuse clobber on existing destination.bin, then allow explicit overwrite")
val clobber = scv_host_copy_v1(root, "copy-clobber", "source.bin", "destination.bin")
expect(clobber.status).to_equal("refused_clobber")
expect(file_read_bytes("{root}/destination.bin")).to_equal(existing)

val overwrite_cp = scv_host_copy_with_options_v1(root, "copy-ow", "source.bin", "destination.bin", true)
expect(overwrite_cp.status).to_equal("completed")
expect(file_read_bytes("{root}/destination.bin")).to_equal(source)
dir_remove_all(root)
```

</details>

#### executes verified move with clobber refusal and archives bytes before delete

_Requirements: `REQ-SCV-HOST-CAPTURE-04`_

- Move source.bin to moved.bin, refuse clobber on existing file, and quarantine-delete moved.bin
   - Binary capture: after_step
   - Evidence: binary artifact verified by 6 expected checks
   - Expected: clobber_mv.status equals `refused_clobber`
   - Expected: file_read_bytes("{root}/blocker.bin") equals `blocker`
   - Expected: moved.status equals `completed`
   - Expected: file_exists("{root}/source.bin") is false
   - Expected: file_read_bytes("{root}/moved.bin") equals `bytes`
   - Expected: file_read_bytes(deleted.archive_path) equals `bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Move source.bin to moved.bin, refuse clobber on existing file, and quarantine-delete moved.bin")
val root = host_ops_test_root_v1()
val bytes: [u8] = [0u8, 13u8, 255u8, 42u8]
val blocker: [u8] = [55u8]
file_write_bytes("{root}/source.bin", bytes)
file_write_bytes("{root}/blocker.bin", blocker)

val clobber_mv = scv_host_move_v1(root, "move-clobber", "source.bin", "blocker.bin")
expect(clobber_mv.status).to_equal("refused_clobber")
expect(file_read_bytes("{root}/blocker.bin")).to_equal(blocker)

val moved = scv_host_move_v1(root, "move-1", "source.bin", "moved.bin")
expect(moved.status).to_equal("completed")
expect(file_exists("{root}/source.bin")).to_equal(false)
expect(file_read_bytes("{root}/moved.bin")).to_equal(bytes)

val deleted = scv_host_delete_v1(root, "delete-1", "moved.bin")
val ev = canonical_evidence("scv_host_del", "scv.host.delete", [
    evidence_node_at("scv.host.delete.status", deleted.status, 0),
    evidence_node_at("scv.host.delete.target_removed", if not file_exists("{root}/moved.bin"): "true" else: "false", 1),
    evidence_node_at("scv.host.delete.archive_exists", if deleted.archive_path != "" and file_exists(deleted.archive_path): "true" else: "false", 2),
    evidence_node_at("scv.host.delete.sdn_has_kind", if scv_host_receipt_to_sdn_v1(deleted).contains("kind: \"delete\""): "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("scv.host.delete", [
    check_exact("scv.host.delete.status", "completed"),
    check_exact("scv.host.delete.target_removed", "true"),
    check_exact("scv.host.delete.archive_exists", "true"),
    check_exact("scv.host.delete.sdn_has_kind", "true")
])).status).to_equal(EvidenceStatus.passed)
expect(file_read_bytes(deleted.archive_path)).to_equal(bytes)
dir_remove_all(root)
```

</details>

#### rejects path escape before reading or writing any external path

_Requirements: `REQ-SCV-HOST-CAPTURE-05`_

- Attempt capture and copy with parent traversal path and verify immediate refusal
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: cap_esc.status equals `failed`
   - Expected: cap_esc.object_id equals ``
   - Expected: cp_esc.status equals `failed`
   - Expected: file_exists("{root}/.scv/journal/events.log") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Attempt capture and copy with parent traversal path and verify immediate refusal")
val root = host_ops_test_root_v1()
val cap_esc = scv_host_capture_read_v1(root, "../outside")
val cp_esc = scv_host_copy_v1(root, "op-esc", "../outside", "dest.bin")
expect(cap_esc.status).to_equal("failed")
expect(cap_esc.object_id).to_equal("")
expect(cp_esc.status).to_equal("failed")
expect(file_exists("{root}/.scv/journal/events.log")).to_equal(false)
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md`
- **Design:** `doc/05_design/scv_workspace_restore_mutation_owner.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
