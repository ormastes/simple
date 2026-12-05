# SCV Workspace Restore Mutation Owner V1 Acceptance

> The SCV workspace restore mutation owner (`restore_mutation_owner_v1.spl`) provides durable staged and quarantined workspace restoration with deterministic crash recovery across `MUT-01` through `MUT-08`. Every workspace mutation writes a durable transaction journal under `.scv/restore-txn/<txn_id>.sdn` before touching tracked files, moves overwritten or deleted files into a transaction-scoped quarantine directory with SHA-256 verification, swaps pre-staged replacements into place, and rolls back interrupted or conflicting transactions via `scv_restore_recover_v1`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Workspace Restore Mutation Owner V1 Acceptance

The SCV workspace restore mutation owner (`restore_mutation_owner_v1.spl`) provides durable staged and quarantined workspace restoration with deterministic crash recovery across `MUT-01` through `MUT-08`. Every workspace mutation writes a durable transaction journal under `.scv/restore-txn/<txn_id>.sdn` before touching tracked files, moves overwritten or deleted files into a transaction-scoped quarantine directory with SHA-256 verification, swaps pre-staged replacements into place, and rolls back interrupted or conflicting transactions via `scv_restore_recover_v1`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/sys_test/scv_workspace_restore_mutation_owner.md |
| Design | doc/05_design/scv_workspace_restore_mutation_owner.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_restore_mutation_owner_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The SCV workspace restore mutation owner (`restore_mutation_owner_v1.spl`) provides
durable staged and quarantined workspace restoration with deterministic crash
recovery across `MUT-01` through `MUT-08`. Every workspace mutation writes a
durable transaction journal under `.scv/restore-txn/<txn_id>.sdn` before touching
tracked files, moves overwritten or deleted files into a transaction-scoped
quarantine directory with SHA-256 verification, swaps pre-staged replacements
into place, and rolls back interrupted or conflicting transactions via
`scv_restore_recover_v1`.

**Requirements:** doc/02_requirements/feature/scv_full_phase2_2026-10-27.md
**Plan:** doc/03_plan/sys_test/scv_workspace_restore_mutation_owner.md
**Design:** doc/05_design/scv_workspace_restore_mutation_owner.md
**Research:** doc/01_research/app/tools/scv.md

## Syntax

Preflight, execute atomic restore, and recover interrupted transactions through
the public SCV CLI dispatch or library entrypoints:

```text
scv restore --preflight <op_id>
scv restore --atomic <op_id>
scv restore --atomic --commit <commit_id>
scv restore --recover
```

## Examples

```simple
val pf = scv_restore_preflight(root, op1)
val res = scv_restore_execute_atomic_v1(root, op1)
val rec = scv_restore_recover_v1(root)
```

## Verification and Troubleshooting

Every scenario executes against a real repository created under `get_temp_dir()`
via `secure_temp_dir` and validates restored file bytes, SHA-256 digests, and
journal states through `capture_file`, `file_capture_to_evidence`, and closed
`oracle_spec` comparisons.

- If `MUT-05` reports missing link support on Windows, directory junctions are
  used because Windows allows directory junctions without elevated privileges.
- If `scv_restore_execute_atomic_v1` returns `ERROR pending restore transaction exists`,
  run `scv_restore_recover_v1(root)` to finalize rollback and inspect quarantine.

## Scenarios

### SCV restore mutation owner V1 acceptance (MUT-01..MUT-08)

#### recovers cleanly from a prepared journal before any rename occurs MUT-01

_Requirements: `REQ-SCV-RESTORE-MUT-01`_

- Create a repository with two snapshots and write a prepared journal before rename
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write("{root}/a.txt", "base-v1\n") is true
   - Expected: file_write("{root}/a.txt", "live-v2\n") is true
   - Expected: dir_create("{root}/.scv/restore-txn/txn_mut01/quarantine", true) is true
- Run scv_restore_recover_v1 and capture workspace evidence
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: rec equals `OK restore recovered 1 transaction(s)\n`
   - Expected: cmp.status equals `EvidenceStatus.passed`
   - Expected: scv_current_op(root) equals `op2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a repository with two snapshots and write a prepared journal before rename")
val root = _mut_repo("mut01")
expect(file_write("{root}/a.txt", "base-v1\n")).to_equal(true)
val (c1, op1) = _mut_commit(root, "", [("a.txt", "base-v1\n")])
expect(file_write("{root}/a.txt", "live-v2\n")).to_equal(true)
val (c2, op2) = _mut_commit(root, c1, [("a.txt", "live-v2\n")])
val new_sha = sha256_u8_fast_hex("base-v1\n".bytes())
val old_sha = sha256_u8_fast_hex("live-v2\n".bytes())
expect(dir_create("{root}/.scv/restore-txn/txn_mut01/quarantine", true)).to_equal(true)
val jpath = _mut_write_journal(root, "txn_mut01", "prepared", op1, c1, "{op2}%0A", "default: {c2}%0A",
    ["overwrite|a.txt|q_0.blob|{old_sha}|s_0.blob|{new_sha}"])

step("Run scv_restore_recover_v1 and capture workspace evidence")
val rec = scv_restore_recover_v1(root)
val cap = capture_file("{root}/a.txt")
val ev = file_capture_to_evidence(cap, "mut01.file")
val spec = oracle_spec("mut01.file", [
    check_exact("mut01.file.path", "{root}/a.txt"),
    check_exact("mut01.file.exists", "true"),
    check_exact("mut01.file.size_bytes", "8"),
    check_exact("mut01.file.sha256", sha256_text("live-v2\n"))
])
val cmp = compare_evidence(ev, spec)
expect(rec).to_equal("OK restore recovered 1 transaction(s)\n")
expect(cmp.status).to_equal(EvidenceStatus.passed)
expect(file_read(jpath)).to_contain("state: rolled_back\n")
expect(scv_current_op(root)).to_equal(op2)
dir_remove_all(root)
```

</details>

#### recovers quarantined files back to workspace after mid-quarantine interruption MUT-02

_Requirements: `REQ-SCV-RESTORE-MUT-02`_

- Stage an interrupted quarantining transaction with one quarantined file and one untouched file
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: file_write("{root}/a.txt", "orig-a\n") is true
   - Expected: file_write("{root}/b.txt", "orig-b\n") is true
   - Expected: dir_create(q_dir, true) is true
   - Expected: file_delete("{root}/a.txt") is true
   - Expected: file_write("{q_dir}/q_0.blob", "orig-a\n") is true
- Recover the interrupted transaction and verify both files via closed evidence oracle
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: rec equals `OK restore recovered 1 transaction(s)\n`
   - Expected: scv_restore_recover_v1(root) equals `OK restore recovery clean\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Stage an interrupted quarantining transaction with one quarantined file and one untouched file")
val root = _mut_repo("mut02")
expect(file_write("{root}/a.txt", "orig-a\n")).to_equal(true)
expect(file_write("{root}/b.txt", "orig-b\n")).to_equal(true)
val (c1, op1) = _mut_commit(root, "", [("a.txt", "target-a\n")])
val (c2, op2) = _mut_commit(root, c1, [("a.txt", "orig-a\n"), ("b.txt", "orig-b\n")])
val q_dir = "{root}/.scv/restore-txn/txn_mut02/quarantine"
expect(dir_create(q_dir, true)).to_equal(true)
val sha_a = sha256_u8_fast_hex("orig-a\n".bytes())
val sha_b = sha256_u8_fast_hex("orig-b\n".bytes())
val sha_ta = sha256_u8_fast_hex("target-a\n".bytes())
expect(file_delete("{root}/a.txt")).to_equal(true)
expect(file_write("{q_dir}/q_0.blob", "orig-a\n")).to_equal(true)
_mut_write_journal(root, "txn_mut02", "quarantining", op1, c1, "{op2}%0A", "default: {c2}%0A",
    ["overwrite|a.txt|q_0.blob|{sha_a}|s_0.blob|{sha_ta}",
     "delete|b.txt|q_1.blob|{sha_b}||"])

step("Recover the interrupted transaction and verify both files via closed evidence oracle")
val rec = scv_restore_recover_v1(root)
expect(rec).to_equal("OK restore recovered 1 transaction(s)\n")
val ev_a = file_capture_to_evidence(capture_file("{root}/a.txt"), "mut02.a")
val ev_b = file_capture_to_evidence(capture_file("{root}/b.txt"), "mut02.b")
expect(compare_evidence(ev_a, oracle_spec("mut02.a", [
    check_exact("mut02.a.path", "{root}/a.txt"),
    check_exact("mut02.a.exists", "true"),
    check_exact("mut02.a.size_bytes", "7"),
    check_exact("mut02.a.sha256", sha256_text("orig-a\n"))
])).status).to_equal(EvidenceStatus.passed)
expect(compare_evidence(ev_b, oracle_spec("mut02.b", [
    check_exact("mut02.b.path", "{root}/b.txt"),
    check_exact("mut02.b.exists", "true"),
    check_exact("mut02.b.size_bytes", "7"),
    check_exact("mut02.b.sha256", sha256_text("orig-b\n"))
])).status).to_equal(EvidenceStatus.passed)
expect(scv_restore_recover_v1(root)).to_equal("OK restore recovery clean\n")
dir_remove_all(root)
```

</details>

#### rolls back swapped replacements and restores metadata on interrupted publishing MUT-03

_Requirements: `REQ-SCV-RESTORE-MUT-03`_

- Simulate an interrupted publishing state after replacement swap and partial HEAD mutation
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: file_write("{root}/keep.txt", "before-keep\n") is true
   - Expected: dir_create(q_dir, true) is true
   - Expected: file_write("{q_dir}/q_0.blob", "before-keep\n") is true
   - Expected: file_write("{root}/keep.txt", "new-keep\n") is true
   - Expected: file_write("{root}/created.txt", "new-created\n") is true
   - Expected: file_write("{root}/.scv/HEAD_OP", "{op1}\n") is true
- Refuse new atomic restore while pending, then recover to original head and files
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: scv_dispatch_main_args(root, ["restore", "--recover"]) equals `0`
   - Expected: scv_current_op(root) equals `op2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Simulate an interrupted publishing state after replacement swap and partial HEAD mutation")
val root = _mut_repo("mut03")
expect(file_write("{root}/keep.txt", "before-keep\n")).to_equal(true)
val (c1, op1) = _mut_commit(root, "", [("keep.txt", "new-keep\n"), ("created.txt", "new-created\n")])
val (c2, op2) = _mut_commit(root, c1, [("keep.txt", "before-keep\n")])
val q_dir = "{root}/.scv/restore-txn/txn_mut03/quarantine"
expect(dir_create(q_dir, true)).to_equal(true)
expect(file_write("{q_dir}/q_0.blob", "before-keep\n")).to_equal(true)
expect(file_write("{root}/keep.txt", "new-keep\n")).to_equal(true)
expect(file_write("{root}/created.txt", "new-created\n")).to_equal(true)
expect(file_write("{root}/.scv/HEAD_OP", "{op1}\n")).to_equal(true)
val old_sha = sha256_u8_fast_hex("before-keep\n".bytes())
val new_sha = sha256_u8_fast_hex("new-keep\n".bytes())
val created_sha = sha256_u8_fast_hex("new-created\n".bytes())
_mut_write_journal(root, "txn_mut03", "publishing", op1, c1, "{op2}%0A", "default: {c2}%0A",
    ["overwrite|keep.txt|q_0.blob|{old_sha}|s_0.blob|{new_sha}",
     "create|created.txt|||s_1.blob|{created_sha}"])

step("Refuse new atomic restore while pending, then recover to original head and files")
expect(scv_restore_execute_atomic_v1(root, op1)).to_contain("ERROR pending restore transaction exists: txn_mut03")
expect(scv_dispatch_main_args(root, ["restore", "--recover"])).to_equal(0)
expect(scv_current_op(root)).to_equal(op2)
expect(compare_evidence(file_capture_to_evidence(capture_file("{root}/keep.txt"), "mut03.keep"), oracle_spec("mut03.keep", [
    check_exact("mut03.keep.path", "{root}/keep.txt"),
    check_exact("mut03.keep.exists", "true"),
    check_exact("mut03.keep.size_bytes", "12"),
    check_exact("mut03.keep.sha256", sha256_text("before-keep\n"))
])).status).to_equal(EvidenceStatus.passed)
expect(compare_evidence(file_capture_to_evidence(capture_file("{root}/created.txt"), "mut03.created"), oracle_spec("mut03.created", [
    check_exact("mut03.created.path", "{root}/created.txt"),
    check_exact("mut03.created.exists", "false"),
    check_exact("mut03.created.size_bytes", "0"),
    check_exact("mut03.created.sha256", "")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### executes full atomic restore across CLI dispatch and verifies staged-journal-v1 contract MUT-04

_Requirements: `REQ-SCV-RESTORE-MUT-04`_

- Create two workspace commits and verify preflight metadata before atomic execution
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write("{root}/a.txt", "alpha-1\n") is true
   - Expected: file_write("{root}/a.txt", "alpha-2\n") is true
   - Expected: file_write("{root}/extra.txt", "remove-me\n") is true
- Execute scv restore --atomic and verify restored file, removed extra, and clean recovery
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: scv_dispatch_main_args(root, ["restore", "--atomic", op1]) equals `0`
   - Expected: scv_current_op(root) equals `op1`
   - Expected: file_exists("{root}/extra.txt") is false
   - Expected: scv_restore_recover_v1(root) equals `OK restore recovery clean\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create two workspace commits and verify preflight metadata before atomic execution")
val root = _mut_repo("mut04")
expect(file_write("{root}/a.txt", "alpha-1\n")).to_equal(true)
val (c1, op1) = _mut_commit(root, "", [("a.txt", "alpha-1\n")])
expect(file_write("{root}/a.txt", "alpha-2\n")).to_equal(true)
expect(file_write("{root}/extra.txt", "remove-me\n")).to_equal(true)
_mut_commit(root, c1, [("a.txt", "alpha-2\n"), ("extra.txt", "remove-me\n")])

val pf = scv_restore_preflight(root, op1)
val pf_ev = canonical_evidence("scv_preflight", "mut04.preflight", [
    evidence_node_at("mut04.preflight.complete", if pf.contains("preflight complete"): "true" else: "false", 0),
    evidence_node_at("mut04.preflight.mutation", if pf.contains("mutation=staged-journal-v1"): "staged-journal-v1" else: "other", 1),
    evidence_node_at("mut04.preflight.recovery", if pf.contains("recovery=supported"): "supported" else: "other", 2)
])
expect(compare_evidence(pf_ev, oracle_spec("mut04.preflight", [
    check_exact("mut04.preflight.complete", "true"),
    check_exact("mut04.preflight.mutation", "staged-journal-v1"),
    check_exact("mut04.preflight.recovery", "supported")
])).status).to_equal(EvidenceStatus.passed)

step("Execute scv restore --atomic and verify restored file, removed extra, and clean recovery")
expect(scv_dispatch_main_args(root, ["restore", "--atomic", op1])).to_equal(0)
expect(scv_current_op(root)).to_equal(op1)
expect(compare_evidence(file_capture_to_evidence(capture_file("{root}/a.txt"), "mut04.a"), oracle_spec("mut04.a", [
    check_exact("mut04.a.path", "{root}/a.txt"),
    check_exact("mut04.a.exists", "true"),
    check_exact("mut04.a.size_bytes", "8"),
    check_exact("mut04.a.sha256", sha256_text("alpha-1\n"))
])).status).to_equal(EvidenceStatus.passed)
expect(file_exists("{root}/extra.txt")).to_equal(false)
expect(scv_restore_recover_v1(root)).to_equal("OK restore recovery clean\n")
dir_remove_all(root)
```

</details>

#### refuses path traversal and reparse/symlink parent containment escapes without touching external paths MUT-05

_Requirements: `REQ-SCV-RESTORE-MUT-05`_

- Refuse a crafted tree containing parent traversal before mutating the worktree
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: file_write("{root}/safe.txt", "untouched\n") is true
   - Expected: file_read("{root}/safe.txt") equals `untouched\n`
- Refuse a target path beneath a directory junction/symlink pointing outside the workspace root
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: setup_item2_filesystem_link(root, outside, "{root}/linked", true) equals `0`
   - Expected: file_exists("{outside}/leaf.txt") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse a crafted tree containing parent traversal before mutating the worktree")
val root = _mut_repo("mut05")
expect(file_write("{root}/safe.txt", "untouched\n")).to_equal(true)
val (fid, chunk) = scv_write_file_object_from_bytes(root, "../outside.txt", "bad\n".bytes(), 0).unwrap()
val bad_tree = scv_write_tree_object(root, ["../outside.txt|{fid}|{chunk}|4|0"])
val bad_commit = scv_write_commit(root, "", bad_tree, scv_state_private())
val bad_op = scv_write_operation(root, scv_current_op(root), bad_commit, "escape-op")
val res_trav = scv_restore_op(root, bad_op)
expect(res_trav).to_contain("ERROR unsafe tree path: ../outside.txt")
expect(file_read("{root}/safe.txt")).to_equal("untouched\n")

step("Refuse a target path beneath a directory junction/symlink pointing outside the workspace root")
val outside = secure_temp_dir(get_temp_dir(), "scv-mut05-outside-").unwrap()
expect(setup_item2_filesystem_link(root, outside, "{root}/linked", true)).to_equal(0)
val (lfid, lchunk) = scv_write_file_object_from_bytes(root, "linked/leaf.txt", "escape\n".bytes(), 0).unwrap()
val link_tree = scv_write_tree_object(root, ["linked/leaf.txt|{lfid}|{lchunk}|7|0"])
val link_commit = scv_write_commit(root, "", link_tree, scv_state_private())
val link_op = scv_write_operation(root, scv_current_op(root), link_commit, "link-op")
val res_link = scv_restore_execute_atomic_v1(root, link_op)
expect(res_link).to_contain("ERROR unsafe target parent: linked")
expect(file_exists("{outside}/leaf.txt")).to_equal(false)
dir_remove_all(outside)
dir_remove_all(root)
```

</details>

#### refuses directory collision at destination without deleting existing directory contents MUT-06

_Requirements: `REQ-SCV-RESTORE-MUT-06`_

- Create a commit restoring a regular file at a path now occupied by a directory
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_write("{root}/item", "file-bytes\n") is true
   - Expected: file_delete("{root}/item") is true
   - Expected: dir_create("{root}/item", true) is true
   - Expected: file_write("{root}/item/inside.txt", "keep-dir\n") is true
- Verify atomic restore refuses without removing the directory or its child
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: res equals `ERROR cannot restore file: item\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a commit restoring a regular file at a path now occupied by a directory")
val root = _mut_repo("mut06")
expect(file_write("{root}/item", "file-bytes\n")).to_equal(true)
val (c1, op1) = _mut_commit(root, "", [("item", "file-bytes\n")])
expect(file_delete("{root}/item")).to_equal(true)
expect(dir_create("{root}/item", true)).to_equal(true)
expect(file_write("{root}/item/inside.txt", "keep-dir\n")).to_equal(true)

step("Verify atomic restore refuses without removing the directory or its child")
val res = scv_restore_execute_atomic_v1(root, op1)
expect(res).to_equal("ERROR cannot restore file: item\n")
expect(compare_evidence(file_capture_to_evidence(capture_file("{root}/item/inside.txt"), "mut06.inside"), oracle_spec("mut06.inside", [
    check_exact("mut06.inside.path", "{root}/item/inside.txt"),
    check_exact("mut06.inside.exists", "true"),
    check_exact("mut06.inside.size_bytes", "9"),
    check_exact("mut06.inside.sha256", sha256_text("keep-dir\n"))
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### refuses rollback overwrite when destination was modified after interruption MUT-07

_Requirements: `REQ-SCV-RESTORE-MUT-07`_

- Create a quarantined journal where the workspace destination now holds distinct user bytes
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write("{root}/doc.txt", "user-edited\n") is true
   - Expected: dir_create(q_dir, true) is true
   - Expected: file_write("{q_dir}/q_0.blob", "orig\n") is true
- Verify recovery fails closed and preserves both user-edited destination and quarantine blob
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: rec equals `ERROR recovery conflict: destination modified for doc.txt\n`
   - Expected: file_read("{root}/doc.txt") equals `user-edited\n`
   - Expected: file_read("{q_dir}/q_0.blob") equals `orig\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a quarantined journal where the workspace destination now holds distinct user bytes")
val root = _mut_repo("mut07")
expect(file_write("{root}/doc.txt", "user-edited\n")).to_equal(true)
val (c1, op1) = _mut_commit(root, "", [("doc.txt", "target\n")])
val q_dir = "{root}/.scv/restore-txn/txn_mut07/quarantine"
expect(dir_create(q_dir, true)).to_equal(true)
expect(file_write("{q_dir}/q_0.blob", "orig\n")).to_equal(true)
val old_sha = sha256_u8_fast_hex("orig\n".bytes())
val new_sha = sha256_u8_fast_hex("target\n".bytes())
_mut_write_journal(root, "txn_mut07", "swapping", op1, c1, "{op1}%0A", "default: {c1}%0A",
    ["overwrite|doc.txt|q_0.blob|{old_sha}|s_0.blob|{new_sha}"])

step("Verify recovery fails closed and preserves both user-edited destination and quarantine blob")
val rec = scv_restore_recover_v1(root)
expect(rec).to_equal("ERROR recovery conflict: destination modified for doc.txt\n")
expect(file_read("{root}/doc.txt")).to_equal("user-edited\n")
expect(file_read("{q_dir}/q_0.blob")).to_equal("orig\n")
dir_remove_all(root)
```

</details>

#### refuses rollback when quarantine blob digest does not match recorded pre-image digest MUT-08

_Requirements: `REQ-SCV-RESTORE-MUT-08`_

- Create an interrupted journal whose quarantine blob bytes were corrupted
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write("{root}/doc.txt", "target\n") is true
   - Expected: dir_create(q_dir, true) is true
   - Expected: file_write("{q_dir}/q_0.blob", "tampered-quarantine\n") is true
- Verify recovery detects quarantine digest mismatch and preserves workspace untouched
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: rec equals `ERROR quarantine digest mismatch for doc.txt in txn_mut08\n`
   - Expected: file_read("{root}/doc.txt") equals `target\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an interrupted journal whose quarantine blob bytes were corrupted")
val root = _mut_repo("mut08")
expect(file_write("{root}/doc.txt", "target\n")).to_equal(true)
val (c1, op1) = _mut_commit(root, "", [("doc.txt", "target\n")])
val q_dir = "{root}/.scv/restore-txn/txn_mut08/quarantine"
expect(dir_create(q_dir, true)).to_equal(true)
expect(file_write("{q_dir}/q_0.blob", "tampered-quarantine\n")).to_equal(true)
val expected_old_sha = sha256_u8_fast_hex("orig\n".bytes())
val new_sha = sha256_u8_fast_hex("target\n".bytes())
_mut_write_journal(root, "txn_mut08", "swapping", op1, c1, "{op1}%0A", "default: {c1}%0A",
    ["overwrite|doc.txt|q_0.blob|{expected_old_sha}|s_0.blob|{new_sha}"])

step("Verify recovery detects quarantine digest mismatch and preserves workspace untouched")
val rec = scv_restore_recover_v1(root)
expect(rec).to_equal("ERROR quarantine digest mismatch for doc.txt in txn_mut08\n")
expect(file_read("{root}/doc.txt")).to_equal("target\n")
expect(scv_restore_commit_atomic_v1(root, c1)).to_contain("ERROR pending restore transaction exists: txn_mut08")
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
- **Plan:** `doc/03_plan/sys_test/scv_workspace_restore_mutation_owner.md`
- **Design:** `doc/05_design/scv_workspace_restore_mutation_owner.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
