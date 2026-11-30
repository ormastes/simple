# SCV Restore Operations and Preflight Specification

> SCV restore operations validate target commits, worktree cleanliness, pending WAL state, path-shape integrity, and parent containment before mutating the workspace through `mutation=staged-journal-v1` with `recovery=supported`. Read-only preflight (`restore --check` / `scv_restore_preflight`) leaves all worktree and repository metadata untouched.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Restore Operations and Preflight Specification

SCV restore operations validate target commits, worktree cleanliness, pending WAL state, path-shape integrity, and parent containment before mutating the workspace through `mutation=staged-journal-v1` with `recovery=supported`. Read-only preflight (`restore --check` / `scv_restore_preflight`) leaves all worktree and repository metadata untouched.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/sys_test/scv_workspace_restore_mutation_owner.md |
| Design | doc/05_design/scv_workspace_restore_mutation_owner.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_restore_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV restore operations validate target commits, worktree cleanliness, pending
WAL state, path-shape integrity, and parent containment before mutating the
workspace through `mutation=staged-journal-v1` with `recovery=supported`.
Read-only preflight (`restore --check` / `scv_restore_preflight`) leaves all
worktree and repository metadata untouched.

**Requirements:** doc/02_requirements/feature/scv_full_phase2_2026-10-27.md
**Plan:** doc/03_plan/sys_test/scv_workspace_restore_mutation_owner.md
**Design:** doc/05_design/scv_workspace_restore_mutation_owner.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val check = scv_restore_preflight(root, target_op)
val restored = scv_restore_op(root, target_op)
```

## Verification and Troubleshooting

- All scenarios isolate temporary repositories via `secure_temp_dir(get_temp_dir(), ...)`,
  avoid POSIX-only `/bin/sh` and `ln -s` (using `setup_item2_filesystem_link`
  for directory junctions on Windows), and verify preserved bytes with
  `capture_file` and closed `oracle_spec` comparisons.
- If preflight reports `ERROR repository WAL pending`, inspect `.scv/journal/wal.log`
  for unresolved `BEGIN` records before retrying restore.

## Scenarios

### REQ-004 restore operation views

#### restores exact files and deletes tracked paths absent from the target tree

_Requirements: `REQ-004`_

- Create base snapshot, add b.txt in second snapshot, and restore back to base operation
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_write("{root}/a.txt", "base\n") is true
   - Expected: file_write("{root}/b.txt", "later\n") is true
   - Expected: out equals `restored 1\n`
   - Expected: file_exists("{root}/b.txt") is false
- Verify restored a.txt bytes through capture_file and closed oracle
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create base snapshot, add b.txt in second snapshot, and restore back to base operation")
val root = _restore_repo("op-view")
expect(file_write("{root}/a.txt", "base\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val base_op = scv_current_op(root)
expect(file_write("{root}/b.txt", "later\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")

val out = scv_restore_op(root, base_op)
expect(out).to_equal("restored 1\n")
expect(file_exists("{root}/b.txt")).to_equal(false)

step("Verify restored a.txt bytes through capture_file and closed oracle")
expect(compare_evidence(file_capture_to_evidence(capture_file("{root}/a.txt"), "scv.restore.a"), oracle_spec("scv.restore.a", [
    check_exact("scv.restore.a.path", "{root}/a.txt"),
    check_exact("scv.restore.a.exists", "true"),
    check_exact("scv.restore.a.size_bytes", "5"),
    check_exact("scv.restore.a.sha256", sha256_text("base\n"))
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

### SCV restore preflight

#### should validate the complete target without changing repository or worktree bytes

_Requirements: `REQ-004`_

- Create a base snapshot and a subsequent working view
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_write("{root}/a", "base bytes") is true
   - Expected: scv_init_repo(root) equals `initialized\n`
   - Expected: file_write("{root}/a", "later bytes") is true
   - Expected: file_write("{root}/b", "later file") is true
- Run preflight and CLI restore --check without publishing changes
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `before_head`
   - Expected: file_read("{root}/.scv/meta/workspaces.sdn") equals `before_workspace`
   - Expected: file_read("{root}/.scv/meta/bookmarks.sdn") equals `before_bookmarks`
   - Expected: file_read("{root}/.scv/meta/status_index.sdn") equals `before_index`
   - Expected: file_read("{root}/.scv/journal/wal.log") equals `before_wal`
   - Expected: file_read("{root}/a") equals `before_a`
   - Expected: file_read("{root}/b") equals `before_b`


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a base snapshot and a subsequent working view")
val root = secure_temp_dir(get_temp_dir(), "scv-restore-check-").unwrap()
expect(file_write("{root}/a", "base bytes")).to_equal(true)
expect(scv_init_repo(root)).to_equal("initialized\n")
expect(scv_snapshot(root)).to_start_with("snapshot ")
val target = scv_current_op(root)
expect(file_write("{root}/a", "later bytes")).to_equal(true)
expect(file_write("{root}/b", "later file")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")

val before_head = file_read("{root}/.scv/HEAD_OP")
val before_workspace = file_read("{root}/.scv/meta/workspaces.sdn")
val before_bookmarks = file_read("{root}/.scv/meta/bookmarks.sdn")
val before_index = file_read("{root}/.scv/meta/status_index.sdn")
val before_wal = file_read("{root}/.scv/journal/wal.log")
val before_a = file_read("{root}/a")
val before_b = file_read("{root}/b")

step("Run preflight and CLI restore --check without publishing changes")
val result = scv_restore_preflight(root, target)
val cli_ok = scv_dispatch_main_args(root, ["restore", "--check", target])
val cli_bad = scv_dispatch_main_args(root, ["restore", "--check", target, "extra"])

val ev = canonical_evidence("scv_preflight", "scv.restore.preflight", [
    evidence_node_at("scv.restore.preflight.complete", if result.contains("preflight complete"): "true" else: "false", 0),
    evidence_node_at("scv.restore.preflight.op_integrity", if result.contains("operation_id_integrity=unavailable"): "unavailable" else: "other", 1),
    evidence_node_at("scv.restore.preflight.mutation", if result.contains("mutation=staged-journal-v1"): "staged-journal-v1" else: "other", 2),
    evidence_node_at("scv.restore.preflight.cli_ok", "{cli_ok}", 3),
    evidence_node_at("scv.restore.preflight.cli_bad", "{cli_bad}", 4)
])
expect(compare_evidence(ev, oracle_spec("scv.restore.preflight", [
    check_exact("scv.restore.preflight.complete", "true"),
    check_exact("scv.restore.preflight.op_integrity", "unavailable"),
    check_exact("scv.restore.preflight.mutation", "staged-journal-v1"),
    check_exact("scv.restore.preflight.cli_ok", "0"),
    check_exact("scv.restore.preflight.cli_bad", "1")
])).status).to_equal(EvidenceStatus.passed)
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(before_head)
expect(file_read("{root}/.scv/meta/workspaces.sdn")).to_equal(before_workspace)
expect(file_read("{root}/.scv/meta/bookmarks.sdn")).to_equal(before_bookmarks)
expect(file_read("{root}/.scv/meta/status_index.sdn")).to_equal(before_index)
expect(file_read("{root}/.scv/journal/wal.log")).to_equal(before_wal)
expect(file_read("{root}/a")).to_equal(before_a)
expect(file_read("{root}/b")).to_equal(before_b)
dir_remove_all(root)
```

</details>

#### should reject deleting a dirty tracked file while leaving it untouched

_Requirements: `REQ-004`_

- Create tracked file b, modify it locally, and preflight target omitting b
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: file_write("{root}/a", "base") is true
   - Expected: file_write("{root}/b", "tracked before delete") is true
   - Expected: file_write("{root}/b", "unsaved user edit") is true
   - Expected: file_read("{root}/b") equals `unsaved user edit`
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `before_head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create tracked file b, modify it locally, and preflight target omitting b")
val root = _restore_repo("dirty-delete")
expect(file_write("{root}/a", "base")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val target = scv_current_op(root)
expect(file_write("{root}/b", "tracked before delete")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val before_head = file_read("{root}/.scv/HEAD_OP")
expect(file_write("{root}/b", "unsaved user edit")).to_equal(true)

val result = scv_restore_preflight(root, target)
expect(result).to_contain("ERROR dirty tracked path absent from target: b")
expect(file_read("{root}/b")).to_equal("unsaved user edit")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(before_head)
dir_remove_all(root)
```

</details>

#### should reject a changed-size tracked overwrite without replacing the file

_Requirements: `REQ-004`_

- Modify tracked file a locally with different size and check preflight refusal
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: file_write("{root}/a", "base") is true
   - Expected: file_write("{root}/a", "later tracked version") is true
   - Expected: file_write("{root}/a", "unsaved edit with a different length") is true
   - Expected: result equals `ERROR dirty tracked path: a\n`
   - Expected: file_read("{root}/a") equals `unsaved edit with a different length`
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `before_head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Modify tracked file a locally with different size and check preflight refusal")
val root = _restore_repo("dirty-overwrite")
expect(file_write("{root}/a", "base")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val target = scv_current_op(root)
expect(file_write("{root}/a", "later tracked version")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val before_head = file_read("{root}/.scv/HEAD_OP")
expect(file_write("{root}/a", "unsaved edit with a different length")).to_equal(true)

val result = scv_restore_preflight(root, target)
expect(result).to_equal("ERROR dirty tracked path: a\n")
expect(file_read("{root}/a")).to_equal("unsaved edit with a different length")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(before_head)
dir_remove_all(root)
```

</details>

#### should reject an untracked destination collision without replacing the file

_Requirements: `REQ-004`_

- Create an untracked file colliding with target path b and run preflight
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: file_write("{root}/a", "base") is true
   - Expected: file_write("{root}/b", "target bytes") is true
   - Expected: file_delete("{root}/b") is true
   - Expected: file_write("{root}/b", "untracked user data") is true
   - Expected: file_read("{root}/b") equals `untracked user data`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an untracked file colliding with target path b and run preflight")
val root = _restore_repo("untracked")
expect(file_write("{root}/a", "base")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
expect(file_write("{root}/b", "target bytes")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val target = scv_current_op(root)
expect(file_delete("{root}/b")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
expect(file_write("{root}/b", "untracked user data")).to_equal(true)

val result = scv_restore_preflight(root, target)
expect(result).to_contain("ERROR untracked target collision: b")
expect(file_read("{root}/b")).to_equal("untracked user data")
dir_remove_all(root)
```

</details>

#### should refuse an unresolved WAL without replaying or changing repository state

_Requirements: `REQ-004`_

- Write an unresolved BEGIN record to journal/wal.log and run preflight
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_write("{root}/a", "base") is true
   - Expected: file_write("{root}/.scv/journal/wal.log", "BEGIN op=interrupted\nSET path=HEAD_OP old={head.trim()}\nSET path=meta/workspaces.sdn old=default%3A%20base\nNEW commit=commit_missing\n") is true
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `head`
   - Expected: file_read("{root}/.scv/meta/workspaces.sdn") equals `workspace`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write an unresolved BEGIN record to journal/wal.log and run preflight")
val root = _restore_repo("pending-wal")
expect(file_write("{root}/a", "base")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val target = scv_current_op(root)
val head = file_read("{root}/.scv/HEAD_OP")
val workspace = file_read("{root}/.scv/meta/workspaces.sdn")
expect(file_write("{root}/.scv/journal/wal.log", "BEGIN op=interrupted\nSET path=HEAD_OP old={head.trim()}\nSET path=meta/workspaces.sdn old=default%3A%20base\nNEW commit=commit_missing\n")).to_equal(true)

val result = scv_restore_preflight(root, target)
expect(result).to_contain("ERROR repository WAL pending")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(head)
expect(file_read("{root}/.scv/meta/workspaces.sdn")).to_equal(workspace)
expect(file_read("{root}/.scv/journal/wal.log")).to_contain("BEGIN op=interrupted")
dir_remove_all(root)
```

</details>

#### should reject a current HEAD/workspace mismatch without repairing either view

_Requirements: `REQ-004`_

- Corrupt workspaces.sdn to disagree with HEAD_OP and confirm preflight refuses
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: file_write("{root}/a", "base") is true
   - Expected: file_write("{root}/.scv/meta/workspaces.sdn", "default: commit_drift\n") is true
   - Expected: result equals `ERROR current HEAD/workspace view mismatch\n`
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `head`
   - Expected: file_read("{root}/.scv/meta/workspaces.sdn") equals `default: commit_drift\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Corrupt workspaces.sdn to disagree with HEAD_OP and confirm preflight refuses")
val root = _restore_repo("head-drift")
expect(file_write("{root}/a", "base")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val target = scv_current_op(root)
val head = file_read("{root}/.scv/HEAD_OP")
expect(file_write("{root}/.scv/meta/workspaces.sdn", "default: commit_drift\n")).to_equal(true)

val result = scv_restore_preflight(root, target)
expect(result).to_equal("ERROR current HEAD/workspace view mismatch\n")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(head)
expect(file_read("{root}/.scv/meta/workspaces.sdn")).to_equal("default: commit_drift\n")
dir_remove_all(root)
```

</details>

#### should reject a missing target operation without touching the repository

_Requirements: `REQ-004`_

- Check an absent operation id and verify error plus intact HEAD_OP
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: result equals `ERROR missing operation\n`
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check an absent operation id and verify error plus intact HEAD_OP")
val root = _restore_repo("missing-op")
val head = file_read("{root}/.scv/HEAD_OP")
val result = scv_restore_preflight(root, "op_missing")
expect(result).to_equal("ERROR missing operation\n")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(head)
dir_remove_all(root)
```

</details>

#### should reject corrupt target bytes before any worktree write

_Requirements: `REQ-004`_

- Corrupt immutable chunk blob bytes for a committed target and verify preflight fails closed
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_write("{root}/a", "target bytes") is true
   - Expected: file_write("{root}/.scv/objects/chunks/{chunk}.blob", "CORRUPT_BYTE") is true
   - Expected: file_read("{root}/a") equals `target_bytes`
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `target_op_content`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Corrupt immutable chunk blob bytes for a committed target and verify preflight fails closed")
val root = _restore_repo("corrupt")
expect(file_write("{root}/a", "target bytes")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val target = scv_current_op(root)
val target_bytes = file_read("{root}/a")
val target_op_content = file_read("{root}/.scv/HEAD_OP")
val chunk = file_read("{root}/.scv/meta/status_index.sdn").split("|")[2]
expect(file_write("{root}/.scv/objects/chunks/{chunk}.blob", "CORRUPT_BYTE")).to_equal(true)

val result = scv_restore_preflight(root, target)
expect(result).to_contain("ERROR corrupt retained raw bytes")
expect(file_read("{root}/a")).to_equal(target_bytes)
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(target_op_content)
dir_remove_all(root)
```

</details>

#### should reject file and descendant target paths before describing restore

_Requirements: `REQ-004`_

- Construct a target tree containing both a and a/b and verify preflight rejects it
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: file_write("{root}/a", "current") is true
   - Expected: scv_write_text(scv_object_path(root, "trees", tree), tree_content) is true
   - Expected: scv_write_text(scv_object_path(root, "commits", commit), commit_content) is true
   - Expected: scv_write_text(scv_object_path(root, "operations", view), view_content) is true
   - Expected: scv_write_text(scv_object_path(root, "operations", operation), "parents: {head}\nview: {view}\nmetadata: path-shape-test\n") is true
   - Expected: result equals `ERROR target path conflicts with file ancestor: a\n`
   - Expected: scv_current_op(root) equals `head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Construct a target tree containing both a and a/b and verify preflight rejects it")
val root = _restore_repo("path-shape")
expect(file_write("{root}/a", "current")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val head = scv_current_op(root)
val parent = scv_read_workspace_commit(root)
val change = scv_commit_change(root, parent)
val (file_a, chunk_a) = _scv_restore_test_file_object(root, "a", "outer")
val (file_ab, chunk_ab) = _scv_restore_test_file_object(root, "a/b", "inner")

val tree_content = "a|{file_a}|{chunk_a}|5|0\na/b|{file_ab}|{chunk_ab}|5|0\n"
val tree = scv_hash_text("tree", tree_content)
expect(scv_write_text(scv_object_path(root, "trees", tree), tree_content)).to_equal(true)
val commit_content = "change: {change}\nparents: {parent}\ntree: {tree}\nstate: {scv_state_private()}\n"
val commit = scv_hash_text("commit", commit_content)
expect(scv_write_text(scv_object_path(root, "commits", commit), commit_content)).to_equal(true)
val bookmarks = file_read("{root}/.scv/meta/bookmarks.sdn")
val view_content = "heads:\n{commit}\nbookmarks:\n{bookmarks}workspaces:\ndefault: {commit}\n"
val view = scv_hash_text("view", view_content)
expect(scv_write_text(scv_object_path(root, "operations", view), view_content)).to_equal(true)
val operation = "op_restore_path_shape"
expect(scv_write_text(scv_object_path(root, "operations", operation), "parents: {head}\nview: {view}\nmetadata: path-shape-test\n")).to_equal(true)

val result = scv_restore_preflight(root, operation)
expect(result).to_equal("ERROR target path conflicts with file ancestor: a\n")
expect(scv_current_op(root)).to_equal(head)
dir_remove_all(root)
```

</details>

#### should reject a missing target leaf beneath a symlink or junction ancestor

_Requirements: `REQ-004`_

- Create an external directory linked via junction/symlink under linked/ and check preflight
   - Text capture: after_step
   - Evidence: text output verified by 8 expected checks
   - Expected: file_write("{root}/a", "current") is true
   - Expected: setup_item2_filesystem_link(root, outside, "{root}/linked", true) equals `0`
   - Expected: scv_write_text(scv_object_path(root, "trees", tree), tree_content) is true
   - Expected: scv_write_text(scv_object_path(root, "commits", commit), commit_content) is true
   - Expected: scv_write_text(scv_object_path(root, "operations", view), view_content) is true
   - Expected: scv_write_text(scv_object_path(root, "operations", operation), "parents: {head}\nview: {view}\nmetadata: symlink-parent-test\n") is true
   - Expected: file_exists("{outside}/leaf") is false
   - Expected: scv_current_op(root) equals `head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an external directory linked via junction/symlink under linked/ and check preflight")
val root = _restore_repo("symlink-parent")
expect(file_write("{root}/a", "current")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val head = scv_current_op(root)
val parent = scv_read_workspace_commit(root)
val change = scv_commit_change(root, parent)
val outside = secure_temp_dir(get_temp_dir(), "scv-restore-outside-").unwrap()
expect(setup_item2_filesystem_link(root, outside, "{root}/linked", true)).to_equal(0)
val (file_id, chunk) = _scv_restore_test_file_object(root, "linked/leaf", "target")

val tree_content = "linked/leaf|{file_id}|{chunk}|6|0\n"
val tree = scv_hash_text("tree", tree_content)
expect(scv_write_text(scv_object_path(root, "trees", tree), tree_content)).to_equal(true)
val commit_content = "change: {change}\nparents: {parent}\ntree: {tree}\nstate: {scv_state_private()}\n"
val commit = scv_hash_text("commit", commit_content)
expect(scv_write_text(scv_object_path(root, "commits", commit), commit_content)).to_equal(true)
val bookmarks = file_read("{root}/.scv/meta/bookmarks.sdn")
val view_content = "heads:\n{commit}\nbookmarks:\n{bookmarks}workspaces:\ndefault: {commit}\n"
val view = scv_hash_text("view", view_content)
expect(scv_write_text(scv_object_path(root, "operations", view), view_content)).to_equal(true)
val operation = "op_restore_symlink_parent"
expect(scv_write_text(scv_object_path(root, "operations", operation), "parents: {head}\nview: {view}\nmetadata: symlink-parent-test\n")).to_equal(true)

val result = scv_restore_preflight(root, operation)
expect(result).to_contain("ERROR unsafe target parent: linked")
expect(file_exists("{outside}/leaf")).to_equal(false)
expect(scv_current_op(root)).to_equal(head)
dir_remove_all(outside)
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/sys_test/scv_workspace_restore_mutation_owner.md`
- **Design:** `doc/05_design/scv_workspace_restore_mutation_owner.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
