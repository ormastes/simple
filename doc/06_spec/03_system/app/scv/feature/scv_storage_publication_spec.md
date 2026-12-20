# SCV Storage Publication Failure and Neighbor Preservation Specification

> The user-facing SCV snapshot, restore, and export paths fail closed when object staging, durable WAL writing, operation head publication, or workspace metadata updates are blocked, while preserving untracked `.tmp`/`.lock` neighbor files and directory contents when destination replacement fails.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Storage Publication Failure and Neighbor Preservation Specification

The user-facing SCV snapshot, restore, and export paths fail closed when object staging, durable WAL writing, operation head publication, or workspace metadata updates are blocked, while preserving untracked `.tmp`/`.lock` neighbor files and directory contents when destination replacement fails.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_complete_impl_plan.md |
| Design | doc/05_design/scvn_b03_storage_read_publication_2026-10-27.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_storage_publication_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The user-facing SCV snapshot, restore, and export paths fail closed when object
staging, durable WAL writing, operation head publication, or workspace metadata
updates are blocked, while preserving untracked `.tmp`/`.lock` neighbor files
and directory contents when destination replacement fails.

**Requirements:** doc/02_requirements/feature/scv_full_phase2_2026-10-27.md
**Plan:** doc/03_plan/app/tools/scv_complete_impl_plan.md
**Design:** doc/05_design/scvn_b03_storage_read_publication_2026-10-27.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val outcome = scv_snapshot(root)
val recovery = scv_wal_recover(root)
```

## Verification and Troubleshooting

- All temporary repositories are created via `secure_temp_dir(get_temp_dir(), ...)`
  and verified through `capture_file` and closed `oracle_spec` comparisons.
- If a publication failure test leaves an expected `.tmp` blocker, check that
  `dir_create` succeeded before `scv_snapshot` ran.

## Scenarios

### SCVN-B03 snapshot publication failures

#### does not acknowledge a snapshot whose chunk cannot be staged

_Requirements: `REQ-SCVN-B03-READ`_

- Replace chunks directory with a regular file and attempt snapshot
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: file_write("{root}/abc", "abc") is true
   - Expected: dir_remove("{root}/.scv/objects/chunks", false) is true
   - Expected: file_write("{root}/.scv/objects/chunks", "blocked staging parent") is true
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `head_before`
   - Expected: file_read("{root}/.scv/meta/workspaces.sdn") equals `ws_before`
   - Expected: file_exists("{root}/.scv/objects/chunks/{chunk}.blob") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Replace chunks directory with a regular file and attempt snapshot")
val root = _pub_fixture("chunk")
expect(file_write("{root}/abc", "abc")).to_equal(true)
val head_before = file_read("{root}/.scv/HEAD_OP")
val ws_before = file_read("{root}/.scv/meta/workspaces.sdn")
val chunk = "sha256_ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
expect(dir_remove("{root}/.scv/objects/chunks", false)).to_equal(true)
expect(file_write("{root}/.scv/objects/chunks", "blocked staging parent")).to_equal(true)

val outcome = scv_snapshot(root)
expect(outcome).to_start_with("ERROR cannot publish chunk")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(head_before)
expect(file_read("{root}/.scv/meta/workspaces.sdn")).to_equal(ws_before)
expect(file_exists("{root}/.scv/objects/chunks/{chunk}.blob")).to_equal(false)
dir_remove_all(root)
```

</details>

#### does not acknowledge a snapshot whose durable WAL record cannot be staged

_Requirements: `REQ-SCVN-B03-PUBLISH`_

- Block journal wal.log path with a directory and verify snapshot refuses
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_write("{root}/abc", "abc") is true
   - Expected: dir_create("{root}/.scv/journal/wal.log", true) is true
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `head_before`
   - Expected: file_read("{root}/.scv/meta/workspaces.sdn") equals `ws_before`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Block journal wal.log path with a directory and verify snapshot refuses")
val root = _pub_fixture("wal")
expect(file_write("{root}/abc", "abc")).to_equal(true)
val head_before = file_read("{root}/.scv/HEAD_OP")
val ws_before = file_read("{root}/.scv/meta/workspaces.sdn")
expect(dir_create("{root}/.scv/journal/wal.log", true)).to_equal(true)

val outcome = scv_snapshot(root)
expect(outcome).to_start_with("ERROR cannot read WAL:")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(head_before)
expect(file_read("{root}/.scv/meta/workspaces.sdn")).to_equal(ws_before)
dir_remove_all(root)
```

</details>

#### does not acknowledge a head write failure or fall back to overwriting it

_Requirements: `REQ-SCVN-B03-PUBLISH`_

- Block HEAD_OP.tmp with a directory and verify snapshot refuses without committing WAL
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: file_write("{root}/abc", "abc") is true
   - Expected: dir_create("{root}/.scv/HEAD_OP.tmp", true) is true
   - Expected: outcome equals `ERROR cannot publish operation head\n`
   - Expected: file_read("{root}/.scv/HEAD_OP") equals `head_before`
   - Expected: file_read("{root}/.scv/meta/workspaces.sdn") equals `ws_before`
   - Expected: wal does not contain `COMMIT op=`
   - Expected: wal does not contain `ABORT op=`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Block HEAD_OP.tmp with a directory and verify snapshot refuses without committing WAL")
val root = _pub_fixture("head")
expect(file_write("{root}/abc", "abc")).to_equal(true)
val head_before = file_read("{root}/.scv/HEAD_OP")
val ws_before = file_read("{root}/.scv/meta/workspaces.sdn")
expect(dir_create("{root}/.scv/HEAD_OP.tmp", true)).to_equal(true)

val outcome = scv_snapshot(root)
val wal = file_read("{root}/.scv/journal/wal.log")
expect(outcome).to_equal("ERROR cannot publish operation head\n")
expect(file_read("{root}/.scv/HEAD_OP")).to_equal(head_before)
expect(file_read("{root}/.scv/meta/workspaces.sdn")).to_equal(ws_before)
expect(wal).to_contain("BEGIN op=")
expect(wal.contains("COMMIT op=")).to_equal(false)
expect(wal.contains("ABORT op=")).to_equal(false)
dir_remove_all(root)
```

</details>

#### leaves failed workspace publication pending and rejects unsuccessful recovery

_Requirements: `REQ-SCVN-B03-PUBLISH`_

- Block workspaces.sdn.tmp and confirm snapshot and scv_wal_recover both fail closed
   - Text capture: after_step
   - Evidence: text output verified by 8 expected checks
   - Expected: file_write("{root}/abc", "abc") is true
   - Expected: dir_create("{root}/.scv/meta/workspaces.sdn.tmp", true) is true
   - Expected: outcome equals `ERROR cannot publish operation workspace\n`
   - Expected: file_read("{root}/.scv/HEAD_OP") == head_before is false
   - Expected: file_read("{root}/.scv/meta/workspaces.sdn") equals `ws_before`
   - Expected: recovery equals `ERROR unresolved WAL: operation head differs from recorded pre-state and has ... (full value in folded executable source)`
   - Expected: wal does not contain `COMMIT op=`
   - Expected: wal does not contain `ABORT op=`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Block workspaces.sdn.tmp and confirm snapshot and scv_wal_recover both fail closed")
val root = _pub_fixture("ws")
expect(file_write("{root}/abc", "abc")).to_equal(true)
val head_before = file_read("{root}/.scv/HEAD_OP")
val ws_before = file_read("{root}/.scv/meta/workspaces.sdn")
expect(dir_create("{root}/.scv/meta/workspaces.sdn.tmp", true)).to_equal(true)

val outcome = scv_snapshot(root)
val recovery = scv_wal_recover(root)
val wal = file_read("{root}/.scv/journal/wal.log")
expect(outcome).to_equal("ERROR cannot publish operation workspace\n")
expect(file_read("{root}/.scv/HEAD_OP") == head_before).to_equal(false)
expect(file_read("{root}/.scv/meta/workspaces.sdn")).to_equal(ws_before)
expect(recovery).to_equal("ERROR unresolved WAL: operation head differs from recorded pre-state and has no exact candidate binding; state preserved\n")
expect(wal.contains("COMMIT op=")).to_equal(false)
expect(wal.contains("ABORT op=")).to_equal(false)
dir_remove_all(root)
```

</details>

### SCVN-B03 worktree neighbor preservation

#### restores tracked bytes without overwriting untracked tmp or lock neighbors

_Requirements: `REQ-SCVN-B03-PUBLISH`_

- Modify a, add untracked a.tmp and a.lock, and restore committed revision
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: file_write("{root}/a", "admitted bytes") is true
   - Expected: file_write("{root}/a", "changed bytes") is true
   - Expected: file_write("{root}/a.tmp", "valuable temporary data") is true
   - Expected: file_write("{root}/a.lock", "valuable lock data") is true
   - Expected: outcome equals `restored 1\n`
   - Expected: file_read("{root}/a.tmp") equals `valuable temporary data`
   - Expected: file_read("{root}/a.lock") equals `valuable lock data`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Modify a, add untracked a.tmp and a.lock, and restore committed revision")
val root = _pub_fixture("restore-nb")
expect(file_write("{root}/a", "admitted bytes")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val commit = scv_read_workspace_commit(root)
expect(file_write("{root}/a", "changed bytes")).to_equal(true)
expect(file_write("{root}/a.tmp", "valuable temporary data")).to_equal(true)
expect(file_write("{root}/a.lock", "valuable lock data")).to_equal(true)

val outcome = scv_restore_commit(root, commit)
expect(outcome).to_equal("restored 1\n")
expect(compare_evidence(file_capture_to_evidence(capture_file("{root}/a"), "scv.pub.restored"), oracle_spec("scv.pub.restored", [
    check_exact("scv.pub.restored.path", "{root}/a"),
    check_exact("scv.pub.restored.exists", "true"),
    check_exact("scv.pub.restored.size_bytes", "14"),
    check_exact("scv.pub.restored.sha256", sha256_text("admitted bytes"))
])).status).to_equal(EvidenceStatus.passed)
expect(file_read("{root}/a.tmp")).to_equal("valuable temporary data")
expect(file_read("{root}/a.lock")).to_equal("valuable lock data")
dir_remove_all(root)
```

</details>

#### exports tracked bytes without overwriting existing tmp or lock neighbors

_Requirements: `REQ-SCVN-B03-PUBLISH`_

- Export tracked tree into destination containing .tmp and .lock siblings
   - Text capture: after_step
   - Evidence: text output verified by 9 expected checks
   - Expected: file_write("{root}/a", "admitted bytes") is true
   - Expected: dir_create(destination, true) is true
   - Expected: file_write("{destination}/a", "old destination") is true
   - Expected: file_write("{destination}/a.tmp", "valuable temporary data") is true
   - Expected: file_write("{destination}/a.lock", "valuable lock data") is true
   - Expected: outcome equals `exported 1\n`
   - Expected: file_read("{destination}/a") equals `admitted bytes`
   - Expected: file_read("{destination}/a.tmp") equals `valuable temporary data`
   - Expected: file_read("{destination}/a.lock") equals `valuable lock data`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Export tracked tree into destination containing .tmp and .lock siblings")
val root = _pub_fixture("export-nb")
expect(file_write("{root}/a", "admitted bytes")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val destination = "{root}/out"
expect(dir_create(destination, true)).to_equal(true)
expect(file_write("{destination}/a", "old destination")).to_equal(true)
expect(file_write("{destination}/a.tmp", "valuable temporary data")).to_equal(true)
expect(file_write("{destination}/a.lock", "valuable lock data")).to_equal(true)

val outcome = scv_export_tree(root, destination)
expect(outcome).to_equal("exported 1\n")
expect(file_read("{destination}/a")).to_equal("admitted bytes")
expect(file_read("{destination}/a.tmp")).to_equal("valuable temporary data")
expect(file_read("{destination}/a.lock")).to_equal("valuable lock data")
dir_remove_all(root)
```

</details>

#### retains restore neighbors and directory contents when destination replacement fails

_Requirements: `REQ-SCVN-B03-PUBLISH`_

- Replace tracked file a with directory a/marker and verify restore refuses safely
   - Text capture: after_step
   - Evidence: text output verified by 10 expected checks
   - Expected: file_write("{root}/a", "admitted bytes") is true
   - Expected: file_delete("{root}/a") is true
   - Expected: dir_create("{root}/a", true) is true
   - Expected: file_write("{root}/a/marker", "retained directory") is true
   - Expected: file_write("{root}/a.tmp", "valuable temporary data") is true
   - Expected: file_write("{root}/a.lock", "valuable lock data") is true
   - Expected: outcome equals `ERROR cannot restore file: a\n`
   - Expected: file_read("{root}/a/marker") equals `retained directory`
   - Expected: file_read("{root}/a.tmp") equals `valuable temporary data`
   - Expected: file_read("{root}/a.lock") equals `valuable lock data`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Replace tracked file a with directory a/marker and verify restore refuses safely")
val root = _pub_fixture("restore-dir")
expect(file_write("{root}/a", "admitted bytes")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val commit = scv_read_workspace_commit(root)
expect(file_delete("{root}/a")).to_equal(true)
expect(dir_create("{root}/a", true)).to_equal(true)
expect(file_write("{root}/a/marker", "retained directory")).to_equal(true)
expect(file_write("{root}/a.tmp", "valuable temporary data")).to_equal(true)
expect(file_write("{root}/a.lock", "valuable lock data")).to_equal(true)

val outcome = scv_restore_commit(root, commit)
expect(outcome).to_equal("ERROR cannot restore file: a\n")
expect(file_read("{root}/a/marker")).to_equal("retained directory")
expect(file_read("{root}/a.tmp")).to_equal("valuable temporary data")
expect(file_read("{root}/a.lock")).to_equal("valuable lock data")
dir_remove_all(root)
```

</details>

#### retains export neighbors and directory contents when destination replacement fails

_Requirements: `REQ-SCVN-B03-PUBLISH`_

- Create destination directory out/a/marker and verify export refuses safely
   - Text capture: after_step
   - Evidence: text output verified by 9 expected checks
   - Expected: file_write("{root}/a", "admitted bytes") is true
   - Expected: dir_create("{destination}/a", true) is true
   - Expected: file_write("{destination}/a/marker", "retained directory") is true
   - Expected: file_write("{destination}/a.tmp", "valuable temporary data") is true
   - Expected: file_write("{destination}/a.lock", "valuable lock data") is true
   - Expected: outcome equals `ERROR cannot export file: a\n`
   - Expected: file_read("{destination}/a/marker") equals `retained directory`
   - Expected: file_read("{destination}/a.tmp") equals `valuable temporary data`
   - Expected: file_read("{destination}/a.lock") equals `valuable lock data`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create destination directory out/a/marker and verify export refuses safely")
val root = _pub_fixture("export-dir")
expect(file_write("{root}/a", "admitted bytes")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot ")
val destination = "{root}/out"
expect(dir_create("{destination}/a", true)).to_equal(true)
expect(file_write("{destination}/a/marker", "retained directory")).to_equal(true)
expect(file_write("{destination}/a.tmp", "valuable temporary data")).to_equal(true)
expect(file_write("{destination}/a.lock", "valuable lock data")).to_equal(true)

val outcome = scv_export_tree(root, destination)
expect(outcome).to_equal("ERROR cannot export file: a\n")
expect(file_read("{destination}/a/marker")).to_equal("retained directory")
expect(file_read("{destination}/a.tmp")).to_equal("valuable temporary data")
expect(file_read("{destination}/a.lock")).to_equal("valuable lock data")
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
- **Plan:** `doc/03_plan/app/tools/scv_complete_impl_plan.md`
- **Design:** `doc/05_design/scvn_b03_storage_read_publication_2026-10-27.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
