# SCV Merge and Repository Conflict Specification

> SCV merges disjoint same-file edits cleanly via syntax-node fallback, preserves edits across renames in move-aware merges, and stores divergent conflicts as first-class repository records that can be inspected and explicitly resolved.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Merge and Repository Conflict Specification

SCV merges disjoint same-file edits cleanly via syntax-node fallback, preserves edits across renames in move-aware merges, and stores divergent conflicts as first-class repository records that can be inspected and explicitly resolved.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/app/misc/scv.md |
| Design | doc/05_design/app/tools/scv.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_merge_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV merges disjoint same-file edits cleanly via syntax-node fallback, preserves
edits across renames in move-aware merges, and stores divergent conflicts as
first-class repository records that can be inspected and explicitly resolved.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/app/misc/scv.md
**Design:** doc/05_design/app/tools/scv.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val merge_out = scv_merge_commits(root, base_c, left_c, right_c)
val conflicts_out = scv_conflicts(root)
val res_out = scv_resolve_conflict(root, conflict_id)
```

## Verification and Troubleshooting

- All scenarios create isolated temporary repositories under `get_temp_dir()`,
  use `scv_restore_op` and `scv_merge_commits`, and verify merged output files
  through `capture_file` and closed `oracle_spec` comparisons.
- If conflict resolution fails to clear `scv_conflicts`, verify the parsed
  `conflict_<hex>` line matches `scv_resolve_conflict` ID formatting.

## Scenarios

### REQ-011 REQ-012 merge and conflicts

#### syntax-node-merges disjoint same-file edits

_Requirements: `REQ-011`, `REQ-012`_

- Create base, left, and right commits editing disjoint lines of a.txt
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write("{root}/a.txt", "one\ntwo\nthree\n") is true
   - Expected: file_write("{root}/a.txt", "ONE\ntwo\nthree\n") is true
   - Expected: file_write("{root}/a.txt", "one\ntwo\nTHREE\n") is true
- Merge left and right commits and verify merged bytes via capture_file
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: dir_create(out_dir, true) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create base, left, and right commits editing disjoint lines of a.txt")
val root = _merge_repo("line")
expect(file_write("{root}/a.txt", "one\ntwo\nthree\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val base_c = scv_read_workspace_commit(root)
val base_op = scv_current_op(root)
expect(file_write("{root}/a.txt", "ONE\ntwo\nthree\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val left_c = scv_read_workspace_commit(root)
expect(scv_restore_op(root, base_op)).to_start_with("restored ")
expect(file_write("{root}/a.txt", "one\ntwo\nTHREE\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val right_c = scv_read_workspace_commit(root)

step("Merge left and right commits and verify merged bytes via capture_file")
val merge_out = scv_merge_commits(root, base_c, left_c, right_c)
val out_dir = "{root}/out"
expect(dir_create(out_dir, true)).to_equal(true)
expect(scv_export_tree(root, out_dir)).to_contain("exported 1")
val expected = "ONE\ntwo\nTHREE\n"
expect(compare_evidence(file_capture_to_evidence(capture_file("{out_dir}/a.txt"), "scv.merge.line"), oracle_spec("scv.merge.line", [
    check_exact("scv.merge.line.path", "{out_dir}/a.txt"),
    check_exact("scv.merge.line.exists", "true"),
    check_exact("scv.merge.line.size_bytes", "{expected.len()}"),
    check_exact("scv.merge.line.sha256", sha256_text(expected))
])).status).to_equal(EvidenceStatus.passed)
expect(merge_out).to_contain("conflicts=0")
expect(merge_out).to_contain("a.txt: syntax-node-fallback")
dir_remove_all(root)
```

</details>

#### move-aware merge preserves edits made on the original path

_Requirements: `REQ-011`_

- Rename a.txt to moved.txt on left and edit a.txt on right
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write("{root}/a.txt", "base\n") is true
   - Expected: file_rename("{root}/a.txt", "{root}/moved.txt") is true
   - Expected: file_write("{root}/a.txt", "right edit\n") is true
- Merge both branches and confirm moved.txt retains right edit
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: dir_create(out_dir, true) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Rename a.txt to moved.txt on left and edit a.txt on right")
val root = _merge_repo("rename")
expect(file_write("{root}/a.txt", "base\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val base_c = scv_read_workspace_commit(root)
val base_op = scv_current_op(root)
expect(file_rename("{root}/a.txt", "{root}/moved.txt")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val left_c = scv_read_workspace_commit(root)
expect(scv_restore_op(root, base_op)).to_start_with("restored ")
expect(file_write("{root}/a.txt", "right edit\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val right_c = scv_read_workspace_commit(root)

step("Merge both branches and confirm moved.txt retains right edit")
val merge_out = scv_merge_commits(root, base_c, left_c, right_c)
val out_dir = "{root}/out"
expect(dir_create(out_dir, true)).to_equal(true)
expect(scv_export_tree(root, out_dir)).to_contain("exported 1")
val expected = "right edit\n"
expect(compare_evidence(file_capture_to_evidence(capture_file("{out_dir}/moved.txt"), "scv.merge.move"), oracle_spec("scv.merge.move", [
    check_exact("scv.merge.move.path", "{out_dir}/moved.txt"),
    check_exact("scv.merge.move.exists", "true"),
    check_exact("scv.merge.move.size_bytes", "{expected.len()}"),
    check_exact("scv.merge.move.sha256", sha256_text(expected))
])).status).to_equal(EvidenceStatus.passed)
expect(merge_out).to_contain("conflicts=0")
expect(merge_out).to_contain("moved.txt: left-rename-right-edit")
dir_remove_all(root)
```

</details>

#### stores divergent merge conflicts as repository data

_Requirements: `REQ-012`_

- Create divergent edits on a.txt and merge them to produce a stored conflict
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write("{root}/a.txt", "base\n") is true
   - Expected: file_write("{root}/a.txt", "left\n") is true
   - Expected: file_write("{root}/a.txt", "right\n") is true
- Resolve the stored conflict and verify scv_conflicts clears
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create divergent edits on a.txt and merge them to produce a stored conflict")
val root = _merge_repo("conflict")
expect(file_write("{root}/a.txt", "base\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val base_c = scv_read_workspace_commit(root)
val base_op = scv_current_op(root)
expect(file_write("{root}/a.txt", "left\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val left_c = scv_read_workspace_commit(root)
expect(scv_restore_op(root, base_op)).to_start_with("restored ")
expect(file_write("{root}/a.txt", "right\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val right_c = scv_read_workspace_commit(root)

val merge_out = scv_merge_commits(root, base_c, left_c, right_c)
val list_before = scv_conflicts(root)
var conflict_id = ""
for line in merge_out.split("\n"):
    val t = line.trim()
    if t.starts_with("conflict_"):
        conflict_id = t
        break
expect(conflict_id).to_start_with("conflict_")

step("Resolve the stored conflict and verify scv_conflicts clears")
val resolved_out = scv_resolve_conflict(root, conflict_id)
val list_after = scv_conflicts(root)
val ev = canonical_evidence("scv_conflict", "scv.merge.conflict", [
    evidence_node_at("scv.merge.conflict.count_1", if merge_out.contains("conflicts=1"): "true" else: "false", 0),
    evidence_node_at("scv.merge.conflict.listed_path", if list_before.contains("path: a.txt"): "true" else: "false", 1),
    evidence_node_at("scv.merge.conflict.resolved", if resolved_out.contains("resolved conflict_"): "true" else: "false", 2),
    evidence_node_at("scv.merge.conflict.cleared", list_after.trim(), 3)
])
expect(compare_evidence(ev, oracle_spec("scv.merge.conflict", [
    check_exact("scv.merge.conflict.count_1", "true"),
    check_exact("scv.merge.conflict.listed_path", "true"),
    check_exact("scv.merge.conflict.resolved", "true"),
    check_exact("scv.merge.conflict.cleared", "no conflicts")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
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
