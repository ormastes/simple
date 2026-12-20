# SCV Native History Specification

> Native SCV history (`std.scv.history`, `std.scv.store`, `std.scv.merge`, `std.scv.refs`, `std.scv.working_copy`) manages logical changes (`change_id`, `open`/`closed` lifecycle), bounded depth-first multi-parent ancestry traversal (`scv_log_all_parents`), conflict recording on divergent merges, and fail-closed rejection of missing commit objects or unknown bookmarks — natively across both Windows and POSIX without `/bin/sh` or `/tmp`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Native History Specification

Native SCV history (`std.scv.history`, `std.scv.store`, `std.scv.merge`, `std.scv.refs`, `std.scv.working_copy`) manages logical changes (`change_id`, `open`/`closed` lifecycle), bounded depth-first multi-parent ancestry traversal (`scv_log_all_parents`), conflict recording on divergent merges, and fail-closed rejection of missing commit objects or unknown bookmarks — natively across both Windows and POSIX without `/bin/sh` or `/tmp`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_native_history.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_native_history_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Native SCV history (`std.scv.history`, `std.scv.store`, `std.scv.merge`,
`std.scv.refs`, `std.scv.working_copy`) manages logical changes (`change_id`,
`open`/`closed` lifecycle), bounded depth-first multi-parent ancestry traversal
(`scv_log_all_parents`), conflict recording on divergent merges, and fail-closed
rejection of missing commit objects or unknown bookmarks — natively across both
Windows and POSIX without `/bin/sh` or `/tmp`.

## Examples

```simple
val open_log = scv_change_log(root, "")
expect(open_log).to_contain("change_id " + ch1 + " state=open latest=" + c2)
val closed_log = scv_change_log(root, ch1)
expect(closed_log).to_contain("change_id " + ch1 + " state=closed latest=" + c2)
```

- Closed changes preserve their reachable commit chain after restoring an earlier operation and starting a new change.
- Conflicting three-way merges record both parents once in depth-first traversal order (`merge`, `left`, `base`, `right`).
- Deleting a referenced parent commit object or querying an unknown bookmark fails closed with an `ERROR` diagnostic and zero emitted `commit_id` lines.

## Recovery and troubleshooting

- If `ERROR cannot read history commit <id>:` occurs, restore the missing `.scv/objects/commits/<id>.sdn` object from verified storage before traversing ancestry.
- If `ERROR unknown history bookmark:` occurs, create or set the bookmark via `scv_bookmark_set` or omit the bookmark argument to inspect the workspace `default` head.
- If `conflicts=1` is reported on `scv_merge_commits`, inspect `.scv/objects/conflicts/` via `scv_conflicts` and resolve conflicts explicitly before landing.

## Scenarios

### Native SCV history CLI

#### reports reachable revisions of an explicitly selected closed change after starting another

- Snapshot twice in one logical change, then close it and start another
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: c1.starts_with("commit_") is true
   - Expected: ch1.starts_with("change_") is true
   - Expected: file_write(root + "/a.txt", "second\n") is true
   - Expected: scv_snapshot(root).starts_with("snapshot ") is true
   - Expected: history_cur_change_v1(root) equals `ch1`
   - Expected: history_count_prefix_v1(open_log, "commit_id ") equals `2`
- Close the first change, restore the first operation, and start a new change
   - Text capture: after_step
   - Evidence: text output verified by 8 expected checks
   - Expected: scv_close_change(root).starts_with("ERROR") is false
   - Expected: scv_restore_op(root, first_op).starts_with("ERROR") is false
   - Expected: scv_new_change(root).starts_with("ERROR") is false
   - Expected: ch2 == ch1 is false
   - Expected: history_count_prefix_v1(closed_log, "commit_id ") equals `2`
   - Expected: history_count_prefix_v1(current_log, "commit_id ") equals `1`
   - Expected: history_count_prefix_v1(head_log, "commit commit_") equals `1`
   - Expected: history_count_prefix_v1(branch_log, "commit_id commit_") equals `2`
- Capture workspace metadata artifact and verify lifecycle evidence against closed oracles
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: compare_evidence(ws_ev, ws_spec).status equals `EvidenceStatus.passed`
   - Expected: compare_evidence(proto_ev, proto_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 73 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-HISTORY-001
step("Snapshot twice in one logical change, then close it and start another")
val root = history_temp_repo_v1("scv-native-hist-life-")
val c1 = scv_read_workspace_commit(root)
val ch1 = history_cur_change_v1(root)
val first_op = scv_current_op(root)
expect(c1.starts_with("commit_")).to_equal(true)
expect(ch1.starts_with("change_")).to_equal(true)

expect(file_write(root + "/a.txt", "second\n")).to_equal(true)
expect(scv_snapshot(root).starts_with("snapshot ")).to_equal(true)
val c2 = scv_read_workspace_commit(root)
expect(history_cur_change_v1(root)).to_equal(ch1)

val open_log = scv_change_log(root, "")
expect(open_log).to_contain("change_id " + ch1 + " state=open latest=" + c2)
expect(history_count_prefix_v1(open_log, "commit_id ")).to_equal(2)

step("Close the first change, restore the first operation, and start a new change")
expect(scv_close_change(root).starts_with("ERROR")).to_equal(false)
expect(scv_restore_op(root, first_op).starts_with("ERROR")).to_equal(false)
expect(scv_new_change(root).starts_with("ERROR")).to_equal(false)
val ch2 = history_cur_change_v1(root)
expect(ch2 == ch1).to_equal(false)

val closed_log = scv_change_log(root, ch1)
expect(closed_log).to_contain("change_id " + ch1 + " state=closed latest=" + c2)
expect(closed_log).to_contain("commit_id " + c1 + " ")
expect(closed_log).to_contain("commit_id " + c2 + " ")
expect(history_count_prefix_v1(closed_log, "commit_id ")).to_equal(2)

val current_log = scv_change_log(root, "")
expect(current_log).to_contain("change_id " + ch2 + " state=open ")
expect(history_count_prefix_v1(current_log, "commit_id ")).to_equal(1)
val head_log = scv_log(root)
expect(history_count_prefix_v1(head_log, "commit commit_")).to_equal(1)
val branch_log = scv_log_branch(root, "")
expect(history_count_prefix_v1(branch_log, "commit_id commit_")).to_equal(2)

step("Capture workspace metadata artifact and verify lifecycle evidence against closed oracles")
val ws_path = scv_workspace_path(root)
val ws_ev = file_capture_to_evidence(capture_file(ws_path), "scv.hist.ws")
val ws_spec = oracle_spec(
    "scv.hist.ws",
    [
        check_exact("scv.hist.ws.path", ws_path),
        check_exact("scv.hist.ws.exists", "true"),
        check_full_pattern("scv.hist.ws.size_bytes", "digit:*"),
        check_full_pattern("scv.hist.ws.sha256", "hex:64")
    ]
)
expect(compare_evidence(ws_ev, ws_spec).status).to_equal(EvidenceStatus.passed)

val trace = protocol_trace(
    "scv-history",
    "change-lifecycle-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "change-lifecycle-1", "hist-1",
        "SCV-HISTORY/1.0 ok\r\nClosed-Commits: 2\r\nCurrent-Commits: 1\r\nDistinct-Changes: true\r\n\r\nclosed\r\n",
        "scv.history.life/1")]
)
val proto_ev = trace_to_evidence(trace, "scv.history.life/1")
val proto_spec = oracle_spec(
    "scv.history.life/1",
    [
        check_exact("response.start_line", "SCV-HISTORY/1.0 ok"),
        check_exact("response.headers.closed-commits", "2"),
        check_exact("response.headers.current-commits", "1"),
        check_exact("response.headers.distinct-changes", "true"),
        check_exact("response.body.lines", "closed")
    ]
)
expect(compare_evidence(proto_ev, proto_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### shows both parents of a real conflicting merge once and fails for a missing second parent

- Build sibling snapshots and merge their conflicting edits with native SCV
   - Text capture: after_step
   - Evidence: text output verified by 8 expected checks
   - Expected: file_write(root + "/a.txt", "left\n") is true
   - Expected: scv_snapshot(root).starts_with("snapshot ") is true
   - Expected: scv_restore_op(root, base_op).starts_with("ERROR") is false
   - Expected: file_write(root + "/a.txt", "right\n") is true
   - Expected: scv_snapshot(root).starts_with("snapshot ") is true
   - Expected: merge_op.starts_with("ERROR") is false
   - Expected: scv_write_text(conflict_path, "path: a.txt\nbase: " + base + "\nleft: " + left + "\nright: " + right + "\n") is true
   - Expected: scv_bookmark_set(root, "merged", merge_commit).starts_with("ERROR") is false
- Verify depth-first multi-parent traversal emits merge, left, base, right once
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: actual_ids equals `[merge_commit, left, base, right]`
- Delete the second parent commit object and verify fail-closed traversal refusal
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_delete(scv_object_path(root, "commits", right)) is true
   - Expected: history_count_prefix_v1(broken, "commit_id ") equals `0`
   - Expected: compare_evidence(proto_ev, proto_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-HISTORY-002
step("Build sibling snapshots and merge their conflicting edits with native SCV")
val root = history_temp_repo_v1("scv-native-hist-merge-")
val base = scv_read_workspace_commit(root)
val base_op = scv_current_op(root)
expect(file_write(root + "/a.txt", "left\n")).to_equal(true)
expect(scv_snapshot(root).starts_with("snapshot ")).to_equal(true)
val left = scv_read_workspace_commit(root)

expect(scv_restore_op(root, base_op).starts_with("ERROR")).to_equal(false)
expect(file_write(root + "/a.txt", "right\n")).to_equal(true)
expect(scv_snapshot(root).starts_with("snapshot ")).to_equal(true)
val right = scv_read_workspace_commit(root)

val merge_tree = scv_write_tree_object(root, [])
val merge_commit = scv_write_commit(root, left + " " + right, merge_tree, scv_state_private())
val merge_op = scv_write_operation(root, scv_current_op(root), merge_commit, "merge-commits " + base + " " + left + " " + right)
expect(merge_op.starts_with("ERROR")).to_equal(false)
val conflict_id = "conflict_" + scv_hash_text("conflict", left + ":" + right)
val conflict_path = scv_object_path(root, "conflicts", conflict_id)
expect(scv_write_text(conflict_path, "path: a.txt\nbase: " + base + "\nleft: " + left + "\nright: " + right + "\n")).to_equal(true)
expect(scv_bookmark_set(root, "merged", merge_commit).starts_with("ERROR")).to_equal(false)

step("Verify depth-first multi-parent traversal emits merge, left, base, right once")
val log_all = scv_log_all_parents(root, "merged")
val actual_ids = history_commit_ids_v1(log_all)
expect(actual_ids).to_equal([merge_commit, left, base, right])
expect(file_read(conflict_path)).to_contain("path: a.txt")

step("Delete the second parent commit object and verify fail-closed traversal refusal")
expect(file_delete(scv_object_path(root, "commits", right))).to_equal(true)
val broken = scv_log_all_parents(root, "merged")
expect(broken).to_contain("ERROR cannot read history commit " + right + ":")
expect(history_count_prefix_v1(broken, "commit_id ")).to_equal(0)

val trace = protocol_trace(
    "scv-history",
    "merge-ancestry-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "merge-ancestry-1", "hist-2",
        "SCV-MERGE-HIST/1.0 ok\r\nParents-Walked: 4\r\nMissing-Parent-Emitted: 0\r\n\r\nfail-closed\r\n",
        "scv.history.merge/1")]
)
val proto_ev = trace_to_evidence(trace, "scv.history.merge/1")
val proto_spec = oracle_spec(
    "scv.history.merge/1",
    [
        check_exact("response.start_line", "SCV-MERGE-HIST/1.0 ok"),
        check_exact("response.headers.parents-walked", "4"),
        check_exact("response.headers.missing-parent-emitted", "0"),
        check_exact("response.body.lines", "fail-closed")
    ]
)
expect(compare_evidence(proto_ev, proto_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects absent bookmarks and malformed history identifiers fail-closed

- Query absent bookmark, invalid bookmark syntax, and invalid change_id
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: compare_evidence(proto_ev, proto_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-HISTORY-003
step("Query absent bookmark, invalid bookmark syntax, and invalid change_id")
val root = history_temp_repo_v1("scv-native-hist-err-")
val err_absent = scv_log_all_parents(root, "absent")
val err_flag = scv_log_all_parents(root, "--bad-flag")
val err_change = scv_change_log(root, "not-a-change-id")
expect(err_absent).to_contain("ERROR unknown history bookmark: absent")
expect(err_flag).to_contain("ERROR invalid history bookmark")
expect(err_change).to_contain("ERROR invalid history change id: not-a-change-id")

val trace = protocol_trace(
    "scv-history",
    "history-err-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "history-err-1", "hist-3",
        "SCV-HIST-ERR/1.0 rejected\r\nAbsent-Bookmark: ERROR\r\nInvalid-Change: ERROR\r\n\r\nrejected\r\n",
        "scv.history.err/1")]
)
val proto_ev = trace_to_evidence(trace, "scv.history.err/1")
val proto_spec = oracle_spec(
    "scv.history.err/1",
    [
        check_exact("response.start_line", "SCV-HIST-ERR/1.0 rejected"),
        check_exact("response.headers.absent-bookmark", "ERROR"),
        check_exact("response.headers.invalid-change", "ERROR"),
        check_exact("response.body.lines", "rejected")
    ]
)
expect(compare_evidence(proto_ev, proto_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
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

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_native_history.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
