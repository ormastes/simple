# SCV Byte-Exact Core Specification

> SCV tracks workspace files by content identity rather than timestamps, creates private savepoints automatically without blocking on parse errors, provides formatting-aware and rename-aware diff views, and populates an SDN object index. All core behaviors execute portably across Windows and POSIX hosts without shelling out to `/bin/sh`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Byte-Exact Core Specification

SCV tracks workspace files by content identity rather than timestamps, creates private savepoints automatically without blocking on parse errors, provides formatting-aware and rename-aware diff views, and populates an SDN object index. All core behaviors execute portably across Windows and POSIX hosts without shelling out to `/bin/sh`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/app/misc/scv.md |
| Design | doc/05_design/app/tools/scv.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV tracks workspace files by content identity rather than timestamps, creates
private savepoints automatically without blocking on parse errors, provides
formatting-aware and rename-aware diff views, and populates an SDN object index.
All core behaviors execute portably across Windows and POSIX hosts without
shelling out to `/bin/sh`.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/app/misc/scv.md
**Design:** doc/05_design/app/tools/scv.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val init_out = scv_init_repo(root)
val snap_out = scv_snapshot(root)
val status_out = scv_status(root)
```

## Verification and Troubleshooting

- Each scenario creates a fresh temporary repository via `secure_temp_dir(get_temp_dir(), ...)`,
  drives real SCV owners and `scv_dispatch_main_args`, captures on-disk SDN
  artifacts with `capture_file`, and validates outputs through closed
  `oracle_spec` comparisons.
- If `scv_status` misses a same-size edit, verify SHA-256 content chunking in
  `src/lib/scv/working_copy.spl`.

## Scenarios

### REQ-001 REQ-002 byte-exact SCV core

#### detects same-size byte edits by content identity

_Requirements: `REQ-001`, `REQ-002`_

- Initialize repository, snapshot initial bytes, and overwrite with equal-length content
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: file_write("{root}/a.txt", "one\n") is true
   - Expected: file_write("{root}/a.txt", "two\n") is true
- Query status and verify modified file detection via closed evidence oracle
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Initialize repository, snapshot initial bytes, and overwrite with equal-length content")
val root = _scv_core_repo("same-size")
expect(file_write("{root}/a.txt", "one\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
expect(file_write("{root}/a.txt", "two\n")).to_equal(true)

step("Query status and verify modified file detection via closed evidence oracle")
val status_out = scv_status(root)
val ev = canonical_evidence("scv_status", "scv.core.same_size", [
    evidence_node_at("scv.core.same_size.status", status_out.trim(), 0),
    evidence_node_at("scv.core.same_size.cli_exit", "{scv_dispatch_main_args(root, [\"status\"])}", 1)
])
expect(compare_evidence(ev, oracle_spec("scv.core.same_size", [
    check_exact("scv.core.same_size.status", "M a.txt"),
    check_exact("scv.core.same_size.cli_exit", "0")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

### REQ-005 automatic private snapshots

#### creates private savepoints through auto-snapshot and watch

_Requirements: `REQ-005`_

- Write initial file and invoke auto-snapshot plus single-iteration watch
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/a.txt", "one\n") is true
- Verify private savepoint output tokens against closed oracle
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write initial file and invoke auto-snapshot plus single-iteration watch")
val root = _scv_core_repo("auto")
expect(file_write("{root}/a.txt", "one\n")).to_equal(true)
val auto_out = scv_auto_snapshot(root)
val watch_out = scv_watch(root, 1, 0)

step("Verify private savepoint output tokens against closed oracle")
val ev = canonical_evidence("scv_watch", "scv.core.auto", [
    evidence_node_at("scv.core.auto.has_commit", if auto_out.contains("auto-snapshot commit_"): "true" else: "false", 0),
    evidence_node_at("scv.core.auto.has_watch", if watch_out.contains("watch iterations=1 poll_ms=0"): "true" else: "false", 1)
])
expect(compare_evidence(ev, oracle_spec("scv.core.auto", [
    check_exact("scv.core.auto.has_commit", "true"),
    check_exact("scv.core.auto.has_watch", "true")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

### REQ-006 parser failure does not block private save

#### snapshots invalid source before publication gates pass

_Requirements: `REQ-006`_

- Snapshot syntactically invalid source and run parse-gate
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/bad.spl", "fn bad(\n") is true
- Verify snapshot succeeded and recorded parsed_error state in log
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Snapshot syntactically invalid source and run parse-gate")
val root = _scv_core_repo("parse-err")
expect(file_write("{root}/bad.spl", "fn bad(\n")).to_equal(true)
val snap_out = scv_snapshot(root)
val gate_out = scv_parse_gate(root, "{root}/bad.spl")
val log_out = scv_log(root)

step("Verify snapshot succeeded and recorded parsed_error state in log")
val ev = canonical_evidence("scv_parse_gate", "scv.core.parse_err", [
    evidence_node_at("scv.core.parse_err.snap_ok", if snap_out.contains("snapshot commit_"): "true" else: "false", 0),
    evidence_node_at("scv.core.parse_err.gate_error", if gate_out.contains("parsed_error"): "true" else: "false", 1),
    evidence_node_at("scv.core.parse_err.log_state", if log_out.contains("state=parsed_error"): "true" else: "false", 2)
])
expect(compare_evidence(ev, oracle_spec("scv.core.parse_err", [
    check_exact("scv.core.parse_err.snap_ok", "true"),
    check_exact("scv.core.parse_err.gate_error", "true"),
    check_exact("scv.core.parse_err.log_state", "true")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

### REQ-010 diff views

#### keeps policy diff formatting-aware and detects exact renames

_Requirements: `REQ-010`_

- Snapshot baseline files, add trailing whitespace to a.txt, and rename old.txt
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: file_write("{root}/a.txt", "alpha\n") is true
   - Expected: file_write("{root}/old.txt", "payload\n") is true
   - Expected: file_write("{root}/a.txt", "alpha   \n") is true
   - Expected: file_rename("{root}/old.txt", "{root}/new.txt") is true
- Run diff --ignore-formatting and verify rename without spurious whitespace modification
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Snapshot baseline files, add trailing whitespace to a.txt, and rename old.txt")
val root = _scv_core_repo("diff")
expect(file_write("{root}/a.txt", "alpha\n")).to_equal(true)
expect(file_write("{root}/old.txt", "payload\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
expect(file_write("{root}/a.txt", "alpha   \n")).to_equal(true)
expect(file_rename("{root}/old.txt", "{root}/new.txt")).to_equal(true)

step("Run diff --ignore-formatting and verify rename without spurious whitespace modification")
val diff_out = scv_diff(root, "--ignore-formatting")
val ev = canonical_evidence("scv_diff", "scv.core.diff", [
    evidence_node_at("scv.core.diff.renamed", if diff_out.contains("renamed old.txt -> new.txt"): "true" else: "false", 0),
    evidence_node_at("scv.core.diff.modified_a", if diff_out.contains("modified a.txt"): "true" else: "false", 1)
])
expect(compare_evidence(ev, oracle_spec("scv.core.diff", [
    check_exact("scv.core.diff.renamed", "true"),
    check_exact("scv.core.diff.modified_a", "false")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

### REQ-014 Simple DB reuse

#### writes object index through the shared SDN database library

_Requirements: `REQ-014`_

- Snapshot a tracked file and rebuild the SDN object index
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/a.txt", "payload\n") is true
- Verify object_index.sdn exists on disk and contains canonical SDN table header
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Snapshot a tracked file and rebuild the SDN object index")
val root = _scv_core_repo("db-index")
expect(file_write("{root}/a.txt", "payload\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val idx_out = scv_rebuild_object_index(root)
val idx_path = "{root}/.scv/meta/object_index.sdn"
val idx_body = file_read(idx_path)

step("Verify object_index.sdn exists on disk and contains canonical SDN table header")
val file_ev = file_capture_to_evidence(capture_file(idx_path), "scv.core.idxfile")
expect(compare_evidence(file_ev, oracle_spec("scv.core.idxfile", [
    check_exact("scv.core.idxfile.path", idx_path),
    check_exact("scv.core.idxfile.exists", "true"),
    check_exact("scv.core.idxfile.size_bytes", "{idx_body.len()}"),
    check_exact("scv.core.idxfile.sha256", sha256_text(idx_body))
])).status).to_equal(EvidenceStatus.passed)
expect(idx_out).to_contain("db-index objects=")
expect(idx_body).to_contain("objects |id, kind, path, size, valid|")
dir_remove_all(root)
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

- **Requirements:** `doc/02_requirements/language/tools/scv.md`
- **Plan:** `doc/03_plan/app/misc/scv.md`
- **Design:** `doc/05_design/app/tools/scv.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
