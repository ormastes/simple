# SCV Stable Logical Change Identity Specification

> Logical change identifiers (`change_<hash>`) remain invariant when a commit advances through verification state transitions (`private_dirty -> test_ok`). Rewriting commit verification state creates a successor commit while retaining the exact logical change identifier in `scv_log`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Stable Logical Change Identity Specification

Logical change identifiers (`change_<hash>`) remain invariant when a commit advances through verification state transitions (`private_dirty -> test_ok`). Rewriting commit verification state creates a successor commit while retaining the exact logical change identifier in `scv_log`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/app/misc/scv.md |
| Design | doc/05_design/app/tools/scv.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_change_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Logical change identifiers (`change_<hash>`) remain invariant when a commit
advances through verification state transitions (`private_dirty -> test_ok`).
Rewriting commit verification state creates a successor commit while retaining
the exact logical change identifier in `scv_log`.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/app/misc/scv.md
**Design:** doc/05_design/app/tools/scv.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val before = scv_log(root)
val marked = scv_mark_current_state(root, scv_state_test_ok())
val after = scv_log(root)
```

## Verification and Troubleshooting

- Runs portably using `secure_temp_dir(get_temp_dir(), ...)` and pure-Simple
  SCV owners without `/bin/sh`, verifying logical change ID correlation via
  `check_bind` and `check_same_as`.
- If the change ID changes after `scv_mark_current_state`, verify
  `scv_write_commit_with_change` is called when `change != ""`.

## Scenarios

### REQ-003 stable change ids

#### keeps a logical change id across state rewrites

_Requirements: `REQ-003`_

- Create an initial snapshot and capture its commit and logical change id
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: scv_init_repo(root) equals `initialized\n`
   - Expected: file_write("{root}/a.txt", "payload\n") is true
- Rewrite commit state to test_ok and correlate logical change id across logs
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an initial snapshot and capture its commit and logical change id")
val root = secure_temp_dir(get_temp_dir(), "scv-change-").unwrap()
expect(scv_init_repo(root)).to_equal("initialized\n")
expect(file_write("{root}/a.txt", "payload\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val before_commit = scv_read_workspace_commit(root)
val before_change = scv_commit_change(root, before_commit)
val before_log = scv_log(root)

step("Rewrite commit state to test_ok and correlate logical change id across logs")
expect(scv_mark_current_state(root, scv_state_test_ok())).to_start_with("state test_ok ")
val after_commit = scv_read_workspace_commit(root)
val after_change = scv_commit_change(root, after_commit)
val after_log = scv_log(root)

val ev = canonical_evidence("scv_change", "scv.change.stable", [
    evidence_node_at("scv.change.stable.before_id", before_change, 0),
    evidence_node_at("scv.change.stable.after_id", after_change, 1),
    evidence_node_at("scv.change.stable.before_has_commit", if before_log.contains("commit commit_"): "true" else: "false", 2),
    evidence_node_at("scv.change.stable.after_has_test_ok", if after_log.contains("state=test_ok"): "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("scv.change.stable", [
    check_bind("scv.change.stable.before_id", "cid"),
    check_same_as("scv.change.stable.after_id", "cid"),
    check_exact("scv.change.stable.before_has_commit", "true"),
    check_exact("scv.change.stable.after_has_test_ok", "true")
])).status).to_equal(EvidenceStatus.passed)
expect(before_change).to_start_with("change_")
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/language/tools/scv.md`
- **Plan:** `doc/03_plan/app/misc/scv.md`
- **Design:** `doc/05_design/app/tools/scv.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
