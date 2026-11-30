# SCV Immutable Tags and Path Unification Acceptance

> SCV release and snapshot tags (`T-1` through `T-4`) are immutable references stored under `.scv/meta/tags` (with read-only legacy fallback to `.scv/meta/tags.sdn`). Publishing a tag appends a corresponding operation-log entry (`tag-set <name>`), rolls back the tag file if the operation write fails, refuses overwrites of an already-published tag name, and verifies single-binding + operation-log parity through `scv_tag_verify_immutable`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Immutable Tags and Path Unification Acceptance

SCV release and snapshot tags (`T-1` through `T-4`) are immutable references stored under `.scv/meta/tags` (with read-only legacy fallback to `.scv/meta/tags.sdn`). Publishing a tag appends a corresponding operation-log entry (`tag-set <name>`), rolls back the tag file if the operation write fails, refuses overwrites of an already-published tag name, and verifies single-binding + operation-log parity through `scv_tag_verify_immutable`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md |
| Design | doc/05_design/app/tools/scv.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_tags_immutability_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV release and snapshot tags (`T-1` through `T-4`) are immutable references stored
under `.scv/meta/tags` (with read-only legacy fallback to `.scv/meta/tags.sdn`).
Publishing a tag appends a corresponding operation-log entry (`tag-set <name>`),
rolls back the tag file if the operation write fails, refuses overwrites of an
already-published tag name, and verifies single-binding + operation-log parity
through `scv_tag_verify_immutable`.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md
**Design:** doc/05_design/app/tools/scv.md
**Research:** doc/01_research/app/tools/scv.md

## Syntax

Manage and verify immutable SCV tags via CLI dispatch or `std.scv.refs`:

```text
scv tag-set <name> <commit>
scv tag-list
scv tag-verify <name>
scv tag verify <name>
```

## Examples

```simple
val set_res = scv_tag_set(root, "v1.0.0", commit_id)
val ver_res = scv_tag_verify_immutable(root, "v1.0.0")
```

## Verification and Troubleshooting

Every scenario isolates a temporary SCV repository via `secure_temp_dir(get_temp_dir(), ...)`,
captures `.scv/meta/tags` bytes via `capture_file`, and validates the exact file
existence, size, and SHA-256 digest through closed `oracle_spec` assertions.

- If `scv_tag_verify_immutable` reports `ERROR missing tag op-log record`, verify
  that the tag was created with `scv_tag_set` rather than manual file edits.
- If `scv_tag_set` fails with `ERROR tag already exists`, choose a new immutable
  tag name; in-place tag mutation is prohibited by `T-1`.

## Scenarios

### SCV tag immutability and path unification acceptance (T-1..T-4)

#### refuses tag overwrite and preserves original tag file bytes T-1

_Requirements: `REQ-SCV-TAG-T1`_

- Publish immutable tag v1.0.0 onto first commit
   - Text capture: after_step
- Attempt to overwrite v1.0.0 with second commit and verify refusal plus unchanged tags file
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: dup equals `ERROR tag already exists: v1.0.0\n`
   - Expected: scv_tag_get(root, "v1.0.0") equals `c1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish immutable tag v1.0.0 onto first commit")
val root = _tag_sys_repo("t1")
val c1 = _tag_sys_commit(root, "c1", "")
val c2 = _tag_sys_commit(root, "c2", c1)
val res1 = scv_tag_set(root, "v1.0.0", c1)
expect(res1).to_start_with("tag v1.0.0 {c1} op_")
val expected_body = "v1.0.0|{c1}\n"
val expected_sha = sha256_text(expected_body)

step("Attempt to overwrite v1.0.0 with second commit and verify refusal plus unchanged tags file")
val dup = scv_tag_set(root, "v1.0.0", c2)
expect(dup).to_equal("ERROR tag already exists: v1.0.0\n")
expect(scv_tag_get(root, "v1.0.0")).to_equal(c1)
val cap = capture_file(scv_tags_path(root))
val ev = file_capture_to_evidence(cap, "t1.tags")
expect(compare_evidence(ev, oracle_spec("t1.tags", [
    check_exact("t1.tags.path", scv_tags_path(root)),
    check_exact("t1.tags.exists", "true"),
    check_exact("t1.tags.size_bytes", "{expected_body.len()}"),
    check_exact("t1.tags.sha256", expected_sha)
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### records operation-log entries on tag set and rolls back when operation write fails T-2

_Requirements: `REQ-SCV-TAG-T2`_

- Publish v1.0 and verify its operation-log entry through CLI dispatch
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: scv_dispatch_main_args(root, ["tag-set", "v1.0", c1]) equals `0`
   - Expected: scv_dispatch_main_args(root, ["tag-verify", "v1.0"]) equals `0`
- Inject corrupt HEAD_OP and confirm failed tag-set v2.0 rolls back meta/tags
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: scv_write_text(scv_head_path(root), "op_missing\n") is true
   - Expected: scv_dispatch_main_args(root, ["tag-set", "v2.0", c2]) equals `1`
   - Expected: file_read(scv_tags_path(root)) equals `before`
   - Expected: scv_tag_get(root, "v2.0") equals ``
- Verify fresh repo removes newly created meta/tags when operation publication fails
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: scv_write_text(scv_head_path(root2), "op_missing\n") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish v1.0 and verify its operation-log entry through CLI dispatch")
val root = _tag_sys_repo("t2")
val c1 = _tag_sys_commit(root, "c1", "")
val c2 = _tag_sys_commit(root, "c2", c1)
expect(scv_dispatch_main_args(root, ["tag-set", "v1.0", c1])).to_equal(0)
expect(scv_dispatch_main_args(root, ["tag-verify", "v1.0"])).to_equal(0)
val before = file_read(scv_tags_path(root))

step("Inject corrupt HEAD_OP and confirm failed tag-set v2.0 rolls back meta/tags")
expect(scv_write_text(scv_head_path(root), "op_missing\n")).to_equal(true)
expect(scv_dispatch_main_args(root, ["tag-set", "v2.0", c2])).to_equal(1)
expect(file_read(scv_tags_path(root))).to_equal(before)
expect(scv_tag_get(root, "v2.0")).to_equal("")

step("Verify fresh repo removes newly created meta/tags when operation publication fails")
val root2 = _tag_sys_repo("t2-new")
val c_only = _tag_sys_commit(root2, "only", "")
expect(scv_write_text(scv_head_path(root2), "op_missing\n")).to_equal(true)
expect(scv_tag_set(root2, "v1.0", c_only)).to_start_with("ERROR")
expect(compare_evidence(file_capture_to_evidence(capture_file(scv_tags_path(root2)), "t2.absent"), oracle_spec("t2.absent", [
    check_exact("t2.absent.path", scv_tags_path(root2)),
    check_exact("t2.absent.exists", "false"),
    check_exact("t2.absent.size_bytes", "0"),
    check_exact("t2.absent.sha256", "")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
dir_remove_all(root2)
```

</details>

#### unifies meta/tags across GC roots, checkpoints, and legacy meta/tags.sdn fallback T-3

_Requirements: `REQ-SCV-TAG-T3`_

- Populate both meta/tags and legacy meta/tags.sdn with distinct commits
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: scv_write_text(scv_tags_path(root), "p1|{c_primary}\n") is true
   - Expected: scv_write_text(scv_legacy_tags_path(root), "l1|{c_legacy}\n") is true
- Verify GC roots and checkpoint sources include both tag paths and fallback listing works
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: file_delete(scv_tags_path(root)) is true
   - Expected: scv_tag_get(root, "l1") equals `c_legacy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Populate both meta/tags and legacy meta/tags.sdn with distinct commits")
val root = _tag_sys_repo("t3")
val tree = scv_write_tree_object(root, [])
val c_primary = scv_write_commit(root, "", tree, "private_dirty")
val c_legacy = scv_write_commit(root, c_primary, tree, "private_dirty")
expect(scv_write_text(scv_tags_path(root), "p1|{c_primary}\n")).to_equal(true)
expect(scv_write_text(scv_legacy_tags_path(root), "l1|{c_legacy}\n")).to_equal(true)

step("Verify GC roots and checkpoint sources include both tag paths and fallback listing works")
val reachable = scv_gc_roots_reachable_checked(root).unwrap()
val ckpt_rels = scv_checkpoint_rel_sources(root)
val ev = canonical_evidence("scv_tag_unification", "t3.unified", [
    evidence_node_at("t3.unified.gc_primary", if scv_line_set_contains(reachable, c_primary): "true" else: "false", 0),
    evidence_node_at("t3.unified.gc_legacy", if scv_line_set_contains(reachable, c_legacy): "true" else: "false", 1),
    evidence_node_at("t3.unified.ckpt_primary", if ckpt_rels.contains("meta/tags"): "true" else: "false", 2),
    evidence_node_at("t3.unified.ckpt_legacy", if ckpt_rels.contains("meta/tags.sdn"): "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("t3.unified", [
    check_exact("t3.unified.gc_primary", "true"),
    check_exact("t3.unified.gc_legacy", "true"),
    check_exact("t3.unified.ckpt_primary", "true"),
    check_exact("t3.unified.ckpt_legacy", "true")
])).status).to_equal(EvidenceStatus.passed)

expect(file_delete(scv_tags_path(root))).to_equal(true)
expect(scv_tag_get(root, "l1")).to_equal(c_legacy)
expect(scv_tag_list(root)).to_contain("l1|{c_legacy}")
dir_remove_all(root)
```

</details>

#### verifies immutable tags and rejects duplicate rows, tampered commits, and missing op-log entries T-4

_Requirements: `REQ-SCV-TAG-T4`_

- Publish a valid tag and confirm scv_tag_verify_immutable reports OK
   - Text capture: after_step
- Inject duplicate tag row and unlogged manual tag row, then confirm strict errors
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: scv_write_text(scv_tags_path(root), "rel-1|{c1}\nrel-1|{c1}\n") is true
   - Expected: scv_write_text(scv_tags_path(root), "manual|{c1}\n") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish a valid tag and confirm scv_tag_verify_immutable reports OK")
val root = _tag_sys_repo("t4")
val c1 = _tag_sys_commit(root, "c1", "")
expect(scv_tag_set(root, "rel-1", c1)).to_start_with("tag rel-1 ")
val ok_ver = scv_tag_verify_immutable(root, "rel-1")
expect(ok_ver).to_start_with("OK tag rel-1 {c1} op=")

step("Inject duplicate tag row and unlogged manual tag row, then confirm strict errors")
expect(scv_write_text(scv_tags_path(root), "rel-1|{c1}\nrel-1|{c1}\n")).to_equal(true)
val dup_err = scv_tag_verify_immutable(root, "rel-1")
expect(scv_write_text(scv_tags_path(root), "manual|{c1}\n")).to_equal(true)
val missing_op_err = scv_tag_verify_immutable(root, "manual")
val absent_err = scv_tag_verify_immutable(root, "absent")

val ev = canonical_evidence("scv_tag_verify", "t4.verify", [
    evidence_node_at("t4.verify.dup_err", dup_err.trim(), 0),
    evidence_node_at("t4.verify.missing_op_err", missing_op_err.trim(), 1),
    evidence_node_at("t4.verify.absent_err", absent_err.trim(), 2)
])
expect(compare_evidence(ev, oracle_spec("t4.verify", [
    check_exact("t4.verify.dup_err", "ERROR duplicate tag: rel-1"),
    check_exact("t4.verify.missing_op_err", "ERROR missing tag op-log record: manual"),
    check_exact("t4.verify.absent_err", "ERROR missing tag: absent")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/language/tools/scv.md`
- **Plan:** `doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md`
- **Design:** `doc/05_design/app/tools/scv.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
