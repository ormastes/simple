# tracking_database_v2_spec

> End-to-end SPipe system specification for Simple Tracking Database v2 (`simple tracking`), verifying the operator workflows across isolated `--root` workspaces for classification, minute effort estimation, acceptance criteria, verification receipts, fail-closed closure gates (`close --dry-run` / `close`), explanation (`show --explain-closure`), list/stats queries, conservative migration dry-runs, byte-preserving `.csm` updates, and 500-row scale sanity. Audience: engineers maintaining `src/app/tracking/main.spl` and the tracking v2 database owner libraries.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# tracking_database_v2_spec

End-to-end SPipe system specification for Simple Tracking Database v2 (`simple tracking`), verifying the operator workflows across isolated `--root` workspaces for classification, minute effort estimation, acceptance criteria, verification receipts, fail-closed closure gates (`close --dry-run` / `close`), explanation (`show --explain-closure`), list/stats queries, conservative migration dry-runs, byte-preserving `.csm` updates, and 500-row scale sanity. Audience: engineers maintaining `src/app/tracking/main.spl` and the tracking v2 database owner libraries.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | [tracking_database.md](../../../../../02_requirements/feature/tracking_database.md) |
| Plan | [tracking_database.md](../../../../../03_plan/sys_test/tracking_database.md) |
| Design | [tracking_db.md](../../../../../05_design/infra/tracking/tracking_db.md) |
| Research | [tracking_database.md](../../../../../01_research/local/tracking_database.md) |
| Source | `test/03_system/app/tracking/feature/tracking_database_v2_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
End-to-end SPipe system specification for Simple Tracking Database v2
(`simple tracking`), verifying the operator workflows across isolated `--root`
workspaces for classification, minute effort estimation, acceptance criteria,
verification receipts, fail-closed closure gates (`close --dry-run` / `close`),
explanation (`show --explain-closure`), list/stats queries, conservative
migration dry-runs, byte-preserving `.csm` updates, and 500-row scale sanity.
Audience: engineers maintaining `src/app/tracking/main.spl` and the tracking v2
database owner libraries.

**Requirements:** [tracking_database.md](../../../../../02_requirements/feature/tracking_database.md)
**Plan:** [tracking_database.md](../../../../../03_plan/sys_test/tracking_database.md)
**Design:** [tracking_db.md](../../../../../05_design/infra/tracking/tracking_db.md)
**Research:** [tracking_database.md](../../../../../01_research/local/tracking_database.md)

## Syntax and Examples
Run with:
`SIMPLE_LIB=src bin/simple test test/03_system/app/tracking/feature/tracking_database_v2_spec.spl --mode=interpreter`
Generate the manual with:
`bin/simple spipe-docgen test/03_system/app/tracking/feature/tracking_database_v2_spec.spl --output doc/06_spec --no-index`
## Compatibility and limitations
Executes real `bin/simple run src/app/tracking/main.spl` CLI processes against
isolated PID/temp `--root` workspaces. Never reads or mutates repository
`doc/08_tracking/**` files.
## Verification guidance and troubleshooting
A failing step prints the subcommand invocation, exit code, and stdout/stderr
capture so CLI flag parsing, policy verdicts, or `.csm` sealing regressions can
be reproduced directly against the temp workspace fixture.

## Scenarios

### Tracking Database v2 end-to-end CLI workflow

#### classifies, estimates, defines acceptance, verifies, and gates bug closure across sharded storage

- Initialize isolated tracking workspace with frozen bug_db.sdn and sealed todo/feature/task DBs
- Classify bug_sys_common as reviewed common compiler.mir and update todo 10 in place
   - Expected: c_code equals `0`
   - Expected: tc_code equals `0`
   - Expected: csm_verify(todo_path, read_text(todo_path)).state equals `CSM_OK`
- Record minute effort estimates and an unknown blocker estimate without zero coercion
   - Expected: e1_code equals `0`
   - Expected: e2_code equals `0`
- Attach an acceptance criterion requiring backend=llvm and verify fail-closed refusal on wrong route
   - Expected: a_code equals `0`
   - Expected: v_bad_code equals `0`
   - Expected: dry_bad_code != 0 is true
- Record valid LLVM AOT passing receipt, confirm close --dry-run and close succeed, and inspect explanation
   - Expected: v_ok_code equals `0`
   - Expected: dry_ok_code equals `0`
   - Expected: close_code equals `0`
   - Expected: show_code equals `0`
- Refuse closure of unknown-scope bug even if a pass receipt is attached
   - Expected: unk_dry_code != 0 is true
- Verify durable bug shard state, frozen legacy bug_db.sdn bytes, and list/stats/migration outputs
   - Expected: read_text(bug_path) equals `frozen_bug_before`
   - Expected: file_exists(bug_shard_dir(bug_path) + "/bug_sys_common.sdn") is true
   - Expected: tracking_applicability_to_text(bug_cls.applicability) equals `common`
   - Expected: tracking_component_to_text(bug_cls.component) equals `compiler.mir`
   - Expected: tracking_confidence_to_text(bug_cls.confidence) equals `reviewed`
   - Expected: read_latest_estimates_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common")[0].likely_min equals `Some(30)`
   - Expected: read_acceptance_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common").len() equals `1`
   - Expected: read_receipts_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common").len() equals `2`
   - Expected: read_disposition_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common").unwrap().decision_ref equals `pr-101`
   - Expected: tracking_component_to_text(todo_cls.component) equals `core_lib.database`
   - Expected: list_code equals `0`
   - Expected: stats_code equals `0`
   - Expected: mig_code equals `0`
   - Expected: dir_remove_all(root) is true
- Retain the closed bug's prior fix evidence and refuse closure after a contradictory failure receipt
     - Expected: the fixture counterexample exits 1, reports the exact observed value, and the CLI persists its failure receipt.
     - Expected: Both dry-run and real close refuse the contradictory evidence even when the original passing receipt is selected. The sealed shard and sidecar retain their bytes, the previous decision, and both source and artifact bindings.
     - Scope: a controlled shell comparator generates the failure. The LLVM route and revisions are fixture metadata.


<details>
<summary>Executable SSpec</summary>

Runnable source: 132 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val repo = repo_pwd()
val root = v2_temp_root("track-v2-sys-main")

step("Initialize isolated tracking workspace with frozen bug_db.sdn and sealed todo/feature/task DBs")
val (bug_path, todo_path, _feat_path) = seed_tracking_workspace(root)
val frozen_bug_before = read_text(bug_path)

step("Classify bug_sys_common as reviewed common compiler.mir and update todo 10 in place")
val (c_code, c_out, c_err) = run_tracking_cli(
    repo,
    "classify --root=\"" + root + "\" --tracker=bug bug_sys_common --scope=common --component=compiler.mir --work-kind=implementation --confidence=reviewed --review=pr-101 --format=sdn"
)
expect(c_code).to_equal(0)
expect(c_out + c_err).to_contain("bug_sys_common")

val (tc_code, _tc_out, _tc_err) = run_tracking_cli(
    repo,
    "classify --root=\"" + root + "\" --tracker=todo 10 --scope=common --component=core_lib.database --work-kind=implementation --confidence=reviewed --review=pr-102"
)
expect(tc_code).to_equal(0)
expect(csm_verify(todo_path, read_text(todo_path)).state).to_equal(CSM_OK)

step("Record minute effort estimates and an unknown blocker estimate without zero coercion")
val (e1_code, _e1_out, _e1_err) = run_tracking_cli(
    repo,
    "estimate --root=\"" + root + "\" --tracker=bug bug_sys_common --phase=fix --metric=active --minutes=15:30:60 --confidence=high"
)
expect(e1_code).to_equal(0)
val (e2_code, _e2_out, _e2_err) = run_tracking_cli(
    repo,
    "estimate --root=\"" + root + "\" --tracker=bug bug_sys_unknown --phase=triage --metric=active --unknown --reason=untriaged"
)
expect(e2_code).to_equal(0)

step("Attach an acceptance criterion requiring backend=llvm and verify fail-closed refusal on wrong route")
val (a_code, _a_out, _a_err) = run_tracking_cli(
    repo,
    "acceptance --root=\"" + root + "\" --tracker=bug bug_sys_common --criterion=crit_llvm --test=test/01_unit/mir_lower_spec.spl --route=llvm_aot --policy=one_eligible --backend=llvm --mode=aot"
)
expect(a_code).to_equal(0)

val (v_bad_code, _vb_out, _vb_err) = run_tracking_cli(
    repo,
    "verify --root=\"" + root + "\" --tracker=bug bug_sys_common --criterion=crit_llvm --receipt=rec_interp --result=pass --executed=3 --env=linux-x86_64 --mode=interpreter --backend=cranelift --stage=stage1 --source-sha=abc1234 --evidence=build/interp.log"
)
expect(v_bad_code).to_equal(0)

val (dry_bad_code, dry_bad_out, dry_bad_err) = run_tracking_cli(
    repo,
    "close --root=\"" + root + "\" --tracker=bug bug_sys_common --dry-run --format=json"
)
expect(dry_bad_code != 0).to_equal(true)
expect(dry_bad_out + dry_bad_err).to_contain("refused_wrong_route")

step("Record valid LLVM AOT passing receipt, confirm close --dry-run and close succeed, and inspect explanation")
val fix_sha = "8493193ec5f9b9887391ffb03d1f4f155f4096f6"
val fix_evidence = root + "/llvm-fix.log"
val fix_log = "fixture: four LLVM checks passed\n"
val fix_digest = sha256_text(fix_log)
expect(file_write(fix_evidence, fix_log)).to_equal(true)
val (v_ok_code, _vo_out, _vo_err) = run_tracking_cli(
    repo,
    "verify --root=\"" + root + "\" --tracker=bug bug_sys_common --criterion=crit_llvm --receipt=rec_llvm --result=pass --executed=4 --env=linux-x86_64 --mode=aot --backend=llvm --stage=stage2 --source-sha=" + fix_sha + " --artifact=" + fix_digest + " --evidence=\"" + fix_evidence + "\""
)
expect(v_ok_code).to_equal(0)

val (dry_ok_code, dry_ok_out, dry_ok_err) = run_tracking_cli(
    repo,
    "close --root=\"" + root + "\" --tracker=bug bug_sys_common --dry-run --format=sdn"
)
expect(dry_ok_code).to_equal(0)
expect(dry_ok_out + dry_ok_err).to_contain("allowed_common_global")

val (close_code, close_out, _close_err) = run_tracking_cli(
    repo,
    "close --root=\"" + root + "\" --tracker=bug bug_sys_common --receipt=rec_llvm --review=pr-101"
)
expect(close_code).to_equal(0)
expect(close_out).to_contain("bug_sys_common")

val (show_code, show_out, _show_err) = run_tracking_cli(
    repo,
    "show --root=\"" + root + "\" --tracker=bug bug_sys_common --explain-closure --format=markdown"
)
expect(show_code).to_equal(0)
expect(show_out).to_contain("allowed_common_global")
expect(show_out).to_contain("compiler.mir")

step("Refuse closure of unknown-scope bug even if a pass receipt is attached")
val (unk_dry_code, unk_dry_out, unk_dry_err) = run_tracking_cli(
    repo,
    "close --root=\"" + root + "\" --tracker=bug bug_sys_unknown --dry-run --format=json"
)
expect(unk_dry_code != 0).to_equal(true)
expect(unk_dry_out + unk_dry_err).to_contain("needs_triage")

step("Verify durable bug shard state, frozen legacy bug_db.sdn bytes, and list/stats/migration outputs")
expect(read_text(bug_path)).to_equal(frozen_bug_before)
expect(file_exists(bug_shard_dir(bug_path) + "/bug_sys_common.sdn")).to_equal(true)
val merged_bug = load_bug_database_checked(bug_path).unwrap()
val bug_cls = merged_bug.classification("bug_sys_common").unwrap()
expect(tracking_applicability_to_text(bug_cls.applicability)).to_equal("common")
expect(tracking_component_to_text(bug_cls.component)).to_equal("compiler.mir")
expect(tracking_confidence_to_text(bug_cls.confidence)).to_equal("reviewed")
expect(read_latest_estimates_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common")[0].likely_min).to_equal(Some(30))
expect(read_acceptance_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common").len()).to_equal(1)
expect(read_receipts_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common").len()).to_equal(2)
expect(read_disposition_in_db(merged_bug.db, TrackingKind.Bug, "bug_sys_common").unwrap().decision_ref).to_equal("pr-101")

step("Retain the closed bug's prior fix evidence and refuse closure after a contradictory failure receipt")
val failing_sha = "578374c56e9e6de27a218a003737c9ba3317ef67"
val counterexample = run("/bin/sh", ["-c", "printf 'fixture: expected 7, observed 8\\n'; test 8 = 7"])
expect(counterexample.exit_code).to_equal(1)
expect(counterexample.stdout).to_equal("fixture: expected 7, observed 8\n")
val failing_evidence = root + "/llvm-counterexample.log"
val failing_digest = sha256_text(counterexample.stdout)
expect(file_write(failing_evidence, counterexample.stdout)).to_equal(true)
val (fail_code, fail_out, fail_err) = run_tracking_cli(
    repo,
    "verify --root=\"" + root + "\" --tracker=bug bug_sys_common --criterion=crit_llvm --receipt=rec_llvm_counterexample --result=fail --executed=1 --env=linux-x86_64 --mode=aot --backend=llvm --stage=stage2 --source-sha=" + failing_sha + " --artifact=" + failing_digest + " --evidence=\"" + failing_evidence + "\""
)
expect(fail_code).to_equal(0)
expect(fail_out + fail_err).to_contain("status unchanged")
val shard_dir = bug_shard_dir(bug_path)
val bug_shard = shard_dir + "/bug_sys_common.sdn"
val shard_after_append = read_text(bug_shard)
expect(csm_verify(bug_shard, shard_after_append).state).to_equal(CSM_OK)
var seal_path = ""
for name in dir_list_optional(shard_dir).unwrap():
    if name.starts_with("bug_sys_common.") and name.ends_with(".csm"):
        seal_path = shard_dir + "/" + name
expect(seal_path != "").to_equal(true)
val seal_after_append = read_text(seal_path)
expect(seal_after_append != "").to_equal(true)

val close_args = "close --root=\"" + root + "\" --tracker=bug bug_sys_common --receipt=rec_llvm --format=json"
val (refusal_code, refusal_out, refusal_err) = run_tracking_cli(repo, close_args + " --dry-run")
expect(refusal_code).to_equal(1)
expect(refusal_out + refusal_err).to_contain("refused_contradictory_failure")
expect(refusal_out + refusal_err).to_contain("rec_llvm_counterexample")
val (close_again_code, close_again_out, close_again_err) = run_tracking_cli(repo, close_args)
expect(close_again_code).to_equal(1)
expect(close_again_out + close_again_err).to_contain("refused_contradictory_failure")
expect(read_text(bug_shard)).to_equal(shard_after_append)
expect(read_text(seal_path)).to_equal(seal_after_append)
expect(csm_verify(bug_shard, read_text(bug_shard)).state).to_equal(CSM_OK)
val after_failure = load_bug_database_checked(bug_path).unwrap()
expect(after_failure.get_bug("bug_sys_common").unwrap().status).to_equal(BugStatus.Closed)
val disposition = read_disposition_in_db(after_failure.db, TrackingKind.Bug, "bug_sys_common").unwrap()
expect(disposition.decision_ref).to_equal("pr-101")
expect(disposition.accepted_receipt_set).to_equal("rec_llvm")
expect(read_text(bug_path)).to_equal(frozen_bug_before)
val receipts = read_receipts_in_db(after_failure.db, TrackingKind.Bug, "bug_sys_common")
expect(receipts.len()).to_equal(3)
var saw_fix = false
var saw_failure = false
for receipt in receipts:
    if receipt.receipt_id == "rec_llvm":
        saw_fix = true
        expect(receipt.result).to_equal(TrackingReceiptOutcome.Pass)
        expect(receipt.source_sha).to_equal(fix_sha)
        expect(receipt.artifact_digest).to_equal(fix_digest)
        expect(receipt.evidence_ref).to_equal(fix_evidence)
        expect(sha256_text(read_text(receipt.evidence_ref))).to_equal(receipt.artifact_digest)
    elif receipt.receipt_id == "rec_llvm_counterexample":
        saw_failure = true
        expect(receipt.result).to_equal(TrackingReceiptOutcome.Fail)
        expect(receipt.source_sha).to_equal(failing_sha)
        expect(receipt.artifact_digest).to_equal(failing_digest)
        expect(receipt.evidence_ref).to_equal(failing_evidence)
        expect(receipt.executed_count).to_equal(1)
        expect(sha256_text(read_text(receipt.evidence_ref))).to_equal(receipt.artifact_digest)
expect(saw_fix).to_equal(true)
expect(saw_failure).to_equal(true)

val loaded_todo = SdnDatabase.load(todo_path).unwrap()
val todo_cls = effective_classification_in_db(loaded_todo, TODO_CLASSIFICATION_TABLE, "todo_id", "10").unwrap()
expect(tracking_component_to_text(todo_cls.component)).to_equal("core_lib.database")

val (list_code, list_out, _list_err) = run_tracking_cli(
    repo,
    "list --root=\"" + root + "\" --tracker=bug --format=json"
)
expect(list_code).to_equal(0)
expect(list_out).to_contain("bug_sys_common")
expect(list_out).to_contain("bug_sys_unknown")

val (stats_code, stats_out, _stats_err) = run_tracking_cli(
    repo,
    "stats --root=\"" + root + "\" --include-estimates --format=sdn"
)
expect(stats_code).to_equal(0)
expect(stats_out).to_contain("30")
expect(stats_out).to_contain("unknown")

val (mig_code, mig_out, _mig_err) = run_tracking_cli(
    repo,
    "migration --root=\"" + root + "\" --dry-run --apply-candidates --format=markdown"
)
expect(mig_code).to_equal(0)
expect(mig_out).to_contain("task_sys_1")

expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### handles a 500-row synthetic tracking database query and side-table write cleanly

- Generate a 500-row sealed todo_db.sdn fixture
   - Expected: dir_create_all(todo_dir) is true
   - Expected: csm_write_sealed(todo_path, lines.join("\n") + "\n") is true
- Classify item 500 and query list/stats across all 500 rows
   - Expected: cls_code equals `0`
   - Expected: csm_verify(todo_path, read_text(todo_path)).state equals `CSM_OK`
   - Expected: list_code equals `0`
   - Expected: stats_code equals `0`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val repo = repo_pwd()
val root = v2_temp_root("track-v2-sys-500")

step("Generate a 500-row sealed todo_db.sdn fixture")
val todo_dir = root + "/doc/08_tracking/todo"
expect(dir_create_all(todo_dir)).to_equal(true)
var lines: [text] = [
    "todos |id, keyword, area, priority, description, file, line, issue, blocked, status, valid|"
]
var i = 1
while i <= 500:
    lines.push("    {i}, TODO, compiler, P2, \"synthetic item {i}\", src/compiler/50.mir/mod.spl, {i}, , \"\", open, true")
    i = i + 1
val todo_path = todo_dir + "/todo_db.sdn"
expect(csm_write_sealed(todo_path, lines.join("\n") + "\n")).to_equal(true)

step("Classify item 500 and query list/stats across all 500 rows")
val (cls_code, _cls_out, _cls_err) = run_tracking_cli(
    repo,
    "classify --root=\"" + root + "\" --tracker=todo 500 --scope=common --component=compiler.mir --work-kind=implementation --confidence=reviewed --review=rev-500"
)
expect(cls_code).to_equal(0)
expect(csm_verify(todo_path, read_text(todo_path)).state).to_equal(CSM_OK)

val (list_code, list_out, _list_err) = run_tracking_cli(
    repo,
    "list --root=\"" + root + "\" --tracker=todo --format=sdn"
)
expect(list_code).to_equal(0)
expect(list_out).to_contain("500")

val (stats_code, stats_out, _stats_err) = run_tracking_cli(
    repo,
    "stats --root=\"" + root + "\" --tracker=todo --include-estimates --format=json"
)
expect(stats_code).to_equal(0)
expect(stats_out).to_contain("500")

expect(dir_remove_all(root)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `[tracking_database.md](../../../../../02_requirements/feature/tracking_database.md)`
- **Plan:** `[tracking_database.md](../../../../../03_plan/sys_test/tracking_database.md)`
- **Design:** `[tracking_db.md](../../../../../05_design/infra/tracking/tracking_db.md)`
- **Research:** `[tracking_database.md](../../../../../01_research/local/tracking_database.md)`


</details>
