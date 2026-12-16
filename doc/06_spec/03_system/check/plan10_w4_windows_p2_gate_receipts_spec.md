# Plan 10 Wave W4 Windows P2 Verification & HOLD TODO Audit Specification

> Purpose: verifies that the Wave W4 receipt report, core-C Win32 environment

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 10 Wave W4 Windows P2 Verification & HOLD TODO Audit Specification

Purpose: verifies that the Wave W4 receipt report, core-C Win32 environment

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test\03_system\check\plan10_w4_windows_p2_gate_receipts_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: verifies that the Wave W4 receipt report, core-C Win32 environment
snapshot selfcheck receipts, GNU Stage 2 / PE census selftest receipts,
seed path-normalization ancestry checks, and v2 reviewed classifications and
blockers across all 7 P2 bugs and 3 HOLD/blocked TODOs are present without
premature closures.
Audience: release engineers and Windows verification owners.

## Scenarios

### Plan 10 Wave W4 Windows P2 verification receipts and tracking v2

#### records exact W4 check outputs and preserves non-terminal blockers

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Verify W4 receipt report exists and covers all 10 W4 bug and TODO IDs
   - Expected: hits equals `expected_ids.len()`
- Verify core-C Win32 env snapshot passes and host policy/headroom limits are honest


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W4-RECEIPTS
step("Verify W4 receipt report exists and covers all 10 W4 bug and TODO IDs")
expect(file_exists(REPORT_PATH)).to_be(true)
val report = file_read_text(REPORT_PATH)
val expected_ids = [
    "bug:armv7_windows_backend_plugin_target_rejected_2026_10_26",
    "bug:bootstrap-builder-owner-native-string-methods-2026-09-30",
    "bug:windows_extern_census_symbol_sources_2026-11-07",
    "bug:windows_stage_runnable_pe_admission_2026-11-07",
    "bug:windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07",
    "bug:native_build_inprocess_link_access_violation_2026-11-05",
    "bug:windows_env_snapshot_drops_explicit_empty_2026_11_10",
    "todo:1156",
    "todo:1220",
    "todo:1098"
]
var hits = 0
for rid in expected_ids:
    if report.contains(rid):
        hits = hits + 1
expect(hits).to_equal(expected_ids.len())

step("Verify core-C Win32 env snapshot passes and host policy/headroom limits are honest")
expect(report).to_contain("windows_env_snapshot: PASS (20 checks, 0 failures)")
expect(report).to_contain("windows_env_snapshot_failures: PASS (8 checks, 0 failures)")
expect(report).to_contain("check-windows-gnu-stage2-symbols.shs --selftest")
expect(report).to_contain("24576 MiB")
```

</details>

#### tracking v2 shards and HOLD/blocked TODO rows

#### upgrades all W4 bug shards and TODOs to reviewed with explicit blockers

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Verify all 7 W4 bug shards carry reviewed classification and bug_blockers
   - Expected: reviewed_count equals `shard_ids.len()`
- Verify passing C and spec receipts are recorded without empty receipts on held guards
   - Expected: rec_count equals `receipt_shards.len()`
- Verify todo:1156, todo:1220, and todo:1098 carry reviewed classification and todo_blockers


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W4-TRACKING-V2
step("Verify all 7 W4 bug shards carry reviewed classification and bug_blockers")
val shard_ids = [
    "armv7_windows_backend_plugin_target_rejected_2026_10_26",
    "bootstrap-builder-owner-native-string-methods-2026-09-30",
    "windows_extern_census_symbol_sources_2026-11-07",
    "windows_stage_runnable_pe_admission_2026-11-07",
    "windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07",
    "native_build_inprocess_link_access_violation_2026-11-05",
    "windows_env_snapshot_drops_explicit_empty_2026_11_10"
]
var reviewed_count = 0
for bid in shard_ids:
    val p = "doc/08_tracking/bug/db/" + bid + ".sdn"
    val content = file_read_text(p)
    if content.contains(", reviewed, ") and content.contains("bug_blockers |"):
        reviewed_count = reviewed_count + 1
expect(reviewed_count).to_equal(shard_ids.len())

step("Verify passing C and spec receipts are recorded without empty receipts on held guards")
val receipt_shards = [
    "bootstrap-builder-owner-native-string-methods-2026-09-30",
    "windows_extern_census_symbol_sources_2026-11-07",
    "windows_stage_runnable_pe_admission_2026-11-07",
    "native_build_inprocess_link_access_violation_2026-11-05",
    "windows_env_snapshot_drops_explicit_empty_2026_11_10"
]
var rec_count = 0
for rid in receipt_shards:
    val rp = "doc/08_tracking/bug/db/" + rid + ".sdn"
    if file_read_text(rp).contains("bug_acceptance_receipts |"):
        rec_count = rec_count + 1
expect(rec_count).to_equal(receipt_shards.len())

step("Verify todo:1156, todo:1220, and todo:1098 carry reviewed classification and todo_blockers")
val todo_db = file_read_text(TODO_DB_PATH)
expect(todo_db).to_contain("1156, platform_specific, runtime.abi_sffi, verification, reviewed,")
expect(todo_db).to_contain("1156, blk_todo1156_win_seed_hold, dependency, todo:919,")
expect(todo_db).to_contain("1220, platform_specific, runtime.abi_sffi, verification, reviewed,")
expect(todo_db).to_contain("1220, blk_todo1220_owner_decision_11_win32, decision, scripts/check/check-windows-gnu-stage2-symbols.shs,")
expect(todo_db).to_contain("1098, multi_platform, testing.spipe, verification, reviewed,")
expect(todo_db).to_contain("1098, blk_todo1098_enrolled_ssh_gateway, environment, todo:457,")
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


</details>
