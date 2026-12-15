# Plan 10 Wave W2 Windows P1 Gate & Runtime Verification Specification

> Purpose: verifies that the Wave W2 native Windows P1 receipt report, the surgical

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 10 Wave W2 Windows P1 Gate & Runtime Verification Specification

Purpose: verifies that the Wave W2 native Windows P1 receipt report, the surgical

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/check/plan10_w2_windows_p1_gate_receipts_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: verifies that the Wave W2 native Windows P1 receipt report, the surgical
UCRT deprecation fix in `src/runtime/runtime_backend_plugin.c`, and the v2 reviewed
classifications, acceptance receipts, and blocker records across all 10 W2 records
are present and structurally consistent without premature closures.
Audience: release engineers and Windows verification owners.

## Scenarios

### Plan 10 Wave W2 Windows P1 receipts and tracking v2

#### records exact Windows P1 receipt outcomes and keeps non-terminal blockers honest

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Verify W2 receipt report exists and records all 10 P1 records honestly
   - Expected: hits equals `expected_ids.len()`
- Verify UCRT memcpy fix replaced deprecated strcpy in runtime_backend_plugin.c


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W2-RECEIPTS
step("Verify W2 receipt report exists and records all 10 P1 records honestly")
expect(file_exists(REPORT_PATH)).to_be(true)
val report = file_read_text(REPORT_PATH)
val expected_ids = [
    "bug:windows_materialized_consumer_head_inventory_bound_2026-11-08",
    "bug:windows_native_checkout_symlinks_materializer_contract_2026_10_12",
    "bug:windows_production_dynamic_backend_provider_incomplete_2026-10-05",
    "bug:windows_runtime_file_publish_noreplace_long_path_2026-09-14",
    "bug:BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010",
    "bug:bootstrap_rust_toolchain_sysroot_resolution_2026-09-08",
    "bug:msvc_multidrive_retention_loses_stage2_evidence_2026_11_30",
    "bug:windows_bootstrap_cmp_authority_missing",
    "bug:windows_core_http_client_unavailable_2026_10_27",
    "todo:931"
]
var hits = 0
for rid in expected_ids:
    if report.contains(rid):
        hits = hits + 1
expect(hits).to_equal(expected_ids.len())
expect(report).to_contain("rt_http_winhttp_loopback_selfcheck: PASS")
expect(report).to_contain("cases=5 checks=97 failures=0")

step("Verify UCRT memcpy fix replaced deprecated strcpy in runtime_backend_plugin.c")
val plugin_c = file_read_text(PLUGIN_C_PATH)
expect(plugin_c).to_contain("memcpy(out, \"x86_64\", 7)")
expect(plugin_c).to_contain("memcpy(out, \"aarch64\", 8)")
```

</details>

#### tracking v2 shards and blocked TODO rows

#### upgrades all W2 bug shards and todo:931 to reviewed with explicit blockers

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Verify W2 bug shards carry reviewed classification, receipts, and blockers
   - Expected: reviewed_count equals `shard_ids.len()`
- Verify todo:931 remains blocked with reviewed classification and blocker


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W2-TRACKING-V2
step("Verify W2 bug shards carry reviewed classification, receipts, and blockers")
val shard_ids = [
    "windows_materialized_consumer_head_inventory_bound_2026-11-08",
    "windows_native_checkout_symlinks_materializer_contract_2026_10_12",
    "windows_production_dynamic_backend_provider_incomplete_2026-10-05",
    "windows_runtime_file_publish_noreplace_long_path_2026-09-14",
    "BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010",
    "bootstrap_rust_toolchain_sysroot_resolution_2026-09-08",
    "msvc_multidrive_retention_loses_stage2_evidence_2026_11_30",
    "windows_bootstrap_cmp_authority_missing",
    "windows_core_http_client_unavailable_2026_10_27"
]
var reviewed_count = 0
for bid in shard_ids:
    val p = "doc/08_tracking/bug/db/" + bid + ".sdn"
    val content = file_read_text(p)
    if content.contains(", reviewed, ") and content.contains("bug_acceptance_receipts |") and content.contains("bug_blockers |"):
        reviewed_count = reviewed_count + 1
expect(reviewed_count).to_equal(shard_ids.len())

step("Verify todo:931 remains blocked with reviewed classification and blocker")
val todo_db = file_read_text(TODO_DB_PATH)
expect(todo_db).to_contain("931, platform_specific, testing.test_runner, verification, reviewed,")
expect(todo_db).to_contain("931, blk_todo931_p4_binary, dependency, todo:929,")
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
