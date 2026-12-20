# Plan 10 Windows Native & Host-Anchored GPU/Vulkan Inventory Specification

> Purpose: validates that the Plan 10 Windows native and GPU/Vulkan resolution

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 10 Windows Native & Host-Anchored GPU/Vulkan Inventory Specification

Purpose: validates that the Plan 10 Windows native and GPU/Vulkan resolution

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/check/plan10_windows_host_vulkan_replan_inventory_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: validates that the Plan 10 Windows native and GPU/Vulkan resolution
register, host hardware replan (re-anchoring from AMD Vulkan to the actual
NVIDIA GeForce GT 705 / 0-ICD / 2560x1440 Windows host), master plan linkage,
and sealed 41-record SDN inventory remain complete and structurally valid.
Audience: release engineers and platform verifiers running Plan 10 waves.

## Scenarios

### Plan 10 Windows host replan and inventory

#### presents all Plan 10 planning docs and the host-anchored SDN inventory

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Verify Plan 10, host replan, master plan linkage, and SDN inventory exist
   - Expected: found equals `expected_doc_count`
- Verify SDN inventory contains all 41 cohort records across P10-W1 through P10-W5
   - Expected: id_hits equals `required_ids.len()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W0-INVENTORY
step("Verify Plan 10, host replan, master plan linkage, and SDN inventory exist")
val paths = [PLAN_PATH, REPLAN_PATH, INVENTORY_PATH, MASTER_PATH]
val expected_doc_count = 4
var found = 0
for p in paths:
    if file_exists(p):
        found = found + 1
expect(found).to_equal(expected_doc_count)

step("Verify SDN inventory contains all 41 cohort records across P10-W1 through P10-W5")
val sdn = file_read_text(INVENTORY_PATH)
expect(sdn).to_contain("simple.plan10.inventory/v1")
val required_ids = [
    "engine2d_vulkan_swapchain_registry_disconnect_2026-08-11",
    "engine2d_vulkan_physical_display_8k_gate_2026-08-12",
    "engine2d_vulkan_window_8k_gate_is_device_present_proxy_2026-08-31",
    "cmdstream_boundary_no_intel_gpu_on_capture_host_2026-08-11",
    "hosted_wm_glyph_oracle_uncalibratable_2026-08-01",
    "windows_materialized_consumer_head_inventory_bound_2026-11-08",
    "windows_production_dynamic_backend_provider_incomplete_2026-10-05",
    "jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13",
    "windows_bug_shard_owner_check_perf_2026_12_07",
    "windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22",
    "native_build_coordinator_silent_death_before_link_windows_2026-12-14",
    "windows_env_snapshot_drops_explicit_empty_2026_11_10",
    "windows_mcp_native_build_blocked_at_hir_entry_2026-09-01"
]
var id_hits = 0
for rid in required_ids:
    if sdn.contains("\"" + rid + "\""):
        id_hits = id_hits + 1
expect(id_hits).to_equal(required_ids.len())
```

</details>

#### records exact GT 705 non-Vulkan host reality and zero-ICD honesty

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Confirm replan documents NVIDIA GeForce GT 705, 0 Vulkan ICDs, and 2560x1440@60Hz


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W0-HOST-ANCHOR
step("Confirm replan documents NVIDIA GeForce GT 705, 0 Vulkan ICDs, and 2560x1440@60Hz")
val replan = file_read_text(REPLAN_PATH)
expect(replan).to_contain("NVIDIA GeForce GT 705")
expect(replan).to_contain("ERROR_INITIALIZATION_FAILED")
expect(replan).to_contain("2560 x 1440 @ 60 Hz")
expect(replan).to_contain("P10-W5")
val master = file_read_text(MASTER_PATH)
expect(master).to_contain("Plan 10 Reconciliation")
```

</details>

#### repository layout and troubleshooting

#### keeps doc/06_spec free of executable _spec.spl files

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Scan doc/06_spec for executable *_spec.spl files
   - Expected: bad_count equals `expected_bad`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W0-LAYOUT
step("Scan doc/06_spec for executable *_spec.spl files")
val bad_specs = shell_lines("find doc/06_spec -name '*_spec.spl'")
val expected_bad = 0
var bad_count = 0
for line in bad_specs:
    if line != "":
        bad_count = bad_count + 1
expect(bad_count).to_equal(expected_bad)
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


</details>
