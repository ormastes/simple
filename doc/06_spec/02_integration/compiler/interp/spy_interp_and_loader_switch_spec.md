# spy_interp_and_loader_switch_spec

> Validates selective checked interpreter dispatch (ExecIR fast path vs CheckedTreeWalk),

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# spy_interp_and_loader_switch_spec

Validates selective checked interpreter dispatch (ExecIR fast path vs CheckedTreeWalk),

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/interp/spy_interp_and_loader_switch_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates selective checked interpreter dispatch (ExecIR fast path vs CheckedTreeWalk),
8-slot loader variant pinning with SMF-E-HOTSWAP-FULL recovery, and GPU fence/lane safety.

Scope: compiler.interp.spy_checked_dispatch_v1, compiler.loader.spy_variant_switch_v1
Requirements: REQ-SAN-006, REQ-SAN-010, REQ-SAN-011, REQ-SAN-013, REQ-SAN-018, REQ-SAN-028, REQ-SPY-004, REQ-SPY-006, REQ-SPY-011
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/02_integration/compiler/interp/spy_interp_and_loader_switch_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### routes Spy-selected functions through CheckedTreeWalk while preserving ExecIR on siblings

_Section: Primary workflow_

- Compare ExecIR vs CheckedTreeWalk routing across enable, disable, and re-enable epochs
   - Expected: sel_route == InterpEngineRouteV1.CheckedTreeWalk is true
   - Expected: sibling_route == InterpEngineRouteV1.ExecIrFastPath is true
   - Expected: off_route == InterpEngineRouteV1.ExecIrFastPath is true
   - Expected: on_again == InterpEngineRouteV1.CheckedTreeWalk is true
   - Expected: never_route == InterpEngineRouteV1.ExecIrFastPath is true
   - Expected: foreign_route == InterpEngineRouteV1.ExecIrFastPath is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-006
# @req REQ-SAN-028
# @req REQ-SPY-004
step("Compare ExecIR vs CheckedTreeWalk routing across enable, disable, and re-enable epochs")
val plan = spy_interp_plan_new_v1("interp-01", 1, "tests.pool_reuse", ["stale_read"], [SanitizerFamilyV1.Address], true, 16)
val sel_route = spy_interp_select_route_v1(true, false, Some(plan), "tests.pool_reuse", "stale_read")
val sibling_route = spy_interp_select_route_v1(true, false, Some(plan), "tests.pool_reuse", "hot_math")
val disabled = spy_interp_plan_disable_v1(plan)
val off_route = spy_interp_select_route_v1(true, false, Some(disabled), "tests.pool_reuse", "stale_read")
val reenabled = spy_interp_plan_reenable_v1(disabled, 2)
val on_again = spy_interp_select_route_v1(true, false, Some(reenabled), "tests.pool_reuse", "stale_read")
val never_route = spy_interp_select_route_v1(true, false, Some(plan), "common.rt_base.checked_ops_v1", "stale_read")
val foreign_route = spy_interp_select_route_v1(true, false, Some(plan), "tests.other_module", "stale_read")
val capture_route = "ep1={reenabled.activation_epoch}|pre_attach={reenabled.pre_attach_unknown}"
expect(sel_route == InterpEngineRouteV1.CheckedTreeWalk).to_equal(true)
expect(sibling_route == InterpEngineRouteV1.ExecIrFastPath).to_equal(true)
expect(off_route == InterpEngineRouteV1.ExecIrFastPath).to_equal(true)
expect(on_again == InterpEngineRouteV1.CheckedTreeWalk).to_equal(true)
expect(never_route == InterpEngineRouteV1.ExecIrFastPath).to_equal(true)
expect(foreign_route == InterpEngineRouteV1.ExecIrFastPath).to_equal(true)
expect(capture_route).to_contain("ep1=2")
```

</details>

#### applies the owning module to the interpreter's own route decision and rejects a never-checked module (negative case)

**Manual warnings:**
- invalid capture metadata value: "interp_owner_module_route" (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Attach one unfiltered plan to two interpreters that own different modules
- Ask each interpreter how it routes the selected function
   - Expected: selected_route == InterpEngineRouteV1.CheckedTreeWalk is true
   - Expected: never_owner_route == InterpEngineRouteV1.ExecIrFastPath is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-006
step("Attach one unfiltered plan to two interpreters that own different modules")
val open_plan = spy_interp_plan_new_v1("interp-02", 1, "", ["stale_read"], [SanitizerFamilyV1.Address], true, 16)
var owner_selected = MirInterpreter.create()
owner_selected.execir_enabled = true
owner_selected.set_spy_plan_v1(Some(open_plan), "tests.pool_reuse")
var owner_never = MirInterpreter.create()
owner_never.execir_enabled = true
owner_never.set_spy_plan_v1(Some(open_plan), "common.rt_base.checked_ops_v1")
step("Ask each interpreter how it routes the selected function")
val selected_route = owner_selected.spy_route_for_fn_v1("stale_read")
val never_owner_route = owner_never.spy_route_for_fn_v1("stale_read")
expect(selected_route == InterpEngineRouteV1.CheckedTreeWalk).to_equal(true)
expect(never_owner_route == InterpEngineRouteV1.ExecIrFastPath).to_equal(true)
```

</details>

#### enforces 8-slot hot-swap pin capacity SMF-E-HOTSWAP-FULL and stale manifest refusal (negative boundary cases)

- Pin 8 generations across switches, verify 9th fails cleanly, unwind a pin, and reject wrong build_id
   - Expected: full_res.error_code equals `SMF_E_HOTSWAP_FULL_V1`
   - Expected: failed_stage.status == VariantSwitchStatusV1.RolledBackKeepPrevious is true
   - Expected: after_unwind.status == VariantSwitchStatusV1.Activated is true
   - Expected: stale_res.error_code equals `LOADER_E_STALE_MANIFEST_V1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-010
# @req REQ-SAN-011
# @req REQ-SAN-013
# @req REQ-SPY-006
# @req REQ-SPY-011
step("Pin 8 generations across switches, verify 9th fails cleanly, unwind a pin, and reject wrong build_id")
val b1 = SemanticBuildIdV1(digest: "sha256:native-v1")
val m1 = BuildCheckManifestV1(
    build_id: b1, manifest_incarnation: 1, mir_schema_version: 1,
    target_triple: "x86_64-linux-gnu", backend_name: "prepared_aot",
    abi_name: "sysv", module_name: "pool", module_instance: ModuleInstanceIdV1(value: 1), entries: []
)
val reg = prepared_variant_registry_new_v1(m1)
prepared_variant_pin_frame_v1(reg, 1)
var step_i: i64 = 2
while step_i <= 8:
    val sw = prepared_variant_switch_v1(reg, "sha256:native-v1", m1, false)
    prepared_variant_pin_frame_v1(reg, sw.active_generation)
    step_i = step_i + 1
val full_res = prepared_variant_switch_v1(reg, "sha256:native-v1", m1, false)
val failed_stage = prepared_variant_switch_v1(reg, "sha256:native-v1", m1, true)
prepared_variant_release_frame_v1(reg, 2)
val after_unwind = prepared_variant_switch_v1(reg, "sha256:native-v1", m1, false)
val stale_m = BuildCheckManifestV1(
    build_id: SemanticBuildIdV1(digest: "sha256:stale-wrong"), manifest_incarnation: 1, mir_schema_version: 1,
    target_triple: "x86_64-linux-gnu", backend_name: "prepared_aot",
    abi_name: "sysv", module_name: "pool", module_instance: ModuleInstanceIdV1(value: 1), entries: []
)
val stale_res = prepared_variant_switch_v1(reg, "sha256:native-v1", stale_m, false)
val capture_pin = "full={full_res.error_code}|unwind_ok={after_unwind.active_generation}|stale={stale_res.error_code}"
expect(full_res.error_code).to_equal(SMF_E_HOTSWAP_FULL_V1)
expect(failed_stage.status == VariantSwitchStatusV1.RolledBackKeepPrevious).to_equal(true)
expect(after_unwind.status == VariantSwitchStatusV1.Activated).to_equal(true)
expect(stale_res.error_code).to_equal(LOADER_E_STALE_MANIFEST_V1)
expect(capture_pin).to_contain("SMF-E-HOTSWAP-FULL")
```

</details>

#### rejects premature GPU buffer recycle before stream fence completion and flags missing device adapters (negative case)

- Check unfinished fence vs completed fence and host-only missing device adapter
   - Expected: r_premature.ok is false
   - Expected: r_premature.premature_recycle is true
   - Expected: r_done.ok is true
   - Expected: r_nodev.unsupported_device is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-018
step("Check unfinished fence vs completed fence and host-only missing device adapter")
val pending_gpu = GpuLaunchRecordV1(launch_id: 10, stream_id: 1, buffer_id: 9, fence_seq: 1, fence_completed: false, has_convergent_barrier: false, device_provider_present: true)
val done_gpu = GpuLaunchRecordV1(launch_id: 11, stream_id: 2, buffer_id: 10, fence_seq: 2, fence_completed: true, has_convergent_barrier: true, device_provider_present: true)
val no_dev = GpuLaunchRecordV1(launch_id: 12, stream_id: 1, buffer_id: 11, fence_seq: 1, fence_completed: true, has_convergent_barrier: false, device_provider_present: false)
val r_premature = gpu_check_buffer_recycle_v1(pending_gpu)
val r_done = gpu_check_buffer_recycle_v1(done_gpu)
val r_nodev = gpu_check_buffer_recycle_v1(no_dev)
val capture_gpu = "premature={r_premature.premature_recycle}|done={r_done.ok}|nodev_unsp={r_nodev.unsupported_device}"
expect(r_premature.ok).to_equal(false)
expect(r_premature.premature_recycle).to_equal(true)
expect(r_done.ok).to_equal(true)
expect(r_nodev.unsupported_device).to_equal(true)
expect(capture_gpu).to_contain("premature=true")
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


</details>

## Provenance

Source: `test/02_integration/compiler/interp/spy_interp_and_loader_switch_spec.spl`; SHA-256: `a78659af3a364ce88a894403b77c31230d4675e400b52c0901e8f2144cedda40`.
