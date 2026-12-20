# plugin_hardening_kernel_spec

> Shared Extension Kernel Hardening Manual (PH-01..PH-08)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# plugin_hardening_kernel_spec

Shared Extension Kernel Hardening Manual (PH-01..PH-08)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `/home/yoon/dev/simple-wt-ph-w1-kernel/test/03_system/ide/feature/plugin_hardening_kernel_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

Shared Extension Kernel Hardening Manual (PH-01..PH-08)

Demonstrates Wave 1 of the IDE, Office & Caret Suite plugin hardening plan on
`release/1.0.0`: O(1) indexed registries, staged activation rollback, hot
replacement with stale-completion rejection, reverse-order scope disposal,
scoped DI/AOP validation, lane-aware UI event backpressure, and honest worker
placement/fault isolation.

## Scenarios

### Plugin Hardening Kernel (PH-01..PH-08)

#### indexes commands, stages activation and hot replace cleanly, and enforces DI/AOP contracts

_Requirements: `REQ-PH-001`_

_Section: Indexed Registries, Lifecycle & DI/AOP_

- Register and look up a command via O(1) slot index
   - Expected: reg.run("demo.echo", "hi").unwrap() equals `echo:hi`
- Stage activation rollback, hot replace cutover, and stale completion rejection
   - Expected: k.rollback_activation("ext.demo", "wb:0", g1, "boom") is true
   - Expected: k.commit_activation("ext.demo", "wb:0", g2).is_ok() is true
   - Expected: k.commit_hot_replace("ext.demo", "wb:0", g3).is_ok() is true
   - Expected: k.verify_completion_commit("ext.demo", "wb:0", g2).is_err() is true
- Verify duplicate singleton refusal and deterministic AOP hook ordering
   - Expected: di.register_service(ServiceBinding(service_id: "svc", provider_ext: "ext.demo", singleton: true, optional_dep: false, dependencies: [], disposed: false)).is_ok() is true
   - Expected: di.register_service(ServiceBinding(service_id: "svc", provider_ext: "other", singleton: true, optional_dep: false, dependencies: [], disposed: false)).is_err() is true
   - Expected: di.invoke_with_hooks("demo.echo", [], 0).ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Register and look up a command via O(1) slot index")
var reg = CommandRegistry.new()
reg.register("ext.demo", "demo.echo", "Echo", _cmd_echo)
expect(reg.run("demo.echo", "hi").unwrap()).to_equal("echo:hi")

step("Stage activation rollback, hot replace cutover, and stale completion rejection")
var k = ExtensionLifecycleKernel.new(2)
val g1 = k.begin_activation("ext.demo", "wb:0").unwrap()
expect(k.rollback_activation("ext.demo", "wb:0", g1, "boom")).to_equal(true)
val g2 = k.begin_activation("ext.demo", "wb:0").unwrap()
expect(k.commit_activation("ext.demo", "wb:0", g2).is_ok()).to_equal(true)
val g3 = k.begin_hot_replace("ext.demo", "wb:0", "sha256:v3").unwrap()
expect(k.commit_hot_replace("ext.demo", "wb:0", g3).is_ok()).to_equal(true)
expect(k.verify_completion_commit("ext.demo", "wb:0", g2).is_err()).to_equal(true)

step("Verify duplicate singleton refusal and deterministic AOP hook ordering")
var di = ScopedDiAopRouter.new()
expect(di.register_service(ServiceBinding(service_id: "svc", provider_ext: "ext.demo", singleton: true, optional_dep: false, dependencies: [], disposed: false)).is_ok()).to_equal(true)
expect(di.register_service(ServiceBinding(service_id: "svc", provider_ext: "other", singleton: true, optional_dep: false, dependencies: [], disposed: false)).is_err()).to_equal(true)
di.register_hook(AopHookDecl(hook_id: "h1", extension_id: "ext.demo", command_id: "demo.echo", phase: AopPhase.Before, priority: 1, required_cap: "", disposed: false))
expect(di.invoke_with_hooks("demo.echo", [], 0).ok).to_equal(true)
```

</details>

#### bounds UI queues, coalesces deltas, reports Unavailable workers honestly, and quarantines faults

_Requirements: `REQ-PH-002`_

_Section: Event Backpressure & Worker Isolation_

- Coalesce continuous pointer deltas and reject stale semantic actions
   - Expected: ev.admit(CompactEventEnvelope(event_id: 1u64, lane: UiEventLane.SemanticAction, owner_id: "pane:1", focus_id: "f", surface_gen: 1u64, origin_id: "ui", topic: "cmd", seq: 1u64, delta_x: 0, delta_y: 0, action_depth: 0, payload_tag: "a")).reason equals `stale_surface_generation`
   - Expected: coalesced.coalesced is true
- Verify missing worker runner reports Unavailable and repeated crashes quarantine
   - Expected: wi.execute_request("ext.absent", "", "ok").worker_executed is false
   - Expected: wi.worker_state("ext.live") equals `WorkerPlacementState.Running`
   - Expected: wi.worker_state("ext.live") equals `WorkerPlacementState.Quarantined`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Coalesce continuous pointer deltas and reject stale semantic actions")
var ev = UiEventBackpressureRouter.new(4, 2)
ev.set_active_surface_gen("pane:1", 2u64)
expect(ev.admit(CompactEventEnvelope(event_id: 1u64, lane: UiEventLane.SemanticAction, owner_id: "pane:1", focus_id: "f", surface_gen: 1u64, origin_id: "ui", topic: "cmd", seq: 1u64, delta_x: 0, delta_y: 0, action_depth: 0, payload_tag: "a")).reason).to_equal("stale_surface_generation")
ev.admit(CompactEventEnvelope(event_id: 2u64, lane: UiEventLane.ContinuousCoalesced, owner_id: "pane:1", focus_id: "f", surface_gen: 2u64, origin_id: "ui", topic: "move", seq: 2u64, delta_x: 5, delta_y: 1, action_depth: 0, payload_tag: "m1"))
val coalesced = ev.admit(CompactEventEnvelope(event_id: 3u64, lane: UiEventLane.ContinuousCoalesced, owner_id: "pane:1", focus_id: "f", surface_gen: 2u64, origin_id: "ui", topic: "move", seq: 3u64, delta_x: 2, delta_y: 4, action_depth: 0, payload_tag: "m2"))
expect(coalesced.coalesced).to_equal(true)

step("Verify missing worker runner reports Unavailable and repeated crashes quarantine")
var wi = WorkerIsolationController.new()
wi.register_worker("ext.absent", "worker", false, 4, 2, "no_runner")
expect(wi.execute_request("ext.absent", "", "ok").worker_executed).to_equal(false)
wi.register_worker("ext.live", "worker", true, 4, 2, "")
wi.execute_request("ext.live", "", "validation_error")
expect(wi.worker_state("ext.live")).to_equal(WorkerPlacementState.Running)
wi.execute_request("ext.live", "", "crash")
wi.execute_request("ext.live", "", "crash")
expect(wi.worker_state("ext.live")).to_equal(WorkerPlacementState.Quarantined)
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
