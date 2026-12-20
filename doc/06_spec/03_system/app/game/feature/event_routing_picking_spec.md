# Event Routing, Bounded Queue & Spatial Picking Parity

> This specification validates single-admission input routing, pointer capture and

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Event Routing, Bounded Queue & Spatial Picking Parity

This specification validates single-admission input routing, pointer capture and

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-SDK-EVENT-PICK-014 |
| Category | Game SDK |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/event_routing_picking_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates single-admission input routing, pointer capture and
pointer-lock lifecycles, reserved non-coalescible edge queues with explicit
overflow resync, and exact CPU/SIMD/GPU picking parity with automatic CPU
fallback.

## Scope, Assumptions and Preconditions
- **Scope:** `std.common.game.event_router` and `std.common.game.picking`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Admit keyboard, pointer, and IME events through one monotonic router.
2. Verify modal gating, captured-pointer priority, and Escape/FocusLost lock release.
3. Verify compatible motion coalescing and overflow resync when reserved edge capacity fills.
4. Verify 2D layered picking and 3D ray-AABB occluder blocking across CPU, SIMD, and GPU fallback.

## Syntax
```simple
use std.game.{GameEventRouter, SpatialPicker, PickBackendKind, verify_pick_parity}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/event_routing_picking_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Stale GPU receipts never redispatch after an epoch bump or entity generation change.
- Overflow in the reserved edge lane releases capture/lock and requests explicit resync.

## Compatibility and limitations
Covers deterministic CPU, SIMD-batch, and GPU-fallback logic; physical Vulkan compute picking runs on GPU-qualified host lanes.

## Scenarios

### Event Routing & Spatial Picking Parity

#### routes input once, isolates modals, and resyncs on edge overflow

- Admit pointer lock, Escape release, and captured drag over WebShell
   - Expected: router.acquire_pointer_lock(true, false) is true
   - Expected: router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "Escape", 1), false, false, "vp0") equals `EventRouteOutcome.DeliveredToViewport`
   - Expected: router.pointer_locked is false
   - Expected: router.admit_event(drag, false, true, "web_shell") equals `EventRouteOutcome.DeliveredToViewport`
- Verify modal consumes gameplay events and IME preserves reserved edge lane
   - Expected: router.admit_event(ime, true, true, "vp0") equals `EventRouteOutcome.ConsumedByModal`
   - Expected: router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "KeyA", 1), false, false, "vp0") equals `EventRouteOutcome.DeliveredToViewport`
   - Expected: router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "KeyB", 1), false, false, "vp0") equals `EventRouteOutcome.DeliveredToViewport`
   - Expected: router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "KeyC", 1), false, false, "vp0") equals `EventRouteOutcome.CancelledResync`
   - Expected: router.queue.resync_required is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit pointer lock, Escape release, and captured drag over WebShell")
var router = GameEventRouter.new(4, 3)
expect(router.acquire_pointer_lock(true, false)).to_equal(true)
expect(router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "Escape", 1), false, false, "vp0")).to_equal(EventRouteOutcome.DeliveredToViewport)
expect(router.pointer_locked).to_equal(false)

router.capture_pointer(3, "vp0")
val drag = GameInputEvent.pointer("win", 0, "mouse", DeviceKind.Keyboard, 3, InputEventKind.PointerMove, 250.0, 40.0, 4.0, 0.0, 1)
expect(router.admit_event(drag, false, true, "web_shell")).to_equal(EventRouteOutcome.DeliveredToViewport)

step("Verify modal consumes gameplay events and IME preserves reserved edge lane")
val ime = GameInputEvent.ime_commit("win", 0, "한글", 1)
expect(router.admit_event(ime, true, true, "vp0")).to_equal(EventRouteOutcome.ConsumedByModal)
expect(router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "KeyA", 1), false, false, "vp0")).to_equal(EventRouteOutcome.DeliveredToViewport)
expect(router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "KeyB", 1), false, false, "vp0")).to_equal(EventRouteOutcome.DeliveredToViewport)
expect(router.admit_event(GameInputEvent.key("win", 0, "kb", InputEventKind.KeyDown, "KeyC", 1), false, false, "vp0")).to_equal(EventRouteOutcome.CancelledResync)
expect(router.queue.resync_required).to_equal(true)
```

</details>

#### guarantees CPU, SIMD, and GPU fallback parity for 2D and 3D picking

- Pick overlapping 2D targets respecting clip rect and pass_through
   - Expected: verify_pick_parity(c2, s2) is true
   - Expected: verify_pick_parity(c2, g2) is true
   - Expected: c2.first_handler_id equals `h0`
   - Expected: g2.fell_back_to_cpu is true
- Verify 3D occluder blocks hidden target and rejects stale epoch receipts
   - Expected: blocked.hit is false
   - Expected: unblocked.hit is true
   - Expected: unblocked.target_id equals `lantern`
   - Expected: picker.validate_receipt(unblocked, 4) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pick overlapping 2D targets respecting clip rect and pass_through")
val t2: [PickTarget2D] = [
    PickTarget2D(target_id: "floor", entity_gen: 1, layer_z: 1, x: 0.0, y: 0.0, w: 200.0, h: 200.0, has_clip: false, clip_x: 0.0, clip_y: 0.0, clip_w: 0.0, clip_h: 0.0, pass_through: false, occluder: false, mask_bits: 1),
    PickTarget2D(target_id: "switch", entity_gen: 2, layer_z: 10, x: 20.0, y: 20.0, w: 40.0, h: 40.0, has_clip: false, clip_x: 0.0, clip_y: 0.0, clip_w: 0.0, clip_h: 0.0, pass_through: false, occluder: false, mask_bits: 1),
    PickTarget2D(target_id: "fx", entity_gen: 3, layer_z: 30, x: 0.0, y: 0.0, w: 200.0, h: 200.0, has_clip: false, clip_x: 0.0, clip_y: 0.0, clip_w: 0.0, clip_h: 0.0, pass_through: true, occluder: false, mask_bits: 1)
]
val handlers: [HandlerTableEntry] = [
    HandlerTableEntry(handler_id: "h1", target_id: "switch", event_kind: "click", context: "play", priority: 2, reg_order: 2, exclusive: true, enabled: true),
    HandlerTableEntry(handler_id: "h0", target_id: "switch", event_kind: "click", context: "play", priority: 10, reg_order: 1, exclusive: true, enabled: true)
]
var picker = SpatialPicker.new(true)
val meta = PickRequestMeta(epoch: 1, window_id: "win", slot_id: "vp0", event_seq: 1, mask_bits: 1)
val c2 = picker.pick_2d(meta, PickBackendKind.CpuScalar, true, t2, handlers, 30.0, 30.0, "click", "play")
val s2 = picker.pick_2d(meta, PickBackendKind.SimdBatch, true, t2, handlers, 30.0, 30.0, "click", "play")
val g2 = picker.pick_2d(meta, PickBackendKind.GpuCompute, false, t2, handlers, 30.0, 30.0, "click", "play")
# oracle: CPU, SIMD, and GPU fallback select identical target and handler
expect(verify_pick_parity(c2, s2)).to_equal(true)
expect(verify_pick_parity(c2, g2)).to_equal(true)
expect(c2.first_handler_id).to_equal("h0")
expect(g2.fell_back_to_cpu).to_equal(true)

step("Verify 3D occluder blocks hidden target and rejects stale epoch receipts")
val t3: [PickTarget3D] = [
    PickTarget3D(target_id: "roof", entity_gen: 1, min_x: -2.0, min_y: 0.0, min_z: 1.0, max_x: 2.0, max_y: 3.0, max_z: 2.0, pass_through: false, occluder: true, mask_bits: 1, floor_level: 1),
    PickTarget3D(target_id: "lantern", entity_gen: 4, min_x: -1.0, min_y: 0.0, min_z: 4.0, max_x: 1.0, max_y: 2.0, max_z: 5.0, pass_through: false, occluder: false, mask_bits: 1, floor_level: 0)
]
val blocked = picker.pick_3d(meta, PickBackendKind.CpuScalar, true, t3, handlers, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 15.0, 0, "click", "play")
expect(blocked.hit).to_equal(false)
val unblocked = picker.pick_3d(meta, PickBackendKind.SimdBatch, true, t3, handlers, 0.0, 1.0, 3.0, 0.0, 0.0, 1.0, 15.0, 0, "click", "play")
expect(unblocked.hit).to_equal(true)
expect(unblocked.target_id).to_equal("lantern")
val _ = picker.advance_epoch()
expect(picker.validate_receipt(unblocked, 4)).to_equal(false)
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

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`
- **Research:** `doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md`


</details>
