# G2 Lantern Borough — Top-Down 2.5D Courtyard Exploration

> Validates the G2 top-down 2.5D orthographic courtyard, stacked floor picking

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G2 Lantern Borough — Top-Down 2.5D Courtyard Exploration

Validates the G2 top-down 2.5D orthographic courtyard, stacked floor picking

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G2-COURTYARD-021 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/lantern_borough_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates the G2 top-down 2.5D orthographic courtyard, stacked floor picking
under DPI scaling, roof-fade occluder toggling, movable crate navigation,
persisted service-gate state, and 3-lantern completion.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g2_lantern_borough.spl` and `examples/11_advanced/game3d/lantern_borough/data/game.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Verify roof occluder blocks `lantern_1` when solid and exposes it cleanly after roof fade.
2. Verify DPI resize keeps logical picking aligned across CPU and SIMD pickers.
3. Verify repair tool unlocks `service_gate`, gate state persists across save/restore, and all 3 lanterns complete the run once.
4. Verify orthographic depth-buffered software frame renders non-background pixels.

## Syntax
```simple
use app.game_suite.g2_lantern_borough.{LanternBoroughGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/lantern_borough_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Lantern Borough` is internal only; rename before public release.

## Compatibility and limitations
Executed on software/headless interpreter; physical Vulkan R02 courtyard captures remain separate host lanes.

## Scenarios

### G2 Lantern Borough — Top-Down 2.5D Courtyard

#### fades roof occluder cleanly, aligns DPI-scaled picking, and matches CPU/SIMD parity

- Confirm solid roof blocks lantern_1 selection at courtyard center
   - Expected: blocked.hit is false
- Fade roof and verify CPU/SIMD parity selects lantern_1 before and after 2x DPI resize
   - Expected: c1.hit is true
   - Expected: c1.target_id equals `lantern_1`
   - Expected: verify_pick_parity(c1, s1) is true
   - Expected: c2.target_id equals `lantern_1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm solid roof blocks lantern_1 selection at courtyard center")
var game = LanternBoroughGame.open(G2_MANIFEST).unwrap()
val blocked = game.pick_at_logical(400.0, 340.0, 0, PickBackendKind.CpuScalar)
expect(blocked.hit).to_equal(false)

step("Fade roof and verify CPU/SIMD parity selects lantern_1 before and after 2x DPI resize")
game.set_roof_faded(true)
val c1 = game.pick_at_logical(400.0, 340.0, 0, PickBackendKind.CpuScalar)
val s1 = game.pick_at_logical(400.0, 340.0, 0, PickBackendKind.SimdBatch)
expect(c1.hit).to_equal(true)
expect(c1.target_id).to_equal("lantern_1")
expect(verify_pick_parity(c1, s1)).to_equal(true)

game.resize_viewport(1000.0, 750.0, 2.0)
val c2 = game.pick_at_logical(500.0, 415.0, 0, PickBackendKind.CpuScalar)
expect(c2.target_id).to_equal("lantern_1")
game.close()
```

</details>

#### persists service gate state, completes 3 lanterns once, and renders ortho frame

- Require repair tool to open service_gate and restore lantern_3
   - Expected: game.restore_lantern("lantern_1") is true
   - Expected: game.restore_lantern("lantern_1") is false
   - Expected: game.restore_lantern("lantern_2") is true
   - Expected: game.restore_lantern("lantern_3") is false
   - Expected: game.open_service_gate() is false
   - Expected: game.open_service_gate() is true
   - Expected: game.restore_lantern("lantern_3") is true
   - Expected: game.is_complete() is true
- Verify gate state encodes and restores cleanly and ortho frame renders
   - Expected: g2.graph.can_traverse("courtyard_low", "workshop") is true
   - Expected: frame.len() equals `4800`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Require repair tool to open service_gate and restore lantern_3")
var game = LanternBoroughGame.open(G2_MANIFEST).unwrap()
expect(game.restore_lantern("lantern_1")).to_equal(true)
expect(game.restore_lantern("lantern_1")).to_equal(false)
expect(game.restore_lantern("lantern_2")).to_equal(true)
expect(game.restore_lantern("lantern_3")).to_equal(false)
expect(game.open_service_gate()).to_equal(false)

game.collect_tool()
expect(game.open_service_gate()).to_equal(true)
val saved_gates = game.save_gate_state()
game.move_crate(1.5, -3.5)
expect(game.restore_lantern("lantern_3")).to_equal(true)
expect(game.is_complete()).to_equal(true)

step("Verify gate state encodes and restores cleanly and ortho frame renders")
var g2 = LanternBoroughGame.open(G2_MANIFEST).unwrap()
g2.collect_tool()
g2.restore_gate_state(saved_gates)
expect(g2.graph.can_traverse("courtyard_low", "workshop")).to_equal(true)
val frame = g2.render_ortho_frame(80, 60)
expect(frame.len()).to_equal(4800)
var non_bg: i64 = 0
var i: i64 = 0
while i < frame.len():
    if frame[i] != 0x1b273b:
        non_bg = non_bg + 1
    i = i + 1
expect(non_bg).to_be_greater_than(0)
game.close()
g2.close()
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
