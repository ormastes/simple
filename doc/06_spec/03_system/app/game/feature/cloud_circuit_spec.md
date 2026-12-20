# G6 Cloud Circuit — 3D Arcade Time Trial & Split-Screen

> Validates G6 racing/time-trial contracts: differentiated surface grip, ramp

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G6 Cloud Circuit — 3D Arcade Time Trial & Split-Screen

Validates G6 racing/time-trial contracts: differentiated surface grip, ramp

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G6-CIRCUIT-022 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/cloud_circuit_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates G6 racing/time-trial contracts: differentiated surface grip, ramp
airborne/landing transitions, ordered sector/lap timing, revisioned ghost
replay validation, and local two-player split-screen viewport routing.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g6_cloud_circuit.spl` and `examples/11_advanced/game3d/cloud_circuit/data/game.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Verify surface grip changes on storm rail vs asphalt and ramp transitions toggle airborne state.
2. Verify ordered 4-gate lap timing rejects out-of-order and duplicate crossings.
3. Verify ghost recording matches track revision 2 and rejects revision 3.
4. Verify split-screen coordinates route left half to player 0 and right half to player 1.

## Syntax
```simple
use app.game_suite.g6_cloud_circuit.{CloudCircuitGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/cloud_circuit_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Cloud Circuit` is internal only; rename before public release.

## Compatibility and limitations
Executed on software/headless interpreter; 60-minute soak and R05 Unreal split-view comparisons remain separate host lanes.

## Scenarios

### G6 Cloud Circuit — 3D Time Trial & Split-Screen

#### enforces surface grip, ordered lap gates, revisioned ghosts, and split-screen ownership

- Verify differentiated grip and ramp airborne/landing state
   - Expected: game.active_preset.grip equals `1.0`
   - Expected: game.active_preset.grip equals `0.65`
   - Expected: game.airborne is true
   - Expected: game.airborne is false
- Verify ordered thin-gate crossing rejects out-of-order and duplicate entries
   - Expected: game.cross_gate(1) is false
   - Expected: game.cross_gate(0) is true
   - Expected: game.cross_gate(0) is false
   - Expected: game.cross_gate(1) is true
   - Expected: game.cross_gate(2) is true
   - Expected: game.cross_gate(3) is true
   - Expected: game.is_complete() is true
- Verify ghost track revision check and split-screen viewport routing
   - Expected: game.can_replay_ghost(2) is true
   - Expected: game.can_replay_ghost(3) is false
   - Expected: game.route_split_point(200.0, 200.0) equals `0`
   - Expected: game.route_split_point(900.0, 200.0) equals `1`
   - Expected: game.route_split_point(1500.0, 200.0) equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify differentiated grip and ramp airborne/landing state")
var game = CloudCircuitGame.open(G6_MANIFEST, 2).unwrap()
expect(game.active_preset.grip).to_equal(1.0)
game.set_surface_storm(true)
expect(game.active_preset.grip).to_equal(0.65)
game.enter_ramp()
expect(game.airborne).to_equal(true)
game.land_from_ramp()
expect(game.airborne).to_equal(false)

step("Verify ordered thin-gate crossing rejects out-of-order and duplicate entries")
expect(game.cross_gate(1)).to_equal(false)
expect(game.cross_gate(0)).to_equal(true)
expect(game.cross_gate(0)).to_equal(false)
expect(game.cross_gate(1)).to_equal(true)
expect(game.cross_gate(2)).to_equal(true)
expect(game.cross_gate(3)).to_equal(true)
expect(game.is_complete()).to_equal(true)

step("Verify ghost track revision check and split-screen viewport routing")
game.record_ghost_sample(10, 0.0, -5.0)
expect(game.can_replay_ghost(2)).to_equal(true)
expect(game.can_replay_ghost(3)).to_equal(false)
expect(game.route_split_point(200.0, 200.0)).to_equal(0)
expect(game.route_split_point(900.0, 200.0)).to_equal(1)
expect(game.route_split_point(1500.0, 200.0)).to_equal(-1)
game.close()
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

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`
- **Research:** `doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md`


</details>
