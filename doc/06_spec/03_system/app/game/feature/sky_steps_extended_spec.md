# G4 Sky Steps Extended — Teach–Practice–Mastery Scaffold

> Validates the G4 teach–practice–mastery scaffold exercise: forgiving and mastery

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G4 Sky Steps Extended — Teach–Practice–Mastery Scaffold

Validates the G4 teach–practice–mastery scaffold exercise: forgiving and mastery

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G4-SCAFFOLD-020 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/sky_steps_extended_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates the G4 teach–practice–mastery scaffold exercise: forgiving and mastery
routes, moving cargo platform updates, camera obstruction distance reporting,
rapid warm retry, and perspective depth-buffered software rendering.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g4_sky_steps.spl` and `examples/11_advanced/game3d/sky_steps/data/game_scaffold.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Confirm both forgiving bridge and mastery spire routes are reachable from `practice_cargo`.
2. Step simulation and confirm moving cargo platform advances deterministically.
3. Verify warm retry resets cargo position, tick, and state hash.
4. Verify perspective depth-buffered software 3D frame renders non-background pixels.

## Syntax
```simple
use app.game_suite.g4_sky_steps.{ScaffoldMasteryGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/sky_steps_extended_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Sky Steps` is internal only; rename before public release.

## Compatibility and limitations
Executed on software/headless interpreter; skinned mesh lighting and R04 Unreal captures remain separate host lanes.

## Scenarios

### G4 Sky Steps Extended — Scaffold Mastery

#### exposes forgiving and mastery routes, drives cargo platform, and resets via warm retry

- Open Scaffold Mastery and verify both routes from practice_cargo
   - Expected: game.graph.can_traverse("teach_deck", "practice_cargo") is true
   - Expected: game.graph.can_traverse("practice_cargo", "forgiving_bridge") is true
   - Expected: game.graph.can_traverse("practice_cargo", "mastery_spire") is true
   - Expected: game.feel.config.assist_enabled is true
- Capture initial hash, step fixed ticks, and verify cargo moves
   - Expected: game.step(ActionFrame.neutral()) is true
   - Expected: game.step(ActionFrame.neutral()) is true
- Verify warm retry restores initial cargo, tick, and state hash
   - Expected: game.cargo_x equals `0.0`
   - Expected: game.host.tick equals `0`
   - Expected: game.state_hash() equals `h0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open Scaffold Mastery and verify both routes from practice_cargo")
var game = ScaffoldMasteryGame.open(G4_SCAFFOLD_MANIFEST, true).unwrap()
expect(game.graph.can_traverse("teach_deck", "practice_cargo")).to_equal(true)
expect(game.graph.can_traverse("practice_cargo", "forgiving_bridge")).to_equal(true)
expect(game.graph.can_traverse("practice_cargo", "mastery_spire")).to_equal(true)
expect(game.feel.config.assist_enabled).to_equal(true)

step("Capture initial hash, step fixed ticks, and verify cargo moves")
val h0 = game.state_hash()
expect(game.step(ActionFrame.neutral())).to_equal(true)
expect(game.step(ActionFrame.neutral())).to_equal(true)
expect(game.cargo_x).to_be_greater_than(0.0)
expect(game.camera_distance()).to_be_greater_than(0.0)

step("Verify warm retry restores initial cargo, tick, and state hash")
game.warm_retry()
expect(game.cargo_x).to_equal(0.0)
expect(game.host.tick).to_equal(0)
expect(game.state_hash()).to_equal(h0)
game.close()
```

</details>

#### renders non-empty perspective software 3D frame

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var game = ScaffoldMasteryGame.open(G4_SCAFFOLD_MANIFEST, false).unwrap()
val frame = game.render_perspective_frame(80, 60)
expect(frame.len()).to_equal(4800)
var non_bg: i64 = 0
var i: i64 = 0
while i < frame.len():
    if frame[i] != 0x1b273b:
        non_bg = non_bg + 1
    i = i + 1
expect(non_bg).to_be_greater_than(0)
game.close()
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
