# G3 Prism Range — 3D First-Person Holographic Circuit Range

> Validates the G3 first-person holographic circuit range: deliberate

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G3 Prism Range — 3D First-Person Holographic Circuit Range

Validates the G3 first-person holographic circuit range: deliberate

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G3-PRISM-021 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/prism_range_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates the G3 first-person holographic circuit range: deliberate
pointer-lock lifecycle, Escape/FocusLost/Pause release, HUD click consumption,
opaque hologram occluder blocking, single-commit scoring across 3 encounter
targets, aim-assist preset, and muted audio captions.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g3_prism_range.spl` and `examples/11_advanced/game3d/prism_range/data/game.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Verify pointer lock requires deliberate interaction and releases on Escape, FocusLost, and Pause.
2. Verify HUD clicks never fire world pulses.
3. Verify opaque hologram blocker prevents hits and logs a caption even when muted.
4. Clear all 3 sequential holographic circuit targets and verify score == 3 and completion.

## Syntax
```simple
use app.game_suite.g3_prism_range.{PrismRangeGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/prism_range_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Prism Range` is provisional pending formal trademark search.

## Compatibility and limitations
Executed on software/headless interpreter; physical desktop pointer-lock latency and R03 Unreal captures remain separate host lanes.

## Scenarios

### G3 Prism Range — Holographic Circuit Range

#### manages deliberate pointer-lock lifecycle and consumes HUD/pause clicks

- Reject non-deliberate pointer lock, accept deliberate, release on Escape/FocusLost/Pause
   - Expected: game.request_pointer_lock(false) is false
   - Expected: game.request_pointer_lock(true) is true
   - Expected: game.router.pointer_locked is false
   - Expected: game.request_pointer_lock(true) is true
   - Expected: game.router.pointer_locked is false
   - Expected: game.request_pointer_lock(true) is true
   - Expected: game.router.pointer_locked is false
   - Expected: game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, false) is false
   - Expected: game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, true) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject non-deliberate pointer lock, accept deliberate, release on Escape/FocusLost/Pause")
var game = PrismRangeGame.open(G3_MANIFEST, false).unwrap()
expect(game.request_pointer_lock(false)).to_equal(false)
expect(game.request_pointer_lock(true)).to_equal(true)
game.press_escape()
expect(game.router.pointer_locked).to_equal(false)

expect(game.request_pointer_lock(true)).to_equal(true)
game.lose_focus()
expect(game.router.pointer_locked).to_equal(false)

expect(game.request_pointer_lock(true)).to_equal(true)
game.pause()
expect(game.router.pointer_locked).to_equal(false)
expect(game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, false)).to_equal(false)
game.resume()
expect(game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, true)).to_equal(false)
game.close()
```

</details>

#### blocks occluded rays, preserves muted captions, and clears 3 sequential targets

- Mute audio, enable hologram blocker, confirm blocked pulse awards 0 score with caption
   - Expected: game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, false) is false
   - Expected: game.score() equals `0`
   - Expected: game.blocked_shots equals `1`
   - Expected: game.audio.active_captions().len() equals `1`
- Clear blocker and hit all 3 holographic circuit targets sequentially
   - Expected: game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, false) is true
   - Expected: game.target_states[0] equals `PrismTargetState.Completed`
   - Expected: game.target_states[1] equals `PrismTargetState.Active`
   - Expected: game.fire_pulse(3.5, 1.5, 0.0, 0.0, 0.0, -1.0, false) is true
   - Expected: game.fire_pulse(-3.5, 1.5, 0.0, 0.0, 0.0, -1.0, false) is true
   - Expected: game.score() equals `3`
   - Expected: game.is_complete() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Mute audio, enable hologram blocker, confirm blocked pulse awards 0 score with caption")
var game = PrismRangeGame.open(G3_MANIFEST, true).unwrap()
game.audio.set_muted(AudioBusKind.Effects, true)
game.move_blocker(true)
expect(game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, false)).to_equal(false)
expect(game.score()).to_equal(0)
expect(game.blocked_shots).to_equal(1)
expect(game.audio.active_captions().len()).to_equal(1)

step("Clear blocker and hit all 3 holographic circuit targets sequentially")
game.move_blocker(false)
expect(game.fire_pulse(0.0, 1.5, 0.0, 0.0, 0.0, -1.0, false)).to_equal(true)
expect(game.target_states[0]).to_equal(PrismTargetState.Completed)
expect(game.target_states[1]).to_equal(PrismTargetState.Active)
expect(game.fire_pulse(3.5, 1.5, 0.0, 0.0, 0.0, -1.0, false)).to_equal(true)
expect(game.fire_pulse(-3.5, 1.5, 0.0, 0.0, 0.0, -1.0, false)).to_equal(true)
expect(game.score()).to_equal(3)
expect(game.is_complete()).to_equal(true)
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
