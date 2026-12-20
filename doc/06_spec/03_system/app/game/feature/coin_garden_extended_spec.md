# G1 Coin Garden Extended — Two-Route Irrigation Terrace

> Validates the G1 category benchmark exercise: two-route irrigation terrace,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G1 Coin Garden Extended — Two-Route Irrigation Terrace

Validates the G1 category benchmark exercise: two-route irrigation terrace,

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G1-TERRACE-020 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/coin_garden_extended_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates the G1 category benchmark exercise: two-route irrigation terrace,
valve-controlled moving water lift, tick-exact coyote time and jump buffer,
assist preset, pause gating, muted audio captions, and warm retry.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g1_coin_garden.spl` and `examples/11_advanced/game2d/coin_garden/data/game_terrace.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Open Irrigation Terrace in standard and assist modes.
2. Verify lower route is open and upper route stays locked until `valve_1` activates.
3. Verify coyote time boundaries (inside window triggers jump; expired window does not) and moving lift motion.
4. Verify Pause consumes gameplay input and warm retry resets lift and hash cleanly.

## Syntax
```simple
use app.game_suite.g1_coin_garden.{IrrigationTerraceGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/coin_garden_extended_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Coin Garden` is internal only; rename before public release.
- Muted audio must preserve visual captions for valve and jump cues.

## Compatibility and limitations
Executed on software/headless interpreter; physical desktop display latency and Unreal R01 comparisons remain separate host lanes.

## Scenarios

### G1 Coin Garden Extended — Irrigation Terrace

#### locks upper route until valve opens, drives moving lift, and gates pause input

- Open Irrigation Terrace and confirm lower open / upper locked
   - Expected: game.can_take_lower_route() is true
   - Expected: game.can_take_upper_route() is false
- Mute Effects audio, activate valve via interact, and confirm lift moves and caption persists
   - Expected: game.step(ActionFrame.create(0.0, 0.0, false, false, true, true)) is true
   - Expected: game.valve_open is true
   - Expected: game.can_take_upper_route() is true
- Pause game and confirm gameplay ticks do not advance
   - Expected: game.step(ActionFrame.create(1.0, 0.0, true, true, false, false)) is false
   - Expected: game.host.tick equals `t_before_pause`
- Warm retry resets player, lift, and tick deterministically
   - Expected: game.host.tick equals `0`
   - Expected: game.lift_y equals `0.25`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open Irrigation Terrace and confirm lower open / upper locked")
var game = IrrigationTerraceGame.open(G1_TERRACE_MANIFEST, false).unwrap()
expect(game.can_take_lower_route()).to_equal(true)
expect(game.can_take_upper_route()).to_equal(false)

step("Mute Effects audio, activate valve via interact, and confirm lift moves and caption persists")
game.audio.set_muted(AudioBusKind.Effects, true)
val start_lift = game.lift_y
expect(game.step(ActionFrame.create(0.0, 0.0, false, false, true, true))).to_equal(true)
expect(game.valve_open).to_equal(true)
expect(game.can_take_upper_route()).to_equal(true)
expect(game.lift_y).to_be_greater_than(start_lift)
expect(game.audio.active_captions().len()).to_be_greater_than(0)

step("Pause game and confirm gameplay ticks do not advance")
val t_before_pause = game.host.tick
game.pause()
expect(game.step(ActionFrame.create(1.0, 0.0, true, true, false, false))).to_equal(false)
expect(game.host.tick).to_equal(t_before_pause)
game.resume()

step("Warm retry resets player, lift, and tick deterministically")
game.warm_retry()
expect(game.host.tick).to_equal(0)
expect(game.lift_y).to_equal(0.25)
game.close()
```

</details>

#### enforces exact coyote time and assist window boundaries

- Standard mode: coyote allows jump on tick 4 and tick 5 after leaving ground, refuses tick 6
   - Expected: std_feel.tick_step(true, 0.0, false) is false
   - Expected: std_feel.tick_step(false, 0.0, false) is false
   - Expected: std_feel.tick_step(false, 0.0, true) is true
   - Expected: std_expired.tick_step(false, 0.0, true) is false
- Assist mode widens coyote window to 12 ticks
   - Expected: assist_game.feel.config.coyote_ticks equals `12`
   - Expected: assist_game.shell.view_model.settings.assist_enabled is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Standard mode: coyote allows jump on tick 4 and tick 5 after leaving ground, refuses tick 6")
var std_feel = PlatformerFeelState.create(MovementFeelConfig.standard())
expect(std_feel.tick_step(true, 0.0, false)).to_equal(false)
var i: i64 = 0
while i < 4:
    expect(std_feel.tick_step(false, 0.0, false)).to_equal(false)
    i = i + 1
expect(std_feel.tick_step(false, 0.0, true)).to_equal(true)

var std_expired = PlatformerFeelState.create(MovementFeelConfig.standard())
val _ = std_expired.tick_step(true, 0.0, false)
var j: i64 = 0
while j < 5:
    val _ = std_expired.tick_step(false, 0.0, false)
    j = j + 1
expect(std_expired.tick_step(false, 0.0, true)).to_equal(false)

step("Assist mode widens coyote window to 12 ticks")
var assist_game = IrrigationTerraceGame.open(G1_TERRACE_MANIFEST, true).unwrap()
expect(assist_game.feel.config.coyote_ticks).to_equal(12)
expect(assist_game.shell.view_model.settings.assist_enabled).to_equal(true)
assist_game.close()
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
