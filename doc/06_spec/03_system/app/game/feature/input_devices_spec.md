# Input Device Parity, Press-Edge Latching & Fixed-Step Rate Invariance

> This specification validates logical `Actions` parity across keyboard, controller,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Input Device Parity, Press-Edge Latching & Fixed-Step Rate Invariance

This specification validates logical `Actions` parity across keyboard, controller,

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-INPUT-002 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/input_devices_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates logical `Actions` parity across keyboard, controller,
and touch inputs, `InputContext.Menu` capture isolation, and fixed-step rate
invariance across 30 Hz, 60 Hz, and 120 Hz presentation cadences.

## Scope, Assumptions and Preconditions
- **Scope:** `ActionFrame` converters, `Actions.pressed`, `InputContext.Menu`, and `GameTest.advance_frames`.
- **Preconditions:** Canonical Coin Garden manifest at `examples/11_advanced/game2d/coin_garden/data/game.sdn`.

## Overview
1. Run an identical move-right + jump + coin collection sequence via Keyboard,
   Controller, and Touch `ActionFrame`s and verify identical apex height, landing tick, and score.
2. Verify a single `jump_pressed = true` edge inside a 30 Hz (2-sim-tick) presentation
   frame fires only once, without re-triggering on tick 2.
3. Verify `InputContext.Menu` prevents jump/movement while active.
4. Verify replaying identical real-time inputs at 30 Hz, 60 Hz, and 120 Hz reaches
   equal tick count, player coordinates, and score at equal elapsed simulation time.

## Syntax
```simple
use std.game.{InputContext, action_frame_from_keyboard, action_frame_from_controller, action_frame_from_touch}
use std.game2d.{GameTest}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/input_devices_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Press edges on multi-tick frames are cleared after consumption in the first sim tick.
- `120 Hz` presentation latches press edges until the next 60 Hz sim tick fires.
- Retained evidence: identical apex `y`, landing tick, and multi-rate snapshot parity across devices.

## Compatibility and limitations
Exercises deterministic scripted `ActionFrame` sequences headless via `GameTest`.

## Scenarios

### Input Device Parity and Fixed-Step Rate Invariance

#### produces identical apex height, landing tick, and score across Keyboard, Controller, and Touch

- Run identical 75-tick Coin Garden jump sequence per input device
   - Expected: kb.2 equals `2`
   - Expected: kb.1 > 20 is true
   - Expected: _abs_f(kb.0 - pad.0) < 0.0001 is true
   - Expected: pad.1 equals `kb.1`
   - Expected: pad.2 equals `kb.2`
   - Expected: _abs_f(kb.0 - tch.0) < 0.0001 is true
   - Expected: tch.1 equals `kb.1`
   - Expected: tch.2 equals `kb.2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-002
# @req REQ-GAME-003
step("Run identical 75-tick Coin Garden jump sequence per input device")
val kb = _run_device_jump_seq(0)
val pad = _run_device_jump_seq(1)
val tch = _run_device_jump_seq(2)

# oracle: keyboard jump collects coin_1 and coin_2 (score 2) and lands on ledge
expect(kb.2).to_equal(2)
expect(kb.1 > 20).to_equal(true)
# oracle: controller matches keyboard apex within 0.0001 m, landing tick, and score
expect(_abs_f(kb.0 - pad.0) < 0.0001).to_equal(true)
expect(pad.1).to_equal(kb.1)
expect(pad.2).to_equal(kb.2)
# oracle: touch matches keyboard apex within 0.0001 m, landing tick, and score
expect(_abs_f(kb.0 - tch.0) < 0.0001).to_equal(true)
expect(tch.1).to_equal(kb.1)
expect(tch.2).to_equal(kb.2)
```

</details>

#### fires a single press edge once inside a 30 Hz multi-tick frame and isolates Menu context

- Check Actions press edge consumption across two ticks
   - Expected: first_press is true
   - Expected: second_press is false
- Verify InputContext.Menu captures movement and suppresses gameplay jumps
   - Expected: _abs_f(gt.player_x() - x0) < 0.0001 is true
   - Expected: gt.score() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-002
step("Check Actions press edge consumption across two ticks")
var act = Actions.from_frame(action_frame_from_keyboard([32], [32], InputContext.Gameplay))
val first_press = act.pressed(Action.Jump)
val second_press = act.pressed(Action.Jump)
# oracle: first tick observes jump press edge, second tick inside same frame does not
expect(first_press).to_equal(true)
expect(second_press).to_equal(false)

step("Verify InputContext.Menu captures movement and suppresses gameplay jumps")
var gt = GameTest.open(COIN_GARDEN_MANIFEST).unwrap().with_coin_garden_rules()
val x0 = gt.player_x()
var i: i64 = 0
while i < 10:
    gt.step(action_frame_from_keyboard([100, 32], [32], InputContext.Menu))
    i = i + 1
# oracle: horizontal position stays anchored while Menu context owns input
expect(_abs_f(gt.player_x() - x0) < 0.0001).to_equal(true)
expect(gt.score()).to_equal(0)
```

</details>

#### maintains identical simulation state at 30 Hz, 60 Hz, and 120 Hz presentation cadences

- Simulate 1.0 second of right-walk + jump at 30 Hz, 60 Hz, and 120 Hz
   - Expected: g60.tick() equals `60`
   - Expected: g30.tick() equals `60`
   - Expected: g120.tick() equals `60`
   - Expected: _abs_f(g30.player_x() - g60.player_x()) < 0.0001 is true
   - Expected: _abs_f(g120.player_x() - g60.player_x()) < 0.0001 is true
   - Expected: _abs_f(g30.player_y() - g60.player_y()) < 0.0001 is true
   - Expected: _abs_f(g120.player_y() - g60.player_y()) < 0.0001 is true
   - Expected: g30.score() equals `g60.score()`
   - Expected: g120.score() equals `g60.score()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-003
# @req NFR-GAME-001
step("Simulate 1.0 second of right-walk + jump at 30 Hz, 60 Hz, and 120 Hz")
var g30 = GameTest.open(COIN_GARDEN_MANIFEST).unwrap().with_coin_garden_rules()
var g60 = GameTest.open(COIN_GARDEN_MANIFEST).unwrap().with_coin_garden_rules()
var g120 = GameTest.open(COIN_GARDEN_MANIFEST).unwrap().with_coin_garden_rules()

var f30: [ActionFrame] = []
var i30: i64 = 0
while i30 < 30:
    f30.push(action_frame_from_controller(1.0, 0.0, i30 == 2, i30 == 2, false, false, InputContext.Gameplay))
    i30 = i30 + 1

var f60: [ActionFrame] = []
var i60: i64 = 0
while i60 < 60:
    f60.push(action_frame_from_controller(1.0, 0.0, i60 == 4, i60 == 4, false, false, InputContext.Gameplay))
    i60 = i60 + 1

var f120: [ActionFrame] = []
var i120: i64 = 0
while i120 < 120:
    f120.push(action_frame_from_controller(1.0, 0.0, i120 == 8, i120 == 8, false, false, InputContext.Gameplay))
    i120 = i120 + 1

g30.advance_frames(f30, 30)
g60.advance_frames(f60, 60)
g120.advance_frames(f120, 120)

# oracle: all three rates execute exactly 60 simulation ticks in 1.0 second
expect(g60.tick()).to_equal(60)
expect(g30.tick()).to_equal(60)
expect(g120.tick()).to_equal(60)
# oracle: position and score match identically across 30/60/120 Hz
expect(_abs_f(g30.player_x() - g60.player_x()) < 0.0001).to_equal(true)
expect(_abs_f(g120.player_x() - g60.player_x()) < 0.0001).to_equal(true)
expect(_abs_f(g30.player_y() - g60.player_y()) < 0.0001).to_equal(true)
expect(_abs_f(g120.player_y() - g60.player_y()) < 0.0001).to_equal(true)
expect(g30.score()).to_equal(g60.score())
expect(g120.score()).to_equal(g60.score())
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
