# Coin Garden End-to-End 2D Vertical Slice

> This specification validates the first-party **Coin Garden** 2D platformer vertical

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Coin Garden End-to-End 2D Vertical Slice

This specification validates the first-party **Coin Garden** 2D platformer vertical

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-2D-COIN-007 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/coin_garden_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates the first-party **Coin Garden** 2D platformer vertical
slice for authors and release QA, exercising real `Game2D` gameplay rules,
coalesced colliders, checkpoint respawn, score-gated exit logic, multi-rate
replay parity, and standalone headless binary execution.

## Scope, Assumptions and Preconditions
- **Scope:** `examples/11_advanced/game2d/coin_garden/data/game.sdn`, `course.sdn`, and `src/main.spl`.
- **Preconditions:** Canonical Coin Garden project files present on disk; `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Give `coin_1` two overlapping colliders, walk across it, and verify `score == 1` (single claim).
2. Advance across `ledge` (`coin_2`, `score == 2`) to `garden`, activate `midway`, fall below `-5.0`,
   and verify respawn at `midway` preserves `score == 2` while invalidating the previous avatar handle.
3. Visit `gate` with `score == 2` -> `is_finished() == false`.
4. Collect `coin_3` (`score == 3`) and touch `gate` -> `is_finished() == true` and `finish_count == 1`.
5. Run `examples/11_advanced/game2d/coin_garden/src/main.spl` with `SIMPLE_GAME_HEADLESS=1 SIMPLE_GAME_MAX_FRAMES=5`
   and verify exit code `0`.

## Syntax
```simple
use std.game2d.{GameTest}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/coin_garden_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Reaching `gate` before collecting 3 coins must leave the course open so returning with coin 3 finishes cleanly.
- Dual colliders on `coin_1` coalesce into a single overlap claim event per `(object_id, player_id)`.
- Retained evidence: Coin Garden playthrough assertions, respawn handle invalidation check, and `main.spl` headless exit code 0.

## Compatibility and limitations
Exercises the full Coin Garden course deterministically via `GameTest` and headless CLI runner.

## Scenarios

### Coin Garden End-to-End 2D Course

#### completes Coin Garden: dual-collider claim, checkpoint respawn, 2-coin lock, 3-coin single finish

- Open Coin Garden manifest and enable dual colliders on coin_1
- Walk across meadow to collect coin_1 despite 2 colliders
   - Expected: gt.score() equals `1`
- Jump onto ledge to collect coin_2, then advance onto garden and midway checkpoint
   - Expected: gt.score() equals `2`
   - Expected: gt.active_checkpoint_id() equals `midway`
- Drop off garden left edge below -5.0 and verify checkpoint respawn at midway
   - Expected: gt.require_avatar(handle_before_fall) is false
   - Expected: gt.require_avatar(gt.avatar_handle()) is true
   - Expected: _abs_f(gt.player_x() - 10.0) < 0.25 is true
   - Expected: gt.score() equals `2`
- Verify reaching gate with 2 coins stays locked (jump over coin_3 to finish_bank)
   - Expected: gt.score() equals `2`
   - Expected: gt.is_finished() is false
- Return to collect coin_3 (score = 3) and enter gate again to finish once
   - Expected: gt.score() equals `3`
   - Expected: gt.is_finished() is true
   - Expected: gt.finish_count() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 64 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-007
# @req NFR-GAME-001
step("Open Coin Garden manifest and enable dual colliders on coin_1")
var gt = GameTest.open(COIN_GARDEN_MANIFEST).unwrap().with_coin_garden_rules()
gt.host.scene.set_pickup_collider_count(ObjectId.literal("coin_1"), 2)

step("Walk across meadow to collect coin_1 despite 2 colliders")
_step_until_x(gt, 1.0, 1.8, 60)
_wait_grounded(gt, 20)
# oracle: dual-collider coin_1 claims exactly once
expect(gt.score()).to_equal(1)

step("Jump onto ledge to collect coin_2, then advance onto garden and midway checkpoint")
_jump_to_x(gt, 1.0, 6.0, 70)
_wait_grounded(gt, 20)
_step_until_x(gt, 1.0, 6.1, 20)
# oracle: collecting coin_2 increments score to 2
expect(gt.score()).to_equal(2)

_jump_to_x(gt, 1.0, 10.0, 70)
_wait_grounded(gt, 20)
_step_until_x(gt, 1.0, 10.2, 25)
# oracle: midway checkpoint activated
expect(gt.active_checkpoint_id()).to_equal("midway")

step("Drop off garden left edge below -5.0 and verify checkpoint respawn at midway")
val handle_before_fall = gt.avatar_handle()
_step_until_x(gt, -1.0, 7.4, 50)
var fall_ticks: i64 = 0
while fall_ticks < 90:
    gt.step(action_frame_from_controller(0.0, 0.0, false, false, false, false, InputContext.Gameplay))
    if not gt.require_avatar(handle_before_fall):
        fall_ticks = 90
    fall_ticks = fall_ticks + 1
# oracle: falling below -5.0 invalidates old avatar handle and respawns at midway while preserving score 2
expect(gt.require_avatar(handle_before_fall)).to_equal(false)
expect(gt.require_avatar(gt.avatar_handle())).to_equal(true)
expect(_abs_f(gt.player_x() - 10.0) < 0.25).to_equal(true)
expect(gt.score()).to_equal(2)

step("Verify reaching gate with 2 coins stays locked (jump over coin_3 to finish_bank)")
_wait_grounded(gt, 20)
_jump_to_x(gt, 1.0, 15.8, 80)
_wait_grounded(gt, 20)
_step_until_x(gt, 1.0, 17.0, 40)
# oracle: score is still 2 at gate, so course does not finish
expect(gt.score()).to_equal(2)
expect(gt.is_finished()).to_equal(false)

step("Return to collect coin_3 (score = 3) and enter gate again to finish once")
_step_until_x(gt, -1.0, 15.4, 40)
_wait_grounded(gt, 10)
_jump_to_x(gt, -1.0, 12.0, 70)
_wait_grounded(gt, 20)
_step_until_x(gt, -1.0, 12.0, 30)
# oracle: coin_3 collected, score equals 3
expect(gt.score()).to_equal(3)

_jump_to_x(gt, 1.0, 17.0, 80)
_wait_grounded(gt, 20)
_step_until_x(gt, 1.0, 17.0, 40)
# oracle: entering gate with 3 coins finishes exactly once
expect(gt.is_finished()).to_equal(true)
expect(gt.finish_count()).to_equal(1)
```

</details>

#### executes Coin Garden src/main.spl headlessly for 5 frames cleanly

- Run examples/11_advanced/game2d/coin_garden/src/main.spl with bounded headless frame env
   - Expected: res.2 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-007
step("Run examples/11_advanced/game2d/coin_garden/src/main.spl with bounded headless frame env")
val res = process_run(
    "sh",
    ["-c", "cd '{COIN_GARDEN_DIR}' && SIMPLE_LIB=../../../../src/lib SIMPLE_GAME_HEADLESS=1 SIMPLE_GAME_MAX_FRAMES=5 ../../../../bin/simple run src/main.spl"]
)
# oracle: Coin Garden main.spl exits with status 0
expect(res.2).to_equal(0)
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
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
