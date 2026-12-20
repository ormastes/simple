# Sky Steps End-to-End 3D Course, Single-Source Prefabs, Character Motor & Camera Rig

> This specification validates the first-party **Sky Steps** 3D obstacle course,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Sky Steps End-to-End 3D Course, Single-Source Prefabs, Character Motor & Camera Rig

This specification validates the first-party **Sky Steps** 3D obstacle course,

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-3D-SKY-008 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/sky_steps_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates the first-party **Sky Steps** 3D obstacle course,
single-source `Platform3D` physics+render updates, capsule motor behaviors
(step climb, ceiling clamp, moving platform carry, checkpoint respawn),
occlusion-aware `CameraRig3D`, and standalone headless binary execution.

## Scope, Assumptions and Preconditions
- **Scope:** `examples/11_advanced/game3d/sky_steps/{data/game.sdn,data/course.sdn,src/main.spl}`, `std.game3d`, and `PhysicsWorld3D` capsule/raycast queries.
- **Preconditions:** Canonical Sky Steps files present on disk; `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Reach `finish` at `goal_deck` before activating `midway` -> `is_finished() == false`.
2. Reach `midway` on `rest_deck`, drop below `-5.0`, verify respawn at `midway (0.0, 0.8, -9.0)` with old handle expired, then complete `finish` once (`finish_count == 1`).
3. Resize `rest_deck` from `5.0 m` to `7.0 m` wide and verify BOTH `raycast_down_at(3.2, ...)` AND rendered silhouette pixel `(3.2, -9.0)` switch from miss/background to hit/occupied.
4. Exercise ceiling collision clamp, moving-platform carry, camera occlusion snap + recovery, `add_rest_deck` helper, and `sky_steps/src/main.spl` headless run (`exit 0`).

## Syntax
```simple
use std.game3d.{Game3D, GameTest3D, Platform3D, add_rest_deck}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/sky_steps_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- `finish` enforces `requires_checkpoint: "midway"` so early entry before checkpoint activation does not fire `on_goal`.
- Resizing a `Platform3D` updates both `PhysicsWorld3D` box half-extents and render silhouette bounds atomically.
- Retained evidence: checkpoint-gated Sky Steps completion, resize raycast+pixel parity, moving platform delta, and `main.spl` exit status 0.

## Compatibility and limitations
Exercises Sky Steps 3D rules via `PhysicsWorld3D`, software silhouette projection, and headless CLI execution.

## Scenarios

### Sky Steps 3D Course, Motor, Camera and Single-Source Prefabs

#### enforces midway checkpoint gate before finish, respawns on fall, and finishes once

- Verify finish stays locked when reached directly without activating midway
   - Expected: gt_skip.active_checkpoint_id() equals ``
   - Expected: gt_skip.is_finished() is false
- Traverse Sky Steps from start -> first_step -> rest_deck (midway)
   - Expected: gt.active_checkpoint_id() equals `midway`
- Drop below -5.0 and verify respawn at midway while expiring old handle
   - Expected: gt.require_avatar(old_h) is false
   - Expected: gt.require_avatar(gt.avatar_handle()) is true
   - Expected: math_abs(gt.player_z() - (-9.0)) < 0.25 is true
- Climb left_step and reach finish at goal_deck to finish once
   - Expected: gt.is_finished() is true
   - Expected: gt.finish_count() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-008
step("Verify finish stays locked when reached directly without activating midway")
var gt_skip = GameTest3D.open(SKY_STEPS_MANIFEST).unwrap().with_sky_steps_rules()
gt_skip.host.motor.reset_at(0.0, 0.6, -17.0)
_settle3d(gt_skip, 8)
# oracle: reaching goal_deck before midway leaves finish locked
expect(gt_skip.active_checkpoint_id()).to_equal("")
expect(gt_skip.is_finished()).to_equal(false)

step("Traverse Sky Steps from start -> first_step -> rest_deck (midway)")
var gt = GameTest3D.open(SKY_STEPS_MANIFEST).unwrap().with_sky_steps_rules()
_settle3d(gt, 8)
_drive_jump_to(gt, 0.5, -1.8, false, 30)
_drive_jump_to(gt, 1.0, -5.0, true, 65)
_settle3d(gt, 10)
_drive_jump_to(gt, 0.0, -9.0, true, 65)
_settle3d(gt, 10)
# oracle: midway checkpoint activated at rest_deck
expect(gt.active_checkpoint_id()).to_equal("midway")

step("Drop below -5.0 and verify respawn at midway while expiring old handle")
val old_h = gt.avatar_handle()
gt.host.motor.reset_at(0.0, -5.5, -9.0)
gt.step(action_frame_from_controller(0.0, 0.0, false, false, false, false, InputContext.Gameplay))
# oracle: respawn invalidates old avatar handle and returns player to midway
expect(gt.require_avatar(old_h)).to_equal(false)
expect(gt.require_avatar(gt.avatar_handle())).to_equal(true)
expect(math_abs(gt.player_z() - (-9.0)) < 0.25).to_equal(true)

step("Climb left_step and reach finish at goal_deck to finish once")
_settle3d(gt, 10)
_drive_jump_to(gt, -2.0, -13.0, true, 75)
_settle3d(gt, 10)
_drive_jump_to(gt, 0.0, -17.0, true, 75)
_settle3d(gt, 10)
# oracle: reaching finish after midway completes Sky Steps once
expect(gt.is_finished()).to_equal(true)
expect(gt.finish_count()).to_equal(1)
```

</details>

#### resizes rest_deck from 5m to 7m updating physics raycast and rendered pixels in lockstep

- Check downward raycast and rendered pixel at x=+/-3.2, z=-9.0 before resize
   - Expected: miss_r.is_none() is true
   - Expected: miss_l.is_none() is true
   - Expected: px_before is false
- Resize rest_deck to 7.0m width and re-check raycast and rendered pixel
   - Expected: ok_resize is true
   - Expected: hit_r.is_some() is true
   - Expected: hit_l.is_some() is true
   - Expected: hit_r.unwrap().object_id.as_text() equals `rest_deck`
   - Expected: px_after is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-008
# @req REQ-GAME-009
step("Check downward raycast and rendered pixel at x=+/-3.2, z=-9.0 before resize")
var gt = GameTest3D.open(SKY_STEPS_MANIFEST).unwrap().with_sky_steps_rules()
val miss_r = gt.raycast_down_at(3.2, 5.0, -9.0)
val miss_l = gt.raycast_down_at(-3.2, 5.0, -9.0)
val px_before = gt.pixel_occupied_at_world(3.2, -9.0)
# oracle: 5m wide rest_deck does not reach x = +/-3.2
expect(miss_r.is_none()).to_equal(true)
expect(miss_l.is_none()).to_equal(true)
expect(px_before).to_equal(false)

step("Resize rest_deck to 7.0m width and re-check raycast and rendered pixel")
val ok_resize = gt.resize_platform(ObjectId.literal("rest_deck"), Size3.metres(7.0, 1.0, 3.0).unwrap())
expect(ok_resize).to_equal(true)
val hit_r = gt.raycast_down_at(3.2, 5.0, -9.0)
val hit_l = gt.raycast_down_at(-3.2, 5.0, -9.0)
val px_after = gt.pixel_occupied_at_world(3.2, -9.0)
# oracle: resized 7m rest_deck hits raycasts and renders occupied pixels at x = +/-3.2
expect(hit_r.is_some()).to_equal(true)
expect(hit_l.is_some()).to_equal(true)
expect(hit_r.unwrap().object_id.as_text()).to_equal("rest_deck")
expect(px_after).to_equal(true)
```

</details>

#### handles ceiling bump, moving platform ride, camera occlusion recovery, and add_rest_deck helper

- Verify ceiling box clamps upward jump velocity to <= 0
   - Expected: hit_ceil is true
   - Expected: motor.pos_y + 1.7 <= 2.25 is true
- Verify moving platform carries rider cleanly and add_rest_deck spawns extra deck
   - Expected: extra_res.is_ok() is true
   - Expected: math_abs(rider.pos_x - 1.5) < 0.15 is true
- Verify CameraRig3D pulls in for wall occluder and recovers once clear
   - Expected: blocked_dist < open_dist * 0.6 is true
   - Expected: rig.current_distance > open_dist * 0.95 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 58 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-009
step("Verify ceiling box clamps upward jump velocity to <= 0")
var sc = Scene3D.create(WorldId.of(501))
val _ = sc.spawn_platform(ObjectId.literal("floor"), Placement3.at_metres(0.0, -0.5, 0.0), Platform3D.box(Size3.metres(6.0, 1.0, 6.0).unwrap()))
val _ = sc.spawn_platform(ObjectId.literal("ceil"), Placement3.at_metres(0.0, 2.4, 0.0), Platform3D.box(Size3.metres(4.0, 0.4, 4.0).unwrap()))
var motor = CharacterMotor3D.at(0.0, 0.0, 0.0)
motor.grounded = true
var ct: i64 = 0
var hit_ceil = false
while ct < 25:
    motor.step(sc, 0.0, 0.0, ct == 0, 1.0 / 60.0)
    if ct > 1 and motor.vel_y == 0.0 and not motor.grounded:
        hit_ceil = true
    ct = ct + 1
# oracle: overhead ceiling at y=2.2 clamped capsule top (<= 2.2) and zeroed upward velocity
expect(hit_ceil).to_equal(true)
expect(motor.pos_y + 1.7 <= 2.25).to_equal(true)

step("Verify moving platform carries rider cleanly and add_rest_deck spawns extra deck")
var sc2 = Scene3D.create(WorldId.of(502))
val _ = sc2.spawn_platform(
    ObjectId.literal("ferry"),
    Placement3.at_metres(0.0, -0.5, 0.0),
    Platform3D.moving_box(Size3.metres(4.0, 1.0, 4.0).unwrap(), 3.0, 0.0, 0.0, 10.0)
)
val extra_res = add_rest_deck(sc2, ObjectId.literal("extra_deck"), Placement3.at_metres(0.0, 0.0, -8.0), 6.0)
expect(extra_res.is_ok()).to_equal(true)
var rider = CharacterMotor3D.at(0.0, 0.0, 0.0)
rider.grounded = true
var mt: i64 = 0
while mt < 30:
    rider.step(sc2, 0.0, 0.0, false, 1.0 / 60.0)
    mt = mt + 1
# oracle: rider x followed 3.0 m/s moving ferry for 0.5s (~1.5m)
expect(math_abs(rider.pos_x - 1.5) < 0.15).to_equal(true)

step("Verify CameraRig3D pulls in for wall occluder and recovers once clear")
var sc3 = Scene3D.create(WorldId.of(503))
var rig = CameraRig3D.third_person_orbit()
rig.update(sc3, 0.0, 0.0, 0.0)
val open_dist = rig.current_distance
val _ = sc3.spawn_platform(
    ObjectId.literal("occluder"),
    Placement3.at_metres(0.0, 1.8, 2.0),
    Platform3D.box(Size3.metres(4.0, 3.0, 0.4).unwrap())
)
rig.update(sc3, 0.0, 0.0, 0.0)
val blocked_dist = rig.current_distance
# oracle: occluder pulls camera boom noticeably closer than open orbit distance
expect(blocked_dist < open_dist * 0.6).to_equal(true)
sc3.teardown_all()
var sc3_clear = Scene3D.create(WorldId.of(504))
var rt: i64 = 0
while rt < 15:
    rig.update(sc3_clear, 0.0, 0.0, 0.0)
    rt = rt + 1
# oracle: clearing occlusion recovers camera distance toward desired orbit length
expect(rig.current_distance > open_dist * 0.95).to_equal(true)
```

</details>

#### executes Sky Steps src/main.spl headlessly for 5 frames cleanly

- Run examples/11_advanced/game3d/sky_steps/src/main.spl with bounded headless frame env
   - Expected: res.2 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-008
step("Run examples/11_advanced/game3d/sky_steps/src/main.spl with bounded headless frame env")
val res = process_run(
    "sh",
    ["-c", "cd '{SKY_STEPS_DIR}' && SIMPLE_LIB=../../../../src/lib SIMPLE_GAME_HEADLESS=1 SIMPLE_GAME_MAX_FRAMES=5 ../../../../bin/simple run src/main.spl"]
)
# oracle: Sky Steps main.spl exits with status 0
expect(res.2).to_equal(0)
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
