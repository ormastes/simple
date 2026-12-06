# Prefab Dependencies, Generational Handles & Callback Lifetime Safety

> This specification verifies typed prefab spawn validation (missing dependencies,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Prefab Dependencies, Generational Handles & Callback Lifetime Safety

This specification verifies typed prefab spawn validation (missing dependencies,

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-LIFE-005 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/prefab_lifetime_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification verifies typed prefab spawn validation (missing dependencies,
cycles, rollback), generational `Handle<T>` invalidation across slot reuse,
callback token expiry, duplicate handler rejection, reopen cleanup, and
non-fatal audio fault isolation.

## Scope, Assumptions and Preconditions
- **Scope:** `Scene2D`, `Handle<T>`, `CallbackTxBox`, `Game2D.on_pickup`, and `Game2D.close`.
- **Preconditions:** Canonical Coin Garden manifest plus isolated temporary fixture for optional audio failure test.

## Overview
1. Reject missing parent dependencies and parent cycles with structured `SpawnError`.
2. Verify failed spawn rollback and despawn+slot-reuse invalidate stale `Handle<T>`s with `HandleError`.
3. Retain a `Pickup` token outside `on_pickup`, call `claim`, and verify expiry diagnostic `GAME-LIFE-001`.
4. Register duplicate `on_pickup` handlers and verify `validate_setup()` / `run()` fails with `GAME-SETUP-001` before tick 1.
5. Close and reopen a `Game2D` world 5 times and assert zero leaked subscriptions (`active_subscription_count() == 0`).
6. Fail an optional pickup sound during `coin_1` collection and verify the score commit survives intact.

## Syntax
```simple
use std.game.{WorldId, ObjectId, EntityKind, Placement2, Player, Pickup}
use std.game2d.{Scene2D, Pickup2D, Game2D}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/prefab_lifetime_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Stale handle use after despawn/reallocate yields `GAME-HANDLE-001`.
- Duplicate handler setup triggers `GAME-SETUP-001` prior to simulation tick 1.
- Retained evidence: handle generation bump assertions, expired callback violation string, and leaked subscription count 0.

## Compatibility and limitations
Exercises transactional SoA lifetime guarantees deterministically in memory and headless mode.

## Scenarios

### Prefab Dependencies, Handle Generations and Callback Lifetimes

#### rejects missing parents, self-cycles, rolled-back spawns, and recycled stale handles

- Attempt spawns with missing parent and self-cycle
   - Expected: miss.is_err() is true
   - Expected: miss.unwrap_err().code equals `GAME-SPAWN-003`
   - Expected: cyc.is_err() is true
   - Expected: cyc.unwrap_err().code equals `GAME-SPAWN-004`
- Verify failed spawn rollback invalidates reserved candidate handle
   - Expected: fail_sp.is_err() is true
   - Expected: req_after_fail.is_err() is true
   - Expected: req_after_fail.unwrap_err().code equals `GAME-HANDLE-001`
- Despawn slot, reallocate into the same slot, and verify old Handle fails
   - Expected: sc.despawn(h1, EntityKind.Pickup).is_ok() is true
   - Expected: h2.slot equals `old_slot`
   - Expected: h2.generation > h1.generation is true
   - Expected: stale_res.is_err() is true
   - Expected: stale_res.unwrap_err().code equals `GAME-HANDLE-001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-005
# @req REQ-GAME-006
step("Attempt spawns with missing parent and self-cycle")
var sc = Scene2D.create(WorldId.of(7))
val miss = sc.spawn_pickup_with_parent(
    ObjectId.literal("coin_x"), ObjectId.literal("missing_plat"),
    Placement2.at_metres(1.0, 1.0), Pickup2D.coin()
)
# oracle: missing parent returns GAME-SPAWN-003
expect(miss.is_err()).to_equal(true)
expect(miss.unwrap_err().code).to_equal("GAME-SPAWN-003")

val cyc = sc.spawn_pickup_with_parent(
    ObjectId.literal("self_node"), ObjectId.literal("self_node"),
    Placement2.at_metres(1.0, 1.0), Pickup2D.coin()
)
# oracle: parent cycle returns GAME-SPAWN-004
expect(cyc.is_err()).to_equal(true)
expect(cyc.unwrap_err().code).to_equal("GAME-SPAWN-004")

step("Verify failed spawn rollback invalidates reserved candidate handle")
val cand = sc.reserve_candidate_handle(EntityKind.Pickup, ObjectId.literal("bad_coin"))
val fail_sp = sc.spawn_with_failing_step(ObjectId.literal("bad_coin"), Placement2.at_metres(2.0, 2.0), "missing.png")
expect(fail_sp.is_err()).to_equal(true)
val req_after_fail = sc.require_slot(cand, EntityKind.Pickup)
# oracle: candidate handle from rolled-back spawn is stale
expect(req_after_fail.is_err()).to_equal(true)
expect(req_after_fail.unwrap_err().code).to_equal("GAME-HANDLE-001")

step("Despawn slot, reallocate into the same slot, and verify old Handle fails")
val h1 = sc.spawn_pickup(ObjectId.literal("coin_old"), Placement2.at_metres(1.0, 1.0), Pickup2D.coin()).unwrap()
val old_slot = h1.slot
expect(sc.despawn(h1, EntityKind.Pickup).is_ok()).to_equal(true)
val h2 = sc.spawn_pickup(ObjectId.literal("coin_new"), Placement2.at_metres(3.0, 1.0), Pickup2D.coin()).unwrap()
# oracle: recycled slot keeps index while incrementing generation
expect(h2.slot).to_equal(old_slot)
expect(h2.generation > h1.generation).to_equal(true)
val stale_res = sc.require_slot(h1, EntityKind.Pickup)
# oracle: dereferencing recycled Handle returns GAME-HANDLE-001
expect(stale_res.is_err()).to_equal(true)
expect(stale_res.unwrap_err().code).to_equal("GAME-HANDLE-001")
```

</details>

#### expires retained callback handles after callback exit and rejects duplicate handler registration

- Run callback via Game2D, retain Pickup handle, and mutate after exit
   - Expected: g.score equals `1`
   - Expected: _retained_pickups.len() equals `1`
   - Expected: late_claim is false
   - Expected: leaked_coin.tx.violation contains `GAME-LIFE-001`
- Verify duplicate on_pickup handler returns setup error before tick 1
   - Expected: run_res.is_err() is true
   - Expected: run_res.unwrap_err().code equals `GAME-SETUP-001`
   - Expected: g_dup.tick equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-005
step("Run callback via Game2D, retain Pickup handle, and mutate after exit")
_retained_pickups = []
_retained_players = []
var g = Game2D.open(COIN_GARDEN_MANIFEST).unwrap()
g.on_pickup(_capture_cb)
var t: i64 = 0
while t < 40:
    g.step_action_frame(action_frame_from_controller(1.0, 0.0, false, false, false, false, InputContext.Gameplay))
    t = t + 1
# oracle: callback fired and committed 1 coin while token was live
expect(g.score).to_equal(1)
expect(_retained_pickups.len()).to_equal(1)

val leaked_coin = _retained_pickups[0]
val leaked_player = _retained_players[0]
val late_claim = leaked_coin.claim(leaked_player)
# oracle: retained callback token rejects post-callback mutation with GAME-LIFE-001
expect(late_claim).to_equal(false)
expect(leaked_coin.tx.violation.contains("GAME-LIFE-001")).to_equal(true)
g.close()

step("Verify duplicate on_pickup handler returns setup error before tick 1")
var g_dup = Game2D.open(COIN_GARDEN_MANIFEST).unwrap()
g_dup.on_pickup(_dup_cb_a)
g_dup.on_pickup(_dup_cb_b)
val run_res = g_dup.run()
# oracle: duplicate registration fails setup before simulation advances
expect(run_res.is_err()).to_equal(true)
expect(run_res.unwrap_err().code).to_equal("GAME-SETUP-001")
expect(g_dup.tick).to_equal(0)
```

</details>

#### cleans up all subscriptions on reopen and preserves score when optional audio fails

- Open, step, and close Coin Garden across 5 consecutive cycles
   - Expected: inst.scene.active_subscription_count() equals `0`
- Assign nonexistent audio cue to coin_1 and verify score still commits
   - Expected: g_audio.score equals `1`
   - Expected: g_audio.last_audio_warning contains `nonexistent_optional_chime.wav`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-005
# @req REQ-GAME-006
# @req NFR-GAME-002
step("Open, step, and close Coin Garden across 5 consecutive cycles")
var cycle: i64 = 0
while cycle < 5:
    var inst = Game2D.open(COIN_GARDEN_MANIFEST).unwrap()
    inst.on_pickup(_dup_cb_a)
    inst.step_action_frame(action_frame_from_controller(1.0, 0.0, false, false, false, false, InputContext.Gameplay))
    inst.close()
    # oracle: closed world leaves 0 active scene subscriptions
    expect(inst.scene.active_subscription_count()).to_equal(0)
    cycle = cycle + 1

step("Assign nonexistent audio cue to coin_1 and verify score still commits")
var g_audio = Game2D.open(COIN_GARDEN_MANIFEST).unwrap()
g_audio.scene.set_pickup_sound(ObjectId.literal("coin_1"), "/tmp/nonexistent_optional_chime.wav")
g_audio.on_pickup(_capture_cb)
var t: i64 = 0
while t < 40:
    g_audio.step_action_frame(action_frame_from_controller(1.0, 0.0, false, false, false, false, InputContext.Gameplay))
    t = t + 1
# oracle: missing optional pickup audio records non-fatal warning and keeps score = 1
expect(g_audio.score).to_equal(1)
expect(g_audio.last_audio_warning.contains("nonexistent_optional_chime.wav")).to_equal(true)
g_audio.close()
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
