# Transactional Save Slots, Content Hash Stability & ObjectId Migration

> This specification validates crash-safe `SaveSlot` persistence via `FiberSchedV1`,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Transactional Save Slots, Content Hash Stability & ObjectId Migration

This specification validates crash-safe `SaveSlot` persistence via `FiberSchedV1`,

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-SAVE-010 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/save_migration_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates crash-safe `SaveSlot` persistence via `FiberSchedV1`,
monotonic `Revision` rejection, label-rename hash invariance, and explicit
authored `ObjectId` save migration.

## Scope, Assumptions and Preconditions
- **Scope:** `SaveSlot`, `SaveState`, `Revision`, `scene_content_hash`, and `migrate_save_object_ids`.
- **Preconditions:** Writable temporary `/tmp` save directory; canonical Coin Garden `course.sdn`.

## Overview
1. Commit Revision 2 via `SaveSlot`, simulate an interrupted temp-file write, and verify
   reloading returns intact Revision 2 along with `FiberSchedV1` `IO_WRITE` telemetry.
2. Attempt saving Revision 2 again or Revision 1 -> rejected with `GAME-SAVE-003`.
3. Rename display-only `label` fields in `course.sdn`, verify `scene_content_hash` stays identical.
4. Rename `midway` -> `garden_checkpoint` via explicit migration table and verify `migrate_save_object_ids` preserves checkpoint & claimed IDs.

## Syntax
```simple
use std.game.{ObjectId, SceneAssetId, Revision, Points, SaveState, LoadOutcome, migrate_save_object_ids, scene_content_hash}
use std.game2d.{SaveSlot}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/save_migration_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Regressing save revisions yield `GAME-SAVE-003` without overwriting the active slot.
- Interrupted temp writes leave `.tmp` staging isolated from the committed `.sdn` save slot.
- Retained evidence: `SaveSlot.last_fiber_receipt_sdn()` IO_WRITE completion, hash equality on label edits, and migrated save `checkpoint_id`.

## Compatibility and limitations
Exercises atomic temp+rename save durability and deterministic SDN schema migration locally on `/tmp`.

## Scenarios

### Transactional Save Slots and ObjectId Migration

#### preserves prior valid SaveState on interrupted write and emits FiberSchedV1 IO_WRITE receipt

- Commit Revision 2 into temporary SaveSlot
   - Expected: commit_res.is_ok() is true
   - Expected: receipt contains `simple-carbon-fiber-sched-v1`
   - Expected: receipt contains `io_write`
- Simulate interrupted temp write with corrupt payload and reload slot
   - Expected: fail_res.is_err() is true
   - Expected: loaded_res.is_ok() is true
   - Expected: s.revision.value equals `2`
   - Expected: s.score.value equals `2`
   - Expected: s.checkpoint_id.as_text() equals `midway`
   - Expected: "loaded" equals `NewGame`
- Verify lower or equal Revision commits fail with GAME-SAVE-003
   - Expected: stale_res.is_err() is true
   - Expected: stale_res.unwrap_err().code equals `GAME-SAVE-003`


<details>
<summary>Executable SSpec</summary>

Runnable source: 52 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-010
# @req NFR-GAME-005
step("Commit Revision 2 into temporary SaveSlot")
val tmp = "/tmp/simple_game_save_slot_test"
val _ = dir_remove_all(tmp)
val _ = dir_create_all(tmp)
val slot_path = "{tmp}/slot_0.sdn"

var slot = SaveSlot.open(slot_path)
val st2 = SaveState.create(
    Revision.of(2),
    SceneAssetId.of("data/course.sdn"),
    ObjectId.literal("midway"),
    Points.of(2),
    ["coin_1", "coin_2"]
)
val commit_res = slot.commit(st2)
# oracle: initial commit succeeds and returns FiberSchedV1 Carbon receipt
expect(commit_res.is_ok()).to_equal(true)
val receipt = slot.last_fiber_receipt_sdn()
expect(receipt.contains("simple-carbon-fiber-sched-v1")).to_equal(true)
expect(receipt.contains("io_write")).to_equal(true)

step("Simulate interrupted temp write with corrupt payload and reload slot")
val fail_res = slot.simulate_interrupted_write("corrupt partial write truncated")
expect(fail_res.is_err()).to_equal(true)

var reader = SaveSlot.open(slot_path)
val loaded_res = reader.load()
# oracle: primary slot remains intact at Revision 2 with score 2
expect(loaded_res.is_ok()).to_equal(true)
match loaded_res.unwrap():
    case LoadOutcome.Loaded(s):
        expect(s.revision.value).to_equal(2)
        expect(s.score.value).to_equal(2)
        expect(s.checkpoint_id.as_text()).to_equal("midway")
    case LoadOutcome.NewGame:
        expect("loaded").to_equal("NewGame")

step("Verify lower or equal Revision commits fail with GAME-SAVE-003")
val stale = SaveState.create(
    Revision.of(2),
    SceneAssetId.of("data/course.sdn"),
    ObjectId.literal("midway"),
    Points.of(1),
    ["coin_1"]
)
val stale_res = reader.commit(stale)
# oracle: stale revision 2 <= 2 rejected
expect(stale_res.is_err()).to_equal(true)
expect(stale_res.unwrap_err().code).to_equal("GAME-SAVE-003")
val _ = dir_remove_all(tmp)
```

</details>

#### keeps scene_content_hash invariant across display label edits and migrates renamed ObjectIds

- Parse Coin Garden course.sdn and compute canonical scene_content_hash
- Mutate display-only label strings on coin_1 and midway
   - Expected: hash_b equals `hash_a`
- Apply explicit ObjectId migration table for checkpoint and coin rename
   - Expected: migrated.checkpoint_id.as_text() equals `garden_checkpoint`
   - Expected: migrated.claimed_ids[0] equals `sun_coin_1`
   - Expected: migrated.claimed_ids[1] equals `coin_2`
   - Expected: migrated.score.value equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-010
step("Parse Coin Garden course.sdn and compute canonical scene_content_hash")
val src_a = file_read_text("examples/11_advanced/game2d/coin_garden/data/course.sdn") ?? ""
val desc_a = parse_scene_sdn("data/course.sdn", src_a, 2).unwrap()
val hash_a = scene_content_hash(desc_a)

step("Mutate display-only label strings on coin_1 and midway")
val src_b = src_a.replace("midway: {{", "midway: {{ label: \"Halfway Bell\",")
    .replace("coin_1: {{", "coin_1: {{ label: \"Sun Token\",")
val desc_b = parse_scene_sdn("data/course.sdn", src_b, 2).unwrap()
val hash_b = scene_content_hash(desc_b)
# oracle: display-only label edits leave canonical scene_content_hash unchanged
expect(hash_b).to_equal(hash_a)

step("Apply explicit ObjectId migration table for checkpoint and coin rename")
val before = SaveState.create(
    Revision.of(3),
    SceneAssetId.of("data/course.sdn"),
    ObjectId.literal("midway"),
    Points.of(2),
    ["coin_1", "coin_2"]
)
val migrated = migrate_save_object_ids(
    before,
    ["midway", "coin_1"],
    ["garden_checkpoint", "sun_coin_1"]
)
# oracle: migrated save updates checkpoint_id and claimed_ids cleanly
expect(migrated.checkpoint_id.as_text()).to_equal("garden_checkpoint")
expect(migrated.claimed_ids[0]).to_equal("sun_coin_1")
expect(migrated.claimed_ids[1]).to_equal("coin_2")
expect(migrated.score.value).to_equal(2)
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
