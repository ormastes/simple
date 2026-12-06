# Editor Play-Here Parity, Coalesced Gizmo Undo & Minimal GLB v2 Importer

> This specification validates isolated Play-Here editor simulation parity against

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Editor Play-Here Parity, Coalesced Gizmo Undo & Minimal GLB v2 Importer

This specification validates isolated Play-Here editor simulation parity against

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-EDITOR-011 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/sim_editor_parity_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates isolated Play-Here editor simulation parity against
CLI runs, single-step undo coalescing across multi-frame gizmo drags, structured
field validation errors, and minimal GLB v2 static+rigged asset importing with
override preservation.

## Scope, Assumptions and Preconditions
- **Scope:** `EditorSceneDocument`, `PlayHereSession`, `GizmoDragUndoEntry`, and `parse_glb_minimal` / `reimport_glb_preserving_overrides`.
- **Preconditions:** Canonical Coin Garden manifest on disk and in-memory GLB v2 binary chunk builder.

## Overview
1. Compare CLI headless `GameTest` vs editor `play_here_start()` over 60 scripted ticks and verify identical `content_hash`, tick count, player coordinates, score, and framebuffer hash, leaving the authoring doc untouched on `play_here_stop`.
2. Drag `coin_1` across 5 gizmo update frames and verify 1 undo step restores the exact original coordinates and clean state.
3. Verify structured `GameError` carries `object_id` and `field_path` on invalid field edits.
4. Import a static+1-skin GLB v2 binary, reject unsupported `KHR_draco_mesh_compression` and 2-skin GLBs before spawn naming file + node path, and preserve `ObjectId` overrides on reimport.

## Syntax
```simple
use std.nogc_sync_mut.editor.scene_authoring.{EditorSceneDocument}
use std.nogc_sync_mut.engine.resource.glb_minimal.{build_minimal_glb_bytes, parse_glb_minimal}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/sim_editor_parity_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Stopping a Play-Here session disposes temporary simulation allocations without mutating the open authoring scene.
- Unsupported GLB features abort before entity spawning with `[GAME-GLB-004]` or `[GAME-GLB-005]` citing `file_path` and `nodes[0]/...`.
- Retained evidence: matching 60-tick CLI vs Play-Here frame hashes, undo depth 1, and preserved `ObjectId` overrides.

## Compatibility and limitations
Exercises binary GLB v2 chunk parsing and headless Play-Here simulation locally without native GUI windows.

## Scenarios

### Editor Play-Here Parity, Gizmo Undo and GLB v2 Minimal Subset

#### matches CLI 60-tick state and framebuffer hash in Play-Here and leaves doc untouched on stop

- Open CLI GameTest and editor PlayHereSession from Coin Garden manifest
   - Expected: doc.content_hash() equals `sess.baseline_hash`
- Step both instances across 60 identical Gameplay frames
   - Expected: sess.tick() equals `60`
   - Expected: sess.tick() equals `cli_gt.tick()`
   - Expected: math_abs(sess.player_x() - cli_gt.player_x()) < 0.0001 is true
   - Expected: math_abs(sess.player_y() - cli_gt.player_y()) < 0.0001 is true
   - Expected: sess.score() equals `cli_gt.score()`
   - Expected: sess.frame_hash_str() equals `cli_gt.frame_hash_str()`
- Stop Play-Here and verify authoring document stays clean
   - Expected: doc.dirty is false
   - Expected: doc.content_hash() equals `sess.baseline_hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-011
# @req NFR-GAME-001
step("Open CLI GameTest and editor PlayHereSession from Coin Garden manifest")
var cli_gt = GameTest.open(COIN_GARDEN_MANIFEST).unwrap().with_coin_garden_rules()
var doc = EditorSceneDocument.open(COIN_GARDEN_MANIFEST).unwrap()
var sess = doc.play_here_start().unwrap()
# oracle: initial document content hash equals Play-Here baseline hash
expect(doc.content_hash()).to_equal(sess.baseline_hash)

step("Step both instances across 60 identical Gameplay frames")
var t: i64 = 0
while t < 60:
    val f = action_frame_from_controller(1.0, 0.0, t == 22, t == 22, false, false, InputContext.Gameplay)
    cli_gt.step(f)
    sess.step(f)
    t = t + 1
# oracle: tick, coordinates, score, and framebuffer hash match between CLI and Play-Here
expect(sess.tick()).to_equal(60)
expect(sess.tick()).to_equal(cli_gt.tick())
expect(math_abs(sess.player_x() - cli_gt.player_x()) < 0.0001).to_equal(true)
expect(math_abs(sess.player_y() - cli_gt.player_y()) < 0.0001).to_equal(true)
expect(sess.score()).to_equal(cli_gt.score())
expect(sess.frame_hash_str()).to_equal(cli_gt.frame_hash_str())

step("Stop Play-Here and verify authoring document stays clean")
doc.play_here_stop(sess)
# oracle: authoring document remains unmodified with dirty == false
expect(doc.dirty).to_equal(false)
expect(doc.content_hash()).to_equal(sess.baseline_hash)
```

</details>

#### coalesces multi-frame gizmo drag into 1 undo entry and emits structured field diagnostics

- Drag coin_1 across 5 pointer updates and end drag
   - Expected: doc.begin_gizmo_drag(coin_id) is true
   - Expected: doc.undo_depth() equals `1`
   - Expected: math_abs(p1.0 - (p0.0 + 1.0)) < 0.0001 is true
   - Expected: math_abs(p1.1 - (p0.1 + 0.5)) < 0.0001 is true
- Execute single undo and verify clean restoration
   - Expected: doc.undo() is true
   - Expected: math_abs(p2.0 - p0.0) < 0.0001 is true
   - Expected: math_abs(p2.1 - p0.1) < 0.0001 is true
   - Expected: doc.dirty is false
- Validate negative size diagnostic names object_id and field_path
   - Expected: diag.is_some() is true
   - Expected: diag.unwrap().object_id equals `meadow`
   - Expected: diag.unwrap().field_path equals `size.width`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-011
step("Drag coin_1 across 5 pointer updates and end drag")
var doc = EditorSceneDocument.open(COIN_GARDEN_MANIFEST).unwrap()
val coin_id = ObjectId.literal("coin_1")
val p0 = doc.position_of(coin_id)
expect(doc.begin_gizmo_drag(coin_id)).to_equal(true)
var step_i: i64 = 0
while step_i < 5:
    doc.update_gizmo_drag(0.2, 0.1)
    step_i = step_i + 1
doc.end_gizmo_drag()
val p1 = doc.position_of(coin_id)
# oracle: 5-frame drag moves coin_1 by (+1.0, +0.5) with undo stack depth 1
expect(doc.undo_depth()).to_equal(1)
expect(math_abs(p1.0 - (p0.0 + 1.0)) < 0.0001).to_equal(true)
expect(math_abs(p1.1 - (p0.1 + 0.5)) < 0.0001).to_equal(true)

step("Execute single undo and verify clean restoration")
expect(doc.undo()).to_equal(true)
val p2 = doc.position_of(coin_id)
# oracle: single undo restores original coordinates and clears dirty flag
expect(math_abs(p2.0 - p0.0) < 0.0001).to_equal(true)
expect(math_abs(p2.1 - p0.1) < 0.0001).to_equal(true)
expect(doc.dirty).to_equal(false)

step("Validate negative size diagnostic names object_id and field_path")
val diag = doc.validate_field_number("meadow", "size.width", -2.0, true)
# oracle: validation error names meadow and size.width
expect(diag.is_some()).to_equal(true)
expect(diag.unwrap().object_id).to_equal("meadow")
expect(diag.unwrap().field_path).to_equal("size.width")
```

</details>

#### parses static+1-skin GLB v2, rejects unsupported extensions/multi-skin, and preserves overrides on reimport

- Build and parse valid 1-mesh + 1-skin + 1-clip GLB v2 binary
   - Expected: ok_res.is_ok() is true
   - Expected: parsed.mesh_count equals `1`
   - Expected: parsed.skin_count equals `1`
   - Expected: parsed.animation_count equals `1`
   - Expected: parsed.vertex_count equals `3`
- Verify unsupported extension and multi-skin fail pre-spawn with file and node path
   - Expected: draco_res.is_err() is true
   - Expected: draco_res.unwrap_err().file_path equals `assets/rock_draco.glb`
   - Expected: draco_res.unwrap_err().node_path equals `nodes[0]/RockNode`
   - Expected: multi_res.is_err() is true
   - Expected: multi_res.unwrap_err().code equals `GAME-GLB-005`
   - Expected: multi_res.unwrap_err().node_path equals `nodes[0]/DualRig`
- Reimport GLB and verify existing scene ObjectId placement and material overrides survive
   - Expected: re_res.is_ok() is true
   - Expected: pair.1[0].object_id.as_text() equals `hero_statue`
   - Expected: pair.1[0].material_override equals `GoldTrim`


<details>
<summary>Executable SSpec</summary>

Runnable source: 43 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-011
step("Build and parse valid 1-mesh + 1-skin + 1-clip GLB v2 binary")
val dummy_bin: [u8] = [0u8, 0u8, 0u8, 0u8, 1u8, 0u8, 0u8, 0u8, 2u8, 0u8, 0u8, 0u8]
val good_json = "{{\"asset\":{{\"version\":\"2.0\"}},\"nodes\":[{{\"name\":\"HeroNode\"}}],\"meshes\":[{{\"name\":\"HeroMesh\"}}],\"skins\":[{{\"name\":\"HeroRig\"}}],\"animations\":[{{\"name\":\"Run\"}}],\"materials\":[{{\"name\":\"ArmorMat\"}}]}}"
val good_glb = build_minimal_glb_bytes(good_json, dummy_bin)
val ok_res = parse_glb_minimal("assets/hero.glb", good_glb)
# oracle: valid rigged GLB returns 1 mesh, 1 skin, 1 clip, and 3 vertices
expect(ok_res.is_ok()).to_equal(true)
val parsed = ok_res.unwrap()
expect(parsed.mesh_count).to_equal(1)
expect(parsed.skin_count).to_equal(1)
expect(parsed.animation_count).to_equal(1)
expect(parsed.vertex_count).to_equal(3)

step("Verify unsupported extension and multi-skin fail pre-spawn with file and node path")
val draco_json = "{{\"extensionsRequired\":[\"KHR_draco_mesh_compression\"],\"nodes\":[{{\"name\":\"RockNode\"}}],\"meshes\":[{{\"name\":\"Rock\"}}]}}"
val draco_res = parse_glb_minimal("assets/rock_draco.glb", build_minimal_glb_bytes(draco_json, dummy_bin))
# oracle: unsupported Draco GLB fails citing file path and nodes[0]/RockNode
expect(draco_res.is_err()).to_equal(true)
expect(draco_res.unwrap_err().file_path).to_equal("assets/rock_draco.glb")
expect(draco_res.unwrap_err().node_path).to_equal("nodes[0]/RockNode")

val multi_skin_json = "{{\"nodes\":[{{\"name\":\"DualRig\"}}],\"meshes\":[{{\"name\":\"Boss\"}}],\"skins\":[{{\"name\":\"RigA\"}},{{\"name\":\"RigB\"}}]}}"
val multi_res = parse_glb_minimal("assets/boss.glb", build_minimal_glb_bytes(multi_skin_json, dummy_bin))
# oracle: 2-skin GLB rejected before spawn with GAME-GLB-005
expect(multi_res.is_err()).to_equal(true)
expect(multi_res.unwrap_err().code).to_equal("GAME-GLB-005")
expect(multi_res.unwrap_err().node_path).to_equal("nodes[0]/DualRig")

step("Reimport GLB and verify existing scene ObjectId placement and material overrides survive")
val overrides: [GlbSceneOverride] = [
    GlbSceneOverride(
        object_id: ObjectId.literal("hero_statue"),
        pos_x: 4.5, pos_y: 1.0, pos_z: -3.0,
        material_override: "GoldTrim"
    )
]
val re_res = reimport_glb_preserving_overrides("assets/hero.glb", good_glb, overrides)
# oracle: reimport keeps ObjectId hero_statue override intact
expect(re_res.is_ok()).to_equal(true)
val pair = re_res.unwrap()
expect(pair.1[0].object_id.as_text()).to_equal("hero_statue")
expect(pair.1[0].material_override).to_equal("GoldTrim")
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
