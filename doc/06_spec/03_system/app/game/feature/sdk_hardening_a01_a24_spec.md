# Game SDK Hardening — Host Profiles, Depth-Buffered 3D & Live-Revision Play Here

> This specification validates the integrated Game2D/Game3D host profiles wired

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Game SDK Hardening — Host Profiles, Depth-Buffered 3D & Live-Revision Play Here

This specification validates the integrated Game2D/Game3D host profiles wired

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-SDK-HARDEN-015 |
| Category | Game SDK |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/sdk_hardening_a01_a24_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates the integrated Game2D/Game3D host profiles wired
to `GameWebShellBridge` and `RenderProviderSession`, depth-buffered software
3D rendering, warm restart determinism, and Studio live-revision Play Here
without mutating on-disk scene files.

## Scope, Assumptions and Preconditions
- **Scope:** `Game2D.run_with_profile`, `Game2D.warm_restart`, `Game3D.render_software_frame`, `Game3D.run_with_profile`, and `EditorSceneDocument.play_here_start_live`.
- **Preconditions:** Coin Garden and Sky Steps examples present; `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Run Coin Garden (`Game2D`) under `software` and `vulkan` (fallback-safe) profiles via `run_with_profile`.
2. Verify `warm_restart()` restores identical initial hash and score.
3. Run Sky Steps (`Game3D`) depth-buffered software frame (orthographic & perspective) and verify `run_with_profile`.
4. Edit an in-memory scene via `EditorSceneDocument.set_label`/`set_asset`, launch `play_here_start_live()`, and verify unsaved edits stay intact while Play Here uses the live scene revision.

## Syntax
```simple
use std.game2d.{Game2D}
use std.game3d.{Game3D}
use std.nogc_sync_mut.editor.scene_authoring.{AuthoringObjectState, EditorSceneDocument}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/sdk_hardening_a01_a24_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- `vulkan` profile without GPU exposure falls back cleanly to `software` without aborting gameplay ticks.
- `play_here_start_live()` must never overwrite disk or clear `doc.dirty`.

## Compatibility and limitations
Executes pure-Simple software rendering and contract verification via interpreter; native AOT and physical desktop window runs remain separate host lanes.

## Scenarios

### Game SDK Host Profiles, 3D Software Frame & Live Play Here

#### runs Game2D with software/vulkan profiles and warm_restart parity

- Open Coin Garden and capture initial state hash
   - Expected: g.tick equals `1`
- Verify warm_restart restores initial hash and tick 0
   - Expected: g.tick equals `0`
   - Expected: g.world_state_hash() equals `init_hash`
- Run 3 frames under software profile and vulkan fallback profile
   - Expected: g.run_with_profile("software", 3).unwrap() equals `3`
   - Expected: g.is_closed is true
   - Expected: g_vk.run_with_profile("vulkan", 2).unwrap() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open Coin Garden and capture initial state hash")
var g = Game2D.open(G1_MANIFEST).unwrap()
val init_hash = g.world_state_hash()
g.step_action_frame(ActionFrame.create(1.0, 0.0, false, false, false, false))
expect(g.tick).to_equal(1)

step("Verify warm_restart restores initial hash and tick 0")
g.warm_restart()
expect(g.tick).to_equal(0)
expect(g.world_state_hash()).to_equal(init_hash)

step("Run 3 frames under software profile and vulkan fallback profile")
expect(g.run_with_profile("software", 3).unwrap()).to_equal(3)
expect(g.is_closed).to_equal(true)

var g_vk = Game2D.open(G1_MANIFEST).unwrap()
expect(g_vk.run_with_profile("vulkan", 2).unwrap()).to_equal(2)
```

</details>

#### renders depth-buffered software 3D frames and runs Game3D with profile

- Open Sky Steps and render orthographic and perspective software 3D frames
   - Expected: ortho.len() equals `4800`
   - Expected: persp.len() equals `4800`
- Verify warm_restart and run_with_profile succeed
   - Expected: g3.world_state_hash() equals `h0`
   - Expected: g3.run_with_profile("software", 2).unwrap() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open Sky Steps and render orthographic and perspective software 3D frames")
var g3 = Game3D.open(G4_MANIFEST).unwrap()
val ortho = g3.render_software_frame(80, 60, true)
val persp = g3.render_software_frame(80, 60, false)
expect(ortho.len()).to_equal(4800)
expect(persp.len()).to_equal(4800)
var non_bg: i64 = 0
var i: i64 = 0
while i < ortho.len():
    if ortho[i] != 0x1b273b:
        non_bg = non_bg + 1
    i = i + 1
# oracle: software 3D frame draws platforms/player beyond background color
expect(non_bg).to_be_greater_than(0)

step("Verify warm_restart and run_with_profile succeed")
val h0 = g3.world_state_hash()
g3.step_action_frame(ActionFrame.neutral())
g3.warm_restart()
expect(g3.world_state_hash()).to_equal(h0)
expect(g3.run_with_profile("software", 2).unwrap()).to_equal(2)
```

</details>

#### launches Studio Play Here from live unsaved scene revisions without clearing dirty

- Open Coin Garden in EditorSceneDocument and apply unsaved edits
   - Expected: doc.set_label(ObjectId.literal("coin_1"), "Gold Terrace Coin") is true
   - Expected: doc.set_asset(ObjectId.literal("coin_1"), "sprite:coin_gold") is true
   - Expected: doc.add_object(AuthoringObjectState.entity("bonus_coin", "Pickup2D", "", 3.0, 2.0, 0.0)).is_ok() is true
   - Expected: doc.dirty is true
- Start live Play Here session and confirm it matches in-memory hash and preserves dirty
   - Expected: sess.active is true
   - Expected: sess.baseline_hash equals `doc.content_hash()`
   - Expected: sess.tick() equals `1`
   - Expected: doc.dirty is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open Coin Garden in EditorSceneDocument and apply unsaved edits")
var doc = EditorSceneDocument.open(G1_MANIFEST).unwrap()
expect(doc.set_label(ObjectId.literal("coin_1"), "Gold Terrace Coin")).to_equal(true)
expect(doc.set_asset(ObjectId.literal("coin_1"), "sprite:coin_gold")).to_equal(true)
expect(doc.add_object(AuthoringObjectState.entity("bonus_coin", "Pickup2D", "", 3.0, 2.0, 0.0)).is_ok()).to_equal(true)
expect(doc.dirty).to_equal(true)

step("Start live Play Here session and confirm it matches in-memory hash and preserves dirty")
var sess = doc.play_here_start_live().unwrap()
expect(sess.active).to_equal(true)
expect(sess.baseline_hash).to_equal(doc.content_hash())
sess.step(ActionFrame.neutral())
expect(sess.tick()).to_equal(1)
doc.play_here_stop(sess)
expect(doc.dirty).to_equal(true)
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
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`
- **Research:** `doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md`


</details>
