# Starter Closure Purity, Author Line Budget & Dimension Segregation

> This specification enforces NFR-GAME-003 and NFR-GAME-004: minimal starter games

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Starter Closure Purity, Author Line Budget & Dimension Segregation

This specification enforces NFR-GAME-003 and NFR-GAME-004: minimal starter games

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-CLOSURE-012 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/nfr/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/profile_closure_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification enforces NFR-GAME-003 and NFR-GAME-004: minimal starter games
must stay compact (`<= 35` lines), never pull `editor` or `game_net` modules
into their runtime import closure, and fail cleanly when mixing 2D/3D prefabs.

## Scope, Assumptions and Preconditions
- **Scope:** Coin Garden & Sky Steps `src/main.spl`, `src/lib/common/game/*`, `src/lib/nogc_async_mut/game2d/host/*`, `src/lib/nogc_async_mut/game3d/*`, `src/lib/nogc_async_mut/game_net/*`, and `parse_scene_sdn`.
- **Preconditions:** Canonical source files present in workspace.

## Overview
1. Scan imports of `std.game`, `std.game2d`, `std.game3d`, and both example `main.spl` files to verify zero references to `editor` or `game_net`.
2. Verify canonical `nogc_async_mut` modules (`game2d/__init__.spl`, `game2d/host/game2d_host.spl`, `game_net/session_host.spl`) contain zero `nogc_sync_mut` references.
3. Verify both starter `main.spl` entrypoints stay compact (`<= 35` lines).
4. Verify Pass-1 scene validation rejects mixing a `Platform3D` prefab into a 2D game manifest with `GAME-SCENE-008` naming the offending `object_id` and `prefab`.

## Syntax
```simple
use std.game.{parse_scene_sdn}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/profile_closure_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Any `use std.*editor` or `use std.*game_net` line inside runtime game packages fails the minimal-closure gate.
- Cross-dimension prefabs trigger `[GAME-SCENE-008]` naming both `object_id` and `"prefab"`.
- Retained evidence: starter line counts and zero banned imports across runtime modules.

## Compatibility and limitations
Checks static source import lines directly across the live `src/lib` and `examples` files.

## Scenarios

### Minimal Starter Profile Closure and Dimension Segregation

#### excludes editor and game_net imports from Coin Garden, Sky Steps, std.game2d, and std.game3d

- Inspect use declarations of starter projects and core game runtime modules
   - Expected: offenders.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-012
# @req NFR-GAME-003
step("Inspect use declarations of starter projects and core game runtime modules")
val runtime_files = [
    "examples/11_advanced/game2d/coin_garden/src/main.spl",
    "examples/11_advanced/game3d/sky_steps/src/main.spl",
    "src/lib/common/game/__init__.spl",
    "src/lib/nogc_async_mut/game2d/__init__.spl",
    "src/lib/nogc_async_mut/game2d/host/prefabs2d.spl",
    "src/lib/nogc_async_mut/game2d/host/scene2d.spl",
    "src/lib/nogc_async_mut/game2d/host/save_io.spl",
    "src/lib/nogc_async_mut/game2d/host/game2d_host.spl",
    "src/lib/nogc_async_mut/game3d/__init__.spl",
    "src/lib/nogc_async_mut/game3d/prefabs3d.spl",
    "src/lib/nogc_async_mut/game3d/scene3d.spl",
    "src/lib/nogc_async_mut/game3d/character_camera3d.spl",
    "src/lib/nogc_async_mut/game3d/game3d_host.spl"
]
var offenders: [text] = []
var i: i64 = 0
while i < runtime_files.len():
    val p = runtime_files[i]
    val src = file_read_text(p) ?? ""
    val has_editor = src.contains("nogc_sync_mut.editor") or src.contains("nogc_async_mut.editor") or src.contains("std.editor")
    val has_net = src.contains("nogc_sync_mut.game_net") or src.contains("nogc_async_mut.game_net") or src.contains("std.game_net")
    if has_editor or has_net:
        offenders.push(p)
    i = i + 1
# oracle: zero runtime files pull editor or game_net into starter closure
expect(offenders.len()).to_equal(0)
```

</details>

#### keeps canonical nogc_async_mut game2d and game_net modules free of nogc_sync_mut references

- Verify canonical nogc_async_mut game2d and game_net files contain no nogc_sync_mut
   - Expected: sync_offenders.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-012
# @req NFR-GAME-003
step("Verify canonical nogc_async_mut game2d and game_net files contain no nogc_sync_mut")
val canonical_files = [
    "src/lib/nogc_async_mut/game2d/__init__.spl",
    "src/lib/nogc_async_mut/game2d/host/game2d_host.spl",
    "src/lib/nogc_async_mut/game_net/session_host.spl"
]
var sync_offenders: [text] = []
var i: i64 = 0
while i < canonical_files.len():
    val p = canonical_files[i]
    val src = file_read_text(p) ?? ""
    if src == "" or src.contains("nogc_sync_mut"):
        sync_offenders.push(p)
    i = i + 1
# oracle: canonical nogc_async_mut modules exist and do not reference nogc_sync_mut
expect(sync_offenders.len()).to_equal(0)
```

</details>

#### keeps Coin Garden and Sky Steps author main.spl files compact and rejects mixed 2D/3D prefabs

- Verify Coin Garden and Sky Steps src/main.spl stay <= 35 lines
   - Expected: _count_lines_in_text(cg_src) <= 35 is true
   - Expected: _count_lines_in_text(ss_src) <= 35 is true
- Verify Pass-1 validator rejects Platform3D inside a 2D course
   - Expected: res.is_err() is true
   - Expected: err.code equals `GAME-SCENE-008`
   - Expected: err.object_id equals `bad_box`
   - Expected: err.field_path equals `prefab`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-012
# @req NFR-GAME-004
step("Verify Coin Garden and Sky Steps src/main.spl stay <= 35 lines")
val cg_src = file_read_text("examples/11_advanced/game2d/coin_garden/src/main.spl") ?? ""
val ss_src = file_read_text("examples/11_advanced/game3d/sky_steps/src/main.spl") ?? ""
# oracle: author entry scripts stay under 35 lines each
expect(_count_lines_in_text(cg_src) <= 35).to_equal(true)
expect(_count_lines_in_text(ss_src) <= 35).to_equal(true)

step("Verify Pass-1 validator rejects Platform3D inside a 2D course")
val bad_scene = "scene:\n  schema_version: 1\n  objects:\n    start: {{ prefab: \"Spawn2D\", position: [0.0, 0.1] }}\n    bad_box: {{ prefab: \"Platform3D\", position: [1.0, 0.0], size: [2.0, 1.0] }}\n"
val res = parse_scene_sdn("bad_mixed.sdn", bad_scene, 2)
# oracle: mixed 2D/3D prefab triggers GAME-SCENE-008 naming bad_box and prefab
expect(res.is_err()).to_equal(true)
val err = res.unwrap_err()
expect(err.code).to_equal("GAME-SCENE-008")
expect(err.object_id).to_equal("bad_box")
expect(err.field_path).to_equal("prefab")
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

- **Requirements:** `doc/02_requirements/nfr/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
