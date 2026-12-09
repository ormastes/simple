# Studio starter closure gaps (WP-20) — 2026-12-09

Spec: `test/01_unit/lib/editor/studio_game_closure_spec.spl` (6/6 green on the seed).

## Fixed in this change (red -> green)

| # | Defect | Where | Reproducing spec | Generalization spec |
|---|--------|-------|------------------|---------------------|
| 1 | `EditorSceneDocument` had no save: every editor edit was lost on reload (`method save not found`). | `src/lib/nogc_sync_mut/editor/scene_authoring.spl` (`save`, `to_scene_desc`); serializer `scene_to_sdn` in `src/lib/common/game/schema_sdn.spl` | "saves an edited 2D/3D scene and reloads it with the identical content hash" | "round-trips every optional scene field and refuses an id it cannot write" |
| 2 | `simple game export` shipped a bundle (exit 0) when `data/assets.sdn` declared an asset whose file was missing; a failed asset copy was also ignored. | `src/app/game/export.spl` (`load_assets` gate, `file_copy` check) | "exports a bundle listing every declared asset and refuses a missing one" | same scenario, second step (all assets present => manifest row per asset) |

Save is fail-closed: the text is re-parsed and must reproduce `content_hash()`
before `file_atomic_write` runs; an id that is not a bare SDN key returns
`GAME-SCENE-011` instead of writing.

## Still open (not fixed here)

1. **No Studio IDE profile.** `src/app/editor/profile_plan.spl:19-22` knows only
   `caret` and `editor`; nothing activates scene authoring / play / export as a
   game-studio workspace. Unblock: a `studio` profile row whose steps reuse
   `EditorSceneDocument` and `app.game.*` (no second implementation).
2. **Edit surface is move-only.** `EditorSceneDocument`
   (`scene_authoring.spl`) offers gizmo move + undo; no add/remove object,
   prefab/sprite/asset assignment or label edit. Unblock: `add_object` /
   `remove_object` / `set_asset` with undo entries, then extend the spec.
3. **Play-Here and headless play are 2D-only.** `play_here_start`
   (`scene_authoring.spl`) always opens `std.game2d.GameTest` with
   `with_coin_garden_rules()`, even for a 3D manifest; there is no 3D headless
   `GameTest`. Unblock: a dimension-dispatched test host in `game3d`.
4. **Play-Here plays the saved file, not unsaved edits.** It reopens
   `manifest_path` from disk. Unblock: start the session from
   `to_scene_desc()`.
5. **Export copies only top-level `asset/*`.** Declared assets in
   subdirectories or outside `asset/` pass the new existence gate but are not
   copied into the bundle; `fonts` are not checked by `load_assets`
   (`src/lib/nogc_async_mut/game2d/asset/table.spl`). Unblock: copy and
   hash every path the asset table declares.
6. **Only one 2D and one 3D starter beyond hello-2d.** The two installed
   projects are `platformer-2d` (Coin Garden) and `obstacle-course-3d`
   (Sky Steps) from `src/app/game/templates.spl`.
