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

1. **(Fixed 2026-12-10, see "Studio IDE profile" below.)** No Studio IDE
   profile: `src/app/editor/profile_plan.spl` knew only `caret` and `editor`.
2. **Edit surface is move-only.** `EditorSceneDocument`
   (`scene_authoring.spl`) offers gizmo move + undo; no add/remove object,
   prefab/sprite/asset assignment or label edit. Unblock: `add_object` /
   `remove_object` / `set_asset` with undo entries, then extend the spec.
3. **Play-Here is 2D-only.** `play_here_start`
   (`scene_authoring.spl`) always opens `std.game2d.GameTest` with
   `with_coin_garden_rules()`, even for a 3D manifest, although
   `GameTest3D` exists (`src/lib/nogc_async_mut/game3d/game3d_host.spl`). Unblock: dispatch on `manifest.dimension`.
4. **Play-Here plays the saved file, not unsaved edits.** It reopens
   `manifest_path` from disk. Unblock: start the session from
   `to_scene_desc()`.
5. **(Fixed in review, see below.)** Export copied only top-level `asset/*`. Declared assets in
   subdirectories or outside `asset/` pass the new existence gate but are not
   copied into the bundle; `fonts` are not checked by `load_assets`
   (`src/lib/nogc_async_mut/game2d/asset/table.spl`). Unblock: copy and
   hash every path the asset table declares.
6. **Only one 2D and one 3D starter beyond hello-2d.** The two installed
   projects are `platformer-2d` (Coin Garden) and `obstacle-course-3d`
   (Sky Steps) from `src/app/game/templates.spl`.

## Review fixes (PR #15713)

- Export recurses `asset/**` preserving relative paths (a subdirectory used to
  abort export), also copies declared assets outside `asset/`, checks `fonts`,
  and rejects absolute / `..` / drive asset paths with `GAME-EXPORT-005`.
- Export builds into the sibling `<parent>/.<base>.export-staging` (trailing `/` normalized) and swaps old -> `.<base>.export-old`, staging -> `<out>`, then drops the backup; a failed rename restores the old bundle (`GAME-EXPORT-008`). Earlier draft note: renamed over `<out>` only when
  complete; any failure removes the staging dir, so no partial bundle remains.
  A non-empty `<out>` is replaced only if it holds nothing but files its own manifest lists (`GAME-EXPORT-006`). Symlinks and special files under `asset/` are refused, never followed (`GAME-EXPORT-007`).
- `scene_to_sdn` emits `rotation_deg` whenever its text is not `0.0`, so a
  `-0.0` rotation (hashed as "-0.0") no longer makes every save fail.

## Save semantics (documented limitation)

`EditorSceneDocument.save()` regenerates the whole scene file from the
document: SDN comments, key order inside an object, and unknown keys are
dropped. Only fields modelled by `SceneObjectDescV1` survive. Unblock for
lossless save: a span-preserving SDN rewrite that patches only changed values.

## Studio IDE profile (gap 1, fixed 2026-12-10)

- `studio` profile row in `src/app/editor/profile_plan.spl`
  (`profile_names`, `profile_activation_plan`): steps `language:simple` +
  `event:onProfile:studio`, never the `event:*` wildcard.
- Builtin extension `game.studio`
  (`src/lib/editor/extensions/builtin/game_studio_ext.spl`, registered in
  `builtin/index.spl`) contributes exactly `game.scene.open`,
  `game.scene.save`, `game.play_here`, `game.export`, each naming an existing
  owner (`EditorSceneDocument.open/save/play_here_start`,
  `app.game.export.cmd_export`). No dispatch handler is attached yet (the
  owners need an open document/project the host does not hold); the commands
  are therefore `activatable`, not `bound`.
- Persistence: `profile_persist` / `profile_restore` store `ide.profile` in
  the existing `WorkspaceConfig` (`<root>/.simple-editor/workspace.sdn`,
  `file_atomic_write`). Before this change no profile was persisted at all,
  and `std.editor.core.workspace` exported nothing, so its load/save were
  unreachable (red: "private fn `workspace_load` ... is not visible"); it now
  exports its API. An unknown profile name is refused before any write.
- Specs: `test/01_unit/app/ide/studio_profile_spec.spl` (6/6 on the seed).
  Reproducing: "persists the chosen profile and restores it on the next
  start". Generalization: "editor and caret profiles never expose the studio
  commands" (sabotage: adding `onProfile:caret` to the manifest turns it red).
- Still open: gaps 2-6 above (Play-Here 3D dispatch = gap 3); the palette
  (`editor_all_commands`) lists no extension-contributed commands for any
  profile, caret included; command handlers for the four studio ids.
