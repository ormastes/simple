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
2. **Edit surface: FIXED (2026-12-10 add/remove; 2026-12-20 `set_asset` / `set_label`).**
   `EditorSceneDocument` now has `add_object` / `remove_object` / `redo` /
   `allocate_object_id`, recorded on one `std.common.command.history.CommandHistory`
   together with gizmo moves (labels `scene.move` / `scene.entity`; payloads in
   per-kind LIFO stacks). Ids must be bare SDN keys and unique
   (`GAME-EDIT-006` / `GAME-EDIT-003`); a missing parent or checkpoint target is
   `GAME-EDIT-005`; an unknown id on remove is `GAME-EDIT-007`. Remove takes the
   whole `parent` subtree and is **refused** (`GAME-EDIT-004`, scene untouched)
   while an entity outside the subtree references a removed id through
   `requires_checkpoint` — references are never rewritten. Undo re-inserts the
   subtree at its recorded indices. Reproducing spec:
   `test/01_unit/lib/editor/studio_scene_entity_edit_spec.spl` (0/5 -> 5/5);
   generalization: internal-reference removal, interleaved move/add replay,
   save -> reload equality. **2026-12-20 update (PR #18704, `0a6dc034ed3`):**
   `set_asset` and `set_label` with `CommandHistory` undo/redo are implemented in
   `src/lib/nogc_sync_mut/editor/scene_authoring.spl` and verified by
   `test/03_system/app/game/feature/sdk_hardening_a01_a24_spec.spl`.
   Review fixes (PR #15816): add/remove return `GAME-EDIT-008` and undo/redo
   return false while a gizmo drag is active (the drag tracks its object by
   index); `allocate_object_id` issues 1 + the largest suffix ever seen in the
   session, so a removed id is not re-issued (ids removed in an earlier session
   are unknown — limit); payload stacks are trimmed with the 100-label
   `CommandHistory` window.
3. **Play-Here is 2D-only — PARTLY FIXED 2026-12-10.** `play_here_start`
   (`scene_authoring.spl:259`) always opens `std.game2d.GameTest`; on a 3D
   manifest it returned `GAME-DIM-001 Game2D requires dimension 2, got 3`
   (reproduced on the seed). New entry
   `play_here_start_at` / `play_here_start_at_point` in
   `src/lib/nogc_sync_mut/editor/play_here_dispatch.spl` branches on
   `manifest.dimension`: 2D delegates unchanged to `play_here_start()`;
   3D opens the existing headless `GameTest3D` (Sky Steps rules) and places
   the motor and a fresh `CameraRig3D` at the chosen entity or point; other
   dimensions -> `GAME-PLAYHERE-001`, unknown entity -> `-002`, non-finite
   point -> `-003`. Specs: `test/01_unit/lib/editor/play_here_3d_spec.spl`
   (5/5: start transform, deterministic 30-tick free fall
   `y_N = y0 + g dt^2 N(N+1)/2`, generalization to another entity / point /
   move input / 45 ticks, 2D parity, named refusals). Still open:
   (a) 2D Play-Here cannot start at an entity (`GAME-PLAYHERE-004`); unblock:
   a `GameTest` reset-at API in `game2d_host.spl`. (b) The editor UI does not
   call the new entry yet; `scene_authoring.spl` is under PR #15816, so the
   entry lives in a sibling module and is not re-exported from
   `editor/__init__.spl`. Unblock: route `play_here_start` through
   `play_here_start_at(doc, "")` once #15816 lands.
4. **(FIXED 2026-12-20, PR #18704 `0a6dc034ed3`) Play-Here plays unsaved edits from `to_scene_desc()`.**
   Implemented `EditorSceneDocument.play_here_start_live` in
   `src/lib/nogc_sync_mut/editor/scene_authoring.spl` backed by
   `GameTest.open_from_scene_desc` and `GameTest3D.open_from_scene_desc`,
   preserving unsaved edits and `dirty` state; verified by
   `test/03_system/app/game/feature/sdk_hardening_a01_a24_spec.spl`.
5. **(Fixed in review, see below.)** Export copied only top-level `asset/*`. Declared assets in
   subdirectories or outside `asset/` pass the new existence gate but are not
   copied into the bundle; `fonts` are not checked by `load_assets`
   (`src/lib/nogc_async_mut/game2d/asset/table.spl`). Unblock: copy and
   hash every path the asset table declares.
6. **(FIXED 2026-12-20, PR #18709 `b619c63ae74` & PR #18712 `ae2620049ea`) Full G1–G8 game suite and benchmark exercises.**
   Beyond `platformer-2d` (Coin Garden) and `obstacle-course-3d` (Sky Steps),
   added standalone G2–G8 example projects and G1/G4 category benchmark exercises
   (8 games, 10 manifests/scenes) verified by
   `test/03_system/app/game/feature/game_sdk_release_matrix_spec.spl`.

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
