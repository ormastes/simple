# Domain Research — Simple Game Framework (`std.game`, `std.game2d`, `std.game3d`)

**Date:** 2026-12-06  
**Reference Models:** Roblox Creator Hub, Rust API Guidelines, Carbon Data-Oriented Design  
**Related Plan:** [simple_game_framework_proposal_2026-12-06.md](../../03_plan/app/game_platform/simple_game_framework_proposal_2026-12-06.md)

## 1. Authoring Ergonomics (Roblox Crosswalk)
- **Single source of truth per prefab:** `Platform2D.rect` / `Platform3D.box` / `Part3D.box` take full dimensions in metres (`Size2`/`Size3`) and generate both visual geometry and physics half-extents at one adapter boundary.
- **Persistent scene identity vs runtime handle:** Authored `ObjectId`s survive editor label renames and save/load migrations; generational `Handle<T>`s expire across despawn or respawn so stale avatar handles cannot mutate a respawned character.
- **Player vs avatar separation:** `Player` owns `ScoreTracker` and `CheckpointTracker` across `fall_below` respawns while the physical avatar entity is replaced.
- **Input Action System:** Logical `Actions` (`move`, `pressed(Jump)`, `held(Interact)`) decouple gameplay from physical keyboard, gamepad, and touch bindings, with `InputContext.Menu` consuming inputs before `Gameplay`.

## 2. Type Safety & Error Handling (Rust Precedents)
- Semantic newtypes (`WorldId`, `SceneAssetId`, `ObjectId`, `Points`, `Size2`, `Size3`, `Placement2`, `Placement3`, `Distance`, `Seconds`, `Revision`) prevent unit and ID mix-ups.
- Recoverable loading, spawning, handle, asset, and save failures return typed `Result<T, E>` values with context (`file_path`, `object_id`, `field_path`, `code`, `message`); raycast/lookup misses return `Option<T>` (`None`).
- Mutation callbacks (`on_pickup`, `on_checkpoint`, `on_goal`) operate on a transactional `CallbackTxBox` committed atomically per dispatch boundary, with a separate read-only `on_post_commit` channel for audio/HUD observers.

## 3. Carbon Data-Oriented Runtime Architecture
- Flat SoA arrays for entities, colliders, trigger volumes, overlap counts, and owned-prefab parent links keep fixed-step simulation allocation-free and deterministic.
- Rendering and HUD consume read-only per-tick snapshots; asset decode and atomic revisioned `SaveSlot` persistence run asynchronously at `FiberSchedV1` I/O boundaries (`FIBER_WORK_IO_FILE` / `FIBER_WORK_IO_WRITE`).
