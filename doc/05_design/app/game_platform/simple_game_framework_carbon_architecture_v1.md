# Design — Carbon-Aligned Simple Game Framework (2D & 3D, v1)

**Date:** 2026-12-06  
**Status:** Active  
**Branch:** `release/1.0.0` (`3799aac2636`)  
**Proposal:** [simple_game_framework_proposal_2026-12-06.md](../../../03_plan/app/game_platform/simple_game_framework_proposal_2026-12-06.md)  
**Carbon Review & Replan:** [simple_game_framework_carbon_review_replan_2026-12-06.md](../../../03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md)  
**Carbon Agent Tasks:** [simple_game_framework_carbon.md](../../../03_plan/agent_tasks/simple_game_framework_carbon.md)

---

## 1. Context

The Simple game framework must deliver two immediate first-party starter projects after installation — **Coin Garden (2D)** and **Sky Steps (3D)** — combining Roblox-style author ergonomics (one-call prefabs driving both geometry and collision, player/checkpoint separation, logical input actions), Rust-style semantic safety (newtype units/IDs, `Result`/`Option`, world-scoped lifetimes), and **Carbon Data-Oriented Design (DOD)** execution.

This design builds directly on Simple's existing pure-Simple codecs, `SoundEngine`, `PhysicsWorld3D` SoA buffers, `Engine2D` generation arenas, `FiberSchedV1`, and `carbon_lib_packs.sdn` boundaries rather than creating parallel subsystems.

---

## 2. Component Architecture

### 2.1 Pure Contract Layer & Semantic Handles (`src/lib/common/game/`)
- **Pack:** `simple_common` (zero I/O, zero SFFI, zero `nogc_*`/`gc_*` imports). Reuses existing `std.common.engine.{ids,units,math2d,math3d,rect,color}` instead of duplicating primitive math.
- **Core types:**
  - `WorldId`, `SceneAssetId`, `ObjectId` (persistent scene-local authored key; qualified by `SceneAssetId` at load), `Points`, `Size2` / `Size3` (finite positive validation on construction; `Size3.metres(w, h, d) -> Result<Size3, SpawnError>`).
  - Generational typed `Handle<T>` (`world_id: WorldId`, `slot: i64`, `generation: i64`, `kind_tag: i32`) checked on every scene dereference.
  - Typed recoverable errors (`GameError`, `SpawnError`, `SceneError`, `HandleError`, `AssetError`, `SaveError`) carrying file path, `ObjectId`, field path, expected type, and provider name for CLI/editor/LSP parity.
  - Versioned SDN v1 schemas (`schema_version: 1`) for `data/game.sdn`, `data/course.sdn`, `data/assets.sdn`, and `SaveSlot` snapshots.

### 2.2 Carbon SoA Scene, Typed Prefab Compiler & Owned Teardown
- **Single geometry/physics adapter:** Typed `PrefabRecipe` (`Platform2D.rect`, `Platform3D.box`, `Part3D.box`, `Part3D.sphere`, `Trigger2D`, `Trigger3D`, `Spawn2D/3D`, `Pickup2D/3D`, `Checkpoint2D/3D`, `Goal2D/3D`) validates full positive dimensions once and emits both visual mesh/sprite records and collider half-extents (`size / 2.0`) through one adapter boundary.
- **Two-pass staged loader:**
  1. **Pass 1 (Identities & Staging):** Parse SDN into a staging `SceneWorld`, check `schema_version`, dimensionality, duplicate `ObjectId`, and finite positive sizes; allocate dense SoA slots for nodes, transforms, visuals, bodies, and triggers.
  2. **Pass 2 (Cross-References & Preload):** Resolve `requires_checkpoint`, `Spawn2D/3D`, `Assets`, and callback bindings. On any failure, roll back and release all staged slots/resources before world publication.
- **Dense SoA runtime tables & owned teardown:**
  - Keep existing generational `NodeStore` / `NodeStore3D` (`slot` + `generation`).
  - Maintain a separate flat `owned_parent_slot` / `owned_next_sibling` array for prefab teardown because `NodeStore3D.destroy_node` reparents transform children. Unloading a prefab removes owned components, physics bodies, trigger states, queued callbacks, subscriptions, and child instances in dependency order.

### 2.3 World-Owned Fixed-Step Loop, Input Action Frames & Transactional Contact Dispatch
- **Per-world `LoopDriver`:**
  - Windowed mode opens the window on the owning thread, polls OS events once per presentation frame, updates `InputSnapshot` + `InputContext` (`Gameplay`, `Menu`), advances the fixed-step simulation (`fixed_step_hz`, capped catch-up work with lag counter), presents an interpolated snapshot, and cleans up handles on close.
  - Headless (`GameTest`) and replay modes advance exact tick budgets without wall-clock-dependent tick dropping.
  - Press edges (`pressed(Jump)`) are consumed once even when multiple fixed ticks run inside one rendered frame.
- **Contact identity & transactional dispatch:**
  - Maintain dense flat overlap counters per `(player_slot, trigger_slot)` indexed by dense integer IDs (zero per-tick hash maps).
  - Emit `Entered` on `0 -> 1` and `Exited` on `1 -> 0` (initial spawn overlap emits `Entered` on tick 1; atomic teleport applies old exits and new enters at the next tick boundary; body indices from backend events are translated before slot recycling).
  - Sort simultaneous events deterministically by `(tick, authored_trigger_id, player_id)`. Dispatch `Pickup` and `Checkpoint` updates before `Goal` evaluation in the same tick, and re-evaluate occupied `Goal` volumes whenever player progress changes so goals cannot permanently wedge.
  - **Callback commit:** Duplicate `on_pickup`/`on_checkpoint`/`on_goal` registration records a setup error surfaced by `app.run()` before tick 1. Callbacks receive a short-lived transaction view (`pickup.claim(player)`, `player.score.add(...)`, `player.checkpoints.activate(...)`, `player.finish(...)`). Structural edits (`scene.spawn`/`despawn`) return reserved handles invalidated on rollback and publish at commit. Audio/HUD observers attach to a separate read-only post-commit channel. Any post-await access to an expired callback token fails closed with a diagnostic.

### 2.4 Authoritative 3D Physics (`engine/physics/world3d.spl`), Character Motor & `CameraRig3D`
- **Single authoritative world:** Use `src/lib/nogc_sync_mut/engine/physics/world3d.spl` (retaining `SolverBodyStore3D`, `ContactConstraint3DSoA`, `ContactPairTracker3D`, `ConstraintBatch` AoSoA, and buffered `ContactEvent3D`). Do not run `engine/physics/simple/world3d.spl` in parallel as a second simulation world.
- **Required solver & query additions:**
  - Capsule–box (including rotated OBBs/ramps), capsule–plane, and depenetration when spawning inside geometry.
  - Moving kinematic platform carry (apply support transform delta before player motion).
  - Filtered `world.raycast(Ray3, Filter) -> Hit3?` and `sweep_capsule(Capsule, Motion3, Filter)` with start-overlap recovery, edge-grazing tolerance, and nearest-hit selection.
- **Character & Camera:**
  - `Character3D.third_person()` drives swept capsule ground/slope/step/ceiling/jump rules while keeping `Player` progress independent of replaceable avatar instances across falls (`fall_below`).
  - `CameraRig3D` sweeps from look-at target toward desired orbit eye, excluding the player avatar and sensor triggers, snapping inward immediately on obstruction and recovering smoothly outward.

### 2.5 Real Media, Rendering Snapshots & `FiberSchedV1` Boundary I/O
- **Media wiring:** Route `game2d` `Image`, `AssetTable`, `Sound`, and `audio.play` onto `src/lib/common/image/image_decode.spl` (PNG/JPEG/PPM/WebP), `src/lib/common/audio/wav_decode.spl`, and `src/lib/nogc_sync_mut/engine/audio/sound_engine.spl` (48 kHz stereo PCM buffer + miniaudio/SDL2 `audio_sffi.spl`). Remove `GAME-RENDER-001` divide-by-zero panic; fail startup visibly on missing required assets while allowing optional cues to log/fallback without rolling back score.
- **Render snapshots:** Fixed-step simulation emits a read-only scene snapshot (poses, sprites/meshes, materials, lights, camera, HUD bindings) consumed by `gc_async_mut/gpu/engine2d` (`DrawIrPackedGenerationStoreV3`) and `ForwardRenderer3D`. Keep the CPU image path as the deterministic pixel oracle.
- **Async boundaries (`FiberSchedV1`):** Async asset preload/decode (`IO_FILE` / `CPU_PARSE`) and atomic revisioned `SaveSlot.commit` (`temp -> fsync/replace` on `IO_WRITE`, monotonic revision check preventing stale completion overwrite) execute on `FiberSchedV1` lanes outside the synchronous fixed-step simulation loop.

### 2.6 Carbon Library Pack Boundaries & Reverse-Forward Cutover
- Maintain `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`, 16 packs, 0 cycles):
  - `simple_common` owns `src/lib/common/game/*` and `src/lib/common/engine/*`.
  - `simple_nogc_async_mut` becomes the authoritative runtime owner for `game`, `game2d`, `game3d`, and `engine` via leaf-by-leaf migration of the **111 reverse forwards** (`30/33` in `nogc_async_mut/game2d`, `81/191` in `nogc_async_mut/engine`), converting `nogc_sync_mut` files into compatibility forwards after unit/system tests pass.
  - Keep `editor`, `game_net`, model importers, and GPU backends behind distinct link boundaries so a minimal 2D binary ships without them and compiler `main.spl` closure counts do not grow.

### 2.7 Installed CLI, Editor Play Here & Desktop Export (`src/app/game/` + `editor/`)
- **CLI (`src/app/game/`):** Use env/fs/process facades only (`direct-env-runtime-guard.shs` PASS). Resolve runtime relative to the executable, bundle `platformer-2d` (Coin Garden) and `obstacle-course-3d` (Sky Steps), parse `simple.toml`, discover `test/*_spec.spl`, and propagate exit status.
- **Editor (`editor/`):** `Gizmo3D` drags preview transforms without mutating authored state until release, then emit one undoable property edit keyed by persistent `ObjectId`. Play Here instantiates an isolated world through the same SDN loader and content hash.
- **Export (`game export --target desktop`):** Resolve transitive scene/prefab/script/asset closure, attach only referenced providers, emit a content-hash manifest, and qualify first on Linux x86-64 CPU renderer + windowed presentation.

---

## 3. Failure Handling

| Failure Scenario | Fail-Closed Response |
|---|---|
| Missing/wrong-kind SDN reference (e.g., `goal.requires_checkpoint` deleted) | Stage rollback before world publication; emit structured `SceneError` with file, `ObjectId`, and field path across CLI, editor, and LSP. |
| Non-positive or non-finite `Size2` / `Size3` | Rejected at constructor / SDN validation with `SpawnError`; no collider or mesh half-extents computed. |
| Duplicate `on_pickup` / `on_checkpoint` / `on_goal` handler | Recorded on app; `app.run()` fails before tick 1 with structured `GameError`. |
| Stale/cross-world `Handle<T>` or post-await callback token | World ID, slot generation, and kind tag check fails with `HandleError`; recycled slot never receives old event. |
| Missing/corrupt required starter asset | Startup fails visibly with `AssetError` (path, expected type, provider); optional cosmetic audio failure preserves collected score/pickup. |
| Missing 3D backend query or GLB capability | Fails before spawning character with explicit capability error naming the backend and missing operation. |
| Interrupted or stale-revision `SaveSlot` write | Temp-write + atomic replace keeps prior valid slot intact; older revision cannot overwrite newer committed state; corrupt/unsupported schema returns `SaveError`. |
| Reverse pack edge or `main.spl` closure growth | Blocked by `scripts/build/build-carbon-libs.shs --check-versions` and slim-core closure checks before merge. |
