<!-- codex-design -->
# Agent Tasks: Simple Game Framework (2D & 3D, Parallel Carbon Lanes)

**Date:** 2026-12-06  
**Status:** Active (Wave 0 Plan)  
**Base Branch:** `release/1.0.0` (`3799aac2636`)  
**Merge Owner:** Coordinator (`release/1.0.0`)  
**Final Reviewer:** High-capability review model (`P0=0, P1=0` required before merge)  
**Source Proposal:** [simple_game_framework_proposal_2026-12-06.md](../app/game_platform/simple_game_framework_proposal_2026-12-06.md)  
**Carbon Replan:** [simple_game_framework_carbon_review_replan_2026-12-06.md](../app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md)  
**Architecture Design:** [simple_game_framework_carbon_architecture_v1.md](../../05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md)

---

## 1. Coordination, Sidecars & Stop Guard

- **Stop Guard:** Max **6** verify/fix cycles total across the feature, max **3** per lane. Verify each acceptance criterion at most once after the final edit; do not re-run already-green specs.
- **Lower-Model Sidecar Policy:**
  - `N/A` for core contract, CLI facade, 2D continuous loop, 3D capsule solver, pack DAG cutover, and desktop export security/closure lanes (`GAME-W0`, `GAME-L0`, `GAME-L1`, `GAME-L3`, `GAME-L5`).
  - Optional lower-model sidecar drafting is permitted ONLY for bounded starter SDN fixture variations, generated-manual polish (`doc/06_spec/03_system/app/game/feature/*_spec.md`), or repetitive unit-test scaffolding inside `GAME-L2` / `GAME-L4` / `GAME-L6`, and every sidecar output must pass high-capability review before acceptance.
- **Repo Hygiene Invariants:**
  - Zero `.spl` files under `doc/06_spec/` (`find doc/06_spec -name '*_spec.spl' | wc -l` == `0`).
  - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` PASS.
  - `scripts/build/build-carbon-libs.shs --check-versions` PASS (zero pack cycles).
  - Zero slim-core closure regression on compiler `main.spl` / `bootstrap_main.spl`.

---

## 2. Wave 0 Frozen Shared Interfaces & SSpec Helpers (`GAME-W0` Freeze)

Before implementation lanes start, `GAME-W0` freezes the public contract surface in `src/lib/common/game/`:

1. **Identity, Units & Errors (`src/lib/common/game/`):**
   - `WorldId`, `SceneAssetId`, `ObjectId` (`ObjectId.literal(...)`), `Points`, `Size2`, `Size3` (`Size3.metres(w, h, d)`), `Placement2`, `Placement3` (`Placement3.at_metres(x, y, z).named(...)`), `Handle<T>` (`world_id`, `slot`, `generation`, `kind_tag`).
   - `GameError`, `SpawnError`, `SceneError`, `HandleError`, `AssetError`, `SaveError`, `AudioError`, `RenderError`.
   - `InputContext` (`Gameplay`, `Menu`), `Actions` (`move() -> Axis2`, `pressed(Action) -> bool`, `held(Action) -> bool`).
   - `SaveSlot.load() -> Result<LoadOutcome, SaveError>`, `SaveSlot.commit(snapshot) -> Result<(), SaveError>`.
2. **Public Host & Author Callbacks (`std.game`, `std.game2d`, `std.game3d`):**
   - `Game2D.open(path) -> Result<Game2D, GameError>`, `Game3D.open(path) -> Result<Game3D, GameError>`, `app.run() -> Result<(), GameError>`.
   - `app.on_pickup(fn(Player, Pickup))`, `app.on_checkpoint(fn(Player, Checkpoint))`, `app.on_goal(fn(Player, Goal))`.
   - `pickup.claim(player) -> bool`, `player.score.add(points)`, `player.score.value() -> Points`, `player.checkpoints.activate(mark) -> bool`, `player.finish(goal)`.
   - `scene.spawn(prefab, placement) -> Result<Handle<T>, SpawnError>`, `scene.require(id) -> Result<Handle<T>, SceneError>`, `scene.despawn(handle) -> Result<(), HandleError>`.
   - `GameTest.open(project)`, `step(action_frame)`, `advance(ticks)`, `snapshot()`, `capture()`.
3. **SSpec Frozen `step("...")` Helper Names & Fail-Fast Placeholders:**
   - `"Open project and validate staged SDN scene load"`
   - `"Step fixed simulation with tick-indexed input actions"`
   - `"Claim pickup once and preserve player score across respawn"`
   - `"Gate goal completion behind score or required checkpoint"`
   - `"Verify visual mesh and collider extents parity after resize"`
   - `"Verify atomic revisioned save slot recovery and stale-handle rejection"`
   - All temporary unimplemented SSpec stubs during Wave 0 must fail fast (`assert(false)` or `fail(...)`), never `pass_todo` or `expect(true).to_equal(true)`.

---

## 3. Carbon Lanes & Disjoint File Ownership

| Lane ID | Milestone | Exclusive Owned Files / Directories | Lower-Model Sidecars | Exit Gate |
|---|---|---|---|---|
| `GAME-W0` | Docs & Pure Contract | `doc/03_plan/app/game_platform/*`, `doc/05_design/app/game_platform/*`, `doc/03_plan/agent_tasks/simple_game_framework_carbon.md`, `src/lib/common/game/*`, `test/01_unit/lib/common/game/*` | `N/A` | Pure contract specs PASS; zero I/O/SFFI/`nogc_*`/`gc_*` imports |
| `GAME-L0` | G0 · SDK CLI & Templates | `src/app/game/{main,new,run,test,inspect}.spl`, packaged templates (`platformer-2d`, `obstacle-course-3d`), `test/03_system/app/game/feature/installed_cli_spec.spl` | `N/A` | Empty-dir & space-path CLI SSpec PASS; `direct-env-runtime-guard.shs` PASS |
| `GAME-L1` | G1 · 2D Loop, Input & Real Media | `src/lib/nogc_sync_mut/game2d/{__init__,app/run,loop/driver,input/*,render/{image,font,canvas},audio/*}.spl`, `test/03_system/app/game/feature/{asset_canvas,input_devices}_spec.spl` | `N/A` | Windowed loop + 120-tick rate-invariant replay + 2x3 image & 48 kHz PCM SSpec PASS |
| `GAME-L2` | G2 · SoA Scene, Prefabs & Coin Garden 2D | `src/lib/nogc_sync_mut/engine/scene/{prefab,node}.spl`, `src/lib/nogc_async_mut/game/*`, `examples/11_advanced/game2d/coin_garden/*` (or SDK template fixture), `test/03_system/app/game/feature/{prefab_lifetime,coin_garden,save_migration}_spec.spl` | Optional bounded fixture/manual draft (high-cap review required) | Coin Garden 2D full playthrough, double-collider single claim, checkpoint respawn, SaveSlot SSpec PASS |
| `GAME-L3` | G3 · 3D Physics, Motor, Camera & Sky Steps 3D | `src/lib/nogc_sync_mut/engine/physics/{world3d,collision3d,query3d}.spl`, `src/lib/nogc_sync_mut/engine/core/{engine3d,game_loop3d}.spl`, `src/lib/nogc_async_mut/game3d/*`, `test/03_system/app/game/feature/sky_steps_spec.spl` | `N/A` | Capsule–box/ramp, moving platform, `raycast`/`sweep_capsule`, `CameraRig3D` obstruction & Sky Steps SSpec PASS |
| `GAME-L4` | G4 · Editor Play Here, Undo & GLB | `src/lib/nogc_sync_mut/editor/{engine_bridge,viewport3d,gizmo3d,panels}/*`, `src/lib/nogc_sync_mut/engine/resource/*`, `test/03_system/app/game/feature/sim_editor_parity_spec.spl` | Optional bounded manual draft (high-cap review required) | Gizmo single-undo edit, Play Here content-hash parity & static/rigged GLB subset SSpec PASS |
| `GAME-L5` | G5 · Desktop Export & Pack Cutover | `src/app/game/export.spl`, `src/lib/nogc_async_mut/{game2d,engine}/*` reverse-forward migration + `nogc_sync_mut` compatibility forwards, `config/build/carbon_lib_packs.sdn`, `test/03_system/app/game/feature/profile_closure_spec.spl` | `N/A` | Clean-host Linux x86-64 desktop export launches & finishes; `build-carbon-libs.shs --check-versions` PASS; 0 closure growth |
| `GAME-L6` | G6 · Net Session & Perf Baselines | `src/lib/nogc_sync_mut/game_net/*` (cutover to `nogc_async_mut`), `test/03_system/app/game/feature/performance_baseline_spec.spl`, loopback two-client SSpec | Optional repetitive scenario scaffold (high-cap review required) | Two-client latency claim awards 1 winner; published p50/p95/p99 sim/render, alloc/tick & peak RSS baseline |

---

## 4. SSPEC Acceptance Suite & Manual Mapping

All 12 acceptance suites from the proposal + starter qualification map to executable specs under `test/03_system/app/game/feature/` and generated/manual documentation under `doc/06_spec/03_system/app/game/feature/` (Markdown + evidence only):

| Proposal Acceptance Spec | Executable SSpec (`test/03_system/app/game/feature/`) | Generated Manual (`doc/06_spec/03_system/app/game/feature/`) | Owning Lane |
|---|---|---|---|
| Installed project CLI | `installed_cli_spec.spl` | `installed_cli_spec.md` | `GAME-L0` |
| Starter qualification & AOT gate | `starter_qualification_spec.spl` | `starter_qualification_spec.md` | `GAME-L0/L5` |
| Asset and canvas | `asset_canvas_spec.spl` | `asset_canvas_spec.md` | `GAME-L1` |
| Input across devices | `input_devices_spec.spl` | `input_devices_spec.md` | `GAME-L1` |
| Prefab validity and lifetime | `prefab_lifetime_spec.spl` | `prefab_lifetime_spec.md` | `GAME-L2` |
| Coin Garden | `coin_garden_spec.spl` | `coin_garden_spec.md` | `GAME-L2` |
| Sky Steps | `sky_steps_spec.spl` | `sky_steps_spec.md` | `GAME-L3` |
| Simulation and editor parity | `sim_editor_parity_spec.spl` | `sim_editor_parity_spec.md` | `GAME-L4` |
| Load, save, migration | `save_migration_spec.spl` | `save_migration_spec.md` | `GAME-L2` |
| Profile closure | `profile_closure_spec.spl` | `profile_closure_spec.md` | `GAME-L5` |
| Performance | `performance_baseline_spec.spl` | `performance_baseline_spec.md` | `GAME-L6` |
| Network loopback session | `network_session_spec.spl` | `network_session_spec.md` | `GAME-L6` |

---

## 5. Landed Wave Receipt (`2026-12-06`)

- **Status:** Waves 1–5 + Carbon `nogc_async_mut` cutover and starter qualification implemented, reviewed, and merged onto `release/1.0.0` (`#14824` `7ac4f9bf3eb`, `#14849` `113c977d49b`, `#14853` `345cb540f26`, `#14856` `f270662705c`, `#14860` `4aa567f71a8`, `#14861` `8655130838b`, `#14903` `212d4368ffd`, plus the Carbon cutover PR).
- **Carbon Cutover:** Non-GC `game2d`, `game_net`, `engine`, and `game3d` modules now live canonically under `src/lib/nogc_async_mut/` with explicit compatibility facades in `src/lib/nogc_sync_mut/`, and `config/build/carbon_lib_packs.sdn` bumps `simple_nogc_sync_mut` (`1.4.0, 1.4`, depending on `simple_nogc_async_mut`) and `simple_nogc_async_mut` (`1.3.0, 1.3`) with `0` `higher_layer_runtime_family` warnings across `game2d`/`game3d`/`engine`/`game_net`.
- **Interface note:** `Handle<T>` in `src/lib/common/game/ids.spl` was disambiguated to `GameHandle<T>` to avoid colliding with `std.common.types.Handle` in the interpreter global class table.
- **Verification mode note:** Interpreter runs used the diagnostic Rust seed (`bin/local/simple --mode=interpreter`, `SIMPLE_LIB=src/lib`). All 12 `spipe-docgen` manuals generated with `0` stubs and `0` `sspec-maintain` blockers; native `--aot` export fails closed (`GAME-EXPORT-004`) until a self-hosted stage2/stage3 builder passes `scripts/lib/simple-compiler-select.shs`.
