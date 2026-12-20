# Carbon Review & Replan — Simple Game Framework (2D & 3D)

**Date:** 2026-12-06  
**Branch / Audited Commit:** `release/1.0.0` at `3799aac2636` (Proposal baseline: `26a5d1f480f3`)  
**Source Proposal:** [simple_game_framework_proposal_2026-12-06.md](simple_game_framework_proposal_2026-12-06.md)  
**Companion Design:** [simple_game_framework_carbon_architecture_v1.md](../../../05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md)  
**Carbon Agent Tasks:** [simple_game_framework_carbon.md](../../agent_tasks/simple_game_framework_carbon.md)

---

## 1. Carbon Architecture Review Findings

Auditing the 6 December 2026 Simple game framework proposal against the **live Carbon codebase on `release/1.0.0` (`3799aac2636`)** confirms that key pure-Simple media, audio, networking, rendering, physics, and scheduler foundations are already landed. Rather than building parallel subsystems, the implementation cuts over directly onto existing Carbon DOD and pack owners:

| Proposal Area | Live Carbon State on `release/1.0.0` (`3799aac2636`) | Carbon Replan Decision |
|---|---|---|
| **Project CLI & templates (`src/app/game/`)** | 5 files (`main.spl`, `new.spl`, `run.spl`, `test.spl`, `inspect.spl`). `new.spl` copies repo-relative `examples/11_advanced/game2d/hello/main.spl` or writes a no-op fallback, and declares local `extern fn rt_dir_create` / `rt_file_read_text`. `run.spl` runs relative `bin/simple` without reading `simple.toml`. `test.spl` hardcodes `test/03_system/game2d_*_spec.spl` (several specs live under `engine/`). | **Migrate `src/app/game/*` onto env/fs/process facades (`direct-env-runtime-guard.shs` PASS).** Bundle `platformer-2d` (Coin Garden) and `obstacle-course-3d` (Sky Steps) templates as packaged resources, read `simple.toml` entrypoints, resolve runtime relative to the launching executable, discover project tests, and add `export --target desktop`. |
| **2D run loop & per-world input (`game2d/app/run.spl`, `game2d/input/api.spl`)** | Both branches of `run_config` call `app.load()` and `driver.step(app, backend, snapshot, 16_666_667)` once then exit. `input/api.spl` reads a module-level `_current: InputSnapshot` global. | **Extract a world-owned `LoopDriver`** that opens, polls, steps continuously at fixed rate, presents, and tears down handles on window close, while retaining explicit fixed-tick budgets for headless/replay hosts. Bind `InputSnapshot` and `InputContext` action frames per world instance. |
| **Images, fonts & audio (`game2d/render/{image,font}.spl`, `game2d/audio/`)** | `Image.new` builds zero-size handles (`GAME-RENDER-001` div-by-zero panic on null draw in `Canvas`). `Font.load` hashes `path.len()` + `size` on 5x7 glyphs. `game2d/audio/__init__.spl` `play()` always returns `Err(AudioError.backend_missing())` (`GAME-AUDIO-001`), while `game2d/__init__.spl`'s `sound()` calls nonexistent `Sound.new`/`Sound.null`. Meanwhile, pure-Simple codecs (`src/lib/common/image/{image_decode,png_decode,png_encode,jpeg_decode,ppm_decode,webp_decode}.spl`, `src/lib/common/audio/{wav_decode,wav_encode}.spl`) and deterministic 48 kHz stereo PCM `SoundEngine` (`src/lib/nogc_sync_mut/engine/audio/sound_engine.spl` + `src/lib/common/engine/audio/{sound_contract,sound_synth,simple_audio_period_ring,simple_audio_q15}.spl` + `audio_sffi.spl`) **already exist**. | **Wire `AssetTable`, `Image`, `Sound`, and `audio.play` directly onto existing `common/image`, `common/audio`, and `SoundEngine` owners.** Move asset failures to typed `Result` errors, fix/verify `game2d/__init__.spl` convenience helpers (`vec2`, `image`, `sound`), and gate audio/image claims on decoded pixels and captured 48 kHz PCM + live output provider checks. |
| **Shared scene, prefabs & typed identity (`common/engine/{ids,units}.spl`, `engine/scene/{prefab,node3d}.spl`)** | `src/lib/common/engine/` (26 files) already defines `ids.spl`, `units.spl`, `math2d.spl`, `math3d.spl`, `rect.spl`, `color.spl`, and `signal/signal.spl`. `PrefabStore` (`prefab.spl`) stores untyped string `PrefabProperty` key-value lists. `NodeStore3D.destroy_node` reparents children (`# Reparent children`) instead of unloading a prefab subtree. | **Add pure contracts in `src/lib/common/game/`** reusing `common/engine` IDs and units. Compile typed `PrefabRecipe` into dense flat SoA scene, render, and collider tables through one full-size → half-extents adapter. Track owned-prefab teardown independently of transform parenting, and load scenes in two staged passes with atomic rollback. |
| **3D physics, character motor & camera rig (`engine/physics/world3d.spl` vs `engine/physics/simple/world3d.spl`)** | `engine/physics/world3d.spl` uses Carbon DOD SoA stores (`SolverBodyStore3D`, `ContactConstraint3DSoA`, `ContactPairTracker3D`, `ConstraintBatch` AoSoA in `aosoa.spl`) and declares `ShapeType3D.Capsule`, but currently dispatches `collide_sphere_sphere`, `collide_aabb_aabb_3d`, and `collide_sphere_aabb_3d`. `engine/physics/simple/` is a duplicate alternate world where capsule–box falls through and raycasts only cover spheres and AABBs. | **Standardize on `engine/physics/world3d.spl` as the single authoritative 3D physics world per scene.** Implement capsule–box (including rotated ramps), capsule–plane, depenetration, moving kinematic platform carry, filtered `raycast`/`sweep_capsule`, and sensor overlap tracking on its dense SoA buffers, porting verified narrowphase math where applicable. |
| **2D/3D rendering, HUD & async boundary I/O (`gc_async_mut/gpu/engine2d/`, `engine/render/renderer3d.spl`, `common/task_runner/fiber_scheduler.spl`)** | `gc_async_mut/gpu/engine2d/` already owns `DrawIrPackedGenerationStoreV3`, `UiSceneColumnArenaV2`, and CPU/Vulkan/Metal/CUDA/DirectX/Software/WebCanvas backends; `common/engine/interaction/` owns `hit_grid_u32.spl`, `draw_ir_hit_bridge.spl`, and `window_event_adapter.spl`; `FiberSchedV1` owns dense SoA async lanes (`IO_FILE`, `CPU_PARSE`, extending to `IO_WRITE`). | **Publish read-only per-tick scene snapshots** to existing 2D/3D render adapters (keeping the CPU image path as the deterministic pixel oracle). Run async asset decoding/preloads and atomic revisioned `SaveSlot` commits on `FiberSchedV1` I/O lanes while keeping fixed-step world simulation synchronous. |
| **Carbon library pack DAG & profile ownership (`config/build/carbon_lib_packs.sdn`, `nogc_async_mut/{game2d,engine}`)** | `carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`, 16 packs, 0 cycles) has **no dependency edge** between sibling packs `simple_nogc_sync_mut` and `simple_nogc_async_mut`. Yet on `3799aac2636`, **30 / 33** files in `src/lib/nogc_async_mut/game2d` and **81 / 191** files in `src/lib/nogc_async_mut/engine` (**111 files total**) reverse-forward to `nogc_sync_mut.*`. | **Keep pure contracts/SDN schema in `src/lib/common/game/` (`simple_common`), place new authoritative runtime owners in `nogc_async_mut`, and migrate the 111 reverse forwards leaf-by-leaf** with tests moved first and old `nogc_sync_mut` paths converted to forwards. Verify `build-carbon-libs.shs --check-versions` PASS and zero closure growth on compiler `main.spl`. |
| **Editor, replay, export & netcode (`editor/engine_bridge.spl`, `game_net/`)** | `EngineBridge` accumulates fixed-step counts (`tick`) without running an isolated preview world or rendering it. `src/lib/nogc_sync_mut/game_net/` (13 files: `input_buffer`, `predictor`, `reconciler`, `interpolator`, `interest`, `loopback`, `udp_transport`, `wire`, `txn`, etc.) and `src/lib/common/net/{byte_cursor,addr,anti_replay}.spl` already exist. | **Drive CLI, headless `GameTest`, editor Play Here, and desktop exports through one SDN scene loader and content hash.** Isolate editor, importers, GPU backends, and `game_net` behind distinct link boundaries so a minimal 2D export excludes them; qualify multiplayer on `game_net/loopback.spl` first. |

---

## 2. Measured Carbon Baseline (`3799aac2636`)

Live repository counts verified at `release/1.0.0` (`3799aac2636`):

- **Source inventory:**
  - `src/app/game/`: **5** files
  - `src/lib/common/game/`: **0** files (target location for new pure game framework contracts)
  - `src/lib/nogc_sync_mut/game2d/`: **40** files
  - `src/lib/nogc_async_mut/game2d/`: **33** files (**30 / 33** currently reference `nogc_sync_mut.*`)
  - `src/lib/nogc_async_mut/game3d/`: **5** files
  - `src/lib/nogc_sync_mut/engine/`: **213** files
  - `src/lib/nogc_async_mut/engine/`: **191** files (**81 / 191** currently reference `nogc_sync_mut.*`)
  - `src/lib/nogc_sync_mut/editor/`: **17** files
  - `src/lib/nogc_sync_mut/game_net/`: **13** files
- **Existing Carbon-ready pure-Simple foundations:**
  - `src/lib/common/image/*` (PNG/JPEG/PPM/WebP decode + `png_encode.spl` + `deflate_inflate.spl`)
  - `src/lib/common/audio/*` (`wav_decode.spl` + `wav_encode.spl`)
  - `src/lib/common/net/*` (`byte_cursor.spl`, `addr.spl`, `anti_replay.spl`)
  - `src/lib/common/engine/*` (`ids.spl`, `units.spl`, `math2d.spl`, `math3d.spl`, `rect.spl`, `color.spl`, `audio/*`, `interaction/*`)
  - `src/lib/common/task_runner/fiber_scheduler.spl` (`FiberSchedV1`)
  - `src/lib/gc_async_mut/gpu/engine2d/*` (`DrawIrPackedGenerationStoreV3`, `UiSceneColumnArenaV2`)
- **Mandatory Carbon DOD & Pack Constraints (for every milestone `G0`–`G6`):**
  1. **Zero slim-core closure growth:** Compiler `main.spl` / `bootstrap_main.spl` file closures (`bootstrap_redesign_carbon_review_replan_2026-12-06.md`) must never gain dependencies from `common/game`, `game2d`, `game3d`, `engine`, `editor`, or `game_net`.
  2. **Dense flat SoA hot paths:** Scene instances, trigger overlap counters, contact dispatch buffers, and physics bodies use dense flat arrays indexed by integer slots and generational handles — zero per-tick hash-map lookups or per-frame string allocations.
  3. **Strict Carbon pack DAG (`config/build/carbon_lib_packs.sdn`):** New pure contracts belong in `simple_common`; authoritative runtime owners migrate toward `simple_nogc_async_mut`; `scripts/build/build-carbon-libs.shs --check-versions` must stay PASS with 0 cycles.
  4. **SDN default & guard compliance:** Game/scene/asset/save manifests use SDN by default (JSON only via explicit interop export). `direct-env-runtime-guard.shs` (`--working` / `--staged`) must PASS, and `find doc/06_spec -name '*_spec.spl' | wc -l` must remain `0`.

---

## 3. Carbon-Reviewed Delivery Sequence (`G0`–`G6`)

| Milestone | Scope | Concrete Owners | Carbon Exit Criterion |
|---|---|---|---|
| **G0 · Installed SDK CLI & Templates** | Replace repo-relative paths and local `extern fn rt_*` calls in `src/app/game/*`; bundle `platformer-2d` (Coin Garden) and `obstacle-course-3d` (Sky Steps) templates; read `simple.toml`; resolve launching runtime; discover project tests. | `src/app/game/{main,new,run,test,inspect}.spl`, packaged starter templates | Empty-dir & space-path CLI SSpec PASS; non-empty dir refusal; failing project test exits nonzero with test name; `direct-env-runtime-guard.shs` PASS. |
| **G1 · World-Owned 2D Loop, Input & Real Media** | Continuous windowed `LoopDriver` + deterministic tick-budget headless/replay mode; per-world `InputSnapshot` + `InputContext` action frames; wire `Image`/`AssetTable`/`Sound`/`audio.play` onto `common/image`, `common/audio`, and `SoundEngine`; verify package-root convenience exports. | `game2d/{__init__,app/run,loop/driver,input/*,render/{image,font,canvas},audio/*}`, `common/game/` contracts | Window open/hold-key/minimize/close manual/harness PASS; 120-tick rate-invariant replay PASS; 2x3 image rotation pixels + 48 kHz PCM capture SSpec PASS. |
| **G2 · Shared SoA Scene, Prefabs, Rules & Coin Garden 2D** | Pure `common/game` IDs/units/errors/SDN v1 schema; two-pass staged scene loader with rollback; typed `PrefabRecipe` + owned teardown; transactional `on_pickup`/`on_checkpoint`/`on_goal` + post-commit observer channel; Coin Garden 2D starter + `SaveSlot` revisioned I/O via `FiberSchedV1`. | `src/lib/common/game/*`, `engine/scene/{prefab,node}`, `nogc_async_mut/game/`, Coin Garden fixture | Coin Garden full native & headless SSpec PASS (3 coins, double-collider single claim, checkpoint respawn preserves score, 2-coin goal lock, bad SDN pre-publish rejection). |
| **G3 · Authoritative 3D Physics, Motor, Camera & Sky Steps 3D** | Extend `engine/physics/world3d.spl` SoA solver with capsule–box (incl. rotated ramps), capsule–plane, depenetration, moving platform carry, filtered `raycast`/`sweep_capsule`, and sensor triggers; `Character3D.third_person()` + `CameraRig3D` obstruction sweep; Sky Steps 3D starter. | `engine/physics/world3d.spl`, `engine/core/{engine3d,game_loop3d}`, `nogc_async_mut/game3d/`, Sky Steps fixture | Sky Steps live & headless SSpec PASS (platform edge/step/ceiling/ramp, `midway` unlock, locked finish before midway, resized `rest_deck` raycast + visual edge parity). |
| **G4 · Editor Play Here, Undo & GLB Import** | Wire `editor/{engine_bridge,viewport3d,gizmo3d}` to isolated preview world sharing the exact SDN loader & content hash; gizmo drag → single undoable `ObjectId` edit; documented static GLB + 1 rigged skin/clip subset; structured editor/CLI/LSP diagnostics. | `editor/{engine_bridge,viewport3d,gizmo3d,panels}`, `engine/resource/` | Edit platform width once → visual & collider match; save/reopen/reimport override parity; preview stop preserves authored content hash. |
| **G5 · Desktop Export & Carbon Pack Cutover** | Add `simple game export --target desktop` with dependency closure & content-hash manifest (first CI target: Linux x86-64 CPU renderer + windowed host); complete `nogc_async_mut` reverse-forward migration (`30` `game2d` + `81` `engine` files) with compatibility forwards. | `src/app/game/export.spl`, `nogc_async_mut/{game2d,engine}`, `config/build/carbon_lib_packs.sdn` | Clean-host exported Coin Garden & Sky Steps launch, save/restart, finish; minimal 2D binary excludes editor/`game_net`; `build-carbon-libs.shs --check-versions` PASS. |
| **G6 · Optional Network Session & Performance Baselines** | Wire `game_net/{loopback,input_buffer,reconciler,interest,udp_transport}` into optional authoritative `Session.host`/`join`; run same gameplay acceptance specs over `loopback.spl`; capture warm startup, p50/p95/p99 sim/render, allocs/tick, and peak RSS baselines. | `nogc_sync_mut/game_net/*` (cutover to `nogc_async_mut`), perf benchmark suite | Two-client latency coin claim awards exactly 1 winner; disconnect/rejoin preserves progress; published perf & RSS baseline receipt. |

---

## 4. Parallel Execution Map (Ready Immediately)

After this replan lands, four waves have **zero file overlap** and can execute in parallel:
- **Wave 1A (`GAME-L0` · G0):** `src/app/game/{main,new,run,test,inspect}.spl` facade migration + bundled Coin Garden (`platformer-2d`) and Sky Steps (`obstacle-course-3d`) templates + CLI SSpec.
- **Wave 1B (`GAME-W0` · G2 pure contracts):** `src/lib/common/game/` (`ids.spl`, `units.spl`, `errors.spl`, `schema_sdn.spl`, `prefab_recipe.spl`, `actions.spl`) + unit SSpecs (zero `nogc_*`/`gc_*` imports).
- **Wave 1C (`GAME-L1` · G1):** `game2d/{__init__,app/run,loop/driver,input/*,render/{image,font,canvas},audio/*}` continuous loop + per-world input + `common/image`/`SoundEngine` wiring + media/loop SSpecs.
- **Wave 1D (`GAME-L3` prep · G3 physics):** `src/lib/nogc_sync_mut/engine/physics/world3d.spl` (and `collision3d.spl`/`query3d.spl`) capsule–box/ramp/plane, depenetration, moving-platform carry, and filtered `raycast`/`sweep_capsule` unit SSpecs.

---

## 5. Landed Delivery Status (`release/1.0.0`, 2026-12-06)

All 5 implementation waves (`G0`–`G6` scope) have landed on `release/1.0.0` via reviewed PRs:

| Wave | PR | Merge Commit on `release/1.0.0` | Scope Delivered |
|---|---|---|---|
| Planning & Master Links | `#14824` | `7ac4f9bf3eb` | Proposal, Carbon Review & Replan, Carbon Architecture v1, Carbon Agent Tasks |
| Wave 1 (`G0` / `G2` Contracts + CLI) | `#14849` | `113c977d49b` | SPipe research/reqs/arch/TUI/plan, `std.game` contracts (`GameHandle<T>`), `src/app/game` CLI (`new`/`run`/`test`/`inspect`/`export`), Coin Garden & Sky Steps templates, `installed_cli_spec` |
| Wave 2 (`G1` / `G2` 2D Runtime + Coin Garden) | `#14853` | `345cb540f26` | `pixel_store`, `Image.load`, `Canvas.draw_transformed`, `HeadlessBackend` rotated sampling, 48 kHz WAV/cue audio mixer, windowed loop, `Game2D`/`Scene2D`/`SaveSlot` (`FiberSchedV1`), 5 Wave-2 specs + manuals |
| Wave 3 (`G3` 3D Physics + Sky Steps) | `#14856` | `f270662705c` | `capsule3d.spl`, `world3d_queries.spl`, `PhysicsWorld3D` collider resize, `std.game3d` (`Game3D`, `Scene3D`, `CharacterMotor3D`, `CameraRig3D`, `GameTest3D`), `world3d_capsule_sweep_spec` + `sky_steps_spec` + manual |
| Wave 4 (`G4`–`G6` Editor, GLB, Net, Perf, Docs) | `#14860` | `4aa567f71a8` | `EditorSceneDocument` Play-Here/gizmo undo, `glb_minimal` GLB v2 subset, `AuthoritativeSession` loopback netcode, 4 Wave-4 specs + manuals, perf baseline report, author getting-started guide |
| Wave 5 (Tracking Receipt) | `#14861` | `8655130838b` | Updated Carbon replan & agent task tracking receipts |
| Wave 6A (`G0` / `G5` Starter Qualification & AOT Gate) | `#14903` | `212d4368ffd` | `simple game export --target desktop --aot` fail-closed gate (`GAME-EXPORT-004`), clean-host `/tmp` Coin Garden & Sky Steps bundle qualification, `starter_qualification_spec` + manual, Section 4 timing baseline |
| Wave 6B (`G5` / `G6` Carbon `nogc_async_mut` Cutover) | pending merge | pending merge | Non-GC `game2d`, `game_net`, `engine`, and `game3d` cutover to canonical `src/lib/nogc_async_mut/`, explicit compatibility facades in `nogc_sync_mut`, `carbon_lib_packs.sdn` (`simple_nogc_sync_mut` `1.4.0`, `simple_nogc_async_mut` `1.3.0`) |

All 12 system specifications (`test/03_system/app/game/feature/*.spl`) and 12 generated manuals (`doc/06_spec/03_system/app/game/feature/*.md`) passed under the diagnostic Rust-seed interpreter (`bin/local/simple --mode=interpreter`) with `0` docgen stubs, `0` `sspec_maintain` blockers, and `0` `higher_layer_runtime_family` warnings across `game2d`/`game3d`/`engine`/`game_net`; native AOT bundle compilation (`simple game export --aot`) fails closed (`GAME-EXPORT-004`) until an admitted self-hosted stage2/stage3 builder is present on the host.
