# Architecture — Simple Game Framework (`std.game`, `std.game2d`, `std.game3d`)

**Date:** 2026-12-06  
**Status:** Active  
**MDSOC Layering:** Pure Contract (`simple_common`) → Simulation/Physics (`nogc_*`) → Snapshot Presentation & Boundary I/O (`FiberSchedV1` / CLI / Editor / Net)

## 1. Layer Boundaries

1. **Common Pure Contract (`src/lib/common/game/`):**
   - Zero I/O, zero SFFI, zero mutable global singletons.
   - Owns semantic IDs (`WorldId`, `SceneAssetId`, `ObjectId`, `Handle<T>`), validated units (`Size2`, `Size3`, `Points`, `Placement2`, `Placement3`, `Revision`), error hierarchy, `Actions`/`InputContext`, transactional `CallbackTxBox`, SDN v1 game/scene parser & validator, and `SaveState` codec.
2. **2D & 3D World Simulation (`nogc_sync_mut/game2d`, `nogc_async_mut/game3d`, `engine/physics/world3d.spl`):**
   - Authoritative fixed-step simulation runs synchronously inside its owned world (`LoopDriver`, `WorldRunner2D`, `Scene3D` + `PhysicsWorld3D`).
   - Dense flat SoA tables store entity slots, colliders, overlap counts, and owned-prefab teardown parents.
3. **Presentation, Media & Async Boundaries (`common/image`, `common/audio`, `sound_engine`, `FiberSchedV1`):**
   - `Image` and `Sound` decode pixels and PCM via pure-Simple codecs and `SoundEngine` (`48 kHz` stereo capture + miniaudio/SDL2 output).
   - `SaveSlot` disk writes route through `FiberSchedV1`'s `FIBER_WORK_IO_WRITE` lane with atomic temp-replace semantics.
4. **Tooling & Optional Extensions (`app/game`, `editor`, `engine/resource/glb_minimal`, `game_net`):**
   - CLI (`new`, `run`, `test`, `inspect`, `export`), Editor Play-Here, GLB importer, and `game_net` loopback session sit behind clean dependency boundaries so minimal games link only what they declare.
5. **Simple Web Window Shell & Viewport Composition (`common/ui/viewport_slot.spl`, `common/game/web_shell.spl`, `common/game/render_provider.spl`):**
   - `Game2D` and `Game3D` bind to an owned Simple Web window shell using `UiWindowSurfaceRegistry` (`UI_SURFACE_KIND_SIMPLE_WEB`) and `ViewportSlotRegistry`.
   - `GameWebShellBridge` handles typed `GameUiCommand` dispatch, modal focus save/restore, event-driven `GameHudDelta` updates, accessible HTML/CSS generation (`gui_guide.md` compliant, opaque `--app-content-well`, geometric `─ □ ×` controls), and gameplay input gating while paused/in menus.
   - `RenderProviderSession` unifies `Software`, `Vulkan`, and `Headless` backends behind surface-generation-checked `ViewportSurfaceLease` commits and deterministic fallback on device loss.
6. **Event Routing, Spatial Picking & Gameplay Kit (Waves 2–5):**
   - Normalized input admission, bounded edge-preserving queue, ordered CPU/SIMD/GPU picking and first-eligible-handler lookup, audio bus mixer, movement feel/traversal kit, and game-specific modules (G1–G8) layer strictly above the pure contract modules.

See [simple_game_framework_carbon_architecture_v1.md](../../../05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md), [simple_game_sdk_web_windows_implementation_plan_2026-12-20.md](../../../03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md), and [simple_game_sdk_web_windows_design_2026-12-20.md](../../../05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md) for component internals and failure tables.
