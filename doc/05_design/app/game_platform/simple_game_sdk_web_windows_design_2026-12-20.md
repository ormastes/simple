# Detail Design — Simple Game SDK, Web-Based Windows & 8-Game Suite (2026-12-20)

**Status:** Active (Milestone 1 in implementation)  
**Plan:** [simple_game_sdk_web_windows_implementation_plan_2026-12-20.md](../../../03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md)  
**Audit:** [simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md](../../../09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md)  
**Requirements:** `REQ-GAME-013`..`REQ-GAME-024`, `NFR-GAME-007`..`NFR-GAME-010`

## 1. Milestone Breakdown

| Milestone | Scope | Key Modules |
|---|---|---|
| **M1 (Wave 0)** | Save both 2026-12-20 docs, extend SPipe reqs/arch/design, implement Viewport Slot + Render Provider + Simple Web Game Shell APIs | `common/ui/viewport_slot.spl`, `common/game/render_provider.spl`, `common/game/web_shell.spl` |
| **M2 (Wave 1–2)** | Event admission & bounded queue, remappable per-player action map, CPU/SIMD spatial picking & first-match handler table, audio bus mixer, movement feel & progression graph, live session wiring for `Game2D`/`Game3D` | `common/game/event_router.spl`, `common/game/picking.spl`, `common/game/feel_graph.spl`, `nogc_async_mut/game2d/host/game2d_host.spl`, `nogc_async_mut/game3d/game3d_host.spl`, `nogc_async_mut/game2d/audio/` |
| **M3 (Wave 3–4)** | Vulkan/Software GPU-parity pick adapter, Studio live-revision Play-Here hardening, games **G1–G6** + category exercises | `examples/11_advanced/game2d/coin_garden/`, `examples/11_advanced/game3d/sky_steps/`, `lantern_borough`, `prism_range`, `switchyard_workshop`, `cloud_circuit`, `editor/scene_authoring.spl` |
| **M4 (Wave 5)** | Games **G7** (Signal Relay co-op loopback + resync) & **G8** (Swarm Garden dense waves + cosmetic shedding + CPU/SIMD/GPU pick parity), CLI templates/export manifest, final SPipe manuals & verification | `signal_relay`, `swarm_garden`, `src/app/game/`, `doc/06_spec/03_system/app/game/feature/` |

## 2. Milestone 1 Module Contracts

### `src/lib/common/ui/viewport_slot.spl` (Pure, zero I/O)
- `ViewportSurfaceMode`: `SoftwarePixelRing`, `RetainedGpuTexture`, `HeadlessCapture`
- `ViewportColorSpace`: `Srgb`, `LinearHdr`
- `ViewportRect`: logical rect `(x, y, width, height)`, physical pixel extent `(pixel_width, pixel_height)`, `dpi_scale`, internal render extent `(render_width, render_height)`; helpers `contains_logical`, `logical_to_normalized`, `logical_to_pixel`.
- `ViewportSurfaceLease`: `slot_id`, `surface_gen`, `lease_id`, `mode`, `completion_token`, `ready`, `retired`, `frame_hash`.
- `ViewportSlotBinding`: binds `slot_id` ↔ `window_id` ↔ `session_id` ↔ `player_index`, visibility/focus/fullscreen/suspended state, monotonic `surface_gen`, `active_backend`, and optional `active_lease`.
- `ViewportSlotRegistry`: manages single and split-view slots; `resize_slot` and `recreate_surface` bump `surface_gen` and drop stale leases; `commit_lease` fails closed on generation mismatch, retired lease, or unready GPU completion token; `slot_at_logical_point` resolves split-screen pointer targeting.

### `src/lib/common/game/render_provider.spl` (Pure, zero I/O)
- `RenderProviderKind`: `Software`, `Vulkan`, `Headless`
- `RenderQualityPreset`: `SoftwareDesktop`, `VulkanStandard`, `VulkanHigh`
- `ProviderCapabilities`: effective device name, GPU texture/pick support, `zero_readback_same_device`, max texture dim, present Hz.
- `RenderProviderSession`: open with fallback when `Vulkan` requested without GPU; `handle_surface_change`; `submit_frame_lease` (enforces `surface_gen`, GPU readiness, non-lost state); `inject_device_loss` (records `DeviceLost`, switches to `Software`, bumps `surface_gen`, increments `fallback_count`, emits `FallbackToSoftware`); `can_present_without_readback`; `set_preset`; `diagnostics()`.

### `src/lib/common/game/web_shell.spl` (Pure, zero I/O)
- `GameScreenMode`: `Library`, `TitleMenu`, `Playing`, `Paused`, `Settings`, `Results`, `ErrorScreen`
- `GameShellTheme`: `AquaLight`, `AquaDark`, `LiquidLight`, `LiquidDark` (per `doc/07_guide/ui/gui_guide.md`: opaque `--app-content-well`, geometric `─ □ ×` controls, zero neon halos, zero third-party trademarks)
- `GameUiCommand`: typed UI actions (`StartGame`, `Pause`, `Resume`, `Restart`, `OpenSettings`, `CloseModal`, `SetMasterVolume`, `SetHighContrast`, `SetReducedMotion`, `SetRenderPreset`, `ToggleFullscreen`, `SelectAssist`, `RetryAfterError`, `BackToLibrary`, `Quit`, `FocusNext`, `FocusPrev`, `ActivateFocused`).
- `GameUiSettings`: audio volumes, contrast, reduced motion, assist, fullscreen, theme, render preset, `text_scale_pct` (100–200%).
- `GameHudDelta` & `GameUiViewModel`: event-driven delta emission (`sync_hud_snapshot` returns `nil` if unchanged).
- `GameWebShellBridge`: owns `ViewportSlotRegistry`, screen/modal transitions with saved focus restoration, `consumes_gameplay_input()`, error state with Retry/Back, and semantic HTML/CSS rendering (`data-viewport-slot`, ARIA attributes, `44px` touch targets only on `DeviceKind.Touch`, `prefers-reduced-motion` <= 60ms).

## 3. Verification & Quality Policy
- Every API contract A01–A24 maps to executable SSpec tests under `test/03_system/app/game/feature/` and generated manuals under `doc/06_spec/03_system/app/game/feature/`.
- Note on host runtime: current local host has Rust seed `bin/simple` (`linux-aarch64`, NVIDIA GB10 Vulkan 1.4.312 + llvmpipe). Pure-Simple AOT / physical desktop window runs and Unreal 5.9 matched-workload comparisons must be clearly labelled as `Proposed target` / `Blocked` until executed on an admitted native build and display.
