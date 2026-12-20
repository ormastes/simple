# Simple Game SDK Qualification Evidence Matrix (2026-12-20)

- **Branch line:** `release/1.0.0`
- **Host environment:** Linux `aarch64` (`spark-f0ce`, 20-core ARM, Vulkan 1.4.312 `NVIDIA GB10` + `llvmpipe` 1.4.318)
- **Runtime used:** `/home/yoon/dev/simple/bin/simple` (Rust bootstrap seed `v1.0.0-rc.1`; pure-Simple `bin/release/` compiler not deployed on this host)
- **Companion docs:**
  - [simple_game_sdk_web_windows_implementation_plan_2026-12-20.md](../../../03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md)
  - [simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md](simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md)
  - [simple_game_sdk_web_windows_design_2026-12-20.md](../../../05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md)

## 1. Delivered PRs

| Milestone | PR | Commit | Scope |
|---|---|---|---|
| M1 (Wave 0) | #18698 | `c6112be2394` | Saved 2026-12-20 docs verbatim, SPipe reqs `REQ-GAME-013`..`024` / `NFR-GAME-007`..`010`, `viewport_slot.spl`, `render_provider.spl`, `web_shell.spl`, unit + system specs & manual |
| M2 (Wave 1–2) | #18704 | `0a6dc034ed3` | `event_router.spl`, `picking.spl`, `audio_bus.spl`, `replay_diagnostics.spl`, `mechanics.spl` (A05–A08, A14, A18–A24), `Game2D`/`Game3D` host profiles + depth-buffered software 3D frame, Studio live-revision `play_here_start_live`, 4 specs & 2 manuals |
| M3 (Wave 3–4) | #18709 | `d51bbbb7611` | Games **G1–G4** controllers, standalone examples & benchmark exercise scenes, 4 SPipe specs & 4 manuals |
| M4 (Wave 5) | Pending PR 4 | Current branch | Games **G5–G8** controllers, standalone examples, 5 SPipe specs (including release matrix) & 5 manuals, qualification evidence report & SDN receipt |

## 2. API Coverage (A01–A24)

| ID | Implementing Module(s) | Automated Spec | Status |
|---|---|---|---|
| A01 | `game2d_host.spl`, `game3d_host.spl`, `src/app/game/` | `installed_cli_spec`, `sdk_hardening_a01_a24_spec`, `game_sdk_release_matrix_spec` | **Measured pass** (interpreter/headless); native `--aot` **Blocked** (no `bin/release/` compiler on host) |
| A02 | `common/game/{ids,schema_sdn}.spl`, `scene2d.spl`, `scene3d.spl` | `game_contracts_spec`, `prefab_lifetime_spec` | **Measured pass** |
| A03 | `common/ui/viewport_slot.spl`, `common/game/web_shell.spl` | `viewport_slot_spec`, `web_window_shell_spec` | **Measured pass** (contract); live OS window **Proposed target** |
| A04 | `common/game/web_shell.spl` | `web_window_shell_spec` | **Measured pass** (HTML/CSS/ARIA/focus/touch/200% scale); screen-reader & live DOM **Proposed target** |
| A05 | `common/game/event_router.spl`, `common/game/actions.spl` | `event_router_picking_spec`, `input_devices_spec` | **Measured pass** |
| A06 | `common/game/event_router.spl` | `event_router_picking_spec`, `event_routing_picking_spec` | **Measured pass** |
| A07 | `common/game/picking.spl` | `event_router_picking_spec`, `event_routing_picking_spec`, `swarm_garden_spec` | **Measured pass** (CPU/SIMD/GPU-fallback); physical Vulkan compute **Proposed target** |
| A08 | `common/game/replay_diagnostics.spl`, `game2d_host.spl`, `game3d_host.spl` | `mechanics_audio_replay_spec`, `sdk_hardening_a01_a24_spec` | **Measured pass** |
| A09 | `nogc_async_mut/game2d/` | `asset_canvas_spec`, `coin_garden_spec`, `coin_garden_extended_spec` | **Measured pass** |
| A10 | `game3d_host.spl` (`render_software_frame`) | `sdk_hardening_a01_a24_spec`, `lantern_borough_spec`, `sky_steps_extended_spec` | **Measured pass** (software depth rasterizer); glTF/PBR Vulkan **Proposed target** |
| A11 | `nogc_async_mut/game3d/scene3d.spl`, `engine/physics/world3d.spl` | `sky_steps_spec`, `sky_steps_extended_spec` | **Measured pass** |
| A12 | `common/game/progress.spl`, `game2d_host.spl`, `game3d_host.spl` | `prefab_lifetime_spec`, `coin_garden_spec` | **Measured pass** |
| A13 | `common/game/save_slot.spl`, `game2d/asset/` | `save_migration_spec`, `asset_canvas_spec` | **Measured pass** |
| A14 | `common/game/audio_bus.spl`, `game2d/audio/` | `mechanics_audio_replay_spec`, `coin_garden_extended_spec`, `prism_range_spec` | **Measured pass** (mixer/captions/limiter); 30-min live device soak **Proposed target** |
| A15 | `common/game/render_provider.spl` | `web_window_shell_spec`, `swarm_garden_spec` | **Measured pass** (fallback/lease/loss); physical Vulkan swapchain **Proposed target** |
| A16 | `nogc_sync_mut/editor/scene_authoring.spl` | `sim_editor_parity_spec`, `studio_game_closure_spec`, `sdk_hardening_a01_a24_spec` | **Measured pass** (live-revision Play Here); live embedded viewport canvas **Proposed target** |
| A17 | `nogc_async_mut/game_net/`, `viewport_slot.spl` | `network_session_spec`, `cloud_circuit_spec`, `signal_relay_spec` | **Measured pass** (split-screen + loopback); LAN hardware **Proposed target** |
| A18 | `common/game/replay_diagnostics.spl` | `mechanics_audio_replay_spec`, `swarm_garden_spec` | **Measured pass** |
| A19 | `common/game/mechanics.spl` (`PlatformerFeelState`) | `mechanics_audio_replay_spec`, `coin_garden_extended_spec`, `sky_steps_extended_spec` | **Measured pass** |
| A20 | `common/game/mechanics.spl` (`ProgressionGraph`) | `mechanics_audio_replay_spec`, `lantern_borough_spec`, `coin_garden_extended_spec` | **Measured pass** |
| A21 | `common/game/mechanics.spl` (`EncounterDirector`) | `mechanics_audio_replay_spec`, `prism_range_spec`, `swarm_garden_spec` | **Measured pass** |
| A22 | `common/game/mechanics.spl` (`PuzzleGraph`) | `mechanics_audio_replay_spec`, `switchyard_workshop_spec` | **Measured pass** |
| A23 | `common/game/mechanics.spl` (`SectorGateTracker`, `GhostRecording`) | `mechanics_audio_replay_spec`, `cloud_circuit_spec` | **Measured pass** |
| A24 | `common/game/mechanics.spl` (`CoopLobbySession`) | `mechanics_audio_replay_spec`, `signal_relay_spec` | **Measured pass** |

## 3. Quality Gates (Q01–Q08) & Unreal 5.9 Fixtures (R01–R07)

| Gate / Fixture | Status | Notes |
|---|---|---|
| Q01 Playability & control | **Measured pass** (scripted/contract) | All G1–G8 + G1/G4 exercises verified via SSpec; human sessions tracked under Q08 |
| Q02 UI & accessibility | **Measured pass** (contract HTML/CSS) | WCAG 200% scale, high contrast, 44px touch targets, 60ms reduced motion, geometric `─ □ ×`; screen-reader manual test **Proposed target** |
| Q03 Visual quality & readability | **Proposed target** | Blind 3-reviewer 1–5 panel & packaged PNG/clip reviews pending native window build |
| Q04 Audio & feedback | **Measured pass** (mixer/limiter/captions) | 30-min live hardware audio soak **Proposed target** |
| Q05 Frame pacing & response | **Proposed target** | 10k-frame native builds & 200+ physical input-to-visible trials pending `bin/release/` native compiler |
| Q06 Renderer & event correctness | **Measured pass** (CPU/SIMD/GPU-fallback) | Physical Vulkan compute & swapchain parity **Proposed target** |
| Q07 Stability & packaging | **Measured pass** (headless/schema/fallback) | 60-min G6–G8 soak & 20 restart cycles **Proposed target** |
| Q08 Player evidence | **Blocked** | Requires 5–8 human participants per game (outside automated host scope) |
| R01–R07 Unreal 5.9 comparisons | **Blocked** | Requires packaged optimized Unreal Engine 5.9 comparator build on matched reference hardware |

## 4. Public Title Clearance Reminder
Per the 2026-12-20 benchmark audit, internal working names **Coin Garden (G1)**, **Lantern Borough (G2)**, **Sky Steps (G4)**, **Cloud Circuit (G6)**, **Signal Relay (G7)**, and **Swarm Garden (G8)** must be renamed before external public release. **Prism Range (G3)** and **Switchyard Workshop (G5)** remain provisional pending formal trademark search.
