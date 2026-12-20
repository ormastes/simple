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
| M4 (Wave 5) | #18712 | `62e327df90a` / `ae2620049ea` | Games **G5–G8** controllers, standalone examples, 5 SPipe specs (including release matrix) & 5 manuals, qualification evidence report & SDN receipt |
| Tracking DB sync | #18729 | `febd971cd76` / `4ef0a210a38` | Bug shard `game_sdk_live_web_window_and_vulkan_present_2026-12-20`, TODOs `1571`–`1575`, Studio gaps 2/4/6 closure |
| Parallel Lane 1 | #18741 | `1b97c76ce5f` / `b4ca015cda2` | `GameLiveWindowHost` + physical Vulkan `Engine2D` presentation & software parity (`mismatches=0`) |
| Parallel Lane 2 | #18742 | `915f29fccb9` / `d1f5b4c6e59` | 2D/3D Play-Here entity/point placement, unsaved-edit live preview, editor re-export, fail-closed `game_studio_dispatch_command` (closes Studio gap 3) |
| Parallel Lane 3 | #18743 | `6de766fe976` / `5330534d1b5` | `public_catalog.spl` (8 non-colliding public titles), 8 `data/provenance.sdn` manifests, all-8 CLI templates, export provenance metadata |
| Parallel Lane 4 | #18746 | `9a3829ffdbc` / `1cd078e9a27` | `qual_bench.spl`, `game_sdk_perf_soak_spec.spl`, `game_sdk_perf_vulkan_aot_2026-12-20.sdn` (soaks + Vulkan timing + RC.74 AOT probe) |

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
| Q04 Audio & feedback | **Measured pass** (10k-frame soak) | `AudioBusMixer` soak: `10,000` frames, `200` cues, `200` captions (`50` during loss), `0` clipped, `0` nonfinite, `0` underruns (`PR #18746`); 30-min live hardware soak **Proposed target** |
| Q05 Frame pacing & response | **Measured pass** (20-frame Vulkan probe) / **Proposed target** (10k-frame native) | Physical `NVIDIA GB10` 64×64 Vulkan: `p50=5560 us`, `p95=16125 us`, `max=16633 us`, `mismatches=0` vs software `p50=1737 us`, `p95=1806 us` (`PR #18746`); 10k-frame native & 200+ physical input trials **Proposed target** |
| Q06 Renderer & event correctness | **Measured pass** (CPU/SIMD + physical Vulkan `Engine2D`) | `GameLiveWindowHost` `NVIDIA GB10` `device_readback` parity `mismatches=0` (`checksum=1263930655927536`, `PR #18741`); G8 220-entity pick soak `120` checks, `0` mismatches, resync recovered (`PR #18746`) |
| Q07 Stability & packaging | **Measured pass** (25-cycle restart soak + offline export) | 25-cycle `Game2D`/`Game3D` restart soak (`0` leaks, `50` stale handles rejected, `PR #18746`); 60-min G6–G8 real-time soak & interactive `DISPLAY`/`libspl_winit.so` **Proposed target** |
| Q08 Player evidence | **Blocked** | Requires 5–8 human participants per game (outside automated host scope) |
| R01–R07 Unreal 5.9 comparisons | **Blocked** | Requires packaged optimized Unreal Engine 5.9 comparator build on matched reference hardware |

## 4. Public Title Clearance & RC.74 Probe Summary
- **Public catalog landed (`PR #18743`):** `src/lib/common/game/public_catalog.spl` maps stable IDs `G1`–`G8` to unique non-colliding public titles (`Terrace Sluice`, `Loomwick Courtyard`, `Refractory Circuit`, `Gale Gantry`, `Turntable Depot`, `Anemometer Run`, `Glasshouse Conduit`, `Pollen Beacon`), adds `data/provenance.sdn` (`MIT-0`, `original-simple-sdk`) to all 8 examples, wires `simple game export` provenance metadata, and adds all 8 CLI templates alongside legacy aliases. Formal KIPRIS/USPTO legal registry filing remains open under `TODO 1575`.
- **RC.74 `linux-aarch64` (`PHASE=3`) AOT probe (`PR #18746`):** SHA-256 verified against published `PROVENANCE.sdn`; `G1` (424-module closure, 3 codegen modules) and `G4` (239-module closure, 12 codegen modules) compiled cleanly with 0 errors before hitting the 120s timeout (`exit 124`, RSS `454–691 MiB`). Note: `scripts/release/deploy-gh-rc-local.shs` unsets `GH_TOKEN`/`GITHUB_TOKEN`, breaking `GH_TOKEN`-only hosts (`TODO 1571`).
