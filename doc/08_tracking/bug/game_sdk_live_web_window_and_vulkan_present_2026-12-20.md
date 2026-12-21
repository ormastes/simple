# Game2D.run() / Game3D.run() run in-memory bridge instead of live Simple Web window + Vulkan swapchain

**Status:** verification_pending (P2)
**Date:** 2026-12-20
**Area:** `app_lib.ui` (Game SDK / Simple Web Window / Rendering Providers)
**Owners:** `src/lib/nogc_async_mut/game2d/host/game2d_host.spl`, `src/lib/nogc_async_mut/game3d/game3d_host.spl`
**Related specs & reports:**
- `test/03_system/app/game/feature/web_window_shell_spec.spl`
- `doc/09_report/2026/12/simple_game_sdk_qualification_evidence_2026-12-20.md`
- `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`

## Summary

The pure-Simple contracts for `ViewportSlotRegistry`, `RenderProviderSession`, `GameWebShellBridge`, `GameEventRouter`, `SpatialPicker`, `AudioBusMixer`, `ReplayTape`, and `A19`–`A24` mechanics are landed and verified (PRs #18698, #18704, #18709, #18712), and all 8 games (G1–G8) run headlessly to completion.

However, `Game2D.run()` (`src/lib/nogc_async_mut/game2d/host/game2d_host.spl`) and `Game3D.run()` (`src/lib/nogc_async_mut/game3d/game3d_host.spl`) currently execute the in-memory `GameWebShellBridge` + `RenderProviderSession` contract loop rather than opening a live native OS Simple Web window and presenting frames via a Vulkan retained swapchain or live software window compositor.

## Required Fix

1. Bind `Game2D.run_with_profile` and `Game3D.run_with_profile` to a live native OS Simple Web window adapter for `software_window` and `vulkan` profiles while preserving `headless` behavior.
2. Present viewport images through the live software image ring (no GPU required) and retained Vulkan swapchain with surface-generation lease retirement and fallback on device loss.
3. Verify DOM/viewport event isolation, real pointer-lock lifecycle, GPU compute picking parity against CPU/SIMD, and 10k-frame / 60-minute soak (G6–G8) / 30-minute audio soak qualification (Q05–Q07).

## Progress (2026-12-20)

- **PR #18741 (`b4ca015cda2`) — Implemented `GameLiveWindowHost` & physical Vulkan `Engine2D` presentation:**
  - Added `src/lib/nogc_async_mut/game2d/host/live_window_host.spl` and wired `Game2D.run_with_profile` / `Game3D.run_with_profile` for `vulkan` and `software_window` profiles with `GuiRenderer.create("winit", w, h, title)` probing and automatic `software` fallback.
  - Verified on physical `NVIDIA GB10` GPU (`device_identity=1`, `readback_source=device_readback`, `vulkan_checksum=software_checksum=1263930655927536`, `mismatches=0`); `live_window_vulkan_present_spec.spl` 3/3 PASS.
- **PR #18746 (`1cd078e9a27`) — Measured perf/soak/audio/G8/Vulkan evidence:**
  - `game_sdk_perf_soak_spec.spl` 4/4 PASS (`doc/08_tracking/evidence/game_sdk_perf_vulkan_aot_2026-12-20.sdn`): 25-cycle restart soak (0 leaks), 10,000-frame audio soak (0 clipped/nonfinite/underruns), 220-entity G8 dense pick soak (120 parity checks, 0 mismatches, resync recovered), 20-frame 64×64 Vulkan timing (`p50=5560 us`, `p95=16125 us`, `max=16633 us`, `mismatches=0`) vs software (`p50=1737 us`, `p95=1806 us`).

## Remaining Open Scope

- Interactive OS desktop window execution with `DISPLAY`/`WAYLAND_DISPLAY` and built `build/sffi/libspl_winit.so` (this SSH host is headless and stays fail-honest at `window_backend=offscreen_compositor`).
- Native-compiled 10k-frame pacing, 60-minute G6–G8 soak, and 30-minute real-time hardware audio soak.

## Reproducing / Contract References

- `test/03_system/app/game/feature/web_window_shell_spec.spl`
- `doc/09_report/2026/12/simple_game_sdk_qualification_evidence_2026-12-20.md`

## Progress (2026-12-21, GPU separated lane, `IMPL_SHA=84b4d3bc83478281388d6a97ea01e24de2943196`)

- Integrated `GameEventRouter`, HUD vs viewport click/key isolation, pointer-lock lifecycle (auto-release on `Escape`/`FocusLost`/modal/`close()`), `enqueue_window_event`, and `next_action_frame()` in `live_window_host.spl`; defaulted non-headless `Game2D.run()` / `Game3D.run()` to `"vulkan"`.
- Added physical CUDA compute 2D/3D spatial picking (`src/lib/nogc_async_mut/game2d/host/gpu_picking.spl`, registered in `src/lib/source_inventory.lock`) with device readback provenance and fail-closed `SpatialPicker` CPU fallback.
- Verified: `live_window_vulkan_present_spec.spl` **5/5 PASS** (0 Vulkan parity mismatches, 0 GPU pick mismatches), `web_window_shell_spec.spl` **3/3 PASS**, `prefab_lifetime_spec.spl` **3/3 PASS**.
- Status: **verification_pending** (pending interactive `DISPLAY`/`WAYLAND_DISPLAY` + `libspl_winit.so` window and native 60-min/30-min real-time soaks). Evidence: `doc/08_tracking/evidence/gpu_lane_rel100_2026-12-21.md`.
