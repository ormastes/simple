# Game2D.run() / Game3D.run() run in-memory bridge instead of live Simple Web window + Vulkan swapchain

**Status:** OPEN (P2)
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

## Reproducing / Contract References

- `test/03_system/app/game/feature/web_window_shell_spec.spl`
- `doc/09_report/2026/12/simple_game_sdk_qualification_evidence_2026-12-20.md`
