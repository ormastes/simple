# Simple Web Game Window Shell & Render Provider Contract

> This specification validates the pure Simple Web game window shell, embedded

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Simple Web Game Window Shell & Render Provider Contract

This specification validates the pure Simple Web game window shell, embedded

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-SDK-WEB-SHELL-013 |
| Category | Game SDK |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/web_window_shell_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates the pure Simple Web game window shell, embedded
viewport slot binding, modal focus save/restore, WCAG 2.2 AA / `gui_guide.md`
accessibility surface, and unified `RenderProviderSession` lifecycle and
device-loss fallback contracts.

## Scope, Assumptions and Preconditions
- **Scope:** `std.common.ui.viewport_slot`, `std.common.game.web_shell`, `std.common.game.render_provider`, and `std.common.ui.window_surface_registry`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Register a `UI_SURFACE_KIND_SIMPLE_WEB` window surface and bind primary and split viewport slots.
2. Start play, pause, open settings, verify gameplay input gating and focus restoration.
3. Verify event-driven HUD deltas, device-gated 44px touch controls, 200% text scaling, high contrast, and reduced motion.
4. Verify geometric window controls (`─`, `□`, `×`), opaque `--app-content-well`, and absence of third-party trademarks.
5. Verify `RenderProviderSession` Software fallback without GPU, Vulkan same-device retained leases, stale generation rejection, and device-loss recovery.

## Syntax
```simple
use std.game.{GameWebShellBridge, GameUiCommand, RenderProviderSession, RenderProviderKind, RenderQualityPreset}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/web_window_shell_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Gameplay input must never leak through Pause, Settings, or Error modals.
- GPU leases require matching `surface_gen` and signaled completion readiness.
- Software fallback recovers automatically when Vulkan is absent or lost.

## Compatibility and limitations
Pure contract verification via interpreter; live native window pixel composition and physical Vulkan GPU runs are tracked under separate host qualification lanes.

## Scenarios

### Simple Web Game Window Shell & Render Provider

#### binds Simple Web surface, manages modal focus, and gates gameplay input

- Bind SimpleWeb window surface and primary viewport slot
   - Expected: surf.surface_kind equals `UI_SURFACE_KIND_SIMPLE_WEB`
   - Expected: surface_gen equals `1`
   - Expected: shell.consumes_gameplay_input() is true
- Start gameplay and move focus to the viewport slot
   - Expected: shell.dispatch_command(GameUiCommand.StartGame("coin_garden")) is true
   - Expected: shell.consumes_gameplay_input() is false
   - Expected: shell.dispatch_command(GameUiCommand.FocusNext) is true
   - Expected: shell.focused_control_id() equals `viewport-primary`
- Open Pause modal and verify gameplay input is consumed
   - Expected: shell.dispatch_command(GameUiCommand.Pause) is true
   - Expected: shell.view_model.screen_mode equals `GameScreenMode.Paused`
   - Expected: shell.consumes_gameplay_input() is true
   - Expected: shell.focused_control_id() equals `btn-resume`
- Open Settings from Pause, change accessibility flags, and restore focus
   - Expected: shell.dispatch_command(GameUiCommand.OpenSettings) is true
   - Expected: shell.view_model.screen_mode equals `GameScreenMode.Settings`
   - Expected: shell.dispatch_command(GameUiCommand.SetHighContrast(true)) is true
   - Expected: shell.dispatch_command(GameUiCommand.SetReducedMotion(true)) is true
   - Expected: shell.dispatch_command(GameUiCommand.SetTextScalePct(250)) is true
   - Expected: shell.view_model.settings.text_scale_pct equals `200`
   - Expected: shell.dispatch_command(GameUiCommand.CloseModal) is true
   - Expected: shell.view_model.screen_mode equals `GameScreenMode.Paused`
   - Expected: shell.dispatch_command(GameUiCommand.Resume) is true
   - Expected: shell.consumes_gameplay_input() is false
   - Expected: shell.focused_control_id() equals `viewport-primary`


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bind SimpleWeb window surface and primary viewport slot")
var surf_reg = UiWindowSurfaceRegistry.new()
surf_reg.bind_with_kind("win-g1", "surf-g1", 101, "game.coin_garden", "Coin Garden", UI_SURFACE_KIND_SIMPLE_WEB)
val surf = surf_reg.for_window("win-g1")
expect(surf.surface_kind).to_equal(UI_SURFACE_KIND_SIMPLE_WEB)

var shell = GameWebShellBridge.new("win-g1", "coin_garden", "Coin Garden")
val surface_gen = shell.bind_viewport("primary", ViewportRect.create(0.0, 40.0, 1280.0, 680.0, 1.0))
# oracle: initial viewport surface generation starts at 1
expect(surface_gen).to_equal(1)
expect(shell.consumes_gameplay_input()).to_equal(true)

step("Start gameplay and move focus to the viewport slot")
expect(shell.dispatch_command(GameUiCommand.StartGame("coin_garden"))).to_equal(true)
expect(shell.consumes_gameplay_input()).to_equal(false)
expect(shell.dispatch_command(GameUiCommand.FocusNext)).to_equal(true)
expect(shell.focused_control_id()).to_equal("viewport-primary")

step("Open Pause modal and verify gameplay input is consumed")
expect(shell.dispatch_command(GameUiCommand.Pause)).to_equal(true)
expect(shell.view_model.screen_mode).to_equal(GameScreenMode.Paused)
expect(shell.consumes_gameplay_input()).to_equal(true)
expect(shell.focused_control_id()).to_equal("btn-resume")

step("Open Settings from Pause, change accessibility flags, and restore focus")
expect(shell.dispatch_command(GameUiCommand.OpenSettings)).to_equal(true)
expect(shell.view_model.screen_mode).to_equal(GameScreenMode.Settings)
expect(shell.dispatch_command(GameUiCommand.SetHighContrast(true))).to_equal(true)
expect(shell.dispatch_command(GameUiCommand.SetReducedMotion(true))).to_equal(true)
expect(shell.dispatch_command(GameUiCommand.SetTextScalePct(250))).to_equal(true)
# oracle: text scale clamps at WCAG 200% ceiling
expect(shell.view_model.settings.text_scale_pct).to_equal(200)
expect(shell.dispatch_command(GameUiCommand.CloseModal)).to_equal(true)
expect(shell.view_model.screen_mode).to_equal(GameScreenMode.Paused)
expect(shell.dispatch_command(GameUiCommand.Resume)).to_equal(true)
expect(shell.consumes_gameplay_input()).to_equal(false)
expect(shell.focused_control_id()).to_equal("viewport-primary")
```

</details>

#### emits event-driven HUD deltas and WCAG / gui_guide.md compliant HTML/CSS

- Verify identical HUD snapshot emits nil and changed snapshot increments rev
   - Expected: first.is_some() is true
   - Expected: same.is_none() is true
   - Expected: touch_delta.is_some() is true
   - Expected: touch_delta.unwrap().touch_controls_visible is true
- Verify generated HTML and CSS follow gui_guide.md and accessibility contracts
- Exercise ErrorScreen and RetryAfterError recovery
   - Expected: shell.view_model.screen_mode equals `GameScreenMode.ErrorScreen`
   - Expected: shell.consumes_gameplay_input() is true
   - Expected: shell.dispatch_command(GameUiCommand.RetryAfterError) is true
   - Expected: shell.view_model.screen_mode equals `GameScreenMode.Playing`
   - Expected: shell.view_model.restart_requested is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify identical HUD snapshot emits nil and changed snapshot increments rev")
var shell = GameWebShellBridge.new("win-g5", "switchyard", "Switchyard Workshop")
val _ = shell.bind_viewport("primary", ViewportRect.create(0.0, 40.0, 1280.0, 680.0, 1.0))
val _ = shell.dispatch_command(GameUiCommand.StartGame("switchyard"))

val first = shell.sync_hud_snapshot(10, "Route cart A", 1200, "Switch locked", DeviceKind.Keyboard)
expect(first.is_some()).to_equal(true)
val same = shell.sync_hud_snapshot(10, "Route cart A", 1200, "Switch locked", DeviceKind.Keyboard)
expect(same.is_none()).to_equal(true)

val touch_delta = shell.sync_hud_snapshot(10, "Route cart A", 1200, "Switch locked", DeviceKind.Touch)
expect(touch_delta.is_some()).to_equal(true)
expect(touch_delta.unwrap().touch_controls_visible).to_equal(true)

step("Verify generated HTML and CSS follow gui_guide.md and accessibility contracts")
val _ = shell.dispatch_command(GameUiCommand.SetHighContrast(true))
val _ = shell.dispatch_command(GameUiCommand.SetReducedMotion(true))
val _ = shell.dispatch_command(GameUiCommand.SetTextScalePct(200))
val html = shell.render_shell_html()
val css = shell.render_shell_css()

expect(html).to_contain("data-viewport-slot=\"primary\"")
expect(html).to_contain("aria-label=\"Minimize\"")
expect(html).to_contain("aria-label=\"Audio caption\"")
expect(html).to_contain("game-touch-controls")
expect(html).to_contain("─")
expect(html).to_contain("□")
expect(html).to_contain("×")
expect(css).to_contain("--app-content-well: #000000")
expect(css).to_contain("font-size: 200%")
expect(css).to_contain("min-width: 44px; min-height: 44px")
expect(css).to_contain("--motion-duration: 60ms")

step("Exercise ErrorScreen and RetryAfterError recovery")
shell.set_error("Missing texture asset")
expect(shell.view_model.screen_mode).to_equal(GameScreenMode.ErrorScreen)
expect(shell.consumes_gameplay_input()).to_equal(true)
expect(shell.render_shell_html()).to_contain("role=\"alertdialog\"")
expect(shell.dispatch_command(GameUiCommand.RetryAfterError)).to_equal(true)
expect(shell.view_model.screen_mode).to_equal(GameScreenMode.Playing)
expect(shell.view_model.restart_requested).to_equal(true)
```

</details>

#### manages RenderProviderSession fallback, Vulkan retained leases, and device loss

- Request Vulkan without GPU hardware and confirm automatic software fallback
   - Expected: render_provider_name(no_gpu.effective_provider) equals `software`
   - Expected: no_gpu.fallback_count equals `1`
   - Expected: no_gpu.can_present_without_readback() is false
   - Expected: preset_target_fps(RenderQualityPreset.SoftwareDesktop, true) equals `30`
   - Expected: preset_target_fps(RenderQualityPreset.SoftwareDesktop, false) equals `60`
- Open Vulkan session with GPU and validate generation-checked retained leases
   - Expected: vk.can_present_without_readback() is true
   - Expected: vk.surface_mode() equals `ViewportSurfaceMode.RetainedGpuTexture`
   - Expected: vk.submit_frame_lease("primary", 1, 7, false, "f0").is_err() is true
   - Expected: vk.submit_frame_lease("primary", 1, 7, true, "f1").is_ok() is true
   - Expected: next_gen equals `2`
   - Expected: vk.submit_frame_lease("primary", 1, 8, true, "f2").is_err() is true
- Inject device loss and verify recovery onto Software provider with diagnostics
   - Expected: recovered is true
   - Expected: render_provider_name(vk.effective_provider) equals `software`
   - Expected: vk.fallback_count equals `1`
   - Expected: vk.submit_frame_lease("primary", vk.surface_gen, 9, true, "f3").is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Request Vulkan without GPU hardware and confirm automatic software fallback")
var no_gpu = RenderProviderSession.open(RenderProviderKind.Vulkan, false, RenderQualityPreset.VulkanStandard)
expect(render_provider_name(no_gpu.effective_provider)).to_equal("software")
expect(no_gpu.fallback_count).to_equal(1)
expect(no_gpu.can_present_without_readback()).to_equal(false)
expect(preset_target_fps(RenderQualityPreset.SoftwareDesktop, true)).to_equal(30)
expect(preset_target_fps(RenderQualityPreset.SoftwareDesktop, false)).to_equal(60)

step("Open Vulkan session with GPU and validate generation-checked retained leases")
var vk = RenderProviderSession.open_with_device(RenderProviderKind.Vulkan, true, "NVIDIA GB10", RenderQualityPreset.VulkanStandard)
expect(vk.can_present_without_readback()).to_equal(true)
expect(vk.surface_mode()).to_equal(ViewportSurfaceMode.RetainedGpuTexture)
expect(vk.submit_frame_lease("primary", 1, 7, false, "f0").is_err()).to_equal(true)
expect(vk.submit_frame_lease("primary", 1, 7, true, "f1").is_ok()).to_equal(true)

val next_gen = vk.handle_surface_change(1920, 1080, 1.5)
expect(next_gen).to_equal(2)
expect(vk.submit_frame_lease("primary", 1, 8, true, "f2").is_err()).to_equal(true)

step("Inject device loss and verify recovery onto Software provider with diagnostics")
val recovered = vk.inject_device_loss("VK_ERROR_DEVICE_LOST")
expect(recovered).to_equal(true)
expect(render_provider_name(vk.effective_provider)).to_equal("software")
expect(vk.fallback_count).to_equal(1)
val diag_count = vk.diagnostics().len()
expect(diag_count).to_be_greater_than(3)
expect(vk.submit_frame_lease("primary", vk.surface_gen, 9, true, "f3").is_ok()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`
- **Research:** `doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md`


</details>
