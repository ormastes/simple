# Live Engine2D Window Compositor & Vulkan Present Verification

> This specification verifies live `Engine2D` window presentation (`software` and

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Live Engine2D Window Compositor & Vulkan Present Verification

This specification verifies live `Engine2D` window presentation (`software` and

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-SDK-LIVE-WINDOW-016 |
| Category | Game SDK |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Source | `test/03_system/app/game/feature/live_window_vulkan_present_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification verifies live `Engine2D` window presentation (`software` and
physical `vulkan` compute backends), `GameWebShellBridge` HUD composition over
`ViewportSlotRegistry` game viewports, pixel-exact Vulkan-vs-Software parity,
simulated device-loss fallback, and surface-generation bumps on resize.

## Scope, Assumptions and Preconditions
- **Scope:** `GameLiveWindowHost`, `GameLiveWindowConfig`, `GameLivePresentReceipt`, `GameLiveParityReport`, `Game2D.run_with_profile("software_window"|"vulkan")`, and `Game3D.run_with_profile("software_window"|"vulkan")`.
- **Preconditions:** Coin Garden and Sky Steps examples present; `SIMPLE_LIB=src` and host Vulkan ICD available for physical GPU assertions.

## Overview
1. Compose and present `Game2D` (Coin Garden) and `Game3D` (Sky Steps) frames via `GameLiveWindowHost` on the `software` `Engine2D` backend.
2. Execute `run_with_profile("software_window", 2)` on both `Game2D` and `Game3D`.
3. Verify physical Vulkan compute parity against the software oracle (`backend_name == "vulkan"`, `readback_source == "device_readback"`, `device_identity > 0`, `backend_handle > 0`, `mismatches == 0`).
4. Open a live Vulkan `GameLiveWindowHost`, verify resize bumps `surface_generation` and retires leases, and verify `simulate_device_loss()` falls back cleanly to `software`.

## Syntax
```simple
use std.nogc_async_mut.game2d.host.live_window_host.{GameLiveWindowConfig, GameLiveWindowHost}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src bin/simple test test/03_system/app/game/feature/live_window_vulkan_present_spec.spl
```

## Troubleshooting and Evidence
- If no `DISPLAY`/`WAYLAND_DISPLAY` or `libspl_winit` cdylib is present, `window_backend` honestly reports `"offscreen_compositor"` while `Engine2D` presentation still executes.
- Physical Vulkan assertions fail honestly if Vulkan is unavailable rather than fabricating a pass.

## Compatibility and limitations
Validates live `Engine2D` Vulkan/software frame composition and provenance; native OS window blitting additionally requires a display server and `build/sffi/libspl_winit.so`.

## Scenarios

### Live Window Compositor & Vulkan Host Presentation

#### composes and presents Game2D and Game3D frames on the software Engine2D window host

- Open Coin Garden and present a live software Engine2D frame with HUD header
   - Expected: r2.render_backend equals `software`
   - Expected: r2.fallback_triggered is false
   - Expected: r2.window_backend equals `offscreen_compositor`
   - Expected: r2.presented_frames equals `1`
   - Expected: r2.width equals `80`
   - Expected: r2.height equals `60`
- Open Sky Steps and present a live software Game3D frame on the same compositor host
   - Expected: r3.render_backend equals `software`
   - Expected: r3.presented_frames equals `2`
   - Expected: sw_host.retired_lease_count equals `1`
   - Expected: sw_host.is_closed is true
- Verify run_with_profile software_window executes through GameLiveWindowHost
   - Expected: g2.run_with_profile("software_window", 2).unwrap() equals `2`
   - Expected: g3.run_with_profile("software_window", 2).unwrap() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open Coin Garden and present a live software Engine2D frame with HUD header")
var g2 = Game2D.open(G1_MANIFEST).unwrap()
g2.step_action_frame(ActionFrame.neutral())
val hb = g2.render_headless(64, 48)
var sw_host = GameLiveWindowHost.open(GameLiveWindowConfig.software("Coin Garden", 80, 60))
val r2 = sw_host.present_game2d_frame("Coin Garden", hb.fb, 64, 48, g2.score, g2.tick, "playing")
expect(r2.render_backend).to_equal("software")
expect(r2.fallback_triggered).to_equal(false)
expect(r2.window_backend).to_equal("offscreen_compositor")
expect(r2.presented_frames).to_equal(1)
expect(r2.width).to_equal(80)
expect(r2.height).to_equal(60)
expect(r2.frame_checksum).to_be_greater_than(0)

step("Open Sky Steps and present a live software Game3D frame on the same compositor host")
var g3 = Game3D.open(G4_MANIFEST).unwrap()
g3.step_action_frame(ActionFrame.neutral())
val fb3 = g3.render_software_frame(64, 48, false)
val r3 = sw_host.present_game3d_frame("Sky Steps", fb3, 64, 48, g3.score, g3.tick, "playing")
expect(r3.render_backend).to_equal("software")
expect(r3.presented_frames).to_equal(2)
expect(r3.frame_checksum).to_be_greater_than(0)
expect(sw_host.retired_lease_count).to_equal(1)
sw_host.close()
expect(sw_host.is_closed).to_equal(true)

step("Verify run_with_profile software_window executes through GameLiveWindowHost")
expect(g2.run_with_profile("software_window", 2).unwrap()).to_equal(2)
expect(g3.run_with_profile("software_window", 2).unwrap()).to_equal(2)
```

</details>

#### achieves pixel-exact Vulkan compute parity against the software oracle

- Run verify_vulkan_software_parity(32, 24) against host Vulkan GPU and software oracle
   - Expected: parity.vulkan_available is true
   - Expected: parity.vulkan_backend_name equals `vulkan`
   - Expected: parity.vulkan_readback_source equals `device_readback`
   - Expected: parity.mismatches equals `0`
   - Expected: parity.vulkan_checksum equals `parity.software_checksum`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run verify_vulkan_software_parity(32, 24) against host Vulkan GPU and software oracle")
val parity = GameLiveWindowHost.verify_vulkan_software_parity(32, 24)
print("parity_vulkan_available=" + parity.vulkan_available.to_text())
print("parity_backend_name=" + parity.vulkan_backend_name)
print("parity_readback_source=" + parity.vulkan_readback_source)
print("parity_backend_handle=" + parity.vulkan_backend_handle.to_text())
print("parity_device_identity=" + parity.vulkan_device_identity.to_text())
print("parity_vulkan_checksum=" + parity.vulkan_checksum.to_text())
print("parity_software_checksum=" + parity.software_checksum.to_text())
print("parity_mismatches=" + parity.mismatches.to_text())
expect(parity.vulkan_available).to_equal(true)
expect(parity.vulkan_backend_name).to_equal("vulkan")
expect(parity.vulkan_readback_source).to_equal("device_readback")
expect(parity.vulkan_backend_handle).to_be_greater_than(0)
expect(parity.vulkan_device_identity).to_be_greater_than(0)
expect(parity.mismatches).to_equal(0)
expect(parity.vulkan_checksum).to_equal(parity.software_checksum)
```

</details>

#### presents live Vulkan frames, bumps surface generation on resize, and falls back on device loss

- Open a Vulkan GameLiveWindowHost and present a Coin Garden frame
   - Expected: vk_host.render_backend equals `vulkan`
   - Expected: vk_host.fallback_triggered is false
   - Expected: gen_initial equals `1`
   - Expected: r_vk.render_backend equals `vulkan`
   - Expected: r_vk.readback_source equals `device_readback`
- Resize live host and verify surface generation bump and lease retirement
   - Expected: r_resized.surface_generation equals `gen_resized`
   - Expected: r_resized.width equals `80`
   - Expected: r_resized.height equals `60`
- Simulate Vulkan device loss and confirm clean fallback to software backend
   - Expected: recovered is true
   - Expected: vk_host.render_backend equals `software`
   - Expected: vk_host.fallback_triggered is true
   - Expected: r_fb.render_backend equals `software`
   - Expected: r_fb.fallback_triggered is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open a Vulkan GameLiveWindowHost and present a Coin Garden frame")
var g2 = Game2D.open(G1_MANIFEST).unwrap()
val hb = g2.render_headless(48, 36)
var vk_host = GameLiveWindowHost.open(GameLiveWindowConfig.vulkan("Coin Garden VK", 64, 48))
expect(vk_host.render_backend).to_equal("vulkan")
expect(vk_host.fallback_triggered).to_equal(false)
val gen_initial = vk_host.surface_generation
expect(gen_initial).to_equal(1)

val r_vk = vk_host.present_game2d_frame("Coin Garden VK", hb.fb, 48, 36, 1, 1, "playing")
print("live_vk_backend=" + r_vk.render_backend)
print("live_vk_window_backend=" + r_vk.window_backend)
print("live_vk_readback_source=" + r_vk.readback_source)
print("live_vk_backend_handle=" + r_vk.backend_handle.to_text())
print("live_vk_device_identity=" + r_vk.device_identity.to_text())
print("live_vk_checksum=" + r_vk.frame_checksum.to_text())
expect(r_vk.render_backend).to_equal("vulkan")
expect(r_vk.readback_source).to_equal("device_readback")
expect(r_vk.backend_handle).to_be_greater_than(0)
expect(r_vk.device_identity).to_be_greater_than(0)
expect(r_vk.frame_checksum).to_be_greater_than(0)

step("Resize live host and verify surface generation bump and lease retirement")
val retired_before_resize = vk_host.retired_lease_count
val gen_resized = vk_host.resize(80, 60)
expect(gen_resized).to_be_greater_than(gen_initial)
expect(vk_host.retired_lease_count).to_be_greater_than(retired_before_resize)
val r_resized = vk_host.present_game2d_frame("Coin Garden VK", hb.fb, 48, 36, 2, 2, "playing")
expect(r_resized.surface_generation).to_equal(gen_resized)
expect(r_resized.width).to_equal(80)
expect(r_resized.height).to_equal(60)

step("Simulate Vulkan device loss and confirm clean fallback to software backend")
val gen_before_loss = vk_host.surface_generation
val recovered = vk_host.simulate_device_loss("VK_ERROR_DEVICE_LOST")
expect(recovered).to_equal(true)
expect(vk_host.render_backend).to_equal("software")
expect(vk_host.fallback_triggered).to_equal(true)
expect(vk_host.surface_generation).to_be_greater_than(gen_before_loss)
val r_fb = vk_host.present_game2d_frame("Coin Garden VK", hb.fb, 48, 36, 3, 3, "recovered")
expect(r_fb.render_backend).to_equal("software")
expect(r_fb.fallback_triggered).to_equal(true)
expect(r_fb.frame_checksum).to_be_greater_than(0)
vk_host.close()
g2.close()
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
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`


</details>
