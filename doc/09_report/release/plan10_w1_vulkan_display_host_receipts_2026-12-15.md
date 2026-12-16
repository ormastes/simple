# Plan 10 Wave W1 — Windows GPU, Vulkan, 8K, Intel Gen12 & Hosted WM Host Receipts (2026-12-15)

- **Baseline:** `release/1.0.0` (`work/plan10-w1-vulkan-gpu-gates-20261215`)
- **Host:** `windows-x86_64`, `NVIDIA GeForce GT 705` (`PCI\VEN_10DE&DEV_104C`, Fermi `GF119`, driver `23.21.13.9135`), `2560x1440@60Hz` display, `C:\VulkanSDK\1.4.363.0`, **0 physical Vulkan ICDs** (`HKLM:\SOFTWARE\Khronos\Vulkan\Drivers` empty; `vulkaninfo --summary` exits non-zero with `vkEnumeratePhysicalDevices failed with ERROR_INITIALIZATION_FAILED`).
- **Policy:** Per Plan 10 Shared Rule 5 (*enumeration alone, CPU/software rendering, D3D instead of Vulkan, Xvfb/headless, and silent fallback are not closure proof*), **0 GPU/display/WM records are closed on this host**. All 6 records remain open or `verification_pending` with verified Windows contract results and explicit `bug_blockers` / `todo_blockers`.

## Host Gate & Readiness Checks

| Check | Command | Exit | Observed Result |
|---|---|---:|---|
| Vulkan env readiness | `powershell -ExecutionPolicy Bypass -File scripts/setup/setup-gui-web-2d-vulkan-env.ps1 --check -BuildDir <tmp>` | `1` | Fails closed cleanly: `vulkaninfo_status=blocked:vulkaninfo-no-physical-device`, `simple_status=blocked:simple-vulkan-readback-missing`, `electron_status=missing`, `host_readiness_status=blocked:vulkaninfo-missing-or-failed`. (Hardened `setup-gui-web-2d-vulkan-env.ps1` to run `vulkaninfo --summary` instead of treating exe-presence alone as `pass`.) |
| Strict Vulkan evidence | `powershell -ExecutionPolicy Bypass -File scripts/check/check-gui-web-2d-vulkan-strict-evidence.ps1 -EvidencePath <tmp>\evidence.env -RequireHostReadiness` | `1` | Fails closed: `gui_web_2d_vulkan_strict_evidence_status=fail`, `reason=simple-vulkan-readback,simple-vulkan-readback-metrics,vulkaninfo,host-readiness`. |
| Electron/Vulkan parity (Windows) | `SIMPLE_BIN=<plan6-seed> sh scripts/check/check-electron-vulkan-web-parity-windows.shs` | `1` | Fails closed cleanly: `reason=simple-bin-forbidden` (correctly rejects Rust seed substitution; Electron + Vulkan ICD also absent). |
| 8K physical display gate | `sh scripts/check/check-engine2d-vulkan-window-8k.shs --self-test` & `--admit-physical-display` | `0` / `2` | `--self-test` PASS (`engine2d_vulkan_window_8k_selftest=pass`); `--admit-physical-display` blocked (`reason=physical-display-unreachable`). |
| Linux hosted WM live window gate | `sh scripts/check/check-linux-hosted-wm-live-window-evidence.shs --self-test` | `2` | Fails closed (`ERROR — nothing was checked (incomplete source hashes)`); requires Linux X11 host & `GLYPH_RGB_SHA256` calibration. |

## Host-Neutral Contract SPipe Specs (`plan6-seed` diagnostic interpreter)

All 10 existing contract specs + 1 new W1 fail-closed spec executed cleanly (`56 + 2 = 58/58 PASS`):

- `test/01_unit/lib/gc_async_mut/gpu/engine2d/engine_vulkan_present_api_spec.spl`: **2/2 PASS**
- `test/01_unit/lib/gc_async_mut/gpu/engine2d/engine_vulkan_window_present_spec.spl`: **7/7 PASS**
- `test/01_unit/check/vulkan_engine2d_swapchain_bridge_contract_spec.spl`: **4/4 PASS**
- `test/01_unit/check/vulkan_window_device_creation_contract_spec.spl`: **3/3 PASS**
- `test/01_unit/os/vulkan/cmdstream_boundary_intel_gen12_spec.spl`: **7/7 PASS**
- `test/01_unit/os/vulkan/intel_gen12_encoder_bytes_spec.spl`: **4/4 PASS**
- `test/01_unit/os/vulkan/intel_gen12_encoder_hardening_spec.spl`: **12/12 PASS**
- `test/01_unit/os/vulkan/intel_gen12_encoder_header_spec.spl`: **10/10 PASS**
- `test/03_system/gpu_lane/vulkan_engine2d_8k_qualification_contract_spec.spl`: **5/5 PASS**
- `test/01_unit/os/compositor/hosted_wm_capture_evidence_spec.spl`: **2/2 PASS**
- `test/02_integration/gpu/windows_non_vulkan_host_fail_closed_gate_spec.spl`: **2/2 PASS** (SSpec manual `0 stubs`)

## Per-Record Disposition & Hardware Blockers

| ID | Status Preserved | Hardware / Host Blocker Recorded |
|---|---|---|
| `bug:engine2d_vulkan_swapchain_registry_disconnect_2026-08-11` | `verification_pending` | Requires physical Vulkan WSI GPU + live `VK_KHR_swapchain` present/readback (`GT 705` has 0 Vulkan ICDs). |
| `bug:engine2d_vulkan_physical_display_8k_gate_2026-08-12` | `open` | Requires physical `7680x4320@80` display sink + EDID + Vulkan ICD (`2560x1440@60Hz` host cannot satisfy). |
| `bug:engine2d_vulkan_window_8k_gate_is_device_present_proxy_2026-08-31` | `verification_pending` | Requires live physical 8K display + `set_present_readback` non-zero pixel proof. |
| `bug:cmdstream_boundary_no_intel_gpu_on_capture_host_2026-08-11` | `verification_pending` | Requires physical Intel Gen12 GPU + Linux/SimpleOS `i915`/`xe` command-stream submission fixture. |
| `bug:hosted_wm_glyph_oracle_uncalibratable_2026-08-01` | `open` | Requires Linux X11 host (`xdotool`/`Xvfb`/`ImageMagick`) to calibrate `GLYPH_RGB_SHA256`. |
| `todo:1327` | `open` (Dependency) | Requires physical 8K Vulkan display + `xrandr` (`7680x4320@80`) route. |
