# Local Research: Android Pure-Simple GUI on Vulkan

**Date:** 2026-11-29
**Scope:** Exact repository inventory for building a pure-Simple Android GUI stack on Vulkan without requiring Rust seed changes or physical Android hardware for Linux-host CI verification.

---

## 1. Pure-Simple Dynamic Vulkan Loader (`vk_compute.spl` & `sffi/dynamic.spl`)

### `src/lib/gc_async_mut/gpu/vulkan/vk_compute.spl`
- Demonstrates that Simple already drives Vulkan directly from `.spl` without any `rt_vulkan_*` Rust externs.
- Imports `spl_dlopen`, `spl_dlsym`, `spl_dlclose`, and `spl_wffi_call_i64` from `std.nogc_sync_mut.sffi.dynamic`, plus `bytes_from_raw` from `std.nogc_sync_mut.sffi.raw_bytes`.
- Declares `@unsafe extern fn spl_wffi_call_i64_with_bytes(...)` for copying host byte arrays into scratch memory (`SCRATCH_SIZE = 8192`, `OFF_PUSH = 6144`) via `memcpy`.
- Resolves `VK_DEVICE_FNS` (`vkCreateInstance`, `vkEnumeratePhysicalDevices`, `vkCreateDevice`, `vkGetDeviceQueue`, `vkCreateBuffer`, `vkCreateComputePipelines`, `vkQueueSubmit`, `vkWaitForFences`, etc.) via `spl_dlsym` and calls them using `spl_wffi_call_i64` with `VK_API_VERSION_1_1` (`4198400`).
- **Gap for Android:** `vk_loader_name(os: text)` (lines 95–100) only handles `"windows"` (`"vulkan-1.dll"`), `"macos"` (`"libvulkan.1.dylib"`), and default Linux (`"libvulkan.so.1"`). On Android (Bionic linker / NDK), the Vulkan loader soname is **`"libvulkan.so"`** (no `.1` suffix), and `vk_compute.spl` is compute-only (no `VK_KHR_surface`, `VK_KHR_android_surface`, or `VK_KHR_swapchain` entry points).

### `src/lib/nogc_sync_mut/sffi/dynamic.spl`
- Owns the dynamic library admission & WFFI dispatch ABI:
  - `spl_dlopen`, `spl_dlopen_checked`, `spl_dlsym`, `spl_dlsym_checked`, `spl_dlsym_process_checked`, `spl_dlclose`
  - `spl_wffi_call_i64`, `spl_wffi_call_i64_checked`, `spl_wffi_try_call_i64_out`
  - `spl_wffi_call_i64_with_bytes`, `spl_wffi_call_i64_into_bytes`
  - `rt_alloc`, `rt_free`, `rt_ptr_read_i64`, `rt_ptr_write_i64`, `bytes_zeroed`
  - Safe wrapper types `DynLib` and `DynI64FnSlot`
- Note (lines 168–172): bare sonames (without `/` or `\`) bypass `file_exists` and are handed directly to the OS dynamic linker (`dlopen`), which fits Android's `"libvulkan.so"` and Linux's `"libvulkan.so.1"` / Lavapipe ICD resolution.

---

## 2. Engine2D External Window Presentation Contract

### `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl`
- `VulkanBackend.init_external_window_present(kind: i64, display: i64, window: i64, width: i32, height: i32, vsync: bool) -> bool` (lines 966–981) adopts a caller-owned native window handle before Vulkan device selection:
  - Calls `vulkan_sffi_init_external_window_present(kind, display, window, width.to_i64(), height.to_i64(), vsync)`.
  - On success (`swapchain > 0`), calls `self.init(width, height)` and sets `self.presentation_swapchain = swapchain`, `self.presentation_mode = "window-swapchain"`.
- `Engine2D.create_vulkan_external_window_present` (`src/lib/gc_async_mut/gpu/engine2d/engine.spl:1986-2006`) exposes this factory on `Engine2D`.
- `vulkan_sffi_init_external_window_present` (`src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl:1353-1355`) forwards to `extern fn rt_vulkan_init_external_window_present(kind: i64, display: i64, window: i64, width: i64, height: i64, vsync: i64) -> i64` (line 33).

### External Surface Kind Contract (`ANDROID_EXTERNAL_SURFACE_KIND = 2`)
- Currently `kind = 1` is Xlib (`display = Display*`, `window = X11 Window`).
- For Android, `ANDROID_EXTERNAL_SURFACE_KIND = 2` denotes an `ANativeWindow*` handle passed in `window` (with `display = 0` unused).
- In the Rust seed runtime (`src/compiler_rust/runtime/src/vulkan_graphics_runtime_swapchain.rs:205-215, 288-297`), `rt_vulkan_init_external_window_present` is compiled only under `#[cfg(all(feature = "vulkan", target_os = "linux"))]` and rejects `kind != 1 || display == 0 || window <= 0`, returning `0` on Android or for `kind = 2`.
- Therefore, pure-Simple Android Vulkan WSI via `spl_dlopen("libvulkan.so")` avoids waiting on Rust seed runtime updates while honoring the same `ANDROID_EXTERNAL_SURFACE_KIND = 2` contract at the Simple boundary.

---

## 3. UI Core Contracts (`common/ui/*`)

### `src/lib/common/ui/widget.spl`
- `UIEvent` already models touch and IME composition primitives needed by mobile hosts:
  - `TouchPress(x: i32, y: i32)` (line 61)
  - `TouchMove(x: i32, y: i32)` (line 62)
  - `TouchRelease(x: i32, y: i32)` (line 63)
  - `Resize(width: i32, height: i32)` (line 52)
  - `CompositionUpdate(text: text)` (line 95)
  - `CompositionCommit(text: text)` (line 96)
- `UIState` / `UITree` / `WidgetNode` / `WidgetRect` are pure value-like types in `common.ui`.

### `src/lib/common/ui/form_factor.spl`
- `DeviceClass` (`Phone`, `Tablet`, `Desktop`) with `.to_wire()` (`"phone"`, `"tablet"`, `"desktop"`).
- `detect_device_class(platform, touch, shortest_side)` classifies touch platforms as `Tablet` when `shortest_side >= 600` and `Phone` otherwise.
- `FormFactorProfile` carries `scale_permille: i32` (`1000 = 1.0x`) for DPI-aware layout geometry (`compute_form_factor`).
- `min_touch_target(device, platform)` (lines 129–139) returns **`48`** (48dp minimum touch target) for non-Apple touch platforms (including `"android"`), vs `44` for `ios`/`ipados` and `32` for `Desktop`.
- `supports_hover` returns `false` for `Phone` and `Tablet`.

### `src/lib/common/ui/draw_ir_device_scale.spl`
- Provides integer device-pixel-ratio scaling (`k` integer multiplier) over `DrawIrComposition`, scaling geometry and length style props while re-rasterizing vector glyphs cleanly at `k`x CSS size — directly usable for Android `xxhdpi`/`xxxhdpi` (`density_dpi` 480/640) displays.

### `src/lib/common/ui/key_code.spl` & `src/lib/common/ui/host_input_event.spl`
- Canonical key-code space (`CANON_*`, Windows VK / W3C `keyCode` integer vocabulary) and `HostInputEvent` (`Pointer`, `Key`, `Resize`).
- `HostInputEvent` currently maps `UIEvent.TouchPress` / `TouchMove` / `TouchRelease` to `HostInputEvent.Pointer` (`host_input_from_ui_event`, lines 169–180), but lacks Android-specific multi-pointer IDs, pressure, window insets (status bar / nav bar / display cutout / IME bottom), display metrics, lifecycle states, and surface provenance.

### `src/lib/common/ui/screen_host.spl` & `src/lib/common/ui/backend.spl`
- `RenderBackend` (`common.ui.backend`): `UIState` + HTML-string backend trait (`init`, `shutdown`, `render`, `render_html`, `poll_event`, `supports_mouse`, `supports_color`, `supports_images`, `supports_touch`, `viewport_width`, `viewport_height`, `backend_name`).
- `ScreenHost` (`common.ui.screen_host`): newer DrawIrV3 presentation + `HostInputEvent` ingress trait (`host_name`, `size`, `present_scene`, `poll_input`, `shutdown`).
- Reference Vulkan host: `Screen2dVulkanHost` (`src/app/ui_showcase/hosts/host_2d_vulkan.spl`) implements `ScreenHost` alongside `present_composition` and `present_retained_idle` over `Engine2D.create_with_backend_fast(w, h, "vulkan")`, producing verifiable `device_readback` receipts.

---

## 4. Rust Seed Runtime Vulkan Gaps (`src/compiler_rust/runtime/src/vulkan/`)

Inspection of the Rust seed runtime confirms three structural gaps blocking Android Vulkan surfaces if relying on the Rust runtime alone:
1. **Missing `VK_KHR_android_surface` in `instance.rs` (`src/compiler_rust/runtime/src/vulkan/instance.rs:176-211`):**
   - Instance creation enables `VK_KHR_surface`, `VK_EXT_headless_surface`, and per-OS extensions for `windows` (`win32_surface`), `linux` (`wayland_surface` / `xlib_surface`), and `macos` (`metal_surface`). There is no `#[cfg(target_os = "android")]` branch and no `ash::khr::android_surface::NAME`.
2. **Missing Android `Surface` constructor in `surface.rs` (`src/compiler_rust/runtime/src/vulkan/surface.rs:16-42`):**
   - `Surface` only implements `new_xlib` (`#[cfg(target_os = "linux")]`), `new_headless` (`VK_EXT_headless_surface`), and `from_handle`. There is no `new_android` wrapping `vkCreateAndroidSurfaceKHR` (`VkAndroidSurfaceCreateInfoKHR` with `sType = 1000008000`, `VK_STRUCTURE_TYPE_ANDROID_SURFACE_CREATE_INFO_KHR`).
3. **Hardcoded `OPAQUE` composite alpha in `swapchain.rs` (`src/compiler_rust/runtime/src/vulkan/swapchain.rs:390, 904-907`):**
   - `VulkanSwapchain` hardcodes `.composite_alpha(vk::CompositeAlphaFlagsKHR::OPAQUE)` without querying `capabilities.supported_composite_alpha`. On Android SurfaceFlinger devices, `OPAQUE` is frequently unsupported (`supported_composite_alpha` often advertises `INHERIT` or `PRE_MULTIPLIED`), so swapchain creation must select from `OPAQUE` -> `INHERIT` -> `PRE_MULTIPLIED` -> `POST_MULTIPLIED` based on `supportedCompositeAlpha`.

---

## 5. Summary of Design Implications

1. Pure contracts for Android surface descriptors, lifecycle events, window insets, display metrics, multi-touch points, IME events, and provenance belong in `src/lib/common/ui/android/` with **zero** I/O, SFFI, `compiler.*`, `os.*`, or `std.gc_async_mut.*` dependencies.
2. Pure-Simple Vulkan WSI/swapchain loading via `spl_dlopen("libvulkan.so")` (`nogc_sync_mut/gpu/vulkan_android`) bypasses the Rust seed runtime's missing `VK_KHR_android_surface` and hardcoded `OPAQUE` composite-alpha limit, while supporting `VK_EXT_headless_surface` (Lavapipe) and simulated surfaces for deterministic Linux-host CI testing.
3. The `Engine2D` / `DrawIR` host (`gc_async_mut/ui/android_vulkan_host`) and `app/ui.android_vulkan` shell can integrate cleanly with `ScreenHost`, `RenderBackend`, `FormFactorProfile` (48dp minimum touch targets), and `draw_ir_device_scale`.
