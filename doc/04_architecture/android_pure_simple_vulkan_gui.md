# Architecture: Android Pure-Simple GUI on Vulkan (MDSOC 4-Layer Stack)

**Status:** Approved Wave 0 Architecture
**Research:** `doc/01_research/local/android_pure_simple_vulkan_gui.md`
**Execution Plan:** `doc/03_plan/agent_tasks/android_pure_simple_vulkan_gui_carbon.md`

---

## 1. Architectural Principles

1. **MDSOC Strict Layering:** Dependencies flow strictly downward from `app/` -> `gc_async_mut/` -> `nogc_sync_mut/` -> `common/`. Lower layers never import higher layers.
2. **Pure-Simple Vulkan WSI Ownership:** Vulkan instance/surface/swapchain setup uses `std.nogc_sync_mut.sffi.dynamic` (`spl_dlopen`, `spl_dlsym`, `spl_wffi_call_i64`) directly against `libvulkan.so` on Android (and `libvulkan.so.1` / Mesa Lavapipe or simulated surfaces in Linux CI), avoiding dependence on Rust seed `ash` surface extensions.
3. **Host-Testable Without Physical Android Devices:** Every layer exposes deterministic test seams (`AndroidVulkanSwapchain`, `HeadlessLavapipeSwapchain`, `SimulatedSurface`) so Linux CI exercises contract math, lifecycle state machines, WSI struct packing, composite-alpha fallback, DrawIR scaling, touch/IME dispatch, and headless swapchain rendering without an Android emulator or device.
4. **External Surface Kind Parity:** `ANDROID_EXTERNAL_SURFACE_KIND = 2` matches the `VulkanBackend.init_external_window_present(kind, display, window, width, height, vsync)` contract (`kind = 1` Xlib, `kind = 2` Android `ANativeWindow*` with `display = 0`).

---

## 2. Four-Layer MDSOC Stack

```
+-------------------------------------------------------------------+
| Layer 4: src/app/ui.android_vulkan/                               |
|   - App shell (ScreenHost + RenderBackend adapters)               |
|   - Minimal Android NDK C-ABI bridge (ANativeWindow*, AInputEvent)|
|   - Linux-host headless runner & fixture smoke harness            |
+-------------------------------------------------------------------+
                                  |
                                  v
+-------------------------------------------------------------------+
| Layer 3: src/lib/gc_async_mut/ui/android_vulkan_host/             |
|   - Engine2D / DrawIR surface host                                |
|   - Lifecycle state machine (Created/Resumed/Paused/Destroyed)    |
|   - Safe-area insets & FormFactorProfile (48dp touch, DPI scale)  |
|   - Multi-touch -> UIEvent / HostInputEvent + IME bridge          |
+-------------------------------------------------------------------+
                                  |
                                  v
+-------------------------------------------------------------------+
| Layer 2: src/lib/nogc_sync_mut/gpu/vulkan_android/                |
|   - Pure-Simple spl_dlopen("libvulkan.so") WSI loader             |
|   - VkAndroidSurfaceCreateInfoKHR (sType = 1000008000) packing    |
|   - Composite alpha fallback (OPAQUE -> INHERIT -> PRE_MULT)      |
|   - Swapchain create / acquire / present / OUT_OF_DATE recreation |
|   - Headless Lavapipe (VK_EXT_headless_surface) CI WSI backend    |
+-------------------------------------------------------------------+
                                  |
                                  v
+-------------------------------------------------------------------+
| Layer 1: src/lib/common/ui/android/                               |
|   - Pure contracts ONLY (ZERO I/O, ZERO SFFI, ZERO std.gc_async_mut)|
|   - Surface descriptor, rotation, provenance, lifecycle, insets,  |
|     display metrics, motion action, touch point, IME event        |
+-------------------------------------------------------------------+
```

---

## 3. Layer Responsibilities & Boundary Contracts

### Layer 1: `src/lib/common/ui/android/` (Pure Contracts)
- **Allowed imports:** `common.*` pure modules only (zero `extern fn`, zero I/O, zero `compiler.*`, zero `os.*`, zero `std.gc_async_mut.*`).
- **Files:** `types.spl`, `__init__.spl` (plus future pure state/layout helpers such as `lifecycle.spl` or `insets.spl` if needed in Wave 1).
- **Frozen Symbols:**
  - `ANDROID_EXTERNAL_SURFACE_KIND = 2`
  - `VK_STRUCTURE_TYPE_ANDROID_SURFACE_CREATE_INFO_KHR = 1000008000`
  - `AndroidSurfaceRotation` (`Rot0`, `Rot90`, `Rot180`, `Rot270`)
  - `AndroidSurfaceDescriptor` (`native_window_handle`, `width`, `height`, `rotation`, `format_hint`, `valid`)
  - `AndroidLifecycleState` (`Uninitialized`, `Created`, `Started`, `Resumed`, `Paused`, `Stopped`, `Destroyed`)
  - `AndroidLifecycleEvent` (`OnCreate` .. `OnConfigurationChanged(metrics: AndroidDisplayMetrics)`)
  - `AndroidWindowInsets` (`top`, `bottom`, `left`, `right`, `ime_bottom`, `cutout_top`)
  - `AndroidDisplayMetrics` (`width_px`, `height_px`, `density_dpi`, `refresh_hz`)
  - `AndroidMotionAction` (`Down`, `Up`, `Move`, `Cancel`, `PointerDown`, `PointerUp`)
  - `AndroidTouchPoint` (`pointer_id`, `x`, `y`, `pressure_permille`)
  - `AndroidImeEvent` (`Show`, `Hide`, `Preedit`, `Commit`, `DeleteSurrounding`, `EditorAction`)
  - `AndroidSurfaceProvenance` (`AndroidVulkanSwapchain`, `HeadlessLavapipeSwapchain`, `SimulatedSurface`)

### Layer 2: `src/lib/nogc_sync_mut/gpu/vulkan_android/` (Pure-Simple WSI & Swapchain)
- **Imports:** `common.ui.android.*`, `std.nogc_sync_mut.sffi.dynamic.*`, `std.nogc_sync_mut.sffi.raw_bytes.*`.
- **Responsibilities:**
  1. **Dynamic Loader Resolution:** Load `"libvulkan.so"` on Android (`target_os == "android"`), `"libvulkan.so.1"` on Linux host CI (`HeadlessLavapipeSwapchain`).
  2. **Instance & Surface Creation:**
     - Android mode: enable `VK_KHR_surface` + `VK_KHR_android_surface`; pack `VkAndroidSurfaceCreateInfoKHR` (`sType = 1000008000`, `pNext = 0`, `flags = 0`, `window = descriptor.native_window_handle`) in scratch memory and invoke `vkCreateAndroidSurfaceKHR`.
     - Linux CI mode: enable `VK_KHR_surface` + `VK_EXT_headless_surface` via `vkCreateHeadlessSurfaceEXT`, or return explicit simulated swapchain handles for `SimulatedSurface` unit tests.
  3. **Surface Capabilities & Composite Alpha Selection:**
     - Query `vkGetPhysicalDeviceSurfaceCapabilitiesKHR`.
     - Select `compositeAlpha` with Android-safe fallback order: `VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR` (0x01) if supported, else `VK_COMPOSITE_ALPHA_INHERIT_BIT_KHR` (0x08), else `VK_COMPOSITE_ALPHA_PRE_MULTIPLIED_BIT_KHR` (0x02), else `VK_COMPOSITE_ALPHA_POST_MULTIPLIED_BIT_KHR` (0x04).
     - Respect `currentTransform` (`preTransform`) and clamp `imageExtent` against `minImageExtent` / `maxImageExtent`.
  4. **Swapchain Lifecycle:**
     - `vkCreateSwapchainKHR`, `vkGetSwapchainImagesKHR`, `vkAcquireNextImageKHR`, `vkQueuePresentKHR`, `vkDestroySwapchainKHR`, `vkDestroySurfaceKHR`.
     - Handle `VK_ERROR_OUT_OF_DATE_KHR` (`-1000001004`) and `VK_SUBOPTIMAL_KHR` (`1000001003`) on rotation/resize by triggering swapchain recreation with `oldSwapchain`.
  5. **Framebuffer Blit/Copy:** Copy/blit Engine2D ARGB/RGBA storage buffer into the acquired swapchain image with explicit image memory barriers (`UNDEFINED -> TRANSFER_DST_OPTIMAL -> PRESENT_SRC_KHR`).

### Layer 3: `src/lib/gc_async_mut/ui/android_vulkan_host/` (Engine2D & DrawIR Host)
- **Imports:** `common.ui.*`, `common.ui.android.*`, `nogc_sync_mut.gpu.vulkan_android.*`, `std.gc_async_mut.gpu.engine2d.*`.
- **Responsibilities:**
  1. **Lifecycle & Surface Gating:** Maintain `AndroidLifecycleState`; suspend frame submission while `Paused` / `Stopped` / `Destroyed` or when surface is lost (`OnSurfaceDestroyed`), and resume cleanly on `OnSurfaceCreated` / `OnSurfaceChanged`.
  2. **DPI, Form Factor & Insets Layout:**
     - Convert `AndroidDisplayMetrics` (`density_dpi`) into `scale_permille` (`density_dpi * 1000 / 160`) and `FormFactorProfile` (`compute_form_factor(viewport, "android", true, scale_permille)`), enforcing `min_touch_target` = `48` dp.
     - Apply `draw_ir_device_scale` integer scaling (`k`) to `DrawIrComposition` when rendering crisp vector UI at device resolution.
     - Apply `AndroidWindowInsets` (`top`, `bottom`, `left`, `right`, `ime_bottom`, `cutout_top`) as safe-area padding so interactive widgets never sit under status bars, cutouts, or the soft keyboard.
  3. **Input & IME Translation:**
     - Translate `AndroidMotionAction` + `AndroidTouchPoint` streams into `UIEvent.TouchPress` / `TouchMove` / `TouchRelease` and `HostInputEvent.Pointer`.
     - Translate Android hardware/soft key events into `common.ui.key_code` (`CANON_*`) and `HostInputEvent.Key`.
     - Translate `AndroidImeEvent` (`Preedit`, `Commit`, `DeleteSurrounding`, `EditorAction`) into `UIEvent.CompositionUpdate` / `CompositionCommit` and focused text-edit actions.
  4. **ScreenHost Implementation:** Implement `common.ui.screen_host.ScreenHost` (`host_name() -> "android-vulkan"`) and a `present_composition` path matching `Screen2dVulkanHost` receipt guarantees, recording `AndroidSurfaceProvenance` on every frame.

### Layer 4: `src/app/ui.android_vulkan/` (Shell & NDK Bridge)
- **Imports:** `common.ui.*`, `common.ui.android.*`, `gc_async_mut.ui.android_vulkan_host.*`.
- **Responsibilities:**
  1. **Application Shell:** Provide `RenderBackend` and `ScreenHost` entrypoints (`main.spl`, `shell.spl`, `backend.spl`) driving the shared UI reducer and Engine2D DrawIR pipeline.
  2. **Minimal C-ABI NDK Bridge:** Tiny C shim (`android_ndk_bridge.c`) forwarding `ANativeActivity` / `android_main` `ALooper` callbacks (`APP_CMD_INIT_WINDOW` -> `OnSurfaceCreated` with `ANativeWindow*`, `APP_CMD_TERM_WINDOW` -> `OnSurfaceDestroyed`, `AInputEvent` touch/key -> `AndroidTouchPoint`/key, `ARect` insets, `AConfiguration` DPI/rotation) into Simple C-ABI exports (`spl_android_on_lifecycle`, `spl_android_on_touch`, `spl_android_on_ime`, `spl_android_tick_frame`).
  3. **Headless Linux CI Harness:** Drive the exact same Layer 3 + Layer 4 shell using `HeadlessLavapipeSwapchain` (when Mesa Lavapipe ICD is present) and `SimulatedSurface` (always available) so CI validates surface creation, rotation resize, lifecycle pause/resume, insets, touch, and IME without an Android device.

---

## 4. Verification Strategy (Linux Host CI Without Android Hardware)

| Provenance | Execution Environment | What It Proves |
|---|---|---|
| `SimulatedSurface` | Every Linux/macOS/Windows CI runner | Pure contracts (`common/ui/android`), lifecycle FSM, insets/DPI math, touch/IME translation, WSI struct packing (`sType = 1000008000`), composite-alpha fallback table, out-of-date swapchain state machine |
| `HeadlessLavapipeSwapchain` | Linux host with `libvulkan.so.1` + Mesa Lavapipe (`VK_EXT_headless_surface`) | Real `spl_dlopen` + `vkCreateInstance` + `vkCreateHeadlessSurfaceEXT` + `vkCreateSwapchainKHR` + `vkAcquireNextImageKHR` + Engine2D GPU framebuffer present + pixel readback |
| `AndroidVulkanSwapchain` | Android NDK / device / emulator | Real `libvulkan.so` + `VK_KHR_android_surface` (`ANativeWindow*`) + SurfaceFlinger `INHERIT` composite alpha + NDK `ALooper` bridge |
