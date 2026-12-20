<!-- codex-design -->
# Agent Tasks: Android Pure-Simple GUI on Vulkan (Parallel Carbon Lanes)

**Status:** Wave 0 active / 2026-11-29.  
**Research:** `doc/01_research/local/android_pure_simple_vulkan_gui.md`.  
**Architecture:** `doc/04_architecture/android_pure_simple_vulkan_gui.md`.

## 1. Coordination Rules

- **Isolated worktrees:** Every implementation lane works in an isolated worktree branched from `origin/release/1.0.0` and lands via `work/<topic>` PRs (`--base release/1.0.0`); never commit or push directly to `main` or `release/*`.
- **Merge owner:** Parent coordinator / root agent owns conflict resolution and PR merge ordering (`AND-W0` -> `AND-L1`/`AND-L2`/`AND-L3` -> `AND-L4`).
- **Final independent reviewer:** Normal/highest-capability reviewer (distinct from lane implementer) verifies all diffs, layering constraints, `sh scripts/audit/direct-env-runtime-guard.shs`, and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
- **Ownership tags:** `and-vk:<lane>:<step>`. One lane claims a tag before editing; zero overlapping file writes across parallel lanes.
- **Layering enforcement (mandatory):**
  - `src/lib/common/ui/android/*` MUST have ZERO I/O, ZERO SFFI/`extern fn`, ZERO `use compiler.`, ZERO `use os.`, ZERO `use std.gc_async_mut.` imports.
  - `src/lib/nogc_sync_mut/gpu/vulkan_android/*` MUST NOT import `gc_async_mut.*`, `compiler.*`, or `app.*`.
  - `src/lib/gc_async_mut/ui/android_vulkan_host/*` MUST NOT import `app.*` or `compiler.*`.
  - Every new `.spl` file exposing `pub fn` with primitive types MUST carry `#![allow(primitive_api)] # <reason>` at the top.
- **Lower-model sidecar policy:** **N/A** for `AND-W0` (frozen ABI/contracts) and `AND-L1` (raw WSI C-struct byte packing + `spl_wffi_call_i64` boundary); optional lower-model sidecar drafts permitted only for repetitive unit-test expansion in `AND-L2`/`AND-L4` after normal/highest-capability review.
- **Stop guard:** Verify each acceptance criterion at most once per session (max 6 verify/fix cycles total, max 3 per lane).

## 2. Frozen Shared Interfaces & Helpers (Wave 0 Freeze)

`AND-W0` freezes these exact symbols in `src/lib/common/ui/android/types.spl` (re-exported by `src/lib/common/ui/android/__init__.spl`) before `AND-L1`/`AND-L2`/`AND-L3` start:

1. **Constants:**
   - `ANDROID_EXTERNAL_SURFACE_KIND: i64 = 2` (matches `VulkanBackend.init_external_window_present(kind, display, window, width, height, vsync)`)
   - `VK_STRUCTURE_TYPE_ANDROID_SURFACE_CREATE_INFO_KHR: i64 = 1000008000`
2. **Surface, Lifecycle, Insets & Display Contracts:**
   - `AndroidSurfaceRotation`: `Rot0`, `Rot90`, `Rot180`, `Rot270`
   - `AndroidSurfaceDescriptor`: `native_window_handle: i64`, `width: i64`, `height: i64`, `rotation: AndroidSurfaceRotation`, `format_hint: text`, `valid: bool`
   - `AndroidLifecycleState`: `Uninitialized`, `Created`, `Started`, `Resumed`, `Paused`, `Stopped`, `Destroyed`
   - `AndroidDisplayMetrics`: `width_px: i64`, `height_px: i64`, `density_dpi: i64`, `refresh_hz: i64`
   - `AndroidWindowInsets`: `top: i64`, `bottom: i64`, `left: i64`, `right: i64`, `ime_bottom: i64`, `cutout_top: i64`
   - `AndroidLifecycleEvent`: `OnCreate`, `OnStart`, `OnResume`, `OnPause`, `OnStop`, `OnDestroy`, `OnSurfaceCreated(window: i64, width: i64, height: i64)`, `OnSurfaceChanged(width: i64, height: i64, rotation: AndroidSurfaceRotation)`, `OnSurfaceDestroyed`, `OnTrimMemory(level: i64)`, `OnBackPressed`, `OnConfigurationChanged(metrics: AndroidDisplayMetrics)`
3. **Input, IME & Provenance Contracts:**
   - `AndroidMotionAction`: `Down`, `Up`, `Move`, `Cancel`, `PointerDown`, `PointerUp`
   - `AndroidTouchPoint`: `pointer_id: i64`, `x: i64`, `y: i64`, `pressure_permille: i64`
   - `AndroidImeEvent`: `Show`, `Hide`, `Preedit(text_val: text)`, `Commit(text_val: text)`, `DeleteSurrounding(before: i64, after: i64)`, `EditorAction(action_code: i64)`
   - `AndroidSurfaceProvenance`: `AndroidVulkanSwapchain`, `HeadlessLavapipeSwapchain`, `SimulatedSurface`
4. **Pure Constructors & Helpers:**
   - `android_surface_descriptor_new(native_window_handle: i64, width: i64, height: i64, rotation: AndroidSurfaceRotation, format_hint: text) -> AndroidSurfaceDescriptor`
   - `android_window_insets_zero() -> AndroidWindowInsets`
   - `android_display_metrics_default() -> AndroidDisplayMetrics`
   - `android_provenance_label(provenance: AndroidSurfaceProvenance) -> text`
   - `android_rotation_degrees(rotation: AndroidSurfaceRotation) -> i64`
5. **SSpec Frozen `step("...")` & Checker Helpers (for `AND-L4`):**
   - Steps: `"verify android pure contracts and layering"`, `"verify pure-simple vulkan wsi struct packing and alpha fallback"`, `"verify headless lavapipe or simulated swapchain present"`, `"verify engine2d drawir lifecycle insets and touch-ime translation"`, `"verify android vulkan app shell parity on linux host"`
   - Checkers: `check_android_contracts_pure`, `check_vulkan_android_wsi_abi`, `check_android_host_lifecycle_and_insets`, `check_android_shell_headless_present`
   - Unimplemented SSpec checkers must fail immediately with `fail("android vulkan gui oracle not implemented")`.

## 3. Parallel Carbon Lanes & Strict File Ownership

### Wave 0 — Docs + Pure `common/ui/android` Contracts

| Lane ID | Owner / Role | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Deliverables & Gate |
|---|---|---|---|---|
| `AND-W0` | Wave 0 / Docs & Pure Contracts | `doc/01_research/local/android_pure_simple_vulkan_gui.md`, `doc/04_architecture/android_pure_simple_vulkan_gui.md`, `doc/03_plan/agent_tasks/android_pure_simple_vulkan_gui_carbon.md`, `src/lib/common/ui/android/types.spl`, `src/lib/common/ui/android/__init__.spl`, `test/01_unit/lib/common/ui/android/types_spec.spl` | `N/A` | Zero `compiler.`/`os.`/`std.gc_async_mut.`/SFFI imports; `types_spec.spl` passes; guards pass |

### Wave 1 — Parallel Implementation Lanes (Unblocked After `AND-W0` Merges)

| Lane ID | Layer Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Gate |
|---|---|---|---|---|
| `AND-L1` | Layer 2: Pure-Simple Vulkan Android WSI | `src/lib/nogc_sync_mut/gpu/vulkan_android/__init__.spl`, `src/lib/nogc_sync_mut/gpu/vulkan_android/wsi_loader.spl`, `src/lib/nogc_sync_mut/gpu/vulkan_android/surface_khr.spl`, `src/lib/nogc_sync_mut/gpu/vulkan_android/swapchain.spl`, `test/01_unit/lib/nogc_sync_mut/gpu/vulkan_android/wsi_spec.spl` | `N/A` | `spl_dlopen("libvulkan.so")` / Linux `"libvulkan.so.1"` loader resolution, `VkAndroidSurfaceCreateInfoKHR` (`sType=1000008000`) packing, `OPAQUE -> INHERIT` composite-alpha selection, headless Lavapipe/simulated swapchain tests pass |
| `AND-L2` | Layer 3: Engine2D / DrawIR Host | `src/lib/gc_async_mut/ui/android_vulkan_host/__init__.spl`, `src/lib/gc_async_mut/ui/android_vulkan_host/lifecycle.spl`, `src/lib/gc_async_mut/ui/android_vulkan_host/insets_scale.spl`, `src/lib/gc_async_mut/ui/android_vulkan_host/input_ime.spl`, `src/lib/gc_async_mut/ui/android_vulkan_host/host.spl`, `test/01_unit/lib/gc_async_mut/ui/android_vulkan_host/host_spec.spl` | `N/A` (test expansion reviewable) | `ScreenHost` impl, `ANDROID_EXTERNAL_SURFACE_KIND = 2` routing, 48dp `FormFactorProfile` + `draw_ir_device_scale`, lifecycle pause/resume gating, touch + IME translation tests pass |
| `AND-L3` | Layer 4: App Shell + NDK Native Bridge | `src/app/ui.android_vulkan/__init__.spl`, `src/app/ui.android_vulkan/main.spl`, `src/app/ui.android_vulkan/backend.spl`, `src/app/ui.android_vulkan/ndk_bridge.spl`, `src/app/ui.android_vulkan/native/android_ndk_bridge.c`, `test/01_unit/app/ui_android_vulkan/shell_spec.spl` | `N/A` | `RenderBackend` + `ScreenHost` shell, C-ABI NDK callbacks (`ANativeWindow*`, `AInputEvent`, insets, config), Linux-host simulated shell tests pass |

### Wave 2 — Integration & Linux-Host Headless CI Verification

| Lane ID | Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Gate |
|---|---|---|---|---|
| `AND-L4` | Integration, System SSpec & CI Matrix | `test/02_integration/app/ui_android_vulkan/headless_vulkan_gui_spec.spl`, `test/03_system/app/ui_android_vulkan/feature/android_pure_simple_vulkan_gui_spec.spl`, `doc/03_plan/sys_test/android_pure_simple_vulkan_gui.md`, `doc/06_spec/03_system/app/ui_android_vulkan/feature/android_pure_simple_vulkan_gui_spec.md` | Optional test-case draft (requires highest-capability review) | Full Linux-host CI passes without physical Android device (`HeadlessLavapipeSwapchain` when ICD present + `SimulatedSurface` mandatory), `direct-env-runtime-guard.shs` clean, zero `.spl` under `doc/06_spec` |

## 4. Linux-Host CI Verification Without a Physical Android Device

1. **Contract & Layout Checks (Always Run):** `common/ui/android` unit specs, `vulkan_android` C-struct packing & alpha-fallback unit specs, `android_vulkan_host` lifecycle/insets/DPI/touch/IME unit specs, and `ui.android_vulkan` shell specs run directly under `bin/simple test` on Linux hosts with `AndroidSurfaceProvenance.SimulatedSurface`.
2. **Headless Vulkan ICD Check (When Lavapipe/Vulkan Present):** On Linux CI runners with `libvulkan.so.1` + Mesa Lavapipe (`VK_EXT_headless_surface`), `AND-L1` and `AND-L4` exercise real `spl_dlopen` instance/device/swapchain/present and Engine2D framebuffer readback under `AndroidSurfaceProvenance.HeadlessLavapipeSwapchain`.
3. **Device-Only Probe Guard:** Any check requiring `ANativeWindow*` (`AndroidSurfaceProvenance.AndroidVulkanSwapchain`) is guarded behind an explicit NDK/device environment check and never blocks Linux-host CI; the `VK_KHR_android_surface` struct layout and dispatch path remain verified by unit assertions on Linux.

## 5. Merge Order

1. `AND-W0` merges first to `release/1.0.0` (docs + frozen `common/ui/android` contracts + `types_spec.spl`).
2. `AND-L1`, `AND-L2`, and `AND-L3` fan out in parallel against frozen `AND-W0` interfaces (rebased if needed on merge).
3. `AND-L4` lands after `AND-L1` + `AND-L2` + `AND-L3` merge, wiring integration + system SSpec verification and generating the manual under `doc/06_spec/`.
