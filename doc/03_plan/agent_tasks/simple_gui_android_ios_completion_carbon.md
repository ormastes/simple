<!-- carbon-plan -->
# Agent Tasks: Simple GUI Android & iOS Completion (MDSOC+ Carbon Wave Plan)

**Status:** Wave 0 active (`MOB-W0`) / 2026-11-29
**Master Plan:** [`doc/03_plan/platform/mobile/simple_gui_android_ios_completion_plan.md`](../platform/mobile/simple_gui_android_ios_completion_plan.md)
**Companion Android Vulkan Carbon Plan:** [`doc/03_plan/agent_tasks/android_pure_simple_vulkan_gui_carbon.md`](android_pure_simple_vulkan_gui_carbon.md)
**Companion Tauri Mobile Plan:** [`doc/03_plan/platform/mobile/tauri2_mobile_production_plan.md`](../platform/mobile/tauri2_mobile_production_plan.md)

---

## 1. Coordination & Carbon Wave Rules

1. **Isolated Worktrees Only:** Every lane works in an isolated git worktree branched from `origin/release/1.0.0` (`work/mobile-gui-<lane>-<date>`) and lands via a non-draft PR targeting `release/1.0.0`. Never commit or push directly to `main` or `release/*`, and never touch concurrent sessions' dirty files.
2. **Merge Owner:** Parent coordinator owns conflict resolution, wave barrier gating, and PR merge ordering (`MOB-W0` -> `MOB-L1`..`MOB-L5` -> `MOB-L6`).
3. **Final Independent Reviewer:** Normal/highest-capability reviewer (distinct from lane implementer) reviews `gh pr diff`, layering invariants, `sh scripts/audit/direct-env-runtime-guard.shs --working/--staged`, and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
4. **MDSOC+ Layering Invariants:**
   - `src/lib/common/ui/embedded_runtime.spl` and `src/lib/common/ui/ios/types.spl` MUST have ZERO I/O, ZERO SFFI/`extern fn`, ZERO `compiler.*`, ZERO `os.*`, and ZERO `std.gc_async_mut.*` imports.
   - `src/lib/nogc_sync_mut/**` MUST NOT import `gc_async_mut.*`, `compiler.*`, or `app.*`.
   - `src/lib/gc_async_mut/**` MUST NOT import `app.*` or `compiler.*`.
   - Every new `.spl` file exposing `pub fn` with primitive types MUST carry `#![allow(primitive_api)] # <reason>` at the top.
5. **Lower-Model Sidecar Policy:** **N/A** for `MOB-W0` (frozen ABI/contracts), `MOB-L1` (embedded C ABI & SFFI), and `MOB-L2` (iOS Metal runtime/UIKit surface bridge). Optional lower-model sidecar drafts permitted only for repetitive unit-test expansion in `MOB-L3`/`MOB-L4`/`MOB-L6` after highest-capability review.
6. **Stop Guard:** Verify each acceptance criterion at most once per session (max 6 verify/fix cycles total, max 3 per lane).

---

## 2. Continuity With Existing Android Vulkan Carbon Lanes (`AND-*`)

The Android Pure-Simple Vulkan stack (`AND-W0`..`AND-L4`) is an already-active prerequisite stream on `release/1.0.0`. Mobile completion lanes (`MOB-*`) link directly to `AND-*` with **zero overlapping file ownership**:

| Android Lane | PR / Status on `release/1.0.0` | Scope | Mobile Linkage |
|---|---|---|---|
| `AND-W0` | PR `#12607` (MERGED) | `common/ui/android/types.spl`, `__init__.spl`, research + arch + Carbon docs | Provides `ANDROID_EXTERNAL_SURFACE_KIND = 2`, lifecycle/insets/touch/IME/provenance contracts |
| `AND-L1` | PR `#12615` (MERGED) | `common/ui/android/{lifecycle,insets,input}.spl` pure FSM/math/IME modules | Consumed by `MOB-L3`/`MOB-L5` for adaptive Android safe areas, touch & IME |
| `AND-L2` | PR `#12614` (OPEN) | `nogc_sync_mut/gpu/vulkan_android/*` WSI loader, `VkAndroidSurfaceCreateInfoKHR`, swapchain | Provides Pure-Simple Vulkan WSI for `MOB-L6` Android native lane |
| `AND-L3` | PR `#12618` (OPEN) | `gc_async_mut/ui/android_vulkan_host/*` Engine2D/DrawIR host + lifecycle/input bridge | Consumed by `MOB-L4`/`MOB-L6` for Android Engine2D presentation |
| `AND-L4` | Planned (after `AND-L2` + `AND-L3` merge) | `app/ui.android_vulkan/*` + integration/SSpec verification (`test/02_integration/app/ui_android_vulkan/`, `test/03_system/app/ui_android_vulkan/`) | Integrates with `MOB-L1` (`EmbeddedApplication`) and `MOB-L6` 4-lane parity |

`MOB-*` lanes MUST NOT edit any `AND-*` exclusive files (`src/lib/common/ui/android/*`, `src/lib/nogc_sync_mut/gpu/vulkan_android/*`, `src/lib/gc_async_mut/ui/android_vulkan_host/*`, `src/app/ui.android_vulkan/*`).

---

## 3. Roadmap Phase (`P0`–`P9`) to Carbon Lane Mapping

| Phase | Roadmap Work (Master Plan §11) | Primary Lane(s) | Dependency Barrier |
|---|---|---|---|
| **P0** | Rebuild existing mobile packages & reproduce Tauri/Render parity evidence (confirm `parse_ui_to_tree` fix in bundled mobile runtime) | `MOB-L3`, `MOB-L6` | `MOB-W0` merged; macOS/Android SDK runner for device/sim rebuild |
| **P1** | Introduce shared embeddable Simple runtime (`EmbeddedApplication` trait + versioned C ABI) | `MOB-W0` (contracts) -> `MOB-L1` (C ABI & SFFI bridge) | `MOB-W0` freezes `embedded_runtime.spl` |
| **P2** | Complete Tauri 2 in-process execution on Android & iOS (`tools/tauri-shell/src-tauri/src/lib.rs:1623–1686`, `project.yml:73` signed/unsigned split) | `MOB-L3` | `MOB-L1` embedded runtime C ABI merged |
| **P3** | Implement Android/iOS SOSIX hosting, lifecycle, `is_ios()`/`is_android()` platform detection, safe-area & scene phase hosting | `MOB-W0` (platform predicates & iOS types) -> `MOB-L2` / `MOB-L3` | `MOB-W0` merged; Android side reuses `AND-L1`/`AND-L3` |
| **P4** | Complete Pure Simple Vulkan (Android via `AND-L2..L4`) and Metal (iOS `backend_metal.spl:311,423`, `MTKView`/`CAMetalLayer` UIKit host) surface presentation | `AND-L2..L4` (Android), `MOB-L2` (iOS Metal + UIKit surface) | `MOB-W0` (`is_apple_metal_platform()`, `IOS_EXTERNAL_SURFACE_KIND = 3`), `MOB-L1` |
| **P5** | Complete mobile widgets, touch, IME, gestures, high-DPI, keyboard avoidance, back stack, accessibility (`FormFactorProfile`, `adaptive_scaffold.spl`, `ios/` + `android/`) | `MOB-L5` | `MOB-W0`, `AND-L1` |
| **P6** | Complete unified `simple package` CLI (`--target android|ios --gui tauri|native --gpu vulkan|metal --release`), SDN manifest, NDK r28+ 16KB ELF alignment, Xcode 26+ signing | `MOB-L4` | `MOB-W0`, `MOB-L1` |
| **P7** | Complete WASM mobile runtime native surface host & store-compliant execution mode wiring | `MOB-L5` (WASM host contracts) + `MOB-L4` (packaging closure) | `MOB-L1` |
| **P8** | Complete A2UI integration across Tauri, Pure Simple Vulkan/Metal, and WASM mobile backends | `MOB-L5` | `MOB-L2`, `MOB-L3`, `AND-L3` |
| **P9** | Performance, memory (<50 MB baseline, <1s cold start, 0 full-screen readback, VSync/idle suspension, frame-arena reuse) & 4-lane verification matrix | `MOB-L6` | All `MOB-L1`..`MOB-L5` and `AND-L4` merged |

---

## 4. Wave Decomposition & Strict Disjoint File Ownership

### Wave 0 — Documentation & Frozen Pure Contracts (`MOB-W0`)

| Lane ID | Role | Exclusive Owned Files | Sidecars | Gate |
|---|---|---|---|---|
| `MOB-W0` | Docs & Pure Contracts | `doc/03_plan/platform/mobile/simple_gui_android_ios_completion_plan.md`, `doc/03_plan/agent_tasks/simple_gui_android_ios_completion_carbon.md`, `src/lib/common/ui/embedded_runtime.spl`, `src/lib/common/ui/ios/types.spl`, `src/lib/nogc_sync_mut/env/platform.spl`, `src/lib/nogc_async_mut/env/platform.spl`, `test/01_unit/lib/common/ui/embedded_runtime_spec.spl`, `test/01_unit/lib/common/ui/ios/types_spec.spl` | `N/A` | Zero `compiler.`/`os.`/`std.gc_async_mut.`/SFFI imports in `common/ui`; `bin/simple test` + `bin/simple check` + guards pass |

#### Frozen Wave 0 Contracts (Freeze Before Wave 1)

1. `src/lib/common/ui/embedded_runtime.spl`:
   - `EMBEDDED_RUNTIME_ABI_VERSION: i64 = 1`
   - Enums: `EmbeddedExecutionMode` (`SubprocessInterpreter`, `InProcessInterpreter`, `AotCompiled`, `WasmInterpreter`), `MobilePlatformTarget` (`Android`, `Ios`, `Desktop`, `SimpleOs`), `MobileGuiBackendKind` (`TauriWebView`, `PureSimpleVulkan`, `PureSimpleMetal`, `PureSimpleWasm`, `SoftwareCpu`)
   - Structs: `AppConfig`, `AppSession`, `AppEvent`, `EventResult`, `FrameRequest`, `FrameResult`, `SuspendResult`, `ResumeResult`, `StateSnapshot`
   - Trait: `EmbeddedApplication` (`initialize`, `dispatch`, `render`, `suspend`, `resume`, `save_state`, `shutdown`)
   - Pure policy helper: `embedded_execution_allowed_for_store(platform: MobilePlatformTarget, mode: EmbeddedExecutionMode) -> bool`
2. `src/lib/common/ui/ios/types.spl`:
   - `IOS_EXTERNAL_SURFACE_KIND: i64 = 3` (1 = Xlib, 2 = Android `ANativeWindow*`, 3 = iOS `MTKView`/`CAMetalLayer`)
   - Enums & Structs: `IosLifecycleState`, `IosScenePhase`, `IosSafeAreaInsets`, `IosDisplayMetrics`, `IosTouchPhase`, `IosTouchPoint`, `IosImeEvent`, `IosSurfaceProvenance` (`NativeMetalDisplay`, `SimulatorMetalDisplay`, `HostSimulatedNoMetal`), `IosMetalPresentationMode` (`MtkView`, `CaMetalLayer`, `MoltenVkFallback`)
   - Pure constructors & labels: `ios_safe_area_insets_zero`, `ios_display_metrics_default`, `ios_touch_point_new`, `ios_provenance_label`, `ios_presentation_mode_label`, `ios_surface_is_native`
3. `src/lib/nogc_sync_mut/env/platform.spl` & `src/lib/nogc_async_mut/env/platform.spl`:
   - `is_ios() -> bool`, `is_android() -> bool`, `is_apple_metal_platform() -> bool` (`is_macos() or is_ios()`)

### Wave 1 — Parallel Core Runtime, Metal/iOS Surface, Tauri In-Process & Packaging (`MOB-L1`..`MOB-L4`)

Unblocked only after `MOB-W0` merges to `release/1.0.0`:

| Lane ID | Scope | Exclusive Owned Files | Sidecars | Gate |
|---|---|---|---|---|
| `MOB-L1` | **P1:** Embeddable Runtime & C ABI (`EmbeddedApplication` host + SFFI C header/runtime export) | `src/runtime/embedded_app_abi.h`, `src/runtime/embedded_app_abi.c`, `src/lib/nogc_sync_mut/ui/embedded_host.spl`, `src/lib/nogc_sync_mut/env/__init__.spl`, `src/lib/nogc_async_mut/env/__init__.spl`, `src/lib/gc_async_mut/env/platform.spl`, `test/01_unit/lib/nogc_sync_mut/ui/embedded_host_spec.spl` | `N/A` | C ABI version=1 round-trip (`init`/`dispatch`/`render`/`suspend`/`resume`/`save_state`/`shutdown`), `env` re-exports wired, unit tests pass |
| `MOB-L2` | **P3/P4 (iOS):** Engine2D Metal iOS capability check + `MTKView`/`CAMetalLayer` UIKit host | `src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl` (replace `not is_macos()` at lines 311 & 423 with `not is_apple_metal_platform()` + iOS session support), `src/lib/gc_async_mut/ui/ios_metal_host/*`, `src/app/ui.ios_metal/*`, `src/lib/common/ui/ios/__init__.spl`, `test/01_unit/lib/gc_async_mut/ui/ios_metal_host/host_spec.spl` | `N/A` | Metal probe accepts iOS when Metal capability present, `IOS_EXTERNAL_SURFACE_KIND = 3` surface descriptor + `HostSimulatedNoMetal` Linux CI tests pass |
| `MOB-L3` | **P0/P2/P3 (Tauri):** Tauri 2 in-process runtime + iOS signed/unsigned config split + `parse_ui_to_tree` bundle rebuild | `tools/tauri-shell/src-tauri/src/lib.rs`, `tools/tauri-shell/src-tauri/Cargo.toml`, `tools/tauri-shell/src-tauri/gen/apple/project.yml`, `tools/tauri-shell/src-tauri/gen/android/**`, `src/app/ui.tauri/**`, `test/01_unit/app/ui_tauri/embedded_bridge_spec.spl` | Optional test draft (reviewed) | Subprocess fallback retained only for desktop/simulator dev; mobile links in-process `embedded_app_abi`; `project.yml` cleanly separates unsigned simulator vs signed `DEVELOPMENT_TEAM` device; `cargo check` passes |
| `MOB-L4` | **P6/P7 (Packaging):** Unified `simple package` mobile adapters + SDN manifest + NDK r28+/Xcode 26+ validation | `src/app/package/mobile/**`, `src/app/package/manifest_sdn.spl`, `src/app/package/main.spl` (or CLI router adapter), `test/01_unit/app/package/mobile_packager_spec.spl` | Optional test draft (reviewed) | `simple package --target android|ios --gui tauri|native --gpu vulkan|metal --release` dry-run emits valid dependency closure, NDK 16KB alignment checks, Xcode 26+ SDK checks |

### Wave 2 — Cross-Platform Responsive Widgets, A2UI & WASM Host (`MOB-L5`)

Unblocked after `MOB-W0` + `AND-L1` + `MOB-L1` merge:

| Lane ID | Scope | Exclusive Owned Files | Sidecars | Gate |
|---|---|---|---|---|
| `MOB-L5` | **P5/P7/P8:** Mobile touch/IME/gestures/accessibility, responsive `FormFactorProfile` + `adaptive_scaffold.spl` completion, WASM native surface host, A2UI mobile binding | `src/lib/common/ui/ios/input.spl`, `src/lib/common/ui/ios/insets.spl`, `src/lib/common/ui/ios/lifecycle.spl`, `src/lib/common/ui/adaptive_scaffold.spl`, `src/lib/common/ui/profile.spl`, `src/lib/common/ui/a2ui/mobile_adapter.spl`, `src/lib/gc_async_mut/ui/wasm_mobile_host/*`, `test/01_unit/lib/common/ui/ios/lifecycle_input_spec.spl`, `test/01_unit/lib/common/ui/a2ui/mobile_adapter_spec.spl` | Optional test draft (reviewed) | Breakpoint parity (`600/840`, height `480/900`), safe-area + keyboard avoidance, A2UI screen adaptation across Tauri/Vulkan/Metal/WASM, unit specs pass |

### Wave 3 — Perf Hardening & 4-Lane Release Gate (`MOB-L6`)

Unblocked after `MOB-L1`..`MOB-L5` and `AND-L4` merge:

| Lane ID | Scope | Exclusive Owned Files | Sidecars | Gate |
|---|---|---|---|---|
| `MOB-L6` | **P0/P9/Release Gate:** Frame-budget/memory/idle suspension optimization, 4-lane SSpec system tests & evidence receipts | `test/02_integration/app/mobile_gui/**`, `test/03_system/app/mobile_gui/feature/mobile_gui_completion_spec.spl`, `doc/03_plan/sys_test/mobile_gui_completion.md`, `doc/06_spec/03_system/app/mobile_gui/feature/mobile_gui_completion_spec.md`, `scripts/check/check-mobile-4lane-parity.shs`, `doc/09_report/mobile_4lane_completion_evidence.md` | Optional test draft (reviewed) | All 4 independent release lanes pass with strict provenance separation (WebView GPU logs NEVER count as Pure Simple GPU; nonblank screenshot NEVER counts as event proof) |

---

## 5. Wave Barrier & Verification Commands

### Wave 0 (`MOB-W0`) Mandatory Checks (Linux Host)

```bash
bin/simple test test/01_unit/lib/common/ui/embedded_runtime_spec.spl
bin/simple test test/01_unit/lib/common/ui/ios/types_spec.spl
bin/simple test test/01_unit/lib/common/ui/android/types_spec.spl
bin/simple check \
  src/lib/common/ui/embedded_runtime.spl \
  src/lib/common/ui/ios/types.spl \
  src/lib/nogc_sync_mut/env/platform.spl \
  src/lib/nogc_async_mut/env/platform.spl
sh scripts/audit/direct-env-runtime-guard.shs --working
sh scripts/audit/direct-env-runtime-guard.shs --staged
find doc/06_spec -name '*_spec.spl' | wc -l   # must equal 0
```

### Downstream Host vs Target Provenance Boundaries (Mandatory Honesty Rule)

| Execution Environment | What Can Be Verified Here | Provenance Label | What Cannot Be Claimed |
|---|---|---|---|
| **Linux CI Host** | Pure contracts (`common/ui/embedded_runtime.spl`, `common/ui/ios/types.spl`, `common/ui/android/*`), `env/platform.spl` predicates, C ABI layout, Vulkan `HeadlessLavapipeSwapchain` (`AND-L1`/`AND-L4`), `HostSimulatedNoMetal` / `SimulatedSurface` unit & integration tests, Rust `cargo check`, SDN packaging dry-runs | `HostSimulatedNoMetal`, `SimulatedSurface`, `HeadlessLavapipeSwapchain` | Physical iOS Metal presentation, Xcode archive validation, physical Android `ANativeWindow*` presentation, signed AAB/IPA install |
| **macOS + Xcode 26+ Runner** | Tauri iOS simulator `.app`, `MTKView`/`CAMetalLayer` Metal frame capture in Simulator, signed device `.xcarchive`/IPA (`DEVELOPMENT_TEAM`), `XCTest`/`XCUITest`, Instruments | `SimulatorMetalDisplay` (sim) / `NativeMetalDisplay` (device) | Android physical-device Vulkan swapchain unless Android ADB device attached |
| **Physical Android (NDK r28+, API 36) & Physical iPhone** | All 4 release lanes: signed AAB + live events (Tauri Android), signed IPA + in-process runtime (Tauri iOS), native Vulkan swapchain + touch/IME (Pure Simple Android), native Metal drawable + touch/IME (Pure Simple iOS), Perfetto/Instruments <50 MB & <1s cold start | `AndroidVulkanSwapchain` + `NativeMetalDisplay` | N/A — full release evidence |

---

## 6. Merge Order

1. `MOB-W0` lands on `release/1.0.0` (this PR: completion plan, Carbon task breakdown, `embedded_runtime.spl`, `ios/types.spl`, `env/platform.spl` predicates, unit specs).
2. `AND-L2` (`#12614`), `AND-L3` (`#12618`), and `AND-L4` complete the Android Pure-Simple Vulkan path in parallel with Wave 1 (`MOB-L1`..`MOB-L4`).
3. Wave 1 (`MOB-L1` -> `MOB-L2`, `MOB-L3`, `MOB-L4`) merges onto `release/1.0.0`.
4. Wave 2 (`MOB-L5`) merges after `MOB-L1`..`MOB-L4` + `AND-L1`..`AND-L3`.
5. Wave 3 (`MOB-L6`) executes Linux-host CI gates + macOS/Android device verification and closes the 4-lane release gate.
