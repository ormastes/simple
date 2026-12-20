# Plan — Simple GUI: Android and iOS Completion Plan

**Date:** 2026-11-29 · **Status:** OPEN — Carbon Wave Execution Active · **Domain:** platform/mobile
**Carbon Execution Plan:** [`doc/03_plan/agent_tasks/simple_gui_android_ios_completion_carbon.md`](../../agent_tasks/simple_gui_android_ios_completion_carbon.md)
**Baseline Commit Inspected:** `e4ce64e689f8aae27769f7ee730befa1664bdb0a` (on `release/1.0.0`)
**Companion Plans:** [`tauri2_mobile_production_plan.md`](tauri2_mobile_production_plan.md) · [`android_pure_simple_vulkan_gui_carbon.md`](../../agent_tasks/android_pure_simple_vulkan_gui_carbon.md)

---

## 0. Executive Summary

Simple should support Android and iOS through two interchangeable GUI execution paths, sharing application logic, widget definitions, state management, layout, events and permissions.

| Backend | Android | iOS | Purpose |
|---|---|---|---|
| Rust Tauri 2 | Android System WebView | WKWebView | Compatibility and rapid deployment |
| Pure Simple GUI | Vulkan | Metal | High-performance native rendering |
| Pure Simple WASM | Native surface host | Native surface host | Portable, sandboxed application execution |
| Vulkan portability | Native Vulkan | MoltenVK | Renderer compatibility and testing |
| Software renderer | CPU | CPU | Testing and fallback |

I would prioritize native Vulkan on Android and native Metal on iOS, while retaining Tauri 2 as an independently selectable backend. Tauri uses the system WebView rather than exposing a general-purpose native GPU renderer ([Tauri v2 docs / GitHub](https://github.com/tauri-apps/tauri)).

The important finding from the initial repository inspection is that Simple already has substantial mobile GUI infrastructure. This is primarily a completion, consolidation and verification project, rather than a new mobile framework implementation.

---

## 1. Current Implementation Status

I inspected the `ormastes/simple` repository at commit `e4ce64e689f8aae27769f7ee730befa1664bdb0a`, including the mobile production plan, GUI implementation and packaging configuration.

| Component | Status | Findings |
|---|---|---|
| Tauri 2 Android | Implemented | APK builds, emulator launches, live rendering previously verified |
| Tauri 2 iOS simulator | Implemented | WKWebView, live rendering, event handling previously verified |
| Tauri 2 physical iPhone | Incomplete | In-process runtime and signed device deployment require verification |
| Engine2D Vulkan | Exists | Actual Vulkan FFI and backend implementation |
| Engine2D Metal | Exists | macOS GPU rendering previously verified |
| Pure Simple Android GPU presentation | Unverified | Native surface integration and physical-device evidence needed |
| Pure Simple iOS GPU presentation | Unverified | UIKit/Metal surface integration and physical-device evidence needed |
| Phone/tablet/desktop adaptive layout | Implemented | Shared form-factor profiles and adaptive navigation |
| WASM mobile GUI | Partial | Module and surface contracts exist; complete native execution needs verification |
| Mobile release packaging | Partial | Android development packaging exists; store-ready release lanes remain unverified |
| A2UI | Exists | Shared interface infrastructure can be reused for mobile |

### Existing Code to Reuse

| Source | Responsibility |
|---|---|
| `tools/tauri-shell/` | Tauri 2 desktop/mobile shell |
| `src/app/ui.tauri/` | Tauri rendering backend |
| `src/lib/common/ui/` | Shared widgets, layouts, events, profiles |
| `src/lib/gc_async_mut/gpu/engine2d/` | Engine2D GPU backends |
| `src/lib/common/ui/a2ui/` | Dynamic application interfaces |

### Important Existing Defects

The repository's Tauri mobile production plan documents several issues:

- The previously missing Tauri shell source was recovered.
- A blank-white-screen regression was traced to a duplicate `parse_ui_to_tree()` implementation. The parser fix was verified on desktop, but rebuilding the mobile runtime and repeating the full mobile evidence gate remained outstanding in that report.
- The iOS simulator uses a bundled Simple executable subprocess. This is unsuitable for a production physical iPhone application.
- Older mobile guides still describe `600/1200` layout breakpoints, but the current `profile.spl` implements `600/840`, with height classes at `480/900`.

Therefore, existing successful emulator and simulator reports should not be interpreted as proof that the current release can be published to both app stores.

---

## 2. Confirmed Problems on `release/1.0.0`

I also inspected the release branch directly. Three specific implementation problems remain.

| Problem | Source evidence | Required change |
|---|---|---|
| Metal backend rejects iOS | `backend_metal.spl:311`, initialization at line `423` | Replace macOS-only checks with Metal capability detection and add iOS runtime support |
| Tauri shell launches Simple as a subprocess | `lib.rs:1623–1686` | Introduce in-process Simple runtime for mobile |
| iOS signing disabled | `project.yml:73` | Separate unsigned simulator and signed device configurations |

The Metal issue is particularly clear. The existing backend contains:

```simple
fn probe_metal() -> BackendProbeResult:
    if not is_macos():
        var r = BackendProbeResult.unavailable(
            "metal", "Metal requires macOS"
        )
```

Changing this condition alone is insufficient. The underlying runtime, Metal FFI, shader compilation, window integration and presentation path must also support iOS.

The release branch does recognize an `IOS_RUNTIME_AARCH64` device runtime asset, but still uses the subprocess launch architecture. Merely bundling an iOS ARM64 executable does not resolve physical-device execution.

---

## 3. Recommended Architecture — MDSOC+

Do not create a separate GUI framework for each mobile platform. Separate GUI rendering, application hosting, GPU presentation and packaging into independently replaceable components.

```text
Simple applications
.spl · .ui.sdn · .screen.sdn · A2UI
          │
          ▼
Shared Simple GUI core
UITree · layout · state · events · accessibility · DrawIR
          │
          ├──────────────────────────┬──────────────────────────┐
          ▼                          ▼                          │
       Tauri 2                Pure Simple GUI                   │
  HTML/CSS renderer         GuiRenderer / Simple2D              │
     │         │                 │            │                 │
     ▼         ▼                 ▼            ▼                 │
  Android     iOS             Android        iOS                │
System      WKWebView       Vulkan +       Metal +              │
WebView                    ANativeWindow  CAMetalLayer          │
     │         │                 │            │                 │
     └─────────┴─────────────────┴────────────┴─────────────────┘
                                 │
                                 ▼
                  Shared SOSIX mobile services
          Lifecycle · input · permissions · storage · networking
                                 │
                                 ▼
                Unified Simple application packager
            Gradle / NDK · Xcode · signing · distribution
```

This follows the existing three-facade backend-isolation architecture, which separates `Simple2D`, `WebRenderer` and `GuiRenderer` from their concrete backend implementations.

Application code must remain unaware of whether it is running through Tauri, Vulkan or Metal.

---

## 4. Which Additional Backends Are Needed?

### 4.1 GPU Drawing Backends

| Backend | Linux | Windows | macOS | Android | iOS | SimpleOS |
|---|---|---|---|---|---|---|
| Vulkan | Native | Native | Translation | Native | MoltenVK | Target-dependent |
| Metal | — | — | Native | — | Native | — |
| DirectX | — | Native | — | — | — | — |
| OpenGL ES | Optional | Optional | — | Optional | — | Target-dependent |
| CPU / SIMD | Yes | Yes | Yes | Yes | Yes | Yes |

These are proposed target capabilities, not a claim that all combinations currently work.

I would not prioritize another complete GPU drawing backend. Vulkan, Metal and the existing software renderer are sufficient for the initial mobile implementation.

MoltenVK can provide Vulkan compatibility on iOS, but it implements a portability subset. Its upstream repository also now documents community best-effort maintenance ([KhronosGroup/MoltenVK](https://github.com/KhronosGroup/MoltenVK)). Native Metal should therefore remain the primary Apple rendering path.

### 4.2 Native Surface Backends — Essential

This is separate from GPU drawing and is the more important missing layer.

- **Android:** Reuse the Vulkan renderer, but implement Android surface creation, swapchain recreation, rotation, frame pacing and lifecycle management (`SurfaceView` / `ANativeWindow`).
- **iOS:** Reuse the Metal renderer, but implement UIKit hosting using `MTKView` or `CAMetalLayer`. Apple explicitly distinguishes rendering into an ordinary GPU texture from presenting a drawable on the display ([Apple Developer Documentation — Metal / `CAMetalLayer` / `MTKView`](https://developer.apple.com/documentation/metal)).

GPU framebuffer completion is not sufficient proof of native GUI support. The frame must be presented on the actual mobile display, and touch events must return to the correct application state.

---

## 5. Make the Runtime Embeddable

This should be the highest-priority architectural change because both Tauri and Pure Simple GUI need it.

### Current Architecture

```text
Tauri shell
  └── Simple subprocess
        ├── Interpreter
        ├── Application
        └── GUI
```

### Target Architecture

```text
Mobile application
  ├── Platform entry point
  ├── Simple embedded runtime
  │     ├── Application
  │     ├── State / Event dispatcher
  │     └── GUI
  └── Selected renderer
```

### Execution Mode Policy

| Execution mode | Android | iOS |
|---|---|---|
| Subprocess interpreter | Development/compatibility | Simulator development only |
| In-process interpreter | Supported target | Supported target |
| AOT compiled Simple | Production default | Production default |
| JIT | Optional | Disabled for ordinary distribution |
| WASM interpreter | Optional | Optional, subject to store policies |
| Downloadable executable modules | Restricted by distribution policy | Restricted by distribution policy |

Introduce a versioned, embeddable C ABI shared by Tauri, native GUI, WASM hosting and other applications.

Proposed interface:

```simple
trait EmbeddedApplication:
    fn initialize(config: AppConfig) -> AppSession
    fn dispatch(event: AppEvent) -> EventResult
    fn render(request: FrameRequest) -> FrameResult
    fn suspend() -> SuspendResult
    fn resume() -> ResumeResult
    fn save_state() -> StateSnapshot
    fn shutdown()
```

Expose an equivalent C ABI through SFFI.

The mobile shells should contain only platform integration logic. Application state, GUI processing, business logic and event dispatch should remain in Simple.

---

## 6. Additional Mobile Infrastructure Required

Vulkan and Metal alone will not make Simple a complete mobile application framework.

| Subsystem | Android implementation | iOS implementation | Priority |
|---|---|---|---|
| Application lifecycle | Activity callbacks | `UIApplication`/`UIScene` | P0 |
| Native GPU surface | `SurfaceView`/`ANativeWindow` | `MTKView`/`CAMetalLayer` | P0 |
| Touch and multitouch | `MotionEvent` | `UITouch` | P0 |
| Keyboard and IME | `InputConnection` | `UITextInput` | P0 |
| Unicode text shaping | Shared text engine | Shared text engine | P0 |
| Display density | dp, density, font scale | Points, display scale | P0 |
| Safe areas | `WindowInsets` | `SafeAreaInsets` | P0 |
| State restoration | Activity saved state | Scene restoration | P0 |
| Accessibility | `AccessibilityNodeProvider` | `UIAccessibility` | P1 |
| Gesture recognition | Shared Simple implementation | Shared Simple implementation | P1 |
| System navigation | Predictive back | Navigation gestures | P1 |
| Clipboard and sharing | Android APIs | UIKit APIs | P1 |
| Secure storage | Android Keystore | Keychain | P1 |
| File picker | Storage Access Framework | `UIDocumentPicker` | P1 |
| Camera | CameraX/Camera2 | AVFoundation | P2 |
| Notifications | Android notifications/FCM | APNs | P2 |
| Audio and haptics | SOSIX audio/platform APIs | SOSIX audio/platform APIs | P2 |
| Background tasks | WorkManager | BGTaskScheduler | P2 |
| Sensors and location | Android APIs | Core Motion/Core Location | P2 |

Most of these interfaces should be implemented through SOSIX capability-based platform services, rather than inside the GUI renderer.

### Pure Simple Versus Platform-Specific Code

| Component | Preferred language |
|---|---|
| Application logic | Simple |
| Widgets and layout | Simple |
| Gesture recognition | Simple |
| GUI state management | Simple |
| DrawIR generation | Simple |
| Rendering algorithms | Simple |
| GPU resource management | Simple + SFFI |
| Android OS integration | Minimal Kotlin/JNI/NDK bridge |
| iOS OS integration | Minimal Swift/Objective-C bridge |
| Build and packaging orchestration | Simple |
| Platform signing and linking | Official platform tools |

The Pure Simple GUI backend should not require the Rust Tauri framework. Minimal platform-native bindings are appropriate where the operating system requires them.

---

## 7. Responsive GUI Completion

The existing `FormFactorProfile`, `LayoutProfile` and `adaptive_scaffold.spl` should remain the owners of responsive layout.

| Form factor | Navigation pattern |
|---|---|
| Phone | Bottom navigation |
| Tablet | Navigation rail |
| Desktop | Sidebar and panes |

Remaining work includes high-DPI rendering, dynamic font scaling, keyboard avoidance, safe-area layout, foldable displays, split-screen multitasking, navigation back stacks and touch gestures.

The same A2UI screen definition should adapt to the available window dimensions without needing separate Android/iOS application implementations.

---

## 8. Packaging — Is the Previous Implementation Still Working?

Development packaging previously worked. Production packaging cannot yet be considered complete.

The existing mobile production plan already contains Android release, iOS signing, versioning and TestFlight tasks.

| Packaging capability | Current assessment |
|---|---|
| Android debug APK | Previously verified |
| Android AAB generation | Previously reported |
| Android signed release AAB | Not verified |
| Google Play internal testing | Not verified |
| iOS simulator `.app` | Previously verified |
| iOS unsigned `.xcarchive` | Previously reported |
| iOS signed device application | Incomplete/unverified |
| iOS signed IPA | Not verified |
| TestFlight deployment | Not verified |
| Pure Simple native Android package | Needs implementation or verification |
| Pure Simple native iOS package | Needs implementation or verification |
| Unified mobile packaging CLI | Needs consolidation |

### Current Packaging Requirements

The Android Gradle configuration already specifies `compileSdk = 36` and `targetSdk = 36`, meeting the current Google Play target API requirement for ordinary mobile app submissions ([Google Play Console Help](https://support.google.com/googleplay/android-developer/answer/11926878)).

However, the existing guide uses NDK 27. Android native libraries must also satisfy 16 KB page-size compatibility. Upgrading to NDK r28 or later simplifies the necessary ELF alignment ([Android Developers — 16 KB page sizes](https://developer.android.com/guide/practices/page-sizes)).

For iOS, the existing guides recommending Xcode 14/15 are outdated for distribution. Apple requires Xcode 26 or later with the corresponding qualifying SDK for App Store Connect submissions ([Apple Developer — Upcoming requirements](https://developer.apple.com/news/upcoming-requirements/)).

### Unify Packaging Under the Existing Simple Package System

Do not make another independent mobile package manager. Add platform packaging adapters to the existing packaging infrastructure.

Proposed commands:

```bash
# Tauri backend
simple package --target android --gui tauri
simple package --target ios --gui tauri

# Pure Simple backend
simple package --target android --gui native
simple package --target ios --gui native

# Explicit GPU backend
simple package --target android --gpu vulkan
simple package --target ios --gpu metal

# Release
simple package --target android --release
simple package --target ios --release
```

Proposed shared SDN application manifest:

```sdn
application:
    id: com.simple.example
    name: Simple Example
    version: 1.0.0
    entry: src/main.spl

gui:
    renderer: native
    gpu: auto
    adaptive: true

android:
    min_sdk: 24
    target_sdk: 36
    abis: [arm64-v8a, x86_64]
    package: aab

ios:
    deployment_target: "14.0"
    architectures: [arm64]
    package: ipa

runtime:
    execution: aot
    linkage: static
```

The packager should calculate the application dependency closure, compile only required modules, include assets and shaders, generate the platform project, link, sign, validate and produce distributable artifacts.

---

## 9. Performance and Memory

Mobile rendering should have stricter performance and power constraints than desktop rendering.

| Optimization | Implementation |
|---|---|
| Avoid CPU framebuffer mirrors | GPU-only production profile |
| Avoid GPU-to-CPU readback | Readback only for testing/debugging |
| Reduce FFI overhead | Batched DrawIR submission |
| Reduce WebView IPC | Incremental DOM updates instead of complete HTML regeneration |
| Fast startup | AOT and precompiled shader assets |
| Lower memory usage | Compile only the selected backend and application dependencies |
| Reduce battery usage | Event-driven rendering when idle |
| Smooth animations | VSync-driven frame scheduler |
| Memory-pressure recovery | Release disposable caches and transient GPU resources |
| Reduce allocation overhead | Reuse frame arenas and command buffers |
| GPU portability | Shared DrawIR and capability-checked shader variants |

### Suggested Initial Acceptance Targets (to be calibrated on physical devices)

| Metric | Target |
|---|---|
| 60 Hz frame budget | 16.67 ms |
| 120 Hz frame budget | 8.33 ms |
| Idle rendering | No unnecessary continuous frames |
| Full-screen CPU readback | Zero during normal rendering |
| Cold startup for basic native GUI | Under 1 second |
| Native runtime and GUI memory | Under 50 MB for a basic reference application |
| Background rendering | Suspended unless explicitly required |

These are engineering targets, not measured current Simple performance.

---

## 10. Complete Verification Infrastructure

The existing sspec, screenshot comparison, renderer parity and evidence-checking infrastructure should be extended rather than replaced.

| Test | Verification tool |
|---|---|
| Engine2D drawing correctness | Skia reference and pixel comparison |
| HTML rendering correctness | Chromium/WebKit comparison |
| Android Vulkan commands | Vulkan validation layers, RenderDoc, Android GPU Inspector |
| iOS Metal commands | Xcode Metal Frame Capture |
| Android UI interaction | UI Automator, ADB |
| iOS UI interaction | XCTest/XCUITest |
| Performance and memory | Perfetto, Instruments |
| APK/AAB validation | APK Analyzer, bundletool |
| IPA validation | Xcode archive validation |
| Application behavior | Shared Simple sspec scenarios |

A completed release must pass four independent lanes:

| Lane | Verification bar | Status |
|---|---|---|
| Android — Tauri 2 | Signed AAB, physical device, live events | Reverify |
| iOS — Tauri 2 | Signed IPA, physical device, in-process runtime | Reverify |
| Android — Pure Simple | Native Vulkan presentation and touch events | Reverify |
| iOS — Pure Simple | Native Metal presentation and touch events | Reverify |

WebView GPU logs must not count as proof of Pure Simple GPU execution. Likewise, a nonblank screenshot alone must not count as proof of functional event handling.

---

## 11. Implementation Roadmap

| Phase | Work | Priority |
|---|---|---|
| P0 | Rebuild existing mobile packages and reproduce previous evidence | Critical |
| P1 | Introduce shared embeddable Simple runtime and stable C ABI | Critical |
| P2 | Complete Tauri 2 in-process execution on Android/iOS | Critical |
| P3 | Implement Android/iOS SOSIX hosting and lifecycle | Critical |
| P4 | Complete Pure Simple Vulkan and Metal surface presentation | Critical |
| P5 | Complete mobile widgets, touch, IME, gestures and accessibility | High |
| P6 | Complete unified packaging, signing and store validation | Critical |
| P7 | Complete WASM mobile runtime | Medium |
| P8 | Complete A2UI integration across all mobile backends | High |
| P9 | Performance, memory, battery and reliability optimization | High |

P2, P3 and packaging development can proceed in parallel once the embedded runtime interface is established.

---

## 12. Final Recommendation

The target should be a complete Simple application SDK, not merely a mobile rendering demonstration.

The three largest outstanding tasks are:

1. **Embeddable Simple runtime:** eliminate the mobile dependency on subprocess execution.
2. **Native mobile hosting:** connect the existing Engine2D Vulkan and Metal backends to actual Android and iOS display surfaces.
3. **Production packaging:** generate signed, standalone applications through the existing Simple build and package system.

Tauri 2 should remain an optional compatibility backend. Pure Simple GUI should become the primary performance-oriented backend, with shared application logic and A2UI support across desktop, mobile and SimpleOS.

---

**Audit limitation:** I inspected repository source and retained verification reports, including selected files from `release/1.0.0`. I did not execute Gradle, Xcode, physical-device tests or signed package builds. Consequently, historical packaging success should not be treated as a fresh release verification. No repository files were modified.
