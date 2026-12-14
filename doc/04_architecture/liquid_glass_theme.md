# Architecture: Optical Liquid Glass v2 (`liquid_glass_theme`, MDSOC+)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Knowledge Receipt:** [.spipe/liquid_glass_theme/knowledge_selection.sdn](../../.spipe/liquid_glass_theme/knowledge_selection.sdn)
**Detail Design:** [liquid_glass_theme.md](../05_design/liquid_glass_theme.md)
**GUI Design:** [liquid_glass_theme_gui.md](../05_design/liquid_glass_theme_gui.md)
**TUI Design:** [liquid_glass_theme_tui.md](../05_design/liquid_glass_theme_tui.md)

## 1. MDSOC+ Layering & Portable-WM Lane Isolation

All Optical Liquid Glass v2 modules respect `wm_lane_boundary_check.spl` (`common.ui` / `common.animation` have zero OS, host IO, mutex, or `rt_*` extern imports) and the `knowledge_registry.sdn` longest-prefix routing (`runtime_memory_io`, `rendering_ui`, `app_editor_tooling`):

```
+-----------------------------------------------------------------------------------+
| Layer 4: Applications & Showcase (`src/app/**`, `src/os/desktop/**`)              |
|   Browser, Office, IDE, Caret, Dashboard, WM Showcase, UI Showcase, Desktop Shell |
|   + Flagship `liquid_showcase` (1280x800 GUI + TUI companion)                     |
+-----------------------+---------------------------+-------------------------------+
                        |                           |
         +--------------+-------------+   +---------+--------------------+
         | Layer 3b: TUI Renderer     |   | Layer 3a: OS Compositor / WM |
         | `src/app/ui.tui/screen.spl`|   | `src/os/compositor/`         |
         | `src/app/ui.render/`       |   | - `compositor.spl` (ticks    |
         | `src/lib/nogc_sync_mut/tui`|   |    `AnimationController`)    |
         | - SgrState, \u{001b} fix   |   | - `desktop_chrome.spl`       |
         | - Z0..Z4 Porter-Duff       |   | - `wm_scene.spl`             |
         | - Eighth-block shimmer     |   | - `simple_gui_hosted_wm.spl` |
         +--------------+-------------+   +---------+--------------------+
                        |                           |
                        |         +-----------------+--------------------+
                        |         | Layer 2: GPU/CPU Raster Backends     |
                        |         | `src/lib/gc_async_mut/gpu/engine2d/` |
                        |         | `src/lib/gc_async_mut/gpu/browser_   |
                        |         |   engine/` (`rendering_ui` mdsoc+)   |
                        |         | - 3-pass O(1)/px Gaussian (<=36px)   |
                        |         | - G2 Squircle SDF + Snell Meniscus   |
                        |         | - Schlick Fresnel + Adaptive Scrim   |
                        |         | - `shaders/glass_material[_v2].comp` |
                        |         +-----------------+--------------------+
                        |                           |
+-----------------------v---------------------------v-------------------------------+
| Layer 1: Host Package Loader (`src/lib/nogc_sync_mut/ui/theme_package.spl`)       |
|   - Loads `config/themes/theme.sdn` + `liquid_light` / `liquid_dark` packages     |
|   - Resolves `ResolvedThemePackage`, builds `ThemeRenderSnapshot` + Optical v2    |
+-----------------------------------------+-----------------------------------------+
                                          | Immutable typed snapshot + optical cfg
+-----------------------------------------v-----------------------------------------+
| Layer 0: Portable-WM Pure Common (`src/lib/common/ui/`, `src/lib/common/animation)|
|   ZERO OS, ZERO host IO, ZERO FFI (`wm_lane_boundary_check.spl` strict compliant) |
|   - `theme_render_snapshot.spl` (v1 frozen material + v2 optical extension)       |
|   - `liquid_glass_v2.spl` (OpticalConfigV2, OpticalAuditV2, Interaction/Pill/Wave)|
|   - `theme_draw_ir_material.spl` (unclamped <=36px blur + inset shadow preserve)  |
|   - `spring.spl` (Closed-form analytical ODE + presets + velocity retargeting)    |
+-----------------------------------------------------------------------------------+
```

## 2. End-to-End Rendering & Motion Data Flow

```
config/themes/{theme.sdn, liquid_light/*, liquid_dark/*}
   |
   v  (host load-once, cached by SHA-256 manifest)
ResolvedThemePackage  [src/lib/nogc_sync_mut/ui/theme_package.spl]
   |
   +--> ThemeRenderSnapshot + LiquidGlassOpticalConfigV2
          |
          +--> Simple Web / Browser (`app.ui.web.html_css`, `app.browser.gui_theme_v1`)
          |       -> CSS custom properties, `@media (prefers-reduced-motion)`, contrast rules
          |
          +--> Draw IR Projection (`common.ui.theme_draw_ir_material`, `window_scene_draw_ir`)
          |       -> Realized blur up to 36px, preserved inset shadows (`box-shadow-inset-*`),
          |          G2 squircle & meniscus optical props, `prefers-reduced-motion` <=80ms
          |
          +--> Engine2D & Compositor (`engine2d/draw_ir_glass_material`, `shaders/`, `compositor.spl`)
          |       -> 3-pass O(1)/px sliding Gaussian -> Adaptive Scrim (WCAG audit) ->
          |          Interior 0px Tint -> Outer-Meniscus Snell Lensing -> Dual-Angle Fresnel Rim
          |       -> `AnimationController` ticks analytical springs (`snappy`, `smooth`, `gentle`, `tactile`)
          |
          +--> TUI (`nogc_sync_mut/tui/style`, `app/ui.tui/screen`, `app/ui.render/*`)
          |       -> `TuiLiquidPalette` (`Z0..Z4` Porter-Duff RGB mixing)
          |       -> `SgrState` orthogonal fg/bg/attrs, lit borders, eighth-block shimmer, 0 idle wakes
          |
          +--> 8 App Surfaces (Browser, Office, IDE, Caret, Dashboard, WM Showcase, UI Showcase, Desktop)
                  -> Consume `active_wm_theme_render_snapshot()` / `ThemeService` instead of hardcoded hex
```

## 3. Portable-WM Lane Isolation Rules

1. **Zero Host Leakage into `common.*`:**
   - `src/lib/common/ui/liquid_glass_v2.spl`, `theme_render_snapshot.spl`, `theme_draw_ir_material.spl`, and `src/lib/common/animation/spring.spl` MUST NOT import `std.io_runtime`, `app.io.*`, `os.*`, `rt_*` externs, or environment readers.
   - `reduced_motion`, `reduce_transparency`, `high_contrast`, `pointer_x/y`, and `dt` are passed explicitly by host/compositor callers.
2. **No `rt_env_get` / `rt_process_run` in App Leaves (`direct-env-runtime-guard`):**
   - Terminal capability detection (`COLORTERM`, `TERM`, `NO_COLOR`) uses the sanctioned `app.io.mod` / `std.io_runtime` env facade only inside host TUI adapters (`src/app/ui.tui/` / `src/app/ui.render/`), never inside `src/lib/common/**` and never via raw `extern fn rt_env_get`.
3. **GPU-Offloadable Purity (`gpu_offload_check`):**
   - Pure pixel kernel arithmetic in `src/lib/gc_async_mut/gpu/engine2d/` avoids string interpolation, `Dict`, closures, and `.push` inside hot pixel loops, keeping CPU twin functions structurally aligned with `shaders/glass_material.comp` / `glass_material_v2.comp` (`@gpu_runnable` clean).
4. **Native ABI Safety:**
   - Cross-module snapshot access continues using scalar accessors and list-sentinel overrides (`_active_theme_render_snapshot`, `active_wm_theme_snapshot_present()`, `active_wm_theme_snapshot_unchecked()`) without passing `Option<Struct>` or bare function pointers across Cranelift JIT boundaries.

## 4. Backward Compatibility & v1 / v2 Coexistence Strategy

1. **`ThemeRenderSnapshot` & `ThemeMaterialSemantics` Hash Stability:**
   - `ThemeMaterialSemantics` retains its exact v1 fields and `normalized_theme_material_text` (`"theme-material-v2"`) hash formula so every existing `material_sha256` and `theme-render-snapshot-wire-v1` byte contract stays 100% invariant (`NFR-LIQUID-006`).
   - Optical v2 configuration lives in a companion `LiquidGlassOpticalConfigV2` struct (attached as a default-initialized top-level field or companion registry projection, mirroring how `ThemeSemanticColors` was safely added to `ThemeRenderSnapshot` without altering `material_sha256`).
2. **`Engine2dGlassMaterialConfig` Coexistence:**
   - Existing `engine2d_draw_ir_glass_material_pixels(framebuffer, config: Engine2dGlassMaterialConfig)` stays intact for v1 parity callers.
   - Optical v2 adds `Engine2dGlassMaterialConfigV2` + `engine2d_draw_ir_glass_material_v2_pixels(...)` (with a zero-friction `engine2d_glass_v1_to_v2(config)` upcaster), while `shaders/glass_material.comp` stays SPIR-V pinned for v1 and `shaders/glass_material_v2.comp` (or push-constant versioned pass) executes the v2 3-pass/meniscus/Fresnel pipeline.
3. **Theme Registry Coexistence:**
   - `fluid_light` and `fluid_dark` retain their existing CSS base sheets and v1 hashes.
   - `liquid_light` ("Crystal Daylight") and `liquid_dark` ("Abyssal Prism") are registered as first-class packages under `config/themes/liquid_light/` and `config/themes/liquid_dark/` (inheriting the `fluid` family or an extended `liquid_v2` profile), while `liquid` aliases cleanly without breaking v1 tests that assert `fluid_light`/`fluid_dark` tokens.
