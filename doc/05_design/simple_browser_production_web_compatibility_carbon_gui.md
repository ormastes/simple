# GUI Design — Simple Browser Unified Theme & Chrome Layout (`BPWC-W1` / `C8`)

**Date:** 2026-12-08 (KST)
**Detail Design:** [simple_browser_gui_theme_carbon_design_2026-12-08.md](ui/web/simple_browser_gui_theme_carbon_design_2026-12-08.md)
**Policy Manifest:** [browser_production_compat_policy_v1.sdn](../../config/ui/browser_production_compat_policy_v1.sdn)

---

## 1. Visual Layout Mockup (`BrowserChromeLayout`)

```text
+---------------------------------------------------------------------------------------------------+
| [ < ] [ > ] [ R ]  [ HTTPS ]  | https://example.org/search?q=hangul               | [ Go ] [ * ]  |
+---------------------------------------------------------------------------------------------------+
| [ Home ]  [ Docs ]  [ Search ]                                                                    |
+-------------------------------------------------------------------------------+-------------------+
|                                                                               | Caret / Inspector |
|   Content Viewport (data-wm-theme="aetheric_dark" / "fluid_light" ...)        | (optional)        |
|   - Honors @media (prefers-color-scheme: light|dark)                          | - AX / UiAccess   |
|   - Honors @media (prefers-reduced-motion: reduce|no-preference)              | - Lease Epoch     |
|                                                                               |                   |
+-------------------------------------------------------------------------------+-------------------+
| Ready | Theme: aetheric_dark (dark) | Motion: no-preference | Backend: software/vulkan           |
+---------------------------------------------------------------------------------------------------+
```

---

## 2. Canonical GUI Theme Token Matrix (`BrowserChromePaletteV1`)

| Token / Chrome Surface | `fluid_light` (Default Light) | `fluid_dark` (Dark Glass) | `aetheric_dark` (Default Dark) | `aqua_light` (Classic Aqua) |
|---|---|---|---|---|
| **Color Scheme / Material** | `light` / `glass` | `dark` / `glass` | `dark` / `glass` | `light` / `glass` |
| **Contrast Floor (`>= 4500` milli)** | `8125` (`8.125:1`) | `>= 6400` | `6416` (`6.416:1`) | `>= 6800` |
| **Toolbar / Status BG** | Snapshot `window_fill_rgba` (light frosted) | Snapshot `window_fill_rgba` (dark frosted) | Snapshot `window_fill_rgba` (`aetheric_dark`) | `WmChromeColors.command_lane` (`0xFFF5F5F7`) |
| **Address Input BG** | Snapshot `solid_fallback_rgba` (`0xFFFFFFFF`) | Snapshot `desktop_fill_rgba` | Snapshot `desktop_fill_rgba` | `0xFFFFFFFF` |
| **Focused Address Border** | Snapshot `accent_rgba` (`0xFF0066CC` class) | Snapshot `accent_rgba` | Snapshot `accent_rgba` (`0xFFB48EFF` class) | `0xFF2C6FEF` |
| **Primary / Dim Text** | Snapshot `text_rgba` / `secondary_text_rgba` | Snapshot `text_rgba` / `secondary_text_rgba` | Snapshot `text_rgba` / `secondary_text_rgba` | `0xFF1D1D1F` / `0xFF6E6E73` |
| **Security Badges** | Semantic `info` / `success` / `warning` / `error` | Semantic `info` / `success` / `warning` / `error` | Semantic `info` / `success` / `warning` / `error` | Semantic high-contrast light badges |
| **Compositor & HTML Root Attrs** | `data-wm-theme="fluid_light"` + `data-color-scheme="light"` | `data-wm-theme="fluid_dark"` + `data-color-scheme="dark"` | `data-wm-theme="aetheric_dark"` + `data-color-scheme="dark"` | `data-wm-theme="aqua_light"` + `data-color-scheme="light"` |

---

## 3. Component Ownership & Verification Rules

- **Geometry Single Source of Truth:** `browser_compute_chrome_layout_with_sidebar` in `src/app/browser/interactive_shell.spl` computes every painted rect and pointer hit-test rect identically.
- **No Hardcoded Theme Bypass:** `render_adapter.spl` and `interactive_shell.spl` must resolve colors from `resolve_browser_gui_theme_v1` rather than static `#0d1117` / `#ffffff` constants.
- **Stage 1 Objective Checks:** Deterministic palette divergence between light and dark schemes, WCAG AA contrast (`>= 4500` milli), active `WmContentFrame.theme_id` + `hosted-theme-ready-v1` parity, and CSS `@media (prefers-color-scheme)` + `(prefers-reduced-motion)` pixel difference verification.
