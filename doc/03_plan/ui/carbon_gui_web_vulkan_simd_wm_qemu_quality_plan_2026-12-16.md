# Carbon Master Plan — Pure-Simple Web, GUI, Vulkan, SIMD (MMX/SSE2/AVX2), Host WM & SimpleOS QEMU Quality, Performance & Multi-Repo Captures (`2026-12-16`)

## 1. Multi-Repository Topology & Frozen Source Rules

This plan spans the unfrozen core SDK (`ormastes/simple@release/1.0.0`) and the canonical Phase-1 split application/OS repositories:

| Repo / Scope | Branch | Tracking Role | Capture Directory |
|---|---|---|---|
| `ormastes/simple` | `release/1.0.0` | Unfrozen SDK (`src/lib/common`, `src/lib/nogc_sync_mut`, `src/lib/gc_async_mut`, `src/app/liquid_showcase`, `src/app/wm_showcase`, `doc/`, `test/`) | `doc/08_tracking/perf/` |
| `ormastes/simple-browser` | `main` | Simple Browser UI + Chrome/Vulkan/SIMD/CPU benchmark | `doc/screenshots/` |
| `ormastes/simple-ide` | `main` | Simple Studio IDE + Simple Office Suite | `doc/screenshots/` |
| `ormastes/simple-os` | `main` | SimpleOS kernel + Host WM + QEMU Baremetal WM | `doc/screenshots/` |
| `ormastes/simple-caret-suite` | `main` | Caret Suite + DevHub + Orchestrator + Smux | `doc/screenshots/` |
| `ormastes/simple-erp` | `main` | Simple ERP Analytics & Ledger | `doc/screenshots/` |
| `ormastes/simple-restaurant` | `main` | Simple Restaurant POS & Menu | `doc/screenshots/` |
| `ormastes/simply` | `main` | Ecosystem showcase hub (`data/projects.sdn`) | `screenshots/` / `README.md` |

All `phase1_frozen` paths in `config/check/frozen_migrated_sources.sdn` are edited directly in their split destination repositories (unless required by an unfrozen SDK test in `ormastes/simple`, in which case commit trailer `Allow-Frozen-Legacy-Update: <id>` and forward-porting are mandatory).

## 2. Five-Domain Engineering & Measurement Scope

1. **Domain 1 — Web Rendering Variety & Chrome Parity (`src/lib/gc_async_mut/gpu/browser_engine/`, `simple-browser`):**
   - Cross-platform Windows Chrome detection (`C:/Program Files/Google/Chrome/Application/chrome.exe`) and Windows drive-letter `file:///C:/...` URL normalization.
   - 10-page Variety Website Corpus (`1280x800`): editorial typography, technical docs portal, analytics KPI grid/SVG dashboard, e-commerce card grid, forms & controls showcase, Studio `<picture>` JXL/GIF/SVG media showcase, `liquid_dark` DevHub dashboard, `aqua_light` showcase landing, RTL/CJK bidirectional ledger, and restaurant hospitality menu.
   - Metrics: exact %, tolerance-8 %, mean channel delta, RMSE, PSNR dB, ink coverage %, cold / warm `p50` / `p95` ms across `cpu_scalar`, `cpu_simd_{mmx,sse2,avx2}`, GPU (`directx` / honest `vulkan`), and Google Chrome.

2. **Domain 2 — GUI Apps Beauty, 4 Themes, Analytical Springs & 60-Icon v2 Adoption:**
   - Upgrade `src/app/liquid_showcase/capture_all_suite.spl` from 46-app `app_icon_registry` to 60-app / 31-action `studio_icon_catalog_v2`.
   - Enforce `doc/07_guide/ui/gui_guide.md` Golden Layering (`>= 97%` opaque `--app-content-well`, `0px` content blur, achromatic shadows, geometric `─ □ ×` window controls, crisp `8x16` / vector typography without `5x7` fallback, 4px grid, tabular numerals) and WCAG AA contrast (`>= 4.5:1` body, `>= 3.0:1` muted/borders) across all 4 themes (`liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`).
   - Verify analytical DHO spring motion (`std.common.animation.spring`, `85–185 ms` settle, `C^1` retargeting, `0%` opacity overshoot, `<= 60 ms` `reduced-motion`).

3. **Domain 3 — Engine2D Vulkan, SIMD (`MMX` / `SSE2` / `SSE4.2` / `AVX2`) & Scalar CPU Quality & Perf:**
   - Extend `simd_kernels.spl` `_forced_simd_level` and capabilities for `"mmx"` (64-bit 2-px SWAR), `"sse"`/`"sse2"`/`"sse42"` (128-bit 4-px), `"avx2"` (256-bit 8-px), `"avx512"` (512-bit 16-px), and `"scalar"` (1-px oracle) with 100.00% bit-exactness.
   - Eliminate per-pixel gather/scatter & copyback loops in `simd_isa_provider.spl` via bulk `dst.write_span(...)` and zero-gather span routing.
   - Record honest provenance (`device_readback` vs `lavapipe_software_vulkan_icd` vs `WM_QUAL_STATUS_ENVIRONMENT_BLOCKED` on hosts without hardware Vulkan 1.x ICD).

4. **Domain 4 — Host WM Rendering Quality & Perf (`simple-os`, `src/app/wm_showcase/`):**
   - Optimize `CpuDesktopRenderer` bulk framebuffer init and benchmark `C0` (Scalar), `C1` (`MMX`/`SSE2`/`AVX2` Full Redraw), `C2` (SIMD Retained Damage-Clip), and `Engine2dWmFrameExecutor` GPU DrawIR at `1280x800` across 4 themes.
   - Prove `0` pixel diff between `C0` and `C1`/`C2` and capture multi-window desktops with 60-icon v2 Dock.

5. **Domain 5 — SimpleOS QEMU WM Rendering Quality & Perf (`simple-os`):**
   - Upgrade `desktop_visual_qualification.spl` to support `640x400` BGA and `1280x800` HD with 60-icon v2 vector dock glyphs and Golden Layering compliance.
   - Measure `C0`/`C1`/`C2` and IVSHMEM Host-Vulkan DrawIR (`VulkanCompositorBackend` honesty contract + `simpleos-wm-qualification-bundle-v1` schema), plus OVMF + GRUB QEMU boot/screendump verification (never `-kernel` or `isa-debug-exit`).

## 3. Carbon 30-Point Quality Acceptance Matrix (`>= 9.0/10` Target)

- **GUI (`gui_guide.md` 20 criteria):** Window Chrome, Visual Hierarchy, Glass Restraint, Contrast, Dark/Light Fidelity, Typography, Spacing, Iconography, Content Richness, Interactive Polish, Layout Proportions, Visual Balance, Color Harmony, Text Overflow/Clipping, Overlapping Elements, Affordances, State Feedback, Consistency, Whitespace Balance, Scroll/Overflow.
- **App Icons (`icon_guide.md` 10 criteria):** 16px Legibility, 64px Craft, Family Recognition, Dark Mode Pop, Light Mode Integration, Style Cohesion, Corner/Silhouette Precision, Contrast/Clearance, Symbolic Clarity, Zero Text/Numbers-in-Symbol.
