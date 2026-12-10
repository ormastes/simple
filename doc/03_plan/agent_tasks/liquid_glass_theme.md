# Agent Task Breakdown: Optical Liquid Glass v2 (`liquid_glass_theme`)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Knowledge Receipt:** [.spipe/liquid_glass_theme/knowledge_selection.sdn](../../.spipe/liquid_glass_theme/knowledge_selection.sdn)
**System Test Plan:** [liquid_glass_theme.md](../sys_test/liquid_glass_theme.md)
**Sidecar Lanes:** Parallel Carbon subagent lanes (`Lane 1`..`Lane 4` disjoint source trees; `Lane 5` integration/SPipe verification after implementation merge)
**Merge Owner:** Primary Carbon orchestrator (`work/liquid-glass-theme`)
**Final Reviewer:** Carbon Final Reviewer (exact-head diff review + `verify` gate + `wm_lane_boundary_check` + `gpu_runnable_scan` + `direct-env-runtime-guard`)

## 1. Pre-Pinned Shared Interfaces & Helper Names

Before spawning implementation subagents, the following shared types and entrypoints are frozen across lanes (matching [liquid_glass_theme.md](../../05_design/liquid_glass_theme.md)):

- `common.ui.liquid_glass_v2`: `LiquidGlassOpticalConfigV2`, `LiquidGlassOpticalAuditV2`, `g2_squircle_sdf`, `concentric_corner_radius`, `liquid_light_optical_config`, `liquid_dark_optical_config`, `liquid_glass_contrast_audit`
- `common.animation.spring`: `SpringConfig.{snappy, smooth, gentle, tactile, stiff, default_config, bouncy}`, `SpringAnimation.{create}`, `spring_eval_at`, `spring_step`, `spring_set_target`, `spring_collapse_reduced_motion`, `LiquidInteractionState`, `LiquidRippleWave`, `LiquidPillIndicator`
- `common.ui.theme_draw_ir_material`: `theme_draw_ir_surface_style` (unclamped `<= 36px` blur + `box-shadow-inset-*` preservation)
- `gc_async_mut.gpu.engine2d.draw_ir_glass_material`: `Engine2dGlassMaterialConfig` (unchanged v1), `Engine2dGlassMaterialConfigV2`, `engine2d_draw_ir_glass_material_v2_pixels`
- `app.ui.render.tui_liquid_palette`: `ColorCapability`, `Rgb24`, `TuiLiquidPalette`, `tui_liquid_palette_for_theme`, `blend_rgb_over`, `detect_terminal_color_capability`
- `app.ui.tui.screen`: `SgrState`, `Screen.draw_box_lit`, `Screen.draw_box_rounded_lit`
- `app.ui_showcase.liquid_showcase`: `liquid_showcase_build`, `liquid_showcase_render_gui`, `liquid_showcase_render_tui`

## 2. Parallel Subagent Lane Ownership (Disjoint File Sets)

| Lane | Owner Scope | Owned File Paths (Strict Partition) | Upstream Dependencies |
| --- | --- | --- | --- |
| **Lane 0 (Complete)** | Carbon Docs & Pipeline Architect | `.spipe/liquid_glass_theme/**`, `doc/01_research/**`, `doc/02_requirements/**`, `doc/03_plan/**`, `doc/04_architecture/**`, `doc/05_design/**` | `knowledge_registry.sdn` |
| **Lane 1** | Core Optical Tokens, Theme Packages & Analytical Springs | `config/themes/**`, `src/lib/common/animation/spring.spl`, `src/lib/common/ui/liquid_glass_v2.spl`, `src/lib/common/ui/theme_render_snapshot.spl`, `src/lib/common/ui/theme_draw_ir_material.spl`, `src/lib/common/ui/glass/**`, `src/lib/nogc_sync_mut/ui/theme_package.spl` | Lane 0 |
| **Lane 2** | Engine2D & Web Rasterizer: 3-Pass Gaussian Blur, G2 Squircle, Snell Meniscus, Schlick Fresnel, Scrim Solver | `src/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_material.spl`, `src/lib/gc_async_mut/gpu/engine2d/helpers/blur_kernel.spl`, `src/lib/gc_async_mut/gpu/engine2d/shaders/**`, `src/lib/gc_async_mut/gpu/browser_engine/**` | Lane 1 (`LiquidGlassOpticalConfigV2`, `LiquidGlassOpticalAuditV2`) |
| **Lane 3** | TUI 24-bit TrueColor Porter-Duff Glass, `\u{001b}` Fix, `SgrState`, Lit Borders & Eighth-Block Shimmer | `src/lib/nogc_sync_mut/tui/style.spl`, `src/app/ui.tui/screen.spl`, `src/app/ui.tui/backend.spl`, `src/app/ui.render/ansi.spl`, `src/app/ui.render/colors.spl`, `src/app/ui.render/border.spl`, `src/app/ui.render/progress.spl`, `src/app/ui.render/tui_liquid_palette.spl`, `src/app/ui.render/_TuiWidgets/**`, `src/app/llm_dashboard/tui/colors.spl` | Lane 1 (`ThemeRenderSnapshot`, `SpringAnimation`) |
| **Lane 4** | Compositor Animation Wiring + 8 GUI Surface Migrations + Flagship `liquid_showcase` | `src/os/compositor/**`, `src/os/desktop/**`, `src/os/apps/showcase_catalog/**`, `src/app/browser/**`, `src/app/ui.browser/**`, `src/app/ui.web/**`, `src/app/office/**`, `src/app/editor/**`, `src/lib/editor/70.backend/gui_backend.spl`, `src/app/llm_caret/**`, `src/app/llm_dashboard/gui/**`, `src/app/dashboard/**`, `src/app/web_dashboard/**`, `src/app/ui_showcase/**` | Lanes 1, 2, 3 |
| **Lane 5** | Unit/Integration/SPipe System Tests, Visual & TUI Captures, Generated Manual & Verify | `test/01_unit/**`, `test/02_integration/**`, `test/03_system/app/ui/feature/liquid_glass_theme_spec.spl`, `doc/06_spec/03_system/app/ui/feature/liquid_glass_theme_spec.md`, `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/**` | Lanes 1–4 |

## 3. Merge & Conflict Rules

1. No two lanes may modify the same file; shared interface tweaks requested by Lanes 2–4 go through Lane 1 / Merge Owner before merge.
2. Lane 2 must verify `gpu_runnable_scan.spl` reports zero newly blocked draw roots and preserve v1 `Engine2dGlassMaterialConfig` / `shaders/glass_material.comp` parity.
3. Lane 1 must verify `wm_lane_boundary_check.spl` reports zero new portable-WM violations across `src/lib/common/ui/**` and `src/lib/common/animation/**`.
4. Lane 3 must verify `NO_COLOR=1` and zero idle CPU wakeups before handoff to Lane 5.

## 4. Final Carbon Reviewer Sign-Off Checklist

- [ ] **Portable-WM Isolation:** `wm_lane_boundary_check.spl` passes with 0 new violations in `common.ui` / `common.animation`.
- [ ] **Env/Runtime Guard:** `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` pass with 0 violations.
- [ ] **GPU Offload Purity:** `src/app/gpu_lint/gpu_runnable_scan.spl` shows 0 new regressions on `engine2d` / `browser_engine`.
- [ ] **Optical & Accessibility Proofs:** `liquid_showcase` captures at `1280x800` (`liquid_light` & `liquid_dark`) and `LiquidGlassOpticalAuditV2` confirm `0px` interior distortion, `>= 4.5:1` AA, `>= 7.0:1` body/AAA, `r <= 36px` blur, and `<= 80ms` reduced-motion collapse.
- [ ] **Analytical Spring Proof:** `dt`-invariance `< 1e-6`, velocity-continuous retargeting, and `AnimationController` compositor wiring pass.
- [ ] **TUI Correctness & Idle Proof:** `\u{001b}` fix in `nogc_sync_mut/tui/style.spl`, `SgrState` fg/bg independence, directional `╭─╮` / `┏━┓` borders, eighth-block `▏..█` shimmer, `TrueColor`/`256`/`16`/`NO_COLOR` matrix, and `0` idle CPU wakes when settled all pass.
- [ ] **8-App Adoption & v1 Compatibility:** All 8 GUI surfaces reflect `liquid_light`/`liquid_dark`, and all pre-existing v1 `theme_*` / `Engine2dGlassMaterialConfig` specs remain green.
- [ ] **SPipe Cleanliness:** `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`; all `.md`/`.sdn` files are UTF-8 (no BOM) and LF-only; `/verify` reports `STATUS: PASS`.
