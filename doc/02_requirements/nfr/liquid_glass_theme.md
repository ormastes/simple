# Non-Functional Requirements: Optical Liquid Glass v2 (`liquid_glass_theme`)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Feature Requirements:** [liquid_glass_theme.md](../feature/liquid_glass_theme.md)
**Architecture Doc:** [liquid_glass_theme.md](../../04_architecture/liquid_glass_theme.md)
**Design Doc:** [liquid_glass_theme.md](../../05_design/liquid_glass_theme.md)

## NFR Targets

### NFR-LIQUID-001 — Provable WCAG AA (>= 4.5:1) & AAA (>= 7.0:1) Contrast Proof
- **Target:** Every text-bearing Optical Liquid Glass v2 surface (`liquid_light`, `liquid_dark`, and `liquid_*` overrides across all 8 apps) MUST achieve a worst-case relative luminance contrast ratio of `>= 4.5:1` (`>= 4500` milli) for UI controls/captions and `>= 7.0:1` (`>= 7000` milli) for primary body text and high-contrast mode, even when composited over adversarial white (`#FFFFFF`), black (`#000000`), saturated neon, or 2px checkerboard backdrops.
- **Verification Mechanism:** `LiquidGlassOpticalAuditV2` evaluates linearized BT.709 luminance mean $\mu_L$ and standard deviation $\sigma_L$ of the blurred backdrop before text paint, asserting worst-case post-scrim contrast ratio `worst_contrast_milli >= target_contrast_milli` in unit, integration, and `liquid_showcase` system specs.

### NFR-LIQUID-002 — O(1)/px Separable Gaussian Blur Scaling (up to 36px Radius)
- **Target:** The 3-pass separable sliding-window Gaussian blur algorithm MUST execute in $O(1)$ arithmetic operations per pixel independent of `blur_radius_px` across `[0, 36]` (`ratio(time(r=36) / time(r=4)) <= 1.15` for fixed `1280x800` framebuffer), allocate bounded scratch buffers released deterministically before return (`heap_release_sole_u32_array`), and perform zero timed framebuffer readbacks in the GPU device-present path.
- **Verification Mechanism:** Micro-benchmark & complexity harness over `640x480` and `1280x800` surfaces comparing `r=4`, `r=14`, `r=24`, and `r=36` wall-clock latency + CPU/GPU parity checks against `shaders/glass_material.comp` (v2), plus `gpu_runnable_scan.spl` gate PASS for GPU-offloadable kernels.

### NFR-LIQUID-003 — dt-Invariant Analytical Spring Accuracy (< 1e-6)
- **Target:** Closed-form analytical spring evaluation (`spring_eval_at` and `spring_step`) MUST agree with the exact continuous second-order damped harmonic oscillator solution within `< 1e-6` absolute position and velocity error across arbitrary timestep partitions (`1 x 100ms` vs `10 x 10ms` vs `100 x 1ms`), remain unconditionally stable for stiffness up to `2000.0` (eliminating Euler blow-up), and preserve $C^1$ position + velocity continuity upon mid-flight target changes.
- **Verification Mechanism:** Unit test oracle comparing stepped trajectories across heterogeneous `dt` sequences (`[0.100]`, `[0.016; 6]`, `[0.001; 100]`) and analytical reference formulas across underdamped ($\zeta < 1$), critically damped ($\zeta = 1$), and overdamped ($\zeta > 1$) regimes.

### NFR-LIQUID-004 — Zero Idle TUI CPU Wakes When Settled
- **Target:** When all active TUI `SpringAnimation` instances reach rest (`is_complete == true`), no shimmer wave is active (or reduced motion is enabled), and no pending resize/input/theme event exists, the TUI runtime (`TuiBackend` / event loop) MUST emit `0` screen renders, `0` ANSI stdout writes, and `0` periodic timer wakeups per second (`idle_wakeups == 0` over a 500ms+ idle window).
- **Verification Mechanism:** Instrumented `TuiBackend` dirty-render & wakeup counter spec asserting `render_count == 1` on initial draw, bounded frames during active spring transition, and `0` additional renders/writes after settling.

### NFR-LIQUID-005 — `prefers-reduced-motion` <= 80ms Collapse
- **Target:** When `prefers-reduced-motion` (`reduced_motion = true` or `data-wm-motion=reduced`) is active, all spring animations MUST collapse to a non-overshooting crossfade or snap whose total settling time is `<= 80 ms` (and `0 ms` under `data-wm-motion=off`), disabling parallax pointer rim travel, ripple ring expansion, and TUI progress shimmer animation.
- **Verification Mechanism:** Native compositor, DrawIR, Web CSS (`--motion-normal` / `@media (prefers-reduced-motion: reduce)`), and TUI assertions verifying `settle_time_ms <= 80` and `overshoot == 0.0`.

### NFR-LIQUID-006 — 100% Backward Compatibility with v1 `Engine2dGlassMaterialConfig` & Wire Contracts
- **Target:** Existing v1 `Engine2dGlassMaterialConfig` structs, `engine2d_draw_ir_glass_material_pixels`, `ThemeMaterialSemantics` SHA-256 hashes (`theme_material_sha256`), `theme-render-snapshot-wire-v1`, and `theme-changed-v1` wire encoders MUST retain 100% source and behavioral compatibility for unmodified callers and existing WM/GUI bitmap comparison gates.
- **Verification Mechanism:** Re-running existing `theme_package`, `theme_render_snapshot`, `theme_package_wire`, `theme_draw_ir_material`, and `simple_gui_liquid_theme_rendering_spec` suites alongside new v2 tests with zero broken v1 snapshots or hash drift.
