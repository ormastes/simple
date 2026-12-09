# Detail Design: Optical Liquid Glass v2 (`liquid_glass_theme`)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Architecture Doc:** [liquid_glass_theme.md](../04_architecture/liquid_glass_theme.md)
**GUI Design:** [liquid_glass_theme_gui.md](liquid_glass_theme_gui.md)
**TUI Design:** [liquid_glass_theme_tui.md](liquid_glass_theme_tui.md)

## 1. Data Structures & Module Contracts

### 1.1 `src/lib/common/ui/liquid_glass_v2.spl` (Pure Portable-WM Contracts)

```simple
struct LiquidGlassOpticalConfigV2:
    # Geometry (G2 Squircle + Concentricity)
    corner_radius_px: i32              # Outer corner radius (22 for liquid family)
    squircle_exponent_milli: i32       # Superellipse p * 1000 (4600 = G2 squircle; 2000 = circular arc)
    concentric_padding_px: i32         # Padding used to derive nested R_inner (8px panel -> 14px)
    min_inner_radius_px: i32           # Lower clamp r_min (default 6)

    # Backdrop Blur (3-Pass Separable Sliding Gaussian, O(1)/px)
    blur_radius_px: i32                # [0..36], lifted from legacy 4px cap (surface=28, elevated=36)
    blur_passes: i32                   # Default 3 (Central Limit Theorem Gaussian)
    saturation_milli: i32              # Backdrop saturation (1850 light / 1900 dark)

    # Confined Outer-Meniscus Snell Lensing (0px interior distortion)
    meniscus_width_px: i32             # [0..10], rim-only refraction band; interior d > width => 0px shift
    ior_milli: i32                     # Glass index of refraction * 1000 (default 1490 -> n2 = 1.490)
    dispersion_milli: i32              # Micro R/B chromatic offset * 1000 (default 28 -> 0.028)

    # Dual-Angle Schlick Fresnel & Pointer-Reactive Rim
    fresnel_f0_milli: i32              # Dielectric base reflectance (default 40 -> F0 = 0.04)
    fresnel_rim_milli: i32             # Grazing Fresnel rim gain (default 780)
    specular_power: i32                # Specular glint exponent (default 36)
    specular_top_left_rgba: u32        # Key incident specular rim (ARGB)
    specular_bottom_right_rgba: u32    # Cool caustic bounce rim (ARGB)
    pointer_specular_boost_milli: i32  # Bounded cursor proximity boost [0..350]

    # Adaptive Luminance + Variance Scrim & Contrast Proof
    base_surface_rgba: u32             # Polarity base glass tint (ARGB)
    base_alpha_milli: i32              # Nominal glass alpha [0..1000]
    min_alpha_milli: i32               # Adaptive floor (default 580)
    max_alpha_milli: i32               # Adaptive ceiling (default 940)
    variance_gain_milli: i32           # Scrim boost weight per backdrop stddev (default 650)
    target_contrast_aa_milli: i32      # Default 4500 (4.5:1)
    target_contrast_aaa_milli: i32     # Default 7000 (7.0:1)
    text_primary_rgba: u32             # Polarity ink primary
    text_secondary_rgba: u32           # Polarity ink secondary

    # Accessibility & Mineral Fallback
    mineral_fallback_rgba: u32         # Frosted-porcelain solid tint when reduce_transparency = true
    reduce_transparency: bool          # Engages frosted-porcelain mineral mode
    reduced_motion: bool               # Collapses springs <= 80ms, freezes shimmer/pointer travel
    high_contrast: bool                # Enforces AAA (7000 milli) floor across all elements

struct LiquidGlassOpticalAuditV2:
    backdrop_mean_lum_milli: i32       # Linearized BT.709 mean luminance [0..1000]
    backdrop_std_lum_milli: i32        # Backdrop luminance standard deviation [0..500]
    applied_scrim_alpha_milli: i32     # Final alpha after adaptive luminance+variance tightening
    worst_contrast_milli: i32          # Worst-case post-scrim contrast * 1000 against text_primary_rgba
    passes_aa: bool                    # worst_contrast_milli >= 4500
    passes_aaa: bool                   # worst_contrast_milli >= 7000
    interior_distortion_px: i32        # Proven 0 for reading zone d_sdf > meniscus_width_px
    realized_blur_px: i32              # Actual blur radius painted (<= 36; 0 in mineral fallback)
    failure_reason: text               # "" when passing; diagnostic string if clamped/failed
```

### 1.2 `src/lib/common/animation/spring.spl` (Analytical Spring & Interaction State)

```simple
struct SpringConfig:
    stiffness: f64
    damping: f64
    mass: f64

    static fn snappy() -> SpringConfig:         # k=420.0, c=37.70, m=1.0 (zeta~0.92, ~210ms)
    static fn smooth() -> SpringConfig:         # k=300.0, c=34.64, m=1.0 (zeta=1.00, ~260ms)
    static fn gentle() -> SpringConfig:         # k=180.0, c=23.60, m=1.0 (zeta~0.88, ~360ms)
    static fn tactile() -> SpringConfig:        # k=520.0, c=37.40, m=1.0 (zeta~0.82, ~215ms)
    static fn stiff() -> SpringConfig:          # k=640.0, c=48.00, m=1.0 (zeta~0.95, ~175ms)
    static fn default_config() -> SpringConfig: # Alias of smooth()
    static fn bouncy() -> SpringConfig:         # k=260.0, c=22.00, m=1.0 (legacy compat, zeta~0.68)

struct SpringAnimation:
    config: SpringConfig
    from_value: f64
    to_value: f64
    init_disp: f64       # x0 - to_value at last anchor (retarget / create)
    init_vel: f64        # v0 at last anchor
    velocity: f64
    current: f64
    elapsed: f64         # time since last anchor
    reduced_motion: bool
    is_complete: bool

    static fn create(config: SpringConfig, from_val: f64, to_val: f64) -> SpringAnimation

struct LiquidRippleWave:
    active: bool
    origin_x: f64
    origin_y: f64
    radius_spring: SpringAnimation
    opacity_spring: SpringAnimation

struct LiquidPillIndicator:
    x_spring: SpringAnimation
    width_spring: SpringAnimation
    active_index: i32

struct LiquidInteractionState:
    hover_spring: SpringAnimation       # [0.0 .. 1.0], gentle
    press_spring: SpringAnimation       # [1.0 .. 0.97], tactile
    focus_spring: SpringAnimation       # [0.0 .. 1.0], snappy
    pointer_x: i32
    pointer_y: i32
    pointer_inside: bool
    ripples: [LiquidRippleWave]         # Bounded ring (max 4 concurrent ripples)
```

### 1.3 `src/app/ui.render/tui_liquid_palette.spl` & `src/app/ui.tui/screen.spl` (TUI Contracts)

```simple
enum ColorCapability:
    TrueColor     # COLORTERM=truecolor|24bit
    Palette256    # TERM=*256color*
    Ansi16        # Standard SGR 16-color terminal
    NoColor       # NO_COLOR non-empty or TERM=dumb

struct Rgb24:
    r: i32
    g: i32
    b: i32

struct TuiLiquidPalette:
    theme_id: text
    capability: ColorCapability
    z0_backdrop: Rgb24
    z1_sidebar: Rgb24
    z2_panel: Rgb24
    z3_focused: Rgb24
    z4_modal: Rgb24
    border_tl_specular: Rgb24
    border_br_shadow: Rgb24
    border_focus_tl: Rgb24
    border_focus_br: Rgb24
    ink_primary: Rgb24
    ink_dim: Rgb24
    accent: Rgb24
    shimmer_peak: Rgb24
    success: Rgb24
    warning: Rgb24
    error: Rgb24

struct SgrState:
    fg_seq: text
    bg_seq: text
    bold: bool
    dim: bool
    italic: bool
    underline: bool
```

## 2. Core Algorithms & Equations

### 2.1 Closed-Form Analytical Damped Harmonic Oscillator (`spring.spl`)
Let $\Delta_0 = x(0) - x_{\text{target}}$ (`init_disp`), $v_0 = \dot{x}(0)$ (`init_vel`), $m = \max(\text{mass}, 10^{-6})$, $k = \max(\text{stiffness}, 0.0)$, $c = \max(\text{damping}, 0.0)$, $\omega_0 = \sqrt{k / m}$, and $\zeta = c / (2\sqrt{k m})$.

- **Degenerate `k <= 0` or `reduced_motion == true`:**
  - If `reduced_motion`: collapse smoothly via critically-damped snap over $T_{\text{red}} = 0.080\text{ s}$ ($\omega_{\text{red}} = 92.0\text{ rad/s}$, $\zeta = 1.0$, zero overshoot, settles within $\le 80\text{ ms}$).
- **Underdamped ($\zeta < 1 - 10^{-6}$):**
  - $\omega_d = \omega_0 \sqrt{1 - \zeta^2}$, $A = \Delta_0$, $B = \frac{v_0 + \zeta \omega_0 \Delta_0}{\omega_d}$, $e = \exp(-\zeta\omega_0 t)$:
  - $x(t) = x_{\text{target}} + e \cdot (A \cos(\omega_d t) + B \sin(\omega_d t))$
  - $\dot{x}(t) = e \cdot \left((B\omega_d - \zeta\omega_0 A)\cos(\omega_d t) - (A\omega_d + \zeta\omega_0 B)\sin(\omega_d t)\right)$
- **Critically Damped ($|\zeta - 1| \le 10^{-6}$):**
  - $A = \Delta_0$, $B = v_0 + \omega_0 \Delta_0$, $e = \exp(-\omega_0 t)$:
  - $x(t) = x_{\text{target}} + e \cdot (A + B t)$
  - $\dot{x}(t) = e \cdot (B - \omega_0(A + B t))$
- **Overdamped ($\zeta > 1 + 10^{-6}$):**
  - $\gamma = \omega_0 \sqrt{\zeta^2 - 1}$, $r_1 = -\zeta\omega_0 + \gamma$, $r_2 = -\zeta\omega_0 - \gamma$, $c_1 = \frac{v_0 - r_2 \Delta_0}{r_1 - r_2}$, $c_2 = \Delta_0 - c_1$:
  - $x(t) = x_{\text{target}} + c_1 \exp(r_1 t) + c_2 \exp(r_2 t)$
  - $\dot{x}(t) = c_1 r_1 \exp(r_1 t) + c_2 r_2 \exp(r_2 t)$
- **Velocity-Continuous Retargeting (`spring_set_target`):**
  - Evaluates current $(x, v)$ at `anim.elapsed`, anchors `init_disp = x - new_target`, `init_vel = v`, `elapsed = 0.0`, `from_value = x`, `to_value = new_target`.
- **Rest Threshold:** `abs(x - to_value) < 0.0005` AND `abs(v) < 0.0005` snaps to exact `to_value`, `velocity = 0.0`, `is_complete = true`.

### 2.2 O(1)/px 3-Pass Separable Sliding-Window Gaussian Blur
- Given requested `blur_radius_px` $r \in [0, 36]$, compute integer kernel radii for 3 box passes matching Gaussian $\sigma = r / 2.0$ via Wells/Kovesi box-width factorization:
  - $w_{\text{ideal}} = \sqrt{\frac{12\sigma^2}{3} + 1}$, odd integer widths $d_1, d_2, d_3 \ge 1$.
- Each horizontal pass scans each row left-to-right maintaining running premultiplied `(r, g, b, a)` sums (`+ incoming - outgoing`) in **O(1) arithmetic operations per pixel** regardless of `r`. Vertical pass runs the same sliding window over columns across 3 alternating passes (`H -> V -> H -> V -> H -> V`), clamped at surface bounds and releasing intermediate `[i64]`/`[u32]` buffers before returning.

### 2.3 G2 Squircle SDF & Confined Meniscus Snell Lensing
- Corner quadrant distance $d_{\text{edge}} \ge 0$ inward from the G2 squircle perimeter (`p = squircle_exponent_milli / 1000.0`):
  - If $d_{\text{edge}} < 0$: outside surface (transparent / original framebuffer).
  - If $d_{\text{edge}} > \text{meniscus\_width\_px}$: **interior reading zone**, sampling displacement $(\Delta x, \Delta y) = (0, 0)$ (guaranteed 0px distortion).
  - If $0 \le d_{\text{edge}} \le w_m$: normalized rim progress $u = 1.0 - d_{\text{edge}} / w_m \in [0, 1]$, incident angle $\theta_i = (\pi/2) \cdot u^2 \cdot 0.45$, Snell transmitted angle $\theta_t = \arcsin(\sin(\theta_i) / n_2)$ ($n_2 = \text{ior\_milli} / 1000.0 = 1.490$), deflection $\delta = w_m \cdot \tan(\theta_i - \theta_t)$ along boundary normal $\hat{n}$. Dispersion (`dispersion_milli = 28`) shifts R and B symmetrically along $\hat{n}$.

### 2.4 Dual-Angle Schlick Fresnel Specular Rim
- Evaluate Schlick Fresnel along boundary rim ($u \in [0, 1]$ for $d_{\text{edge}} \le 2.5\text{ px}$):
  $$F(\theta) = \left(F_0 + (1 - F_0)(1 - \cos\theta)^5\right) \cdot \frac{\text{fresnel\_rim\_milli}}{1000.0}, \quad F_0 = \text{fresnel\_f0\_milli} / 1000.0$$
- Top-left directional weight $w_{\text{TL}} = \max(0, -0.707 \cdot n_x - 0.707 \cdot n_y)$ mixes `specular_top_left_rgba`; opposing bounce $w_{\text{BR}} = \max(0, 0.707 \cdot n_x + 0.707 \cdot n_y)$ mixes `specular_bottom_right_rgba`.
- If `not reduced_motion` and `pointer_inside`: compute normalized vector from pixel to pointer `(pointer_x, pointer_y)` with radial Gaussian falloff ($\sigma_p = 96\text{ px}$), modulating rim brightness up to `+pointer_specular_boost_milli / 1000.0`.

### 2.5 Adaptive Luminance + Variance Scrim Solver
- Compute BT.709 relative luminance $L = 0.2126 R_{\text{lin}} + 0.7152 G_{\text{lin}} + 0.0722 B_{\text{lin}}$ over a strided grid of the blurred backdrop beneath the surface to obtain mean $\mu_L$ and standard deviation $\sigma_L$.
- Starting from `alpha = base_alpha_milli`, increment scrim density proportionally to polarity mismatch + $\sigma_L \cdot \text{variance\_gain\_milli}$, clamping to `[min_alpha_milli, max_alpha_milli]`.
- Closed-loop binary/analytic search finds the minimum $\alpha_{\text{eff}} \in [\text{alpha}, \text{max\_alpha\_milli}]$ such that worst-case post-scrim luminance $L_{\text{worst}} = \operatorname{clamp}(\mu_L \pm \sigma_L \cdot (1 - \alpha_{\text{eff}}), 0, 1)$ blended with `base_surface_rgba` satisfies:
  $$\frac{\max(L_{\text{fg}}, L_{\text{bg}}) + 0.05}{\min(L_{\text{fg}}, L_{\text{bg}}) + 0.05} \ge \text{target\_contrast}$$
  where `target_contrast` is `7.0` (`high_contrast` / body text) or `4.5` (AA controls). Output metrics fill `LiquidGlassOpticalAuditV2`.

### 2.6 TUI Porter-Duff Compositing & SGR Attribute Preservation
- `blend_rgb_over(fg: Rgb24, bg: Rgb24, alpha_milli: i32) -> Rgb24` performs integer-rounded Porter-Duff `src-over` per channel (`(fg * a + bg * (1000 - a) + 500) / 1000`).
- `Screen._scan_token_style` updates `SgrState` tokens incrementally: CSI `\u{001b}[...m` splits semicolon parameters (`0` resets all, `1` sets bold, `2` sets dim, `3` sets italic, `4` sets underline, `22` clears bold/dim, `30..37`/`90..97`/`38;5;...`/`38;2;...` sets `fg_seq`, `40..47`/`100..107`/`48;5;...`/`48;2;...` sets `bg_seq`, `39` clears `fg_seq`, `49` clears `bg_seq`).

## 3. Error Handling & Safety Bounds

- `corner_radius_px` is clamped to `[0, min(w / 2, h / 2)]`.
- `blur_radius_px` is clamped to `[0, 36]`.
- `meniscus_width_px` is clamped to `[0, min(10, min(w, h) / 4)]`; if `w < 24` or `h < 24`, meniscus degrades safely so interior never goes negative.
- `mass <= 0.0` defaults to `1.0`; `dt < 0.0` is clamped to `0.0`.
- Buffer size check guards all Engine2D loops against `ENGINE2D_GLASS_MAX_WORK_PIXELS` (`67108864`).
- In TUI `NoColor` mode (`NO_COLOR` non-empty or `TERM == "dumb"`), all `fg_seq`/`bg_seq` emitters return `""`, guaranteeing 0 ANSI color bytes.

## 4. Verification Status & Approved Pure-Simple Captures

**Status:** Verified — **Carbon (`pro`) Cycle-4 Mac-Comparison Audit: `30 / 30 PASS`** (`7.25 ms` full composite `< 16ms`, `2.27 ms` incremental `< 4ms`, `97%` blur-cache hit, WCAG AAA `16.51:1–18.35:1` body / `7.04:1` 4-way stress scrim, `0` patent violations).

![WM Desktop — Liquid Dark](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_liquid_dark.png)
![Real OVMF UEFI SimpleOS QEMU WM — Liquid Dark](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/simpleos_qemu_wm_liquid_dark.png)
![Analytical Spring & C^1 Retargeting](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/spring_strip_6frame.png)
![4-Way Extreme Backdrop WCAG Scrim](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/backdrop_stress_scrim_4way.png)
