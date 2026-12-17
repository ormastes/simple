# GUI Apps Beauty, 4-Theme Fidelity, Springs & 60-Icon v2 System Specification

- **System Spec:** [gui_apps_beauty_theme_icon_v2_spec.spl](file:///C:/dev/simple/test/03_system/ui/gui_apps_beauty_theme_icon_v2_spec.spl)
- **Implementation:** [capture_all_suite.spl](file:///C:/dev/simple/src/app/liquid_showcase/capture_all_suite.spl), [studio_app_capture_gallery.spl](file:///C:/dev/simple/src/app/liquid_showcase/studio_app_capture_gallery.spl)
- **Status:** Active — 4/4 scenarios passed (`outcome=OK`)

## Scenario Manual

### 1. Unified 60-App + 31-Action Vector Icon Catalog v2
Verifies all 60 application icons (`G2 squircle` in `liquid_*` and `studio satin` in `aqua_*`, 5 `AppIconFamily` color families, 0 banned motifs, 6 scales `64/48/32/24/20/16 px`) and 31 toolbar/chrome action icons.

![60-App + 31-Action Liquid Dark Contact Sheet](../../image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_liquid_dark.png)

### 2. Golden Layering Law & Programmatic WCAG Contrast
- `--app-content-well` opacity >= `97%` (`alpha=255`), `0px` content blur, achromatic elevation shadows, geometric `─ □ ×` window capsules.
- Body text contrast `>= 16.51:1` across all 4 themes; CTA contrast `>= 4.58:1` (`aqua_dark` fixed to `4.794:1`); 4-way extreme optical glass scrim worst-case `>= 7.044:1`.

### 3. Closed-Form Analytical DHO Spring Motion
- Settle times: `85 ms` (`liquid_press`), `95 ms` (`liquid_crisp`), `135 ms` (`liquid_morph`), `175 ms` (`aqua_studio`).
- `C^1` velocity/position continuous retargeting (`true`), `0%` opacity overshoot, `prefers-reduced-motion` settle `5 ms` (`<= 60 ms`).

![DHO Spring Motion Proof Strip](../../image/03_system/ui/carbon_gui_quality_20261216/spring_animation_proof_strip.png)
