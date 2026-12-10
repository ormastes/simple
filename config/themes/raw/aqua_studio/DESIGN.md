# Clearwater Studio (`aqua`) Design Specification

## 1. Visual Identity

**Clearwater Studio** (`aqua_light`: *Clearwater Studio Daylight*, `aqua_dark`: *Clearwater Pro Graphite*) is Simple's zero-distortion executive studio desktop theme family. Whereas `liquid` (*Prism Hydro*) introduces physical Snell meniscus refraction along the outer bevel of floating glass chrome, `aqua` delivers razor-sharp architectural clarity with micro-satin translucency strictly confined to peripheral chrome and 100% opaque primary content wells (`#FFFFFF` light / `#1E1E20` dark).

## 2. Geometry & Optical Parameters

- **Continuous G2 Squircles**: `12px` windows/dialogs, `10px` cards/buttons/inputs, `6px` small checkboxes/chips.
- **Micro-Satin Vibrancy**: `blur(20px) saturate(140%)` (Daylight) and `blur(22px) saturate(145%)` (Pro Graphite) on menubars, titlebars, floating docks, sidebars, and modals only; `0px` refraction/dispersion (`bevel=0px`, `ior=1.000`).
- **Dual Keyline Craft**: `1px` outer hairline keyline (`rgba(0,0,0,0.12)` light / `rgba(0,0,0,0.58)` dark) paired with `1px` top-biased inner catchlight (`rgba(255,255,255,0.72)` light / `rgba(255,255,255,0.14)` dark).
- **Achromatic 2-Layer Shadows**: Soft ambient umbra + tight contact penumbra outside bounds; zero neon halos.
- **Patent-Clean Geometric Window Controls**: Crisp AA `─` `□` `×` capsules (`8px` gap), semantic hover, muted neutral when unfocused.
- **Low-Latency Studio Springs**: `180ms` (`zeta=0.96`, `<= 0.5%` overshoot) for window/focus choreography, `95ms` for hover/press, `0%` overshoot on color/opacity, `<= 60ms` reduced motion.

## 3. Verified Visual Captures (Carbon Cycle-4 `30 / 30 PASS`)

**Status:** Verified (`7.25 ms` full composite, `2.27 ms` incremental, `17.65:1` light / `16.51:1` dark WCAG AAA body contrast, `0px` interior refraction, `0` patent violations).

![Aqua Light Showcase](showcase_aqua_light.png)
![Aqua Dark Showcase](showcase_aqua_dark.png)
![Aqua Light WM Desktop](wm_desktop_aqua_light.png)
![Aqua Dark WM Desktop](wm_desktop_aqua_dark.png)
