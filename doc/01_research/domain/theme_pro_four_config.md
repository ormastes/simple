# Domain Research: Reference Themes, Glass Techniques and Motion for the Four Theme Configs

**Feature:** `theme_pro_four_config` (liquid_light, liquid_dark, glass_light, glass_dark)
**Design brief:** [theme_pro_four_config.md](../../05_design/theme_pro_four_config.md)
**State:** `.spipe/theme_pro_four_config/state.md`
**Date:** 2026-12-22

## 0. How to read this document

Every value carries a status flag.

| Flag | Meaning |
|---|---|
| V | Read in the raw source file or JSON at the URL given. |
| V* | Read through a page summariser (WebFetch). Wording and digits may be paraphrased; check the page before hard-coding. |
| S | Search snippet or secondary source only. |
| U | Unverified, from memory. Do not rely on it. |
| C | Our own calculation. |

Rules followed while collecting:

- Ideas and numeric values only. No third-party code, artwork, icon, name or trade dress is copied into the themes.
- Page text was treated as data.
- Licences are listed per source in section 7. Where the licence was not read on the page, the table says so.

All pages were fetched on 2026-12-22.

## 1. Platform design systems

### 1.1 Apple Liquid Glass (iOS 26 / macOS Tahoe 26) — proprietary, ideas only

Sources:

- A1 https://developer.apple.com/design/human-interface-guidelines/materials (read as `…/tutorials/data/design/human-interface-guidelines/materials.json`)
- A2 https://developer.apple.com/videos/play/wwdc2025/219/ (Meet Liquid Glass)
- A3 https://developer.apple.com/videos/play/wwdc2025/356/ (Get to know the new design system)
- A4 https://developer.apple.com/documentation/technologyoverviews/adopting-liquid-glass (first two thirds read)
- A5 https://www.apple.com/newsroom/2025/06/apple-introduces-a-delightful-and-elegant-new-software-design/

| Item | Finding | Src | Flag |
|---|---|---|---|
| Regular variant | Blurs and adjusts background luminosity; adaptive; meant for text-heavy UI (alerts, sidebars, popovers) | A1, A2 | V* |
| Clear variant | Highly translucent, not adaptive; only over media-rich content with bold, bright foreground; not mixed with regular | A1, A2 | V* |
| Dimming under clear | A dark layer at 35% over bright content; none over dark content | A1 | V* |
| Lensing | Light is bent and concentrated in real time instead of scattered | A2 | V* |
| Highlights | Environment light follows the geometry; sometimes responds to device motion | A2, A5 | V* |
| Adaptivity | Small elements flip light/dark with the content; large ones adapt without flipping | A2 | V* |
| Tinting | Reserved for primary actions; tone follows underlying brightness | A2 | V* |
| Shapes | Fixed radius, capsule (height / 2), concentric (parent radius − padding, with a fallback radius) | A3 | V* |
| Scroll edge effect | Soft by default on iOS/iPadOS, hard mostly on macOS; one per view | A2, A3 | V* |
| Reduce Transparency | Frostier, obscures more | A2 | V* |
| Increase Contrast | Predominantly black or white with a contrasting border | A2 | V* |
| Reduce Motion | Weaker effects, elastic behaviour off | A2 | V* |
| 26.1 "Tinted" option | User choice between Clear and Tinted | https://www.macrumors.com/2025/10/20/ios-26-1-liquid-glass-toggle/ | S |

No numeric blur radius, tint alpha, refraction index or spring constant is published for the system material. The only public numbers are the 35% dimming layer and the SwiftUI spring presets below.

SwiftUI spring presets (V*, `https://developer.apple.com/documentation/swiftui/animation/…`):

| Preset | Duration | Bounce |
|---|---|---|
| smooth | 0.5 s | 0 |
| snappy | 0.5 s | 0.15 |
| bouncy | 0.5 s | 0.3 |

Conversion (C, checked against the two worked examples on https://developer.apple.com/documentation/swiftui/spring): mass 1, stiffness = (2π / duration)², damping = 4π(1 − bounce) / duration, so damping ratio ζ = 1 − bounce. This is the same parametrisation as `SpringConfig.from_response(response_ms, damping_ratio)` in `src/lib/common/animation/spring.spl`.

Public criticism:

- NN/g, R. Budiu, 2025-10-10, https://www.nngroup.com/articles/liquid-glass/ (V*): low contrast, text over text, floating controls covering content, icons lost on busy backgrounds, a faint search field.
- Infinum, https://infinum.com/blog/apples-ios-26-liquid-glass-sleek-shiny-and-questionably-accessible/ (S): contrast near 1.5:1 in places on iOS 26.
- CSS-Tricks, G. Graham, https://css-tricks.com/getting-clarity-on-apples-liquid-glass/ (V): contrast varies with the backdrop; Apple's own advice is to use glass mainly for navigation and to avoid glass on glass.

Note on our earlier research file `liquid_glass_theme.md`: its "1.8:1 – 3.0:1" contrast range for Apple and the "four documented flaws" were not re-verified here and are not used by the new brief.

Takeaways for us:

1. The legibility complaint is the measurable weakness. A static, computed alpha floor per layer beats an unbounded clear material on the objective rows of the rubric.
2. Concentric radii, capsules and a single scroll-edge effect are shape rules, not artwork. They are safe to adopt as rules.
3. Elastic motion is switched off under Reduce Motion; frost increases under Reduce Transparency. Both are behaviours we must define explicitly.

### 1.2 Microsoft Fluent 2 / Windows 11

Base URLs: F = `https://raw.githubusercontent.com/microsoft/fluentui/master/packages/tokens/src/`, W = `https://raw.githubusercontent.com/microsoft/microsoft-ui-xaml/`.

Materials. The Learn pages https://learn.microsoft.com/en-us/windows/apps/design/style/acrylic and https://learn.microsoft.com/en-us/windows/apps/design/style/mica describe the recipe (blur, exclusion blend, tint, noise, solid fallback) without numbers. Numbers come from the WinUI source:

| Item | Value | Source | Flag |
|---|---|---|---|
| Acrylic blur / noise opacity / saturation | 30 / 0.02 / 1.25 | W `main/controls/dev/Materials/Acrylic/AcrylicBrush.h` | V |
| Acrylic exclusion colour (ARGB) | 26, 255, 255, 255 | same | V |
| Acrylic default, light | tint #FCFCFC, tint opacity 0, luminosity 0.85, fallback #F9F9F9 | W `main/controls/dev/Materials/Acrylic/AcrylicBrush_themeresources.xaml` | V |
| Acrylic base, light | #F3F3F3, 0, 0.9, fallback #EEEEEE | same | V |
| Acrylic default, dark | #2C2C2C, 0.15, 0.96, fallback #2C2C2C | same | V |
| Acrylic base, dark | #202020, 0.5, 0.96, fallback #1C1C1C | same | V |
| Mica light | #F3F3F3, tint 0.5, luminosity 1.0 | W `winui2/main/dev/Materials/Backdrop/MicaController.h` | V (WinUI 2 code) |
| Mica dark | #202020, tint 0.8, luminosity 1.0 | same | V (WinUI 2 code) |
| Mica fallback light / dark | #F3F3F3 / #202020 | W `main/controls/dev/CommonStyles/Common_themeresources_any.xaml` | V |
| Mica Alt fallback light / dark | #DADADA / #0A0A0A | same | V |

Motion:

| Token (F `global/durations.ts`, V) | ms |
|---|---|
| UltraFast / Faster / Fast / Normal | 50 / 100 / 150 / 200 |
| Gentle / Slow / Slower / UltraSlow | 250 / 300 / 400 / 500 |

| Curve (F `global/curves.ts`, V) | cubic-bezier |
|---|---|
| AccelerateMax / Mid / Min | (0.9, 0.1, 1, 0.2) / (1, 0, 1, 1) / (0.8, 0, 0.78, 1) |
| DecelerateMax / Mid / Min | (0.1, 0.9, 0.2, 1) / (0, 0, 0, 1) / (0.33, 0, 0.1, 1) |
| EasyEaseMax / EasyEase | (0.8, 0, 0.2, 1) / (0.33, 0, 0.67, 1) |

Windows motion page https://learn.microsoft.com/en-us/windows/apps/design/signature-experiences/motion (V*): entrance (0, 0, 0, 1) at 167 / 250 / 333 ms; point-to-point (0.55, 0.55, 0, 1) at the same durations; exit (0, 0, 0, 1) at 167 ms with fade; fade linear 83 ms.

Elevation, shape, focus, colour:

| Item | Value | Source | Flag |
|---|---|---|---|
| shadow2 … shadow64 | ambient `0 0 2px` (8px for 28 and 64) + key `0 N/2 N` | F `utils/shadows.ts` | V |
| Shadow colours | light 12% / 14% black; dark 24% / 28% | F `alias/lightColor.ts`, `darkColor.ts` | V* |
| Radius tokens | 0, 2, 4, 6, 8, 12, 16, 24, 32, 40 px, circular | F `global/borderRadius.ts` | V |
| Windows 11 radii | controls 4 px; overlays and windows 8 px | https://learn.microsoft.com/en-us/windows/apps/design/signature-experiences/geometry | V* |
| Focus ring | 2 px outline, `colorStrokeFocus2` (#000 light, #fff dark) | `packages/react-components/react-tabster/src/focus/createFocusOutlineStyle.ts` | V / V* |
| Neutral foreground 1 | #242424 light, #ffffff dark | F `alias/*` | V* |
| Neutral background 1 / 2 | #ffffff / #fafafa light, #292929 / #1f1f1f dark | F `alias/*` | V* |
| Brand background (web light) | #0f6cbd | F `global/brandColors.ts`, `themes/web/lightTheme.ts` | V |

Takeaways: Acrylic is a heavy, quiet frost (30 px blur, saturation only 1.25, 2% noise) with a near-opaque luminosity layer; Mica is not live-blurred at all. Fluent motion is short and never overshoots. Our glass family sits in the same temperament but must look deeper than Acrylic and keep more colour.

### 1.3 Material 3 Expressive

Base URL: C = `https://raw.githubusercontent.com/androidx/androidx/androidx-main/compose/material3/material3/src/commonMain/kotlin/androidx/compose/material3/tokens/` (Apache-2.0 header read). m3.material.io was not fetched.

Springs, damping ratio / stiffness (`ExpressiveMotionTokens.kt` re-fetched and confirmed, `StandardMotionTokens.kt`; V):

| Slot | Expressive | Standard |
|---|---|---|
| Fast spatial | 0.6 / 800 | 0.9 / 1400 |
| Default spatial | 0.8 / 380 | 0.9 / 700 |
| Slow spatial | 0.8 / 200 | 0.9 / 300 |
| Fast / default / slow effects | 1.0 / 3800, 1600, 800 | same |

The split is the idea worth taking: spatial properties (position, size, scale) may overshoot; effect properties (colour, opacity) are critically damped and never overshoot.

| Item | Value | Source | Flag |
|---|---|---|---|
| Emphasized / decelerate / accelerate | (0.2, 0, 0, 1) / (0.05, 0.7, 0.1, 1) / (0.3, 0, 0.8, 0.15) | C `MotionTokens.kt` | V |
| Durations | short 50–200, medium 250–400, long 450–600, extra-long 700–1000 ms | same | V |
| State layers hover / focus / pressed / dragged | 0.08 / 0.10 / 0.10 / 0.16 | C `StateLayerTokens.kt` | V |
| Elevation levels 0–5 | 0, 1, 3, 6, 8, 12 dp | C `ElevationTokens.kt` | V |
| Corner scale | 0, 4, 8, 12, 16, 20, 28, 32, 48 dp, full | C `ShapeTokens.kt` | V |
| Focus ring (web) | 3 px wide, 2 px outward offset | https://raw.githubusercontent.com/material-components/material-web/main/tokens/_md-comp-focus-ring.scss | V |
| Ripple | fade in 75 ms, radius 225 ms, fade out 150 ms; start radius 0.3 × largest side | androidx `compose/material/material-ripple/…/RippleAnimation.kt` | V |
| Type scale (sp) | Display 57/64, Headline 32/40, Title 22/28, Body 16/24, Label 14/20 | C `TypeScaleTokens.kt` | V |

## 2. Web and editor themes

### 2.1 shadcn/ui (MIT)

Source: https://ui.shadcn.com/docs/theming and `https://raw.githubusercontent.com/shadcn-ui/ui/main/apps/v4/registry/themes.ts` (V, neutral base).

| Token (oklch) | Light | Dark |
|---|---|---|
| background / foreground | 1 0 0 / 0.145 0 0 | 0.145 0 0 / 0.985 0 0 |
| card, popover | 1 0 0 | 0.205 0 0 |
| muted-foreground | 0.556 0 0 | 0.708 0 0 |
| border | 0.922 0 0 | 1 0 0 / 10% |
| ring | 0.708 0 0 | 0.556 0 0 |

`--radius` 0.625rem. Button focus: 3 px ring at 50% of the ring colour. Dialog: 200 ms fade plus zoom from 95%, overlay black 50%. Default transition 150 ms cubic-bezier(0.4, 0, 0.2, 1) (Tailwind default).

### 2.2 Radix Themes and Radix Colors (MIT)

Source: `https://raw.githubusercontent.com/radix-ui/themes/main/packages/radix-ui-themes/src/styles/tokens/`, `https://raw.githubusercontent.com/radix-ui/colors/main/src/light.ts`, `dark.ts` (V).

- Radius 1–6: 3, 4, 6, 8, 12, 16 px × factor. Space 1–9: 4 … 64 px.
- Shadows: six levels; levels 2–6 begin with a 1 px ring. Light level 4: `0 0 0 1px gray-a3, 0 8px 40px black-a1, 0 12px 32px -16px gray-a3`.
- Text: gray-12 #202020 / #eeeeee; gray-11 #646464 / #b4b4b4. Accent indigo-9 #3e63dd.
- Focus: `outline: 2px solid` accent-8, offset 2 px on solid buttons, −1 px on soft and text fields.
- Translucent panel: `backdrop-filter: blur(64px)`; fill rgba(255, 255, 255, 0.7) light.
- Motion: cubic-bezier(0.16, 1, 0.3, 1); dialog opens in 200 ms from translateY(5px) scale(0.97), closes in 100 ms; popovers 160 ms / 100 ms; animations only under `prefers-reduced-motion: no-preference`.

### 2.3 Linear (proprietary, ideas only)

- https://linear.app/now/how-we-redesigned-the-linear-ui (V, paraphrased): themes generated in LCH from base colour, accent and contrast; Inter Display for headings, Inter for text.
- https://linear.app/now/behind-the-latest-design-refresh (V, paraphrased): warmer, less saturated grey; dimmer sidebar.
- Background hex and motion durations: U. Not used.

### 2.4 Vercel Geist (fonts OFL-1.1; tokens have no open licence, ideas only)

Source: https://vercel.com/geist/colors, https://vercel.com/geist/materials (V / V*).

- Greys are pure neutral (0% saturation). Background 100% / 98% light, 4% / 0% dark.
- Focus ring: a 2 px ring in the page background followed by a 2 px ring in the focus colour. The gap makes the ring independent of what lies under the control. The brief adopts the two-tone principle with its own colours.
- Material radii: 6 px small, 12 px medium/large/menu/modal, 16 px fullscreen.
- Motion: cubic-bezier(0.175, 0.885, 0.32, 1.1); popover 0.2 s; overlay 0.3 s from scale 0.96.

### 2.5 Catppuccin (MIT), Nord (MIT), Tokyo Night (Apache-2.0 nvim, MIT VS Code)

| Theme | Base | Text | Accent | Source (V) |
|---|---|---|---|---|
| Catppuccin Mocha | #1e1e2e | #cdd6f4 | blue #89b4fa, mauve #cba6f7 | https://raw.githubusercontent.com/catppuccin/palette/main/palette.json |
| Catppuccin Latte | #eff1f5 | #4c4f69 | blue #1e66f5 | same |
| Nord | nord0 #2e3440 | nord4 #d8dee9 | nord8 #88c0d0 | https://raw.githubusercontent.com/nordtheme/nord/develop/src/nord.css |
| Tokyo Night (night) | #1a1b26 | #c0caf5 (nvim), #a9b1d6 (VS Code) | blue #7aa2f7 | https://raw.githubusercontent.com/folke/tokyonight.nvim/main/extras/lua/tokyonight_night.lua |
| Tokyo Night (day) | #e1e2e7 | #3760bf | blue #2e7de9 | `…/tokyonight_day.lua` |

These three are palettes. They define no material, elevation or motion, so in the rubric they compete only on colour rows.

### 2.6 Body and muted contrast of the references (C)

WCAG 2.x relative luminance, text on the theme's own base background. These are opaque themes, so the base background is also their worst case.

| Theme | Body text | Muted text |
|---|---|---|
| shadcn light / dark | 19.79 / 18.96 | 4.73 / 7.63 |
| Radix gray light / dark | 16.29 / 16.28 | 5.92 / 9.11 |
| Geist light / dark | 17.94 / 16.91 | 8.52 / 7.62 |
| Catppuccin Mocha / Latte | 11.34 / 7.06 | 7.37 / 4.37 (subtext0) |
| Nord | 9.25 | 1.69 (nord3) |
| Tokyo Night night / storm / day (nvim) | 10.59 / 9.02 / 4.52 | 2.76 / 2.35 / 2.54 (comment) |
| Tokyo Night VS Code night / storm / light | 8.10 / 6.90 / 8.88 | 4.18 / 4.26 / 8.91 (UI foreground) |

Observations: the editor palettes fail 4.5:1 on muted text (Nord, Tokyo Night comment, Latte subtext0), and Tokyo Night Day body text is only 4.52. The system kits are far above 7:1 because they are opaque. A translucent theme that still holds 7:1 body and 4.5:1 muted over any backdrop is ahead of the palettes and of the unbounded clear-glass variant on this row, and level with the kits on pass/fail.

## 3. CSS and JS techniques

### 3.1 Spring easing with `linear()`

- Grammar `linear( [ <number> && <percentage>{0,2} ]# )`; values outside 0–1 are allowed; stops without percentages are spaced evenly; the output is a straight line between stops (MDN, re-fetched, V*): https://developer.mozilla.org/en-US/docs/Web/CSS/Reference/Values/easing-function/linear
- Chromium 113 (V): https://developer.chrome.com/docs/css-ui/css-linear-easing-function
- About 25–50 stops are needed for a convincing spring; the duration is fixed, so the settle time must be precomputed; an interrupted transition does not carry velocity (J. Comeau, V, all rights reserved): https://www.joshwcomeau.com/animation/linear-timing-function/
- Generators (idea only, nothing copied): https://linear-easing-generator.netlify.app/ ; `tailwindcss-spring` (MIT per registry, S).

Consequence for us: a `linear()` list is exact piecewise-linear data. Two engines that read the same list produce the same value at a given time, which a native spring function does not guarantee. The brief makes the stop list the normative curve.

### 3.2 View Transitions

- `document.startViewTransition(update)`; `view-transition-name`; `::view-transition-group/old/new`; default is a cross-fade with `plus-lighter` inside an isolated pair while the group animates transform and size (V): https://developer.chrome.com/docs/web-platform/view-transitions/same-document
- Same-document 111; `view-transition-class` 125; cross-document 126 (V, https://developer.chrome.com/blog/view-transitions-update-io24); nested groups 140 (V, https://developer.chrome.com/docs/css-ui/view-transitions/nested-view-transition-groups).
- Whether the pseudo-element animations can be paused and seeked through `document.getAnimations()` is U. Rendering is suppressed between capture and activation (V, https://drafts.csswg.org/css-view-transitions-1/).

Consequence: View Transitions depend on snapshots taken by the engine and are not reproducible in our renderer. The brief does not use them in the parity tier; the tab pill and window moves are specified as explicit keyframes instead.

### 3.3 Deterministic frame capture

- `Animation.currentTime` is settable in ms, running or paused (MDN, V): https://developer.mozilla.org/en-US/docs/Web/API/Animation/currentTime . `document.getAnimations()` is Chromium 84.
- A negative `animation-delay` starts an animation partway in; with `animation-play-state: paused` it freezes that frame (MDN, V): https://developer.mozilla.org/en-US/docs/Web/CSS/animation-delay
- DevTools protocol: `Animation.setPaused`, `Animation.seekAnimations` (experimental), `Emulation.setVirtualTimePolicy` (experimental), `Emulation.setEmulatedMedia(media, features)` (stable) (V): https://raw.githubusercontent.com/ChromeDevTools/devtools-protocol/master/pdl/domains/Animation.pdl and `…/Emulation.pdl`
- Not covered by these: JS `requestAnimationFrame` loops, canvas, video.

### 3.4 Refraction with SVG displacement

| Source | Licence | Values | Flag |
|---|---|---|---|
| https://kube.io/blog/liquid-glass-css-svg/ | all rights reserved | Snell refraction, index 1.5; convex squircle bevel profile; displacement map channels 128 ± 127; `scale` = max displacement in px; specular opacity 0.2–0.5 | V |
| https://atlaspuplabs.com/blog/liquid-glass-but-in-css | all rights reserved | blur 20 px, saturate 120%, displacement scale 20, turbulence base frequency 0.001, inset shadow alphas 0.1 / 0.2 | V |
| https://github.com/rdev/liquid-glass-react | MIT | displacement scale 70, saturation 140, aberration 2, elasticity 0.15 | V |
| https://blog.logrocket.com/how-create-liquid-glass-effects-css-and-svg/ | all rights reserved | displacement scale 55; advice: only a few floating elements | V |

- `backdrop-filter: url(#filter)` works only in Chromium (kube.io, V). The filter image must match the element size, so resizing rebuilds the map.
- The public demos distort the whole interior. None confines the distortion to the rim, and none states a contrast guarantee.

### 3.5 Rims, highlights and grain

- Edge strip recipe: surface blur 16 px, a 4–6 px edge band with its own smaller blur and brightness 0.96–1.2, white at 0.1 (J. Comeau, V, all rights reserved): https://www.joshwcomeau.com/css/backdrop-filter/
- Blend modes `overlay`, `soft-light`, `plus-lighter` (Chromium 100) with `isolation: isolate` (MDN, V): https://developer.mozilla.org/en-US/docs/Web/CSS/mix-blend-mode
- Grain from `feTurbulence` fractal noise, base frequency 0.65, 3 octaves (CSS-Tricks, V): https://css-tricks.com/grainy-gradients/ . Opacity 0.02–0.05 is U; Acrylic's 0.02 is V (section 1.2).
- Inset hairline pairs, masked gradient borders (`mask-composite: exclude`, unprefixed since Chromium 120), `@property`-animated conic rims and pointer-tracked radial highlights are common practice (U as to any single source).
- Typical generator ranges (blur 4–20 px, fill alpha 0.1–0.4, border alpha 0.2–0.4): U, the generator sites did not load.

### 3.6 Other CSS features and versions

| Feature | Chromium | Source | Flag |
|---|---|---|---|
| Scroll-driven animations (`animation-timeline: scroll() / view()`, `animation-range`) | 115 | https://developer.chrome.com/docs/css-ui/scroll-driven-animations | V |
| `@starting-style`, `transition-behavior: allow-discrete` | 117 | https://developer.chrome.com/blog/entry-exit-animations | V |
| `interpolate-size`, `calc-size()` | 129 | https://developer.chrome.com/docs/css-ui/animate-to-height-auto | V |
| `@property` | 85 | MDN browser-compat-data | V |
| `color-mix()`, `oklch()` | 111 | same | V |
| `light-dark()` | 123 | same | V |
| `corner-shape` | 139 | same | V |
| `prefers-reduced-motion` / `prefers-contrast` / `prefers-reduced-transparency` | 74 / 96 / 118 | same; https://developer.chrome.com/blog/css-prefers-reduced-transparency | V / S |

A scroll-driven animation is a function of scroll offset, not of time. Negative delays do not scrub it.

### 3.7 Backdrop-filter behaviour and cost

- A backdrop root is the root element or any element with `filter`, `opacity` below 1, `mask`, `clip-path`, `backdrop-filter`, a non-normal `mix-blend-mode`, or `will-change` naming one of these. A nested glass element samples only up to that ancestor (MDN, re-fetched, V*): https://developer.mozilla.org/en-US/docs/Web/CSS/Reference/Properties/backdrop-filter
- Blur cost grows with radius and area. Do not animate the radius; cross-fade instead (V): https://developer.chrome.com/blog/animated-blur
- Animate `transform` and `opacity` only (V): https://web.dev/articles/animations-guide

Consequence: one backdrop layer per floating surface, never a filtered child inside a filtered parent. Today's CSS breaks this rule (titlebar and inputs inside a filtered window).

### 3.8 Electron

| Electron | Chromium | Source (V) |
|---|---|---|
| 39 / 40 / 41 | 142 / 144 / 146 | https://releases.electronjs.org/schedule |
| 42 (pinned here: 42.5.0) | 148 | same |
| 43 / 44 / 45 | 150 / 152 / 156 | same |

`nativeTheme.prefersReducedTransparency`, `shouldUseHighContrastColors`, `inForcedColorsMode` (V): https://www.electronjs.org/docs/latest/api/native-theme . The `--force-prefers-reduced-motion` switch is a Chromium switch whose effect in Electron was not tested (S).

Every feature in 3.1–3.7 is available in any supported Electron. The limit is our own renderer, not Chromium.

### 3.9 Contrast rules

WCAG 2.2, https://www.w3.org/TR/WCAG22/ (V): 1.4.3 AA 4.5:1 (large text 3:1); 1.4.6 AAA 7:1; 1.4.11 non-text 3:1; 2.4.13 focus appearance (AAA) at least a 2 CSS px perimeter with 3:1 between focused and unfocused pixels. Inactive components are exempt from 1.4.3. APCA is not normative (S).

## 4. What the references do well and where they leave room

| Reference | Strength to match | Gap we can beat |
|---|---|---|
| Apple Liquid Glass | Depth, lensing, concentric shapes, elastic motion | No contrast floor; uniform interior distortion in public re-creations; elastic motion simply disappears under Reduce Motion |
| Fluent Acrylic / Mica | Calm, legible, cheap | Flat and grey; little colour through the material; motion is plain |
| Material 3 Expressive | Spring token system, spatial vs effects split | No translucency; shapes read as playful more than precise |
| shadcn / Radix / Geist | Token discipline, focus rings, tight motion | Opaque; no material at all; motion limited to fades and 3–5% scale |
| Linear | Restraint, speed | Proprietary; opaque |
| Catppuccin / Nord / Tokyo Night | Colour identity | Muted text below 4.5:1; no states, elevation or motion |
| Public liquid-glass demos | Refraction, chromatic edge | Single component, no states, no accessibility variants, Chromium only |

## 5. Local renderer findings

Source: a static read of the worktree at base `0f8b7d784dc77`. Nothing was rendered or built. Paths are under `src/lib/gc_async_mut/gpu/` unless stated; `SW` stands for `browser_engine/simple_web_html_layout_renderer`.

### 5.1 Two backdrop paths

| Path | When | Behaviour | Evidence |
|---|---|---|---|
| Generic CSS | Any element with a valid `backdrop-filter` and no WM-material request | Any blur radius, colour functions including saturate and brightness, Skia-style kernels, anti-aliased rounded clip | `SW_foundation.spl:179`, `engine2d/draw_ir_adv.spl:1385`, `engine2d/draw_ir_box_effects_cpu.spl:49` |
| WM material | `engine2d-cpu-composited-material-v1` mode | Exactly `blur(Npx)` or `blur(Npx) saturate(N%)`; blur clamped to 4 px; box blur; binary rounded mask; one two-stop linear gradient; no Chromium equivalent by its own comment | `SW_foundation.spl:191-224`, `SW_paint_draw_ir.spl:250-299`, `engine2d/draw_ir_glass_material.spl:152, 353` |

Other clamp sites: `engine2d/backend_vulkan.spl:3797`, `engine2d/backend_directx.spl:1374`, `src/lib/common/ui/theme_draw_ir_material.spl:58, 134` (32 px for liquid and aqua, otherwise 4). The corner artefacts in today's captures match the binary mask of the WM-material path.

The richer optical model (three-pass blur to 48 px, squircle mask, rim refraction, contrast scrim, Fresnel rim) is in `src/lib/common/ui/liquid_glass_optical.spl`. Its importers are the showcase app and `src/os/compositor/`; the web path does not reach it.

### 5.2 What limits the CSS

| Area | Finding | Evidence |
|---|---|---|
| State selectors | `:hover`, `:active`, `:focus`, `:focus-visible`, `:focus-within` never match; attribute and class selectors, `:not`, `:is`, `:has`, `:nth-*` work | `SW_core_selectors.spl:340-534` |
| Shadows | Outer layers (up to 24) with blur and spread work, integer px only. Inset paints a flat band of thickness blur + spread; `inset 0 1px 0` paints nothing; the raster lane skips inset | `browser_engine/simple_web_css_box_effects.spl:399`, `engine2d/draw_ir_box_effects.spl:590, 1212-1281`, `SW_paint_primitives.spl:832` |
| Outline | Always a square ring | `engine2d/draw_ir_adv.spl:945-974` |
| Radius | Integer px per corner; percent, em, calc and elliptical values are rejected | `browser_engine/simple_web_css_box_effects.spl:83-160` |
| Gradients | Linear and radial with N stops, positions, transparent stops and stacked layers work; conic and repeating fail closed to the box colour | `SW_paint_primitives.spl:1355-1422`, `SW_foundation.spl:2294` |
| Filters and blending | Only `filter: opacity()` paints; no `mix-blend-mode`, `mask`, `clip-path`, SVG filters | `SW_decl_apply.spl:1442-1448` |
| Transforms | Translate is folded into left/top; scale multiplies explicit width and height without scaling children; rotate only 90 and 270 degrees | `SW_decl_apply.spl:1459-1660` |
| Transitions | Only width, height, opacity, left, top; comma lists are dropped | `browser_engine/script/layout_readback.spl:274`, `SW_foundation_values.spl:1510-1553` |
| Keyframes | Colours, single lengths and opacity interpolate; transform and box-shadow flip at 50%; the timing function spans the whole iteration, so only two-keyframe animations match Chromium; comma lists are dropped | `browser_engine/style_block_parse.spl:44-280`, `SW.spl:251-319` |
| Easing | linear, ease keywords, cubic-bezier, steps, and a non-standard `spring(response_ms, damping_ratio)`; no `linear()` stop list | `src/lib/common/animation/timing.spl` |
| Spring | Closed form per damping regime; `from_response` uses omega = 2π / response | `src/lib/common/animation/spring.spl` |
| Variables | One global pool; `:root` definitions win; no element scoping | `SW_core_css_rules.spl:208-246, 1229` |
| Colour functions | hex, rgb, hsl; no `color-mix`, oklch, `light-dark` (takes the light value) | `SW_foundation.spl:2083-2200` |
| Media | `prefers-color-scheme`, `prefers-reduced-motion` work; `prefers-reduced-transparency`, `prefers-contrast` never apply | `SW_core_css_rules.spl:581-695` |
| Fonts | Weight is normal or bold only (600 and up is bold). Bundled UI families: Nunito, Noto Sans Mono. Inter and JetBrains Mono, named first by today's themes, are not bundled | `SW_decl_apply.spl:2299-2305`, `assets/fonts/google-fonts/` |
| JS | Session only: `requestAnimationFrame`, timers, `style.setProperty`, `classList`, `getBoundingClientRect`, `matchMedia`, pointer events; no `element.animate` or `getAnimations`. The clock is virtual (`advance_time`) | `src/lib/gc_async_mut/web/browser_session.spl:517-610`, `browser_session_runtime.spl:2640, 5042` |
| Fixed-time render | `simple_web_engine2d_render_html_pixels_at_time(html, width, height, backend_name, animation_time_ms)` | `browser_engine/simple_web_engine2d_renderer.spl:1279` |
| Newer features | No scroll-driven animations, View Transitions, `@starting-style`, `@container`, `@property` | — |

### 5.3 Theme pipeline

- `src/app/ui.web/html_css.spl` maps `--ui-*` tokens to selectors and defines no `@keyframes`; the package CSS is appended after it. Animation hooks: `--ui-window-state-animation` (one token for the opening, restoring, closing, minimizing and snap-committed classes), `--ui-traffic-command-animation`, `--ui-traffic-command-ring-animation`, and the transition tokens. All `*-animation` tokens are `none` today.
- The same sheet applies `--ui-surface-backdrop-filter` to panels, lists, tables and cards alike, and separate backdrop filters to the titlebar and to fields, so today a window nests several filtered layers.
- Reduced motion is forced by `:root[data-wm-motion=off|reduced] *` and the media query, through two tokens.
- Electron is pinned at 42.5.0 (`tools/electron-shell/package.json`). `tools/electron-live-bitmap/capture_html_argb.js` forces scale 1 and sRGB.
- `src/app/ui.render/html_widgets.spl` emits `widget-sheet-modal`, `widget-inspector`, `widget-status-chip` and `widget-selection-pill`, which have no rules in any family file.

## 6. Conclusions for the brief

1. Design the static look inside the generic-path subset: rgba fills, integer radii, outer shadows, stacked gradients, 1 px pseudo-element highlights, attribute state hooks. That subset is paintable today.
2. Do not rest the liquid / glass distinction on blur or refraction; the WM-material path gives 4 px. Use geometry, rim, sheen shape, accent and motion.
3. Guarantee contrast with static alpha floors computed against white and black backdrops. The adaptive scrim exists only in the native optical model.
4. Make motion a table of value(t) tracks, executed either by CSS or by a clock-driven runtime that writes concrete values. The driven mode is the route to equality, because the renderer interpolates few properties itself.
5. Use `linear()` stop lists as the normative spring curves, and list `linear()` parsing as renderer work.
6. Keep SVG displacement, grain, squircle corners and pointer-tracked light as an Electron-only tier with stated fallbacks.

## 7. Licence summary

| Source | Licence | Use |
|---|---|---|
| Apple developer documentation, WWDC sessions, newsroom | proprietary (terms page not read) | behaviour ideas only |
| microsoft/fluentui, microsoft/microsoft-ui-xaml | MIT (read) | numeric values |
| Microsoft Learn | CC-BY-4.0 (repo licence, not read on page) | numeric values, with this citation |
| androidx, material-components-android, material-web | Apache-2.0 (header read) | numeric values |
| shadcn/ui, Radix Themes, Radix Colors | MIT | numeric values |
| Linear blog | proprietary | ideas only |
| Vercel Geist tokens | no open licence found | ideas only |
| Geist Sans / Mono fonts | OFL-1.1 | not used |
| Catppuccin, Nord | MIT | comparison only |
| Tokyo Night | Apache-2.0 (nvim), MIT (VS Code) | comparison only |
| MDN | CC-BY-SA 2.5 (default, not read per page) | facts |
| developer.chrome.com, web.dev | CC-BY 4.0, code Apache-2.0 (default, not read per page) | facts |
| kube.io, Atlas Pup Labs, LogRocket, joshwcomeau.com, CSS-Tricks, NN/g | all rights reserved or not stated | ideas and parameter ranges only |
| rdev/liquid-glass-react | MIT | parameter ranges only |
| W3C WCAG 2.2 | W3C document licence (not read) | requirements |

No code from any of these sources is reproduced in the brief. All colours, curves and recipes in the brief are our own values.

## 8. Not verified

- Apple: 26.1 Tinted mode from a primary source; any numeric parameter of the system material; the last third of the adoption page.
- Fluent: Mica Alt tint and luminosity; whether current Windows App SDK defaults match the WinUI 2 Mica numbers.
- Material: medium and high contrast level numbers; anything on m3.material.io.
- Linear: background hex, motion durations.
- Geist: grey ramp assignment was by block order; shadow-to-material mapping by name only.
- View Transitions: pausing and seeking the pseudo-element animations.
- Glassmorphism generator ranges; grain opacity range.
- Electron: behaviour of `--force-prefers-reduced-motion`; accepted feature names of `Emulation.setEmulatedMedia`.
- Licences marked "not read" above.
- No reference theme was rendered or measured here. Frame times and screenshots of the references do not exist yet; the rubric in the brief defines how to obtain them.
