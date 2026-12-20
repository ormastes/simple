# Simple Studio App Icon, Glyph & Theme Material Guide

> **MANDATORY REVIEW ENTRYPOINT**: Every GUI, WM, launcher, dock, toolbar, or
> TUI icon implementation and every Carbon (`pro`) or LLM visual audit MUST
> read **both** [gui_guide.md](gui_guide.md)
> and this guide (`icon_guide.md`) in full before authoring primitives or grading
> rendered artifacts.

---

## 1. Core Optical Philosophy & How We Beat macOS Icons

Modern desktop icon suites often fail on three predictable fronts: inconsistent
optical mass between system and developer apps, muddy sub-pixel blurring when
scaling 512px artwork down to `16px`–`24px` toolbar buttons, and blinding
pure-white `#FFFFFF` container plates that burn into dark-mode docks.

Simple's Pure-Simple icon architecture solves all three in vector code
(`Engine2D` + `CompositorBackend` / `rendering_primitives.spl`) with zero
rasterized third-party icon packs:

1. **Unified Optical Weight & Silhouette Discipline**: Every app icon occupies an
   exact `82%` safe area centered in a shared outer container geometry and uses a
   calibrated focal-stroke-to-plate ratio (`>= 7.0:1` WCAG AAA focal contrast,
   `>= 4.5:1` WCAG AA accent contrast). A user scanning a 12-icon Dock or
   46-app Launcher experiences one studio craft standard rather than mismatched
   weight and perspective.
2. **Integer Stroke Snapping at Small Sizes (`16 / 20 / 24 px`)**: Instead of
   blindly downsampling a `64x64` vector or bitmap, Simple icons snap strokes,
   gaps, and anchor coordinates to explicit pixel grids per target scale:
   - `16x16` (Tabs / Menus / Status): strictly `1px` integer-aligned strokes (`x`,
     `y`, `w`, `h` whole integers, zero half-pixel blur) and `>= 1px` clear gap.
   - `20x20` (Sidebar / Tree / Inspector): `1.25–1.5px` crisp strokes on an
     even `16x16` safe-area grid.
   - `24x24` (Titlebar / Unified Toolbar): `1.5px` strokes (horizontal/vertical
     bars snapped to integer bounds, diagonals anti-aliased cleanly).
   - `48x48` (Dock / Taskbar) & `64x64` (Master): `2.0px` / `2.5px` focal strokes
     with grounded drop separation and secondary accent detail.
3. **Theme-Adaptive Tonal Tuning (`liquid` & `aqua`, Dark & Light)**:
   - We **ban** pure-white `#FFFFFF` full-plate square boxes in dark themes.
   - All 46 app icons sit on calibrated deep studio-jewel gradients (`L <= 0.090`
     base luminance) with per-theme tonal deltas:
     - `liquid_dark` (*Abyssal Prism*): deep glare-clamped base plate + cool
       Fresnel specular rim + confined `1.5px` perimeter meniscus (`ior = 1.48`).
     - `liquid_light` (*Crystal Daylight*): `+6` sRGB channel lift (`<= +5%`
       luminance, keeping focal strokes `>= 7.5:1`) + crisp daylight top-rim
       catchlight and soft translucent contact shadow.
     - `aqua_light` (*Clearwater Studio Daylight*): `+4` micro-satin lift, `-6%`
       chroma saturation, `0px` optical refraction/dispersion, dual hairline
       satin border.
     - `aqua_dark` (*Clearwater Pro Graphite*): `-3` dark graphite tune, `-8%`
       chroma saturation, `0px` dispersion, machined-edge top catchlight.
4. **Pure-Simple Procedural Vector Authority**: Icons render identically across
   Host WM (`Engine2D` + `libspl_winit.dll`), SimpleOS QEMU BGA framebuffer
   (`CompositorBackend`), Web/HTML CSS/SVG export, and 24-bit TrueColor TUI
   (`2-char` fixed-width ANSI RGB badges).

---

## 2. Canonical Keyline Grid & Multi-Scale Sizes

### 2.1 Scale Ladder & Safe-Area Metrics

| Context | Canvas (`px`) | Safe Area (`82%`) | Margin (`px`) | `liquid` Corner Radius (`r = 22.5%`, `n = 4.2`) | `aqua` Corner Radius (`r = 18.5%`) | Min Stroke (`px`) | Min Gap (`px`) | Container Plate |
|---------|---------------|-------------------|---------------|------------------------------------------------|-------------------------------------|-------------------|----------------|-----------------|
| **Master Reference** | `64 x 64` | `52 x 52` (`6..58`) | `6` | `14 px` (`round(0.225 * 64)`) | `12 px` (`round(0.185 * 64)`) | `2.5 px` | `2.5 px` | Full 5-layer stack |
| **Dock / Taskbar** | `48 x 48` | `40 x 40` (`4..44`) | `4` | `11 px` (`round(0.225 * 48)`) | `9 px` (`round(0.185 * 48)`) | `2.0 px` | `2.0 px` | Full 5-layer stack |
| **Launcher / Grid** | `32 x 32` | `26 x 26` (`3..29`) | `3` | `7 px` (`round(0.225 * 32)`) | `6 px` (`round(0.185 * 32)`) | `1.5 px` (H/V `2px`) | `1.5 px` | Full stack, simplified secondary detail |
| **Titlebar / Toolbar** | `24 x 24` | `20 x 20` (`2..22`) | `2` | `5 px` (if pill badge) / `0` (glyph) | `4 px` (if pill badge) / `0` (glyph) | `1.5 px` | `1.5 px` | Containerless monochrome/tinted glyph or app micro-badge |
| **Sidebar / Row** | `20 x 20` | `16 x 16` (`2..18`) | `2` | `0` (containerless glyph) | `0` (containerless glyph) | `1.25–1.5 px` snapped | `1.25 px` | Containerless single-layer vector |
| **Tab / Menu / Micro** | `16 x 16` | `12 x 12` (`2..14`) | `2` | `0` (containerless glyph) | `0` (containerless glyph) | `1.0 px` (integer!) | `1.0 px` | Containerless orthogonal integer-snapped vector |
| **24-Bit TUI Badge** | `2 chars x 1 row` | `2` ASCII cells | `0` | ANSI `[XX]` or solid TrueColor block | ANSI `[XX]` or rounded box cell | `1 cell` | `N/A` | `\x1b[48;2;R;G;Bm` plate + `\x1b[38;2;R;G;Bm` 2-char glyph |

### 2.2 Corner Geometry Equations

- **`liquid` Family (`liquid_dark`, `liquid_light`) — G2 Squircle (`n = 4.2`)**:
  - Superellipse curve inside each corner quadrant of radius `r = round(0.225 * S)`:
    $$|x / r|^{4.2} + |y / r|^{4.2} = 1$$
  - Rasterized with `1.25 px` analytical smoothstep anti-aliasing (`superellipse_rect`
    / `liquid_glass_optical` SDF). Compared to standard circular fillets (`n = 2`),
    curvature starts smoothly along straight edges with zero tangent shock, and
    compared to `n = 4.0`, `n = 4.2` tightens the corner shoulder slightly so the
    confined perimeter meniscus reflects cleanly around the `110°` studio key light.
- **`aqua` Family (`aqua_light`, `aqua_dark`) — Studio Micro-Satin (`r = 18.5%`)**:
  - Crisp satin rounded square with `r = round(0.185 * S)` (`12px` at `64x64`,
    `9px` at `48x48`, `6px` at `32x32`), rasterized via `rounded_rect_aa` with
    `0px` optical refraction (`ior = 1.000`, `bevel = 0px`, `dispersion = 0px`).

### 2.3 Keyline Shapes Inside the `82%` Safe Area

All focal vector motifs inside the `64x64` master (`52x52` safe area, center
`(32, 32)`) snap to one of four optical keylines so visual mass remains identical
across categories:

| Keyline Type | `64x64` Bounds | `48x48` Bounds | Target Visual Mass | Used For |
|--------------|----------------|----------------|--------------------|----------|
| **Circle / Disc** | Diameter `38 px` (`r = 19`) | Diameter `28 px` (`r = 14`) | `~1,134 px^2` | `browser`, `clock`, `color_picker`, `media_player`, `minesweeper`, `music_player` |
| **Square / Card** | `34 x 34 px` | `26 x 26 px` | `~1,156 px^2` | `terminal`, `calculator`, `calendar`, `wm`, `image_viewer`, `devhub`, `liquid_showcase` |
| **Portrait Sheet** | `30 x 38 px` | `22 x 28 px` | `~1,140 px^2` | `editor`, `word`, `sheets`, `notes`, `log_viewer`, `pdf_viewer`, `todo`, `solitaire` |
| **Landscape / Folder** | `38 x 30 px` | `28 x 22 px` | `~1,140 px^2` | `files`, `mail`, `slides`, `planner`, `ssh_client`, `system_monitor`, `network_monitor` |

### 2.4 Scale Simplification & Integer-Snapping Rules

1. **Level of Detail (LOD) Ladder**:
   - `64x64` / `48x48`: Primary focal geometry + secondary accent element (e.g.,
     prism cursor, status dot, highlight bar) + `1px` glyph grounding shadow.
   - `32x32`: Omit micro-ticks (`<= 1px` ticks on clock/dial/ruler); keep primary
     silhouette + at most 1 accent mark.
   - `24x24` / `20x20` / `16x16`: Single-tone vector glyph (or dual-opacity
     `100%` / `65%` stroke), **no outer squircle container** in toolbars/tabs/menus
     unless explicitly rendered as an app-switcher badge. All horizontal and
     vertical segments MUST align on exact integer `(x, y)` coordinates with
     `thickness = 1` (`16px`) or `2` (`32/48px`).

---

## 3. Studio Material & Lighting Stack (`liquid` & `aqua`, Dark & Light)

### 3.1 Lighting Geometry & Layer Order (Bottom -> Top)

Every app icon container uses a **top-lit `110°` studio key light** (elevation
above and `20°` left of vertical, matching the desktop chrome specular axis):

1. **Layer 1 — Grounded 2-Layer Achromatic Elevation Shadow**:
   - Tight contact penumbra (`dy = +1px`, `blur = 2px`) + soft ambient umbra
     (`dy = +3..4px`, `blur = 8..10px`), strictly achromatic (`R=G=B=0` or deep
     cool ink `#0A1224` at low alpha). Zero saturated neon halos.
2. **Layer 2 — 2-Stop Vertical Studio Plate (`<= 14%` Luminance Delta)**:
   - Smooth top-to-bottom linear gradient (`grad_top_hex` -> `grad_bot_hex`)
     created via `cap_gradient_v` / `draw_gradient_rect` clipped to the container
     squircle/rounded-square SDF.
   - **Hard Rule**: `|L_hsl(top) - L_hsl(bot)| <= 14.0%` AND relative luminance
     spread `<= 0.05`. Harsh 2005 50%-split glossy horizon bands and white-out
     top halves are strictly forbidden.
3. **Layer 3 — Hairline Outer Border (`1px`)**:
   - `1px` perimeter keyline separating the icon silhouette cleanly against both
     bright crystal docks and dark obsidian docks.
4. **Layer 4 — `1px` Top Specular Rim (+ `liquid` Confined Meniscus)**:
   - `1px` top-biased specular catchlight inset `1px` inside the upper arc
     (`110°` bias: brightest across top-left -> top-center, tapering smoothly
     around the shoulders).
   - In **`liquid` family only** (`>= 32x32`): add a `1.5px` perimeter optical
     meniscus (`ior = 1.48`, subtle `±0.5px` R/B edge dispersion at `48/64px`,
     strictly `0px` displacement over the `82%` interior glyph zone).
   - In **`aqua` family**: `0px` refraction and `0px` dispersion (`ior = 1.000`);
     clarity comes purely from satin micro-gradient + dual hairline keyline.
5. **Layer 5 — High-Contrast Foreground Vector Glyph + Accent**:
   - Focal stroke rendered in `glyph_hex` (`>= 7.0:1` WCAG AAA contrast against
     both `grad_top_hex` and `grad_bot_hex` across all 4 themes).
   - Secondary semantic highlight rendered in `accent_hex` (`>= 4.5:1` WCAG AA
     contrast against both stops across all 4 themes).
   - At `48x48` and `64x64`, apply a subtle `1px` vertical grounding offset
     under primary white strokes (`0x38000000`, `+1px Y`) to separate lifted
     vector planes cleanly without muddying edges.

### 3.2 Exact ARGB Hex & RGBA Material Deltas Across All 4 Themes

The per-app table in Section 4 defines canonical master hexes (`grad_top_hex`,
`grad_bot_hex`, `glyph_hex`, `accent_hex`) tuned directly for `liquid_dark`.
Renderers apply the theme-specific material delta below (clamping RGB `[0..255]`):

| Material Parameter | `liquid_dark` (*Abyssal Prism*) | `liquid_light` (*Crystal Daylight*) | `aqua_light` (*Clearwater Studio Daylight*) | `aqua_dark` (*Clearwater Pro Graphite*) |
|--------------------|----------------------------------|-------------------------------------|---------------------------------------------|-----------------------------------------|
| **Container Shape & Radius** | Squircle `n = 4.2`, `r = 22.5%` | Squircle `n = 4.2`, `r = 22.5%` | Satin rounded-square, `r = 18.5%` | Satin rounded-square, `r = 18.5%` |
| **Plate RGB / Saturation Delta** | `ΔRGB = (0, 0, 0)`, `Sat = 100%` (master baseline) | `ΔRGB = (+6, +6, +6)`, `Sat = +4%` (maintains `>= 7.5:1` focal) | `ΔRGB = (+4, +4, +4)`, `Sat = -6%` (calm studio satin) | `ΔRGB = (-3, -3, -3)`, `Sat = -8%` (disciplined graphite) |
| **Top `1px` Specular Rim (ARGB / RGBA)** | `0x3DE2F0FF` / `rgba(226, 240, 255, 0.24)` | `0xD1FFFFFF` / `rgba(255, 255, 255, 0.82)` | `0xB8FFFFFF` / `rgba(255, 255, 255, 0.72)` | `0x2EFFFFFF` / `rgba(255, 255, 255, 0.18)` |
| **Top `20%` Soft Sheen Fade** | `0x14E2F0FF -> 0x00E2F0FF` (`8% -> 0%`) | `0x24FFFFFF -> 0x00FFFFFF` (`14% -> 0%`) | `0x14FFFFFF -> 0x00FFFFFF` (`8% -> 0%`) | `0x0FFFFFFF -> 0x00FFFFFF` (`6% -> 0%`) |
| **Confined Perimeter Meniscus** | `1.5px` rim, `ior=1.48`, `±0.5px` R/B edge | `1.5px` rim, `ior=1.48`, `±0.5px` R/B edge | None (`bevel = 0px`, `ior = 1.000`) | None (`bevel = 0px`, `ior = 1.000`) |
| **Hairline Outer Border (`1px`)** | `0x9E020617` (`rgba(2,6,23,0.62)`) + `0x3894C6FF` focus inner | `0x240F172A` (`rgba(15,23,42,0.14)`) | `0x29000000` (`rgba(0,0,0,0.16)`) | `0x94000000` (`rgba(0,0,0,0.58)`) + `0x24FFFFFF` top inner |
| **Shadow Layer 1: Ambient Umbra** | `(0, +4px, blur 10px)` `0x70000000` (`alpha 0.44`) | `(0, +4px, blur 10px)` `0x290A1224` (`alpha 0.16`) | `(0, +3px, blur 8px)` `0x24000000` (`alpha 0.14`) | `(0, +3px, blur 9px)` `0x7A000000` (`alpha 0.48`) |
| **Shadow Layer 2: Contact Penumbra** | `(0, +1px, blur 2px)` `0x94000000` (`alpha 0.58`) | `(0, +1px, blur 2px)` `0x330A1224` (`alpha 0.20`) | `(0, +1px, blur 2px)` `0x2E000000` (`alpha 0.18`) | `(0, +1px, blur 2px)` `0x9E000000` (`alpha 0.62`) |
| **Glyph Grounding Drop (`>= 48px`)** | `(0, +1px)` `0x40000000` | `(0, +1px)` `0x29000000` | `(0, +1px)` `0x26000000` | `(0, +1px)` `0x42000000` |
| **TUI Badge FG / BG Mapping** | `glyph_hex` on `grad_top_hex` (`24-bit` RGB) | `glyph_hex` on `grad_top_hex + 6` (`24-bit` RGB) | `glyph_hex` on `grad_top_hex + 4` (`24-bit` RGB) | `glyph_hex` on `grad_top_hex - 3` (`24-bit` RGB) |

---

## 4. 5 Cohesive Studio Color Families & Complete Per-App Icon Specification Table

### 4.1 The 5 Studio Color Families

To eliminate desktop rainbow clutter while ensuring instant glance recognition:

1. **`Prism Azure`** (*System Shell, Web, Files & Comms* — Hue `204°–224°`): Deep
   sapphire and cerulean plates (`#0A507E`–`#1E48A8`) with snow-white focal
   geometry and crisp ice-sky accents (`#93C5FD`–`#A5F3FC`).
2. **`Obsidian Graphite`** (*Engineering, Kernel, CLI & Diagnostics* — Hue
   `214°–226°`, low chroma): Machined gunmetal-titanium plates (`#222B3A`–`#303846`)
   that never vanish into dark docks, paired with luminous semantic strokes
   (emerald, sky, amber, violet, coral).
3. **`Emerald Sage`** (*Productivity, Office Suite, Knowledge & Tabletop* — Hue
   `148°–184°`): Disciplined pine, emerald, and sea-jade plates (`#0A583C`–`#13553E`)
   with bright mint/aqua accents (`#99F6E4`–`#BEF264`).
4. **`Solar Amber`** (*Time, Presentation, Notes & Document Publishing* — Hue
   `352°–34°`): Burnished bronze, terracotta, and deep vermilion plates
   (`#753F03`–`#8E1B24`) paired with warm ivory/cream focal strokes (`>= 7.4:1`)
   and amber/rose highlights — zero blinding yellow-white glare.
5. **`Prism Violet`** (*AI Intelligence, Creative Studio, Media & Arcade* — Hue
   `256°–322°`): Deep iris, amethyst, and plum-orchid plates (`#463298`–`#821E64`)
   with lavender, sky, and blossom-pink accents.

### 4.2 Complete Per-App Icon Specification Table (42 Core Apps + 4 Game Suite = 46 Apps)

All 46 rows have been mathematically verified across all 4 theme deltas
(`liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`):
- Vertical lightness delta: `6.1% <= ΔL <= 13.3%` (strictly `<= 14.0%`).
- Focal glyph (`glyph_hex`) contrast vs. both stops: `>= 7.51:1` (WCAG AAA).
- Accent (`accent_hex`) contrast vs. both stops: `>= 4.85:1` (WCAG AA).
- Geometric coordinates inside `vector_motif_recipe` use the canonical `64x64`
  master frame (`82%` safe area `[6..58]`, center `(32, 32)`), parameterized
  proportionally for `48/32/24/20/16 px` using Section 2 integer-snapping rules.

| `app_id` | `display_name` | `color_family` | `grad_top_hex` | `grad_bot_hex` | `glyph_hex` | `accent_hex` | `vector_motif_recipe` (Engine2D / Compositor Primitives, `64x64` Master) | `tui_badge` |
|----------|----------------|----------------|----------------|----------------|-------------|--------------|---------------------------------------------------------------------------|-------------|
| `browser` | Simple Browser | `Prism Azure` | `#104B9E` | `#093270` | `#FFFFFF` | `#BAE6FD` | **Orbital Meridian Globe + Prism Cursor**: `draw_circle_thick(32,32,18,glyph,2.5)` + tilted orbital `draw_ellipse(32,32,18,7,accent)` + equator `draw_line(14,32,50,32,accent,1.5)` + central `draw_triangle_filled(27,28,39,23,34,37,glyph)` prism pointer | `Wb` |
| `ide` | Simple IDE | `Obsidian Graphite` | `#242D40` | `#161D2C` | `#F8FAFC` | `#60A5FA` | **Dual Code Braces + Prism Split Pane**: `draw_rounded_rect_outline(13,15,38,34,5,accent,2)` + `draw_line(25,15,25,49,accent,1.5)` sidebar divider + `<` `>` polyline chevrons `(19,27)-(16,32)-(19,37)` and `(45,27)-(48,32)-(45,37)` + `/` slash `draw_line(36,24,31,40,glyph,2.5)` | `{}` |
| `editor` | Simple Editor | `Obsidian Graphite` | `#252F3E` | `#171E2A` | `#F8FAFC` | `#5EEAD4` | **Clean Sheet + Luminous Caret**: `draw_rounded_rect_outline(17,13,30,38,4,glyph,2.5)` + 3 `draw_line` prose bars `(22,22..40)`, `(22,29..36)`, `(22,36..32)` + vertical cursor `draw_rect_filled(39,27,3,13,accent)` + diagonal nib `draw_polygon_filled` | `Ed` |
| `terminal` | Terminal | `Obsidian Graphite` | `#222B3A` | `#151B26` | `#F8FAFC` | `#4ADE80` | **Studio Prompt Chevron + Cursor Block**: inner recessed `draw_rounded_rect_outline(12,14,40,36,5,accent,1.5)` + `>` prompt `draw_polyline([19,26,19],[25,31,37],...,glyph,3)` + solid phosphor block `draw_rounded_rect(31,34,12,4,1,accent)` | `>_` |
| `files` | File Vault | `Prism Azure` | `#124D9C` | `#0A3470` | `#FFFFFF` | `#BFDBFE` | **Layered Studio File Vault Tab** *(replaces Finder face)*: back folder tab `draw_polygon_filled` `[(12,18),(27,18),(31,22),(52,22),(52,46),(12,46)]` in `accent` + front beveled sheet `draw_rounded_rect(12,24,40,24,4,glyph)` + recessed handle pill `draw_rounded_rect(25,33,14,3,1,grad_bot)` | `Fd` |
| `office` | Simple Office | `Emerald Sage` | `#0A583C` | `#063B28` | `#FFFFFF` | `#A7F3D0` | **Triple Studio Document Stack**: 3 overlapping rounded cards `draw_rounded_rect` stepped diagonally (`(15,15)`, `(21,21)`, `(27,27)`, `22x26`, `r=4`) in `accent` back / `glyph` front + `draw_rect_filled` studio rule lines | `Of` |
| `word` | Simple Word | `Emerald Sage` | `#0B555B` | `#06393E` | `#FFFFFF` | `#A5F3FC` | **Editorial Sheet + Geometric `W` Monogram**: `draw_rounded_rect_outline(17,13,30,38,4,glyph,2.5)` + accent header ribbon `draw_rect_filled(21,19,22,4,accent)` + crisp `draw_polyline` W-stroke `(21,28)-(25,42)-(32,32)-(39,42)-(43,28)` | `Wd` |
| `sheets` | Simple Sheets | `Emerald Sage` | `#0C5935` | `#073C23` | `#FFFFFF` | `#BBF7D0` | **Ledger Grid + Highlighted Formula Cell**: `draw_rounded_rect_outline(14,15,36,34,4,glyph,2.5)` + `draw_line` 2x3 matrix dividers + highlighted upper-left & active cell `draw_rect_filled(16,17,11,9,accent)` | `Sh` |
| `slides` | Simple Slides | `Solar Amber` | `#892F09` | `#601F05` | `#FFFDF9` | `#FED7AA` | **Stage Frame + Rising Trend Geometry**: `draw_rounded_rect_outline(13,16,38,28,4,glyph,2.5)` + easel base `draw_line(24,44,20,50)` & `draw_line(40,44,44,50)` + `draw_rect_filled(19,29,6,9,accent)` & `draw_rect_filled(29,24,6,14,glyph)` & `draw_rect_filled(39,20,6,18,accent)` | `Sl` |
| `mail` | Simple Mail | `Prism Azure` | `#1546A4` | `#0D2F74` | `#FFFFFF` | `#BAE6FD` | **Sealed Studio Envelope + Air Chevron**: `draw_rounded_rect_outline(13,18,38,28,4,glyph,2.5)` + crisp V-flap `draw_polyline([15,32,49],[20,34,20],glyph,2.5)` + seal highlight `draw_circle_filled(32,34,3,accent)` | `@>` |
| `notes` | Quick Notes | `Solar Amber` | `#753F03` | `#522B02` | `#FFFDF7` | `#FEF08A` | **Ruled Studio Pad + Folded Corner**: `draw_rounded_rect(17,14,30,36,4,glyph)` + top ruled header strip `draw_rect_filled(17,14,30,8,accent)` + 3 ruled `draw_line` rows (`grad_top`) + bottom-right fold `draw_triangle_filled` | `Nt` |
| `planner` | Project Planner | `Emerald Sage` | `#0B584A` | `#063B31` | `#FFFFFF` | `#99F6E4` | **Three-Column Kanban Board**: 3 rounded columns `draw_rounded_rect` at `x=14, 27, 40` (`w=10`) with staggered card tiles `draw_rect_filled` (`h=18, 26, 14`) in `glyph` and active column header in `accent` | `Pl` |
| `llm_caret` | LLM Caret | `Prism Violet` | `#552CA8` | `#391B78` | `#FAF8FF` | `#DDD6FE` | **Prism Neural Caret (`^`) + Twin Orbit Nodes**: bold architectural apex `draw_polyline([17,32,47],[41,19,41],glyph,3.5)` + inner resonance chevron `draw_polyline([23,32,41],[43,30,43],accent,2)` + twin orbit dots `draw_circle_filled(20,21,3,accent)` & `draw_circle_filled(44,21,3,accent)` | `Ai` |
| `llm_dashboard` | LLM Dashboard | `Prism Violet` | `#4A32A8` | `#311E78` | `#FAF8FF` | `#C4B5FD` | **Telemetry Matrix + Caret Spark**: 2x2 rounded tile grid `draw_rounded_rect_outline` (`14x14` each) + mini bar chart inside top-right + neural arc `draw_bezier` across lower panels in `accent` | `Ld` |
| `devhub` | DevHub | `Obsidian Graphite` | `#262E42` | `#181E2E` | `#F8FAFC` | `#7DD3FC` | **Hexagon Forge Ring + Pipeline Nodes**: regular 6-vertex `draw_polygon_filled`/`draw_polyline` hex ring (`r=17`) in `glyph` + 3 connected hub circles `draw_circle_filled` `(32,22)`, `(24,37)`, `(40,37)` linked by `draw_line` in `accent` | `Dh` |
| `liquid_showcase` | Liquid Showcase | `Prism Violet` | `#5C28A3` | `#3E1874` | `#FAF8FF` | `#BAE6FD` | **Layered Refraction Planes**: 2 offset overlapping squircle panes `draw_rounded_rect_outline(14,18,26,26,6,accent,2)` + `draw_rounded_rect(24,20,26,26,6,glyph)` with translucent cutout core `draw_rounded_rect(28,24,18,18,4,grad_top)` | `Lq` |
| `wm` | Window Manager | `Prism Azure` | `#1E48A8` | `#122F78` | `#FFFFFF` | `#A5D8FF` | **Tiled Studio Desktop + Geometric Controls**: 2 crisp stacked window frames (`draw_rounded_rect_outline` `26x20` back in `accent`, `28x22` front in `glyph`) with top-right 3 mini square control ticks (zero traffic lights!) | `Wm` |
| `system_monitor` | System Monitor | `Obsidian Graphite` | `#252D3A` | `#171D28` | `#F8FAFC` | `#38BDF8` | **Precision Pulse Oscilloscope**: `draw_rounded_rect_outline(13,16,38,32,5,glyph,2)` + baseline grid `draw_line(16,32,48,32,accent,1)` + sharp EKG trace `draw_polyline([16,24,28,33,38,48],[32,32,21,42,26,32],accent,2.5)` | `Sm` |
| `network_monitor` | Network Monitor | `Prism Azure` | `#0A507E` | `#053759` | `#FFFFFF` | `#A5F3FC` | **Dual Duplex Signal Rings + Link Vector**: 2 opposing arrow vectors (`draw_line` + `draw_triangle_filled` up-right & down-left) framed by concentric `draw_arc` signal waves (`r=14, 19`) in `accent` | `Nm` |
| `calculator` | Calculator | `Obsidian Graphite` | `#29303D` | `#1B202A` | `#F8FAFC` | `#FBBF24` | **Studio Keypad + Amber Equals Key**: `draw_rounded_rect_outline(16,13,32,38,5,glyph,2)` + top display slit `draw_rounded_rect(20,17,24,7,2,glyph)` + 2x2 button grid `(20,28)`, `(28,28)`, `(20,37)`, `(28,37)` + tall accent `=` key `draw_rounded_rect(36,28,8,17,2,accent)` | `+=` |
| `calendar` | Calendar | `Solar Amber` | `#8E1B24` | `#631017` | `#FFFBFB` | `#FECDD3` | **Page Block + Crisp Binding Rings + `31` Grid**: `draw_rounded_rect(15,16,34,34,5,glyph)` + header bar `draw_rect_filled(15,16,34,10,grad_bot)` + 2 top binding pins `draw_rect_filled(22,12,3,7,accent)` & `(39,12,3,7,accent)` + 3x2 day dots in `grad_top` | `31` |
| `clock` | Studio Clock | `Solar Amber` | `#783B0A` | `#522605` | `#FFFDF9` | `#FDE68A` | **Minimal Dial + 10:10 Precision Hands**: `draw_circle_thick(32,32,18,glyph,2.5)` + 4 cardinal ticks `draw_line` at 12/3/6/9 in `accent` + hands `draw_line(32,32,25,24,glyph,2.5)` & `draw_line(32,32,42,24,glyph,2)` + center pin `draw_circle_filled(32,32,2.5,accent)` | `Ck` |
| `settings` | System Settings | `Obsidian Graphite` | `#2E3644` | `#1E2430` | `#F8FAFC` | `#CBD5E1` | **8-Tooth Precision Studio Gear**: 8 radial teeth `draw_polygon_filled` / rotated rects (`r_outer=19`, `r_root=14`) + `draw_circle_thick(32,32,14,glyph,3)` + inner bearing ring `draw_circle_thick(32,32,6,accent,2)` | `St` |
| `spm` | Package Manager | `Prism Azure` | `#154B98` | `#0C3269` | `#FFFFFF` | `#BAE6FD` | **Isometric Prism Package Cube**: hexagon outer contour `draw_polygon_filled` `(32,13)-(49,22)-(49,42)-(32,51)-(15,42)-(15,22)` in `glyph` (outline/3-facet) + Y-seam `draw_line` center `(32,32)` to `(15,22)`, `(49,22)`, `(32,51)` + ribbon accent in `accent` | `Pk` |
| `installer` | Studio Installer | `Prism Azure` | `#0D508C` | `#073662` | `#FFFFFF` | `#A5F3FC` | **Downward Install Arrow + Docked Capsule**: vertical shaft `draw_rect_filled(30,14,4,19,glyph)` + `draw_triangle_filled(21,28,43,28,32,40,glyph)` + receiving tray `draw_polyline([15,15,49,49],[39,47,47,39],accent,3)` | `In` |
| `archive_manager` | Archive Manager | `Emerald Sage` | `#13553E` | `#0B3828` | `#FFFFFF` | `#FDE68A` | **Compressed Crate + Vertical Zipper Track**: `draw_rounded_rect_outline(15,14,34,36,5,glyph,2.5)` + central zipper teeth alternating `draw_rect_filled(29..32)` in `accent` + slider tab `draw_rounded_rect(28,33,8,9,2,glyph)` | `Zp` |
| `disk_manager` | Disk Manager | `Obsidian Graphite` | `#28303E` | `#1A202B` | `#F8FAFC` | `#FBBF24` | **Segmented Platter + Read/Write Arm**: `draw_circle_thick(32,31,17,glyph,2.5)` + pie arc `draw_arc(32,31,12,35,145,accent,4)` + spindle `draw_circle_filled(32,31,4,glyph)` + bottom drive sled `draw_rounded_rect(17,46,30,4,2,accent)` | `Dk` |
| `log_viewer` | Log Viewer | `Obsidian Graphite` | `#252C38` | `#181D26` | `#F8FAFC` | `#A5B4FC` | **Indexed Stream Lines + Severity Markers**: `draw_rounded_rect_outline(14,14,36,36,4,glyph,2)` + 4 left status bullets `draw_circle_filled(20,22/29/36/43,2,accent)` + 4 aligned `draw_line` log rows `(26..44)` | `Lg` |
| `hex_editor` | Hex Editor | `Obsidian Graphite` | `#262C3C` | `#181D29` | `#F8FAFC` | `#C084FC` | **Byte Matrix `0x` Monogram**: 2-column byte grid `draw_rect_filled` cells (`4x4` in `accent`) on right + crisp geometric `0` (`draw_rounded_rect_outline(16,22,12,20,5,glyph,2.5)`) & `X` (`draw_line(32,26,44,42)` + `draw_line(44,26,32,42)` in `accent`) | `0x` |
| `vcs` | Version Control | `Obsidian Graphite` | `#232E3C` | `#161E29` | `#F8FAFC` | `#34D399` | **Branch Merge Graph**: main vertical trunk `draw_line(22,17,22,47,glyph,2.5)` + curved merge `draw_bezier(22,38,22,28,42,30,42,22,accent,2.5)` + 3 commit rings `draw_circle_filled` `(22,17)`, `(22,47)`, `(42,21)` (`r=4`) | `Vc` |
| `paint` | Studio Paint | `Prism Violet` | `#6D2499` | `#4A156C` | `#FDF8FF` | `#FBCFE8` | **Diagonal Precision Brush + Pigment Swatches**: angled ferrule & handle `draw_polygon_filled` + curved bristle tip `draw_bezier` in `glyph` + 3 floating pigment dots `draw_circle_filled` (`r=3.5`) along bottom-left in `accent` | `Pt` |
| `color_picker` | Color Picker | `Prism Violet` | `#62289E` | `#421870` | `#FCF8FF` | `#A5F3FC` | **Segmented Spectral Ring + Sample Loupe**: 3 separated `draw_arc` segments (`r=17`, `thickness=5`) in `glyph`, `accent`, and `#FDE68A` + central eyedropper diamond `draw_polygon_filled` at `(32,32)` | `Cp` |
| `font_viewer` | Font Viewer | `Prism Violet` | `#522EA0` | `#361C70` | `#FAF8FF` | `#DDD6FE` | **Typographic `Aa` Baseline & Ascender Guide**: horizontal baseline rule `draw_line(14,44,50,44,accent,1.5)` + geometric uppercase `A` (`draw_polyline` apex `(24,18)` + crossbar) + lowercase `a` (`draw_circle_thick(41,36,6,accent,2.5)` + stem) | `Aa` |
| `image_viewer` | Image Viewer | `Prism Violet` | `#5B299C` | `#3D196D` | `#FAF8FF` | `#BAE6FD` | **Framed Horizon & Twin Peaks**: `draw_rounded_rect_outline(13,16,38,32,5,glyph,2.5)` + sun disc `draw_circle_filled(40,24,4,accent)` + 2 overlapping mountain triangles `draw_triangle_filled(17,44,29,26,41,44,glyph)` & `(31,44,41,31,48,44,accent)` | `Im` |
| `pdf_viewer` | PDF Viewer | `Solar Amber` | `#8B1A23` | `#610F16` | `#FFFBFB` | `#FECACA` | **Trefoil Ribbon Page**: `draw_rounded_rect_outline(16,13,32,38,4,glyph,2.5)` + closed triangular Bezier vector loop `draw_bezier` curving through `(32,20)`, `(41,37)`, `(23,37)` in `accent` + red footer pill `draw_rect_filled(21,42,22,4,glyph)` | `Pd` |
| `media_player` | Media Player | `Prism Violet` | `#78207E` | `#521358` | `#FFF8FD` | `#FBCFE8` | **Cinema Frame + Rounded Play Prism**: `draw_rounded_rect_outline(13,16,38,32,6,accent,2)` + sprocket notches top/bottom + bold centered `draw_triangle_filled(26,23,43,32,26,41,glyph)` | `Mv` |
| `music_player` | Music Player | `Prism Violet` | `#821E64` | `#5A1244` | `#FFF8FC` | `#FBCFE8` | **Beamed Eighth Note + Acoustic Ring**: `draw_circle_thick(32,32,19,accent,1.5)` + twin note heads `draw_ellipse_filled(23,41,4.5,3.5,glyph)` & `(37,38,4.5,3.5,glyph)` + stems & angled beam `draw_polygon_filled` | `Mu` |
| `screenshot` | Screenshot | `Emerald Sage` | `#0B554E` | `#063935` | `#FFFFFF` | `#99F6E4` | **Corner Viewfinder Brackets + Capture Lens**: 4 crisp L-corner brackets (`draw_polyline`, `len=9`) at `[14..50, 14..50]` in `glyph` + centered shutter ring `draw_circle_thick(32,32,8,accent,2)` + center dot | `Sc` |
| `ssh_client` | SSH Client | `Prism Azure` | `#154896` | `#0C306A` | `#FFFFFF` | `#BAE6FD` | **Encrypted Tunnel Shield + `>_` Shell**: hexagonal shield `draw_polyline` (`(32,13)` -> `(48,20)` -> `(45,39)` -> `(32,51)` -> `(19,39)` -> `(16,20)`) in `accent` + embedded white prompt `draw_polyline` `>` & underscore inside | `S$` |
| `contacts` | Contacts | `Prism Azure` | `#184C9C` | `#0E326C` | `#FFFFFF` | `#BAE6FD` | **Studio Directory Card + Silhouette**: `draw_rounded_rect_outline(15,14,34,36,5,glyph,2.5)` + 3 left tab notches `draw_rect_filled(12,20/30/40,4,5,accent)` + centered head `draw_circle_filled(33,26,5,glyph)` & shoulder `draw_arc(33,42,10,195,345,glyph,3)` | `Ct` |
| `todo` | To-Do Tasks | `Emerald Sage` | `#0D5841` | `#073B2B` | `#FFFFFF` | `#A7F3D0` | **Crisp Check Ring + Stacked Lines**: bold check circle `draw_circle_thick(24,25,8,accent,2.5)` + check polyline `(20,25)-(23,28)-(29,21)` in `glyph` + 3 right-aligned task bars `draw_line` | `Td` |
| `trash` | Trash Vault | `Obsidian Graphite` | `#303846` | `#202632` | `#F8FAFC` | `#E2E8F0` | **Fluted Titanium Bin**: top handle `draw_rounded_rect_outline(26,14,12,5,2,accent,2)` + lid bar `draw_rounded_rect(16,18,32,4,2,glyph)` + tapered bin body `draw_polygon_filled` / outline `(19,24)-(45,24)-(42,48)-(22,48)` + 3 vertical louver slots in `grad_top` | `Tr` |
| `minesweeper` | Minesweeper *(Game)* | `Prism Violet` | `#463298` | `#2E1E6B` | `#FAF8FF` | `#FDE047` | **Naval Spike Sphere + Signal Flag**: 8-point starburst spikes `draw_line` through `(32,34)` (`r=15`) + central sphere `draw_circle_filled(32,34,9,glyph)` + highlight crescent `draw_circle_filled(29,31,2.5,accent)` + pennant triangle at top-right | `Mn` |
| `tetris` | Tetris *(Game)* | `Prism Violet` | `#4B2FA6` | `#321D75` | `#FAF8FF` | `#A5F3FC` | **Interlocking T- & L-Tetrominoes**: 4 beveled unit squares `draw_rounded_rect` (`10x10`, `r=2`, `1px` seam) forming crisp T-piece across top in `glyph` + nested 3-cell corner L-piece below in `accent` | `Tt` |
| `snake` | Snake *(Game)* | `Emerald Sage` | `#105733` | `#093B21` | `#FFFFFF` | `#BEF264` | **Geometric S-Serpent + Target Pip**: continuous right-angle rounded track `draw_polyline` `(17,42)-(34,42)-(34,26)-(46,26)` (`thickness=6`, `glyph`) + head eye dot + bright target pip `draw_circle_filled(20,21,4,accent)` | `Sn` |
| `solitaire` | Solitaire *(Game)* | `Emerald Sage` | `#105837` | `#093B24` | `#FFFFFF` | `#FDE68A` | **Fanned Playing Cards + Studio Spade**: back tilted card `draw_rounded_rect_outline` in `accent` + front crisp card `draw_rounded_rect(22,16,24,33,4,glyph)` + centered dark-emerald/gold spade (`draw_triangle_filled` + twin lobes + stem) | `Sp` |

---

## 5. Toolbar & System Action Icon Set

All toolbar, window chrome, navigation bar, sidebar, and status action glyphs
MUST follow the integer-snapped `16x16` (`1.0px` stroke), `20x20` (`1.25–1.5px`
stroke), and `24x24` (`1.5px` stroke) rules defined in Section 2. Unlike dock
app icons, action icons render **without an outer squircle plate** (using theme
foreground `--ui-fg` / `--ui-dim` / `--ui-accent` / `--ui-error` per
[config/themes/families/liquid/icons.sdn](file:///C:/dev/lanes/liquid-glass-20261209/config/themes/families/liquid/icons.sdn)).

| `action_id` | Registry Key (`icons.sdn`) | `16x16` Snapped Grid (`1px`) | Geometric Vector Recipe (`Engine2D` / `CompositorBackend`, Normalized `24x24` Safe Box `[3..21]`) | TUI Fallback |
|-------------|----------------------------|------------------------------|---------------------------------------------------------------------------------------------------|--------------|
| `back` | `arrow_back` | `12x12` centered | Horizontal shaft `draw_line(19,12,6,12)` + open left chevron `draw_polyline([11,6,11],[7,12,17])` | `‹` (`<`) |
| `forward` | `arrow_forward` | `12x12` centered | Horizontal shaft `draw_line(5,12,18,12)` + open right chevron `draw_polyline([13,18,13],[7,12,17])` | `›` (`>`) |
| `reload` | `refresh` | `r=7` integer circle | Three-quarter arc `draw_arc(12,12,7,35,310)` + clockwise arrowhead `draw_triangle_filled(17,5,20,9,15,9)` | `↻` (`R`) |
| `home` | `home` | `14x14` base | Gable roof `draw_polyline([4,12,20],[11,4,11])` + U-base walls `draw_polyline([6,6,18,18],[10,19,19,10])` + door arch | `⌂` (`^`) |
| `search` | `search` | `r=5` lens + `45°` tail | Ring `draw_circle_thick(10,10,5.5)` + diagonal handle `draw_line(14,14,19,19)` | `⌕` (`?`) |
| `bookmark` | `bookmark` | `10x14` ribbon | Closed polygon `draw_polygon_filled` / outline `(7,4)-(17,4)-(17,20)-(12,16)-(7,20)` | `⚑` (`*`) |
| `shield` | `shield` | `12x14` hex crest | Crest outline `draw_polyline` `(12,4)-(19,7)-(18,14)-(12,20)-(6,14)-(5,7)-(12,4)` | `⛨` (`#`) |
| `plus` | `plus` | `12x12` cross | Integer cross `draw_line(12,5,12,19)` + `draw_line(5,12,19,12)` | `+` |
| `play` | `play` | `10x12` prism | Right-pointing triangle `draw_triangle_filled(7,5,19,12,7,19)` (optical shift `+1px X`) | `▶` (`>`) |
| `check` | `success` | `12x10` tick | Crisp 2-segment check `draw_polyline([5,10,19],[12,17,7])` | `✓` (`v`) |
| `gear` | `settings` | `r=6` 8-tooth gear | Center ring `draw_circle_thick(12,12,3.5)` + outer ring `r=6` + 8 radial `1.5px` teeth | `⚙` (`*`) |
| `close` | `window_close` | `10x10` diagonals | Symmetric `×`: `draw_line(7,7,17,17)` + `draw_line(17,7,7,17)` inside geometric capsule | `×` (`x`) |
| `minimize` | `window_minimize` | `10x1` bar | Centered crisp horizontal rule `draw_line(7,12,17,12)` inside geometric capsule | `─` (`-`) |
| `maximize` | `window_maximize` | `10x10` frame | Crisp integer square `draw_rounded_rect_outline(7,7,10,10,1.5)` inside geometric capsule | `□` (`[]`) |
| `folder` | `folder` | `14x11` tabbed box | Top step tab + rounded folder outline `draw_polyline` `[4..20, 6..18]` | `▤` (`[]`) |
| `file` | `file` | `11x14` dog-ear sheet | Sheet outline `(6,4)-(15,4)-(18,7)-(18,20)-(6,20)` + inner fold `draw_polyline([15,15,18],[4,7,7])` | `▥` (`[]`) |
| `code` | `code` | `14x10` chevrons | Left `<` `draw_polyline([8,4,8],[8,12,16])` + slash `draw_line(13,7,11,17)` + right `>` `draw_polyline([16,20,16],[8,12,16])` | `<>` |

---

## 6. Strict Patent, Trademark, & Trade-Dress Cleanliness Rules

All Simple icons and symbol registries are **100% original clean-room Studio
designs**. Violations below are **automatic P0 Carbon audit rejections**:

1. **BANNED — Apple Finder Two-Tone Smiling Face**:
   - Never render a split blue/white face, two eyes, and a smiling mouth curve
     as a file-manager icon.
   - **Action Required in Current Tree**: [desktop_chrome.spl:505-512](file:///C:/dev/lanes/liquid-glass-20261209/src/os/compositor/desktop_chrome.spl#L505-L512)
     (`_draw_icon_finder`) currently draws a half-blue face with eyes and mouth
     and [desktop_chrome.spl:107](file:///C:/dev/lanes/liquid-glass-20261209/src/os/compositor/desktop_chrome.spl#L107) /
     [desktop_chrome.spl:344-349](file:///C:/dev/lanes/liquid-glass-20261209/src/os/compositor/desktop_chrome.spl#L344-L349)
     labels it `"Finder"`. This MUST be replaced immediately during icon
     implementation with the layered **Studio File Vault** folder-tab recipe
     (`files`, Section 4) and labeled `"Files"` / `"File Vault"`.
2. **BANNED — Apple Safari Compass Tick-Ring & Diagonal Red/White Needle**:
   - Never draw a circular degree-tick bezel enclosing a tilted diamond red/white
     compass needle. `browser` MUST use the original **Orbital Meridian Globe +
     Prism Cursor** (`Prism Azure`).
3. **BANNED — Apple App Store Intersecting A-Pencil/Brush Triangles**:
   - Never form an `"A"` from crossed rounded pencil/brush/ruler strokes inside
     a blue icon. `spm` uses an **Isometric Prism Package Cube** and `installer`
     uses a **Downward Install Arrow + Docked Capsule**.
4. **BANNED — Apple Siri Swirling Iridescent Orb**:
   - Never use fluid sine-wave color-blob orbs for AI assistants. `llm_caret`
     uses the **Prism Neural Caret (`^`) + Twin Orbit Nodes** (`Prism Violet`).
5. **BANNED — Apple SF Symbols Proprietary Naming & Traffic-Light Mini-Windows**:
   - Never introduce Apple SF Symbols dotted names (`magnifyingglass`,
     `paperplane.fill`, `sidebar.left`, `square.grid.2x2`) in new Pure-Simple
     icon registries or theme files (`src/lib/common/ui/ios_icons.spl` is legacy
     read-only fallback only; new code MUST use semantic keys from
     `config/themes/families/{liquid,aqua}/icons.sdn` and Sections 4–5).
   - Never render red/yellow/green 3-dot traffic lights inside miniature window
     icons (`wm`, `ide`, `editor`, `liquid_showcase`).
6. **BANNED — 2005 Glossy Jelly Horizon Splits & Dark-Mode White Boxes**:
   - Never split an icon horizontally at `50%` height with a bright white top
     ellipse, and never ship `#FFFFFF` square icon backgrounds in dark themes.

---

## 7. 10-Point Carbon App Icon Audit Rubric

Every Carbon (`Model: "pro"`) GUI/icon verification pass MUST inspect all rendered
PNG contact sheets and live Dock/Launcher/Toolbar captures directly via
`read_file` and score all 10 criteria (`0.0–10.0`). **PASS requires EVERY item
`>= 9.0/10` AND `>= macOS` quality (`0` P0/P1 defects).**

| # | Audit Criterion | Target Standard to Beat / Match Top Desktop Studio Quality | Automatic Rejection Trigger (P0/P1) |
|---|-----------------|------------------------------------------------------------|-------------------------------------|
| 1 | **Keyline & Optical Weight Consistency** | All 46 app icons fill the `82%` safe area with balanced visual mass (`Circle`, `Square`, `Portrait`, `Landscape` keylines) | Disproportionate tiny/oversized glyphs touching the outer rim |
| 2 | **Squircle (`liquid`) & Satin (`aqua`) Corner Precision** | Smooth `n = 4.2` superellipse (`r = 22.5%`) in `liquid_*` and `r = 18.5%` satin rounded-square in `aqua_*` with `1.25px` AA edges | Jagged stair-stepping, pixel clipping, or wrong family corner geometry |
| 3 | **16 / 20 / 24 px Integer Stroke Snapping** | `16px` (`1px` integer stroke), `20px` (`1.25–1.5px`), and `24px` (`1.5px`) toolbar/tab icons render razor-sharp with crisp `>= 1px` gaps | Blurry fractional anti-aliasing on H/V bars or collapsed interior gaps |
| 4 | **`110°` Studio Lighting & `<= 14%` Gradient Discipline** | Cohesive `110°` top-left key light, `<= 14%` 2-stop vertical plate gradient, crisp `1px` top specular rim, zero 2005 gloss split | Flat unlit tiles, `> 14%` harsh horizon band, or missing top rim |
| 5 | **Theme-Adaptive Dark/Light Tonal Balance** | Distinct, glare-free chromatic plates across `liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark` (`liquid` meniscus vs. `aqua` 0px satin) | Blinding `#FFFFFF` boxes in dark mode or muddy disappearance into dark docks |
| 6 | **WCAG AAA Focal (`>= 7.0:1`) & AA Accent (`>= 4.5:1`) Contrast** | Every `glyph_hex` reaches `>= 7.0:1` and every `accent_hex` reaches `>= 4.5:1` against both top and bottom plate stops | Low-contrast pastel-on-pastel or yellow-on-white strokes failing WCAG |
| 7 | **5-Family Chromatic Cohesion** | Icons visibly harmonize across `Prism Azure`, `Obsidian Graphite`, `Emerald Sage`, `Solar Amber`, and `Prism Violet` in Dock & Launcher | Clashing neon rainbow colors or broken suite grouping across Office/Dev apps |
| 8 | **Grounded 2-Layer Achromatic Shadow Separation** | Clean tight contact penumbra + soft ambient umbra outside container bounds | Harsh black blocks, clipped shadow boxes, or saturated neon outer glows |
| 9 | **24-Bit TrueColor TUI Companion Parity** | Every app renders an exact 2-char fixed-width ANSI RGB badge matching its studio plate & glyph contrast cleanly | Missing glyph tofu (`□`), wide emoji breaking column alignment, or 16-color clashing |
| 10 | **100% Patent & Trade-Dress Cleanliness** | Zero Apple Finder face (`desktop_chrome.spl:505` replaced), zero Safari compass ring, zero App Store `A`, zero Siri orb, zero traffic lights | Any forbidden clone motif or proprietary SF Symbols API naming in new code |

---

## 8. Visual Proof Capture Gallery

During Pure-Simple icon implementation and Carbon (`pro`) verification, the
renderer MUST export multi-scale (`64/48/32/24/20/16 px` + 24-bit TUI badge)
catalog proof sheets covering all 46 apps and all 17 action icons across all 4
themes into `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/`:

| Proof Artifact | Theme Variant | Sheet Contents | Status |
|----------------|---------------|----------------|--------|
| `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_liquid_dark.png` | `liquid_dark` (*Abyssal Prism*) | All 46 app icons (`64/48/32px`), 17 toolbar glyphs (`24/20/16px`), 24-bit TUI badge strip, squircle `n=4.2` + `1.5px` meniscus | **Verified (Carbon Cycle-4 10/10 PASS, 9.3–9.8/10)** |
| `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_liquid_light.png` | `liquid_light` (*Crystal Daylight*) | All 46 app icons (`64/48/32px`), 17 toolbar glyphs (`24/20/16px`), 24-bit TUI badge strip, `+6` light lift & contact shadow | **Verified (Carbon Cycle-4 10/10 PASS, 9.3–9.8/10)** |
| `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_aqua_light.png` | `aqua_light` (*Clearwater Studio Daylight*) | All 46 app icons (`64/48/32px`), 17 toolbar glyphs (`24/20/16px`), 24-bit TUI badge strip, `r=18.5%` satin `0px`-refraction | **Verified (Carbon Cycle-4 10/10 PASS, 9.3–9.8/10)** |
| `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_aqua_dark.png` | `aqua_dark` (*Clearwater Pro Graphite*) | All 46 app icons (`64/48/32px`), 17 toolbar glyphs (`24/20/16px`), 24-bit TUI badge strip, graphite dark-dock separation | **Verified (Carbon Cycle-4 10/10 PASS, 9.3–9.8/10)** |

![46 Studio App Icons + 17 Actions — Liquid Dark](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_liquid_dark.png)
![46 Studio App Icons + 17 Actions — Aqua Light](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/app_icons_catalog_aqua_light.png)
