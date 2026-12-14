# TUI Design: Optical Liquid Glass v2 ("Prism Hydro" 24-Bit Porter-Duff Terminal UI)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Architecture Doc:** [liquid_glass_theme.md](../04_architecture/liquid_glass_theme.md)
**Detail Design:** [liquid_glass_theme.md](liquid_glass_theme.md)
**Feature Requirements:** [liquid_glass_theme.md](../02_requirements/feature/liquid_glass_theme.md)

## 1. 24-Bit TrueColor `Z0..Z4` Porter-Duff Depth Layering

Terminals have no sub-pixel backdrop convolution shader, yet **Prism Hydro TUI** achieves unmistakable translucent glass layering via **Porter-Duff `src-over` RGB compositing** across five elevation layers (`Z0..Z4`) paired with directional edge luminance.

Given lower layer background $C_{\text{dst}} = (r_d, g_d, b_d)$ and glass surface tint $(C_{\text{src}}, \alpha_m)$ in milli (`0..1000`):

$$C_{\text{out}} = \operatorname{round}\left(\frac{C_{\text{src}} \cdot \alpha_m + C_{\text{dst}} \cdot (1000 - \alpha_m)}{1000}\right)$$

Foreground glyph colors are then verified against $C_{\text{out}}$ using WCAG relative luminance to maintain $\ge 4.5:1$ (and $\ge 7.0:1$ for `Z1..Z4` body ink).

### `TuiLiquidPalette` Elevation Table

| Layer | Semantic Role | `liquid_dark` ("Abyssal Prism") Base / Composited RGB | `liquid_light` ("Crystal Daylight") Base / Composited RGB | Alpha (milli) |
| --- | --- | --- | --- | ---: |
| **Z0** | Desktop / Terminal Backdrop | `#060A14` `(6, 10, 20)` | `#EEF3FA` `(238, 243, 250)` | `1000` |
| **Z1** | Sidebar / Recessed Gutter | `#091020` `(9, 16, 32)` | `#E5EDF8` `(229, 237, 248)` | `780` |
| **Z2** | Standard Glass Panel / Card | `#0E172A` `(14, 23, 42)` -> `#13203A` | `#F7FAFF` `(247, 250, 255)` | `680` |
| **Z3** | Focused Window / Active Header | `#142038` `(20, 32, 56)` -> `#1B2D4E` | `#FFFFFF` `(255, 255, 255)` | `860` |
| **Z4** | Modal / Command Palette / Toast | `#1B2D4E` `(27, 45, 78)` -> `#223861` | `#FFFFFF` `(255, 255, 255)` (over `#D6E3F6` backdrop) | `920` |

## 2. Directional Specular vs. Shadowed Box-Drawing Mockup

Instead of flat monochrome `┌─┐` borders (`Screen.draw_box`), Prism Hydro TUI illuminates **top (`─`/`━`/`╭`/`┏`) and left (`│`/`┃`/`╰`/`┗`)** borders with a Fresnel specular highlight RGB and dims **bottom (`─`/`━`/`╯`/`┛`) and right (`│`/`┃`/`╮`)** borders with a cool shadow RGB, using rounded `╭─╮│╰─╯` for cards/tooltips and heavy `┏━┓┃┗━┛` for focused/elevated modal surfaces.

```
Abyssal Prism (liquid_dark, 24-bit TrueColor, 80x24 excerpt)

Top-Left Specular Rim (FG #7CC4FF / #B8DCFF)     Bottom-Right Shadow Rim (FG #1F3254)
   |                                                |
   v                                                v
  ╭─[ Liquid Glass Panel · Z2 #13203A ]──────────────────────────────────────────╮  <- Top edge: #8AD0FF (specular)
  │  FG #F2F7FF on BG #13203A (contrast 12.8:1 AAA)                              │  <- Left │ #7CC4FF, Right │ #1F3254
  │                                                                              │
  │  ┏━[ Active Modal · Z4 #223861 ]━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓              │  <- Focused Top/Left: #5CC2FF (bold)
  │  ┃  Porter-Duff Z4 over Z2  •  Snell Meniscus: GUI-only       ┃              │  <- Focused Bottom/Right: #192A4A
  │  ┃  Progress: █████████████▋░░░░░░  68% (eighth-block)        ┃              │  <- Shimmer gradient: #2EE59D -> #5CC2FF
  │  ┗━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┛              │
  ╰──────────────────────────────────────────────────────────────────────────────╯  <- Bottom edge: #1F3254 (shadow)
```

### Concrete RGB Hex & SGR Escape Annotations (`liquid_dark` & `liquid_light`)

| Border / Element | Glyph Set | `liquid_dark` FG Hex -> SGR | `liquid_light` FG Hex -> SGR | Paired Layer BG |
| --- | --- | --- | --- | --- |
| Card Top & Left Specular | `╭`, `─`, `│`, `╰` | `#7CC4FF` -> `\u{001b}[38;2;124;196;255m` | `#FFFFFF` -> `\u{001b}[38;2;255;255;255m` | `Z2` (`#13203A` / `#F7FAFF`) |
| Card Bottom & Right Shadow | `╮`, `│`, `─`, `╯` | `#23375C` -> `\u{001b}[38;2;35;55;92m` | `#8CA8CE` -> `\u{001b}[38;2;140;168;206m` | `Z2` (`#13203A` / `#F7FAFF`) |
| Focused Top & Left Specular | `┏`, `━`, `┃`, `┗` | `#5CC2FF` -> `\u{001b}[1;38;2;92;194;255m` | `#0062D6` -> `\u{001b}[1;38;2;0;98;214m` | `Z3`/`Z4` |
| Focused Bottom & Right Shadow | `┓`, `┃`, `━`, `┛` | `#1C3054` -> `\u{001b}[38;2;28;48;84m` | `#6E89B0` -> `\u{001b}[38;2;110;137;176m` | `Z3`/`Z4` |
| Primary Ink Text | ASCII / Unicode | `#F2F7FF` -> `\u{001b}[38;2;242;247;255m` | `#091326` -> `\u{001b}[38;2;9;19;38m` | Current `Z` layer BG |
| Dim / Secondary Text | ASCII / Unicode | `#9CB4D8` -> `\u{001b}[38;2;156;180;216m` | `#182642` -> `\u{001b}[38;2;24;38;66m` | Current `Z` layer BG |

## 3. Eighth-Block Liquid Shimmer Progress Bar (`▏..█`)

Replaces coarse `[====   ]` and whole-cell `█░` bars with **8x sub-cell resolution** using Unicode eighth-block characters:

- Fractional glyph LUT (1..8 eighths):
  - `1/8`: `\u{258F}` (`▏`)
  - `2/8`: `\u{258E}` (`▎`)
  - `3/8`: `\u{258D}` (`▍`)
  - `4/8`: `\u{258C}` (`▌`)
  - `5/8`: `\u{258B}` (`▋`)
  - `6/8`: `\u{258A}` (`▊`)
  - `7/8`: `\u{2589}` (`▉`)
  - `8/8`: `\u{2588}` (`█`)
- Empty track cell: `\u{2591}` (`░`) or sleek hairline `\u{2500}` (`─`) styled with `Z1` muted track RGB (`#293B5C` dark / `#C9D6EA` light) over `Z2` panel background.
- **Liquid Shimmer Wave:** When animation is active (`reduced_motion == false` and progress `< 100%` or actively updating), a cosine brightness highlight travels across the filled segment (`#5CC2FF` -> `#9CE8FF` -> `#5CC2FF`) over the analytical `gentle` envelope and halts cleanly when settled (**0 idle wakeups**). When `reduced_motion == true`, shimmer is static (`phase = 0`).

```
Width = 16 cells (128 sub-steps):
  0.0%:  ░░░░░░░░░░░░░░░░   0%
 34.4%:  █████▌░░░░░░░░░░  34%   (5 full + 4/8 '▌' + 10 empty)
 68.0%:  ██████████▉░░░░░  68%   (10 full + 7/8 '▉' + 5 empty, shimmer peak on cells 7..9)
100.0%:  ████████████████ 100%   (emerald-mint success settle #2EE59D / #007A5A)
```

## 4. Terminal Capability Detection & Fallback Matrix

Capability detection inspects environment flags deterministically (`detect_terminal_color_capability`):

1. `NO_COLOR` non-empty -> `ColorCapability.NoColor` (highest precedence per `no-color.org`).
2. `COLORTERM` contains `"truecolor"` or `"24bit"` -> `ColorCapability.TrueColor`.
3. `TERM` contains `"256color"` -> `ColorCapability.Palette256`.
4. Otherwise (unless `TERM == "dumb"`) -> `ColorCapability.Ansi16` (or `NoColor` for `TERM == "dumb"`).

| Feature / Element | `TrueColor` (24-bit RGB) | `Palette256` (xterm 6x6x6 + gray) | `Ansi16` (4-bit SGR) | `NoColor` (`NO_COLOR=1`) |
| --- | --- | --- | --- | --- |
| **Escape Prefix** | `\u{001b}[` | `\u{001b}[` | `\u{001b}[` | None (zero SGR codes emitted) |
| **Z0..Z4 Layering** | Exact Porter-Duff RGB `\u{001b}[48;2;r;g;bm` | Nearest perceptual xterm index `\u{001b}[48;5;nm` | Black/Blue/White fallback BG or default BG | Default terminal BG |
| **Specular Borders** | Directional bright TL `#7CC4FF` vs dim BR `#23375C` | Bright cyan `fg_256(117)` TL vs `fg_256(24)` BR | `BRIGHT_CYAN` TL vs `DIM` BR (`╭─╮│╰─╯` / `┏━┓`) | Uncolored `╭─╮│╰─╯` / `┏━┓` (`*` focus marker) |
| **Progress Bar** | Eighth-blocks `▏..█` + cosine RGB shimmer | Eighth-blocks `▏..█` + 256-color ramp | Eighth-blocks `▏..█` + `CYAN`/`GREEN` | Eighth-blocks `▏..█` + `░` + numeric `%` |
| **Idle CPU Wakeups** | `0` when settled | `0` when settled | `0` when settled | `0` always |

## 5. Correctness Fixes Required in TUI Core

1. **`src/lib/nogc_sync_mut/tui/style.spl` (`\033` -> `\u{001b}`):** Replace every `"\033[..."` string literal in `fg_ansi_code`, `bg_ansi_code`, `fg_rgb_ansi_code`, `bg_rgb_ansi_code`, `style_to_ansi`, and `styled` with `"\u{001b}[..."` so `style.spl` produces valid ESC (`0x1B`) bytes matching `app/ui.render/ansi.spl` and `app/ui.tui/screen.spl`.
2. **`src/app/ui.tui/screen.spl` (`SgrState` orthogonal tracking):** Replace single-string overwrite (`style = esc`) in `_scan_token_style` with an `SgrState` struct maintaining `fg_seq`, `bg_seq`, `bold`, `dim`, `italic`, and `underline` independently, supporting compound SGR sequences like `\u{001b}[1;38;2;240;246;255;48;2;20;32;56m` so layered `Z0..Z4` panel backgrounds survive splicing colored text inside panels.

## 6. Verified 24-Bit TrueColor TUI Capture (Carbon Cycle-4 `#19: 9.5/10 PASS`, `#29: 9.6/10 PASS`)

![24-Bit TrueColor TUI 4-Theme Companion](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/tui_4themes.png)
