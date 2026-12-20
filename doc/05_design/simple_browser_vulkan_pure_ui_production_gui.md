# GUI Design — Pure-Simple Studio Browser Chrome & Multi-Theme Matrix

```text
+-----------------------------------------------------------------------------------+
| [o o o]  [ G  Simple Browser... x ]  [ G  Tab 2 x ] [ + ]   [v 2]  Vulkan Studio  |  <- 36px tab strip
+-----------------------------------------------------------------------------------+
| [<] [>] [R] [H]  [ https://kr.twin.test/results?q=한국어             ]   [*] [S]  |  <- 44px toolbar (20px glyphs)
+-----------------------------------------------------------------------------------+
|  (Bookmarks Bar: pixel-elided CJK & Latin pills)                       [Find x/n] |  <- 28px bar + BMH find overlay
+-----------------------------------------------------------------------------------+
|                                                                                   |
|   Web Content Viewport (Scrolled DrawIR + OpenType CFF Hangul + CSS variables)    |
|                                                                                   |
+-----------------------------------------------------------------------------------+
```

## Theme Matrix (7 Registered Profiles)

| Theme ID | Family | Mode | Window Decoration |
|---|---|---|---|
| `aqua_light` | Aqua | Light | Crisp traffic-light circles + 1px hairline border |
| `aqua_dark` | Aqua | Dark | Crisp traffic-light circles + dark graphite surface |
| `liquid_light` | Liquid | Light | Translucent glass capsules + radial ambient wash |
| `liquid_dark` | Liquid | Dark | Translucent glass capsules + obsidian glow |
| `fluid_light` | Fluid | Light | Glass capsules + shared design tokens |
| `fluid_dark` | Fluid | Dark | Glass capsules + high-contrast slate |
| `aetheric_dark` | Aetheric | Dark | Default browser obsidian glass chrome |

All 7 themes share `studio_chrome_primitives.spl` and `studio_icon_renderer.spl` with `src/app/liquid_showcase`.
