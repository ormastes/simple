# GUI Layout & Visual Design — Studio Chrome, Icon Grid & Progressive Web `<picture>` (Carbon Edition)

**Baseline:** `origin/release/1.0.0` at `d76bcb30f138`  
**Guides:** [gui_guide.md](../../07_guide/ui/gui_guide.md) · [icon_guide.md](../../07_guide/ui/icon_guide.md)

---

## 1. Golden Layering Law & Browser Chrome (`BrowserChromeLayout`)

```
+----------------------------------------------------------------------------------+
| [Tab 1 (active)] [Tab 2] [Tab 3] ... [Tab 50] [+]            [ ─ ] [ □ ] [ × ]  | <- 36px Tab Strip (Glass, 1 blur pass)
+----------------------------------------------------------------------------------+
| [<] [>] [↻] [⌂] | [🔒 https://example.org/docs        ☆] | [⌕] [☰] [⚙]        | <- 44px Unified Toolbar (Origin Locked)
+----------------------------------------------------------------------------------+
|                                                                                  |
|   --app-content-well (>= 97-100% opaque, 0px backdrop-filter blur)              |
|                                                                                  |
|   +--------------------------------------------------------------------------+   |
|   | <picture> Progressive Media Card                                         |   |
|   |   1. source[type="image/jxl"]  (Full-alpha lossless JXL, SIMD/GPU)       |   |
|   |   2. source[type="image/svg+xml"] (Clean-room Studio vector)             |   |
|   |   3. img[src="...png"]         (Deterministic static poster fallback)    |   |
|   +--------------------------------------------------------------------------+   |
|                                                                                  |
+----------------------------------------------------------------------------------+
| provenance: gpu_paint_direct_present | theme: aqua_light | spring: 145ms C^1     | <- Status Strip
+----------------------------------------------------------------------------------+
```

### 1.1 Chrome & Optical Invariants
- **4 px Rhythm:** `36px` tab strip, `44px` unified toolbar, `36px` desktop icon hit targets (`44px` touch), `8px` gap between geometric window controls (`─`, `□`, `×`).
- **Overflow Priority:** Secondary toolbar actions collapse into `overflow_menu_rect` before truncating `address_rect`; `security_badge_rect` + origin remain locked and visible during permission prompts and fullscreen transitions.
- **Material Contrast (`aqua` vs `liquid`):**
  - `aqua_light` / `aqua_dark`: `12/10/6 px` G2 squircles, `20–22px` Gaussian blur (`140–145%` sat), `0px` refraction (`ior = 1.000`), dual hairline satin.
  - `liquid_light` / `liquid_dark`: `22/14/10 px` G2 squircles, `28px` 3-pass Gaussian (`185–190%` sat), `6–7px` confined rim meniscus (`ior = 1.48`, `0px` interior shift), Schlick Fresnel catchlight.
  - Both enforce `liquid_solve_adaptive_scrim` (`>= 7.0:1` body, `>= 4.5:1` secondary, `>= 3.0:1` borders).

---

## 2. 60-App Keyline Grid, Ice Man Marks & `16/20/24 px` Optical Masters

```
64x64 Master Container (6px margin, 52x52 = 82% safe area)
+-----------------------------------+
|  1px outer border + 1px 110° rim  |
|    +-------------------------+    |
|    |  82% Safe Area [6..58]  |    |   liquid: n=4.2, r=22.5% (14px), 1.5px meniscus
|    |   Circle / Square /     |    |   aqua:   r=18.5% (12px), 0px refraction
|    |   Portrait / Landscape  |    |   plate:  <= 14% 2-stop vertical delta (no #FFF dark box)
|    +-------------------------+    |
+-----------------------------------+

2-Circle Ice Man Brand Marks (inside 82% safe area, 5 Studio Families)
  (oo) iceman       — Twin horizontal orbital discs + grounding highlight
  (*o) iceman_spark — Faceted star disc + orbital companion
  (^o) iceman_crest — Caret apex disc + twin orbit node
  (8_) iceman_link  — Stacked figure-8 conduit + horizontal base rail
  (Lo) loader       — Rising arc + twin stage node ("Lo", distinct from llm_dashboard "Ld")
```

### 2.1 Multi-Scale Contact Sheet Matrix
- **Containerized Plates (`64px`, `48px`, `32px`):** All 60 apps across `liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`.
- **Containerless Integer-Snapped Glyphs (`24px`, `20px`, `16px`):** All 216 action/category IDs (`1.0px` integer H/V strokes at `16px`, `1.25–1.5px` at `20px`, `1.5px` at `24px`, `>= 1px` clear gap).
- **International & Multi-DPI Sheets (`100/125/150/200%`):** `ko-KR`, `ar-SA` (RTL mirrored nav + origin lock), `ja-JP`, `de-DE`, and missing-favicon fallback.
