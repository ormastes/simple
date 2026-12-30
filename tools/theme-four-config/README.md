# Generator of the four theme configs

`liquid_light`, `liquid_dark`, `glass_light` and `glass_dark` are generated. Edit the sources here, never the outputs.

| Source | Output |
|---|---|
| `tokens.js` (one row per token, four values) | `config/themes/<theme>/base.css`, `config/themes/families/{liquid,glass}/shape.css`, `config/themes/raw/{liquid_glass,glass}/DESIGN.md` |
| `defaults.tpl.css` (one template, `$[liquid|glass]` alternatives, `%hover` state macros, `%RT{` / `%HC{` variant blocks) | `config/themes/families/{liquid,glass}/widgets/defaults.css` |

```
node tools/theme-four-config/gen_base.js
node tools/theme-four-config/gen_widgets.js
node tools/theme-four-config/gen_design.js
node tools/theme-four-config/contrast.js --min      # every row of the brief's contrast table, from the token values
node tools/theme-four-config/verify_snapshots.js    # generated snapshots against the source files
node tools/theme-four-config/glyphs.js              # app glyphs of the glyph tokens as polylines: table and Simple module
```

Each `gen_*.js` and `glyphs.js` takes `--check`: it writes nothing and exits 1 if a committed output differs.
`electron tools/theme-four-config/test_glyphs.js` draws the glyph table against the original SVG in Chromium and
checks the label rules against the package CSS (brief, 17.20).
After any change, regenerate the snapshots under `src/lib/common/ui/generated/` with the theme compiler.
Design: `doc/05_design/theme_pro_four_config.md`.

## Captures

`capture.js` (with `shot.js`, an Electron job runner) captures the gallery pages Simple emitted, a window scene, and motion
frame strips at fixed timestamps; see the header of `capture.js`. Set `ELECTRON_BIN` to an Electron 42 binary. Output goes
to `build/theme_four_config/`, which is not tracked. `tools/electron-live-bitmap/theme_four_config_state_check.js` holds the
computed-style and pixel regression checks.

## Composed CSS for tools that cannot run Simple

`compose.js` builds what a page gets: font faces, the structural adapter (the literals of `generate_package_css` in
`src/app/ui.web/html_css.spl`) and the package files in loader order.

```
const { fullCss } = require("tools/theme-four-config/compose.js");   // fullCss(theme, root, extraCss)
node tools/theme-four-config/compose.js liquid_dark out.css [--root <dir>] [--no-fonts]
node tools/theme-four-config/compose.js --check <dir with Simple-emitted <theme>.css>
```

The production path is `app.ui.web.html.generate_css`; `--check` compares the mirror with files Simple emitted.

## Checks beside the token table

| Tool | What it answers |
|---|---|
| `contrast_sweep.js` (Electron) | Contrast of every text run of a page from its computed colour over the pixels behind it. `--mode desktop` (a desktop with windows over white or black), `canvas` (an application page on the theme's own canvas), `framed` (the same page moved into a window over the worst backdrop). Exit 2 if a run is under its need. |
| `frames.js` (Electron, shown window) | Frame intervals for idle, window drag and dialog open, with missed display intervals and the raster mode. Every wait has a deadline. |
| `sync_static_tokens.js [--check]` | Rewrites the hand-written mirrors in `src/lib/common/ui/glass/{tokens,theme}.spl` from `tokens.js`. Run it after a token change. |

A page at rest is captured 1000 ms after load (the longest theme animation is 420 ms). Motion frames seek 500 ms past the
wanted time first and then back, because Chromium can keep the previous frame after a seek of a few milliseconds.

## Limit of `gen_base.js --check`

`gen_base.js` takes the order of the declarations, and the structural tokens that are not in `tokens.js`, from the
existing `base.css` and `shape.css`. For those lines `--check` proves only that a second run changes nothing. A new
structural token is therefore added to the output file once, by hand, in the place it belongs; every value that
`tokens.js` lists is owned by `tokens.js`.
