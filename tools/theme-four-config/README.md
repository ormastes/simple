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
```

Each `gen_*.js` takes `--check`: it writes nothing and exits 1 if a committed output differs.
After any change, regenerate the snapshots under `src/lib/common/ui/generated/` with the theme compiler.
Design: `doc/05_design/theme_pro_four_config.md`.

## Captures

`capture.js` (with `shot.js`, an Electron job runner) captures the gallery pages Simple emitted, a window scene, and motion
frame strips at fixed timestamps; see the header of `capture.js`. Set `ELECTRON_BIN` to an Electron 42 binary. Output goes
to `build/theme_four_config/`, which is not tracked. `tools/electron-live-bitmap/theme_four_config_state_check.js` holds the
computed-style and pixel regression checks.
