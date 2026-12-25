# Theme name mappings outside the package loader give the four configs other themes' values

- **Found:** 2026-12-22, by reading the source at 78dee85e2e1e5 (window manager lane); not seen in a picture.
- **Severity:** P2. `glass_light` gets dark tokens.
- **Status:** fix implemented on `work/rel100-theme-css-followup-20261222`, verification pending (native run of
  `test/01_unit/lib/common/ui/theme_four_config_name_mapping_spec.spl`).

## Fault

`liquid_light`, `liquid_dark`, `glass_light` and `glass_dark` are theme packages of their own
(`doc/05_design/theme_pro_four_config.md`, decision D1). Three name mappings were not updated:

| Place | Before |
|---|---|
| `src/lib/common/ui/simple_theme.spl`, `_simple_theme_tokens_for_name` | `liquid_light` and `liquid` got the fluid light tokens, `liquid_dark` the fluid dark tokens; `glass_light` and `glass_dark` were not listed and fell to the last line, the obsidian dark tokens. `load_theme_package` stores the result in `ResolvedThemePackage.tokens`. |
| `src/lib/common/ui/widget_draw_ir.spl`, `_widget_draw_ir_theme_from_name` | `liquid_light` and `liquid` drew with the fluid light palette, `liquid_dark` with fluid dark. Used by the functions without a snapshot argument when the tree carries `ui_tree_theme`. |
| `src/lib/common/ui/style.spl`, `_is_light_ui_theme_name` | `liquid` counted as light, while `config/themes/theme.sdn` maps `liquid` to `liquid_dark`. |

Two more places read the family name `liquid` as light: the ANSI palette choice in `style.spl` (`UITheme.ansi`)
and the design-metadata choice in `glass_css.spl` (`generate_glass_css`). Both now read `liquid`, `liquid_glass` and
`liquid_glass_dark` as dark and `liquid_glass_light` as light. They have no assertion of their own in the spec.

The render snapshot path does not use these functions, so pictures made from a snapshot are not affected.

## Fix

Each of the four ids has its own branch in all three places (design tokens `GlassDesignTokens.liquid_light`,
`liquid_dark`, `pane_light`, `pane_dark`; palettes `liquid_light()`, `liquid_dark()`, `glass_light()`, `glass_dark()`).
The names `liquid`, `liquid_glass`, `liquid_glass_dark`, `liquid_glass_light`, `simple_liquid_light` and
`simple_liquid_dark` are read as in `theme.sdn`. The four ids never reach a default branch.

## Prevention

`theme_four_config_name_mapping_spec.spl` asserts own tokens per id, that no light config resolves `--ui-fg` to a
dark theme's value, the family names against `resolve_theme_alias`, the widget palette id per name, and the
terminal palette per config. The family names `liquid` and `liquid_glass` in the terminal palette and in
`generate_glass_css` have no assertion: a test would need a new public function that takes a bare name, which the
public-primitive gate refuses. Similar pattern checked: `glass_design_tokens` in `src/lib/common/ui/glass/theme.spl` already maps the
four ids to themselves (asserted in `glass_obsidian_theme_spec.spl`).
