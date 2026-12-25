# The four new themes leave the window manager's own surfaces without styling

- **Status:** open (P2)
- **Known since:** 2026-12-22, listed under "Still weak" in `doc/05_design/theme_pro_four_config.md` (615 classes, in
  `theme_pro_four_config_wm_legacy_only_classes.txt`) and left to the window manager lane. It had no bug row.
- **Measured again:** 2026-12-25 at `434c1cd960`, while following up the red `web_wm_modern_shell_spec`

## What is wrong

`generate_theme_css` (`src/app/ui.web/html_css.spl`) serves the structural adapter sheet to `liquid_light`, `liquid_dark`,
`glass_light` and `glass_dark`, and the compatibility sheet to every other theme. This is on purpose: the old sheet's rules fight
the new packages. The adapter has no rules for the launcher, dock stack, stage rail, widget gallery, snap layout, live activity,
system HUD, quick settings and quality dashboard, which `html_modern_preview.spl` and `wm.js` still write.

## Measured (Linux x86_64, seed built from release `39e25c2827`, interpreter)

- `generate_wm_modern_preview_html("glass_dark")`: 774 different classes in the markup, 642 of them named by no CSS rule.
- `web_wm_modern_shell_spec.spl`: 2 of 5 examples pass. Checked one by one, 699 of its 2,419 plain `to_contain` lines on the
  page and the preview fail. The four-theme handover counted 61.
- `wm_theme_quality_report("glass_dark")` gives contrast 1.18 and 0 for the title bar height, the smallest window size and
  the button text contrast. The values do not describe the page: the report does not find what it looks for in this sheet.

Not measured: a browser. How many of these surfaces a user sees at once is not known.

## The spec and the design disagree

`web_theme_css_authority_spec.spl` requires the four themes to start with the adapter sheet. `web_wm_modern_shell_spec.spl`
still requires the compatibility sheet's content for `glass_dark`. Both cannot pass as written.

## To close

1. Give the adapter layout rules for these surfaces, with paint through package variables.
2. Make the quality report read the sheet that is served.
3. Then bring `web_wm_modern_shell_spec.spl` in line. Do not delete its checks to make it green.
