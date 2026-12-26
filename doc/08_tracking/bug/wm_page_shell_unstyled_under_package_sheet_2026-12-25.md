# The four new themes leave the window manager's own surfaces without styling

- **Status:** closed (P2, fixed 2026-12-26 at `f3f6547376744bb217546883059daef055b12360`)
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

## Resolution (2026-12-26)

1. Added `src/app/ui.web/html_css_wm_adapter.spl` (`append_wm_shell_structural_adapter_css`) and wired it into
   `generate_package_authoritative_css` (`src/app/ui.web/html_css.spl`). All 615 classes from
   `doc/05_design/theme_pro_four_config_wm_legacy_only_classes.txt` (launcher, dock stack, stage rail, widget gallery,
   snap layout, window arrange, live activity, system HUD, privacy indicator, quick settings, notification center,
   clipboard history, screen capture, wallpaper picker, accent palette, shortcut overlay, gesture hints, resize HUD,
   quality inspector dashboard) now have structural layout and state rules using theme package CSS variables (`var(--ui-*)`,
   `var(--app-*)`, `var(--font-*)`, `var(--motion-*)`), with zero hardcoded paint literals and without colliding with
   package paint ownership.
2. Updated `src/app/ui.web/wm_quality_contract.spl` so `wm_theme_quality_report` resolves package CSS custom properties
   (`--ui-fg`/`--ui-bg`, `--ui-accent-text`/`--ui-accent-cta`, `--ui-badge-text`/`--ui-badge-background`,
   `var(--ui-...)` rule dimensions) and computes WCAG 2.1 sRGB luminance contrast accurately across `liquid_light`,
   `liquid_dark`, `glass_light`, `glass_dark` as well as compatibility themes (`aetheric_dark`, `fluid_light`).
3. Reconciled `test/01_unit/app/ui/web_wm_modern_shell_spec.spl` (keeping all surface/quality checks and adding
   4-theme quality assertions) and added a package-variable WM shell coverage prevention check in
   `test/01_unit/app/ui/web_theme_css_authority_spec.spl`.

### Verification (Linux x86_64, rust_seed interpreter, `source_sha=f3f6547376744bb217546883059daef055b12360`, no browser)
- `test/01_unit/app/ui/web_wm_modern_shell_spec.spl`: 5/5 passed
- `test/01_unit/app/ui/web_theme_css_authority_spec.spl`: 8/8 passed
- `test/01_unit/app/ui_web/html_css_theme_authority_spec.spl`: 6/6 passed
- `test/01_unit/app/ui/web_html_module_split_spec.spl`: 2/2 passed
- `test/01_unit/lib/common/ui/native_web_fallback_css_spec.spl`: 7/7 passed
- `test/01_unit/app/ui/ui_web_wm_connect_spec.spl`: 8/8 passed
- `test/01_unit/app/ui/ui_web_shared_wm_multiconn_spec.spl`: 5/5 passed
- `test/03_system/app/ui/feature/liquid_glass_theme_spec.spl`: 4/4 passed
- `close_evidence`: `reproducer=test/01_unit/app/ui/web_wm_modern_shell_spec.spl` `prevention=test/01_unit/app/ui/web_theme_css_authority_spec.spl`
- Tracking v2 §9 tables (`bug_classification`, `bug_acceptance`, `bug_acceptance_receipts`, `bug_disposition`, `bug_closure`) recorded in `doc/08_tracking/bug/db/wm_page_shell_unstyled_under_package_sheet_2026-12-25.sdn` with `source_sha=f3f6547376744bb217546883059daef055b12360`.
