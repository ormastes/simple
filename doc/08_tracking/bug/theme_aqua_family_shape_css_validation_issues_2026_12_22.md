# The aqua family fails theme package validation (4 issues)

- **Status:** open (P3)
- **Found:** 2026-12-22, theme-css lane; present at `9d5a46d3200a2`, aqua files unchanged since

## Evidence

`render_theme_validation_report(validate_default_theme_package())`, from a native rc.71 build of
`nogc_sync_mut.ui.theme_package`:

```
[FAIL] config/themes/families/aqua/shape.css --ui- - family shape CSS must only define shape tokens
[FAIL] config/themes/families/aqua/shape.css --ui-surface - unresolved CSS token reference
[FAIL] config/themes/families/aqua/shape.css --ui- - family shape CSS must only define shape tokens
[FAIL] config/themes/families/aqua/shape.css --ui-surface - unresolved CSS token reference
STATUS: FAIL (4 failures, 0 warnings)
```

The two issues are reported once per aqua theme (aqua_light, aqua_dark). `families/aqua/shape.css` contains `--wm-*`
lines that read `var(--ui-surface, …)` and others: the shape file may not contain `--ui-` text, and `--ui-surface` is
defined in neither aqua base file. The liquid family had the same block until 2026-12-22.

## Effect

- `validate_default_theme_package()` is not empty, so the assertions `expect(issues.len()).to_equal(0)` in
  `theme_package_spec.spl` ("validates the checked-in theme package graph", "renders a PASS validation report") and
  `css_liquid_theme_e2e_spec.spl` fail whenever they are really executed.
- `validate_theme_package_id(theme_id)` (added 2026-12-22) validates one package; the four liquid and glass packages
  report zero issues.

## To close

Remove the `--wm-*` block from `config/themes/families/aqua/shape.css` after checking that nothing reads those
variables, then regenerate `aqua_light` and `aqua_dark` snapshots. Not done in the theme-css lane: aqua is out of its scope.
