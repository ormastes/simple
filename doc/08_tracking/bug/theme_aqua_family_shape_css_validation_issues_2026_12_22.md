# The aqua family fails theme package validation (4 issues)

- **Status:** closed 2026-12-25 (P3)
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

## Fixed 2026-12-25

The ten `--wm-*` lines are gone from `config/themes/families/aqua/shape.css`, and the `aqua_light` and `aqua_dark` snapshots
were regenerated with `theme_sync.spl compile-to-spl`. `tools/theme-four-config/verify_snapshots.js` passes for all nine packages.

One of the lines did have a reader. `src/lib/common/ui/wm_theme_css.spl` looks for `--wm-accent` before `--ui-accent`. The line
only pointed to `--ui-accent`, which both aqua base files define, so the accent does not change. No code reads the other nine.

| Spec | Before | After |
|---|---|---|
| `theme_package_spec.spl` | 19 of 21 | 21 of 21 |
| `css_liquid_theme_e2e_spec.spl` | 6 of 7 | 7 of 7 |

`liquid_glass_theme_spec.spl` required three of the removed lines in the aqua snapshots. It now requires that none of the four
liquid and aqua snapshots has them. The other 75 specs that name this theme code gave no worse result than before.

Run on Linux x86_64 with a seed built from release `39e25c2827`, interpreter.
