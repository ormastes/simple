# Generated snapshots of aetheric, fluid and aqua say title weight 400 while their CSS makes window titles bold

- **Found:** 2026-12-23, while fixing the same fault for liquid and glass (commit dcb02cc34cfba).
- **Severity:** P3.
- **Status:** CLOSED (FIXED, 2026-12-31, commit `78b0e08c83`). Resolved `.wm-title` `var(--font-weight-bold)` in `_material_from_css`, updated snapshots and `verify_snapshots.js`, verified `theme_package_spec.spl` 21/21 PASS and `theme_snapshot_title_weight_prevention_spec.spl` 2/2 PASS.

## Fault

The window manager and SimpleOS draw window titles from the font fields of the snapshot's material. The generator
(`_material_from_css` in `src/lib/nogc_sync_mut/ui/theme_package.spl`) reads the last exact `.wm-title` rule of the
composed package CSS, but accepts a plain number only. These five themes declare the title weight through a token, so
their snapshots keep the base weight.

| Theme | `.wm-title` in the package CSS | Resolves to | Snapshot `font_weight` | Snapshot `font_size_px` |
|---|---|---|---|---|
| aetheric_dark | `font-weight: var(--font-weight-bold)` | 650 | 400 | 14 |
| fluid_light | `font-weight: var(--font-weight-bold)` | 650 | 400 | 14 |
| fluid_dark | `font-weight: var(--font-weight-bold)` | 650 | 400 | 14 |
| aqua_light | `font-weight: var(--font-weight-bold)` | 600 | 400 | 13 |
| aqua_dark | `font-weight: var(--font-weight-bold)` | 600 | 400 | 13 |

None of the five declares a font size on `.wm-title`; the size follows `--font-size-base` and is right.

## Why it was left

`test/01_unit/lib/common/ui/theme_package_spec.spl` asserts `material.font_weight == 400` for the default theme, and
other lanes hold picture baselines of these themes. Changing five snapshots during the comparison would move them.

## Fix when taken

Resolve one `var()` reference of the title rule against `base.css` in the generator, regenerate all nine snapshots,
change the assertion in `theme_package_spec.spl`, and let `tools/theme-four-config/verify_snapshots.js` resolve the
reference the same way (today it mirrors the plain-number rule, so it passes for these five).
