# Harbor Dark (`harbor_dark`)

Harbor Dark is an example local dark variant reusing the `liquid` family's
geometry, icons, and widget defaults with a deep maritime slate-blue palette.

## Semantic Anchors & WCAG Contrast

- Background (`--ui-bg`): `#07131e`
- Foreground (`--ui-fg`): `#f1f7fc` (contrast > 16.5:1, WCAG AAA)
- Secondary text (`--ui-dim`): `#bfd2e2` (contrast > 11.4:1, WCAG AAA)
- Accent (`--ui-accent`): `#38bdf8` (contrast > 8.6:1 on `#07131e`)
- Content well (`--app-content-well`): `rgba(7,19,30,0.98)` (opaque reading surface, `0px` blur)
- Hover, pressed, focused, selected, disabled, warning, inactive-window, and high-contrast states inherit and override only changed roles from the Liquid family.
