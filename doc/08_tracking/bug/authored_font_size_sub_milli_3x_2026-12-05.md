# An authored font size finer than milli-px keeps the truncated size at device scale 3

- **Id:** authored_font_size_sub_milli_3x_2026-12-05
- **Severity:** P4. This needs an authored size with more than three
  decimals that lands on a 26.6 boundary when scaled. The catalog has none.
- **Status:** open.
- **Observed:** 2026-12-05, Rust seed `4782e31b6ea` (vulkan,cuda), branch
  `work/render-ua-font-3x-20261205`. Chrome for Testing 159.0.8154.6 was run
  with `--force-device-scale-factor=3`.

## Repro

```html
<button style="font-size:13.333333px">Alpha</button>
<div style="font:13.333333px Arial">Alpha</div>
```

At 3x each label is 51 px over tolerance 8. An authored `13.333px` and the
UA control font are both 0 since the UA fix.

## Cause

Chrome parses the length as a float, so 13.333333 x 3 = 40.0f: font-cache
key 4000, 26.6 size 2560. Simple's parsers (`svg_number_milli`,
`parse_font_shorthand_size_milli`) keep three decimals, giving 13333 milli,
then 39.999 px at 3x: key 3999, 26.6 size 2559.

The UA control font was fixed by carrying an exact 40/3
(`Style.font_size_thirds`, `ua_control_font_size_milli_3x_2026-12-05.md`).
Authored lengths need a precision finer than milli, or the f32 size, to
reach the device-scale step without changing any size whose milli value is
exact. The 14.4px-at-4x and 18.72px pins must stay as they are.

The `em` / `%` children of a UA control are a related open case. Chrome
derives them from the float 13.333333, Simple from milli 13333. This is
unmeasured.
