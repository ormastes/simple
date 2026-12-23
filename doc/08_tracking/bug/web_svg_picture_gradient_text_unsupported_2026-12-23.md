# Our own SVG pictures with gradients or text are not drawn

**Bug ID:** `web_svg_picture_gradient_text_unsupported_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/skia/feature/codec/svg_render.spl`
**Reproducible by:** simple-iceman.svg or phase1-image-lines.svg as a data:image/svg+xml background or img
**Shard:** `doc/08_tracking/bug/db/web_svg_picture_gradient_text_unsupported_2026-12-23.sdn`

## Description

The codec refuses a picture that uses something it cannot draw, so that no half-right picture is shown. The two
largest SVG files of our own are refused. What each one needs:

| File | Bytes | Refused at | Needs |
|---|---|---|---|
| `assets/brand/simple-iceman.svg` | 1184 | `<rect>` | `<linearGradient>` with two stops, `fill="url(#bg)"`, gradient units of the shape's box |
| `src/app/vscode_extension/examples/phase1-image-lines.svg` | 1048 | `<rect>` | the same gradient with percent offsets, and `<text>` with `text-anchor`, `font-family`, `font-size`, `font-weight` |

Everything else in them (rounded rectangles, circles, paths, round line ends, `opacity`, `fill-opacity`, `<title>`)
is supported. So linear gradients alone would make the brand picture drawable; the second one also needs text, which
needs a font inside the codec.

The refusal is not silent: the first time a picture is refused, one line names the reason, for example
`[svg-image] picture not drawn: SVG uses an unsupported feature in <rect> (data URL of <n> bytes)`. After 32
different pictures no more lines are written.

## Open

Nothing is implemented for this. Read from the files; no picture was compared with Chromium.
