# `<audio controls>` alone paints nothing at 1x -- NOT REPRODUCED on release/1.0.0

- **Date:** 2026-12-04
- **Status:** OPEN (reported by the render-parity lanes; not reproduced, see below)
- **Severity:** unknown until reproduced
- **Area:** `src/lib/gc_async_mut/gpu/browser_engine/media_control_chrome.spl`
  (`chrome_audio_control_spans`), drawn from
  `simple_web_html_layout_renderer_paint_draw_ir.spl:~2274` (`_html_draw_ir_replaced_media_commands`)

## Symptom (as reported)

A page that holds only `<audio controls>` is said to paint no media controls at
device scale 1; surfaced while fixing the volume icon in PR #14187.

## Result: not reproduced

Binary: Rust interim seed (a SEED run, not the pure-Simple binary)
`/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple run` and
`.../920f2c1f1c3/simple run`; identical output on both. Source tree: origin/release/1.0.0
at `26e6b08d069` (which contains #14187).

Repro (engine2d fast path, the same entry the chrome159 specs use,
`test/01_unit/browser_engine/media_controls_paint_chrome159_spec.spl`):

```simple
use std.gc_async_mut.gpu.browser_engine.simple_web_layout_engine2d_fast.{
    simple_web_layout_render_html_pixels_engine2d_at_device_scale
}
# for each page and k in [1, 2, 4]:
#   px = simple_web_layout_render_html_pixels_engine2d_at_device_scale(page, 400, 300, k, "cpu_simd")
#   count pixels != white, and pixels with red < 200 ("dark ink": play, volume, kebab, time text)
# pages: "<audio controls>"  /  "<!doctype html>...<body><audio controls></audio></body>"
#        / the same with body{margin:0;background:#fff}
```

Observed (all four page variants identical, both seeds):

| scale | non-white px | dark ink px (red < 200) |
|-------|--------------|-------------------------|
| 1x    | 15632        | 764                     |
| 2x    | 62456        | 2880                    |
| 4x    | 249438       | 11150                   |

The 300x54 pill plus the control parts paint at every scale. So the scales that
paint are 1, 2 and 4; none was found that does not. (An earlier run on an older
main checkout, `ec01b85fe68`, gave 767 / 2886 / 11155: also painted.)

## What was tried, and what is not covered

- Bare `<audio controls>` with no doctype/body, with `<!doctype html>` only, and
  with the explicit body page; plus `display:block;margin:10px 0 0 10px`.
- NOT tried: the GPU/Vulkan paint lane, the non-fast layout renderer entry, or a
  Chrome pixel diff (no Chrome oracle run here). The reporter may have used a path
  or oracle comparison that this repro does not exercise; ask for their exact entry
  point and page before closing.
- Possible narrow cause to check if it reappears: `chrome_audio_control_spans`
  returns an empty span list when `w < 250 or h < 24 or k < 1`, so an `<audio>`
  whose content box is narrower than 250 px paints the pill but no parts. A bare
  `<audio controls>` has a 300x54 box here, so this is not hit. This is a pointer,
  not a diagnosis.
