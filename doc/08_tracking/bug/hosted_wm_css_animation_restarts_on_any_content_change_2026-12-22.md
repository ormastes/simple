# hosted_wm_css_animation_restarts_on_any_content_change_2026-12-22

**Status:** OPEN (P2)

A CSS animation in a local hosted window restarts whenever anything in that window changes.

The compositor paints a local web window from its HTML text with a clock of its own. `request_to_pixel_artifact_at_time` sets `animation_epoch_ms = now_ms` whenever the content revision differs from the last one. The revision covers the whole page text, the size and the scroll offset, so typing a character, hovering a button or scrolling restarts every CSS animation in that window. Chromium keeps an animation running until its own element or `animation` value changes.

Code: `src/lib/gc_async_mut/ui/web_render_pixel_backend.spl:307`.

## Reproduction

```html
<style>@keyframes slide{from{margin-left:0}to{margin-left:160px}}
#box{width:40px;height:40px;background:#16a34a;animation:slide 4s linear}</style>
<div id="box"></div>
<button onclick="this.textContent='changed'">Change text</button>
```
Click the button after two seconds. Expected: the box goes on from the middle. Actual: it starts again at the left.

## Notes

Cause shared with `hosted_wm_page_js_reads_unthemed_layout_2026-12-22`: the page's BrowserSession owns the document and its clock, but the compositor renders a copy of the text. CSS transitions of theme states are not painted for the same reason. Proposed fix: the session owns the themed document, and the compositor paints the frame the session produces.

Until then the live scenario (`test/fixtures/hosted_wm_live_scene.txt`) gives the CSS animation a window of its own.

Shard: `db/hosted_wm_css_animation_restarts_on_any_content_change_2026-12-22.sdn`.
