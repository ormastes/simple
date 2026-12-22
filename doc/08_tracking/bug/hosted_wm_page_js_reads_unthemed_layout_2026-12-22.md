# hosted_wm_page_js_reads_unthemed_layout_2026-12-22

**Status:** OPEN (P2)

Page JavaScript in a themed hosted window reads element positions from a layout without the theme.

`_compute_current_layout_readback` lays out the page without the theme markup (`#app > #wm-app-content`) and theme CSS that the compositor adds when it paints. `getBoundingClientRect`, `offsetTop` and similar values therefore differ from what is on the screen in every themed window, and scripts that place menus or drag handles put them in the wrong position.

Code: `src/lib/gc_async_mut/web/browser_session_runtime.spl:6433`.

## Reproduction

```html
<button id="a" class="widget-button">Target</button>
<div id="mark" style="position:absolute;width:4px;height:4px;background:#ef4444"></div>
<script>
var r = document.getElementById('a').getBoundingClientRect();
var m = document.getElementById('mark');
m.style.left = r.left + 'px'; m.style.top = r.bottom + 'px';
</script>
```
Open it as a local window with theme `glass_light`. Expected: the red mark touches the bottom left corner of the button. Actual (from the source, not yet observed in a running window manager): it is off by the theme's content padding and the themed button height.

## Notes

Hit tests had the same defect and now use the themed layout (`HostedWebContentSession._lay_out_page`). That layout cannot be reused here at low cost: the readback maps nodes of the unthemed document to DOM nodes, and the themed document has other node indexes. The fix proposed in `hosted_wm_css_animation_restarts_on_any_content_change_2026-12-22` removes the second document.

Shard: `db/hosted_wm_page_js_reads_unthemed_layout_2026-12-22.sdn`.
