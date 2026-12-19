# DOMContentLoaded skips a document listener after a script inserts an element

- **Status:** open
- **Found:** 2026-12-19, while writing `test/01_unit/lib/common/web/browser_window_load_event_spec.spl`
- **Area:** `src/lib/gc_async_mut/web/browser_session_loading.spl` (`_fire_dom_content_loaded`)

## Reproduction

```html
<html><body><script>
document.addEventListener('DOMContentLoaded', function(e){ document.title = 'dcl'; });
</script><script>
var late = document.createElement('div');
document.body.appendChild(late);
</script></body></html>
```

`BrowserSession.open_html` loads it and `current_title` stays empty: the listener
never runs. Instrumented run: `state.document_route` is set, `dom_tree_bound` is
true, two callable listeners are registered, and `dispatch_dom_event_route(route,
"DOMContentLoaded", true, false)` returns `Ok` with **0 actions**.

Without the second script (no element inserted), the same listener runs
(`browser_dom_content_loaded_spec.spl` passes 8/8).

## Likely cause

The listener was registered against the document route of the DOM generation
current when the first script ran. The second script's `appendChild` publishes a
new DOM generation, and the listener bucket is keyed on the old route
(`_browser_dom_listener_bucket_key`), so the dispatch at the new document route
finds no listener. Window listeners (keyed on the window object id) are not
affected: the window `load` event fires on the same page.

## Unblock condition

Document (and element) listeners must survive a DOM generation change, either by
re-keying listener routes when a generation is published or by keying document
listeners on the document object id. Reproducing spec, RED on this branch and
on the base (release/1.0.0 at 0b5f103774e):
`test/01_unit/lib/common/web/browser_dom_content_loaded_spec.spl:183` ("runs a document listener after a later script inserts an element").
