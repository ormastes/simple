# browser_session_spec: remaining 14 reds after the helper and diagnostic fixes

Status: open — design decision needed (source contract vs spec oracle).
Found while fixing `test/01_unit/lib/common/web/browser_session_spec.spl` on
release/1.0.0 `5f2c3575639`, seed `f43f68c218e`.

## What the spec expects vs what the session does

The spec scenarios below were authored against "an image resource is keyed by
its authored (or resolved) URL, and a failed image leaves no admitted source".
The session now keys every started image by a synthetic render key
(`simple-render-image:<n>`, `_start_image_source` in
`src/lib/gc_async_mut/web/browser_session_loading.spl`) and keeps a failed
source in `admitted_image_sources` with an empty render key
(`_remove_failed_image_source`, same file) so the node keeps its
`simple-blocked-image:load-error` binding.

| scenario | observed failure |
|---|---|
| discovers, redirects, and commits bounded PNG image resources | `expected simple-render-image:0 to equal /start.png` |
| resolves stylesheet and inline background images with stable keys | `expected simple-render-image:0 to equal https://example.com/img/hero.png` |
| loads a JavaScript-introduced background once without restarting animations | `expected simple-render-image:0 to equal dynamic.png` |
| loads a Simple Script-introduced background after script execution | `expected simple-render-image:0 to equal simple.png` |
| invalidates render resources on image completion and failure | `expected 1 to equal 0` (`admitted_image_sources.len()` after a 503) |
| allows a failed dynamic image response to retry | `called unwrap on None` — the retained failed source suppresses the retry request |
| blocks dynamic backgrounds with CSP and rejects their late stopped response | `called unwrap on None` |

The render keys came from `c6f78c24834` ("retain frames and bind resource
identity"); the spec rows were not migrated with it.

## Separate: @import parent remainder never commits

"commits imported background CSS before its parent remainder": with
`base.css` = `@import '/theme.css';.hero{background:url('parent.png')}` and
`theme.css` registered, `open_html` returns Ok with `current_style_html == ""`
and one pending request. Expected the child rule first and the deferred parent
remainder last (`_advance_stylesheet_loading`, `source.kind == "deferred"`).

## Needed

Pick the contract: either the spec moves to render keys (and the failed-source
retention), or `image_uri` / `image_resource_key` go back to authored keys and
failed sources are dropped so a retry can start. Then fix the @import ordering.

## Unmasked once the spec helpers were restored (not triaged yet)

These scenarios used to die on "function `_browser_route` not found" (or
`_browser_focused_author_id`) before reaching their assertions:

| scenario | observed failure |
|---|---|
| retires target capture and bubble once listeners after one dispatch | `expected 2 to equal 0` |
| retires a once listener before its callback attempts reentrant dispatch | `expected 1 to equal 0` |
| keeps duplicate and removal identity independent of once | `expected 1 to equal 0` |
| deletes one UTF-8 scalar from focused text input | `expected <input id='name' value='café' data-focused> to contain value="caf"` |
| edits UTF-8 text at the caret and replaces selections | `expected <input ... value="aXéz" ...> to contain value="aéXz"` |
| exposes canonical raw keyboard payload without retaining key state | `expected Unidentified to equal !` |
