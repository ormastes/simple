# browser_session_spec: remaining 14 reds after the helper and diagnostic fixes

Status: fixed 2026-12-03 — the 7 image-key rows (owner option B) and the 7
non-image rows, each by its own lane; see the two resolution sections below.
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

### Resolved 2026-12-03 — owner option B (lane work/browser-image-key-state-20261203)

Per-binding render keys stay (the CSP alias scenario in
`simple_web_browser_engine_security_spec.spl` needs them). Changes:

- `BrowserImageSource.load_state` = `admitted` / `blocked` / `limit` /
  `failed` replaces the overloaded empty render key; only `admitted` owns a
  key.
- A failed (or CSP-blocked) inline-background binding stays (and suppresses
  re-requests) until its node drops or re-sets the URL;
  `_retire_stale_unadmitted_image_bindings` then retires it and the next
  discovery issues a fresh request. This was the root of both
  `unwrap on None` rows: the retry row never re-requested, and in the CSP row
  64 stale blocked bindings on one node filled discovery's 64-image cap, so
  `allowed.png` was never queued.
- Render keys number from `BrowserSession.next_image_render_key_id`, not
  `admitted_image_sources.len()`. The suspected key reuse reproduced: a
  pending image pruned by `stop_loading` let the next image take the key of a
  live one (new spec row "never reissues a live render key after stop and a
  new dynamic image").
- The 4 naming rows (and the naming asserts inside the lifecycle rows) now
  assert the bound `resolved_url` plus the `simple-render-image:` prefix. The
  two `admitted_image_sources.len() == 0` oracles after a 503 became
  "0 admitted, 1 failed" — option B keeps the failed binding by design.

### Still open — found by this lane, pre-existing at base `9ad829cfb4b` (seed `f43f68c218e`)

- **Inline-background load-error paint is never applied.** After a 503 the
  render document still shows `url("simple-render-image:0")`, not
  `simple-blocked-image:load-error`. `_set_node_image_render_key`
  (`browser_session_runtime.spl`) re-binds against the hidden
  `\u0000simple-render-image-style`, whose `url()` is already the render key,
  so `bind_render_background_url`'s `resolved_url` match never fires. Any
  later `style` write clears the hidden attribute, and the node then renders
  its authored URL. The output is identical at base and head (focused probe;
  not committed).
- **The CSP binding scenarios in `simple_web_browser_engine_security_spec.spl`
  are red at base.** Both die in `register_resource` with
  `undefined field 'r' ... i64`: `_csp_alias_png_hex` calls
  `byte.to_i64().to_hex()`, which the seed resolves to a colour `to_hex`.
  With a digit-table hex helper in a focused copy, they still fail
  identically at base and head (`expected 3 to equal 2`,
  `expected 1 to equal 4`, `expected -1 to be greater than -1`).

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

## Fixed 2026-12-03 (branch `work/browser-session-reds-b-20261203`): the 7 non-image reds

All 7 were red at base `999cd18c84c` and green after the fix (focused
copy of the 7 scenarios, seed `920f2c1f1c3`, `simple run`). The 7 image-key
rows above (including the line ~615 scenario mislabelled "once-listener")
are untouched; they belong to the image-key lane.

| scenario | root cause | fix |
|---|---|---|
| commits imported background CSS before its parent remainder | The `@import` ordering was already right (`active_load.stylesheet_html()` held child then parent). `current_style_html` was published only at load finalization, which waits on the pending `parent.png` image request. | Publish the cascade when the stylesheet phase completes, like Chrome. `_commit_load_style_html` (`browser_session_loading.spl`) advances `style_revision` only when the text changes, so the publish at stylesheet completion and the one at finalization count as one style change. |
| retires target capture and bubble once listeners after one dispatch; retires a once listener before reentrant dispatch; keeps duplicate and removal identity independent of once | The once listeners did retire. `_browser_session_add_callable_tokens` wrote the dispatch-local `js-listener:<n>` tokens onto the live path nodes (`BeDomNode` is a class), so the next dispatch reported the retired listeners as actions. | Add the tokens to a dispatch-local copy of each path node (`_browser_session_dispatch_local_node`, `browser_session_runtime.spl`). |
| deletes one UTF-8 scalar from focused text input; edits UTF-8 text at the caret and replaces selections | The caret and selection are byte offsets, but their bounds used `text.len()`, which counts characters under the seed (`"café".len() == 4`, `byte_len() == 5`). The end-of-text caret landed inside `é` or one scalar early. | Use `byte_len()` for every selection bound, the End key, the replace-all end, and the post-edit caret. JS-visible `selectionStart` units are unchanged. |
| exposes canonical raw keyboard payload without retaining key state | In `browser_dom_keyboard_key`, the Shift+digit `match` was the last statement of an `if` body, so its value was discarded and the code fell through to `Unidentified`. | Move it to `_browser_dom_shifted_digit_key` and `return` its value. |
