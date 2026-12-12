# SSR hydration scanner: residual WHATWG tokenizer gaps (2026-12-12)

Status: open (P3). Found by the independent review of the hydration hardening
follow-up to PR #16360 (`src/lib/common/ui/html_ui/doc_ops.spl`). These were
deliberately left out of that PR; each needs only a missed or misplaced
hydration binding on unusual input, not a crash.

1. **Script double-escape states not modelled** — `_after_open_tag` ends a
   `<script>` at the first `</script>`. Per WHATWG, inside
   `<script><!--<script>` the first `</script>` is still script data, so
   `<script><!--<script></script><div id=app></div></script>` makes the scanner
   bind the decoy `div` inside the script.
2. **`noscript` disagreement with the in-repo engine** — `_is_raw_text_tag`
   skips `noscript` content (scripting-enabled semantics), but
   `browser_engine/html_tokenizer.spl` parses it as elements and
   `BrowserSession.new_without_runtime()` runs with scripting off. With a
   duplicated id, `hydrate` and `be_dom_find_by_id` can resolve different
   elements. Pick one scripting flag and use it in both.
3. **Quote after `=` inside an unquoted value** — `_find_tag_end` opens a
   quote at `'` in `<a href=x='y>`; the spec ends that tag at the first `>`.
   Track "inside unquoted value" so `=` there does not re-arm quoting.
4. **Listener attachment before runtime install** —
   `BrowserSession.publish_dom_snapshot` calls `hydrate_event_listeners` on the
   candidate DOM before the two fallible `install_document_state` calls; a
   failed publish leaves listeners on a candidate the caller still holds.
   Move it later only after confirming `install_document_state` does not read
   listeners.
