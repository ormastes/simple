# A `document.body.innerHTML` write rolls back the whole inline script

- Date: 2026-12-01
- Status: **OPEN.** Pre-existing. It reproduces on pristine
  `origin/release/1.0.0` at `16ac9bee262` with the interim seed `f43f68c218e`
  via `simple test`.
- Area: `src/lib/gc_async_mut/web/browser_session.spl`, in `publish_dom_snapshot`
  (around line 3245), which handles DOM publication. This is not the JS engine.
- Pinned by:
  - `test/01_unit/browser_engine/browser_script_execution_spec.spl`, the
    "DOM text and title mutation" example. This is the synchronous case and
    it is red on base.
  - `test/01_unit/lib/nogc_sync_mut/js/engine/async/js_page_dom_after_job_spec.spl`,
    tagged in-development. This is the case where the write comes from a
    Promise reaction.

## Symptom

```
<script>document.body.innerHTML = '<div>x</div>'; document.title = 'p';</script>
```

After `BrowserSession.open_html`, all three of these show the script was
rolled back as one transaction:

- the title is still the authored one, or the page URL if there is none;
- `session.warnings` contains `inline script error: invalid_document`;
- the rendered document shows `<script></script>` with the original body.

It is the same when the write runs:

- from a Promise reaction;
- from `queueMicrotask`;
- from a `setTimeout(..., 0)` callback.

`document.title = ...` and `getElementById(..).textContent = ...` work, both
synchronously and from deferred jobs. Chrome applies all of these writes.

## Impact

A page that builds its body with `innerHTML` cannot render it. The most common
async-page pattern, rendering after `await fetch(...)`, is included.

## Next step

Trace why `publish_dom_snapshot(replace_document=true)` returns
`invalid_document` for the candidate. Suspects:

- `dom_identity_index_build` on the re-parsed body;
- `install_document_state` on the script executor or the cloned runtime state.
