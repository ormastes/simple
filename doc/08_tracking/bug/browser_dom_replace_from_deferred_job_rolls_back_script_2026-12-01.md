# A body `innerHTML` write from a deferred job rolls back the whole inline script

- Date: 2026-12-01
- Status: **OPEN.** Pinned by the in-development spec
  `test/01_unit/lib/nogc_sync_mut/js/engine/async/js_page_dom_after_job_spec.spl`.
- Area: `src/lib/gc_async_mut/web/browser_session.spl` (`publish_dom_snapshot`,
  around line 3245), DOM publication. This is not in the JS engine.
- Reproduces on pristine `origin/release/1.0.0` at `16ac9bee262`, using the
  interim seed `f43f68c218e` via `simple test`.

## Symptom

```
<script>Promise.resolve().then(() => {
  document.body.innerHTML = '<div>x</div>'; document.title = 'p'; });</script>
```

After `BrowserSession.open_html`:

- the title is still the page URL;
- `session.warnings` contains `inline script error: invalid_document`;
- the rendered document shows `<script></script>` with the original body, so
  the whole script transaction was rolled back.

The same happens for a `setTimeout(..., 0)` callback. In both cases a
synchronous `document.body.innerHTML = ...` works.

These deferred-job writes do work:

- `document.title = ...`;
- `getElementById(..).textContent = ...`.

Chrome applies all three.

## Impact

A page that renders after `await fetch(...)` or after any `.then` cannot
replace its body. This is the most common async-page pattern.

## Next step

Trace why `publish_dom_snapshot(replace_document=true)` returns
`invalid_document` for a candidate produced inside the flush loop
(`browser_session.spl` around line 3915). The suspects are:

- `dom_identity_index_build`;
- `install_document_state` on the cloned runtime state, called after the
  microtask drain.
