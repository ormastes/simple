# SimpleOS Web WM Guide

The SimpleOS Web WM is the browser-hosted runtime for the SimpleOS desktop
shell. It serves a themed desktop page over HTTP and drives windows through a
WebSocket message stream.

Current runtime identity:

- page title: `SimpleOS Web WM`
- fixture: `examples/06_io/ui/simpleos_web_wm.ui.sdn`
- theme: `glass_obsidian_dark`
- default window set: `Terminal`, `Editor`, `Browser`, `File Manager`

---

## Entrypoint

The standard entry is:

- [examples/06_io/ui/web_wm.spl](../../../../examples/06_io/ui/web_wm.spl)

That entry routes into:

- [src/app/ui.web/server.spl](../../../../src/app/ui.web/server.spl)
- [src/app/ui.web/html.spl](../../../../src/app/ui.web/html.spl)
- [src/app/ui.web/ws_handler.spl](../../../../src/app/ui.web/ws_handler.spl)

---

## Runtime Model

The browser client loads:

- `/` for the HTML shell
- `/ws` for the live WM message stream

The HTML shell embeds:

- theme CSS from `generate_css(theme)`
- the WM implementation from `src/app/ui.web/wm.js`
- a generated boot script from `generate_wm_js()`

The server upgrades `/ws` to a WebSocket and pushes WM messages such as
`openWindow` into the browser.

---

## First-Load Behavior

The WM is expected to render on the first page load from a clean server start.

The boot script only creates the `SimpleWindowManager`, also when the page has
already loaded. `wm.js` logs in, opens the WebSocket and reconnects. The server
answers one connection at a time, so the page must not open a second WebSocket:
no other request of the page is answered while one is open.

Expected runtime truth for a healthy first load:

- title `SimpleOS Web WM`
- 4 windows visible
- 4 taskbar items visible
- `simpleWM.ws.readyState` is `1` in the browser console

---

## Theme Path

The Web WM does not keep a separate visual palette.

Theme flow:

1. `examples/06_io/ui/simpleos_web_wm.ui.sdn` selects `glass_obsidian_dark`
2. `src/app/ui.web/html.spl::generate_css()` derives CSS from the shared glass
   token path
3. window chrome, taskbar, borders, and traffic-light buttons are generated
   from the shared theme/token layer
4. Simple Web app-window HTML is wrapped by
   `src/os/compositor/simple_web_window_renderer.spl` with the same generated CSS
5. `src/lib/gc_async_mut/gpu/browser_engine/style_block.spl` applies embedded
   `<style>` blocks and resolves CSS variables before pixel rendering

For the full theme/token architecture, see
[stitch_simple_os_theme.md](../../ui/stitch_simple_os_theme.md).

---

## Running It

The practical runtime path today is source execution:

```bash
src/compiler_rust/target/bootstrap/simple examples/06_io/ui/web_wm.spl
```

Then open the URL that the start prints. It logs one browser in and works once;
after each login the server prints the next one:

```text
http://127.0.0.1:3333/#login=<secret>
```

### Current compile-path caveat

Direct compile of examples that import the web backend is still not fully
closed. The compile-time resolver now finds the dotted backend path
(`app.ui.web.server` from `src/app/ui.web/server.spl`), but direct compile
still fails one level deeper on transitive backend imports during semantic
resolution.

Current result:

- source execution launches the server
- direct compile no longer stops at `run_web` / `run_web_wm`
- direct compile still fails on transitive imports such as
  `app.io.env_ops.{env_get}` with `undefined identifier: env_get`

This is still a compiler/import-resolution issue, not a missing function in
`src/app/ui.web/server.spl`.

---

## Verification Checklist

Use this when checking the live browser runtime:

1. Start the server from a clean process.
2. Open the URL that the start prints (`http://127.0.0.1:3333/#login=...`).
3. Confirm the title is `SimpleOS Web WM`.
4. Confirm the desktop shows 4 windows.
5. Confirm the taskbar shows 4 entries.
6. Confirm taskbar click/focus/minimize/restore behavior.
7. Check that `simpleWM.ws.readyState` is `1` in the browser console.

Expected non-fatal noise:

- favicon `404`

---

## Related Tooling

- [wm_compare.md](../../app/ui/wm_compare.md)
- [wm_ui_snapshot.md](../../app/ui/wm_ui_snapshot.md)
- [platform/simpleos_dev_guide.md](simpleos_dev_guide.md)
