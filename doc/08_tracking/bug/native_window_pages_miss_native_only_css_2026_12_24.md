# Native window pages do not get the native-only theme CSS: disabled controls and rail names stay invisible

- **Found:** 2026-12-24, while adding `native_web_fallback_css`.
- **Severity:** P2.
- **Status:** verification_pending (2026-12-31, commit `78b0e08c83`). Non-frozen `src/app/ui.browser/backend.spl` path wired and verified (`browser_native_fallback_css_routing_spec.spl` 2/2 PASS); frozen `src/os/compositor/simple_web_window_renderer.spl` remains in `ormastes/simple-os`.

## Fault

The native web renderer paints an element with opacity below 1 as one row of pixels and draws no SVG icon (record
`native_web_renderer_opacity_group_one_row_2026_12_24`). The module `src/lib/common/ui/native_web_fallback_css.spl`,
which comes in its own commit, holds the rules that help until that is repaired, but nothing calls it yet. The two
paths that paint pages natively still send the theme CSS alone:

- `src/app/ui.browser/backend.spl`, the frame of the browser backend with its native engine;
- `src/os/compositor/simple_web_window_renderer.spl`, the window pages and the document of the hosted renderer worker.

In those windows disabled buttons and checkboxes are missing, and an icon-only side rail shows neither icons nor names.
Electron and web pages are not affected.

## Why it is separate

The specification for the two paths imports the browser backend and the window compositor. The test program has 534
modules and was stopped at a memory limit of 8 GB before any code was generated, so there is no result, neither passed
nor failed. It needs a build with more memory.

## To close

1. Call `native_web_fallback_request` in both paths. Leave out the Chromium engine of the browser backend and the
   documents that a web server or a capture tool also reads: a browser engine draws opacity and SVG correctly.
2. Run `test/01_unit/app/ui/native_web_fallback_paths_spec.spl` (four examples, comes with that change), red and green.
3. `src/os` is frozen: that part needs its own commit with the trailer and a forward port.

If the renderer is repaired first, close this record and remove the fallback CSS.
