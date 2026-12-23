# Opening the web showcase page takes minutes on the interpreter

- **Status:** open (P2)
- **Found:** 2026-12-23, while verifying `web_style_producer_4s_per_node_interpreted_lane_2026-07-29`
- **Component:** `src/lib/gc_async_mut/web/browser_session.spl`, `open_html`

## Symptom

```sh
SIMPLE_LIB=src SHOWCASE_RESOLUTION=480x360 SIMPLE_GUI_BACKEND=software SIMPLE_TIMEOUT_SECONDS=1200 \
  simple run examples/06_io/ui/web_render_file_gui.spl
```

The program prints no result. A copy with a print before each step shows that it builds the page in 0.3 s and then
stays in `HostedWebContentSession.create_document`, which calls `open_html` and builds the session objects. It had not returned when the run was stopped after 20 minutes, program start included. The log contains
`[engine-demotion] reason=jit-unsafe-graphics`, so the program runs on the interpreter.

Without `SIMPLE_TIMEOUT_SECONDS` the seed stops an example after 10 s.

## What is known

Default run mode (no demotion), a program that only calls `BrowserSession.new()` and `open_html`:

| Page | Bytes | Time |
|---|---|---|
| 50 paragraphs | 1262 | 0.004 s |
| 200 paragraphs | 4962 | 0.016 s |
| 800 paragraphs | 19962 | 0.069 s |
| `browser_common_elements_showcase.html` | 8783 | 0.8 to 1.1 s |
| the same after `web_renderable_feature_inventory_apply_to_showcase` | 139629 | 14.7 s |

Plain paragraphs are cheap. The showcase page has one script and about 3100 tags. Which of them costs the time was not
examined. The rendering of the same page is not the problem: 2 s in the default mode, 189 s interpreted.

The host was loaded, so read the times as sizes, not as measurements. Seed sha256 `a45dd55e21fa14cb8ccfa2f864af1fc2fc00fe47f418e719e61833af40aeca03`, built from `92c632e24ed`; sources `97e8af07649`.

## Also seen

The example imports `winit_wait_input_into` from `std.io.window_winit`. That module does not export it; it is defined in
`src/lib/nogc_sync_mut/io/window_winit.spl:544`. The seed prints a `use-warning`. Not tested what this does in a window.
