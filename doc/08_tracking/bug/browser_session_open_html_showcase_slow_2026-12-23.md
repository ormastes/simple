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

Plain paragraphs are cheap. The showcase page has one script and about 3100 tags. The cause was
not examined. The rendering of the same page is not the problem: 2 s in the default mode, 189 s interpreted.

The host was loaded, so read the times as sizes, not as measurements. Seed sha256 `a45dd55e21fa14cb8ccfa2f864af1fc2fc00fe47f418e719e61833af40aeca03`, built from `92c632e24ed`; sources `97e8af07649`.

## Also seen

The example imports `winit_wait_input_into` from `std.io.window_winit`. That module does not export it; it is defined in
`src/lib/nogc_sync_mut/io/window_winit.spl:544`. The seed prints a `use-warning`. Not tested what this does in a window.

## Profiling & partial fix (2026-12-23, lane-a33)

Interpreter breakdown of `BrowserSession.open_html` on the 8,783-byte `browser_common_elements_showcase.html` (120 elements, tip seed `471f3e48...`):

- `resource_plan`: 32–46 ms
- `strip+parse`: 169–511 ms
- `runtime_create`: 2,540–3,803 ms
- `_bind_dom_node`: 824–2,756 ms (top-down `be_dom_get_text_content` + `be_dom_serialize_children` is 300 ms vs 11 ms bottom-up on the 139 KB DOM in JIT)
- `BROWSER_DOM_BOOTSTRAP_STATIC_JS` eval: 12,687 ms
- `__simple_link_tree()` eval: 9,578 ms
- `page_canvas_metrics_js()` gen + eval: 8,054–8,700 ms + 491–1,043 ms
- `advance_stylesheet_loading` (incl. script eval): 10,125–14,153 ms
- Total: 43,487–48,870 ms before -> **29,682 ms** after

Partial fixes landed (bug remains `open`):

1. `src/lib/gc_async_mut/gpu/browser_engine/script/page_canvas_replay.spl`: `page_canvas_metrics_js()` reads each unique resolved font once and maps ASCII `32..126` in a single `sfnt_glyf_cmap_ids_into` call (7,704 ms -> 209 ms, 37x faster, byte-for-byte identical).
2. `src/lib/gc_async_mut/web/browser_session.spl`: hoisted `getElementsByTagName`/`getElementsByClassName` out of `__simple_dom_install` and skipped redundant `__simple_sync_kids` during `__simple_link_tree`.
3. `src/lib/gc_async_mut/web/browser_session_url.spl`: `find_text` uses `substring().index_of()` instead of byte-by-byte `.slice(idx, idx + 1)` (140 KB tag scan: 33 ms -> 0 ms in JIT).

Remaining work for 139 KB showcase on the interpreter: `static_js` bootstrap cost, `__simple_link_tree` per-element JS work across 1,579 elements, script `querySelectorAll`, and bottom-up `textContent`/`innerHTML` in `_bind_dom_node`. Also observed `BrowserSession._drain_runtime_async_requests` failing JIT lowering (`struct 'ANY' field 'id'`) on the tip seed.
