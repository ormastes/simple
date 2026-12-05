# Metal GUI + Web Showcase App Specification

> Covers `examples/06_io/ui/metal_gui_web_showcase.spl`, multi-script Web DOM + Metal Engine2D rasterization (`web_multi_script_run_and_render_html`, `simple_web_layout_render_html_readback_engine2d_result`), Simple GUI / IDE Kitchen-Sink rendering (`Engine2D.create_with_backend_fast`, `demo_kitchen_sink.ui.sdn`, `EditSession`), and honest backend provenance reporting (`metal`, `pure_simple`, `software`, `directx`, `auto`).

<!-- sdn-diagram:id=metal_showcase_app_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=metal_showcase_app_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

metal_gui_web_showcase -> web_multi_script_engine
metal_gui_web_showcase -> simple_web_layout_engine2d_fast
metal_gui_web_showcase -> engine2d_metal
metal_gui_web_showcase -> gui_renderer
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=metal_showcase_app_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

## CLI & Modes Contract

- `--mode=web|gui|combined` (default `combined`):
  - `web`: Executes `<script>` (JavaScript VM) and `<script type="text/simple">` (SimpleScript) against `BeDomNode`, then rasterizes via `simple_web_layout_render_html_readback_engine2d_result`.
  - `gui`: Renders the Simple GUI / IDE Kitchen-Sink panel (`demo_kitchen_sink.ui.sdn` + `EditSession`) via `Engine2D.create_with_backend_fast`.
  - `combined`: Presents both panes side-by-side with mode switcher tabs in an interactive `GuiRenderer` OS window, or writes both `_web.png` and `_gui.png` in `--headless-capture`.
- `--backend=metal|pure_simple|software|directx|auto` (default `metal` on macOS):
  - Reports honest provenance: `requested_backend`, `resolved_backend`, `readback_source`, `device_identity`, `render_ms`, `checksum`, and `fallback_reason`.
- `--headless-capture=<dir-or-prefix>`:
  - Writes deterministic `<prefix>_web.png` and `<prefix>_gui.png` artifacts and exits cleanly after verification.

<details>
<summary>Full Scenario Manual</summary>

# Metal GUI + Web Showcase App Specification

## Scenarios

### Metal GUI + Web Showcase App System Spec

#### 1. executes JS and SimpleScript DOM mutations and rasterizes Web mode with honest backend provenance

1. Build HTML containing `<style>`, `<script>` (JS DOM mutation), and `<script type="text/simple">` (`set_text #ss-pill`, `set_text #fw-body`).
2. Verify `be_dom_find_by_id(parsed_dom, "ss-pill")` returns `"span"` and `be_dom_query_selector(parsed_dom, "#fw-body")` returns `"div"`, then call `web_multi_script_run_and_render_html` and `simple_web_layout_render_html_readback_engine2d_result` using the backend resolved by `simple_web_engine2d_resolved_backend_name_with_reason(640, 420, "metal")`.
   - Expected: `ms.ok == true`, `ms.js_scripts_run == 1`, `ms.simple_scripts_run == 1`, `<style>html,body{margin:0;` remains intact, and `ms.render_html` updates `#js-pill`, `#ss-pill`, and `#fw-body` cleanly.
   - Expected: pixel count is `268800`, non-background pixel count and checksum are greater than `0`.
   - Expected: on macOS with Metal initialized, `resolved_backend == "metal"`, `readback.source == "device_readback"`, and `readback.device_identity > 0`.

#### 2. renders GUI Kitchen-Sink and IDE panels via Engine2D and BrowserBackend with valid pixel readback

1. Parse `examples/06_io/ui/demo_kitchen_sink.ui.sdn` via `parse_ui_to_tree` and open `examples/06_io/ui/metal_gui_web_showcase.spl` in `EditSession`.
2. Paint Kitchen-Sink + IDE layout primitives using `Engine2D.create_with_backend_fast(640, 420, resolved)` and read back via `read_pixels_with_source()`.
   - Expected: `rb.pixels.len() == 268800`, non-background pixels `> 0`, and on macOS Metal `actual_name == "metal"`, `rb.source == "device_readback"`, `rb.device_identity > 0`.
3. Render `demo_kitchen_sink.ui.sdn` through `BrowserBackend.create(640, 420, "software", "pure_simple")`.
   - Expected: `last_artifact_pixels == 268800` and `content_height > 0`.

#### 3. reports honest backend provenance across metal, pure_simple, software, directx, and auto without silent spoofing

1. Probe `Engine2D.probe_backend(320, 240, "software")` and `simple_web_engine2d_resolved_backend_name_with_reason` for `"software"`, `"directx"`, and `"auto"`.
   - Expected: `"software"` initializes with `is_hardware() == false` and empty fallback reason.
   - Expected: `"directx"` on macOS falls back to `"software"` with a non-empty fallback diagnostic reason instead of claiming hardware DirectX.

#### 4. exposes unified CLI modes, headless capture, and provenance telemetry in examples/06_io/ui/metal_gui_web_showcase.spl

1. Read `examples/06_io/ui/metal_gui_web_showcase.spl`.
   - Expected: defines `--mode`, `--backend`, `--headless-capture`, `requested_backend`, `resolved_backend`, `readback_source`, `device_identity`, `render_ms`, `checksum`, `GuiRenderer.create`, `_web.png`, and `_gui.png`.

</details>
