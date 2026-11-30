# GUI content on the compositor-selected Engine2D backend (GPU offload W3 slice 2)

> Executable system specification for hosted GUI-session content rendering through `HostCompositor` and `gui_session_content_frame_selected`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# GUI content on the compositor-selected Engine2D backend (GPU offload W3 slice 2)

## At a Glance

| Field | Value |
|-------|-------|
| Category | System / GUI |
| Status | Active |
| Source | `test/03_system/gui/gui_content_consumer_backend_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose, Audience, and Scope

- **Purpose:** Verify that `HostCompositor` passes its selected Engine2D backend (`Engine2dCompositorBackend.selected_backend()`, fed by `SIMPLE_GUI_BACKEND`, defaulting to `"software"`) through `_taskbar_render_input` into `gui_session_content_frame_selected`, records per-window provenance in `gui_content_receipts`, and never fails silently when a requested GPU backend cannot render.
- **Audience:** Compositor, Engine2D GPU offload, and release-verification engineers.
- **Scope:** Covers hosted compositor GUI content windows (`attach_window_gui_tree`), Vulkan device-readback parity against the software oracle, explicit CPU fallback receipts on unavailable backends, and default `"software"` / `"auto"` CPU routing.
- **Assumptions and preconditions:** Requires a viable Vulkan ICD/device to exercise Scenario 1 (`Engine2D.probe_backend_viable("vulkan")` initialized); on GPU-less hosts Scenario 1 reports `not exercised` rather than silently claiming Vulkan coverage.
- **Primary workflow:** Create a headless `HostCompositor` window with an attached `UITree`, render with `render_frame_engine2d(executor)` or `render_frame()`, and inspect `comp.gui_content_receipts` plus pixel parity against `software_oracle()`.
- **Unsupported and limitations:** Does not retain a persistent `GuiRetainedRenderSession` across frames (each frame still creates and shuts down an Engine2D session), and SimpleOS in-guest `compositor.spl` / `shell_runtime_methods.spl` remain on `gui_session_content_frame` (`cpu`).
- **Verification and troubleshooting:** Inspect `comp.gui_content_receipts[i]` (`selected_backend`, `resolved_backend`, `readback_source`, `backend_handle`, `device_identity`, `gpu_fallback_reason`) and `[hosted-wm] gui-content-gpu-fallback` log lines (also latched in `comp.gui_content_fallback_logged`).

## Scenarios

### GUI content follows the compositor-selected Engine2D backend

Verifies Vulkan device readback parity, explicit CPU fallback receipts, and software/auto CPU defaults.

#### renders a GUI window on the selected vulkan backend with device provenance

- Warm up: one throwaway vulkan frame (first frame of a process may be a cold-start cpu_mirror)
- Render through the hosted compositor with a Vulkan-selected Engine2D executor
- Hold the consumer frame to the software oracle pixel for pixel

<details>
<summary>Executable SSpec</summary>

Runnable source: 43 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-2D-OFFLOAD-002
val vk_live = backend_probe_initialized(Engine2D.probe_backend_viable("vulkan"))
if not vk_live:
    print "[lane] gui-consumer vulkan: not exercised (probe not initialized)"
else:
    val _theme = install_default_host_wm_theme()
    step("Warm up: one throwaway vulkan frame (first frame of a process may be a cold-start cpu_mirror)")
    var warm = UISession.new(gui_tree())
    val _warm = gui_session_content_frame_on_backend(
        warm, "warm", "", 0, 0, CONTENT_W, CONTENT_H, 1, 1, [], "vulkan")
    step("Render through the hosted compositor with a Vulkan-selected Engine2D executor")
    var comp = gui_compositor()
    val executor = Engine2dCompositorBackend.create_named(DESK_W, DESK_H, "vulkan")
    expect(executor.selected_backend()).to_equal("vulkan")
    val t0 = sosix_time_now_monotonic_ms()
    expect(comp.render_frame_engine2d(executor)).to_equal(true)
    val frame_ms = sosix_time_now_monotonic_ms() - t0
    expect(comp.gui_content_receipts.len()).to_equal(1)
    val got = comp.gui_content_receipts[0]
    expect(got.selected_backend).to_equal("vulkan")
    expect(got.resolved_backend).to_equal("vulkan")
    expect(got.gpu_fallback_reason).to_equal("")
    expect(got.readback_source).to_equal("device_readback")
    expect(got.backend_handle).to_be_greater_than(0)
    expect(got.device_identity).to_be_greater_than(0)
    expect(got.pixel_count).to_equal((CONTENT_W * CONTENT_H).to_i64())
    step("Hold the consumer frame to the software oracle pixel for pixel")
    val t1 = sosix_time_now_monotonic_ms()
    val oracle = software_oracle()
    val sw_window_ms = sosix_time_now_monotonic_ms() - t1
    var vk_session = UISession.new(gui_tree())
    vk_session.dispatch(UIEvent.Resize(CONTENT_W, CONTENT_H))
    val t2 = sosix_time_now_monotonic_ms()
    val vk_window = gui_session_content_frame_on_backend(
        vk_session, "1", "", 0, 0, CONTENT_W, CONTENT_H, 1, 1, [], "vulkan")
    val vk_window_ms = sosix_time_now_monotonic_ms() - t2
    expect(vk_window.fallback_reason).to_equal("")
    expect(got.frame_checksum).to_equal(oracle.frame.checksum)
    val mismatches = count_pixel_mismatches(vk_window.frame.pixels, oracle.frame.pixels)
    print "[lane] gui-consumer vulkan: exercised source={got.readback_source} handle={got.backend_handle} identity={got.device_identity} mismatches={mismatches} compositor_frame={frame_ms}ms window_software={sw_window_ms}ms window_vulkan={vk_window_ms}ms"
    expect(mismatches).to_equal(0)
    executor.shutdown()
    reset_wm_chrome_theme()
```

</details>

#### falls back to CPU explicitly, with the reason, when the selected backend is unavailable

- A compositor whose executor selected a backend this host cannot create
- The window keeps full CPU pixels and the receipt names the GPU failure
- Re-submitting the SAME UISession on CPU after an unavailable GPU request stays oracle-exact

<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-2D-OFFLOAD-002
val _theme = install_default_host_wm_theme()
step("A compositor whose executor selected a backend this host cannot create")
var comp = gui_compositor()
var engine = Engine2D.create_with_backend(DESK_W, DESK_H, "cpu")
engine.selected_backend_name = "no-such-gpu"
val executor = Engine2dCompositorBackend.create(engine)
expect(comp.render_frame_engine2d(executor)).to_equal(true)
expect(comp.gui_content_receipts.len()).to_equal(1)
val got = comp.gui_content_receipts[0]
step("The window keeps full CPU pixels and the receipt names the GPU failure")
expect(got.selected_backend).to_equal("no-such-gpu")
expect(got.resolved_backend).to_equal("cpu")
expect(got.fallback_reason).to_equal("")
expect(got.gpu_fallback_reason).to_contain("no-such-gpu")
expect(got.gpu_fallback_reason).to_contain("unavailable")
expect(comp.gui_content_fallback_logged).to_equal(got.gpu_fallback_reason)
expect(got.pixel_count).to_equal((CONTENT_W * CONTENT_H).to_i64())
val oracle = software_oracle()
expect(got.frame_checksum).to_equal(oracle.frame.checksum)
expect(non_black_count(comp.pure_simple_pixel_buffer())).to_be_greater_than(100)
executor.shutdown()
step("Re-submitting the SAME UISession on CPU after an unavailable GPU request stays oracle-exact")
var reused = UISession.new(gui_tree())
reused.dispatch(UIEvent.Resize(CONTENT_W, CONTENT_H))
val _first = gui_session_content_frame_on_backend(
    reused, "1", "", 0, 0, CONTENT_W, CONTENT_H, 1, 1, [], "software")
val again = gui_session_content_frame_selected(
    reused, "1", "", 0, 0, CONTENT_W, CONTENT_H, 1, 1, [], "no-such-gpu")
expect(again.gpu_fallback_reason).to_contain("no-such-gpu")
expect(count_pixel_mismatches(again.frame.pixels, oracle.frame.pixels)).to_equal(0)
reset_wm_chrome_theme()
```

</details>

#### keeps GUI content on CPU when no GPU backend is selected (default)

- Default executor (SIMPLE_GUI_BACKEND unset resolves to software)
- Direct compatibility path (no Engine2D owner, historical `auto`) stays on CPU

<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-2D-OFFLOAD-002
val _theme = install_default_host_wm_theme()
step("Default executor (SIMPLE_GUI_BACKEND unset resolves to software)")
var comp = gui_compositor()
val executor = Engine2dCompositorBackend.create_named(DESK_W, DESK_H, "software")
expect(comp.render_frame_engine2d(executor)).to_equal(true)
expect(comp.gui_content_receipts.len()).to_equal(1)
val sw = comp.gui_content_receipts[0]
expect(sw.selected_backend).to_equal("software")
expect(sw.resolved_backend).to_equal("cpu")
expect(sw.gpu_fallback_reason).to_equal("")
expect(sw.fallback_reason).to_equal("")
expect(sw.pixel_count).to_equal((CONTENT_W * CONTENT_H).to_i64())
executor.shutdown()
step("Direct compatibility path (no Engine2D owner, historical `auto`) stays on CPU")
var direct = gui_compositor()
direct.render_frame()
expect(direct.gui_content_receipts.len()).to_equal(1)
val d = direct.gui_content_receipts[0]
expect(d.selected_backend).to_equal("auto")
expect(d.resolved_backend).to_equal("cpu")
expect(d.gpu_fallback_reason).to_equal("")
expect(direct.gui_content_fallback_logged).to_equal("")
expect(d.pixel_count).to_equal((CONTENT_W * CONTENT_H).to_i64())
reset_wm_chrome_theme()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-2D-OFFLOAD-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `cc7cb4335ec5cd270d5674c0a4bf83367375b6d78c6bfa4b2ecf715f3d635f22`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `cc7cb4335ec5cd270d5674c0a4bf83367375b6d78c6bfa4b2ecf715f3d635f22`.
<!-- sspec-maintain:provenance:end -->
