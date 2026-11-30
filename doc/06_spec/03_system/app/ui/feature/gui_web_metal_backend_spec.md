# GUI and Web Metal Backend System Specification

- **Source spec:** [gui_web_metal_backend_spec.spl](../../../../test/03_system/app/ui/feature/gui_web_metal_backend_spec.spl)
- **Requirements:** `REQ-METAL-001`, `REQ-METAL-002`, `REQ-METAL-003`, `REQ-METAL-004`, `REQ-METAL-005`
- **Scope:** Apple Silicon (`aarch64-apple-darwin`) Metal SFFI runtime (`libspl_metal.dylib`), Engine2D 2D & Liquid Glass Metal backend, `MetalDrawIrRenderTarget`, Simple Web HTML -> Draw IR -> Metal pipeline, `ide_render_gui_frame`, and `GuiRenderer`.

## Implemented Components

- [spl_metal.m](../../../../src/runtime/spl_metal/spl_metal.m) & [build_spl_metal.shs](../../../../scripts/build/build_spl_metal.shs): On-demand macOS Metal SFFI provider dylib (`libspl_metal.dylib`) exporting the `runtime_dynload.c` Metal ABI and WFFI-safe device/buffer/pipeline/command-queue entrypoints.
- [metal_sffi.spl](../../../../src/lib/nogc_sync_mut/io/metal_sffi.spl) & [metal_ptr.spl](../../../../src/lib/nogc_sync_mut/io/metal_ptr.spl): Dynamic WFFI dispatch (`spl_dlopen` + `_metal_slot_fp`) and pointer-preserving handle marshaling.
- [backend_metal.spl](../../../../src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl), [backend_metal_msl.spl](../../../../src/lib/gc_async_mut/gpu/engine2d/backend_metal_msl.spl), [backend_metal_runtime_ops.spl](../../../../src/lib/gc_async_mut/gpu/engine2d/backend_metal_runtime_ops.spl), & [draw_ir_target_metal.spl](../../../../src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_metal.spl): Compute grid-count calculation (`(w + bx - 1) / bx`) with non-positive dimension guards, thick-line MSL parity, Liquid Glass compute dispatch (`metal-device-glass-v1`), and concrete `metal_draw_ir_target_create(width, height)`.
- [gui_renderer.spl](../../../../src/lib/nogc_sync_mut/ui/gui_renderer.spl) & [ide_gui_frame.spl](../../../../src/app/editor/ide_gui_frame.spl): `"metal"`/`"auto"` Metal availability verification (presenting ARGB frames through the `winit`/`softbuffer` window host with unsigned `present_argb_u32` packing), and standalone `ide_render_gui_frame` entrypoint.
- [html_tree_builder.spl](../../../../src/lib/gc_async_mut/gpu/browser_engine/html_tree_builder.spl), [layout_table.spl](../../../../src/lib/gc_async_mut/gpu/browser_engine/layout_table.spl), [browser_script_parse.spl](../../../../src/lib/gc_async_mut/gpu/browser_engine/browser_script_parse.spl), [dom.spl](../../../../src/lib/gc_async_mut/gpu/browser_engine/dom.spl), [font_renderer.spl](../../../../src/lib/nogc_sync_mut/text_layout/font_renderer.spl), & [sfnt_glyf.spl](../../../../src/lib/common/encoding/sfnt_glyf.spl): Native AOT correctness fixes for Web -> Engine2D -> Metal execution (array `pop()` value extraction, table index guards, lazy global table initialization, and explicit `i64` array-element arithmetic boxing).

## Scenarios Covered

1. **Metal WFFI Hardware Probe** (`metal_init`, `metal_available`, `metal_device_count`, `metal_create_device`, `metal_sffi_device_registry_identity`, `metal_sffi_device_supports_metal3`): Verifies Apple M4 device enumeration, registry identity, Metal 3 capability, and clean device teardown.
2. **Engine2D 2D Parity & Liquid Glass** (`Engine2D.create_with_backend_fast`, `draw_ir_apply_glass_material`): Verifies CPU vs. Metal 2D scene renders with `source == "device_readback"` and `0` pixel mismatches before glass, and confirms Metal applies `metal-device-glass-v1` while CPU reports `"device-glass-dispatch-not-supported"`.
3. **Metal DrawIR Render Target** (`metal_draw_ir_render_target_probe`, `metal_draw_ir_target_create`): Exercises concrete `MetalDrawIrRenderTarget` rects, rounded rects, outlines, gradients, and device readback.
4. **Simple Web -> Draw IR -> Metal** (`simple_web_resolved_engine2d_backend_name_with_reason`, `simple_web_render_html_to_readback_with_engine2d_backend`, `BrowserRenderer.create_with_backend`, `browser_renderer_parse_html_with_scripts`): Verifies HTML layout, `<script>` extraction, `BrowserRenderer` Metal selection with empty fallback reason, and full `320x240` device readback.
5. **IDE GUI Frame & GuiRenderer Presentation** (`ide_render_gui_frame`, `GuiRenderer.create`): Verifies `640x420` IDE frame renders with `0` CPU/Metal mismatches (`source == "device_readback"`, `cpu_fallback_used == false`) and presents via Cocoa `GuiRenderer` when `SIMPLE_GUI=1` is set.

## Observed Apple M4 Live Verification

Executed natively on `Apple M4` (`mem=19069665280`, `dev_id=65537`, `reg_id=4294968225`, `metal3=1`) with `SIMPLE_GUI=1` and `SIMPLE_METAL_PROVIDER_PATH=build/sffi/libspl_metal.dylib`:

- `probe_metal_fast`: `PROBE_METAL_FAST failures=0` (`2_METAL_2D mismatches=0`, `2B_GLASS ok=1`, `3_DRAW_IR_TARGET ok=1`, `4_GUI_RENDERER created=1 label=metal present=1 close=1`).
- `live_metal_verify`: `LIVE_METAL_VERIFY failures=0` (`4_WEB_METAL resolved=metal source=device_readback dev_id=65537 non_bg=58140`, `5_BROWSER_RENDERER backend=metal fallback=`, `6_SCRIPT_PARSE_METAL blocks=1 has_js=1`, `7_IDE_GUI mismatches=0 cpu_us=4847516 mtl_us=285177`, `8_GUI_RENDERER_AUTO created=1 label=metal present=1 close=1`).
