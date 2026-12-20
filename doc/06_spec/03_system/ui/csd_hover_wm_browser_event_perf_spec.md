# CSD, Studio Hover, Host/QEMU WM Event & Browser Perf System Specification

- **System Spec:** [csd_hover_wm_browser_event_perf_spec.spl](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/test/03_system/ui/csd_hover_wm_browser_event_perf_spec.spl)
- **Design Doc:** [custom_titlebar_csd_v1.md](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/doc/05_design/custom_titlebar_csd_v1.md)
- **Visual Rubric:** [gui_guide.md](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/doc/07_guide/ui/gui_guide.md), [icon_guide.md](file:///C:/dev/wt/carbon-gui-lanes-20261217/simple/doc/07_guide/ui/icon_guide.md)

## Scenario Manual

### 1. Single CSD Titlebar (Windows, macOS, Linux, \*BSD)
Verifies that `spl_winit` + `build_spl_winit.shs` + `GuiRenderer` deliver a single Studio titlebar (`SIMPLE_GUI_CSD=1` default) across every desktop platform with zero native OS double-titlebars and zero macOS traffic lights:
- `build_spl_winit.shs` maps `macos -> .dylib`, `linux|freebsd|openbsd|netbsd|dragonfly -> .so`, and `Windows -> .dll`.
- macOS uses `FullSizeContentView` + transparent hidden titlebar (`with_titlebar_buttons_hidden(true)` + `apply_macos_csd` hiding `NSWindowCloseButton`, `NSWindowMiniaturizeButton`, `NSWindowZoomButton`).
- Windows enables undecorated DWM shadows (`.with_undecorated_shadow(true)`) while Linux & \*BSD unify X11/Wayland `with_any_thread(true)`.
- `GuiRenderer` exposes `set_decorations`, `drag_window`, `drag_resize_window`, `set_minimized`, `set_maximized`, `is_maximized`, `scale_pointer_to_surface`, `hit_test_resize_edge`, and `stage_blit_rect`.

### 2. Zero Duplicated Web Renderer (`DrawIR -> Engine2D`)
Verifies removal of `simple_web_corpus_fixture_renderer.spl` and canonical delegation across `simple_web_layout_engine2d_cpu.spl` (`SimpleWebCpuDrawIrRetainedSurface`), `compositor/simple_web_window_renderer.spl` (`compositor_render_html_artifact` / `compositor_render_request_artifact` / `WebRenderPixelArtifactCache`), `browser_session_loading.spl` (`Ok(bytes)`), and sibling `simple-browser` `render_adapter` / `render_lane` (zero private software bypasses).

### 3. Browser Cranelift JIT Safety, Engine2D SIMD Perf, Text Fields & Control Chars
Verifies:
- `style/animation.spl` aliases `Color as CssRgbaColor` in `CSSValue.Color(color: CssRgbaColor)` for Cranelift JIT safety.
- `SoftwareBackend.fill_span` in `backend_software.spl` eliminates per-scanline `span_batch_new(1)` scratch allocations via `_fill_memo_span` + `kernel_table_lookup` + `sw_buf_write_span`.
- `studio_font_kit.spl`, `engine2d/engine.spl`, and `studio_text_field.spl` accelerate text-field editing (`studio_draw_text_field_fast`) and skip `< 32` control glyphs so `.notdef` tofu boxes never render on newlines/tabs.
- When sibling `simple-browser` is present, verifies `interactive_shell.spl` coalesces pointer/resize/text/hover events (`hover_dirty`) and `navigation_controller.spl` preserves live Google CSS (`262144` bytes), inline SVGs (`65536`), buttons, and UTF-8 Hangul byte offsets.
- Verifies unmatched CSS var pruning (`_prune_style_block_unmatched_vars`), NBSP normalization (`_normalize_nbsp_for_shaping`), alpha-blended DrawIR images (`alpha_blend_req`), UI-access DOM target resolution (`_browser_ui_access_resolve_target`), and high-contrast `anim01` defaults (`_normalize_anim01_contrast`).

### 4. 100-Site Chrome Parity Report Contract
Validates presence and completeness (`>= 100` tested sites) of `doc/09_report/chrome_100_sites_web_rendering_parity_2026-12-17.md`.

### 5. Studio Hover Beauty & Host WM Event Completeness
Verifies zero cyan wireframe hover outlines in `src/app/liquid_showcase/main.spl` and `studio_chrome_primitives.spl` (clean translucent hover fills + `1px` specular catchlights + coral-crimson close capsule), plus full Host WM support in `wm_desktop_live.spl` across 10 Dock apps (`ide`, `browser`, `terminal`, `files`, `system_monitor`, `settings`, `calculator`, `calendar`, `liquid_showcase`, `notes`), `─ □ ×` maximize/restore/minimize/close, 8-edge resize, client controls, `< 4 ms` `stage_blit_rect` dirty-rect drag compositing, `studio_app_icon_sprite_pixels` sprite generation, and `wm_resolve_font_metrics` fallback.

### 6. SimpleOS QEMU WM Source, QMP Event Routing & Dirty-Rect Execution
Verifies SimpleOS WM fixes and runtime behavior:
- Removes undeclared `remote_bootstrap_poll_ticks` in `shell_runtime_methods.spl`, routes keyboard/control keys to zero-port built-in tools via `handle_focused_tool_key`, and propagates `maximized: surface.maximized` to `SharedWmScene`.
- Expands Dock/primitive launch support (`Simple Browser`, `Hello World`, `Calculator`, `Terminal`, `Editor`, etc.) and client-area toolbar hit actions in `shell_input_methods.spl`.
- Exercises live `DesktopShell` + `Compositor` + `Engine2dWmFrameExecutor` (`DAMAGE_PLAN_LOCAL`) for keyboard input (`Terminal` + `Calculator` `7+5=12`), maximize/restore snapshot propagation, window drag, frame present, and close, alongside SimpleOS baremetal Cycle 4 zero-allocation damage replay (`_replay_baremetal_damaged_composition`), CSS var resolution (`_CssVarTable`), HiDPI chrome hit-testing (`_compositor_chrome_button_at_dpi`), and coalesced PS/2 drag commit (`window_drag_move`, `window_drag_end`) verified under QEMU.
