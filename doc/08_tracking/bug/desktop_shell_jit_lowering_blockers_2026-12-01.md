# Bug: the desktop-shell unit does not compile on the seed JIT (2026-12-01)

Status: OPEN. Blocks bounding the desktop shell's per-frame memory under the
JIT (`gui_content_software_window_rss_growth_26mb_per_frame_2026-11-30.md`).
Spec: `test/01_unit/os/compositor/desktop_shell_jit_entry_spec.spl`
(`@tag:in-development`).

## First error

```
[jit-fallback] HIR lowering error: Unsupported feature: cannot infer field type
while lowering cap_read_pixel: struct 'ANY' field 'width'
```

`src/os/compositor/glass_dispatch.spl` declares `cap_read_pixel`,
`cap_blend_rect`, `cap_gradient_v` and `cap_blur_region` with an UNTYPED
`backend` and reads `backend.width` / `backend.height` as fields (so do
`draw_text_at`, `draw_text_scaled` and `draw_text_shadow` in `text_render.spl`).
Every caller passes a `CompositorBackend`; its implementors keep `width` at
different slots and behind a vtable header, so no static slot is right. The
seed is correct to refuse it (and with ONE implementor loaded it used to read
the wrong slot: `seed_jit_blind_field_load_ignores_vtable_header_2026-12-01.md`).

Typing `backend: CompositorBackend` and calling `width()` / `height()` compiles,
but the bodies also call `get_pixel_buffer()` and `set_pixel_buffer_override()`,
which are NOT trait methods (3 of the 16 implementors define them, in the class
body). Under the JIT that fails at run time:
`Function 'CompositorBackend.get_pixel_buffer' not found`. A design is needed:
a pixel-buffer capability trait (`as_pixel_buffer() -> T?`, like
`as_glass_capable()`), implemented in `impl` blocks. Note: a trait method
implemented only in a CLASS BODY (not the `impl` block) core-dumps the JIT
when dispatched through the trait (probe: trait `Back` with `get_px` defined in
`class A:` and called as `b.get_px()` on `b: Back`); moving it into the `impl`
block works.

## Everything else that fails (diagnostic build, each error logged, unit continued)

- `cannot infer field type` (receiver typed `ANY`), 19 sites:
  `src/os/apps/clock/clock_a2ui.spl` `clock_mount_world_a2ui_surface` (`elapsed_ms`);
  `src/os/apps/clock/ecs/systems.spl` `sys_tick_stopwatch` (`elapsed_ms`, `running`),
  `sys_tick_timer` (`running`);
  `src/os/services/wm/wm_service_core.spl` `WmService.commit_focus`,
  `WmService.window_accepts_input` (`value`);
  `src/os/services/wm/wm_service_protocol.spl` `WmService.parse_move` (`w`, `h`),
  `WmService.parse_resize` (`x`, `y`);
  `src/os/services/wm/wm_damage_owner.spl` `WmService.window_damage_rect` (`x`, `y`, `w`, `h`);
  `src/os/services/wm/wm_world.spl` `WmWorld.find_entity_for_window`,
  `WmWorld.window_ids_for_process` (`value`).
- `NvmeDriver.create_io_submission_queue`, `NvmeDriver.init_from_grant`:
  `Cannot infer field type: struct 'NvmeQueueResources' field 'sq_dma_handle'`
  (the receiver is an `NvmeQueuePair`, which has the field).
- `load_repositories`: `no method split on Result<..>`.
- With all of those skipped, the compiled unit overflows the stack.

Measured on a diagnostic build of the seed (branch
`work/seed-jit-gui-callers-20261201` plus logging that is not committed).
