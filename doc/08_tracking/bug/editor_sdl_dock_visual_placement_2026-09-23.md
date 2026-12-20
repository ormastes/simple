# Editor SDL dock tabs and panels have no spatial renderer

Status: VERIFICATION_PENDING (P2). The SDL spatial renderer and `src/lib/editor/view/dock_zone.spl` visibility exports are implemented and passing offline/offscreen specs. Native SDL display window verification (TODO 1324) remains outstanding.

Before the spatial renderer, `gui_shell.spl` and `gui_shell_render.spl` rendered dock tabs and panel bodies as HTML with pixel-sized zone wrappers. `src/lib/editor/70.backend/gui_sdl_bridge.spl` passed each `GuiFrame` HTML field as plain text rows to `gui_sdl_render_text_block` at fixed positions. It did not interpret the HTML/CSS positions, draw tab rectangles, or place moved panel bodies at their dock coordinates. SDL already emitted mouse down/move/up coordinates, so the model could change while the visible SDL frame stayed at its fixed text positions.

The original proposal was to define a shared pixel rectangle for each visible dock zone and tab; draw the selected panel body and tab labels through SDL Draw IR at those rectangles; use the same rectangles for pointer hit and drop targets; verify left, right, and bottom movement at default and resized dimensions. The HTML frame spec alone does not prove native SDL visual behavior.

## 2026-12-13 spatial implementation

Both SDL launch paths now forward the active dock bodies and tab models to
the Draw IR producer. Dock tabs and drag hit/drop targets share clipped pixel
geometry. Dock bodies are drawn separately from the editor body.

Stage 2 passed the geometry and panel movement cases at the default and
resized sizes. The isolated production Draw IR command producer also passed
right-to-bottom placement and clipping checks using its unshaped-text
adapter. The full application drag spec reached its 520-second HIR limit
before running the case. The offscreen pixel regression and the full drag
case are included in PR #16512. A host SDL run still needs an SDL shared
library and confirmation of the rendered window after movement and resize.

## 2026-12-16 Wave C visibility fix and seed verification

- Fixed missing `pub` visibility on `src/lib/editor/view/dock_zone.spl` (`dock_zone_new`, `DOCK_EDITOR_CHROME_HEIGHT`, `DOCK_TAB_HEIGHT`, `DOCK_TAB_WIDTH`, and `dock_pixel_*` helpers) imported by `src/app/editor/gui_shell.spl` and `src/lib/editor/70.backend/gui_sdl_bridge.spl`.
- Verified on deployed seed `380c1296513a66266a61d2ea6f57e28aea4a4a12` (`--mode=interpreter`):
  - `test/03_system/gui/editor_sdl_dock_placement_spec.spl`: `1/1` PASS (`RC=0`)
  - `test/01_unit/lib/editor/gui_sdl_dock_raster_spec.spl`: `1/1` PASS (`RC=0`)
  - `test/01_unit/lib/editor/dock_pixel_layout_spec.spl`: `3/3` PASS (`RC=0`)
  - `test/03_system/gui/editor_dock_zone_spec.spl`: `16/16` PASS (`RC=0`)
  - `test/01_unit/app/editor/phase2_field_shape_spec.spl`: `2/2` PASS (`RC=0`)
- Live SDL window verification (TODO 1324) remains pending on a display-enabled host (`XDG_SESSION_TYPE=tty` here).
