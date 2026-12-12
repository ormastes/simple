# Editor SDL dock tabs and panels have no spatial renderer

Status: OPEN. The SDL spatial renderer is implemented. Native window verification remains outstanding.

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
