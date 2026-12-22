# Layered raster editing gaps (WP-18) — 2026-12-09

Owners probed: `raster_document` (`src/lib/common/drawing/document.spl`) and
`raster_tools` (`src/lib/nogc_sync_mut/drawing/`), per
`config/api/capability_owners.sdn:36-37`.

## Fixed in this change

| ID | Defect | Fix | Reproducing spec | Generalization spec |
|---|---|---|---|---|
| F1 | `blend_normal` truncated every channel and alpha (`170,0,84,191` for the exact `170,0,85,192`) | single round-half-up via `source_over_f` / `round_channel` | `layered_raster_contract_spec.spl` "half-alpha over half-alpha rounds alpha to 192 not 191" | same file: "low-alpha source over translucent backdrop ...", "three layers with opacity flatten to 117,75,52,255" |
| F2 | `blend_multiply` truncated `cs*cb/255` (156 vs 157) and ignored backdrop alpha (`78` vs W3C `139` over a half-alpha backdrop) | W3C mixed source `(1-ab)*cs + ab*cs*cb`, rounded once | "multiply of 200 by 200 on an opaque backdrop rounds to 157" | "multiply over a half-alpha backdrop mixes by backdrop alpha" |

`src/lib/nogc_async_mut/drawing/compositor.spl` is a byte-identical copy of the
owner and received the same edit so the two do not diverge (see G7).

## Fixed 2026-12-23

| ID | Defect | Fix | Reproducing spec | Generalization spec |
|---|---|---|---|---|
| G1 | nothing composited the layers of a document | `flatten_document` in `src/lib/common/drawing/composite.spl`: opacity, visibility, mask, isolated groups | `raster_flatten_spec.spl` "shows half-transparent red over blue as purple" | same file: mask, group, hidden and refusal cases |
| G2 | 11 of 13 blend modes had no implementation | W3C 10.1 formulas in `blend_word`, rounded once; Erase removes backdrop alpha | `raster_flatten_spec.spl` "match the formulas on an opaque backdrop" | "mix by backdrop alpha on a translucent backdrop" |
| G3 | layer words documented as ARGB but written as RGBA | RGBA is the layer layout; `pixel.spl` converts at the codec boundary | `raster_pixel_convert_spec.spl` "moves alpha to the top byte and back" | "round-trips the extreme words", "clamps channels ..." |
| G4 | strokes set flags and painted nothing; undo kept labels only | `raster_edit.spl` prepares a reversible patch; `DrawingToolApp` applies, undoes and redoes it | `tool_app_stroke_spec.spl` "paints opaque red at the dot center ..." | `raster_edit_spec.spl`, and the undo, cancel and redo cases |
| G5 | `DrawingToolApp.new` called `DrawingDocument.new` and `DrawingSelection.none_sel`; neither exists | calls `create` and `empty` | `tool_app_stroke_spec.spl` "constructs a blank document ..." | "the async tier paints with the same owner" |
| G7 | the async tier copied four modules | it forwards to the sync owner | `tool_app_stroke_spec.spl` "the async tier" | - |
| G8 | default brush and pencil colour 0xFF000000 is transparent red in RGBA words | 0x000000FF | `raster_pixel_convert_spec.spl` "paint opaque black, not transparent red" | - |
| G9 | `set_tool` aborted for the nine tools without a brush preset | default match arm | `tool_app_stroke_spec.spl` "erases with the eraser and refuses a tool ..." | same case: such a tool then reports `UnsupportedTool` |
| G10 | a stamp truncated its coverage (0.5 gave 127), and its center moved for negative coordinates | round once; floor the center | `raster_edit_spec.spl` "keeps one even coverage ..." | "treats a center left of the canvas like any other center" |

G6 was stale: `srgb_channel_to_linear` and `linear_channel_to_srgb` are public in
`src/lib/common/color/lab_xyz.spl`. `source_over_linear` uses them.

## Open

- Flattening works on 8-bit sRGB words. High-bit-depth layers need a separate buffer type.
- Group blend modes other than Normal are not represented by `LayerGroup`.
