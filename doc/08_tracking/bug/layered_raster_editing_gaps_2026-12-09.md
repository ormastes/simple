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

## Open (still red / missing)

- **G1 — no N-layer flatten.** `FlattenedResult` (`src/lib/nogc_sync_mut/drawing/compositor.spl:23`)
  carries only dimensions; nothing walks `DrawingDocument.layers`, applies
  `opacity`/`visible`/`blend_mode`. Unblock: add `flatten(doc) -> [i64]` on the
  compositor reusing `blend_normal`/`blend_multiply`.
- **G2 — closed 2026-12-29 by #21972** (all 13 modes; `paint_blend_modes_spec.spl`).
  Before: Screen and 10 more modes were unimplemented. `BlendMode` (`src/lib/common/drawing/document.spl:12`)
  declares 13 modes, the compositor implements 2. The only 8-bit screen,
  `src/lib/common/color/blend.spl:51`, truncated before subtracting (244 vs
  243); fix-implemented-verification-pending 2026-12-13: it now rounds once, and
  `test/01_unit/lib/common/drawing/layered_raster_screen_gap_spec.spl` is green on the seed.
  The W3C formulas are now used and rounded once.
- **G3 — pixel format mismatch.** Document says "Flat ARGB" (`document.spl:55`);
  compositor packs RGBA (`compositor.spl:49`). Unblock: pick one layout in the
  owner and convert at the boundary.
- **G4 — no layer edit API, label-only undo.** No fill/brush-to-layer function
  exists; `DrawingToolApp.begin_stroke/continue_stroke` (`tool_app.spl:112,117`)
  only set flags; `CommandHistory` (`src/lib/common/command/history.spl:5`) stores
  text labels, so undo cannot restore bytes. Unblock: a layer-edit command that
  records the prior pixel rect (or prior `DrawingLayer` value) on the history.
- **G5 — `DrawingToolApp.new` calls `DrawingDocument.new`** (`tool_app.spl:77`),
  which does not exist (only `create`). Unblock: call `DrawingDocument.create`.
- **G6 — no public sRGB transfer in `common/color`.** `_srgb_channel_to_linear`
  / `_linear_channel_to_srgb` (`src/lib/common/color/lab_xyz.spl:51,57`) are
  private; the public pair lives in engine3d `color3d.spl` (f32, and
  `linear_to_srgb` truncates at `color3d.spl:135`). Round trip within ±1 holds
  on the component functions. Unblock: export the common pair.
- **G7 — duplicated compositor** in `nogc_async_mut/drawing/` (whole module
  copied). Unblock: re-export the owner instead of copying.
