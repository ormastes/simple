# Feature Expert: drawable, CAD/CAM and viewport foundation

## Start here
- Plan, ownership and results: `doc/03_plan/app/drawable_cad_office/replan_2026-12-29.md`
- Open defects: `doc/08_tracking/bug/drawable_cad_office_lane_findings_2026-12-29.md`

## Where things live
Paths below arrive with the PR named; check that it is merged.

| Topic | Path | PR |
|---|---|---|
| Paint model, undo, file format | `src/lib/common/drawing/{document,paint_edit,paint_codec}.spl` | #21886 |
| Paint strokes, files, PNG | `src/lib/nogc_sync_mut/drawing/` (the async directory only re-exports it) | #21886 |
| Diagram edit session, layout, SVG | `src/lib/editor/services/sdn_graph*.spl` | #21883 |
| Viewport leases and admission | `src/lib/editor/extensions/viewport_{lease,admission}.spl` | #21887 |
| 3D contacts, inertia, broadphase | `src/lib/nogc_async_mut/engine/physics/` | #21888 |
| Reference PBR renderer | `src/lib/nogc_async_mut/engine/render/reference_renderer3d.spl` | #21889 |
| Live Windows ConPTY spec | `test/03_system/app/llm_caret/feature/caret_windows_conpty_pane_spec.spl` | #21885 |
| CAD/CAM application | repository `ormastes/simple-engineering` | its #2 |

## Traps
- `f()?.field` on a `Result` hides the `Err`; write `(f()?).field`.
- `substring` counts bytes, `len()` and `s[a..b]` count characters.
- Return `Ok(())`, not `Ok(nil)`; the nil gate rejects the second.
- Making a function `pub` can leave a stale row in
  `scripts/check/private_import_baseline.txt`; run
  `sh scripts/check/check-private-import-baseline.shs --prune`.
- Specs outside this repository need `SIMPLE_HOME` set to an SDK checkout, or
  `simple test` exits at once without running anything.
- Drawing pixels are `0xRRGGBBAA`; the PNG encoder takes ARGB.

## Update rule
Refresh this file before committing work in this area.
