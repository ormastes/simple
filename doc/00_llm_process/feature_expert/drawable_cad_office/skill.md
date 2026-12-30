# Feature Expert: drawable, CAD/CAM and viewport foundation

## Start here
- Plan, ownership and results: `doc/03_plan/app/drawable_cad_office/replan_2026-12-29.md`
- Open defects: `doc/08_tracking/bug/drawable_cad_office_lane_findings_2026-12-29.md`

## Where things live
Each path came with the PR named.

| Topic | Path | PR |
|---|---|---|
| Paint model, undo, file format | `src/lib/common/drawing/{document,paint_edit,paint_codec}.spl` | #21886 |
| Paint strokes, files, PNG | `src/lib/nogc_sync_mut/drawing/` (the async directory only re-exports it) | #21886 |
| Paint in the IDE | `src/editor/paint_viewport.spl` in ormastes/simple-ide | ormastes/simple-ide#47 |
| Diagram edit session, layout, SVG | `src/lib/editor/services/sdn_graph*.spl` | #21883 |
| Viewport leases and admission | `src/lib/editor/extensions/viewport_{lease,admission}.spl` | #21887 |
| 3D contacts, inertia, broadphase, breakage | `src/lib/nogc_async_mut/engine/physics/` | #21888, #22000 |
| Reference PBR renderer | `src/lib/nogc_async_mut/engine/render/reference_renderer3d.spl` | #21889 |
| Live Windows ConPTY spec | `test/03_system/app/llm_caret/feature/caret_windows_conpty_pane_spec.spl` | #21885 |
| 3D tool: meshes, fitted views, section, pick, window | `src/app/model3d/main.spl`, `src/lib/gc_async_mut/gpu/scene_view/`, guide `doc/07_guide/app/model3d/usage.md` | #22287 |
| CAD/CAM application | repository `ormastes/simple-engineering` | its #2 |
| Diagram documents in the IDE | repository `ormastes/simple-ide` | its #42 |
| Recorded 3D passes, `begin_ordered_pass` for blended draws | `src/lib/nogc_async_mut/engine/render/graph_ir3d.spl` (no caller yet; `model3d` draws through `scene_view`) | |
| Timed simulation scenes (`.sim.sdn`) | repository `ormastes/simple-engineering`, `src/engineering/simulation/` | |

## Traps
- `f()?.field` on a `Result` hides the `Err`; write `(f()?).field`.
- A stale seal on `config/build/carbon_lib_packs.sdn` is the usual reason a green
  branch fails the required check: merge release, take its file, bump your packs
  once, reseal.
- A merge that replaces your own commits with release's versions fails the rewind
  gate. Commit the same tree once on the release tip.
- Native build of code that uses a value read through an untyped global or a
  nested field needs a typed local (`val x: f64 = ...`) before `.abs()`.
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
- `list + f().reverse()` on class instances crashes in the seed JIT; loop instead
  (`seed_jit_concat_of_reversed_class_list_crashes_2026-12-30`).
- A live window: a redraw request must not cause a redraw, or presenting never stops.
