# LayoutBox Owner Map — 2026-12-21 (lane mh-c, base origin/release/1.0.0 @ 11b7b533d0e)

Companion to `doc/08_tracking/bug/three_layoutbox_variants_2026-08-10.md` (todo row 1423).
Host-doable part: OWNER MAP ONLY. No variant was deleted or merged.
Executable regression evidence: **NEEDS-RUNTIME** — `.spl` specs cannot run on this
Windows host (Rust seed cannot parse the current stdlib:
`src/lib/common/types.spl: parse: expected As, found Newline`), so the "verify
intended conversions and rendering" half of row 1423 remains open pending a
runnable runtime.

## Canonical shared record

| Type | File:line | Owner module | Live/dead evidence |
|---|---|---|---|
| `BoxModel` (12-edge margin/padding/border spacing) | `src/lib/common/layout/box_model.spl:26` | `std.common.layout.box_model` — canonical owner since the 2026-08-10 spacing unification | LIVE: re-exported by `common/render_scene/box_types.spl:7,9` and `gc_async_mut/gpu/browser_engine/layout_box.spl:1,4`; nested as `spacing` in blink `BoxGeometry` (`src/lib/blink/layout/block_flow.spl:106,119`) |

## The four layout-box definitions (per blink naming comment, block_flow.spl:84-99)

| # | Type | File:line | Owner module / lane | Live/dead evidence |
|---|---|---|---|---|
| 1 | `BlockLayoutBox` (struct, f64 x/y/w/h + `box_model` + recursive `children`) | `src/lib/common/layout/box_model.spl:107` | `common.layout` — but its only real consumers are the **`ui.browser` app lane** | LIVE: `src/app/ui.browser/backend.spl:920,945,1126,1135,1147,1168` (`browser_dom_compute_layout`, `layout_node`, paint/hit-test) and `src/app/ui.browser/event_bridge.spl:230,240`. Specs: `test/01_unit/lib/common/layout/box_model_spec.spl`, `test/03_system/browser_engine/layout_box_content_contract_spec.spl` |
| 2 | `RenderSceneBox` (class) + `RenderSceneBoxGeometry` + `EdgeSizes` helper | `src/lib/common/render_scene/box_types.spl:102` (:56, :13) | `common.render_scene` lane | LIVE (thin): no in-`src/` production consumers besides its own file; spec-covered by `test/01_unit/lib/common/render_scene/box_types_spec.spl` (4/4 PASS per PR #18763) and `test/01_unit/lib/blink/layoutbox_spacing_guard_spec.spl` (7/7). This is the legacy duplicate of the CSS box shape, kept as the render-scene-facing facade over canonical `BoxModel` |
| 3 | `BeLayoutBox` (class, DOM-attached) | `src/lib/gc_async_mut/gpu/browser_engine/layout_box.spl:15` | `std.gc_async_mut.gpu.browser_engine` lane | LIVE, heavily consumed: `layout_core.spl` (layout_node/layout_flex/layout_text_node), `paint.spl:367`, `layout_paint.spl`, `mod.spl`, `web/simple_browser_page.spl:180`, `src/app/ui.chromium/engine_merge.spl:34-73`, `src/os/apps/browser_sample/browser_sample.spl:25`, `src/os/compositor/browser_backend.spl:21`; 8+ specs under `test/01_unit/browser_engine/` and `test/01_unit/app/ui.chromium/` |
| 4 | `BlockFlowBox` (arena/id-based, `children_ids`, `SkRect`) — renamed FROM `BlockLayoutBox` on 2026-08-10 precisely because of this collision | `src/lib/blink/layout/block_flow.spl` (naming record :84-99; `BoxGeometry` :115) | `std.blink.layout` (blink render lane) | LIVE: consumers `blink/paint/paint_tree_walker.spl`, `blink/input/hit_test.spl` (cited block_flow.spl:82), `blink/layout/style_bridge.spl`; spec `test/01_unit/lib/blink/layoutbox_spacing_guard_spec.spl` |

## Same-named but different-domain (NOT one of the four CSS lanes)

| Type | File:line | Owner | Evidence |
|---|---|---|---|
| `LayoutBox` (struct, **i64** geometry, no CSS edges) | `src/lib/common/structural/layout/types.spl:34` | `std.common.structural.layout` oracle/scheduler | LIVE in its own lane: `engine.spl:105-120` (`_layout_retained_boxes`, `_layout_oracle_box`, `_layout_geometry_hash`), `execution_port.spl`, `scheduler.spl`, `profile.spl`; exported via `structural/layout/__init__.spl:22`. Integer-typed scheduling/oracle artifact — deliberately not a fifth CSS variant |

## Conversion call sites (each lane converts INTO canonical BoxModel; no cross-lane box conversion exists)

- Render-scene lane: `box_model_from_edges` (`box_types.spl:26`), `margin_edges_of`/`padding_edges_of`/`border_edges_of` (`:37-53`), `RenderSceneBoxGeometry.from_edges` (`:70-78`).
- Browser-engine lane: `BeLayoutBox.style_box_model` (`layout_box.spl:52-67`, StyleProps → BoxModel), used by `block_for` (`:69-89`).
- Blink lane: `box_geometry_new` (`block_flow.spl:125-138`, uniform edges → nested `BoxModel`).
- Ui.browser lane: constructs `BlockLayoutBox` with `BoxModel.zero()` directly (`box_model.spl:113-116`, `backend.spl:1147,1168`).
- No `BeLayoutBox → RenderSceneBox` or reverse conversion exists anywhere in `src/`; the lanes meet only at the shared `BoxModel` spacing record.

## Verdict for row 1423

- Owner map: COMPLETE above. All four CSS-lane definitions plus the canonical
  `BoxModel` and the separate structural `LayoutBox` have distinct owners and
  are live (RenderSceneBox is live-but-thin: spec-covered facade, no production
  consumer).
- 2026-12-20 PR #18763 evidence (row note): RenderSceneBox + BeLayoutBox spacing
  unified onto canonical BoxModel; 7/7 + 4/4 + 4/4 + 9/9 + 7/7 specs PASS
  (recorded by bug-lane-3 on linux_aarch64_gb10).
- Intended conversions and rendering verification: **NEEDS-RUNTIME** — cannot
  re-execute on this host (seed parse failure above); keep row in
  verification_pending until a downstream consumer sweep + spec re-run is done
  on a runnable runtime.
- **2026-12-21 merge update (against `origin/release/1.0.0`):** superseded by
  `wave-n2` (bug `three_layoutbox_variants_2026-08-10` closed `fixed`) and
  `wave-n3` (PR #19182, TODO #1423 closed `completed` with 9/9 layout specs
  51/51 PASS and 11/11 downstream consumer specs 150/150 PASS; see
  `doc/08_tracking/evidence/wave_n3_vp_todo_drain_2026-12-21.md`). This owner
  map remains as a companion reference doc.
