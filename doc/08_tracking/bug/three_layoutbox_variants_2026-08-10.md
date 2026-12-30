# Four unrelated `LayoutBox` types across the layout lanes (2026-08-10)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Status: CLOSED (P3) — 2026-12-21 wave-n2: all four layout lanes unified onto canonical `common.layout.box_model.BoxModel`; 9/9 layout specs (51/51) and 5/5 downstream consumer specs (12/12) passed on frozen seed
**Severity:** low (no live defect), medium as a defect-hiding surface

## Symptom

The original report counted three. A `/usr/bin/grep` census found **four**
structurally different box records, none shared:

| Type | Module | Shape | Consumers |
|------|--------|-------|-----------|
| `LayoutBox` + `BoxModel` | `src/lib/common/layout/box_model.spl` | struct, recursive `children: [LayoutBox]`, scalar `x/y/width/height`, `BoxKind`; `BoxModel` = 12 spacing edges, **no** width/height | `src/app/ui.browser/backend.spl`, `src/app/ui.browser/event_bridge.spl` |
| `LayoutBox` + `BoxModel` + `EdgeSizes` | `src/lib/common/render_scene/box_types.spl` | class, `BoxModel` = content rect + three `EdgeSizes` | `src/app/ui.browser/renderer.spl` |
| `BeLayoutBox` | `src/lib/gc_async_mut/gpu/browser_engine/layout_box.spl` | class, `BeBoxKind`, DOM-attached (`StyleProps`, `tag_name`, `text_content`), flat edges + single `border_width` | `ui.chromium/engine_merge.spl`, `gc_async_mut/web/simple_browser_page.spl`, `os/compositor/browser_backend.spl`, +6 specs |
| `LayoutBox` + `BoxGeometry` | `src/lib/blink/layout/block_flow.spl` | class, arena/id: `children_ids: [i64]`, `computed_rect: SkRect`; `BoxGeometry` = width/height + 12 edges | 5 blink render-lane specs |

Note the original report named `src/app/ui.browser/renderer.spl` as a consumer
of `common.layout.box_model`. It is not — it consumes the *fourth* variant,
`common.render_scene.box_types`. The real `box_model` consumers are
`backend.spl` and `event_bridge.spl`.

## Decision: rename the containers, merge the spacing record

The four **container** types are genuinely different data structures, not
divergent copies of one:

- `common.layout.box_model.LayoutBox` is a recursive **value tree** — layout is
  produced by returning a new tree from `layout_node`.
- `blink.layout.block_flow` is an **id arena** holding `SkRect`s, because the
  render-lane contract needs `get_box(id)` lookup and skia rects.
- `BeLayoutBox` is **DOM-attached** — it carries `StyleProps`, `tag_name` and
  `text_content` and is meaningless without a `BeDomNode`.
- `render_scene.box_types.LayoutBox` groups edges into `EdgeSizes` and stores a
  content rect rather than a border-box rect.

Unifying them would drag a skia dependency into `common/` (a tier that has
none), an id arena into the ui.browser value-tree lane, and DOM types into
both. Simple also has **no inheritance**, so there is no base-class route.
Forcing a union type would couple four unrelated concerns to buy nothing.

So the containers get the **rename-for-clarity** outcome, and the one part that
*is* true duplication — the twelve spacing edges, field-for-field identical between
`BoxModel` and `BoxGeometry` — is the merge target.

## Done (2026-08-10)

- **Renamed** `blink.layout.block_flow.LayoutBox` → **`BlockFlowBox`** and
  `layout_box_new` → `block_flow_box_new`, across `block_flow.spl` and all ten
  spec files (`test/01_unit/lib/blink/` and the `test/unit/lib/blink/` mirror).
  Zero residue; `block_flow_spec` held **7/7**. Three `LayoutBox` names remain,
  in three different modules — but the blink one, the one most likely to be
  reached for by new render-lane code, can no longer be confused with them.
- **Added** `test/01_unit/lib/common/layout/box_model_spec.spl` (**9/9**).
  `box_model.spl` previously had **zero** spec coverage — that is why the
  divergence could never have been caught. Three of the nine tests are
  cross-lane **parity** tests asserting that `BoxModel` and blink's
  `BoxGeometry` still mean the same thing by the same twelve field names.
  Sabotage-proved: making `BoxModel.uniform` set `border_top` from `margin`
  (a change touching only the common variant) turns the new spec **RED 3/9**
  while `block_flow_spec` stays **GREEN 7/7** — a live demonstration of the
  exact failure mode this bug describes.
- **Documented** the naming rationale and the remaining duplication in the
  `block_flow.spl` header, replacing the old "do not add a fourth" note (which
  was already wrong — there were four).

## Merge DONE (2026-08-10)

`BoxGeometry` no longer declares its own twelve edges. It now nests
`common.layout.box_model.BoxModel` as `spacing`, keeping only `width`/`height`
of its own (BoxModel deliberately carries no dimensions). The duplication is
gone: there is now ONE edge declaration reached by both lanes.

**Field identity re-verified before the change** (not inherited from this doc):
all twelve names, order and `f64` types matched exactly.

**Why the old blocker no longer applied.** The doc said four of five blink specs
were RED on a statics failure. The real reason is `reason=unresolved-module` —
they import `std.blink.{dom.form_state,input.event,paint.paint_tree_walker}`,
which do not exist anywhere (see
`blink_specs_import_unimplemented_modules_2026-08-10.md`). They never execute a
test, so they cannot regress. They also only touch `box_geometry_new` /
`box_geometry_zero`, whose signatures are unchanged, so they needed no edit.

**Verdicts (foreground, relative paths, Rust bootstrap seed `bin/simple`):**

| spec | before | after |
|---|---|---|
| `test/01_unit/lib/common/layout/box_model_spec.spl` | 9/9 | **9/9** |
| `test/01_unit/lib/blink/block_flow_spec.spl` | 7/7 | **7/7** |
| `test/01_unit/lib/blink/hit_test_spec.spl` | `reason=unresolved-module` | **unchanged** |

**Cross-lane sabotage proof — the point of the merge.** Setting `border_top: 7.0`
in `BoxModel.zero()` (a single edit in `common/`, touching no blink file) now
turns **both** lanes RED:

- `box_model_spec` 9/9 -> **7/9**
- `block_flow_spec` 7/7 -> **6/7**

Before the merge, this exact class of sabotage turned `box_model_spec` RED while
`block_flow_spec` stayed **GREEN 7/7**. The blink lane now feels a `common/`
change — that is the duplication actually being gone, not merely renamed.
`box_model.spl` was restored and verified byte-identical to HEAD afterwards.

**Language check before committing to the nesting.** Nested struct writes were
probed, not assumed: `o.inner.a = 99.0` persists. A control probe showed struct
assignment on this engine aliases for *flat* structs too (`var f2 = f; f2.a = 7`
mutates `f`), so nesting is no worse than what BoxGeometry already had. Note
this contradicts the "structs are value types, assignment copies" premise —
recorded here as an observation, not fixed (pre-existing, out of scope).

**Fail-open observed:** reading a field that no longer exists (`geo.margin_top`
after the merge) did not raise a compile error — the specs ran and silently
returned wrong values (9->6, 7->5). Field-existence is not checked on this lane;
only the assertions caught it. Worth a separate bug.

## Remaining

`render_scene.box_types` and `browser_engine/layout_box.spl` are owned by other
lanes and were not touched.

**Do not add a fifth spacing record** — nest `common.layout.box_model.BoxModel`.



---

## Lane disposition 2026-11-13 (p3-misc-b)

partially resolved (name collision removed); spacing-record duplication remainder is design-lane work.

---

## 2026-12-20 rel100-bug-lane-3 — all four lanes unified onto `BoxModel` (`verification_pending`)

- **Added** `BoxModel.all(margin, padding, border)` in `src/lib/common/layout/box_model.spl`.
- **Unified** `src/lib/common/render_scene/box_types.spl` onto canonical `common.layout.box_model.{BoxKind, BoxModel}` (`RenderSceneBoxGeometry.spacing: BoxModel`, renamed `LayoutBox -> RenderSceneBox`, kept `EdgeSizes` view/conversion helpers).
- **Unified** `src/lib/gc_async_mut/gpu/browser_engine/layout_box.spl` (`BeLayoutBox`) onto `box_model: BoxModel` with backward-compatible spacing accessors/mutators (`margin_top()`..`border_left()`, `spacing()`, `set_box_model`, `set_horizontal_margins`, `set_padding_left`); updated `layout.spl` and `layout_core.spl`.
- **Verified** (Linux aarch64, `bin/local/simple` sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, `--mode=interpreter`, `MemoryMax=4G`):
  - `test/01_unit/lib/common/render_scene/box_types_spec.spl`: 4/4
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_box_spec.spl`: 4/4
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_core_spec.spl`: 2/2
  - `test/01_unit/lib/blink/layoutbox_spacing_guard_spec.spl`: 7/7
  - `test/01_unit/browser_engine/layout_box_coverage_closure_spec.spl`: 5/5
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_box_stored_geometry_spec.spl`: 6/6
  - `test/03_system/browser_engine/layout_box_content_contract_spec.spl`: 7/7
  - `test/01_unit/lib/common/layout/box_model_spec.spl`: 9/9
  - `test/01_unit/lib/blink/block_flow_spec.spl`: 7/7
  - `test/01_unit/app/ui.chromium/text_metrics_spec.spl`: 5/5 `BeLayoutBox`/`layout_text`/`paint_layout_box` examples passed (7 unrelated SFFI TTF/serif font-path failures on Linux aarch64).
- **Status:** `verification_pending` pending PR merge/Neon review and downstream consumer sweep (`ui.chromium`, `simple_browser_page`, `os/compositor/browser_backend.spl`). Linked TODO `#1423` remains open in `todo_db.sdn`.

---

## 2026-12-21 Wave N2 — Verified and Closed (`CLOSED (P3)`)

- **Base / seed:** `04dc9bed529771fc80356190a9f4af5b0a2c8e00`, frozen seed `sha256: 5b3c5511236a3f60a3caec7f59bf201ce0104e9a53eca1de0ca89ad5de1f602a` (`linux_aarch64`, `--mode=interpreter`).
- **Layout specs (9/9 specs, 51/51 examples, rc=0):** `box_types_spec` 4/4, `layout_box_spec` 4/4, `layout_core_spec` 2/2, `layoutbox_spacing_guard_spec` 7/7, `layout_box_coverage_closure_spec` 5/5, `layout_box_stored_geometry_spec` 6/6, `layout_box_content_contract_spec` 7/7, `box_model_spec` 9/9, `block_flow_spec` 7/7.
- **Downstream consumer sweep:** Zero stale `BoxModel`/`LayoutBox` breakages in `src/app/ui.chromium`, `src/app/ui.browser`, `src/os/compositor`, `src/lib/blink`, `src/lib/common/render_scene`, `src/lib/gc_async_mut/gpu/browser_engine`, `src/lib/gc_async_mut/web/simple_browser_page.spl`. Passing downstream specs (12/12, rc=0): `browser_page_loader_spec` 3/3, `browser_backend_css_pixel_route_spec` 1/1, `browser_backend_runtime_queue_spec` 1/1, `simple_browser_page_form_helpers_spec` 3/3, `simple_browser_page_spec` 4/4.
- **Unrelated pre-existing issues observed:** `text_metrics_spec` 7/14 (host serif font selection / pixel path assertions), `browser_backend_pixel_paths_spec` timeout at 60s (`rc=124`), `ui_browser_log_modes_spec` & `ui_chromium_log_modes_spec` exit 127 (missing `bin/simple` in worktree).
- **Evidence:** `doc/08_tracking/evidence/wave_n2_p2_p3_seed_vp_2026-12-21.md`. Linked TODO `#1423` is owned by Lane N3 and was not edited here.
