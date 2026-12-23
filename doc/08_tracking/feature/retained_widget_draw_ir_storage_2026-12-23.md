# FR-UI-RETAINED-WIDGET-DRAW-IR-0001 — retained storage for the widget Draw IR producer

**Filed:** 2026-12-23
**Status:** request
**Priority:** P2
**Split from:** `doc/08_tracking/bug/draw_ir_producer_allocation_counter_selfhost_gap_2026-07-31.md`
**Belongs to:** AC-6 in `.spipe/draw-ir-web-renderer-reconciliation/state.md`

## Request

A type `WidgetDrawIrStorage` in `src/lib/common/ui/widget_draw_ir.spl` that keeps the composition
of a widget tree between frames. An unchanged frame returns the kept composition and does not
walk the tree again. The type does not exist, and no production code asks for it yet.

## Why

`test/05_perf/graphics_2d/draw_ir_producer_storage_receipt_spec.spl` and its workload
`draw_ir_producer_storage_workload.spl` import the type. Both stay in development until it exists.

## Acceptance

- `WidgetDrawIrStorage.new()` and `compose_with_theme(root, width, height, backend, snapshot, revision)`.
- The second call with the same inputs and revision returns the kept composition:
  `build_count` is 1 and `reuse_count` is 1. A change of any input builds again.
- A production caller uses it. Without one the type is not added.
- The receipt spec passes for 64, 1,000 and 10,000 commands with a self-hosted binary, and its
  in-development tag is removed.
