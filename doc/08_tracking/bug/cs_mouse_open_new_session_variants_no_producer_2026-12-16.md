# OpenNewSession / OpenHostPicker mouse actions have no producer in cs

- **Id:** cs_mouse_open_new_session_variants_no_producer_2026-12-16
- **Severity:** P3
- **Status:** SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/5d8008526f9295ef502b924a0acc080f8f97f1d8/doc/08_tracking/bug/db/cs_mouse_open_new_session_variants_no_producer_2026-12-16.sdn)
- **Found by:** lane R3 (cs command sweep), 2026-12-16

## Symptom

`CaretUiActionV1.OpenNewSession` / `OpenHostPicker` (`workbench/mouse_router.spl:49-50`)
are built only by fixtures (`cso_03_tui_geometry_dialogs_mouse_spec.spl:119,125`,
`cso_08_stage_a_simulated_worker_spec.spl:190`). `_cs_live_layout_snapshot`
(`cs_main.spl`) returns `controls: []`, so a click never opens the dialogs; the
dead cs_main arms were deleted and a control carrying them would fall to
`case _: pass` (silent no-op). Ctrl+G c / Ctrl+G a / `/new-session` are the only openers.

## Options

Add a header affordance with hit controls (meets the round-2 acceptance "a click
opens the same dialog as Ctrl+G c / a"), or remove the variants and fixtures.
