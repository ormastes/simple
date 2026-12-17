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

## Fix (2026-12-16, lane T2)

Header affordance chosen. `cs_header_buttons(cols)` (`cs_dashboard.spl`) is the
sole geometry owner: `[+new] [hosts]` right-anchored on header row 0 at
>= 60 cols, `[+new]` alone at 30..59, nothing below 30. `_header_row` paints
it at all four header sites. `_cs_live_layout_snapshot` (`cs_main.spl`) maps
the buttons to `CaretHitControlV1` (`topbar:new_session` -> `OpenNewSession`,
`topbar:host_picker` -> `OpenHostPicker`), and the live mouse match opens the
launcher / picker through `_cs_modal_open` (`_cs_mouse_action_modal`).

Evidence: `test/01_unit/app/llm_caret/cs_main_spec.spl` "cs header click
affordance" (4 examples) red -> green; SGR press/release scenario added to
`test/03_system/app/llm_caret/cs_launch_dialogs_pty_spec.spl`.
