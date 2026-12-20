# IDE, Office, and Caret Suite Native GUI Spec

> System-level executable specification for pure-Simple native OS GUI windows (`GuiRenderer` + `Engine2D`, zero Electron) across Simple IDE, Simple Office, and Simple Caret Suite.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# IDE, Office, and Caret Suite Native GUI Spec

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Architecture | `doc/04_architecture/ui/simple_gui_stack.md` |
| Source | `test/03_system/app/ui/feature/ide_office_caret_native_gui_spec.spl` |
| Updated | 2026-12-01 |

## Overview

Verifies pure-Simple native OS window rendering, coordinate conversion, local mouse/keyboard input, and `--ui-access-port` JSON telemetry across:
- `src/app/ui/native_gui_control.spl` (`gui_coord_to_i64`, `argb_u32_to_xrgb_i64`, HTTP/JSON helpers)
- `src/app/ide/gui_native_host.spl` (`run_ide_native_gui`, explorer/editor/profile clicks + typing)
- `src/app/office/gui_native_host.spl` (`run_office_native_gui`, Launcher, Sheets formula recalc, Counter, Slides, Word)
- `src/app/llm_caret/cs_gui_native_host.spl` (`run_cs_native_gui`, roster selection, `/capabilities` command dispatch)

## Acceptance

- Logical pointer coordinates from `GuiWindowEvent` decode accurately in native AOT without IEEE-754 bit reinterpretation (`gui_coord_to_i64`).
- Simple IDE opens documents, switches tabs/explorer items, accepts live edits, and switches between IDE and Caret activity profiles.
- Simple Office transitions cleanly from Launcher to Sheets (`B2=40` -> `D2=80`, `D5=140`), Counter (`+1` x2 -> `2`), Slides (thumb #2), and Word (live text input).
- Simple Caret Suite selects roster cards and submits `/capabilities` via the composer and Send button.
- Entrypoints wire directly to `GuiRenderer.create` without Electron, Node, or WebView shells.

</details>
