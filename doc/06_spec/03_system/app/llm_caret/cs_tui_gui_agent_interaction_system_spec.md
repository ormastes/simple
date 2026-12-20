# Caret Suite TUI & GUI Multi-Agent Interaction — Scenario Manual

**Status:** `SYSTEM` (executable verification manual; mirror of [cs_tui_gui_agent_interaction_system_spec.spl](../../../../../test/03_system/app/llm_caret/cs_tui_gui_agent_interaction_system_spec.spl))
**Requirements Covered:** `REQ-CSDASH-TUI-001`, `REQ-CSDASH-TUI-002`, `REQ-CSDASH-GUI-001`, `REQ-CSDASH-GUI-002`

**Source SHA-256** `df8f3e5b8463c69b7a85f3b9b9c289f0b1083f038244e04d6c181e01f06190d8`

## Overview

Verifies full multi-agent Caret Suite usability across BOTH **TUI** and **GUI** modes over 4 live `smux` PTY/ConPTY panes (`claude`, `codex`, `kimi`, `agy`), exercising:
- Selecting every agent and delivering individual "each hello" commands + verifying live PTY replies
- UI pointer hit-tests (roster cards, composer input, Send button, top-bar Min/Max buttons)
- Keyboard shortcuts in both TUI (`Ctrl+G 1..4`, `Ctrl+G n`, `Ctrl+G p`, `Ctrl+G f` maximize, `Ctrl+G r` minimize) and GUI (`F1`..`F4`, `Tab`, `F11`, `F9`, `Esc`)
- Minimize / maximize / restore layout rendering fidelity across 120x28 cell-exact TUI frames (`build/test-artifacts/caret_suite/tui_*.txt`), `Engine2D` pixel checksums + PNG exports (`build/test-artifacts/caret_suite/gui_*.png`), and HTML layout (`data-pane-mode`)

## Scenario Index

1. **Drives 4 live panes with TUI leader shortcuts, each-hello greetings, and minimize/maximize rendering (`REQ-CSDASH-TUI-001`, `REQ-CSDASH-TUI-002`)**
   - Cycles all 4 panes via `Ctrl+G 1..4`, delivers distinct computed greetings, checks `Ctrl+G n` / `Ctrl+G p`, toggles `[MAXIMIZED]` (`Ctrl+G f`) and `[MINIMIZED]` (`Ctrl+G r`) + `/restore`, and confirms 120-cell alignment on all 28 rows.
2. **Drives 4 live panes via GUI interface clicks, each-hello messages, keyboard shortcuts, and minimize/maximize buttons (`REQ-CSDASH-GUI-001`, `REQ-CSDASH-GUI-002`)**
   - Clicks `roster_card_0..3`, `composer_input`, and `send_button`, runs `F1..F4` / `Tab` / `F11` / `F9` / `Esc`, clicks `maximize_button` and `minimize_button`, verifies distinct Engine2D checksums + `data-pane-mode`, and captures `gui_split.png`, `gui_maximized.png`, and `gui_minimized.png`.
3. **Rejects `/min` and `/max` cleanly when no agent is selected (`REQ-CSDASH-TUI-002`)**
   - Confirms empty-roster mode toggles fail closed without leaving `"split"`.
4. **Protect the local dashboard while viewing a remote snapshot**
   - Render remote rows and expect a different frame checksum with the original local output intact. Confirm the JSON snapshot includes worker output. Render the same rows again and expect no additional repaint.
   - Submit a draft without a writer lease. Check for a read-only notice, the original text in the composer and an empty local message log.
   - Press F2 and check that local switching is blocked and the draft remains. Detach and verify the draft clears before comparing the restored checksum with the local frame.

The fourth scenario uses in-memory rows. It does not test network delivery, acquisition of a live writer lease or a mobile client. Follow the [operator guide](../../../../07_guide/app/llm/cs_distributed_workers.md) for live attachment. Execution of this revised scenario remains unverified.
