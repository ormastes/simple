# UI Design (TUI): Caret Traceability View v2

**Date:** 2026-12-05
**Status:** Design Proposed
**Sibling Core Design:** [caret_traceability_view_v2.md](./caret_traceability_view_v2.md)
**Existing TUI Layout Anchor:** [tui_layout.spl](../../../src/app/llm_caret/workbench/tui_layout.spl)
**TUI Capture Convention:** `build/test-artifacts/<spec-relative-path>/`

---

## 1. Layout Modes & Geometry

Preserves `tui_layout.spl` thresholds (`FULL_MIN_WIDTH = 100`, `FULL_MIN_HEIGHT = 24`, `LEFT_COL_MIN = 34`, `LEFT_COL_MAX = 40`):

- **Wide Mode (`>= 100x24`):**
  - Left column (`34..40` cols): `[Agents | Trace]` tab switcher + scope/pin header + tree/roster + selected details + fixed composer.
  - Right workspace (`width - left_w` cols): `[Session | Evidence]` tab switcher + Evidence body (Lifecycle Table / Inspector / MDSOC Matrix / Timeline & Formal / Bug Review) + bottom status bar (`1` row).
- **Compact Mode (`80x24` or `< 100x24`):**
  - Extends `CompactView` enum from `Session | Agents | Compose` to `Session | Agents | Trace | Evidence | Compose`, rendering full-width single-pane views with `[Tab]`/`F6` view cycle.

---

## 2. Wide Mode Mockup (`120x32`, Left = `Trace`, Right = `Evidence`)

```text
┌─[1:Agents | *2:Trace*]──────────────────┐┌─[3:Session | *4:Evidence*]───[< Back] [Pin:HEAD]──┐
│ Scope: queue_ctrl  [Follow: agt-1]      ││ REQ-QUEUE-0042: Reset returns queue to idle [VER] │
│ Snap: worktree @f289027dc [COMPLETE]    ││ Feature: queue_ctrl | Owner: @queue-team | Rev: 3 │
├─────────────────────────────────────────┤├───────────────────────────────────────────────────┤
│ ▼ Feature: queue_ctrl (Pilot)           ││ [1:Lifecycle] [2:Inspect*] [3:MDSOC] [4:Formal]   │
│   ├─ Drafts (1)                         │├───────────────────────────────────────────────────┤
│   │  └─ D1: Reliable controller reset   ││ UPSTREAM PROVENANCE                               │
│   ├─ Research & Clauses (2)             ││  ← D1 (Declared, doc/02_req/.../queue.md#d1)    │
│   │  ├─ R1: Pending-cmd completion risk ││  ← R1 Finding: pending cmds (doc/01_res/...#r1)  │
│   │  └─ PDF: NVMe-2.3 §5.21.1 p.184     ││  ← Clause §5.21.1 [ManualReviewed] sha256:8a3f..  │
│   ├─*REQs & ACs (2/2)*                  ││                                                   │
│   │  ├─*REQ-QUEUE-0042 (Q1) [PASS]*     ││ DOWNSTREAM & COVERAGE                             │
│   │  │  └─ AC-1: idle after reset [2/2] ││  → S1: reset_idle_spec (Acceptance) [PASS att#41]│
│   │  └─ REQ-QUEUE-0043 (Q2) [GAP]       ││  → Unit Branch: 18/18 (100%) | Range: 4/4 vals    │
│   ├─ Design & MDSOC (comp:queue_ctrl)   ││  → Public Surface: 6/6 ops, 11/12 contracts [GAP] │
│   ├─ Acceptance & Manuals (S1, S2)      ││  → RTL FSM: 1/3 states, 4/12 pairs [INCOMPLETE]   │
│   ├─ Bugs (1 open / 1 recur)            ││  → Formal (FV2): Lean[OK] TLC[OK] Emit[FAIL]      │
│   └─ Formal Writers (3 bound, 1 UNCOV!) ││                                                   │
├─────────────────────────────────────────┤│ ! DIAGNOSTIC [TRACE-FORMAL] (P0 Blocker)        │
│ Selected: REQ-QUEUE-0042 (Q1)           ││   Uncovered writer: QueueCtrl.force_abort_reset   │
│ Origin: Explicit (queue.sdn:14)         ││   Loc: src/app/queue_ctrl/ctrl.spl:142            │
│ Action: [e] Open Doc  [r] Fix Writer    ││   Prop: PROP-IDLE-INV-01 (no invariant check)     │
├─────────────────────────────────────────┤│   [Enter] Jump to line  [a] Inspect attempt #41   │
│ > /trace explain REQ-QUEUE-0042         ││                                                   │
└─────────────────────────────────────────┘└───────────────────────────────────────────────────┘
 [F1:Help] [F2:Agents/Trace] [F3:Session/Evidence] [Alt+B:Back] [p:Pin] | Gen:g-019 (Complete)
```

---

## 3. Scenario -> MDSOC Matrix & Timeline Drawer Mockup (Right Pane)

```text
┌─[3:Session | *4:Evidence*]───────────────────────────────[< Back] [Attempt: #41 @f289027dc]──┐
│ Scenario S2: reset_with_pending_cmd  Outcome: PASS | Capture: PARTIAL | Formal: FAIL (TRACE-F)│
│ Sub-tabs: [1:Lifecycle] [2:Inspect] [*3:MDSOC Matrix*] [4:Timeline & Formal] [5:Bugs]        │
├──────────────────────────────────────────────────────────────────────────────────────────────┤
│ Legend: [D] Declared  [Δ] Changed  [●] Observed  [✗] Failed-Check  [!] Arch-Violation        │
│                                                                                              │
│ Feature \ Layer │ 00.common   │ 10.app_ctrl  │ 20.drivers   │ 30.hal_vhdl  │ Unique Modules  │
│─────────────────┼─────────────┼──────────────┼──────────────┼──────────────┼─────────────────│
│ queue_ctrl      │ [D ●]  2    │ [D Δ ● !] 3  │ [D ●]    1   │ [D]      1   │ 6 unique (1 shared)
│ cmd_scheduler   │ [D ●]  1*   │ [D]       2  │ [—]      0   │ [—]      0   │ (*shared w/ above)
├──────────────────────────────────────────────────────────────────────────────────────────────┤
│ Step Filter: [Step 2: When reset() called while cmd#7 pending] -> showing 2 step-hit modules │
│  1. src/app/queue_ctrl/ctrl.spl        [D Δ ● !]  TRACE-FORMAL: force_abort_reset uncovered  │
│  2. src/lib/common/queue/ring_v1.spl   [D ●]      Shared canonical module (counted 1x total) │
└──────────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 4. Degraded, Stale & Compact (`80x24`) States

### 4.1 Explicit Non-Clean Banners (Never Collapsed to Blank or Fake `0`)

```text
[STALE GEN g-018] Refresh failed (index locked); displaying last complete generation. [R:Retry]
[SOURCE MISSING]  Pinned blob sha256:9f2c.. missing for doc/02_requirements/queue.md. [O:Worktree]
[PARTIAL PAGE]    Showing 100 of 342 requirements (cursor=req:0100). [N:Next Page]
[CAPTURE OFF]     Scenario S1 outcome: PASS | Module hits: Not collected (instrumentation off)
```

### 4.2 Keybindings (Collision-Free with `smux` `Ctrl+B` and IDE Normal Mode)

| Key | Context | Action |
|---|---|---|
| `F2` / `Ctrl+Alt+T` | Global Caret | Toggle Left Column `Agents` <-> `Trace` |
| `F3` / `Ctrl+Alt+E` | Global Caret | Toggle Right Workspace `Session` <-> `Evidence` |
| `Alt+Left` / `Alt+B` | Evidence Tab | Pop `back_stack` (restores selection + filters) |
| `p` | Trace / Evidence | Toggle `FollowAgentWorktree` <-> `PinnedSnapshot` |
| `1`..`5` | Evidence Tab | Switch sub-view (`Lifecycle` / `Inspect` / `MDSOC` / `Formal` / `Bugs`) |
| `Enter` | Tree / Diagnostic | Open source/manual at exact line/anchor or invoke repair command |

### 4.3 Semantic ANSI Color & Accessibility Contract
Every state badge emits **Icon + Text Label + ANSI Attribute** (never color alone):
- `PASS` / `Complete`: `[✓ PASS]` (green)
- `GAP` / `Partial`: `[▲ GAP]` (yellow)
- `FAIL` / `TRACE-*`: `[✗ FAIL]` (red bold)
- `Unknown` / `NotCollected`: `[? UNKN]` (cyan/dim)
- `Stale` / `Inferred`: `[~ INFER]` (magenta)
