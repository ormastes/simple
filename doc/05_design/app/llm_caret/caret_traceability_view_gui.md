# UI Design (GUI): Caret Traceability View v2

**Date:** 2026-12-05
**Status:** Design Proposed
**Sibling Core Design:** [caret_traceability_view_v2.md](./caret_traceability_view_v2.md)
**Existing GUI Anchor:** [gui_page.spl](../../../src/app/llm_caret/workbench/gui_page.spl)
**GUI Screenshot / Golden Convention:** `doc/06_spec/image/<spec-relative-path>/`

---

## 1. Responsive Breakpoints & Workbench Composition

Aligns with `gui_layout.spl` (`workbench_mode_for_scaled_width`) and preserves `gui_page.spl` invariants (`_wb_escape`, `SessionLookup` avoidance of broken `Option<SessionView>`, read-only preview cards, `"Unavailable"` / `"Not reported"` for missing data):

- **Wide (`>= 1280px`):** Two-column split (`340px..420px` left control rail + `1fr` right workspace + `28px` global status bar).
- **Medium (`900px..1279px`):** Collapsible left rail (`280px`) + tabbed right workspace; Evidence sub-panels stack vertically.
- **Compact (`< 900px`):** Single active surface switcher (`Agents | Trace | Session | Evidence | Compose`) with persistent breadcrumb bar (`< Back`).

---

## 2. Wide GUI Wireframe (`1440x900`)

```text
+----------------------------------------------------------------------------------------------------------+
| Caret Workbench   Scope: [queue_ctrl (Pilot) v]   Snapshot: [worktree @f289027dc] [Pin]   Gen: g-019 ✓   |
+----------------------------------+-----------------------------------------------------------------------+
| [ Agents ]  [ *Trace* ]          | [ Session ]  [ *Evidence* ]                 [< Back]  [Open in Editor] |
| Filter: [ only gaps ] [ search ] |-----------------------------------------------------------------------|
| Scope: Complete (1/1 partition)  |  REQ-QUEUE-0042 · Reset returns queue to idle          [GAPS: 2]      |
|----------------------------------|  [1. Feature Lifecycle] [2. *Inspector*] [3. MDSOC] [4. Formal] [5. Bug]|
| ▼ queue_ctrl (Pilot)             |-----------------------------------------------------------------------|
|   ├─ Drafts (1)                  |  +--- Upstream Provenance ---------+--- Downstream & Coverage ------+ |
|   │  └─ D1 Reliable reset        |  | Draft: D1 (Explicit)           | Acceptance: 2/2 ACs specified  | |
|   ├─ Research & Clauses (2)      |  |   doc/.../queue.md#d1          |   S1 PASS (att#41)             | |
|   │  ├─ R1 Pending cmd risk      |  | Finding: R1 (Explicit)         |   S2 PASS (att#41, Capture:Par)| |
|   │  └─ PDF NVMe §5.21.1 p.184   |  |   doc/.../res.md#r1            | Unit Branch: 18/18 (100%)      | |
|   ├─*Requirements & ACs (2)*     |  | Clause: NVMe-2.3 §5.21.1       | Unit Value:  4/4 (ExactFinite) | |
|   │  ├─*REQ-QUEUE-0042 (Q1)* [!] |  |   [ManualReviewed] p.184       | Public API:  11/12 [1 MISSING] | |
|   │  └─ REQ-QUEUE-0043 (Q2)  [✓] |  +--------------------------------+ RTL FSM:     1/3 st, 4/12 pair | |
|   ├─ Arch & Design (2)           |                                   | Formal (FV2):                  | |
|   ├─ SSpecs & Manuals (3)        |  +--- Actionable Diagnostics -----+   Lean: ✓ Proved (hash match)  | |
|   ├─ Tests: Unit/Int/RTL (4)     |  | [✗ TRACE-FORMAL] Uncovered     |   TLC:  ✓ Checked (depth 12)   | |
|   ├─ Bugs & Recurrence (1)       |  |   Symbol: force_abort_reset    |   Emit: ✗ 1 uncovered writer   | |
|   └─ Formal & Writers (4)        |  |   File: ctrl.spl:142           |   Exec: ? Not collected        | |
|----------------------------------|  |   [Jump to Symbol] [Re-run]    +--------------------------------+ |
| Agent Details: agt-1 (Working)   |  +------------------------------------------------------------------+ |
| Worktree: /tmp/lane-queue        |  | Generated Manual: doc/06_spec/.../queue_ctrl_spec.md#s1          | |
| [Open Terminal] [Pin Revision]   |  | Digest: sha256:44bc.. (matches SSpec, grants 0 accept credit)   | |
+----------------------------------+--+--------------------------------------------------------------------+
| [✓] TraceGraph g-019 Complete  |  1 P0 Formal Gap  |  Warm build: 0 docs read  |  Pin: Follow agt-1      |
+----------------------------------------------------------------------------------------------------------+
```

---

## 3. Component Inventory & Accessibility Contract

| Component ID | ARIA Role & Attributes | Data Binding & Safety Rules |
|---|---|---|
| `caret-left-tabs` | `role="tablist"` (`Agents`, `Trace`) | Shared with `caret_workbench_ext.spl`; switching preserves `TraceSelectionV1`. |
| `trace-tree` | `role="tree"`, `role="treeitem"`, `aria-expanded`, `aria-selected` | Integer-indexed rows (`TraceTreeRowV2`); zero full-graph scans on selection. |
| `evidence-subtabs` | `role="tablist"` (`Lifecycle`, `Inspector`, `MDSOC`, `Formal`, `Bugs`) | Back stack stores `TraceSelectionFrameV1` including active subtab + filters. |
| `feature-lifecycle-grid` | `role="grid"`, explicit `colheader` | 8 columns; cells render `num/den (target)` + explicit `unknown` count; never renders `"0"` for missing inventory. |
| `mdsoc-overlay-grid` | `role="grid"` | Independent badge chips (`Declared`, `Changed`, `Observed`, `Failed`, `ArchViolation`) with icon + text + title tooltip; step filter highlights only step-attributed hits. |
| `formal-status-strip` | `role="region"` | 4 separate status pills (`Model Checked`, `Theorem Proved`, `Assertion Emitted`, `Assertion Exercised`); clicking `TRACE-FORMAL` jumps to `source_locator`. |
| `repair-action-bar` | `role="toolbar"` | Invokes `spipe artifact ensure`, opens existing owner doc/anchor, or triggers exact verification command via Caret command router. |
| `stale-banner` | `role="status"` / `role="alert"` | Shown explicitly on `SourceMissing`, `DeltaMismatch`, `StaleGeneration`, `PartialPage`, or `CaptureOff`/`Partial`. |

---

## 4. Interaction & HTML Escaping Guardrails

1. **Text Escaping:** Every repo path, REQ title, diagnostic message, PDF clause string, and error trace passes through `_wb_escape()` before HTML interpolation.
2. **Read-Only Preview Invariant:** Any inactive agent preview card or pinned historical snapshot renders **zero** `<input>` / `<textarea>` mutation elements (`gui_page.spl` AC-5 rule).
3. **Separate Denominators:** Requirement matrix cards display `"Requirements: X/Y verified"` while Scenario->MDSOC cards display `"Canonical Modules: A/B executed"`; no shared combined percentage bar is ever rendered.
