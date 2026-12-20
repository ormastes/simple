# TUI & CLI Inspection Design — Simple Browser Theme & Qualification Output (`BPWC-W1`..`W4`)

**Date:** 2026-12-08 (KST)
**Detail Design:** [simple_browser_gui_theme_carbon_design_2026-12-08.md](ui/web/simple_browser_gui_theme_carbon_design_2026-12-08.md)

---

## 1. `bin/simple browser --theme=<id>` TUI / Text Render Layout

```text
+==============================================================================+
| [BOLD] Simple Browser                                                        |
| [DIM]  Address: simple://home                                                |
| [DIM]  Theme: aetheric_dark (color-scheme: dark)                             |
+------------------------------------------------------------------------------+
| Hello, World!                                                                |
| Welcome to Simple Browser.                                                   |
+------------------------------------------------------------------------------+
| [BOLD] Status: [GREEN] loaded                                                |
| [DIM]  Rendered by Simple Browser engine: ... backend=...                    |
+==============================================================================+
```

---

## 2. Qualification Receipt TUI / SDN Inspection View (`src/app/browser_qual/`)

```text
+------------------------------------------------------------------------------+
| Simple Browser Qualification Receipt (simple.browser-qual-run-receipt/v1)    |
+--------------------------+---------------------------------------------------+
| Producer                 | self_hosted (or DIAGNOSTIC_SEED_ONLY fail-closed)  |
| GUI Theme Gate           | PASS (theme=aetheric_dark, contrast=6416 >= 4500) |
| M0 Baseline Harness      | PASS (kill-recovery=true, oracles=distinct)       |
| Motion Oracle (Sec 3a)   | PASS (tracks=3, periods=3, lost_frames=0)         |
| Paired Perf (Sec 4)      | PASS (blocks=30, joint_milli=1910 < 2000)         |
| Cohort Gate (Sec 5)      | PASS (overall=9850 bps, worst_market=9666 bps)    |
+--------------------------+---------------------------------------------------+
```

## 3. ANSI Role Mapping

| Role | ANSI Token | Meaning |
|---|---|---|
| Header / Key Labels | `BOLD` | Section headers (`Simple Browser`, `Status:`) |
| Metadata / Diagnostics | `DIM` | URL, active `theme_id`, `color-scheme`, render provenance |
| Verified Pass / Loaded | `GREEN` | `loaded`, `PASS` verdicts |
| Fail-Closed Refusal | `RED` | `failed`, `FAIL_*`, `DISQUALIFIED_*`, `DIAGNOSTIC_SEED_ONLY` |
