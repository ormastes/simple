# TUI Design — Conceptual Interface F1 Help, 3-Way Sync, Config Explain & Caret Trace Matrix (Carbon)

**Date:** 2026-12-10 (KST)
**Companion Detail Design:** [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

---

## 1. Contextual F1 Help Overlay (`[ANSI: Cyan=Header, Green=Verified, Yellow=Warn/Pending, Gray=Muted]`)

```text
+------------------------------------------------------------------------------+
| [F1] Help: ide.build.jobs -> simple.build.parallel_jobs        [tui:verified]|
+------------------------------------------------------------------------------+
| Concept:   Parallel build jobs (REQ-BUILD-PARALLEL-001)                      |
| Type/Range: jobs_count  [1..1024 | special: auto]  Default: auto             |
| Surfaces:  CLI: --jobs / -j  |  Config: build.execution.jobs                 |
+------------------------------------------------------------------------------+
| Steps (from test/03_system/app/interface/feature/..._spec.spl):              |
|   1. Open Build settings (ui.invoke("settings.build"))                       |
|   2. Set worker count or "auto" (keybinding: ctrl_j)                         |
|   3. Apply settings; CLI --jobs overrides persistent workspace value         |
+------------------------------------------------------------------------------+
| [Enter] Close   [e] Explain Value   [s] Search Topics   [v] Target Receipts  |
+------------------------------------------------------------------------------+
```

## 2. `simple_interface sync --direction=reconcile --dry-run` Conflict & Diff View

```text
+------------------------------------------------------------------------------+
| Interface Sync Plan: plan-build-20261210-01               [STATUS: CONFLICT] |
+------------------------------------------------------------------------------+
| [~] MATCHED:  build.execution.jobs <-> simple.build.parallel_jobs (no-op)    |
| [!] CONFLICT: simple.build.parallel_jobs.max_int                             |
|     - app.interface.sdn (CID): 1024                                          |
|     - config.schema.sdn:        512                                          |
|     Resolution: explicit --direction=from-config or edit CID; no auto-win    |
+------------------------------------------------------------------------------+
```

## 3. `simple_interface config-explain` & Caret Trace Matrix

```text
+------------------------------------------------------------------------------+
| Config Explain: caret.messaging.auth_secret_ref                              |
+------------------------------------------------------------------------------+
| Effective: [REDACTED:secret_ref]   Winning Layer: workspace_project          |
| Precedence Stack:                                                            |
|   builtin_default    : (omitted)                                             |
|   workspace_project  : [REDACTED:secret_ref]  <-- ACTIVE                     |
|   authority_lock     : secret_ref_only=true (non-bypassable)                 |
+------------------------------------------------------------------------------+
| Traceability Matrix (8-state honest rollup):                                 |
|   simple.build.parallel_jobs   [CLI:verified] [TUI:verified] [CFG:verified]  |
|   ide.debug.legacy_console     [UI:planned] -> ROLLUP: PLANNED (not verified)|
|   IFTR003 [suppressed] subject=ide.debug.legacy_console until=2027-02-01     |
+------------------------------------------------------------------------------+
```
