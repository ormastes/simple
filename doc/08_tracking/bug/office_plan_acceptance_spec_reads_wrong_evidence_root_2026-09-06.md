# Office plan-acceptance spec reads an evidence root the gate never writes
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- date: 2026-09-06
- status: OPEN
- area: app/office, test/03_system/plan_acceptance

## Symptom

`test/03_system/plan_acceptance/office_cli_tui_ui_access_spec.spl` computes its
evidence root as

    OFFICE_UI_BASE = "build/test-artifacts/03_system/plan_acceptance/office_cli_tui_ui_access/runs/"
    root           = OFFICE_UI_BASE + "handoff-plan-remains-" + SIMPLE_TEST_RUN_ID

and then reads `root + "/suite.txt"`, `root + "/protocol/*.json"`,
`root + "/tui/calc-after.{ansi,txt}"`, `root + "/perf/startup.txt"`.

The gate it invokes, `scripts/check/check-office-cli-tui-ui-access.spl`, writes
its receipts under a different base entirely
(`check-office-cli-tui-ui-access.spl:26,73-74`):

    EVIDENCE_BASE = "build/test-artifacts/03_system/app/office/feature/office_cli_tui_ui_access"
    _run_root(run_id) = EVIDENCE_BASE + "/runs/" + run_id

The gate takes only `--scenario` and `--run-id`; it has no way to be told a
different base. So even with `OFFICE_GATE_BINARY`, `OFFICE_BINARY` and
`SIMPLE_UI_CLIENT` all correctly configured and the gate exiting 0, the eight
receipt-reading scenarios read a directory that does not exist.

## Why it has not been noticed

All nine open scenarios currently fail earlier, in `setup_office_handoff_gate`,
because `OFFICE_GATE_BINARY` is unset in every default environment and no
compiled gate binary exists in the tree. The path mismatch is the *second*
blocker behind that one.

## Fix options (not applied — unverifiable while the gate cannot run)

1. Point the spec's `OFFICE_UI_BASE` at the gate's `EVIDENCE_BASE`. Locator
   plumbing only; changes no oracle.
2. Add an optional `--evidence-base` argument to the gate and have the spec pass
   its own base. Keeps the two suites' evidence trees disjoint.

Option 1 is smaller; option 2 is what the plan's "never read a shared or prior
evidence directory" wording argues for. Either must be validated by an actual
gate run, which needs an admitted Phase-3 compiler (`SIMPLE_TARGET_PHASE3`,
`scripts/check/build-office-standalone-target.shs:46`). No `build/**/stage3/**`
compiler exists in this tree, and producing one is a bootstrap.

## Addendum 2026-11-11 — lane runner5: SUPERSEDED

Fix option 1 has been applied. Fixing commit: `8bc5c33e3bd4`
"fix(office): align handoff receipt root with evidence gate" (2026-11-03, in
origin/release/1.0.0 history). The spec's `OFFICE_UI_BASE` is now
`build/test-artifacts/03_system/app/office/feature/office_cli_tui_ui_access/runs/`
(`office_cli_tui_ui_access_spec.spl:25`), which joins to the same root the
gate writes (`check-office-cli-tui-ui-access.spl:26,73-74`). The commit also
added `scripts/check/check-office-handoff-evidence-root.py [deleted 2026-11-26]`.

Seed-smoke verification on refreshed seed (build-commit 0791c2b7f4a7):
- `python scripts/check/check-office-handoff-evidence-root.py [deleted 2026-11-26]` →
  `PASS: 9 receipt paths, two isolated runs; historical mismatch rejected`.
- `bin/simple.exe test test/03_system/plan_acceptance/office_cli_tui_ui_access_spec.spl
  --mode=interpreter --no-cache` → 3 passed / 9 failed; every failure is the
  documented *first* blocker (`OFFICE_GATE_BINARY must name the compiled
  Office evidence gate`) — no evidence-path read error appears. End-to-end
  GREEN still needs a compiled gate binary (bootstrap prerequisite the bug
  doc itself scoped out), but the evidence-root mismatch this bug is about
  is fixed and guarded.

Verdict: SUPERSEDED by 8bc5c33e3bd4.


## Triage 2026-11-13 (P3 tools lane)
No code change this lane; SUPERSEDED by 8bc5c33e3bd4 per the record addendum
(evidence root aligned and guarded by
scripts/check/check-office-handoff-evidence-root.py [deleted 2026-11-26]). Verdict trusted, not
re-run.


## Addendum 2026-11-28 — lane p3-we
Root-path defect closed: spec OFFICE_UI_BASE (line 25) equals the gate EVIDENCE_BASE. Run (simple-local-20261127l.exe): office_cli_tui_ui_access_spec executed=12 passed=3 failed=9; the 9 failures are the separate first blocker (OFFICE_GATE_BINARY / admitted Phase-3 compiler unavailable), unchanged and not verifiable here. Path-fix itself could not be validated by a real gate run.
