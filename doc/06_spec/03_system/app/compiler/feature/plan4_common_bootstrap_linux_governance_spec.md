# Plan 4 — Common Bootstrap on Linux Governance & 7-Phase CLI

**Source Spec:** [plan4_common_bootstrap_linux_governance_spec.spl](../../../../../../test/03_system/app/compiler/feature/plan4_common_bootstrap_linux_governance_spec.spl)
**Requirements:** `REQ-P4L-001`, `REQ-P4L-003`, `REQ-P4L-010`, `REQ-P4L-015`

## Overview

This specification validates the Plan 4 Carbon governance baseline on `release/1.0.0`:
1. All `76` open Plan 4 records (`26` TODOs + `50` Bugs) from the verbatim decision snapshot are present and uniquely mapped in the Carbon Detail Design engineering register.
2. `scripts/bootstrap/bootstrap.shs` emits valid 7-phase `--dry-run` plans (`PHASE_PLAN|phase=1..7`), passes `--path-check` on Linux `x86_64`, and fails closed (`exit 2`) on unknown arguments.
3. `scripts/check/lib/require-self-hosted.shs` rejects any binary printing the Rust bootstrap seed banner (`exit 2`, `ERROR — nothing was checked`).

## Scenarios

### Scenario 1 — 76-Record Register Completeness (`REQ-P4L-001`, `REQ-P4L-010`)
1. Read `doc/03_plan/release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md` and count `| TODO |` (`26`) and `| Bug |` (`50`) rows.
2. Extract all `76` IDs and verify each ID appears inside `doc/05_design/infra/plan4_common_bootstrap_linux_carbon_design_2026-12-11.md` (`missing == 0`).

### Scenario 2 — 7-Phase Bootstrap Dry-Run & Path Check (`REQ-P4L-003`)
1. Run `sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --dry-run` (`exit 0`, phases `1..7` emitted).
2. Run `sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --path-check` (`exit 0`, `PATH_SUMMARY|script=bootstrap.shs|platform=linux|cpu=x86_64|...|status=PASS`).
3. Pass `--definitely-unknown-plan4-flag` and confirm exit `2`.

### Scenario 3 — Fail-Closed Rust Seed Rejection (`REQ-P4L-015`)
1. Create a temporary executable emitting `WARNING: this Rust-built Simple binary is a bootstrap seed only`.
2. Call `require_self_hosted` from `scripts/check/lib/require-self-hosted.shs` and verify `exit 2` with `ERROR — nothing was checked`.
