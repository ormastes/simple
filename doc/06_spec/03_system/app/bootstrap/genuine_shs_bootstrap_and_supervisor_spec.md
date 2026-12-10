# Genuine SHS Bootstrap, Seed Trust Anchor & SOSIX Supervisor — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [genuine_shs_bootstrap_and_supervisor_spec.spl](../../../../../test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl))
**Source SHA-256:** `82a6597a9a2e486f3c377c69e9284e46a40c524b89cb2abfa6da97c41715fc28`
**Requirements Covered:** `REQ-PRSB-008`, `REQ-PRSB-009`, `REQ-PRSB-010`, `NFR-PRSB-006`
**Plan, Architecture & Design:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) · [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md) · [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

## Purpose

System manual verifying external-trust-anchor seed validation for Phase 1 (`phase1.sh`, `phase1.bat`, `phase1.shs`), normalized bootstrap plan convergence across native and SHS entry points, two-root same-config fixed-point generation checks, SOSIX `ProcessSessionSupervisorV1` descendant reaping across POSIX and Windows backends, and clean-room post-Phase-1 interpreter prohibition.

## Audience

Bootstrap, CI/CD, SOSIX, and release engineers.

## Scope

Covers Phase 1 seed verification, P1–P7 plan normalization, two-root reproducibility rules, SOSIX process session supervision, `pure_simple_cli_v1`, and post-Phase-1 process-tree auditing.

## Assumptions and Preconditions

- [bootstrap_shs_contract_v1.spl](../../../../../src/lib/common/rt_hal/migration/bootstrap_shs_contract_v1.spl) and [process_session_v1.spl](../../../../../src/lib/nogc_async_mut/sosix/process_session_v1.spl) are present.

## Primary Workflow

1. Validate seed trust against an external host anchor, verify normalized phase plan parity across `phase1.sh`, `phase1.bat`, and `phase1.shs`, and verify two-root same-config convergence vs P3/P4 refusal.
2. Exercise POSIX `setsid` and Windows Job Object process session reaping receipts and verify clean-room process-tree rejection of `python3` and `sh -c`.

## Unsupported and Limitations

- Full multi-stage clean-machine rebuild convergence and Windows Job Object kernel execution remain gated on full bootstrap runners.

## Scenarios

- **External Trust Anchor, Plan Parity & Fixed Point (`REQ-PRSB-008`):** Valid anchor passes; wrong-arch and corrupted digests fail before launch; all three Phase 1 launchers yield matching `normalized_plan_key`; P3-vs-P4 comparison fails with `INCOMPATIBLE_GENERATION_CONFIG`.
- **SOSIX Supervisor & Clean-Room Audit (`REQ-PRSB-009`, `REQ-PRSB-010`, `NFR-PRSB-006`):** POSIX session reaps all 3 child/grandchild descendants on timeout (`REAPED_TIMEOUT`); surviving grandchild fails Windows Job Object check (`RUNAWAY_DESCENDANTS_SURVIVED`); `python3` and `sh -c` fail post-Phase-1 audit (`FORBIDDEN_INTERPRETER_POST_PHASE1`).

## Evidence Captures

```text
exec captures:
- trust_ok=SEED_TRUST_VERIFIED;bad_arch=SEED_WRONG_ARCH;bad_hash=SEED_CORRUPTED_DIGEST;plans_match=true;fp_ok=FIXED_POINT_CONVERGED;p3_vs_p4=INCOMPATIBLE_GENERATION_CONFIG;cli_has_shs=true
- lin_verdict=REAPED_TIMEOUT;lin_reaped=3;win_backend=windows_job_object;win_reason=RUNAWAY_DESCENDANTS_SURVIVED;clean_tree=PROCESS_TREE_CLEAN;dirty_tree=FORBIDDEN_INTERPRETER_POST_PHASE1;cli_dirty=FORBIDDEN_INTERPRETER_POST_PHASE1
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl`.

## Generation History

- `2026-12-10`: Authored genuine SHS bootstrap and SOSIX supervisor system manual (`AUTHORED`).
