# Genuine SHS Bootstrap, Seed Trust Anchor & SOSIX Supervisor — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [genuine_shs_bootstrap_and_supervisor_spec.spl](../../../../../test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl))
**Source SHA-256:** `994f40f82c1baab19bfd2c4bcfc687a3744b80839bd0af99a8ede526343c24ac`
**Requirements Covered:** `REQ-PRSB-008`, `REQ-PRSB-009`, `REQ-PRSB-010`, `NFR-PRSB-006`
**Plan, Architecture & Design:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) · [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md) · [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

## Purpose

System manual verifying external-trust-anchor seed validation for Phase 1 (`phase1.sh`, `phase1.bat`, `phase1.shs`), normalized bootstrap plan convergence across native and SHS entry points, two-root same-config fixed-point generation checks, SOSIX `ProcessSessionSupervisorV1` descendant reaping across POSIX and Windows backends, `bootstrap-session-exec.c` exit-125 session contract parity via `session_supervisor_v1`, `pure_simple_cli_v1` CLI flags, and clean-room post-Phase-1 interpreter prohibition.

## Audience

Bootstrap, CI/CD, SOSIX, and release engineers.

## Scope

Covers Phase 1 seed verification, P1–P7 plan normalization, two-root reproducibility rules, SOSIX process session supervision, `session_supervisor_v1`, `pure_simple_cli_v1` (`--plan`, `--audit-process-tree`, `--supervise-validate`, `--authority-plan`, `--hello-sanity-plan`), and post-Phase-1 process-tree auditing.

## Assumptions and Preconditions

- [bootstrap_shs_contract_v1.spl](../../../../../src/lib/common/rt_hal/migration/bootstrap_shs_contract_v1.spl), [process_session_v1.spl](../../../../../src/lib/nogc_async_mut/sosix/process_session_v1.spl), [session_supervisor_v1.spl](../../../../../src/app/bootstrap_builder/session_supervisor_v1.spl), and [pure_simple_cli_v1.spl](../../../../../src/app/bootstrap_builder/pure_simple_cli_v1.spl) are present.

## Primary Workflow

1. Validate seed trust against an external host anchor, verify normalized phase plan parity across `phase1.sh`, `phase1.bat`, and `phase1.shs`, and verify two-root same-config convergence vs P3/P4 refusal.
2. Exercise POSIX `setsid` and Windows Job Object process session reaping receipts and verify clean-room process-tree rejection of `python3` and `sh -c`.
3. Validate `bootstrap-session-exec.c` exit-125 missing/unexpected session contract parity, output byte-limit and whole-tree RSS enforcement, exact exit-code 37 propagation, and `pure_simple_cli_v1` `--supervise-validate`, `--authority-plan`, and `--hello-sanity-plan` commands.

## Unsupported and Limitations

- Full multi-stage clean-machine rebuild convergence and Windows Job Object kernel execution remain gated on full bootstrap runners.

## Scenarios

- **External Trust Anchor, Plan Parity & Fixed Point (`REQ-PRSB-008`):** Valid anchor passes; wrong-arch and corrupted digests fail before launch; all three Phase 1 launchers yield matching `normalized_plan_key`; P3-vs-P4 comparison fails with `INCOMPATIBLE_GENERATION_CONFIG`.
- **SOSIX Supervisor & Clean-Room Audit (`REQ-PRSB-009`, `REQ-PRSB-010`, `NFR-PRSB-006`):** POSIX session reaps all 3 child/grandchild descendants on timeout (`REAPED_TIMEOUT`); surviving grandchild fails Windows Job Object check (`RUNAWAY_DESCENDANTS_SURVIVED`); `python3` and `sh -c` fail post-Phase-1 audit (`FORBIDDEN_INTERPRETER_POST_PHASE1`).
- **Session Contract Parity & CLI Supervisor/Authority/Hello Plans (`REQ-PRSB-009`, `REQ-PRSB-010`):** Missing or mismatched session contracts exit `125` matching `bootstrap-session-exec.c`; output byte-limit violations report `OUTPUT_EXCEEDED_BUDGET`; whole-tree RSS cap violations exit `137`; non-zero exit code `37` propagates cleanly; `--supervise-validate`, `--authority-plan`, and `--hello-sanity-plan` emit valid structured plans.

## Evidence Captures

```text
exec captures:
- trust_ok=SEED_TRUST_VERIFIED;bad_arch=SEED_WRONG_ARCH;bad_hash=SEED_CORRUPTED_DIGEST;plans_match=true;fp_ok=FIXED_POINT_CONVERGED;p3_vs_p4=INCOMPATIBLE_GENERATION_CONFIG;cli_has_shs=true
- lin_verdict=REAPED_TIMEOUT;lin_reaped=3;win_backend=windows_job_object;win_reason=RUNAWAY_DESCENDANTS_SURVIVED;clean_tree=PROCESS_TREE_CLEAN;dirty_tree=FORBIDDEN_INTERPRETER_POST_PHASE1;cli_dirty=FORBIDDEN_INTERPRETER_POST_PHASE1
- missing_rc=125;sid_rc=125;out_reason=OUTPUT_EXCEEDED_BUDGET;rss_rc=137;prop_rc=37;cli_sup_ok=true;cli_auth_ok=true;cli_hello_ok=true
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl`.
- Run `sh scripts/check/check-session-supervisor-parity.shs` for live Linux `setsid` + `bootstrap-session-exec.c` + clean-room `shs 0.2` parity verification.

## Generation History

- `2026-12-10`: Authored genuine SHS bootstrap and SOSIX supervisor system manual (`AUTHORED`).
- `2026-12-11`: Extended manual and mirror for `session_supervisor_v1` parity, output/RSS enforcement, and `--supervise-validate` / `--authority-plan` / `--hello-sanity-plan` CLI flows (`AUTHORED`).
