# Separate-Artifact Effect Dual-Run & Dual-Baseline Release Gates — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [pure_simple_dual_effect_and_perf_gate_spec.spl](../../../../test/03_system/runtime/pure_simple_dual_effect_and_perf_gate_spec.spl))
**Source SHA-256:** `cac0db0bd8de241a36fa091aaf01c0983901e4eb5c4b8f9ca278899769d67e72`
**Requirements Covered:** `REQ-PRSB-011`, `REQ-PRSB-012`, `NFR-PRSB-004`, `NFR-PRSB-005`
**Plan, Architecture & Design:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) · [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md) · [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

## Purpose

System manual verifying separate-artifact host effect comparison (`read_only_file_view` descriptor pinning, `O_NOFOLLOW`, silent-no-write detection) and dual-baseline paired statistical/size release gates (`UCB95 <= 1.000`, Spy-off enforcement, inconclusive tie handling, and non-compensating failure).

## Audience

Runtime, OS/SOSIX, performance qualification, and release engineers.

## Scope

Covers separate-artifact OS effect comparison and paired dual-baseline speed, memory, and storage release gates.

## Assumptions and Preconditions

- [perf_memory_storage_gate_v1.spl](../../../../src/lib/common/rt_hal/migration/perf_memory_storage_gate_v1.spl) is present and valid.

## Primary Workflow

1. Compare baseline and candidate `read_only_file_view` external OS effects across separate artifact IDs, and exercise same-artifact, silent-no-write, and symlink-following negative controls.
2. Evaluate paired `UCB95 <= 1.000` speed/memory/storage gates against both frozen and last-accepted baselines under Spy-off and non-compensating suite aggregation.

## Unsupported and Limitations

- Machine-specific paired hardware benchmark campaigns require pinned target host runners per release tuple.

## Scenarios

- **Separate-Artifact Effect Dual-Run (`REQ-PRSB-011`):** Matching separate artifacts pass (`SEPARATE_ARTIFACT_EFFECTS_MATCH`); same-artifact checks fail (`SEPARATE_ARTIFACTS_REQUIRED`); mock silent writes fail (`SILENT_NO_WRITE_DETECTED`); symlink following fails (`NO_FOLLOW_VIOLATION`).
- **Dual-Baseline `UCB95 <= 1.000` & Non-Compensation (`REQ-PRSB-012`, `NFR-PRSB-004`, `NFR-PRSB-005`):** Candidate `<= 1.000` against both baselines passes; regression vs last accepted fails (`FAIL`); Spy enabled invalidates (`INVALIDATED`); noisy tie stays `INCONCLUSIVE`; faster speed cannot compensate for larger bundle bytes (`suite_blocked=FAIL`).

## Evidence Captures

```text
exec captures:
- match_ok=SEPARATE_ARTIFACT_EFFECTS_MATCH;same_art=SEPARATE_ARTIFACTS_REQUIRED;silent=SILENT_NO_WRITE_DETECTED;nofollow=NO_FOLLOW_VIOLATION
- speed_ok=PASS;speed_slow=FAIL;spy_bad=INVALIDATED;noisy=INCONCLUSIVE;size_ok=PASS;size_big=FAIL;suite_pass=PASS;suite_blocked=FAIL
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/runtime/pure_simple_dual_effect_and_perf_gate_spec.spl`.

## Generation History

- `2026-12-10`: Authored separate-artifact effect and dual-baseline perf gate system manual (`AUTHORED`).
