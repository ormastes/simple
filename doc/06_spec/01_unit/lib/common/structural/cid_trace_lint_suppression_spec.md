# Unified 8-State Traceability & IFTR Lint Suppression — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [cid_trace_lint_suppression_spec.spl](../../../../../test/01_unit/lib/common/structural/cid_trace_lint_suppression_spec.spl))
**Source SHA-256:** `614c89c027f616fcabd4430523f8eea6c02678ebf0a1bf2b9afe63fa4c7b4dbe`
**Requirements Covered:** `REQ-CID-011`, `REQ-CID-012`
**Plan, Architecture & Design:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../../../../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md) · [conceptual_interface_sdn_sspec_help_config_carbon_v1.md](../../../../04_architecture/conceptual_interface_sdn_sspec_help_config_carbon_v1.md) · [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](../../../../05_design/conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

## Purpose

Documents the unified 8-state verification rollup, all ten `IFTR001..IFTR010` traceability rules, scoped `@allow` waiver isolation and expiry checking, and compiler lint registry registration.

## Audience

Traceability, lint policy, and SPipe verification engineers on `release/1.0.0`.

## Scope

Covers `cid_rollup_verification_states_v1`, `cid_parse_allow_line_v1`, `cid_evaluate_traceability_v1`, `cid_encode_trace_report_sdn_v1`, `map_lint_code_to_config_name`, and `profile_default_levels`.

## Assumptions and Preconditions

- Lint codes `IFTR001..IFTR010` are registered in `src/compiler/90.tools/lint/_LintMain/config_and_model.spl` at default `warn` severity.

## Primary Workflow

1. Roll up heterogeneous verification states and assert `Planned` / `Stale` never promote `Verified`.
2. Evaluate active vs expired `@allow` suppressions and query the compiler lint registry for `IFTR001`, `IFTR003`, and `IFTR010`.

## Unsupported and Limitations

- Tests standalone `cid_trace_verify_v1` evaluation and compiler lint configuration mappings directly.

## Scenarios

- **8-State Verification Rollup (`REQ-CID-011`):** Ensures `Verified + Planned` resolves to `planned` and `Verified + Stale` resolves to `stale`.
- **IFTR Evaluation & Scoped Suppression (`REQ-CID-012`):** Isolates one active waiver (`sup_cnt=1`), flags missing concepts (`IFTR001`), and flags expired waivers (`IFTR010`).
- **Compiler Lint Registry (`REQ-CID-012`):** Verifies canonical snake_case lint names and `warn` default under `Strict`.

## Evidence Captures

```text
exec captures:
- vp=planned;vs=stale;vv=verified;sp=pending
- sup_cnt=1;iftr001=true;iftr010=true;has_sdn=true
- c1=interface_missing_concept;c3=interface_missing_help;c10=interface_invalid_suppression;lvl=warn
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/01_unit/lib/common/structural/cid_trace_lint_suppression_spec.spl`.

## Generation History

- `2026-12-10`: Authored unit manual (`AUTHORED`).