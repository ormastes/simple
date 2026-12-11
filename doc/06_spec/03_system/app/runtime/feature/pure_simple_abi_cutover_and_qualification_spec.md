# Pure Simple M4-M5 ABI Cutover, Reproducibility & Cross-Host Qualification — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [pure_simple_abi_cutover_and_qualification_spec.spl](../../../../../../test/03_system/app/runtime/feature/pure_simple_abi_cutover_and_qualification_spec.spl))
**Source SHA-256:** `d89fb878d2a5a1cab68a625b217e539d80423269f39cf3d4ff13b801590004a1`
**Requirements Covered:** `REQ-PRSB-002`, `REQ-PRSB-005`, `REQ-PRSB-006`, `REQ-PRSB-007`, `NFR-PRSB-001`, `NFR-PRSB-003`
**Plan, Architecture & Design:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../../../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) · [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md) · [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

## Purpose

System manual verifying M4-M5 `v2-pure-simple` ABI cutover admission (`simple-v2-sdk-manifest/v1`), legacy `v1-legacy-rt` binary rejection and rollback readiness, two-root identical-configuration payload reproducibility (`simple-two-root-repro/v1`), and fail-closed cross-host `release/support.sdn` channel qualification (`simple-cross-host-qualification/v2`).

## Audience

Runtime, compiler backend, linker, and release engineers.

## Scope

Covers `v2-pure-simple` zero-`rt_*` SDK manifest validation, `v1-legacy-rt` rejection and rollback checks, two-root fixed-point convergence after stripping declared detached signature envelopes, P3-debug vs P4-release mismatch rejection, and `release/support.sdn` channel closure enforcement.

## Assumptions and Preconditions

- [support.sdn](../../../../../../release/support.sdn) is present and pins `x86_64-pc-windows-msvc` for `rc` and `x86_64-unknown-linux-gnu` for `stable`.
- Local Linux `aarch64` M4 and M5 receipts exist under [doc/08_tracking/evidence/](../../../../../08_tracking/evidence/).

## Primary Workflow

1. Validate zero-`rt_*` `v2-pure-simple` SDK manifests, reject `rt_*` dynamic lookups and `v1-legacy-rt` artifacts with `ERR_ABI_GENERATION_MISMATCH`, and confirm clean rollback readiness.
2. Evaluate two-root identical-configuration reproducibility after stripping only declared detached signing envelopes, and reject P3-debug vs P4-release or single-root comparisons.
3. Enforce `release/support.sdn` channel requirements so `rc` and `stable` cannot close on local `aarch64-unknown-linux-gnu` receipts alone while external runners remain `PENDING_EXTERNAL_HOST_RUNNER`.

## Unsupported and Limitations

- External hosted qualification on `x86_64-unknown-linux-gnu`, `x86_64-pc-windows-msvc`, and `aarch64-apple-darwin` remains `PENDING_EXTERNAL_HOST_RUNNER` until `.github/workflows/pure-simple-cross-host-qualification.yml` executes on those runners.

## Scenarios

- **Zero-`rt_*` Manifests & `v1-legacy-rt` Rejection (`REQ-PRSB-002`, `REQ-PRSB-005`, `NFR-PRSB-001`):** Clean `v2-pure-simple` manifest returns `V2_SDK_MANIFEST_VALID`; seeded `rt_legacy_probe` returns `RESIDUAL_LEGACY_RT_SYMBOL`; mixed `v1-legacy-rt` returns `ERR_ABI_GENERATION_MISMATCH: requires v2-pure-simple; rebuild package or select previous signed SDK`; M4 Linux `aarch64` ELF/archive scan receipt records `PASS`.
- **Two-Root Reproducible Payload (`REQ-PRSB-006`, `NFR-PRSB-003`):** Distinct `/tmp` roots with identical `-O2` `P4-release` config converge (`FIXED_POINT_CONVERGED`) after detached signature strip; P3-debug (`-O0`) vs P4-release (`-O2`) fails with `ERR_INVALID_FIXED_POINT_CONFIG_MISMATCH`; same-root comparison fails with `SAME_BUILD_ROOT`; M5 reproducibility receipt records `PASS`.
- **Cross-Host `release/support.sdn` Gate (`REQ-PRSB-007`):** Attempting to close `rc` or `stable` with only local `aarch64-unknown-linux-gnu` `LOCAL_PASS` fails with `ERR_REQUIRED_HOST_RECEIPT_MISSING`; supplying the required `x86_64-pc-windows-msvc` or `x86_64-unknown-linux-gnu` receipt yields `CHANNEL_QUALIFIED`.

## Evidence Captures

```text
exec captures:
- clean=V2_SDK_MANIFEST_VALID;leak=RESIDUAL_LEGACY_RT_SYMBOL;v1_m=ERR_ABI_GENERATION_MISMATCH;v1_reject=ERR_ABI_GENERATION_MISMATCH: requires v2-pure-simple; rebuild package or select previous signed SDK;dup=ERR_DUPLICATE_RUNTIME_INSTALL;rb=ABI_V2_ADMITTED_WITH_ROLLBACK_READY: current=1.0.0-rc2;rollback=1.0.0-rc1;m4_pass=true
- repro=FIXED_POINT_CONVERGED;cfg_err=ERR_INVALID_FIXED_POINT_CONFIG_MISMATCH;same_root=SAME_BUILD_ROOT;m5_pass=true
- policy_ok=true;rc_block=ERR_REQUIRED_HOST_RECEIPT_MISSING;stable_block=ERR_REQUIRED_HOST_RECEIPT_MISSING;rc_pass=CHANNEL_QUALIFIED:rc:required=x86_64-pc-windows-msvc;stable_pass=CHANNEL_QUALIFIED:stable:required=x86_64-unknown-linux-gnu;status_honest=true
```

## Verification and Troubleshooting

- Run `sh scripts/check/check-runtime-v2-abi-cutover.shs` and `sh scripts/check/check-two-root-reproducible-payload.shs`.
- Run `SIMPLE_SEED=/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple SSPEC_SEED_LANE_WORK=/tmp/sspec_lane_3 sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/runtime/feature/pure_simple_abi_cutover_and_qualification_spec.spl`.

## Generation History

- `2026-12-11`: Authored M4-M5 ABI cutover, two-root reproducibility, and cross-host qualification system manual (`AUTHORED`).
