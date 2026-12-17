# Bug Report: `managed_cuda_selection_test_stale_llvm_index_config_2026_12_16`

- **ID**: `managed_cuda_selection_test_stale_llvm_index_config_2026_12_16`
- **Status**: `fixed`
- **Severity**: `P3`
- **Component**: `infrastructure.ci` (`work_kind`: `test`, `applicability`: `common`, `confidence`: `reviewed`)
- **Owner File**: `scripts/bootstrap/tests/managed-cuda-selection-test.shs`
- **Fix Commit (`IMPL_SHA`)**: `3c8cebbf33b5b7b4d9b7eb2bbc634e0c27ff3a6c`

## Root Cause

`scripts/bootstrap/tests/managed-cuda-selection-test.shs` executes under `set -eu` and extracts `build_binary` from `scripts/bootstrap/bootstrap-phase4-grouped.shs` and `scripts/bootstrap/bootstrap-provisional-phase3-phase4.shs` via `sed`, then invokes it inside a subshell. `bootstrap-phase4-grouped.shs` `build_binary` reads `$llvm_index_config`, `$phase4_profile`, `$phase4_suffix`, and calls `managed_optimization_flag` and `phase_namespace`, while `managed-cuda-selection-test.shs` did not define `llvm_index_config` (or the sibling typed index config variables) or `phase4_profile` / `phase4_suffix`. Under `set -u`, `build_binary` aborted with:

```text
bootstrap-phase4-grouped.function: line 7: llvm_index_config: unbound variable
```

leaving the argv capture file missing/empty and exiting `2`.

Additionally, `$scratch` created by `mktemp -d` lacked an exit `trap`, leaving temporary directories behind on failure or exit.

## Fix Summary

In `scripts/bootstrap/tests/managed-cuda-selection-test.shs` (`3c8cebbf33b5b7b4d9b7eb2bbc634e0c27ff3a6c`):

1. Added `trap 'rm -rf "$scratch"' EXIT INT TERM` right after `mktemp -d`.
2. Extracted `managed_optimization_flag` and `phase_namespace` alongside `build_binary` for `bootstrap-phase4-grouped.shs` and wrote `$scratch/phase4-llvm.config` (`phase=4`, `backend=llvm`, `target=default`, `variant_normalized_option_0=opt_level=2`).
3. Defined `llvm_index_config=phase4-llvm.config`, `cranelift_index_config=phase4-cranelift.config`, `phase3_llvm_index_config=phase3-llvm.config`, `phase3_cranelift_index_config=phase3-cranelift.config`, and `PHASE4_PROFILE=prod phase4_profile=prod phase4_suffix=` inside the `build_binary` subshell (`cd "$scratch"`).
4. Verified `$llvm_index_config` reaches the captured manifest argv via `managed_optimization_flag` by asserting `grep -Fxq -- --opt-level=standard "$CUDA_CAPTURE_ARGV"` for `bootstrap-phase4-grouped`. (Note: `bootstrap-phase4-grouped.shs` does not pass `$llvm_index_config` filename directly in manifest argv; it passes it to `managed_optimization_flag` to compute `--opt-level=standard`.)

## Verification & Regression Tests

- **Reproducer spec**: `test/01_unit/scripts/managed_cuda_selection_test_spec.spl` (1/1 `ok` via Stage-4 `rc-1.0.0-rc.71` `simple.exe run`; `simple.exe test` is currently blocked on Windows `rc.71` by `SIMPLE_MCDC_MODE=on` `invalid operands for <=` tracked in `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`).
- **Prevention spec**: `test/01_unit/scripts/bootstrap_schedule_test_fixture_vars_spec.spl` (2/2 `ok` via `simple.exe run`), verifying `llvm_index_config=`, `cranelift_index_config=`, `phase3_llvm_index_config=`, and `phase3_cranelift_index_config=` across all four schedule/runner test scripts (`managed-cuda-selection-test.shs`, `managed-task-schedule-test.shs`, `provisional-task-schedule-test.shs`, `phase3-go-end-test.shs`) plus a negative control on synthetic stale script text.
- **Direct shell script check**: `sh scripts/bootstrap/tests/managed-cuda-selection-test.shs` exited `0` (`PASS: both real callback argv preserve all three selections and hash-bound cache identity; replay and missing authority fail closed`).
- **Red/Green production mutations** on `scripts/bootstrap/tests/managed-cuda-selection-test.shs`:
  1. Removed `llvm_index_config=phase4-llvm.config`: `sh` exited `2`; `managed_cuda_selection_test_spec.spl` FAILED (`Expected 0, got 2`); `bootstrap_schedule_test_fixture_vars_spec.spl` FAILED (`missing fixture vars: [llvm_index_config]`).
  2. Changed `llvm_index_config=wrong.config`: `sh` exited `1`; `managed_cuda_selection_test_spec.spl` FAILED (`Expected 0, got 1`).
  3. Reverted to `llvm_index_config=phase4-llvm.config`: all checks returned GREEN (`0`, `1/1 ok`, `2/2 ok`).
