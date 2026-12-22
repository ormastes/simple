# Wave 3 Lane 28 Evidence — `bootstrap_portability_k1_static_gate_drift_2026_10_12`

- **Date:** 2026-12-23
- **Bug:** `bootstrap_portability_k1_static_gate_drift_2026_10_12` (P2, `common` / `infrastructure.ci` / `reviewed`)
- **Base `origin/release/1.0.0` SHA:** `fd4683d9f0f93c08a128f042a1427e4676006fa0`
- **Host:** Linux `aarch64`
- **Closure Policy:** `allowed_common_global`

## Mechanical Drift Fixes Applied

1. **`test/01_unit/scripts/bootstrap_stage3_config_knobs_test.shs`:**
   - Added negative checks verifying `stage3_file_workers=0` (from config or env) is refused when `SIMPLE_ALLOW_PHASED_DEBUG_BUILD` is not `1` (`scripts/bootstrap/bootstrap-jobs.shs:88-92`).
   - Passed `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` on the 4 assertions exercising the debug-only `0` opt-out.
2. **`scripts/check/check-bootstrap-portability.shs:239-251`:**
   - Updated 8 stale `error=...` greps to `fail_smoke ...` to match the refactored `fail_smoke()` helper in `scripts/check/check-bootstrap-essential-tools-smoke.shs`.
3. **`scripts/check/check-bootstrap-portability.shs:1106-1107`:**
   - Updated `[ "$status" -eq 0 ]` / `[ -s "$out" ]` greps to `[ "$status" -ne 0 ]` / `[ ! -s "$out" ]` to match `scripts/check/check-native-option-try-target-fail.shs:72,77`.

## Verification Results

- `sh test/01_unit/scripts/bootstrap_stage3_config_knobs_test.shs`: **PASS** (`49 check(s)`).
- `sh test/01_unit/scripts/bootstrap_k1_policy_selection_test.shs`: **PASS** (`source-derived K1 selection, alternate, drift, missing/duplicate keys, and missing manifest`).
- `sh scripts/check/check-bootstrap-portability.shs </dev/null`: **PASS** (`Bootstrap portability contract PASS`, `PORT_RC=0` across all 1,441 lines).
- `test/01_unit/scripts/bootstrap_k1_policy_selection_spec.spl --mode=interpreter` (tip seed `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`): **1/1 PASS**.
- `test/01_unit/scripts/bootstrap_portability_contract_spec.spl --mode=interpreter` (tip seed `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`): **2/2 PASS**.

## Close Evidence Mapping

- `reproducer=test/01_unit/scripts/bootstrap_k1_policy_selection_spec.spl`
- `prevention=test/01_unit/scripts/bootstrap_portability_contract_spec.spl`
