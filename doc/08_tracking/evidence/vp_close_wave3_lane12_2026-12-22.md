# Wave 3 Lane 12 — Verification-Pending Bug Closure Evidence (2026-12-22)

- **Lane:** `wave3-lane12`
- **Base commit:** `6bbfd89f48ad991f0c37ad859fe5e0fd295b7fb2` (`origin/release/1.0.0`, post-`#19653`)
- **Host:** `linux_aarch64`
- **Rust seed:** `bin/simple`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11` (`--mode=interpreter`)
- **Self-hosted probe binary:** `rc-1.0.0-rc.78` `linux-aarch64` (`bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`, predates PR `#19650` / `98869126fbf`)

## Summary

| Bug ID | Severity | Disposition | Result |
|---|---|---|---|
| `seed_std_epoch_micros_declared_i32_2026-12-22` | P1 | `closed` (`fixed`) | Reproducer 3/3 PASS + new prevention spec 3/3 PASS (`--mode=interpreter`) |
| `native_closure_walks_bind_dotted_imports_differently_2026_10_20` | P2 | `verification_pending` (held) | `required_bare_imports_spec.spl` 2/2 PASS; `closure_walk_parity_spec.spl` timed out at 120s (`rc=124`) |
| `selfhosted_nested_fn_self_call_unresolved_2026-12-22` | P2 | `verification_pending` (held) | `nested_fn_self_call_spec.spl` 14/14 PASS (`--mode=interpreter`); `rc.78` Cranelift AOT probe reproduces pre-fix `unresolved name: fact` (`rc=1`) |

## Detailed Verification

### 1. `seed_std_epoch_micros_declared_i32_2026-12-22` (P1, `common`) — CLOSED

- **Fix commit:** `5f15d53576d` (`fix(std): declare epoch microseconds i64 in the seed std`, already on `release/1.0.0`).
- **Root owners:**
  - `src/compiler_rust/lib/std/src/host/async_nogc_mut/datetime.spl` (`rt_time_now_unix_micros`, `rt_timestamp_*`, `Duration.total_microseconds`, `DateTime.timestamp`, `DateTime.from_timestamp` all `i64`)
  - `src/compiler_rust/lib/std/src/tooling/time_utils.spl` (`rt_time_now_unix_micros`, `rt_timestamp_get_*` all `i64`)
- **Reproducer:** `test/01_unit/lib/host/seed_std_datetime_epoch_width_spec.spl`
  - Command: `SIMPLE_LIB=src bin/simple test test/01_unit/lib/host/seed_std_datetime_epoch_width_spec.spl --mode=interpreter`
  - Verdict: `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- **Prevention (added in this lane):** `test/01_unit/lib/host/seed_std_datetime_epoch_width_prevention_spec.spl`
  - Covers post-Y2038 timestamp round-trip (`2050-6-15 8:30:45.123456`, exceeding `i32` max seconds), 64-bit `Duration.total_microseconds()` (`2592005000042` us, using positional args `Duration.new(30, 0, 0, 5, 0, 42)`), and source guards verifying `i64` extern declarations in both `datetime.spl` and `tooling/time_utils.spl`.
  - Command: `SIMPLE_LIB=src bin/simple test test/01_unit/lib/host/seed_std_datetime_epoch_width_prevention_spec.spl --mode=interpreter`
  - Verdict: `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- **Note:** As recorded in the bug doc, `datetime.spl` does not lower on compiled lanes due to a pre-existing unrelated type mismatch; the seed interpreter is the supported verification route for this bug.

### 2. `native_closure_walks_bind_dotted_imports_differently_2026_10_20` (P2, `common`) — HELD

- `test/01_unit/compiler/driver/required_bare_imports_spec.spl` (`--mode=interpreter`): `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`). (Note: earlier triage note referenced `test/01_unit/compiler/bootstrap/required_bare_imports_spec.spl`, which does not exist.)
- `test/01_unit/compiler/bootstrap/closure_walk_parity_spec.spl` (`--mode=interpreter`, `timeout 120`, `MemoryMax=4G`): timed out (`rc=124`).
- Held at `verification_pending` until `closure_walk_parity_spec.spl` completes cleanly.

### 3. `selfhosted_nested_fn_self_call_unresolved_2026-12-22` (P2, `stage=stage2`) — HELD

- `test/01_unit/compiler/mir/nested_fn_self_call_spec.spl` (`--mode=interpreter`): `outcome=OK declared>=14 executed=14 passed=14 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`).
- Compact `fact(5)` Cranelift AOT probe (`compile --format=native --backend=cranelift`) on `rc-1.0.0-rc.78` `linux-aarch64` (`bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`):
  - Failed in phase 3 (HIR lowering) with `HIR lowering error: unresolved name: fact` (`rc=1`).
  - Expected because `rc.78` predates PR `#19650` (`98869126fbf`).
- Held at `verification_pending` until a post-`#19650` self-hosted Stage 2/4 binary is available to verify the fix natively.
