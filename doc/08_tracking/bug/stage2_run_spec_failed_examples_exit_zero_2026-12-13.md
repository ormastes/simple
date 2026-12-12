# Stage 2 `run` of a spec file exits 0 with FAILED examples

- **Severity:** P2 (fails open)
- **Status:** open
- **Found:** 2026-12-13, lane sub4-1214-close, Fable review of the copy-out close

## Symptom

The Stage 2 slim-core binary has no `test` command (`CORE-E-OPTIONAL-TOOL`), so
specs are run with `run`. A run whose example fails still exits 0:

| binary | command | rc | output |
|---|---|---|---|
| `stage2_d96a160` (sha256 `23f794da428d19c2...`) | `run <copy of interpreter_mut_param_copyout_direct_spec.spl>` with `k0=2` changed to `k0=7` | 0 | example 2 `FAILED: Expected ... k0=7, got ... k0=2` |

Log: `~/.claude/handover/sub4-20261213/direct_spec_s2_negative.log`.

The output also has no summary line, so a truncated or killed run can only be
caught by counting `... ok` lines against the declared examples.

## Impact

Any gate that judges a Stage 2 spec run by its exit status passes over failures.

## Related

- `native_sspec_four_failures_exit_zero_2026-09-29` (native-compiled spec executables)
- `phase2_native_sspec_failure_exit_status_2026-10-10` (native capsules)

The root cause may be shared; merge if so.

## Fix

The spec harness must exit non-zero when any example fails, and print a
`Results:` summary line, in the `run` lane as in `test`.
