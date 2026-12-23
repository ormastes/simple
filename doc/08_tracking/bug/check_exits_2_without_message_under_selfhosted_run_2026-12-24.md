# `check` ends with exit 2 and no message under `run` of a self-hosted compiler

- Status: verification_pending
- Severity: P1
- Found by: lane l1, 2026-12-24, linux_aarch64, Stage 2 `e5941fe64de1` built from `52511d7e419`

## Symptom

    <stage2> run src/app/check/main.spl hi.spl

All 441 modules are lowered, then the process ends with exit 2. It prints no check result and no reason.
`simple check` starts the same program in a worker (`src/app/cli/check_entry.spl`).

## Cause

1. The self-hosted interpreter has no memory scopes. `interpreter_run_abi.spl:3960` always answers false to
   `rt_transient_array_scope_begin`, `_pause` and `_end`. A probe under `run` of Stage 2 printed false for all three.
   The seed printed true for all three.
2. `src/app/check/main.spl` took a false begin for a broken scope, set its poisoned flag, and `main` returned 2 after the
   first file without a word. That is read from the source; the log of the run shows only the exit code.

## Fix (`725739fa879`)

- A false answer to the first begin of the process means that the runtime has no scopes. The checker then goes on without
  one: it does not pause, promote or end anything.
- A false begin after a true one, or a failing pause, promotion or end, still stops the checker with exit 2. Stderr now
  names the file and the reason, in the text mode and in `--json`.
- The interpreter still answers false. A true answer could be taken as leave to free memory.

Limit: a native begin also answers false if the caller already holds a scope. The checker then uses that outer scope and
opens none of its own. No caller in the source does this.

## Tests

| spec | with the fix | without it |
|---|---|---|
| `test/01_unit/app/check/check_without_scope_support_spec.spl` | 2 of 2 pass | 2 of 2 fail (every false begin stops) |
| `test/01_unit/app/check/check_scope_failure_message_spec.spl` | 3 of 3 pass | 3 of 3 fail (a later false begin is accepted) |

Both were run with the seed in interpreter mode. `test/native_check_scope_failure/main.spl`, run with the seed, shows the
message on stderr and exit 2 from the real `main`.

## Open

The reproducer on a self-hosted compiler:

    SIMPLE_LIB=src <stage2> run test/01_unit/app/check/check_without_scope_support_spec.spl
