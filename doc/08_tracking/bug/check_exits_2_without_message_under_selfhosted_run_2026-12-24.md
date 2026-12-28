# `check` ends with exit 2 and no message under `run` of a self-hosted compiler

- Status: closed (verified 2026-12-29 on admitted Stage-2 `7c03b4d0...`)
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

## Known limits

- A native begin can also answer false on the first call: the caller already holds a scope (no caller in the source does
  this), the id counter is used up or the raw scope does not begin (`rt_transient_array_scope_begin` in
  `src/compiler_rust/runtime/src/value/collections.rs`), or an aborted scope left objects behind (`core_memory.spl`). The
  checker then goes on without its own scope. It frees nothing and only uses more memory.
- With `--json` the stop message on stderr is plain text, while the other events there are JSON lines.
- In the message spec, example 2 depends on the state that example 1 leaves.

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

Expected: exit 0 and `executed=2 passed=2 failed=0`. Then one real check: `<stage2> run src/app/check/main.spl
test/fixtures/app/check/check_transient_valid.spl`, exit 0 and "Semantic check passed". 
Both were run once on Stage 2 `e5941fe64de1` on 2026-12-24 and gave no verdict. They stop at `sspec_source.spl:34`, because
that compiler gives empty elements in a text loop (`selfhosted_run_for_in_text_yields_empty_elements_2026-12-23`). The real
check did get past the false begin. The next run needs a compiler whose own source has both `96a9f450df2` and `725739fa879`.
Details: `doc/08_tracking/evidence/vpclean_l1_checkclose_2026-12-24.md`.
