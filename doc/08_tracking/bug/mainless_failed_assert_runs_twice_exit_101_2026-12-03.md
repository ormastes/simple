# A main-less script with a failed `assert` runs twice and exits 101

- **Filed:** 2026-12-03
- **Severity:** P1 (side effects before the failure happen twice)
- **Status:** FIXED 2026-12-03 (Rust seed; branch
  `work/fix-interp-rerun-and-mir-test-20261203` on `release/1.0.0`)
- **Found as:** the "side observation" of
  `jit_error_paths_diverge_from_interpreter_2026-12-03.md`.
- **Same class as:** `no_main_runtime_error_reruns_on_interpreter_2026-11-13.md`,
  which closed the `Err` path and left the panic path open.

## Symptom

```simple
print("start")
assert 1 == 2
print("end")
```

Seed built from `2effdab6ce2` (`cargo build --release --bin simple`; the
`release` profile unwinds):

| run | stdout | exit |
|---|---|---|
| `simple run a.spl` (default) | `start`, `start` | 101 |
| `SIMPLE_EXECUTION_MODE=interpret SIMPLE_NO_JIT=1 simple run a.spl` | `start` | 101 |
| same script inside `fn main` (interpreter) | `start` | 1 |

The default run's stderr carried
`[INFO] JIT panicked, falling back to interpreter: Assertion violation: condition failed`
and then `fatal: interpreter crashed: Assertion violation: condition failed`.
A `release-opt`/`bootstrap` seed (`panic = "abort"`) prints `start` once and
dies with 134, which is why the deployed seed does not show the double run.

## Root cause (two defects)

1. **Exit 101.** The module-level statement loop
   (`evaluate_module_items`, `compiler/src/interpreter_eval.rs`) handled a
   false `Node::Assert` with a Rust `panic!`. Every other executor
   (`exec_node`, the block-closure executors) returns
   `assert_stmt_failure(..)`, an ordinary `CompileError`. The panic was caught
   by `run_file_with_args` in `driver/src/cli/basic.rs` and reported as an
   interpreter crash, exit 101.
2. **Double run.** No JIT ran anything. A main-less script on the default lane
   is run on the interpreter by the `jit-bail:no-main-fn` arm of
   `run_file_jit_inner` (`driver/src/exec_core.rs`). The dispatcher wrapped
   that whole attempt in `catch_unwind` and its panic arm always called
   `run_file_interpreted_with_args`, so a panic raised after the program had
   started ran the program a second time. `JitRunError::AlreadyExecuted`
   (2026-11-13) covers only a returned `Err`.

## Fix

1. The module-level `assert` returns `assert_stmt_failure(..)`: same text and
   code (`assertion failed: condition evaluated to false`) as in a `fn` body,
   exit 1, no panic.
2. `guarded_jit_attempt` replaces the bare `catch_unwind` in
   `ExecCore::run_file_with_args`. `run_file_jit_inner` calls
   `mark_program_started()` immediately before the two places the program
   itself begins to run (the no-main interpreter run and `em.execute("main")`).
   A panic after that mark is resumed to the caller instead of being handed to
   the interpreter fallback; a panic before it (a JIT compile-side panic, none
   of the program ran) still falls back as before.

After the fix (seed rebuilt from the fix commit) both main-less runs above
print `start` once, report
`error: semantic: a.spl:2:1: assertion failed: condition evaluated to false`,
and exit 1. The `fn main` form on the default JIT lane still aborts with 134;
that is case 4 of `jit_error_paths_diverge_from_interpreter_2026-12-03.md`.

## Tests

`driver/src/exec_core.rs` (`cargo test --release -p simple-driver --lib -- exec_core::`, 47 passed):

- `no_main_failed_assert_runs_once_and_is_an_error`: side-effect file holds
  one line and the run returns the assert error, on the default lane and on
  the interpreted lane. Red before the fix (the second run's panic escaped).
- `jit_attempt_panic_after_program_start_is_not_recoverable`: an injected
  panic after `mark_program_started()` propagates; one before it is returned
  for the fallback. Red before the fix. Needed because fix 1 removes the only
  known panic that reached the arm.

## Not changed (scope)

- `let mut exit_code = exit_code?;` after `em.execute("main", ..)` still maps
  an `Err` to `Unsupported` (fallback). Today `execute` returns `Err` only
  before `main` is entered (`UnknownFunction`, unsupported arity). If the JIT
  error-path work (`jit_error_paths_diverge_from_interpreter_2026-12-03`)
  makes a trap inside `main` return `Err`, that `Err` must become
  `JitRunError::AlreadyExecuted`, or the program will run twice again.
- The non-boolean module-level `assert` condition is still a type error; the
  `fn`-body executors use truthiness (`is_condition_present`). Not unified
  here.
- JIT trap code is untouched (owned by `work/jit-error-paths-parity-20261203`).
- The pure-Simple interpreter was not examined.

## Update 2026-12-04

Re-checked with the JIT script entry default-on: a mainless failed `assert`
synthesizes `main` and runs on the Cranelift JIT, printing `start` once and
exiting 1 via `simple_contract_check` (`assertion failed: Assertion violation
in function 'main': contract condition failed`; covered by
`driver/tests/jit_script_entry_default.rs::mainless_failed_assert_runs_once_and_exits_one_on_default_jit`,
while `jit_error_paths_parity` covers `fn main` `assert` parity, 76 cases
pass). Does not block default-on. Because the JIT contract check exits the
process via `std::process::exit(1)`, the in-process `--lib` unit test
`exec_core::execution_mode_validation_tests::no_main_failed_assert_runs_once_and_is_an_error`
pins `SIMPLE_JIT_SCRIPT_ENTRY=0` to continue covering the `jit-bail:no-main-fn`
interpreter arm.
