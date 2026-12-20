# P4 `final5`: `unresolved method call: is_err (receiver kind result)` and `invalid operands for <` / `<=`

- **Date:** 2026-12-04
- **Status:** already fixed in source on `release/1.0.0`. The fixes are not yet verified on a P4 binary. This change adds regression pins only and makes no compiler change.
- **Seen on:** the diagnostic Phase 4 binary `/home/yoon/dev/p4-lane-20261130/handlink/final5/rel/simple`:
  - exe sha256 `ca27041c…`
  - `lib/libsimple-compiler.so` sha256 `912fea51…`, mtime 2026-12-01 13:56
  - source: `doc/03_plan/agent_tasks/orchestrator_native_qual_diag_20261204.md`, findings F6 and the `linux_service_native_identity_v3` row
- **Owning code:** `src/compiler/70.backend/backend/interpreter_control.spl` (method fallback) and `src/compiler/70.backend/backend/interpreter_run_abi.spl` (extern arms).

## 1. `unresolved method call: is_err (receiver kind result)`

Seen at `test/03_system/tools/linux_service_native_identity_v3_spec.spl:90:8`, where `val available = service_identity_pair_available_v3()` (`-> Result<(), text>`) is followed by `if available.is_err():`.

**Root cause.** The interpreter's unresolved-method fallback (`interpreter_control.spl:1137-1155`) had no arm for a boxed `Value.Result`.
- Without the arm, `is_err` fell through to the `Type::method` lookup.
- The receiver's `type_name()` is `"result"` (`src/compiler/00.common/runtime_value_v1.spl:124`), so the lookup tried `result::is_err`.
- That lookup misses and raises the only emitter of this message, `interpreter_control.spl:1191`.

**Fix.** The `case Value.Result(ok, err)` arm was added by #13468 (`cbae7cd3198`, merged 2026-12-02 02:28 +0900). It answers `is_ok`, `is_err`, `unwrap`, `unwrap_err` and `unwrap_or`.

**Evidence that `final5` predates the fix:**
- `git show cbae7cd3198^:…/interpreter_control.spl | grep -c 'case "is_err"'` gives `0`.
- `final5`'s `libsimple-compiler.so` holds 0 copies of the arm's string `unwrap_err of Ok`.
- The same root cause produced final6's `is_ok (receiver kind result)`.

**Regression pins.** These are in `test/01_unit/compiler/backend/native_interpreter_gaps_spec.spl`, under "native interpreter: Result queries".
- New positive case: the `:90` shape. A `-> Result<(), text>` helper returns `Ok(())` or `Err(..)`, the result is bound by `val`, then `is_err` / `is_ok` / `unwrap_err` run inside `if`. Expected `int:11`.
- New negative case: `a.frobnicate()` on a Result must still fail with `unresolved method call: frobnicate (receiver kind result)`. The new `gap_err` helper checks the exact message, so an unrelated failure does not satisfy the case.

## 2. `invalid operands for <=` / `<` before the first `describe`

Seen in `test/01_unit/app/orchestrator/host_identity_v1_spec.spl` (`<=`), in `server_ssh_v1_spec.spl` (`<`), and in 10 `host_identity_*` inventory specs.

**`<=`: verified cause.**
- The module constant `val identity_linux_pid_v1: i32 = … getpid()` (`src/lib/nogc_sync_mut/io/host_identity_store_linux_v1.spl:224`) resolves to `io_runtime.getpid`.
- `io_runtime.getpid` calls `rt_getpid()`. `final5` had no `rt_getpid` interpreter arm, so the call returned nil.
- `if pid <= 0` (`src/lib/nogc_sync_mut/io_runtime.spl:569`) then compared nil.
- This is the cause already recorded in `p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`.

**`<=` fix, now on `release/1.0.0`:**
- #13657 (`c434c91fa8a`) binds `rt_getpid`.
- `0672fac55db` also binds the libc `getpid` extern.
- Both live at `interpreter_run_abi.spl:890` (`if name == "rt_getpid" or name == "getpid"`).
- `final5`'s lib holds 0 copies of `rt_getpid takes no arguments`.

**`<`: consistent with the same class, not proven.**
- `server_ssh_v1`'s import closure holds the same `host_identity_store_linux_v1` module constant, which is the only call-initialised module `val` in its direct closure.
- The `<` spelling matches `if value < 0` in `io_runtime.time_now_unix_micros` (`io_runtime.spl:577`).
- That function's extern `rt_time_now_unix_micros` was bound by `6ec164bee1d`, which is on `release/1.0.0`. `final5`'s lib holds 0 copies of its arm string.
- The exact compare site was not traced on `final5`.

**Regression pins (existing, green):**
- "native interpreter: libc getpid extern"
- the `rt_getpid` / `rt_process_is_running` case

## Evidence (seed-hosted, DIAGNOSTIC)

The specs run the release-source pure-Simple interpreter (`InterpreterBackendImpl` over a parsed and lowered module). The Rust seed only hosts it. Neither result is a P4 run.

| run | binary | result |
|---|---|---|
| green (this worktree) | `/home/yoon/dev/simple/bin/local/simple`, Rust seed, sha256 `1d9d1ae141b9cf55…` | 60 examples, 59 passed. All Result-query and getpid cases pass. |
| red (Result arm's `is_ok`/`is_err` lines removed, then restored) | same | 57 passed, 3 failed. Both positive Result cases fail with `err`; the negative case still passes. |

The single failure in both runs is the existing "class object method fallback" case (`expected err to equal int:15`). It does not touch the code or helpers this change adds.

## Remaining

Re-run the `linux_service_native_identity_v3`, `host_identity_*` and `server_ssh_v1` specs on a clean P4 binary built from `release/1.0.0` at or after `0672fac55db`.
