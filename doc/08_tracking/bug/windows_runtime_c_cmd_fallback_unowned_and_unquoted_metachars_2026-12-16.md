# Windows runtime-cc cmd.exe fallback: no tree ownership, unquoted metacharacters (P3, closed)

Status: CLOSED

Facts from review of PR #17726, `src/compiler/70.backend/backend/runtime_c_compile_pool_v1.spl`:

- (a) When `process_spawn_redirected` is refused (`:127-132`), the `cmd.exe` fallback returns `tree_owned=false`
  (`:140`, `:204`). On Windows it runs through `process_spawn_async` only: `process_kill_tree_support` and
  `process_spawn_session` both return Err there (`process_ops.spl:3728-3729`, `:3749-3750`). So the child has
  no Job-object process-tree ownership, and a kill reaches only the direct child (`:150-151`).
  Not verified: whether the fallback also bypasses the redirected admission guard and quarantine in
  `windows_redirected_process.spl`.
- (b) `_shell_quote_cmd_v1` (`:26-29`) quotes only empty, space or `"` args, so `& | ^ % ( )` stay unquoted.
  It escapes an embedded `"` as `\"`, which cmd does not honor.
- (c) The `/d` (AutoRun disable) switch was dropped because the 2-arg encoder branch (`cmd /S /c "payload"`,
  `:46`) cannot keep it.

(a) and (b) predate #17726. The fallback was already reached before #17726, but the compiler never ran
(`8354382cca8`); #17726 made the fallback functional.

Related: `windows_runtime_c_cmd_fallback_quoting_hides_compiler_error_2026-12-16` (P2, open) is a different
defect. Its `/d /s /c` citations are now stale, and #17726 appears to fix it.

## Resolution (2026-12-17, `3531bf4dbdf597000902b1596b68fe3578c97c19`)

- **(a) Windows owned spawn fail-closed:** `src/compiler/70.backend/backend/runtime_c_compile_pool_v1.spl` now calls `windows_redirected_spawn_checked_with_memory(cc, argv, log_path, log_path + ".err", 300000, 1048576, 0)` on Windows and fails closed via `runtime_c_windows_redirected_refusal_policy_v1(reason)` (`(-1, false, ...)`), never falling through to unowned `process_spawn_async("cmd.exe", ...)`. `runtime_c_run_parallel_jobs_v1` propagates the refusal reason in its error message.
- **(b) Complete cmd metacharacter quoting & unsafe char fail-closed:** `_cmd_arg_has_unsafe_char_v1` rejects `"`, `%`, `\r`, `\n` (returning `("", [])` fail-closed from `runtime_c_shell_invocation_for_v1`, and failing closed in `_runtime_c_spawn_job_detail_v1` when `shell_bin == ""`). `_cmd_arg_needs_quotes_v1` wraps empty args and args containing `" "`, `"\t"`, `"&"`, `"|"`, `"^"`, `"("`, `")"`, `"<"`, `">"`, `";"`, `","`, `"="`, or `"!"` in `"..."` without invalid `\"` escaping.
- **(c) `/D` AutoRun disable in C shell encoder:** `win_cmd_build_shell_line` in `src/runtime/platform/windows_command_line_private.h` emits `" /D /S "` instead of `" /S "`, and `win_cmd_build_line` accepts 3-arg `("cmd.exe", ["/D", "/c", payload])` via `win_cmd_is_autorun_switch`.

## Verification

- `clang` C runtime selfcheck (`src/runtime/test/rt_windows_command_line_quoting_selfcheck.c`): `PASS: 123 check(s), 0 failure(s)` (including `/D /S` checks for 2-arg `/c`, 3-arg `/D /c`, and 3-arg `-d /C`).
- Stage-4 binary `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe` (`rc.71`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`) `simple.exe run`:
  - `test/01_unit/compiler/backend/runtime_c_cmd_fallback_quoting_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/backend/runtime_c_cmd_fallback_live_capture_prevention_spec.spl`: 1/1 PASS
  - `test/01_unit/compiler/backend/runtime_c_cmd_fallback_metachar_and_ownership_spec.spl`: 5/5 PASS
  - `test/01_unit/compiler/backend/runtime_c_windows_owned_spawn_refusal_spec.spl`: 2/2 PASS
  (Note: `rc.71` predates commit `efa375f11a9b`'s `rt_platform_name` interpreter binding so `host_os()` returns `"unknown"` in `rc.71` `simple.exe run`, exercising the non-Windows branches of host-gated examples; `simple.exe test` interpreter mode on `rc.71` panics with `text concat: registration failed` at the `2^24` transient list cap on `compiler.backend`.)
- Red/green mutations:
  1. Dropping `"&"` from `_cmd_arg_needs_quotes_v1` in `runtime_c_compile_pool_v1.spl` caused `runtime_c_cmd_fallback_metachar_and_ownership_spec.spl` to fail 2/5 examples (`Expected ... to contain "a&b"` and `to contain "C:/t/a&b.log"`).
  2. Dropping `/D` from `win_cmd_build_shell_line` in `windows_command_line_private.h` caused `rt_windows_command_line_quoting_selfcheck.c` to fail 3/123 checks.
  Both mutations were reverted and all checks re-verified GREEN.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `closed` on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `clang -DRT_PROCESS_OWNED_CORE_ONLY` on `src/runtime/test/rt_windows_command_line_quoting_selfcheck.c` + `src/runtime/runtime_process_owned.c`: `PASS: 123 check(s), 0 failure(s)` (`rc=0`).
- `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/compiler/backend/runtime_c_cmd_fallback_metachar_and_ownership_spec.spl` (`rc.71`, `SIMPLE_EXECUTION_MODE` unset): `5/5 ok` (`rc=0`, `158.29s`).
- `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/compiler/backend/runtime_c_windows_owned_spawn_refusal_spec.spl` (`rc.71`, `SIMPLE_EXECUTION_MODE` unset): `2/2 ok` (`156.27s`).
