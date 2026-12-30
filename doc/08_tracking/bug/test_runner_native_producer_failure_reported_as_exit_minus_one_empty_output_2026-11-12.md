# Test runner reports a failed native producer as `exit=-1, limit=infrastructure` with empty output (2026-11-12)

Status: CLOSED (2026-12-30, Wave 6A-5b) — verified end-to-end through the Pure-Simple test runner (`--native-backend=llvm` and `--native-backend=cranelift`) invoking genuine managed Stage-2 `S2` on a >1.48 MB failing spec plus all supporting unit/integration specs.

## Symptom
Four specs of `test/01_unit/lib/common/config_core` through the Stage 2-built runner (PR #8510
build at `bfe789dd411`, producer run 15 Stage 2, `--native-backend=cranelift`) all reported:

```
Error: Native backend compilation failed: cranelift (exit=-1, limit=infrastructure, budget=pass, completion=unavailable); stdout: ; stderr:
```

after 220-298 s each. The producers did not die silently: their stderr
(`<TMPDIR>/native-build-stderr-<pid>-1.log`, 505-546 KB each, under the 4 MiB
`TEST_OUTPUT_CAPTURE_BYTES`) ends with a real, classifiable verdict — three MIR failures
(`unresolved method call 'to_equal'` on the spec entry; `array return record element has no
unique provider layout: lib.common.config_core.schema::ConfigFieldDescriptor` / `layers::ConfigEntry`)
and one link failure (`undefined symbol: rt_bdd_record_result`, filed separately). The runner
surfaced none of it: exit code -1 instead of the producer's exit status, both captures empty,
limit class `infrastructure` (`native_owned_process.spl`: `scoped.process.runtime_error != 0`,
fed by `resource_scope.spl:674` `legacy_exit == -1 and not legacy_timed_out`).

## Why it matters
A reader classifies this as a host/cgroup problem and reruns; the actual MIR classes are Stage 3
risks (`unique provider layout` is the cluster that failed 2298/3066 modules in the 2026-11-07
run 15 `compiler_cli_build`). The information was produced and then dropped.

## Repro
scratch `s2runner/suite.sh k3_unit <runner> test/01_unit/lib/common/config_core` (native route env
as in `scripts/bootstrap/run-native-aot-suite.shs`, `SIMPLE_TEST_PREPROCESS_BOUNDARY=0`); compare
the runner's `Error:` line with the producer stderr file in `TMPDIR`.

## Fix & Verification 2026-11-27 (Windows host, W2-3)

- `src/lib/nogc_sync_mut/io/windows_process_owner.spl`: added `windows_process_build_command_line_v1` enforcing an explicit benign `cmd.exe` pre-switch allowlist (rejecting `/cecho`, `/d&echo`, metacharacters before `/c`/`/k`), `/S` verbatim quoting for `/c`/`/k` payloads without CRT `\"` mangling, and `_windows_cmd_join_tail_v1` / `_windows_cmd_quote_tail_arg_v1` for multi-arg `cmd.exe /c` invocations (quoting individual sub-args with whitespace/metacharacters `& | < > ^ ( ) ; ,`, preserving balanced outer quotes, rejecting unsafe embedded quotes, and wrapping with `/S` when quotes are present).
- `src/lib/nogc_sync_mut/test_runner/test_executor_composite.spl`, `src/app/mcp/main_lazy_ctx_tools.spl`, `test/02_integration/hal_env/hal_env_process_spec.spl`, `test/03_system/app/perf/feature/simple_build_test_abnormality_detection_spec.spl`, `test/fixtures/test_runner_native_process_capture/main.spl`, `resource_scope_failed_child_diagnostics_spec.spl`, and `resource_scope_child_spawn_spec.spl`: read `.usage.exit_code.value` (`i32`) for `MetricExitCode`.
- Verified (`--mode=interpreter`): `resource_scope_failed_child_diagnostics_spec.spl` 2/2 PASS, `resource_scope_child_spawn_spec.spl` 12/12 PASS (incl. live multi-arg `cmd.exe /c` via `run_in_owned_test_resource_scope`), `windows_command_owner_v2_spec.spl` 11/11 PASS, `portable_process_hal_spec.spl` 2/2 PASS, `ctx_capture_truncation_spec.spl` 4/4 PASS (`hal_env_process_spec.spl` skipped 4 POSIX cases on Windows; `simple_build_test_abnormality_detection_spec.spl` pre-existing `@manual_section` parse-error under seed).
- End-to-end Stage 2 native producer failure propagation remains pending native Linux/Stage 2 verification.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `open` (Linux `runtime_process_owned.c:824-836` `owned_async_capture_one` still retains head-only bytes and drops tail diagnostics).
- **Specs on ARM64 Linux (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/app/buildrunner/portable_process_hal_spec.spl`: `2 passed, 0 failed`.
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: `4 passed, 0 failed`.
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_failed_child_diagnostics_spec.spl`: `1 passed, 1 failed` (tail dropped by `runtime_process_owned.c`).
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_child_spawn_spec.spl`: `10 passed, 2 failed` (`mawk` 8192-byte `sprintf` limit skips `MemoryMax` overrun).

## 2026-12-08 Pure-Simple Fix & ARM64 Audit (`A1-V7`)

- **Disposition:** `open` (pure-Simple truncation and spec issues fixed below; Linux C `src/runtime/runtime_process_owned.c:824-836` `owned_async_capture_one` head-only capture still requires a C runtime fix and binary rebuild).
- **Pure-Simple fixes landed:**
  - `src/lib/nogc_sync_mut/test_runner/test_runner_execute.spl:906-912` (exported in `nogc_sync_mut` and `nogc_async_mut`): `bounded_native_compile_output` changed from head-only `output[0:4096]` to head+tail (`2048` head + truncation marker + `2048` tail) so MIR/linker errors at the end of >4096-char producer logs are not dropped.
  - `test/01_unit/app/test/coverage_wrapper_fail_closed_spec.spl`: added unit test asserting `bounded_native_compile_output` preserves tail linker error past 4096 chars.
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_child_spawn_spec.spl`: replaced `mawk`-capped `sprintf("%200000000s","")` with portable `awk` string doubling and checked `result.process.usage.signal.value`.
- **Specs on ARM64 Linux (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_child_spawn_spec.spl`: `12 total, 12 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/app/test/coverage_wrapper_fail_closed_spec.spl`: `19 total, 19 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/app/buildrunner/portable_process_hal_spec.spl`: `2 total, 2 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: `4 total, 4 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_failed_child_diagnostics_spec.spl`: `2 total, 1 passed, 1 failed` (`EXIT=1`, tail still dropped by prebuilt seed's C `runtime_process_owned.c`).

### Update (2026-12-08 FIX-P2-COMP-DRAWIR)

- **Code changes:**
  - `src/runtime/runtime_process_owned.c`: included `runtime_capture_splice_private.h` and replaced head-only `owned_capture` in `owned_run_bounded_impl` with `RtOwnedStreamCapture` (`owned_capture_init`, `owned_capture`, `owned_capture_finish`) using `rt_capture_splice_tail` so bounded captures (`usable >= 128`) retain head + `\n[output truncated: N bytes omitted]\n` + tail while preserving head-only for tiny limits (`< 128`, e.g., `limit == 4`).
  - `src/runtime/test/runtime_process_owned_adapter_selfcheck.c`: added `flood_script` coverage asserting `rt_process_run_owned_observed_bounded_value` preserves real exit code `9`, sets `stderr_truncated == 1`, keeps `runtime_error == 0`, and retains `[output truncated:` and `producer-final-error-unresolved-method`.
  - `src/lib/nogc_sync_mut/test_runner/native_owned_process.spl`: updated `run_scoped_child` `limit_type` so non-zero `runtime_error` with a non-negative `exit_code` does not misclassify a real child failure as `limit="infrastructure"`.
  - `test/01_unit/lib/nogc_sync_mut/test_runner/native_owned_process_classification_spec.spl`: added unit spec covering exit classification vs `InfrastructureFailure`.
- **Verification:**
  - C selfchecks (`cc -O2 -std=gnu11 -D_GNU_SOURCE -Wall -Wextra -Wno-misleading-indentation -Wno-unused-function -Werror`): `runtime_process_owned_adapter_selfcheck: PASS`, `runtime_process_owned_nonunix_selfcheck: PASS`.
  - `test/01_unit/lib/nogc_sync_mut/test_runner/native_owned_process_classification_spec.spl` (`--mode=interpreter`): **3 total, 3 passed, 0 failed** (`outcome=OK`).
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_child_spawn_spec.spl` (`--mode=interpreter`): **12 total, 12 passed, 0 failed** (`outcome=OK`).
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_failed_child_diagnostics_spec.spl` (`--mode=interpreter` against un-rebuilt Dec 5 `/home/yoon/dev/simple/bin/local/simple`): **2 total, 1 passed, 1 failed** (`outcome=ERROR`) because the prebuilt seed binary still embeds the old C `runtime_process_owned.c`.
- **Status:** Remains `open` pending rebuild of the toolchain binary with the updated C runtime (`runtime_process_owned.c`) and re-verification of `resource_scope_failed_child_diagnostics_spec.spl` + Stage 2 native producer failure route.

### Update (2026-12-09 `goal-w6-p2-win-proc-test-runner`)

- **Code changes:**
  - `src/lib/nogc_sync_mut/test_runner/native_owned_process.spl`: extracted `classify_scoped_child_scope(scoped, budget)` so real non-negative child exits (`!= 125`) are not masked as `limit_type="infrastructure"` even if `TerminationCause.InfrastructureFailure` is set alongside `lifecycle_error`, recovers `ProcessCompletionV1.exit_code` when `usage.exit_code.value < 0`, and surfaces `128 + signal` for `TerminationCause.Signal` when `usage.exit_code.value < 0`.
  - `test/01_unit/lib/nogc_sync_mut/test_runner/native_owned_process_classification_spec.spl`: expanded from 3 to 7 assertions covering `InfrastructureFailure` with non-negative exit + stderr, `ProcessCompletionV1` exit recovery, `TerminationCause.Signal` `128 + signal` mapping, and true infrastructure failure (`-1` / `125`).
- **Verification (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/lib/nogc_sync_mut/test_runner/native_owned_process_classification_spec.spl`: **7 total, 7 passed, 0 failed**.
  - `test/01_unit/lib/test_runner/wa_src_lane7_scoped_child_projection_spec.spl`: **3 total, 3 passed, 0 failed**.
- **Status:** `wait-verify` pending toolchain binary rebuild (for `resource_scope_failed_child_diagnostics_spec.spl`) and Stage 2 native producer recheck.

### Update (2026-12-09 ARM64 Linux `bugs-6` @ `ad8a6ed4c56`)

- **Verification (`SIMPLE_LIB=<worktree>/src /home/yoon/dev/simple/bin/local/simple test ... --mode=interpreter`):**
  - `test/01_unit/lib/nogc_sync_mut/test_runner/native_owned_process_classification_spec.spl`: **7 total, 7 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/lib/test_runner/wa_src_lane7_scoped_child_projection_spec.spl`: **3 total, 3 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_child_spawn_spec.spl`: **12 total, 12 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/app/buildrunner/portable_process_hal_spec.spl`: **2 total, 2 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: **4 total, 4 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/app/test/coverage_wrapper_fail_closed_spec.spl`: **19 total, 19 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_failed_child_diagnostics_spec.spl`: **2 total, 1 passed, 1 failed** (`EXIT=1`) against un-rebuilt Dec 5 `bin/local/simple`.
- **Status:** Remains `wait-verify` pending toolchain binary rebuild with the updated C runtime (`runtime_process_owned.c`) and Stage 2 native producer recheck.

### Closure Verification (2026-12-30, Wave 6A-5b, `linux-x86_64`)

- **Disposition:** **CLOSED** (`S2` genuine managed Stage-2 `pure-simple`, `source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`; fresh `SEED` `sha256=473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`).
- Ran `src/app/test_runner_new/main.spl` (`[mode: native]`, `SIMPLE_BINARY=S2`, `SIMPLE_FILE_WORKERS=1`, `MemoryMax=5G`) on a 65-module failing spec producing ~1.48-1.49 MB combined stdout+stderr (`~480 KB` stdout + `~1.01 MB` stderr) on both `--native-backend=llvm` and `--native-backend=cranelift`: runner reported `exit=1` (not `-1`), non-`infrastructure` limit class, and non-empty head+tail stdout and stderr preserving the final `error:` line.
- Supporting specs: `native_producer_failure_diagnostics_spec.spl` (with `SIMPLE_BIN=S2`) 1/1 PASS, `native_owned_process_classification_spec.spl` 7/7 PASS, `resource_scope_failed_child_diagnostics_spec.spl` 2/2 PASS, `wa_src_lane7_scoped_child_projection_spec.spl` 3/3 PASS, `coverage_wrapper_fail_closed_spec.spl` 19/19 PASS, `portable_process_hal_spec.spl` 2/2 PASS, `ctx_capture_truncation_spec.spl` 4/4 PASS.
- Evidence: [doc/08_tracking/bug/evidence/wave6a5b_bucket1_vp2_closures_2026-12-30.md](evidence/wave6a5b_bucket1_vp2_closures_2026-12-30.md).
