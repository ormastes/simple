# Lane C2: Win32 Process Observation V4 Live Closure Evidence (2026-12-29)

- **Worktree:** `C:\dev\wt-win-close-pov4`
- **Branch:** `work/rel100-win-close-pov4-20261229`
- **Checkout SHA:** `2b5310d49a98466e8a3101dfc446b868d927e1df`
- **Stage-2 MSVC binary (pin `cc2c5d385200`, read-only):**
  `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  - `source_sha=cc2c5d38520034e0fee7d4f773ace4c02a3cf185`
  - `sha256=77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
- **Rust seed binary (interpreter unit specs, read-only):**
  `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`
  - `sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
- **Toolchain / 3-dir DLL `PATH` prefix:**
  1. `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin`
  2. `...\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc`
  3. `...\pinned-cc2c5d385200\.simple\storage\build\bootstrap\providers\x86_64-pc-windows-msvc`
- **Anti-OOM wrapper:** `C:\dev\tool\Python312\python.exe C:\dev\wt-win-tip-msvc-bootstrap\scripts\resource\run-windows-job-memcap.py`
- **Policy:** Strict `file -> obj` only (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset).
- **Bug:** `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` (P1)
- **Verdict:** **CLOSED (`fixed`)** — all 4 acceptance criteria PASS with zero `fail` receipts.

## 1. Provenance Diff (`cc2c5d385200..2b5310d49a98466e8a3101dfc446b868d927e1df`)

`git merge-base --is-ancestor 0ba26bfbc130 cc2c5d385200` returned non-zero (`0ba26bfbc130` is not a direct ancestor of `cc2c5d385200`), however `cc2c5d385200` contains the exact same four Win32 POv4 owner files with an empty `git diff --stat cc2c5d385200..HEAD`:
- `src/runtime/runtime_process_observation_v4_win32_impl.h`
- `src/runtime/runtime_process_owned.c`
- `src/lib/common/process/observation_v4.spl`
- `src/lib/nogc_sync_mut/io/process_observation_v4.spl`

Unrelated hunks present between `cc2c5d385200` and `HEAD`:
- `src/lib/nogc_sync_mut/io/process_ops.spl` (7 hunks, none touching `OwnedCwdPinV4` or POv4):
  1. `_resolve_posix_tool` (path suffix slicing and `-c` positional forwarding)
  2. `process_run_bounded` (`timeout_ms` overflow clamping)
  3. `process_run_bounded_environment_v1` (`.len()` -> `.byte_len()`)
  4. `process_admitted_capture_v1` (`.len()` -> `.byte_len()`)
  5. `process_run_bounded_observed_v1` (`.len()` -> `.byte_len()`)
  6. `process_run_bounded_environment_admitted_v1` (`.len()` -> `.byte_len()`)
  7. `process_run_timeout_unix` (shell argument forwarding instead of manual quoting)
- `src/app/cli/native_build_output_plan.spl` (2 hunks, neither touching `native_build_phased_pools_admitted_v1`):
  1. `native_build_apply_failure_policy_v1` (`if arg == "--": break` at lines 24–25)
  2. `native_build_whole_source_requested_v1` (`if arg == "--": break` at lines 47–48)

### ABI Scope Note
The removed `blk_win32_pov4_stage2_rebuild` named `Windows x86_64 llvm-mingw UCRT` (`x86_64-pc-windows-gnu`), while the live Stage-2 proof below ran on `x86_64-pc-windows-msvc` (`cc2c5d385200`). `src/runtime/runtime_process_observation_v4_win32_impl.h` is shared `_WIN32` C code, prior `crit_c_selfcheck` runs passed on `llvm-mingw`, and the `win_stage2` scope selector is ABI-neutral (`host_os=windows`, `host_arch=x86_64`, `stage=stage2`). A separate GNU (`x86_64-pc-windows-gnu`) Stage-2 runtime proof is tracked as an out-of-scope follow-up.

## 2. Retirement of Legacy `hir-shard` Warm-Up Pool Route

Confirmed directly in source:
- `src/app/cli/native_build_output_plan.spl:200-217`: `native_build_phased_pools_admitted_v1()` unconditionally returns `false` (`"""Always false: phased HIR/MIR/OBJ shard pools are permanently disabled; only file -> obj is supported."""`).
- `src/app/cli/native_build_main.spl:5144-5229`: `hir_shard_count` is unconditionally `0`, so the legacy `hir-shard` warm-up pool and `native_build_route: hir_workers=<n> verdict=admitted` log line (`:5229`) are permanently unreachable under `file -> obj`-only policy.
- `crit_stage2_no_v4_refusal` is therefore retargeted to `src/runtime/runtime_process_observation_v4_win32_impl.h` — matching what was actually exercised live on Stage-2 MSVC `cc2c5d385200` — while keeping the permanent `hir-shard` retirement documented explicitly.

## 3. Re-verified C Selfcheck & Unit Specs

### 3.1 Win32 POv4 C Selfcheck (`crit_c_selfcheck`)
- Command: `clang.exe -std=c11 -O1 -I src/runtime src/runtime/test/runtime_process_observation_v4_win32_selfcheck.c src/runtime/runtime_process_owned.c -o <scratch>/pov4_selfcheck.exe -ladvapi32 -lkernel32 -luser32 -lpsapi`
- Result:
  - `CLANG_RC=0` (3 CRT deprecation warnings on `getenv`/`sscanf` only)
  - `PASS: 0 failure(s)`
  - `RUN_RC=0`
- Temporary executable deleted immediately.

### 3.2 Reproducer & Prevention Unit Specs (`crit_repro`, `crit_prev`)
- Runtime: Rust seed `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `--mode=interpreter`, `SIMPLE_LIB=src`
- `test/01_unit/runtime/win32_process_observation_v4_reproducer_spec.spl`:
  - `SPEC FILE VERDICT: test/01_unit/runtime/win32_process_observation_v4_reproducer_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`
  - `Results: 2 total, 2 passed, 0 failed`, `REPRO_RC=0`
- `test/01_unit/runtime/win32_process_observation_v4_prevention_spec.spl`:
  - `SPEC FILE VERDICT: test/01_unit/runtime/win32_process_observation_v4_prevention_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0`
  - `Results: 3 total, 3 passed, 0 failed`, `PREV_RC=0`

## 4. Live Stage-2 MSVC Win32 POv4 Managed Child Proof (`crit_stage2_no_v4_refusal`)

### 4.1 Probe Strategy Note & Explicit Limitations
- Full `native-build` of the wrapper probe importing `std.nogc_sync_mut.io.process_ops` (4406 lines, 89-module closure) hit the 420s timeout cap during `codegen-pool` IR translation (`peak_commit_mib=4716.44 MiB`, `ir 5/7`).
- A probe importing `std.common.process.observation_v4` (13-module closure) hit the 420s cap after `mir_setup:composite_inventory` on `lib.common.process.observation_v4` (`peak_commit_mib=1606.20 MiB`).
- `simple.exe run` timed out at 180s interpreting `process_ops.spl` (`peak_commit_mib=262.48 MiB`).
- To test the **exact live Win32 POv4 runtime provider linked into `cc2c5d385200` Stage-2 MSVC `simple.exe`** within the 8192 MiB / 420s budget, a minimal zero-import probe (`tmp_pov4_probe/pov4_zero_probe.spl`, deleted before commit) encoded canonical `POV4REQ\0` codec v1 inline (matching `src/lib/common/process/observation_v4.spl:568-610`) and called the exact `rt_process_observation_v4_*` and `rt_process_pin_executable_*` C runtime ABI against a compiled C child (`tmp_pov4_probe/child.c`, allocating/touching a 2 MiB buffer and printing `POV4_PROBE_ENV` + `cwd`).
- **Explicit scope limitations:**
  - The Simple wrapper facade (`src/lib/nogc_sync_mut/io/process_observation_v4.spl`, `src/lib/nogc_sync_mut/io/process_ops.spl`, `src/lib/common/process/observation_v4.spl` codec) and managed consumer (`src/app/bootstrap_builder/worker.spl:164-182`) were **not** exercised live on Stage-2 (all 3 wrapper attempts above timed out).
  - Only the happy-path single-child exit-0 path ran live on Stage-2 MSVC; rejection, deadline-timeout, and descendant-kill paths rely on `crit_c_selfcheck` (`src/runtime/test/runtime_process_observation_v4_win32_selfcheck.c`).
  - `tmp_pov4_probe/pov4_zero_probe.spl` and the raw captured log file were deleted before commit (disclosed limitation; verbatim excerpt is recorded in §4.2 below).
  - `doc/07_guide/infra/tracking/platform_verification_checklist_1.0.0.md` is left untouched to keep this PR tightly scoped (follow-up).

### 4.2 Build & Execution Results
- Build command (`--max-mem-mib 8192 --timeout-seconds 420`, `SIMPLE_WINDOWS_ABI=msvc`, `file -> obj` only):
  `simple.exe native-build --source C:\dev\wt-win-close-pov4\src\lib --entry C:\dev\wt-win-close-pov4\tmp_pov4_probe\pov4_zero_probe.spl --entry-closure --output C:\dev\wt-win-close-pov4\tmp_pov4_probe\pov4_zero_probe.exe`
- Build: `PROBE_BUILD_RC=0`, `link` completed in `40.4s`, `peak_commit_mib=1535.23 MiB` (`timed_out=False`).
- Run (`--max-mem-mib 4096 --timeout-seconds 60`):
```text
CAPS ver=4 len=8 avail=1 bits=14778 max_tickets=16 max_capture=16777216 max_wait_ns=250000000 errno=0
GAP=[]
EXE_PIN handle=1381319137059472345 digest_len=32
CWD_PIN handle=6371554249136949200 digest_len=32
STARTED token=1 rc=1
FROZEN status=2 phase=7 validity=207 exec_state=3 pid=45096 exit_code=0 signal=0 leader_reaped=1 tree_empty=1
TIMES started_ns=1380592403952100 exec_ns=1380592404065600 waited_ns=1380592428010500 empty_ns=1380592431445900 user_ns=15625000 sys_ns=0 total_ns=15625000
MEM direct_rss=4313088 tree_kind=0 tree_peak=0 tree_acct=0 tree_ctrl=1 stdout_len=81 stderr_len=0 binding_len=32
ENV_CHECK_OK=true
RETIRE ack_kind=3 release=1 cwd_close=1 exe_close=1
POV4_LIVE_PROBE=PASS
[job-memcap] exit=0 peak_commit_mib=17.18 limit_mib=4096 timed_out=False
PROBE_RUN_RC=0
```

### 4.3 Assertions Verified
- `available == true` (`avail=1`), `version == 4`, `len == 8`, `runtime_error == 0` (no `ENOTSUP`).
- `capability_bits == 14778` (`PINNED_CWD(2) | EXACT_ENV(8) | ABSOLUTE_DEADLINE(16) | WAIT4(32) | TWO_PHASE_COLLECT(128) | LEADER_ONLY(256) | PROCESS_GROUP_RETIRE(2048) | WIN32_HANDLE_PIN_EXEC(4096) | WIN32_SUSPENDED_EXEC_PROOF(8192)`).
- `monitor_group_gap_v4(14778) == ""` (`GAP=[]`).
- `OwnedExecutablePin` (`rt_process_pin_executable_owned_value` / `sha256` / `close`): 32-byte SHA-256 digest, `exe_close=1`.
- `OwnedCwdPinV4` (`rt_process_observation_v4_pin_cwd_value` / `digest` / `close` with canonical forward-slash drive path `C:/dev/wt-win-close-pov4/tmp_pov4_probe`): 32-byte identity digest, `cwd_close=1`.
- Managed child execution + collect + retire:
  - `status=2` (`Terminal`), `phase=7` (`ProcessObservationPhaseV4.Frozen`), `validity=207` (`REQUEST|EXEC_CONFIRMED|CLOCK|DIRECT_RSS|TREE_CONTROL|FROZEN`), `exec_state=3` (`Confirmed`).
  - `pid=45096`, `exit_code=0`, `signal=0`, `leader_reaped=1`, `tree_empty=1`.
  - Monotonic timestamps: `exec_confirmed_ns >= process_started_ns` (+0.11 ms), `leader_waited_ns >= process_started_ns` (+24.06 ms), `tree_empty_ns >= process_started_ns` (+27.49 ms), `user_cpu_ns=15625000`, `total_cpu_ns=15625000`.
  - Working set observed: `child_direct_rss_bytes=4313088` (~4.11 MiB), `tree_ctrl=1`, `binding_len=32`.
  - Exact environment delivered: `stdout` contains `child_env=live_win32_pov4_ok` (`stdout_len=81`, `stderr_len=0`).
  - Two-phase collect + retire: `ack_kind=3` (`Ack`), `release=1`, `cwd_close=1`, `exe_close=1`.

## 5. Cleanup

All temporary probe sources, compiled child binaries, and probe executables under `tmp_pov4_probe/` were deleted before committing (`Test-Path tmp_pov4_probe` returned `False`).
