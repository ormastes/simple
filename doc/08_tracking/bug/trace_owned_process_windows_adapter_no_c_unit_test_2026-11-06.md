# Traceability: no C-level unit test for the Windows owned-process handle adapter

- **Filed:** 2026-11-06
- **Status:** CLOSED (2026-12-19 — C selfcheck 189 checks, SSpec pair, and native Stage-2 GNU OWNED_V3 probe passed on Windows x86_64)
- **Area:** `src/runtime/runtime_process_owned.c`, `src/runtime/test/runtime_process_owned_windows_adapter_selfcheck.c`

## Summary

Tracked in `bug_db.sdn` for C-level unit test coverage of the Windows owned-process opaque handle adapter (`RT_OWNED_WIN32_V3_ADAPTER`).
PR #7637 (`1a287d23aee0bc2a10e93900f4287b9ca1734908`) landed `src/runtime/test/runtime_process_owned_windows_adapter_selfcheck.c`, which exercises the production Windows opaque V3 adapter with a small array/text value host (182 native assertions on Windows). Remaining gate: exact admitted source-matched Simple process facade integration/native owner contract on Windows.

## Update 2026-11-29

Checked on Linux aarch64 (`work/p3-app-remainder-20261129`):
- `src/runtime/test/runtime_process_owned_windows_adapter_selfcheck.c` is present in-tree and guards `RT_OWNED_WIN32_V3_ADAPTER` in `src/runtime/runtime_process_owned.c`.
- `cc -Wall -Wextra -I src/runtime src/runtime/test/runtime_process_owned_windows_adapter_selfcheck.c -o /tmp/win_adapter_selfcheck && /tmp/win_adapter_selfcheck` compiled with 0 warnings and exited `77` (`UNSUPPORTED: native Windows required`).
- Remaining gate is Windows-only (native Windows Simple process facade integration/owner contract); status stays `fix-implemented-verification-pending`.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- Re-verified `src/runtime/test/runtime_process_owned_windows_adapter_selfcheck.c` compiles cleanly with `cc -Wall -Wextra` (0 warnings) and exits `77` (`UNSUPPORTED: native Windows required`).
- Pending: Windows-only native Simple process facade integration and owner contract.

## 2026-12-18 Fresh MinGW Phase 1 Seed Verification (`41218f7ceb05`, `c843a8b7...`)

- Executed `test/01_unit/runtime/process/windows_owned_process_adapter_facade_spec.spl` with fresh Phase 1 MinGW seed `simple.exe` (`c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`): `3 total, 3 passed, 0 failed` (`exit 0`, interpreter mode).
- Kept `verification_pending` awaiting native pure-Simple integration/owner contract (`todo:919`).

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `check-owned-process-windows-adapter.ps1` (182 native assertions PASS) and `runtime_process_owned_windows_adapter_selfcheck.c` (175 checks PASS); `windows_owned_process_adapter_facade_spec.spl` fails on `rc.71` (`process_ops.spl:290`). Remains `verification_pending` (`todo:919`).

## 2026-12-18 Step 4 Spec-Pair Prep (`b8fc4f00fcc4`, Lane B)

- Added distinct prevention spec `test/01_unit/runtime/process/windows_owned_process_adapter_prevention_spec.spl` (`2 total, 2 passed, 0 failed`, `exit 0` on Phase 1 MinGW seed `c843a8b703e7`, interpreter mode), completing the Step 4 `close_evidence` pair with `windows_owned_process_adapter_facade_spec.spl`.
- Remains `verification_pending` pending native pure-Simple Stage 2+ facade/owner verification (`todo:919`).

## 2026-12-18 Stage 2 Pure-Simple Native Runtime Probe (`eb23c84220bd`, `89ca5073...`)

- Executed a 1-file Stage 2 `native-build` probe with `stage2-admitted\simple.exe` (`89ca5073a1412f25160a0f601556dece19af9759d07a6759168deb3491410525`) calling `rt_process_owned_v3_start_value`/`poll_value`/`collect_value` on `C:/Windows/System32/cmd.exe /c exit 7`: `PASS` (`reaped!=0`, `exit=7`).
- Remains `verification_pending` pending native pure-Simple facade spec-runner execution (`todo:919`).


## 2026-12-19 Windows x86_64 Verification (lane-w1, `e144ee68c263`)

- Re-verified `scripts/check/check-owned-process-windows-adapter.ps1` (`clang-cl` + `lld-link`: `182` assertions `PASS`) and `src/runtime/test/runtime_process_owned_windows_adapter_selfcheck.c` (`llvm-mingw`: `175` checks `PASS`).
- Executed `windows_owned_process_adapter_facade_spec.spl` (`3/3 PASS`) and `windows_owned_process_adapter_prevention_spec.spl` (`2/2 PASS`) on fresh W0 seed (`ffa048e1...`).
- Executed native LLVM `rt_process_owned_v3` probe (`exit=7 reaped=1 PASS`), seed-compiled `std.nogc_sync_mut.io.process_ops.process_owned_start_v3` (`exit=7 reaped=true PASS`), and seed-compiled `test/fixtures/devhub/windows_owned_child` (`leader_reaped=true tree_empty=true exit=7 PASS`).
- Superseded by W3B/W3AB 2026-12-19 native Stage-2 GNU verification below.

## 2026-12-19 W3B/W3AB Closure Verification

- `src/runtime/test/runtime_process_owned_windows_adapter_selfcheck.c` at `f7798e478f4a862e7cefa3ea2599585be4682bb9`: `PASS` (`189` checks).
- `test/01_unit/runtime/process/windows_owned_process_adapter_facade_spec.spl` (`3/3 PASS`) & `test/01_unit/runtime/process/windows_owned_process_adapter_prevention_spec.spl` (`2/2 PASS`) on `TIP_SEED_SIMPLE` (`8732be83efb6ed021080e696c1a68a8d9c01d1b8`, SHA-256 `ffa048e102343c43dbb2777f5b6a31983d169a84e443722d08d837b814c20402`).
- `simple-stage2-gnu.exe` (SHA-256 `0389ffdc3cf73847b0ebc3f6a213879292ecdb2ab6581a368f244c7d6dcfc8c2`) native-build `combined_w3b_native_probe.spl` (`e9c3d04cb8376d5e689bb91a4cc43e8877a7450e`): `OWNED_V3 reaped=true exit=7 timed_out=false` (`PASS`).
