# Plan 10 Wave W3: Windows P2 Open Bugs Investigation and Verification Receipts

**Date:** 2026-12-15
**Worktree / Branch:** `C:\dev\wt\plan10-win-vulkan-20261215` / `work/plan10-w3-win-p2-open-fixes-20261215`
**Base commit:** `7365e0b839275f92a3a45dcb45c783cc93a5e43b` (`origin/release/1.0.0`, after `P10-W2` PR `#17528` merge `6c1e2e2c5a99`)
**Host:** Windows x86_64 (`OS=Windows_NT`), `llvm-msvc-23.1.1` (`clang-cl.exe` / `lld-link.exe`), `llvm-mingw-20260922-ucrt-x86_64`, `rustc 1.101.0-nightly`, Python 3.13, `C:\dev\wt\seed-head-3c097fbc\simple.exe` (`3c097fbc2aa6`), `C:\dev\simple\build\rc-qualified\rc75\simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe`
**Records covered:** 4 P2 `open` bugs (`jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13`, `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22`, `windows_bug_shard_owner_check_perf_2026_12_07`, `native_build_coordinator_silent_death_before_link_windows_2026-12-14`)

---

## W3.1 — `bug:jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13` (`open` -> `open`)

- **Source state:** `_WIN32` VEH + `SIGABRT` fault guard (`AddVectoredExceptionHandler`, `SetThreadStackGuarantee`, `_resetstkoflw`, `EXCEPTION_STACK_OVERFLOW`, `EXCEPTION_ACCESS_VIOLATION`, `EXCEPTION_IN_PAGE_ERROR`, `EXCEPTION_INT_DIVIDE_BY_ZERO`, `EXCEPTION_ILLEGAL_INSTRUCTION`, `EXCEPTION_PRIV_INSTRUCTION`, `SPL_WIN_GCC_UNWIND_EXCEPTION` `0x20474343`, `SPL_WIN_MSVC_CXX_EXCEPTION` `0xE06D7363`) is present in [jit_sandbox_trampoline.c](file:///C:/dev/wt/plan10-win-vulkan-20261215/src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c#L282-L466).
- **Standalone MSVC `clang-cl` verification (PASS):** Compiled `jit_sandbox_trampoline.c` directly with MSVC `clang-cl.exe` (`23.1.1`) `/std:c11 /Od /W3` + `lld-link.exe` (`kernel32.lib`) and ran `trampoline_msvc_selfcheck.exe`:
  `PASS trampoline_msvc_selfcheck: 6 cases (ok, av=6, div0=4, stack_overflow=5, post_so_recovery, sigabrt_panic=6)` (exit `0`).
- **Rust unit-test gate (`cargo test -p simple-compiler --lib jit_sandbox_native`) under MSVC `clang-cl` (BLOCKED by host memory load):**
  - Attempt 1 (`-j 2`): `rustc.exe` aborted compiling `simple-compiler` with `rustc-LLVM ERROR: out of memory / Allocation failed` (exit `0xc0000409`, cargo exit `101`).
  - Attempt 2 (`-j 1`, `CARGO_PROFILE_TEST_DEBUG=0`, `CARGO_PROFILE_TEST_CODEGEN_UNITS=16`, `FreeRAM_MB=20007` of `130951`, `56` concurrent `simple.exe` processes active on host): `rustc.exe` again aborted compiling `simple-runtime` with `rustc-LLVM ERROR: out of memory / Allocation failed` (exit `101`).
- **CU-015 Spec Pair Added:** [jit_sandbox_windows_veh_fault_guard_reproducer_spec.spl](file:///C:/dev/wt/plan10-win-vulkan-20261215/test/02_integration/compiler/jit_sandbox_windows_veh_fault_guard_reproducer_spec.spl) and [jit_sandbox_windows_veh_fault_guard_prevention_spec.spl](file:///C:/dev/wt/plan10-win-vulkan-20261215/test/02_integration/compiler/jit_sandbox_windows_veh_fault_guard_prevention_spec.spl).
- **Disposition:** Claim released cleanly; status stays `open` (`confidence=reviewed`) with blocker `blk_w3_jit_sandbox_msvc_cargo_oom` until a quiet Windows host (>40 GB free RAM/commit headroom) passes `cargo test -p simple-compiler --lib jit_sandbox_native` under MSVC `clang-cl`.

---

## W3.2 — `bug:windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` (`open` -> `verification_pending`)

- **Checks Executed:**
  1. `sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest`: exit `0`, `PASS - 4 fixture(s) checked, 0 failed` (auto-discovery, `SIMPLE_LLVM_MINGW_ROOT`, `LLVM_MINGW_ROOT`, negative control).
  2. `python -m unittest scripts/check/tests/test_windows_llvm_activation.py`: exit `0` (`Ran 7 tests in 0.000s: OK (skipped=7)`).
  3. Live Git Bash activation sourcing `scripts/setup/llvm-toolchain-env.shs` with `SIMPLE_LLVM_WIN_ROOT_23=C:/Users/user/.simple/toolchains/llvm-msvc-23.1.1/clang+llvm-23.1.1-x86_64-pc-windows-msvc`: exit `0`, `bare_clang=x86_64-w64-windows-gnu`, `i686_clang=i686-w64-windows-gnu`, `CC=C:/Users/user/.simple/toolchains/llvm-msvc-23.1.1/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin/clang-cl.exe`, `CXX=<unset>`.
  4. `C:\dev\wt\seed-head-3c097fbc\simple.exe test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl`: exit `0`, `3 examples, 0 failures`.
  5. Host-local activation inspection (`C:\Users\user\.simple\toolchains\activation\windows-llvm-23.1.1.shs`): already prepends `llvm-mingw` ahead of `llvm-msvc-23.1.1`.
- **Disposition:** Synced shard `bugs_active` status from `open` to `verification_pending` (matching `.md` `- **Status:** fix-implemented-verification-pending`), upgraded `confidence=reviewed`, recorded passing receipts, and added blocker `blk_w3_llvm_activation_external_hosts` for external host-local activation copies and broader `i686-w64-mingw32` compiler matrix acceptance.

---

## W3.3 — `bug:windows_bug_shard_owner_check_perf_2026_12_07` (`open` -> `open`)

- **Checks Executed:**
  - `sh scripts/check/reseal-sdn-crc32.shs --selftest`: exit `0` (`PASS — 9 fixture(s) checked, selftest only`).
  - `sh scripts/check/bug-db-shard.shs count` timed under loaded host (`56` active `simple.exe` processes, `xxhsum` absent from default Windows `PATH`): exit `0`, `elapsed_ms=13185`.
- **Disposition:** XXH3 batch improvement (`31b1a503cd04`) is present on `release/1.0.0`. Per `.md`, kept `open` (`confidence=reviewed`) with blocker `blk_w3_quiet_host_xxh3_perf_budget` requiring quiet-host repeated `bug-db-shard.shs check` measurement with native `xxhsum` against owner budget (Lane A).

---

## W3.4 — `bug:native_build_coordinator_silent_death_before_link_windows_2026-12-14` (`open` -> `open`)

- **Checks Executed:**
  - `sh -n scripts/bootstrap/coordinator-exit-observer.shs`: exit `0`.
  - `C:\dev\simple\build\rc-qualified\rc75\simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe --version`: exit `0` (`simple-bootstrap 1.0.0-rc.1`).
- **Disposition:** Reproduces only across multi-hour (`5h19m`–`6h35m`) 1,713-module full-CLI Phase 3b builds (`TODO 1278`). Kept `open` (`confidence=reviewed`) with blocker `blk_w3_todo1278_full_cli_observer` (`todo:1278` full-CLI Phase 3b rerun with `--mem-guard=scripts/bootstrap/coordinator-exit-observer.shs` + `SIMPLE_PHASE_RSS=1`).
