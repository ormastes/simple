# Win TODO T1 Scripts Verification Evidence (2026-12-18)

**Lane:** T1 (`Win TODO T1 Scripts`)
**Host:** Windows x86_64 (`DESKTOP-VMF96U6`)
**Base branch / SHA:** `origin/release/1.0.0` at `d0816f32fa730b03851892c56c85e3d73c30720b`
**Work branch:** `work/rel100-wintodo-t1-scripts-20261218`
**Assigned TODOs:** `1478`, `1438`, `1350`

---

## 1. TODO `1478` — `scripts/resource/windows-process-observer.ps1` (CLOSABLE: YES)

### Changes
- Added `Test-BootstrapDeadOwnerHasDescendants` in `scripts/resource/windows-process-observer.ps1`:
  - **(a) Session Job Object check:** Queries `Local\simple-bootstrap-session-$NativeProcessId` via `Get-BootstrapSessionJobMembers $NativeProcessId` (injectable `$SessionMemberQuery`). If `> 0` members exist, returns `$true` (refuse owner-absent, exit `1`). Unwraps `InnerException` chain and treats `[ComponentModel.Win32Exception]` with `NativeErrorCode == 2` (`ERROR_FILE_NOT_FOUND`) as no session job; rethrows any other Win32 error or failure (fail closed).
  - **(b) Full descendant tree BFS:** Takes one `Get-CimInstance Win32_Process -OperationTimeoutSec 5` snapshot (injectable `$Processes`) and runs a cycle-safe BFS (`Queue[int]` + `HashSet[int]`) over `ParentProcessId` from `$NativeProcessId`, supporting injected `$IsProcessLive` so exited intermediate edges still traverse to live grandchildren, and failing closed if the CIM snapshot fails.
- Updated `Open-BootstrapNativeProcess` to fail closed (exit `1`, no `BootstrapOwnerAbsent` marker) whenever `Test-BootstrapDeadOwnerHasDescendants` returns `$true` or throws.
- Added 8 checks in `scripts/check/check-windows-process-observer.ps1`:
  - Multi-hop BFS unit fixture (`owner (dead) -> intermediate (dead) -> grandchild (live)` refused).
  - BFS cycle-safety with no live descendants returning `$false`.
  - No-descendant allowed (`$false`).
  - Session-job member refusal (`$true`).
  - Win32 error `!= 2` (`NativeErrorCode == 5`) fail-closed.
  - CIM snapshot failure fail-closed.
  - Real spawned `owner -> intermediate (exited) -> grandchild (live)` process test under `Local\simple-bootstrap-session-<ownerPid>` verifying `Get-BootstrapNativeProcessIdentity` rejects without `BootstrapOwnerAbsent` and CLI `windows-process-observer.ps1 -IdentityPid <ownerPid>` exits `1`, with full cleanup in `finally`.

### Verification Commands & Outputs
1. `powershell -NoProfile -ExecutionPolicy Bypass -File scripts/check/check-windows-process-observer.ps1`
   - Output: `PASS windows process observer: 42 checks` (exit `0`)
2. `C:\dev\tool\Git\bin\bash.exe -lc 'sh test/01_unit/scripts/portable_process_lock_windows_birth_test.shs'`
   - Output: `PASS: native birth survives boot-origin drift; changed birth and foreign release rejected` (exit `0`)

---

## 2. TODO `1438` — `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` (CLOSABLE: NO)

### Verification Commands & Outputs
1. `C:\dev\tool\Git\bin\bash.exe -lc 'sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest'`
   - Output:
     - `ok   - auto-discovery under HOME -> x86_64-w64-windows-gnu`
     - `ok   - SIMPLE_LLVM_MINGW_ROOT override -> x86_64-w64-windows-gnu`
     - `ok   - LLVM_MINGW_ROOT override -> x86_64-w64-windows-gnu`
     - `ok   - control: no llvm-mingw -> x86_64-pc-windows-msvc`
     - `PASS - 4 fixture(s) checked, 0 failed` (exit `0`)
2. Live Git Bash check with `SIMPLE_LLVM_MINGW_ROOT=/c/dev/tool/llvm-mingw-20260908-ucrt-x86_64` sourcing `scripts/setup/llvm-toolchain-env.shs`:
   - `CC=C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin/clang-cl.exe`
   - `CC_x86_64_pc_windows_msvc=C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin/clang-cl.exe`
   - `clang_path=/c/dev/tool/llvm-mingw-20260908-ucrt-x86_64/bin/clang`
   - `clang_dumpmachine=x86_64-w64-windows-gnu`
   - `clang version 23.1.1 (https://github.com/llvm/llvm-project.git 6dfe1677ab8dffbc6ec13d53a1e0215d75147689)` / `Target: x86_64-w64-windows-gnu`
   - `i686_path=/c/dev/tool/llvm-mingw-20260908-ucrt-x86_64/bin/i686-w64-mingw32-clang`
   - `i686_dumpmachine=i686-w64-windows-gnu`
3. Live Git Bash check WITHOUT `SIMPLE_LLVM_MINGW_ROOT` (`env -i PATH=/usr/bin:/bin HOME="$HOME" OS=Windows_NT`):
   - `clang_path=/c/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin/clang`
   - `clang_dumpmachine=x86_64-pc-windows-msvc` (because `/c/dev/tool/llvm-mingw-*` is outside `$HOME/.simple/toolchains/`).
4. `test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl`:
   - `bin/simple.exe` (Rust seed) failed: `error: semantic: src/app/test_runner_new/test_runner_client.spl:9:1: unknown decorator @representation_boundary on function cli_arg_count`
   - `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple_test_runner.exe` with `SIMPLE_BINARY=C:\dev\simple\bin\release\bootstrap-rc-1.0.0-rc.76\simple.exe` failed: `error: unknown command 'run'`
5. Updated `doc/08_tracking/bug/db/windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22.sdn` with receipt `win_t1_llvm_selftest_20261218` and resealed (`xxh3_0144bdce850eaf9b`).

### Blockers Keeping `1438` Open (`verification_pending`)
- `w3_llvm_env_spec` (`test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl`) could not run on this host without a full-CLI pure-Simple binary.
- CU-015 close gate (`check-bug-close-evidence.shs`) requires two distinct existing `_spec.spl` files (`close_evidence reproducer=..._spec.spl prevention=..._spec.spl`); only one exists.
- `blk_w3_llvm_activation_external_hosts` (external host-local activation copies and `i686-w64-mingw32` compiler acceptance on release build lane) remains open, and `llvm-toolchain-env.shs` without `SIMPLE_LLVM_MINGW_ROOT` does not discover `/c/dev/tool/llvm-mingw-*`.

---

## 3. TODO `1350` — `msvc_private_pin_gitlink_native_reparse_2026_11_30` (CLOSABLE: NO)

### Verification Commands & Findings
1. Inspected GH Actions run `49377114801` (`windows-build.yml` `workflow_dispatch`, 2026-12-14) artifact `private-windows-gitlink-34e0f5ae7a845b69720d68246121fb9812fa752c`:
   - `owner_sha256` (`9a49cb89867e67f6ac82965b4678e48577c6c806fb53238ef6e6faa02ebdcb87`), `materialize-symlinks-windows.shs` (`4a6aab9f16dc179bf70baff788e68c6901c5cfd84bed0334b86f340e8f5d95d5`), `windows-materialized-pending-policy.tsv` (`e59430fcb9ed22f81c518a087b8d37d8d1a8bd42fa89a45c22ca1a8c2c66b48f`), and `authority.shs` (`925706cbe201104aed11366738bdcb96dfadcb0b2789084877c90aff48039c58`) all match `HEAD` (`d0816f32fa730b03851892c56c85e3d73c30720b`) byte-for-byte.
   - Artifact recorded `recorded_child = d83f03160925c76a6a6617f7e52c1ebb3c557fd0` (`private-owner-ordinary=0`, `native-link-0/1=1` `path.unreceipted-reparse`, `untracked=1`, `wrong-target=1`, `wrong-head=1`).
   - At `HEAD` (`d0816f32fa730b03851892c56c85e3d73c30720b`), `HEAD:.spipe/spipe` has advanced to `db75f8499d948d7fcd2e079ee000eb22831c93bc`.
2. Local NTFS replay of `scripts/check/fixtures/private-windows-gitlink-owner.py` (with `GIT=C:/dev/tool/Git/cmd/git.exe`, `BASH=C:/dev/tool/Git/bin/bash.exe` because `C:/Program Files/Git/` is absent on this host):
   - Failed at pin preparation: `fatal: unable to read tree (db75f8499d948d7fcd2e079ee000eb22831c93bc)` because `D:/dev/simple/.git/modules/.spipe/spipe` does not contain commit `db75f8499d948d7fcd2e079ee000eb22831c93bc`.
3. Supporting scripts on `HEAD`:
   - `sh test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`: `PASS` (exit `0`)
   - `sh scripts/setup/materialize-symlinks-windows.shs --selftest`: `PASS — selftest only: undo fixtures (junction/hardlink/broken-junction/mismatch/re-run), 0 failed` (exit `0`)
4. Updated `doc/08_tracking/bug/db/msvc_private_pin_gitlink_native_reparse_2026_11_30.sdn` investigation log and resealed (`xxh3_0110b38356b70cb6`).

### Blockers Keeping `1350` Open (`NOT_CLOSABLE_LOCAL`)
- Strictly requires an online GitHub Actions `producer-only` workflow dispatch (`windows-build.yml` `private-windows-gitlink` job) on current `HEAD` (`db75f8499d948d7fcd2e079ee000eb22831c93bc`) to produce the current `private-windows-gitlink` artifact (per `todo_db.sdn` row `1350`), plus `blk_close_evidence_spec_pair` (two distinct existing `_spec.spl` files for `check-bug-close-evidence.shs`).
