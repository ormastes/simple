# Windows SPipe `/goal` Campaign — Wave 1 Worker W1-5 Verification Evidence (2026-12-19)

- **Worker:** Wave 1 Worker W1-5 (`work/goal-win-w1-wsl-scripts-20261219`)
- **Host:** `DESKTOP-VMF96U6` (`windows_x86_64` + WSL2 `simple-crt-check-20261212` `linux_x86_64_wsl`)
- **Base SHA (`origin/release/1.0.0`):** `ee350b7f90fed42b6cbaf05f0e929307deb7b908`
- **Windows Seed Interpreter:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `SIMPLE_LIB=C:\dev\wt-goal-w1-wsl-scripts\src`, `--mode=interpreter`)
- **WSL2 Seed Interpreter (`linux_x86_64_wsl`):** Rust `simple-driver` dev seed built in WSL2 `simple-crt-check-20261212` (`sha256:e22b3cdde2f71f720e45de28cce77670e2d75f8876d079e554f8c87ba2ab0444`, `SIMPLE_LIB=/mnt/c/dev/wt-goal-w1-wsl-scripts/src`, `--mode=interpreter`)

---

## Summary by Target

| Target | Bug / TODO | Disposition | Blocker / Next Gate |
| --- | --- | --- | --- |
| 1 | `host_env_wsl_inherits_windows_host_config_2026-12-17` | `verification_pending` (fix verified on BOTH Windows & WSL2 across unit/shell/WSL Stage 1+2 Cranelift build; selector groups split into `win_host` & `wsl_bootstrap`; CU-015 pair complete) | `blk_wsl_bootstrap_rerun`: full `crit_wsl_bootstrap_rerun` (`llvm` + `stage2-compiler-tests`) needs WSL distro with LLVM 23 & >32 GiB RAM for 2-worker POSIX pool |
| 2 | `TODO 1350` / `msvc_private_pin_gitlink_native_reparse_2026_11_30` | Bug shard **`closed`** upstream by PR #18521 (preserved + W1-5 receipts appended); `TODO 1350` `verification_pending` (POSIX-gated CU-015 `_spec.spl` pair PASS on BOTH Windows & WSL2) | `blk_todo1350_win_ntfs_ci_and_spec_pair`: online GH Actions `windows-build.yml` `producer_only` dispatch on `.spipe/spipe` `db75f849...` |
| 3 | `TODO 1438` / `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` | Bug shard **`closed`** upstream by PR #18505 (preserved + W1-5 receipts appended); `TODO 1438` **`CLOSABLE`** in `todo_db.sdn` using `w3_llvm_env_selftest`, `w3_llvm_env_spec`, `w3_llvm_env_prevention_spec` | None — upstream PR #18505 closed bug & W1-5 re-verified on tip `ee350b7f90f...` |
| 4 | `TODO 1245` / `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30` | `fix-implemented-verification-pending` / `verification_pending` (reconciled with PR #18521; re-verified unit + local `D:`/`C:` cross-drive) | `blk_w2_multidrive_ci_todo1245` / `blk_todo1245_msvc_retention_ci_host`: hosted GH Actions cross-drive (`D:`/`C:`) `producer_only` upload gate |
| 5 | `TODO 986` (WSL `ubuntu-p2` RO FS) | `blocked` (recommend `environment_specific` / host-specific to absent `ubuntu-p2`) | `ubuntu-p2` absent on `DESKTOP-VMF96U6`; `simple-crt-check-20261212` healthy (`rw`, `/tmp` writable); `Ubuntu-24.04` missing `D:\dev\linux_image\Ubuntu-24.04\ext4.vhdx` |

---

## 1. `host_env_wsl_inherits_windows_host_config_2026-12-17`

- **CU-015 Spec Pair (`ee350b7f90fed42b6cbaf05f0e929307deb7b908`, `--mode=interpreter`):**
  - `test/01_unit/lib/nogc_sync_mut/host_limits_spec.spl`: `12 examples, 0 failures` (`outcome=OK`) on **both** Windows (`f9e2a738...`) and WSL2 `simple-crt-check-20261212` (`e22b3cdd...`)
  - `test/01_unit/lib/common/config_core/host_config_spec.spl`: `17 examples, 0 failures` (`outcome=OK`) on **both** Windows and WSL2
  - `test/01_unit/scripts/host_env_wsl_platform_guard_spec.spl`: `2 examples, 0 failures` (`outcome=OK`) on **both** Windows and WSL2 (runs `scripts/setup/host-env.shs --selftest`; sources `scripts/lib/host.shs` before `scripts/setup/host-env.shs` so `dash`/POSIX `/bin/sh` resolves `host_os`; resets ambient `SIMPLE_HOST_ENV_FILE`/`SIMPLE_HOST_STAGE3_FILE_WORKERS` after sourcing `_host_env_main`; runs `host_env_load SHARED-HOST "$2"` + `host_config_load "$2"`; asserts `SHARED-HOST.sdn|fw=0` on `WIN` vs `LIN|file=|fw=|err=host-env: skipping ... SHARED-HOST.sdn` on `LIN`).
- **Windows Git Bash Checks:**
  - `sh scripts/setup/host-env.shs --selftest`: `12 passed, 0 failed` (exit 0)
  - `sh scripts/bootstrap/tests/host-config-matrix-shard-knobs-test.shs`: `PASS host-config matrix knobs: 39 checks` (exit 0)
  - `sh scripts/bootstrap/tests/windows-verification-file-worker-policy-test.shs`: `PASS` (exit 0)
- **WSL2 `simple-crt-check-20261212` (`hostname = DESKTOP-VMF96U6`):**
  - `sh scripts/setup/host-env.shs --selftest`: `12 passed, 0 failed` (exit 0)
  - `sh scripts/setup/host-env.shs --get stage3_file_workers`: prints `host-env: skipping .../config/host/DESKTOP-VMF96U6.sdn -- its platform "windows-msvc" is windows but this process runs on linux; treating this host as unconfigured` and returns empty (`GET_RC=0`).
  - `sh scripts/bootstrap/tests/host-config-matrix-shard-knobs-test.shs`: `PASS host-config matrix knobs: 39 checks` (exit 0)
  - `sh scripts/bootstrap/tests/posix-verification-file-worker-policy-test.shs`: `PASS` (exit 0)
  - `sh scripts/bootstrap/bootstrap-from-scratch.sh --path-check`: `PASS` (25 actions, skips `DESKTOP-VMF96U6.sdn`).
  - `sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2` (default `--backend=llvm` on a clean `HEAD` clone in WSL `/tmp/wsl-bootstrap-repo` because `/mnt/c/dev/wt-goal-w1-wsl-scripts/.git` holds Windows `D:/...` gitdir): skipped `DESKTOP-VMF96U6.sdn`, aborted at `stage=starting` with `admitted LLVM 23 (any 23.x.y) not found` (WSL distro only has `/usr/lib/llvm-18`).
  - `PATH=/usr/lib/llvm-18/bin:$PATH sh scripts/bootstrap/bootstrap-from-scratch.sh --backend=cranelift --full-bootstrap --stop-after-stage2` in `/tmp/wsl-bootstrap-repo`:
    - Confirmed `host-env: skipping .../config/host/DESKTOP-VMF96U6.sdn -- its platform "windows-msvc" is windows but this process runs on linux; treating this host as unconfigured`
    - Confirmed `Stage 3 file workers: 1 (source: config)` (NOT `0 (host-config)`), `SIMPLE_FRONTEND_CACHE=1` (NOT `off`), Linux `Process-tree RSS policy: cap 16432600 KiB` (NOT `46137344 KiB`).
    - Stage 1 Rust seed built cleanly (`elapsed_s=729`), `bootstrap-preflight` passed `5/5`, Stage 2 rebuilt all `1822` modules, passed tombstone check (`0 tombstone reference(s)`), passed struct-receiver capability probe, and admitted Stage 2 (`sha256=76c29cd9d26119a49230fd5e72bb9806ead58691b0965695671819c1bbf3de28`).
    - `stage2-compiler-tests` then exited 1 with `task=compiler_cli_build|result=FAIL|status=rss-policy-refused` and `task=test_runner_build|result=FAIL|status=rss-policy-refused` because the WSL2 VM has `31713656 KiB` available RAM (`< 30408704 KiB` + reserve needed for 2 POSIX unit workers).
  - `wsl -d Ubuntu-24.04`: failed to start (`Failed to attach disk 'D:\dev\linux_image\Ubuntu-24.04\ext4.vhdx' to WSL2: ERROR_PATH_NOT_FOUND`).
- **Conclusion:** Windows host-config non-inheritance in WSL is proven through Stage 2 admission; `host_env_wsl_inherits_windows_host_config_2026-12-17.sdn` uses disjoint `win_host` / `wsl_bootstrap` selector groups and stays `verification_pending` until `crit_wsl_bootstrap_rerun` (`llvm` + `stage2-compiler-tests`) runs on a WSL environment with LLVM 23 and >32 GiB RAM headroom.

---

## 2. `TODO 1350` & `msvc_private_pin_gitlink_native_reparse_2026_11_30`

- **Upstream Status:** PR #18521 (`origin/release/1.0.0`) closed `msvc_private_pin_gitlink_native_reparse_2026_11_30.sdn` (`status=closed`) with `private-windows-gitlink-owner.py -v` + `msvc_private_pin_gitlink_{reproducer,prevention}_spec.spl` on `DESKTOP-FDTGVRA`. That closed state and its receipts/disposition/closure are preserved verbatim.
- **W1-5 Local Re-verification (`ee350b7f90fed42b6cbaf05f0e929307deb7b908`):**
  - `sh scripts/setup/materialize-symlinks-windows.shs --selftest`: `PASS` (`0 failed`, exit 0).
  - `sh test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`: `PASS` (exit 0).
  - `sh scripts/bootstrap/bootstrap-pin-archive.shs --selftest`: `PASS` (`11 selftest assertion(s) checked`, exit 0).
  - `python scripts/check/fixtures/private-windows-gitlink-owner.py -v`: errored locally on `DESKTOP-VMF96U6` (`FileNotFoundError` at `subprocess.run([GIT, ...])` because `GIT = "C:/Program Files/Git/cmd/git.exe"` is absent on `DESKTOP-VMF96U6` where Git is at `C:\dev\tool\Git\`, and `D:/dev/simple/.git/modules/.spipe/spipe` lacks `HEAD:.spipe/spipe` commit `db75f8499d948d7fcd2e079ee000eb22831c93bc`).
  - Added POSIX-gated synthetic CU-015 `_spec.spl` pair (without altering frozen SHA-256 owner/fixture scripts):
    - `test/01_unit/scripts/private_windows_gitlink_repro_spec.spl`: `1 example, 0 failures` (`outcome=OK`) on **both** Windows (`f9e2a738...`) and WSL2 (`e22b3cdd...`). On Windows, prepares `--private-windows-gitlink` pin, verifies ordinary `.spipe/spipe` child placeholders accepted by `bootstrap_stage3_materialized_git_state`, and reproduces `path.unreceipted-reparse` rejection on an unreceipted NTFS junction. On POSIX, verifies `os.name != "nt"` publication refusal (`rc=2`, `"private pin publication requires Windows no-replace rename"`), existing-pin refusal (`PUB_RC=2`), `core.symlinks=false` worktree refusal (`WT_RC=2`), and source contracts.
    - `test/01_unit/scripts/private_windows_gitlink_prevention_spec.spl`: `2 examples, 0 failures` (`outcome=OK`) on **both** Windows and WSL2. Verifies published-pin refusal, `core.symlinks=false` worktree refusal, credential-bearing ambient URL handling without secret leak, Windows dirty/wrong-head/wrong-target rejections (`git.gitlink-dirty` / `git.gitlink-head`) vs POSIX `os.name != "nt"` fail-closed checks, and controller/workflow wiring.
- **Conclusion:** Bug shard stays `closed` (preserving PR #18521); `TODO 1350` adds `win_private_gitlink_repro_spec` & `win_private_gitlink_prevention_spec` criteria and stays `verification_pending` per `blk_todo1350_win_ntfs_ci_and_spec_pair` awaiting online GH Actions `windows-build.yml` `producer_only` dispatch on `db75f849...`.

---

## 3. `TODO 1438` & `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22`

- **Upstream Status:** PR #18505 (`origin/release/1.0.0`) closed `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22.sdn` (`status=closed`, removed `blk_w3_llvm_activation_external_hosts`, added `p5_laneb_w6_*` receipts + `bug_fix_claims`/`bug_disposition`/`bug_closure`). Preserved closed state cleanly and appended `line_num = 6` + supplementary W1-5 receipts (`rcpt_w1_5_win_llvm_*`).
- **W1-5 Local Re-verification (`ee350b7f90fed42b6cbaf05f0e929307deb7b908`):**
  - `sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest`: `PASS - 4 fixture(s) checked, 0 failed` (exit 0).
  - `test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl`: `3 examples, 0 failures` (`outcome=OK`).
  - `test/01_unit/scripts/llvm_env_mingw_precedence_prevention_spec.spl`: `3 examples, 0 failures` (`outcome=OK`).
  - Live `scripts/setup/llvm-toolchain-env.shs` check on `DESKTOP-VMF96U6`:
    - `bare=x86_64-w64-windows-gnu`, `i686=i686-w64-windows-gnu`, `CC=C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin/clang-cl.exe`.
  - `python -m unittest scripts/check/tests/test_windows_llvm_activation.py -v`:
    - Windows (`DESKTOP-VMF96U6`): `Ran 7 tests in 0.000s — OK (skipped=7)` (`POSIX shell fixture`).
    - WSL2 (`simple-crt-check-20261212`): `Ran 7 tests in 0.238s — OK`.
- **Conclusion:** Bug shard is `closed`; `TODO 1438` is now **`CLOSABLE`** in `todo_db.sdn` using `w3_llvm_env_selftest`, `w3_llvm_env_spec`, and `w3_llvm_env_prevention_spec`.

---

## 4. `TODO 1245` & `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30`

- Reconciled cleanly on `ee350b7f90fed42b6cbaf05f0e929307deb7b908` preserving PR #18521 (`line_num = 9`, `w2_20261219_msvc_retention`), adding `line_num = 10` and `rcpt_w1_5_win_retention_20261219`.
- `python -m unittest scripts/check/tests/test_retain_windows_msvc_bootstrap.py -v` on `DESKTOP-VMF96U6`:
  - `Ran 33 tests in 1.022s — OK (skipped=2)` (31 executed PASS).
  - Skip reasons:
    1. `test_payload_falls_back_from_dangling_admitted_stage2`: `fixture requires permission to create a symlink` (`@unittest.skipIf(os.name == "nt", ...)`)
    2. `test_seed_transport_normalizes_relative_and_absolute_paths`: `Windows Git Bash/cygpath transport fixture` (`C:/Program Files/Git/bin/bash.exe` absent on `DESKTOP-VMF96U6` where Git is under `C:/dev/tool/Git/`).
- Local cross-drive (`D:` workspace / `C:` build & CAS) verification of `scripts/check/retain-windows-msvc-bootstrap.py`:
  - `describe` + `collect --mode critical` + `collect --mode payload` exited 0 and retained `matrix/summary.sdn`, `stage2-compiler-tests.log`, raw `stage2/x86_64-pc-windows-msvc/simple.exe`, `windows-stage3-planner-admission-v2.env`, `controller/ctrl.sdn`, and `evidence_root/storage-authority.sdn`.
- **Conclusion:** Remains `fix-implemented-verification-pending` / `verification_pending` per `blk_w2_multidrive_ci_todo1245` (`w2_msvc_retention_py` criterion; hosted GH Actions cross-drive `D:`/`C:` `producer_only` CI upload gate).

---

## 5. `TODO 986` (WSL `ubuntu-p2` RO FS)

- `wsl -l -v` on `DESKTOP-VMF96U6`:
  - `Ubuntu-24.04` (Stopped, v2) — fails to boot (`Failed to attach disk 'D:\dev\linux_image\Ubuntu-24.04\ext4.vhdx' to WSL2: ERROR_PATH_NOT_FOUND`).
  - `simple-crt-check-20261212` (Stopped, v2) — healthy (`/dev/sdc on / type ext4 (rw,relatime,discard,errors=remount-ro,data=ordered)`, `/tmp` writable `TMP_OK`, 411 GiB free).
  - `docker-desktop` (Stopped, v2).
  - `ubuntu-p2` does **not** exist on `DESKTOP-VMF96U6`.
- **Disposition / Recommendation:** Keep `TODO 986` `blocked` (`environment_specific`); `ubuntu-p2` is host-specific to the separate Linux/WSL build host where `/dev/sdf` was mounted `ro,emergency_ro`, and is not present on `DESKTOP-VMF96U6`.
