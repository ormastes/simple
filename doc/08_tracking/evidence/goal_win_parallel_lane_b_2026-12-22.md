# Goal-Win Parallel Lane B Verification Evidence (2026-12-22)

- **Worktree:** `C:/dev/wt-goal-win-lane-c`
- **Branch:** `work/goal-win-parallel-lane-b-20261222`
- **Base Commit:** `0c4426e055c05df080939de9aaf6add161afaaa9` (`origin/release/1.0.0`)
- **Host OS:** Windows `x86_64`
- **Rust Bootstrap Seed:** `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`
  - **SHA-256:** `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
- **C Toolchain:** `C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64` (`clang`, `llvm-nm`, `llvm-readobj`) + `C:/dev/tool/msys2/usr/bin/sh.exe`
- **Build Constraint:** No heavy `simple.exe` compiler builds were executed (`W2-2` owns the local heavy compile slot).

## Summary Matrix

| # | Item | Prior Status | Final Status | Key Live Result | Remaining Blocker |
|---|------|--------------|--------------|-----------------|-------------------|
| 1 | TODO `#1220` | `open` | `open` | `check-windows-gnu-stage2-symbols.shs --selftest` PASS; `check-unbacked-extern-ratchet.shs --selftest` 6/6 PASS; `rc.76 simple.exe` (`63bce82f...`) retains 11/11 required `rt_win32_*` (14 total `T`); `phase2/simple.exe` stripped (0) | Formal owner decision (`blk_todo1220_owner_decision_11_win32`) + source-matched `x86_64-pc-windows-gnullvm` `libsimple_native_all.a` + `authority.env` + Stage 2 CLI pair (CI run `50768634605` skipped Stage 2, MSVC-only artifacts) |
| 2 | `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | `verification_pending` | `verification_pending` | With `Git/usr/bin` + `msys2/usr/bin` on `PATH`: all 4 specs PASS on seed (`4/4`, `2/2`, `4/4`, `5/5`, all `exit 0`) | `blk_step4_ctx_tip_win_specs` — rebuilt tip pure-Simple Windows binary (`P2_EXE` `11d6765a...` had unbound `rt_process_run_owned_observed_bounded_value`) |
| 3 | `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` | `verification_pending` | `verification_pending` | `reproducer_spec` 3/3 PASS, `prevention_spec` 6/6 PASS, `acceptance.spl` 4/4 PASS on seed (`seed_diagnostic` only) | `blk_w3_mcdc_stage4_cli` (`todo:919`) — requires admitted Stage 2/4 pure-Simple full CLI; historical `fail` receipt `w3a_20261219_mcdc_accept_s2_timeout` remains active |
| 4 | `windows_core_http_client_unavailable_2026_10_27` | `verification_pending` | `verification_pending` | `check-runtime-link-completeness.shs --jobs 2 --windows-http-fixture` PASS (`384/4669/0`, async lifetime 2 cases, WinHTTP loopback PASS); `provider_spec` 3/3, `prevention_spec` 3/3, `aws_sigv4_spec` 14/14, `aws_sigv4_configured_presign_spec` 2/2, `devhub_minio_emulated_spec` 25/25 PASS | `blk_w2_devhub_sigv4_accept` (`todo:919`) + historical `fail` receipt `w3b_20261219_native_winhttp_fail` + WinHTTP unconditional RFC 3986 dot-segment normalization |
| 5 | TODO `#1292` | `verification_pending` | `verification_pending` | `windows_bridge_test.shs` PASS, `portable_object_abi_test.shs` PASS, `dynamic_aot_admitted_parity_spec` 3/3, `versioned_backend_plugin_selection_spec` 15/15 PASS; `portable_object_provider_wiring_spec` 5/6 (status 105 on Dec 10 seed) | Production LLVM/Cranelift Windows provider DLL build & native execution without `SBP_STATUS_UNSUPPORTED` (heavy `--emit-shared` build owned by `W2-2`) |
| 6 | `windows_production_dynamic_backend_provider_incomplete_2026-10-05` | `verification_pending` | `verification_pending` | Same as TODO `#1292` | `blk_w2_prod_dll_todo1292` (`todo:1292`) |

## Detailed Evidence

### 1. TODO `#1220` — Windows GNU Stage 2 CLI 11 Win32 Symbols

- `sh scripts/check/check-windows-gnu-stage2-symbols.shs --selftest`:
  - `PASS — Windows GNU Stage 2 symbol census fixtures` (`exit 0`).
- `sh scripts/check/check-unbacked-extern-ratchet.shs --selftest`:
  - `PASS — 6 selftest fixture(s) checked, 0 failures` (`exit 0`).
- `sh scripts/check/check-unbacked-extern-ratchet.shs --target x86_64-pc-windows-gnu`:
  - `PASS — verified target census, 0 actionable C source exclusions` (`exit 0`).
- Live PE audit with `C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64/bin/llvm-nm.exe --defined-only --extern-only --format=posix`:
  - `C:/dev/simple/bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe` (`sha256=63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`): `138450` lines, `14` `rt_win32_*` `T` symbols including **11/11 required** (`rt_win32_dib_create`, `rt_win32_dib_fill_rect`, `rt_win32_dib_free`, `rt_win32_dib_present`, `rt_win32_dib_present_rect`, `rt_win32_dib_read_pixel`, `rt_win32_dib_resize`, `rt_win32_message_pump`, `rt_win32_window_close`, `rt_win32_window_new`, `rt_win32_window_resize`).
  - `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost/phase2/simple.exe` (read-only): stripped (`1` line, `0` `rt_win32_*` symbols).
- CI run `50768634605` (`Windows Build (LLVM 23.1.1 clang-cl)`, `headSha=92577134e0ca521fe24deb98bc64eaadc25e2424`):
  - `Strict full bootstrap` failed; `Stage 2 compile` skipped.
  - Retained artifacts are MSVC-only: `msvc-bootstrap-critical-*`, `msvc-bootstrap-retained-*`, `windows-bootstrap-rss-contract`, `private-windows-gitlink-*`. No `x86_64-pc-windows-gnullvm` `libsimple_native_all.a` + `authority.env` + `simple_stage2.exe` + link log pair exists locally or in run `50768634605`.
- Decision reference: `doc/08_tracking/win32_symbol_retention_2026-12-20.md` recommends keeping all 11 in the archive and keeping the exit-3 digest receipt contract rather than forcing CLI exposure.

### 2. `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout`

- With `C:\dev\tool\Git\usr\bin;C:\dev\tool\msys2\usr\bin` prepended to `PATH` (tip Rust seed `f9e2a738...`, `--mode=interpreter`):
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: **4/4 PASS (`exit 0`)**
  - `test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl`: **2/2 PASS (`exit 0`)**
  - `test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl`: **4/4 PASS (`exit 0`)**
  - `test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl`: **5/5 PASS (`exit 0`)**
- Environment diagnostic: when run from PowerShell without `usr/bin` on `PATH`, MSYS2 `/usr/bin/sh` fails with `exit 127` (`/usr/bin/sh: line 1: head: command not found`), producing `2/4`, `0/2`, `2/4`, `2/5` (not a `WallTimeout` regression).
- Closure status: kept `verification_pending` per `blk_step4_ctx_tip_win_specs` (awaits rebuilt tip pure-Simple Windows binary).

### 3. `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`

- Tip Rust seed (`f9e2a738...`, `--mode=interpreter`):
  - `test/02_integration/app/test_runner/interpreter_mcdc_manifest_reproducer_spec.spl`: **3/3 PASS (`exit 0`)**
  - `test/02_integration/app/test_runner/interpreter_mcdc_manifest_prevention_spec.spl`: **6/6 PASS (`exit 0`)**
  - `test/02_integration/app/test_runner/interpreter_mcdc_manifest_acceptance.spl` (with `SIMPLE_MCDC_TEST_RUNNER` + `SIMPLE_MCDC_TEST_RUNNER_SHA256` pinned to `f9e2a738...`): **4/4 PASS (`exit 0`)** (`on` pass/fail + `dynamic` pass/fail).
- Closure status: kept `verification_pending`. `w3_mcdc_acceptance_spec` requires `execution=stage2_4_cli` (the acceptance spec explicitly disclaims seed fallback as admission), and historical fail receipt `w3a_20261219_mcdc_accept_s2_timeout` (`stage=stage2`, `result=fail`) remains active under `tracking_acceptance_policy.md` §2 Step 5 (`refused_contradictory_failure`). The seed diagnostic run above is intentionally **NOT** recorded in `bug_acceptance_receipts` so it cannot satisfy `w3_mcdc_acceptance_spec`.

### 4. `windows_core_http_client_unavailable_2026_10_27`

- `sh scripts/check/check-runtime-link-completeness.shs --jobs 2 --windows-http-fixture` (`CC=llvm-mingw-20260908/bin/clang.exe`):
  - `PASS asynchronous send/receive/read returned actual loopback bytes`
  - `PASS actual WinHTTP async lifetime: 2 cases`
  - `rt_http_winhttp_loopback_selfcheck: PASS`
  - `PASS — 384 distinct required runtime symbol(s) checked (4669 defined, 0 missing)` (`exit 0`)
- Tip Rust seed (`f9e2a738...`, `--mode=interpreter`):
  - `test/01_unit/runtime/http/windows_core_http_client_provider_spec.spl`: **3/3 PASS (`exit 0`)**
  - `test/01_unit/runtime/http/windows_core_http_client_prevention_spec.spl`: **3/3 PASS (`exit 0`)**
  - `test/01_unit/app/devhub/aws_sigv4_spec.spl`: **14/14 PASS (`exit 0`)**
  - `test/01_unit/lib/aws_sigv4_configured_presign_spec.spl`: **2/2 PASS (`exit 0`)**
  - `test/03_system/app/devhub/feature/devhub_minio_emulated_spec.spl`: **25/25 PASS (`exit 0`)** (up from `23/25` on 2026-12-19)
- Empirical WinHTTP dot-segment probe (`winhttp_dotdot_probe.c`, compiled with `llvm-mingw-20260908/bin/clang.exe -O2 -lwinhttp -lws2_32` in `%TEMP%`):
  - `SERVER_GOT[0]: PUT /bucket/direct.bin HTTP/1.1` (`CLIENT[default]: send=1 recv=1`)
  - `SERVER_GOT[1]: PUT /bucket/direct.bin HTTP/1.1` (`CLIENT[ESCAPE_DISABLE]: send=1 recv=1`)
  - Conclusion: `WinHttpOpenRequest` unconditionally normalizes `/bucket/dir/../direct.bin` to `/bucket/direct.bin` on the wire even with `WINHTTP_FLAG_ESCAPE_DISABLE`. No WinHTTP flag preserves un-normalized dot-segments; `test/fixtures/devhub/native_minio_binary_put/verify_loopback.py` expects literal `/bucket/dir/../direct.bin`.
- Closure status: kept `verification_pending` per `blk_w2_devhub_sigv4_accept` (`todo:919`) and historical fail receipt `w3b_20261219_native_winhttp_fail`.

### 5 & 6. TODO `#1292` & `windows_production_dynamic_backend_provider_incomplete_2026-10-05`

- Shell C ABI/bridge tests (`llvm-mingw-20260908` + MSYS2 `sh.exe`):
  - `test/01_unit/compiler/backend_plugin/backend_plugin_v1_windows_bridge_test.shs`: **PASS (`exit 0`)**
  - `test/01_unit/compiler/backend_plugin/backend_plugin_v1_portable_object_abi_test.shs`: **PASS (`exit 0`)**
  - `test/02_integration/compiler/backend/backend_plugin_v1_windows_bridge_test.shs`: **absent at tip (`exit 127`)** (only `01_unit` path exists).
- Tip Rust seed (`f9e2a738...`, `--mode=interpreter`, with `SIMPLE_LLVM_MINGW_ROOT=C:\dev\tool\llvm-mingw-20260908-ucrt-x86_64` and `bin` on `PATH`):
  - `test/01_unit/compiler/backend_plugin/dynamic_aot_admitted_parity_spec.spl`: **3/3 PASS (`exit 0`)** (without `SIMPLE_LLVM_MINGW_ROOT`: 0/3 `unwrap on None`)
  - `test/01_unit/compiler/driver/versioned_backend_plugin_selection_spec.spl`: **15/15 PASS (`exit 0`)**
  - `test/01_unit/compiler/backend_plugin/portable_object_provider_wiring_spec.spl`: **5/6 PASS, 1 FAIL (`expected 105 to equal 0`)** — matches known Dec 10 Rust seed `f9e2a738...` predating commit `226d692de3e` SBQ1 decoding (without llvm-mingw on `PATH`: failed with `-1073741515` `STATUS_DLL_NOT_FOUND`).
- Closure status: kept `verification_pending` under `blk_w2_prod_dll_todo1292` / `todo:1292` awaiting live Windows production LLVM & Cranelift provider DLL build and execution without `SBP_STATUS_UNSUPPORTED`.
