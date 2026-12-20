# Windows environment snapshots omit explicitly empty values

**Status:** CLOSED (2026-12-19 — verified on Windows x86_64 via C selfchecks 20/8, SSpec pair, and native Stage-2 GNU executable probe)

P2. Fix implemented and verified natively on Windows x86_64.

`rt_env_set` deliberately preserves an empty Win32 value after `_wputenv_s`
removes the corresponding CRT entry. `rt_env_get` reads that Win32 value, but
`rt_env_vars` enumerated `_environ`, so a snapshot omitted the variable. Direct
`SetEnvironmentVariableW` writes were also absent from snapshots. This is
separate from the Simple wrapper's tuple-layout normalization.

The Windows branch now snapshots `GetEnvironmentStringsW`, converts names and
values with the existing strict UTF-8 helper, and releases the OS block with
`FreeEnvironmentStringsW`. It keeps empty values, splits at the first equals
sign, excludes hidden drive entries beginning with `=`, and retains the existing
array-of-two-tuples ABI. The POSIX branch is unchanged. Failed acquisition or
conversion returns nil and releases constructed results rather than returning
a partial snapshot. The OS block's lifetime and read-only contract follow
[Microsoft's API documentation](https://learn.microsoft.com/windows/win32/api/processenv/nf-processenv-getenvironmentstringsw).

## Executed Windows evidence

Base source: `6d496f82c5acabc2fc52b2b78146272e664dc371`. LLVM clang 23.1.2,
x86_64-pc-windows-msvc, MSVC 14.44.35207, Windows SDK 10.0.26100.0, owner1.
The real 42-object C runtime composition was used; only `runtime_native.c`
was replaced for the candidate. No product owner was stubbed.

- Before: the real environment regression exited 1 with four failures among
  20 parent checks: empty value, Win32-only write, and old/new snapshots of that
  variable. ASCII/UTF-8, equals, removal, and the hidden-drive child passed.
- After: the same behavior checks exited 0, 20/20 passed. The spawned child
  additionally checks its real hidden-drive environment block and public view.
- Separate failure-path run: 8/8 passed. An injected failed OS acquisition
  returns nil and frees the result container. A real malformed UTF-16 value
  returns nil, frees the acquired OS block, and restores the heap-registry count
  after discarding partial tuples and strings.

Regression sources:
`src/runtime/test/rt_windows_env_snapshot_selfcheck.c` and
`src/runtime/test/rt_windows_env_snapshot_faults.h`. The forced header affects
only the failure-test runtime object; its successful calls delegate to the
actual Windows APIs. Retained logs and binaries are under
`C:/dev/wt/g100-win-env-snapshot/build/env-snapshot-evidence/`.

The original native Simple normalization probe initially reported
`writes=1 ascii_matches=1 utf8_matches=1 empty_matches=0` in the `cli_native`
lane. Rebuilding that retained GNU runtime object, rerunning the normalized
Simple probe, and qualifying the complete bootstrap/test runner remain separate
integration gates. The C results above do not admit a compiler generation.

## Windows GNU runtime verification, 2026-11-30

The `llvm-mingw-20260922-ucrt-x86_64` build linked the existing fixture with
all 44 configured core-C runtime objects. The runtime inputs match protected
commit `36dab933161a298231cf39b2cc36bd8e38c725ec`. All 20 environment checks
passed with exit 0. Executable SHA256
`e1bffd0a33a34b94b112ae485e53652c22a78d62bc9417faf5ddc83c873e0384`.

The failure-path build replaced only the native runtime object with one
compiled using the existing fault header. It set the runtime's minimum
Windows SDK version before the force-included header and reused the other
43 objects. All eight acquisition and cleanup checks passed with exit 0.
Executable SHA256
`285ff588413456e080bab3295b6b5e0bb0811810eaf2544b1c9211d9ee5809a7`.

The native Simple empty snapshot probe remains pending. The published
Windows Phase 3 rc.68 producer, SHA256
`35ca37211f484d4cc687e0f0242daced83627add92d88a89ffefdcb66cb7c26f`, admitted
the diagnostic on source `29178d6bab75124b68f52dd440ce5711c55d5424`. Its MIR
worker exited with status `0xC0000005` during frontend parsing before claiming
a module or emitting the probe executable. The bounded compile log has SHA256
`eab2fe2f08e4f4ca6a16ab595dcf1e5761661215897a2d390a5da942990d1901`.

## 2026-12-18 Fresh MinGW Phase 1 Seed Verification (`41218f7ceb05`, `c843a8b7...`)

- Executed `test/01_unit/runtime/env/windows_env_snapshot_explicit_empty_spec.spl` with fresh Phase 1 MinGW seed `simple.exe` (`c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`): `4 total, 4 passed, 0 failed` (`exit 0`).
- Kept `verification_pending` awaiting rebuilt native compiler probe (`todo:919`).

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- 24-file core-C `llvm-mingw` (`x86_64-w64-mingw32-clang`) build + `src/runtime/test/rt_windows_env_snapshot_selfcheck.c`: `windows_env_snapshot: PASS (20 checks, 0 failures)` (`exit 0`); `--failures` with `rt_windows_env_snapshot_faults.h` (`-D_WIN32_WINNT=0x0602`): `windows_env_snapshot_failures: PASS (8 checks, 0 failures)` (`exit 0`).
- `test/01_unit/runtime/env/windows_env_snapshot_explicit_empty_spec.spl`: `4 total, 4 passed, 0 failed` (`exit 0`) on tip Rust seed (`f42cbb8e6bfcac00`) via `simple_test_runner.exe --mode=interpreter`.
- Kept `verification_pending` per `blk_w4_env_native_probe` (`todo:919`).

## 2026-12-18 Stage 2 Pure-Simple Native Runtime Probe (`eb23c84220bd`, `89ca5073...`)

- Executed a 1-file Stage 2 `native-build` probe with `stage2-admitted\simple.exe` (`89ca5073a1412f25160a0f601556dece19af9759d07a6759168deb3491410525`) calling `rt_env_set("P5_STAGE2_EMPTY_KEY", "")` + `rt_env_vars()`: `PASS` (explicit empty value preserved and `0` hidden-drive `=C:` entries, `BUILD_EXIT=0`).
- Running `test/01_unit/lib/sffi/env_vars_empty_value_prevention_spec.spl` through `stage2-admitted\simple.exe` hit a Stage 2 HIR worker hang/crash on `src/lib/common/encoding/external_text.spl` (`--threads 1` crashed `-1073741819` at `spec.spl`; default pool timed out at `21600s` `exit=-2` and worker 1 crashed `-1073741819`). Kept `verification_pending`.


## 2026-12-19 Windows x86_64 Verification (lane-w1, `e144ee68c263`)

- Re-verified 24-file core-C + `rt_windows_env_snapshot_selfcheck.c` (`20/0 PASS`) and `--failures` (`-D_WIN32_WINNT=0x0602` + `rt_windows_env_snapshot_faults.h`, `8/0 PASS`) under `llvm-mingw`.
- Executed `windows_env_snapshot_explicit_empty_spec.spl` (`4/4 PASS`) and `env_vars_empty_value_prevention_spec.spl` (`5/5 PASS`) on fresh W0 seed (`ffa048e1...`).
- Executed native LLVM probe `rt_env_set`/`rt_env_vars` (`found=true val='' hidden_drive=0 PASS`), seed-compiled native normalization wrapper `std.nogc_sync_mut.io.env_ops.env_vars()` (`found_empty=true found_nonempty=true hidden_drive=0 PASS`), and `test/fixtures/devhub/native_environment_pairs/main.spl` (`entries=65 fixture_found=true PASS`).
- Superseded by W3B/W3AB 2026-12-19 native Stage-2 GNU verification below.

## 2026-12-19 W3B/W3AB Closure Verification

- `src/runtime/test/rt_windows_env_snapshot_selfcheck.c` at `f7798e478f4a862e7cefa3ea2599585be4682bb9`: normal `PASS (20 checks, 0 failures)` and `--failures` (`-D_WIN32_WINNT=0x0602`) `PASS (8 checks, 0 failures)`.
- `test/01_unit/runtime/env/windows_env_snapshot_explicit_empty_spec.spl` (`4/4 PASS`) & `test/01_unit/lib/sffi/env_vars_empty_value_prevention_spec.spl` (`5/5 PASS`) on `TIP_SEED_SIMPLE` (`8732be83efb6ed021080e696c1a68a8d9c01d1b8`, SHA-256 `ffa048e102343c43dbb2777f5b6a31983d169a84e443722d08d837b814c20402`).
- `simple-stage2-gnu.exe` (SHA-256 `0389ffdc3cf73847b0ebc3f6a213879292ecdb2ab6581a368f244c7d6dcfc8c2`) native-build `combined_w3b_native_probe.spl` (`e9c3d04cb8376d5e689bb91a4cc43e8877a7450e`): `ENV_PROBE ok_empty=true ok_val=true found_empty=true found_val=true hidden_drive=0` (`PASS`).
