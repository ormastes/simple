# Windows Stage Runnable PE Admission Closure Evidence (2026-12-29)

- **Bug:** `windows_stage_runnable_pe_admission_2026-11-07` (P2, `platform_specific`, `infrastructure.ci`, `reviewed`)
- **Disposition:** `fixed` / `closed` (`blk_w4_stage_pe_binaries` removed; both Windows PE Stage-2 ABIs passed)
- **Built GNU Stage-2 source SHA:** `9fd39509023c10df3b08925974519b6c9ac2062b` (`ea2b636e318` verified ancestor: `rc=0`)
- **Diff `9fd39509023c..origin/release/1.0.0` on owner files** (`src/compiler/80.driver/smf_group_object_adapter.spl`, `scripts/check/check-stage-binaries-runnable.shs`): empty
- **GNU Stage-2 PE binary (`x86_64-pc-windows-gnu`, LLVM 23.1.4 via MSYS2 `clang64`, `SIMPLE_LINKER_FLAVOR=mingw`, strict `file -> obj`):**
  - Path (worktree build output, not committed): `build/bootstrap/pinned-src/pinned-9fd39509023c/.simple/storage/build/bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe`
  - Size: `121,635,840` bytes
  - SHA-256: `2579ac18d473e0f7834a3074366ea782737d61f86071a65e84f1756f82a2fb0c`
  - Build: `MINGW_P1_2_EXIT=0` (`3h0m13s`), `Cache: reused 0 modules; rebuilt 2035.`, `PASS - 7 of 7 form(s) compared, no name of a finished call is visible`, localized compiler backfill capsule `79` manifest exports / `0` non-manifest globals / `0` forbidden sections, `VERDICT — DEFERRED: stage=stage2 exit=0 signal=none reason=stage2-compiler-tests-deferred`.
- **MSVC Stage-2 PE binary (prior receipt `win_vtip_a_20261229_stage_live`):**
  - Source: `cc2c5d38520034e0fee7d4f773ace4c02a3cf185`, SHA-256 `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
  - Live `SIMPLE_WINDOWS_ABI=msvc sh scripts/check/check-stage-binaries-runnable.shs --verbose`: `selftest 15/15`, `--version rc=0 (ok)`, `compile rc=0 (ok)`, `native-build rc=0 (ok)`, `PASS — 3 invocation(s) executed across 1 binary(ies), 0 crashes`.
- **Rust seed (unit specs):** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`, SHA-256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`

## Live GNU Stage-2 PE Runnable Scan

Staged index-only at `bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe` (`git add -f`), ran with `C:\msys64\clang64\bin` + Stage-2 + provider dirs on `PATH`, `SIMPLE_WINDOWS_ABI=gnu`, `SIMPLE_LINKER_FLAVOR=mingw`, `LLVM_SYS_231_PREFIX=C:/msys64/clang64`, `SIMPLE_ALLOW_PHASED_DEBUG_BUILD` and `SIMPLE_ASSET_ROOT` unset, short `TMP`/`TEMP`, then removed via `trap EXIT` (`git reset`, `git rm -f --cached`, `rm -f`, `rmdir`):

```text
check-stage-binaries-runnable: selftest 15/15 fixtures correct
check-stage-binaries-runnable: scanning C:/dev/wt-win-close-gnu-pe (rev=<working tree>)
check-stage-binaries-runnable: probing bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe
check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe --version -> rc=0 (ok)
check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe compile -> rc=0 (ok)
check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe native-build -> rc=0 (ok)
PASS — 3 invocation(s) executed across 1 binary(ies), 0 crashes
GNU_LIVE_SCAN_RC=0
STAGED_REMOVED=yes
GIT_STATUS_AFTER=0
```

## Selftest and Unit Specs (short `TMP`)

- `sh scripts/check/check-stage-binaries-runnable.shs --selftest`: `PASS — selftest only, 15 fixture(s) checked, no scan requested` (`SELFTEST_RC=0`)
- `test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl` (Rust seed `--mode=interpreter`): `1/1 PASS` (`REPRO_SPEC_RC=0`)
- `test/01_unit/scripts/stage_binary_platform_format_prevention_spec.spl` (Rust seed `--mode=interpreter`): `4/4 PASS` (`PREV_SPEC_RC=0`)

## Scope Notes

- Both `x86_64-pc-windows-msvc` (`cc2c5d385200`) and `x86_64-pc-windows-gnu` (`9fd39509023c`) Stage-2 PE binaries passed the full runnable guard (`--version`, `compile --format=smf`, `native-build` all `rc=0`, `15/15` selftest).
- `executed_count=18` on `win_c4_20261229_gnu_stage_live` represents `15` selftest fixtures + `3` live invocations.
- The GNU Stage-2 build used `--defer-stage2-compiler-tests`; this bug specifically gates `scripts/check/check-stage-binaries-runnable.shs` against real host PE executables (not the full Stage-2 compiler-test matrix, which is tracked separately).
- Close evidence: `reproducer=test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl`, `prevention=test/01_unit/scripts/stage_binary_platform_format_prevention_spec.spl`.
