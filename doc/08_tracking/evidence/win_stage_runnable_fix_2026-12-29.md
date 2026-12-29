# Windows Stage Runnability Guard Fix Evidence (2026-12-29)

- Branch: `work/rel100-win-stage-runnable-fix-20261229`
- Base commit: `88cb74bb6b609d20989f35b04e54bf246b14a7f2`
- Host: Windows `x86_64`
- Stage-2 MSVC binary (pin `56e6b9de0c24`): `sha256=f23ef5b5f33f7bb67af88bd0732d094ff0ba3e46acf0316987044e7e3d20ace5`
- Rust seed binary (pin `56e6b9de0c24`): `sha256=d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc`

## Root Cause of Guard Defects (`scripts/check/check-stage-binaries-runnable.shs`)

Previously, `probe_binary` wrote a root-level `$_wd/hello.spl` outside the
repository checkout and executed `compile` and `native-build` with `cwd` still
inside the scanned repo root:

1. `native-build` failed immediately with `rc=2`:
   `SCV-E-ADMISSION: source-inventory-scope-unsupported: native entry must be inside the checkout`
   (and even after `cd "$_wd"`, a root-level `hello.spl` is rejected by
   `native_build_snapshot_source_roots_v1` in
   `src/app/io/_CliCompile/native_build_snapshot_roots.spl:82-84` because
   `separator <= 0`).
2. `compile --format=smf` hit the 180s timeout (`rc=124`) because running with
   `cwd` in the 175k-file repo triggered a full-tree SCV cold-init scan.
3. Even in an isolated `src/hello.spl` git checkout, `native-build` failed at
   link time with `Runtime source directory not found` because
   `find_runtime_source_dir()` cannot walk up from the running executable on
   Windows (`src/compiler/70.backend/backend/runtime_compiler.spl:1106`).
4. On a Windows MSVC artifact (`bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe`),
   omitting `--target=x86_64-pc-windows-msvc` defaulted to the GNU link lane
   and rejected MSVC-flavored LLVM 23.1.1.

## Fix Summary

- `scripts/check/check-stage-binaries-runnable.shs`:
  - Resolve `_root` to an absolute path in `scan_tree` and clear stale `_wd`
    before creating each probe directory.
  - Create a committed one-file git checkout at `$_wd/src/hello.spl` per probe
    and execute `--version`, `compile`, and `native-build` with `cwd=$_wd` and
    relative paths (`src/hello.spl`, `-o hello.smf`, `-o hello.bin`).
  - Clear inherited `GIT_*` and `SIMPLE_PROJECT_ROOT`/`SIMPLE_SCV_*` variables
    inside the probe subshell so hooks or parent builds cannot redirect SCV
    admission back onto the large repo.
  - Pass `SIMPLE_ASSET_ROOT` (never `SIMPLE_PROJECT_ROOT`) pointing back at the
    scanned repo root (unless caller already set `SIMPLE_ASSET_ROOT`) so
    `native-build` locates `src/runtime/runtime.c`.
  - Pass `--target=$_ptriple` to `native-build` only when `$_ptriple` matches
    `*-pc-windows-msvc`.
  - Add `--verbose` tail (last 3 lines) on non-ok probe output without altering
    direct exit-status capture.
  - Add regression fixture 15 (`fixture15_probe_scv_isolation`).
- `test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl`:
  - Update expected selftest count from `14/14` / `14 fixture(s)` to `15/15` /
    `15 fixture(s)`.

## Verification Results

### 1. Selftest and Unit Specs

- `sh scripts/check/check-stage-binaries-runnable.shs --selftest`:
  `check-stage-binaries-runnable: selftest 15/15 fixtures correct`
  `PASS — selftest only, 15 fixture(s) checked, no scan requested` (`rc=0`, 21s)
- Rust seed `simple.exe test test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl --mode=interpreter` (short TMP inside worktree, removed afterwards):
  `SPEC FILE VERDICT: test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`)
- Rust seed `simple.exe test test/01_unit/scripts/stage_binary_platform_format_prevention_spec.spl --mode=interpreter` (short TMP inside worktree, removed afterwards):
  `SPEC FILE VERDICT: test/01_unit/scripts/stage_binary_platform_format_prevention_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`)

### 2. Standalone Probe Matrix on MSVC Stage-2 `simple.exe` (`56e6b9de0c24`)

- Plain temp dir, root `hello.spl`:
  - `compile`: `rc=1` (`SCV-E-ADMISSION: source-inventory-root-not-git`)
  - `native-build`: `rc=2` (`SCV-E-ADMISSION: source-inventory-scope-unsupported: native entry must be inside the checkout`)
- Committed temp git dir, root `hello.spl`:
  - `compile`: `rc=1` (`error: SMF module hello: unsupported x86_64 COFF relocation type 11`, 1.5s)
  - `native-build`: `rc=2` (`source-inventory-scope-unsupported: native entry must be inside the checkout`)
- Committed temp git dir, `src/hello.spl` + `SIMPLE_ASSET_ROOT`:
  - `native-build --target=x86_64-pc-windows-msvc src/hello.spl -o hello_msvc.exe`: `rc=0`, ran `hello_msvc.exe` -> `hi` (`rc=0`)
  - `native-build src/hello.spl -o hello_gnu.exe` (with `SIMPLE_LLVM_MINGW_ROOT=C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64`): `rc=0`, ran `hello_gnu.exe` -> `hi` (`rc=0`)
  - `compile src/hello.spl --format=smf` (default, `--target=x86_64-pc-windows-gnu`, and `--target=x86_64-pc-windows-msvc`): ALL `rc=1`:
    `error: SMF module hello: unsupported x86_64 COFF relocation type 11`

### 3. Live Guard Scan Against Temp-Staged MSVC Stage-2 `simple.exe`

Temp-staged at `bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe` (index-only,
immediately cleaned via `git rm --cached -f -r -- bootstrap/` and `rm -rf bootstrap/`):

```text
check-stage-binaries-runnable: selftest 15/15 fixtures correct
check-stage-binaries-runnable: scanning C:/dev/wt-win-lane5-stage-runnable (rev=<working tree>)
check-stage-binaries-runnable: probing bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe
check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe --version -> rc=0 (ok)
check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe compile -> rc=1 (fail)
check-stage-binaries-runnable:     [build] phase=smf_package state=running unit_kind=modules done=0 total=1 remaining=1 succeeded=0 cached=0 failed=0 task_done=0 task_total=1 elapsed_ms=243 dt_ms=0 current=hello.smf
check-stage-binaries-runnable:     [build] phase=smf_package state=failure unit_kind=modules done=0 total=1 remaining=1 succeeded=0 cached=0 failed=1 task_done=1 task_total=1 elapsed_ms=649 dt_ms=406 current=hello.smf
check-stage-binaries-runnable:     error: SMF module hello: unsupported x86_64 COFF relocation type 11
check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe native-build -> rc=0 (ok)
FAIL — 3 invocation(s) executed across 1 binary(ies), 1 crashed/failed/wrong-arch: bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe:compile(fail,rc=1)
```

## Real Compiler Bug Exposed (Kept `verification_pending`)

The guard fix removed the SCV timeout/admission masking and exposed a real
Windows Stage-2 SMF packaging defect:

- Symptom: `error: SMF module hello: unsupported x86_64 COFF relocation type 11`
  (`IMAGE_REL_AMD64_SECREL`, `0x000B`) in ~0.65s for both GNU and MSVC targets.
- Source location: `src/compiler/80.driver/smf_group_object_adapter.spl:479-488`
  skips `.pdata`/`.xdata` but does not skip COFF discardable / `.debug*`
  sections (e.g., `.debug_info`, `.debug_ranges`). Confirmed via `llvm-objdump`
  on cached COFF objects showing `IMAGE_REL_AMD64_SECREL` in `.debug_info`.
- Not modified in this lane (outside guard scope; prebuilt Stage-2 binary would
  also need rebuild).
- `windows_stage_runnable_pe_admission_2026-11-07` therefore remains
  `verification_pending`.
