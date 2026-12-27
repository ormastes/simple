# Windows Lane W-PROC — `process_session_enumeration_errors_report_empty_2026_11_15` Evidence (2026-12-27)

## Summary

Cleared the Windows blocker (`blk_win_spec_fail`) on multi-platform P1 bug `process_session_enumeration_errors_report_empty_2026_11_15` on `windows_x86_64` (`DESKTOP-VMF96U6`). Both unit contract specs passed on BOTH the Rust bootstrap seed interpreter and pure-Simple Stage-2 MSVC compiled native executables with zero source or spec modifications required.

The bug remains honestly held at `verification_pending` because `blk_macos_freebsd_native` (FreeBSD native POSIX verification) cannot run on Windows.

- **Tested source SHA:** `9b3724ab974f66584090ddaa87e454b2aef3bca0`
- **Branch:** `work/win-proc-session-enum-20261227`
- **Rust seed (`SEED_EXE`):** `stage2-runtime-authority/simple.exe` (`23,152,128 B`, `sha256:d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc`)
- **Stage-2 MSVC compiler (`STAGE2_MSVC_EXE`):** `stage2-admitted/simple.exe` (`70,815,232 B`, `sha256:54e02ebe664a968b99a186831863d879b38fc7b324897c793ed52c45e7fbd088`, from pinned `56e6b9de0c24`)
- **Build mode:** strict `file -> obj`, `--target x86_64-pc-windows-msvc --backend llvm --threads 1`, `SIMPLE_FILE_WORKERS=1`
- **Cache isolation:** `SIMPLE_NATIVE_BUILD_CACHE_DIR=C:/dev/wt-win-proc/build/native_cache`, `SIMPLE_CACHE=C:/dev/wt-win-proc/build/simple_cache`

## Results

### 1. Line-Ending Check

All referenced source and spec files in `C:\dev\wt-win-proc` are pure LF (`CRLF=0`):

- `src/runtime/runtime_process_tree.c`: `CRLF=0 LF=617`
- `src/lib/nogc_sync_mut/sffi/process.spl`: `CRLF=0 LF=206`
- `src/runtime/test/process_enumeration_failure_selfcheck.c`: `CRLF=0 LF=55`
- `test/01_unit/runtime/process/process_session_enumeration_error_source_contract_spec.spl`: `CRLF=0 LF=39`
- `test/01_unit/runtime/process/process_owned_child_state_prevention_spec.spl`: `CRLF=0 LF=54`
- `doc/08_tracking/bug/db/process_session_enumeration_errors_report_empty_2026_11_15.sdn`: `CRLF=0 LF=50`

### 2. `SEED_EXE` Interpreter Runs

```powershell
$env:PATH = "C:\dev\tool\Git\cmd;C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin;C:\dev\tool\Python312;$env:PATH"
$env:SIMPLE_LIB = "src"
& $seed test test/01_unit/runtime/process/process_session_enumeration_error_source_contract_spec.spl --mode=interpreter --no-session-daemon
& $seed test test/01_unit/runtime/process/process_owned_child_state_prevention_spec.spl --mode=interpreter --no-session-daemon
```

- `process_session_enumeration_error_source_contract_spec.spl`: **2/2 PASS** (`1062ms`, `EXIT=0`)
  - Receipt: `rcpt_win_20261227_proc_repro_seed`
- `process_owned_child_state_prevention_spec.spl`: **3/3 PASS** (`812ms`, `EXIT=0`)
  - Receipt: `rcpt_win_20261227_proc_prev_seed`

(MC/DC reported `evidence=absent DEGRADED` as expected for the Rust bootstrap seed.)

### 3. `STAGE2_MSVC_EXE` Native-Build & Compiled Execution

```powershell
$env:PATH = "C:\dev\tool\Git\cmd;C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin;C:\dev\tool\Python312;$env:PATH"
$env:SIMPLE_FILE_WORKERS = "1"
$env:SIMPLE_NATIVE_BUILD_CACHE_DIR = "C:/dev/wt-win-proc/build/native_cache"
$env:SIMPLE_CACHE = "C:/dev/wt-win-proc/build/simple_cache"
$env:SIMPLE_CC = "C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin/clang.exe"
$env:SIMPLE_TIMEOUT_SECONDS = "2400"

& $stage2 native-build --target x86_64-pc-windows-msvc --backend llvm --threads 1 `
  --entry test/01_unit/runtime/process/process_session_enumeration_error_source_contract_spec.spl `
  -o build/proc/repro_spec.exe
& .\build\proc\repro_spec.exe

& $stage2 native-build --target x86_64-pc-windows-msvc --backend llvm --threads 1 `
  --entry test/01_unit/runtime/process/process_owned_child_state_prevention_spec.spl `
  -o build/proc/prev_spec.exe
& .\build\proc\prev_spec.exe
```

- **`repro_spec.exe`** (`process_session_enumeration_error_source_contract_spec.spl`):
  - Build: `REPRO_BUILD_RC=0` (`00:10:14.7173622`, 115/115 MIR, 7/7 codegen, 0 failed workers)
  - Artifact: `build/proc/repro_spec.exe` (`3,401,728 B`, `sha256:028ecf8535a1d8b0e64f545fe2bea2c07683658e48379622a874e28af0652c29`)
  - Run: `REPRO_RUN_RC=0` — **2/2 PASS**:
    - `it resets errno before readdir and returns a NULL-with-errno as an error ... ok`
    - `it skips only ESRCH from getsid and fails on every other errno (Linux and macOS) ... ok`
  - Receipt: `rcpt_win_20261227_proc_repro_stage2`

- **`prev_spec.exe`** (`process_owned_child_state_prevention_spec.spl`):
  - Build: `PREV_BUILD_RC=0` (`00:07:17.7435811`, 115/115 MIR, 0 failed workers)
  - Artifact: `build/proc/prev_spec.exe` (`3,405,824 B`, `sha256:37c5c9de7e466598f6fdf31e07ee64851b26491951b053d576b52c2ca99c3cb9`)
  - Run: `PREV_RUN_RC=0` — **3/3 PASS**:
    - `it returns WNOWAIT state or negative errno, with no kill(pid, 0) fallback ... ok`
    - `it exposes the raw value through the Simple SFFI wrapper without translation ... ok`
    - `it keeps the native injection selfcheck that replays EACCES and EIO ... ok`
  - Receipt: `rcpt_win_20261227_proc_prev_stage2`

## Concurrent Cache Isolation Note

The first `repro_spec` build attempt used the default shared host `machine_cache_root()` and exited `1` after `10m01s` with `SCV-E-ADMISSION: package-index:publish-conflict-or-failed` because another concurrent lane updated `C:\Users\ormas\.cache\simple\v1\projects\7dcf7beb22f33342151bfd60494ef3d85d51da9a92b6318d2576edd1a65e5941\package-module-index-v1\CURRENT` at `2026-12-27T14:52:58Z` (`23:52:58+09:00`). Setting `SIMPLE_CACHE=C:/dev/wt-win-proc/build/simple_cache` isolated `package-module-index-v1` and allowed both builds to succeed cleanly.

## Superseded Historical Receipts

- `rcpt_win_20261218_proc_repro`: marked `stale` in-place (superseded by `rcpt_win_20261227_proc_repro_stage2` at `9b3724ab974f66584090ddaa87e454b2aef3bca0`)
- `rcpt_win_20261218_proc_prev`: marked `stale` in-place (superseded by `rcpt_win_20261227_proc_prev_stage2` at `9b3724ab974f66584090ddaa87e454b2aef3bca0`)

## Remaining Open Blocker

- `blk_macos_freebsd_native`: FreeBSD native POSIX verification remains open (`status=verification_pending`).
