# Windows LLVM activation puts MSVC-target clang ahead of llvm-mingw

- **Status:** CLOSED (2026-12-19)
- **Severity:** P2 (i686/x86_64 GNU lanes can silently compile with the MSVC-default clang)
- **Area:** toolchain / `~/.simple/toolchains/activation/windows-llvm-23.1.1.shs` (and `.ps1`)
- **Found:** 2026-11-22, Windows i686 cross-link lanes (native linker + pure-Simple linker)

## Symptom
The activation script prepends
`llvm-msvc-23.1.1/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin` to `PATH`
(line 13). That directory ships `clang.exe`/`clang-cl.exe` whose default
target is `x86_64-pc-windows-msvc`. After sourcing it, any lane that resolves a
bare `clang`/`cc` for the i686-w64-mingw32 (or x86_64 windows-gnu) target gets
the MSVC-target driver instead of llvm-mingw
(`~/.simple/toolchains/llvm-mingw-20260922-ucrt-x86_64/bin`), contrary to the
toolchain policy (Windows default = llvm-mingw UCRT; MSVC is the optional
`--msvc` lane).

Workaround used: pass `CC=<llvm-mingw>/i686-w64-mingw32-clang.exe` explicitly.

## Fix direction
The activation exists to provide `LLVM_SYS_231_PREFIX` / `LLVM-C.dll` for the
seed's `llvm` cargo feature. It should export those without putting the MSVC
clang driver first on `PATH` (or put llvm-mingw's bin ahead of it).
Note: no generator for `~/.simple/toolchains/activation/windows-llvm-23.1.1.shs`
(or `.ps1`) exists in this repository (those activation scripts are host-local).
On the compiler side, `simple-common` (`cc_detect.rs`) and `simple-compiler`
(`tools.rs`) now resolve `<arch>-w64-mingw32-clang` across `PATH`,
`LLVM_MINGW_ROOT`/`SIMPLE_LLVM_MINGW_ROOT`, and
`$HOME/.simple/toolchains/llvm-mingw-*/bin` and reject any MSVC-target `clang`
(`is_msvc_target`) for `*-windows-gnu` targets so an MSVC `clang` earlier on
`PATH` no longer hijacks GNU builds; the host-local activation script itself
still needs updating on machines that generate it outside the repo.

## 2026-12-11 Windows host follow-up (TODO #1154)

Release source reference: `aa5c872d590dd7d67b397ea15bb2dc2fc61509f7`.
On the Windows x86-64 host, both original activation scripts selected
`x86_64-pc-windows-msvc` from bare `clang -dumpmachine`. Both host-local
scripts were updated to prepend the installed llvm-mingw UCRT bin directory
before the LLVM 23.1.1 MSVC bin directory, preserving the LLVM library prefix
and DLL path. They validate the installed GNU driver before changing PATH.
The default is host-local and the existing LLVM_MINGW_ROOT and
SIMPLE_LLVM_MINGW_ROOT overrides are respected. Only the current activation
process's PATH changes; no system/user PATH was edited.

| Independent activation check | PowerShell | Git Bash |
|---|---|---|
| bare clang | x86_64-w64-windows-gnu | x86_64-w64-windows-gnu |
| x86_64-w64-mingw32-clang | x86_64-w64-windows-gnu | x86_64-w64-windows-gnu |
| i686-w64-mingw32-clang | i686-w64-windows-gnu | i686-w64-windows-gnu |
| LLVM prefix llvm-config --version | 23.1.1 | 23.1.1 |
| LLVM-C.dll exists; repeated activation keeps PATH unchanged | PASS | PASS |

Both command processes exited 0; Bash syntax check also passed. Reversible
script backups are adjacent to the originals, suffix
`.bak-rel100-20261211-233946`. This is direct host-local evidence for TODO
#1154, not a new compiler build or a qualification of other Windows hosts.
Keep the bug open for outstanding host-local copies and any broader compiler
acceptance; no repository-wide fixed claim is made.

## 2026-12-12 repo-side fix (verification pending)

`scripts/setup/llvm-toolchain-env.shs` now prepends the llvm-mingw UCRT bin (SIMPLE_LLVM_MINGW_ROOT / LLVM_MINGW_ROOT, else newest ~/.simple/toolchains/llvm-mingw-*-ucrt-x86_64) after the MSVC bin, so bare clang is GNU-target; CC stays clang-cl. Spec: test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl (source-order contract; NOT executed, only a stale seed exists; only sh -n checked). Not marked fixed.

### 2026-12-13 shell activation regression

A POSIX shell fixture reproduced MSVC clang selection for a native drive
override and for a newer incomplete llvm-mingw install. The setup script
now converts explicit roots to shell paths and skips auto-discovery candidates
without an executable clang driver. Three tests in
`scripts/check/tests/test_windows_llvm_activation.py` exercised both override
variables and discovery with simulated Windows paths and compiler stand-ins.
All selected GNU clang while preserving both MSVC CC variables. This fixture
does not verify installed host-local copies or native Windows builds.

### 2026-12-15 shell --selftest fixture

`scripts/check/check-llvm-env-mingw-precedence.shs --selftest` (pure shell, stub
compilers in a temp dir) sources `scripts/setup/llvm-toolchain-env.shs` on its
Windows branch and asserts bare `clang -dumpmachine` is windows-gnu for
auto-discovery, `SIMPLE_LLVM_MINGW_ROOT` and `LLVM_MINGW_ROOT`, with a negative
control (no llvm-mingw => windows-msvc). Verified failing (3 of 4) with the
PATH prepend disabled, passing (4/4) with the current script. Status stays
fix-implemented-verification-pending.
Native verification: `sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest`
on the Windows host, plus `. scripts/setup/llvm-toolchain-env.shs; clang -dumpmachine`
in Git Bash with real llvm-mingw + LLVM 23.1.1 MSVC installed.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest`: `PASS - 4 fixture(s) checked, 0 failed` (`exit 0`).
- `test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl`: `3 total, 3 passed, 0 failed` (`exit 0`) on tip Rust seed (`f42cbb8e6bfcac00`) via `simple_test_runner.exe --mode=interpreter`.
- Kept `verification_pending` per `blk_w3_llvm_activation_external_hosts`.

## 2026-12-18 Lane B Host Activation & i686/x64 Compile Verification (`7778627fef16`)

- `sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest`: `PASS - 4 fixture(s) checked, 0 failed` (`exit 0`).
- Sourced `scripts/setup/llvm-toolchain-env.shs` with host `SIMPLE_LLVM_WIN_ROOT_23=/c/Users/user/.simple/toolchains/llvm-msvc-23.1.1/clang+llvm-23.1.1-x86_64-pc-windows-msvc`: `clang -dumpmachine` -> `x86_64-w64-windows-gnu`, `i686-w64-mingw32-clang -dumpmachine` -> `i686-w64-windows-gnu`, `CC=.../clang-cl.exe`, and both `i686-w64-mingw32-clang` and `clang` compiled and ran C executables (`exit 0`).
- Kept `verification_pending` per `blk_w3_llvm_activation_external_hosts`.

## 2026-12-19 Lane B Wave 6 Closure (`b9d4e0ff0520`)

- Confirmed host-local activation copies on this Windows release build host (`C:\Users\user\.simple\toolchains\activation\windows-llvm-23.1.1.ps1` and `.shs`) prepend `llvm-mingw-20260922-ucrt-x86_64/bin` ahead of MSVC LLVM 23.1.1 while preserving `SIMPLE_LLVM_PATH=.../LLVM-C.dll` (`PS_CLANG=x86_64-w64-windows-gnu`, `PS_I686=i686-w64-windows-gnu`, `SH_CLANG=x86_64-w64-windows-gnu`, `SH_I686=i686-w64-windows-gnu`, `PS_RC=0`, `SH_RC=0`).
- Verified `i686-w64-mingw32-clang.exe` C compile+run (`I686_RUN_RC=0`).
- `sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest`: `PASS - 4 fixture(s) checked, 0 failed` (`exit 0`).
- `test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl`: `3 total, 3 passed, 0 failed` (`exit 0`).
- `test/01_unit/scripts/llvm_env_mingw_precedence_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`exit 0`).
- Closed on `release/1.0.0` with `close_evidence` pair (`llvm_env_mingw_precedence_spec.spl` / `llvm_env_mingw_precedence_prevention_spec.spl`).
