# Diagnosis 05 — stage2 link `unable to find library -lunwind`: llvm-mingw toolchain root not resolved from D:/wb

Date: 2026-12-22 (lane wb2), P2 run 1 (04:11 KST abort).

## Exact failure

Command (background task bash-5fxevu8k):

```
sh scripts/bootstrap/bootstrap-windows.sh --full-bootstrap --stop-after-stage2 \
  --defer-stage2-compiler-tests --jobs=half
```

Stage 2 compile succeeded — `compiled=1832 reused=0 failed=0` — but the final
link failed closed:

```
Build failed: link failed: lld: error: unable to find library -lunwind
lld: error: unable to find library -lunwind
clang: error: linker command failed with exit code 1
error: --stop-after-stage2 requires a successful admitted Stage 2 compiler
VERDICT — ABORTED: stage=stage2 exit=1 signal=none reason=stage2
```

## Root cause

The stage-2 link line (clang driver path) carries `--rtlib=compiler-rt
--unwindlib=libunwind` from
`src/compiler/70.backend/linker/_LinkerWrapper/native_all_support.spl:127`
(`native_mingw_clang_link_args`), which strips `-lgcc`/`-lgcc_eh` and expects
the driving clang to provide compiler-rt + libunwind. Library resolution
therefore depends on **which** clang drives the link:

- The stage2 command transcript
  (`.simple/storage/build/bootstrap/stage3/x86_64-pc-windows-gnu/attempts/attempt-20261221T184927-1473/terminal.stage2-command.transcript`)
  shows `PATH=/c/msys64/clang64/bin:...` — but the MSYS2 CLANG64 **llvm**
  package (`mingw-w64-clang-x86_64-llvm` 23.1.8, installed for diagnosis_01)
  ships `llvm-config.exe`/`libLLVM-23.dll` **without** `clang.exe`. Verified
  on-host: `/c/msys64/clang64/bin/clang.exe` does not exist.
- `clang` therefore resolved to the next PATH hit, `/c/llvm/install/bin/clang.exe`
  — the static-only LLVM 23.1.0 prefix from diagnosis_01, which has **no**
  libunwind. Direct reproduction:

  ```
  $ /c/llvm/install/bin/clang.exe --unwindlib=libunwind --rtlib=compiler-rt -fuse-ld=lld t.c -o t.exe
  lld: error: unable to find library -lunwind
  ```

- The 2026-12-21 deep-run transcript (wb-a,
  `attempts/attempt-20261221T101211-762/terminal.stage2-command.transcript`)
  had `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:...`
  and `CC=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin/clang.exe`
  — the repo-managed llvm-mingw UCRT toolchain (clang 23.1.2) bundles
  `x86_64-w64-mingw32/lib/libunwind.a`, so the same link line succeeded.

The llvm-mingw bin reaches PATH via `scripts/setup/llvm-toolchain-env.shs:96-137`:
explicit `SIMPLE_LLVM_MINGW_ROOT`/`LLVM_MINGW_ROOT`/`SIMPLE_MINGW_ROOT` env, else
`${HOME}/.simple/toolchains/llvm-mingw-*-ucrt-x86_64`. Neither is configured on
this host (no `~/.simple/toolchains`, host config
`config/host/DESKTOP-5A4V03J.sdn` has no mingw_root) — the 12-21 deep-run
session carried the setting in its own environment; the 12-22 D:/wb session did
not. `admit-stage2-toolchain-env.shs:72` names the fix explicitly: "set
SIMPLE_LLVM_MINGW_ROOT or SIMPLE_MINGW_ROOT".

## Fix applied (environment, recorded)

Relaunched the identical bootstrap command with:

```
SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
```

Toolchain validity per the lane's own admission predicate
(`admit-stage2-toolchain-env.shs:58-71`): `clang.exe`, `ld.lld.exe`,
`llvm-ar.exe`, `x86_64-w64-mingw32/lib/libunwind.a` all present;
`clang -dumpmachine` = `x86_64-w64-windows-gnu`.

## Classification

Environment gap (toolchain root resolution depends on ambient env that the
short-root session did not inherit), surfaced by a hard-failed link. Not a
product defect: the lane's error message documents the env override, and the
link flags are correct for a compiler-rt+libunwind-providing clang. Possible
hardening (not done in this lane): fall back to
`/d/dev/simple-toolchains`-style sibling scan or emit a pre-flight warning when
the resolved clang lacks libunwind.
