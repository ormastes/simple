# diagnosis_06 — stage-2 admitted binary silent exit 127 (runtime DLL loading)

Date: 2026-12-22, lane wb3. Host: DESKTOP-5A4V03J, Windows 10, Git Bash MINGW64.

## Symptom

Invoking the wb2-admitted stage-2 binary
(`/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/.simple/storage/build/bootstrap/stage3/x86_64-pc-windows-gnu/stage2-admitted/simple.exe`,
sha256 `5adc779ec30aa8ab4ca5ac2bb51d5bc02639cb918dbbe45558b660c8c892fcbc`)
outside the wb2 admission context fails **instantly (1-3 s) with exit code 127
and zero output** — no loader message, no stderr, empty redirected log. Two
distinct failure modes were observed:

1. llvm-mingw bin NOT on PATH at all:
   `error while loading shared libraries: libunwind.dll: cannot open shared
   object file` (this is the normal, noisy loader failure).
2. llvm-mingw UCRT bin on PATH but `/c/msys64/clang64/bin` absent:
   **silent** exit 127, no output whatsoever.

## Bisection (exact commands, all from Git Bash)

Environment variable under test: PATH ordering of `/c/msys64/clang64/bin`
(MSYS2 CLANG64 LLVM 23.1.8, installed for diagnosis_01) vs
`/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin`.

| # | cwd | HOME | PATH | result |
|---|-----|------|------|--------|
| a | `/d/wb` | stage2-home | `clang64/bin:llvm-mingw/bin:...` | rc=0, `Simple v1.0.0-rc.1` |
| b | pinned root | default | `clang64/bin:llvm-mingw/bin:...` | rc=0, `Simple v1.0.0-rc.1` |
| c | pinned root | stage2-home | `llvm-mingw/bin:...` (no clang64) | **rc=127, empty** |
| d | pinned root | stage2-home | `env -i`, only llvm-mingw + System32 | **rc=127, empty** |

Working invocation (probes a/b):

```sh
HOME=<stage2-home> PATH="/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:/usr/bin:/c/WINDOWS/system32:/c/WINDOWS" \
  <stage2-admitted>/simple.exe --version
# -> "Simple v1.0.0-rc.1", rc=0
```

`ldd simple.exe` with only llvm-mingw on PATH reports **no** "not found"
entries (it resolves `libLLVM-23.dll` and `libunwind.dll` from the llvm-mingw
bin dir) — yet the process still exits 127 silently. So static dependency
resolution is not sufficient evidence of a loadable image.

## Root cause

The stage-2 binary was linked on the GNU lane against the **MSYS2 CLANG64**
shared LLVM (`libLLVM-23.dll` from `/c/msys64/clang64/bin`, admitted by
diagnosis_01 "LLVM 23.1.8 admitted by major 23"). The llvm-mingw UCRT toolchain
ships a same-named `libLLVM-23.dll` built for UCRT with a different CRT/ABI;
when the Windows loader picks the llvm-mingw copy first (or exclusively), the
image fails to initialize. MinGW-w64/LLVM loader failures of this kind surface
as `ExitProcess(127)`-style silent termination rather than the usual
"error while loading shared libraries" dialog when the mismatch is an
incompatible already-found module (vs a missing one).

Consequences observed:

- `sh scripts/bootstrap/build-phase3-phase4.shs --phase=p3 --p2-bin=<admitted>`
  fails at the P3a guarded exec: `logs/stage3-a.log` empty, step exit 127,
  whole script exit 127 in ~3 s. `run_guarded_cmd` preserves PATH
  (allowlisted) so PATH ordering propagates from the caller — the caller must
  get it right.
- The wb2 admission worked because its PATH already had `/c/msys64/clang64/bin`
  FIRST (see `stage2-command.transcript` host-env PATH line), with the
  llvm-mingw bin second. The lane recipe inherited only
  `SIMPLE_LLVM_MINGW_ROOT`, which fixes the *link* driver (diagnosis_05) but
  not the *runtime* DLL search.

## Fix (baked into the surviving run command)

Export, before any bootstrap command on this host:

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
```

Order matters: clang64 (runtime DLL provider) first; llvm-mingw second (link
driver `clang.exe`/`ld.lld`/`llvm-ar` + `libunwind.a` per
`scripts/bootstrap/lib/admit-stage2-toolchain-env.shs:104`, which also
prepends llvm-mingw bin but does NOT provide the MSYS2 runtime DLL).

## Evidence pointers

- Failing transcript attempt 1 (noisy libunwind): `/d/tmp/wb3/p3_run.log` +
  `/d/wb/build/phased-selfhost/logs/stage3-a.log` (first two lines).
- Failing transcript attempt 2 (silent 127): `/d/tmp/wb3/p3_run2.log`, empty
  stage3-a.log.
- Surviving run: `/d/tmp/wb3/p3_run3.log` (in progress at receipt time).
- wb2 admission env that worked: `<pinned>/.simple/storage/build/bootstrap/
  stage3/x86_64-pc-windows-gnu/stage2-command.transcript` (PATH line).
