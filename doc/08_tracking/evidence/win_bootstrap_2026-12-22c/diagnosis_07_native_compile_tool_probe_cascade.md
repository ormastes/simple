# diagnosis_07 — P3a native_compile tool-probe cascade failure (transient, restart recovered)

Date: 2026-12-22, lane wb4. Host: DESKTOP-5A4V03J (12 CPUs / 32 GB).
Build: `/d/wb` @ 88e8eba31d9, wb3 attempt-3 invocation (pid 21016,
`--phase=p3`, stage2-admitted producer), running since 05:54 KST.

## Symptom

At ~08:16–08:26 KST the build's `native_compile` phase collapsed:

- `[mir-shard] done owner=0/2@0+fork-m8 claimed=64 passed=4 sealed_failed=60`
- 60 modules failed with ICE `(codegen, caught)`; aggregate `failed_modules=1271`,
  `claims=578`, `inventory incomplete rows=1211`.
- Both sibling workers crashed at spawn:
  `owner=1/2@0 status=CRASH exit=-1073741502 ntstatus=0xC0000142 (STATUS_DLL_INIT_FAILED)`
  and `owner=0/2@1` identically.
- Producer exited; `stage3-a.log` final state `phase=native_compile state=failed`.

## Root cause

Every failed module logged the same AOT error:

```
[native-compile-failed] <module>: AOT compile error in <module>: llc not found
Tool probe detail: tool probe failed repeatedly (cached broken after 16
--version failures) for existing candidate(s):
  C:\msys64\clang64\bin\llc.exe
  D:/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin/clang-23.exe, clang.exe
```

The LLVM tool-probe cache (`src/compiler/95.interp/interpreter/llvm/tools.spl`)
classifies a candidate as "cached broken" after
`_FIND_TOOL_MAX_TRANSIENT_MISSES` (16) consecutive `--version` spawn failures,
after which **every** lookup returns "not found" for the life of the process.

Post-failure verification (08:35 KST, same shell environment):

```
$ /c/msys64/clang64/bin/llc.exe --version    # rc=0, LLVM 23.1.8
$ /d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin/clang.exe --version  # rc=0, clang 23.1.2
```

Both binaries exist and answer `--version` immediately. The 16/16 spawn
failures were therefore **transient host stress**, not a toolchain defect:
the concurrent `STATUS_DLL_INIT_FAILED` (0xC0000142) crashes on the sibling
workers — a classic Windows symptom when process initialization cannot be
completed under memory/loader pressure — corroborate a load-spike window at
08:16–08:26 (the same window other host batch jobs were winding down).

The probe cache is **in-memory only** (`var _find_tool_cache_paths` module
arrays in tools.spl; the "lock" is an in-process FFI mutex), so a fresh
producer process re-probes from scratch — no persistent poisoned state.

## Why the HIR phase survived 2.5 h and only native_compile died

The HIR phase (`done=205/1789, cached=458` by 08:11) consumes cached HIR
artifacts and does not invoke `llc`; the `native_compile` phase shells out to
`llc`/`clang` per unit, so the probe cache poisoned at the exact phase
boundary where tool spawns begin.

## Fix / recovery

No source fix required (tool-probe behavior is by design: fail closed after
16 transient misses). Recovery = re-invoke the same command; the phase3-a
object/HIR cache (`/d/wb/build/phased-selfhost/phase3-a/cache`, plus
`cached=458` HIR objects) makes re-invocation cheap. Lane wb4 performed the
ONE permitted restart (attempt 4), detached, at ~08:40 KST with the
diagnosis_06 PATH export intact.

## Evidence

- Fail-snapshot log: `/d/wb/build/phased-selfhost/logs/stage3-a.log`
  (copied to `/d/tmp/wb4/stage3-a.log.fail-snapshot`)
- ICE receipt: `/d/wb/build/ice/21016_n803562791511457780/ice_receipt.tsv`
- Poll snapshots: `/d/tmp/wb4/poll.log` (07:51–08:26, healthy progression
  then failure detection)
- Restart transcript: `/d/tmp/wb4/p4_run.log` (attempt 4)
