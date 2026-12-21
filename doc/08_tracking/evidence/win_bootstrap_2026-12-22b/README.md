# Windows x86_64 self-hosted bootstrap run 3 — 2026-12-22 (lane wb3)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `88e8eba31d9` (lane wb3 synced `/d/wb` to
this tip; the admitted stage-2 binary and all 2026-12-22 caches are retained
on-host under `/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/`).
Lane: hero lane wb3 (continuation of wb2; prior evidence in
`doc/08_tracking/evidence/win_bootstrap_2026-12-22/`). Branch
`work/wb3-20261222`. PR opened by this lane; merge by parent.

## Verdict

**P3a launched green from the wb2-admitted stage-2 binary and is COMPILE-IN-PROGRESS
at lane budget expiry; P3b/P4 not reached.** No product defect blocked the run;
one new environment finding (diagnosis_06) cost two fast-abort attempts and is
fully diagnosed with the exact fix baked into the surviving run command.

**Continuation check (07:42 Asia/Seoul, ~1h45m into attempt 3): the build is
still running** (producer pid 21016 alive, spawned batch workers under it, no
restart by this lane — the same invocation continues). State: **456/1789 cache
objects, 0 failed, 0 error-count events**; overall rate since 05:57 ≈ 4.3
objects/min (front-loaded ~6-7/min, ~2.3/min while host shares load with
batch workers). Extrapolated P3a compile ETA ≈ 5 more hours; the pure-Simple
stage-2 producer is ~20x slower per module than the Rust seed that did P2 in
13 min — expected, not a regression. The build tree is detached and survives
session end (same property wb2 relied on); the next lane can simply poll
`/d/wb/build/phased-selfhost/logs/stage3-a.log`.

## New diagnosis this run

- `diagnosis_06_stage2_runtime_dll_loading.md` — the admitted stage-2 binary
  exits **silently with code 127** (no loader message, no output) unless the
  MSYS2 CLANG64 LLVM bin dir (`/c/msys64/clang64/bin`, shared `libLLVM-23.dll`
  per diagnosis_01) is on PATH **ahead of / without** the llvm-mingw UCRT
  toolchain bin. The llvm-mingw `libLLVM-23.dll` is ABI-incompatible with the
  MSYS2-linked stage-2 image and its load failure is silent. Bisected with
  exact commands. **Every future bootstrap command on this host must export:
  `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH`
  (plus `SIMPLE_LLVM_MINGW_ROOT` per wb2).**

## Timeline (all times Asia/Seoul)

| Time | Event |
|---|---|
| 05:38 | `/d/wb` synced: `git fetch origin release/1.0.0` + `reset --hard 88e8eba31d9` (clean tree; on-host caches under `build/bootstrap/pinned-src/**` untouched) |
| 05:45 | P3a attempt 1: exit 127 in 3 s — stage3-a.log `error while loading shared libraries: libunwind.dll` (llvm-mingw bin not on PATH for the producer spawn) |
| 05:54 | P3a attempt 2: exit 127 in 3 s with EMPTY stage3-a.log — bisection showed silent 127 whenever `/c/msys64/clang64/bin` was absent from PATH (diagnosis_06) |
| 05:57 | P3a attempt 3 (surviving run): MSYS2 clang64 bin + llvm-mingw bin prepended to PATH; SCV cold-init scan 67753 lines / 21777 events (~10 min), then source load 2419/2419 files |
| 06:11-06:33 | native compile progressing: ~222/1789 objects, 0 failed, batches of 24 via file workers, `--threads=6` |

## Receipts

- `receipt_digests.txt` — stage-2 admitted binary SHA-256 (re-verified
  `5adc779e...`), run commands, progress measurements, log paths.
- `diagnosis_06_stage2_runtime_dll_loading.md` — exact commands, exit codes,
  bisection table, root cause.
- Live transcripts (on-host, not committed):
  `/d/tmp/wb3/p3_run.log` (attempt 1), `p3_run2.log` (attempt 2),
  `p3_run3.log` (attempt 3, in progress),
  `/d/wb/build/phased-selfhost/logs/stage3-a.log` (live build log).
- Live build tree (on-host, not committed): `/d/wb/build/phased-selfhost/`
  (phase3-a cache/objects — safe to reuse; do NOT clean).

## Exact surviving run command (attempt 3)

```sh
cd /d/wb && \
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64 \
       PYTHONUTF8=1 LC_ALL=C.UTF-8 \
       PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH && \
sh scripts/bootstrap/build-phase3-phase4.shs \
  --phase=p3 \
  --p2-bin=/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/.simple/storage/build/bootstrap/stage3/x86_64-pc-windows-gnu/stage2-admitted/simple.exe \
  --runtime-path=/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/.simple/storage/build/bootstrap/stage3/x86_64-pc-windows-gnu/stage2-runtime-authority/deps \
  --win-config=mingw --threads=6 --non-interactive
```

Note: `--runtime-path` binds the wb2-admitted runtime authority
(`libsimple_runtime.a` + hosted rlib, runtime sha256 `bae90453...` per
`stage2-admitted/admission.env`) — consistent lineage with the admitted
stage-2, matching how the 2026-12-07 successful P3a run operated.

## Next run (P3a completion → P3b → P4)

1. Do NOT clean `/d/wb` or `/d/wb/build/phased-selfhost` — the phase3-a native
   cache holds completed objects; a fresh `sh ... build-phase3-phase4.shs
   --phase=p3 ...` re-invocation reuses them (cache identity is producer+input
   based, not thread-count based).
2. Poll `tail -f /d/wb/build/phased-selfhost/logs/stage3-a.log`; P3a PASS line
   is `=== [P3a] PASS (...) ===` followed by P3b start (same script run continues).
3. Keep the PATH export from the surviving command above (diagnosis_06).
4. For P4 after P3b: `--phase=p4 --p3b-bin=/d/wb/build/phased-selfhost/phase3-b/simple.exe` with the same env.
