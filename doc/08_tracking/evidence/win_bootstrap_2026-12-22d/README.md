# Windows x86_64 self-hosted bootstrap run 5 — 2026-12-22 (lane wb5)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `88e8eba31d9` (`/d/wb` untouched —
phase3-a HIR/object caches retained and reused; admitted stage-2 binary
preserved under `/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/`).
Lane: poller/continuation lane wb5 (continuation of wb4; prior evidence in
`doc/08_tracking/evidence/win_bootstrap_2026-12-22c/` (attempt-3 failure
diagnosis + attempt-4 restart), `win_bootstrap_2026-12-22b/` (wb3) and
`win_bootstrap_2026-12-22/` (wb2)). Branch `work/wb5-20261222`.
PR opened by this lane; merge by parent.

Run environment (unchanged from wb3/wb4):

- `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64` (wb2 diagnosis_05)
- `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH` (wb3 diagnosis_06)
- Build command: `scripts/bootstrap/build-phase3-phase4.shs --phase=p3 ...` (stage2-admitted producer), nohup pid 1808, started 08:28 KST, transcript `/d/tmp/wb4/p4_run.log`.

## Verdict

**P3a attempt 4 is COMPILE-IN-PROGRESS and HEALTHY at lane budget expiry
(10:05 KST, ~1h37m into the run): 0 failed objects across every phase, and —
decisively — the run SURVIVED the `native_compile` tool-spawn window that
killed attempt 3** (multiple `native_compile`/`native_staged` rounds entered
and left between 09:23 and 10:05 with zero `llc not found` / tool-probe
events; the diagnosis_07 cascade has NOT repeated on this calm host).
P3b/P4a/P4b not yet reached; the detached invocation (pid 1808) continues
into them automatically after the P3a PASS banner. **No diagnosis_08 was
written and no restart was made** — the wb4-prescribed condition for
declaring the tool-probe retry policy a real bug (same cascade on a calm
host) did not occur.

**Continuation for the next lane:** poll
`grep '=== \[P3a\] PASS' /d/wb/build/phased-selfhost/logs/stage3-a.log`
then the P3b/P4a/P4b markers listed below; do NOT clean `/d/wb`; keep the
diagnosis_05/06 env exports. The build tree is detached and survives
session end.

## Poll timeline — attempt 4 (all times Asia/Seoul, source: `/d/wb/build/phased-selfhost/logs/stage3-a.log`, snapshots: `/d/tmp/wb5/poll.log`, 5-min intervals 08:44–10:04)

| Time | phase (latest round) | done | cached | failed |
|---|---|---|---|---|
| 08:44 | mir (setup) | 0 | 0 | 0 |
| 08:49 | hir | 93 | 317 | 0 |
| 08:54 | hir | 133 | 448 | 0 |
| 08:59 | mir (setup) | 0 | 0 | 0 |
| 09:04 | mir (setup) | 0 | 0 | 0 |
| 09:09 | mir (setup) | 0 | 0 | 0 |
| 09:14 | mir (setup) | 0 | 0 | 0 |
| 09:19 | hir (new round) | 141 | 504 | 0 |
| 09:24 | native_compile (24-unit batch) | 0 | 0 | 0 |
| 09:29 | hir (new round) | 13 | 51 | 0 |
| 09:34 | hir | 95 | 469 | 0 |
| 09:39 | hir | 72 | 435 | 0 |
| 09:44 | hir | 33 | 261 | 0 |
| 09:49 | hir | 133 | 605 | 0 |
| 09:54 | hir | 182 | 756 | 0 |
| 09:59 | hir | 170 | 479 | 0 |
| 10:04 | mir (setup, new round) | 0 | 0 | 0 |

Round counters reset per phase round (the producer cycles
load_sources → frontend → hir → mir → aop_weave → native_cache →
native_compile → native_staged over module groups); the cumulative HIR cache
grew monotonically past attempt 3's 663-object watermark (756 hits seen in
one round at 09:54). Aggregate failure counters stayed 0 throughout; `grep -c
'native-compile-failed'` on the full attempt-4 log = 0 at 10:05.

## Baseline calm-host tool-probe evidence (captured 08:42, before any failure)

Both candidate tools answer `--version` in ~0.2 s on a host with no batch
jobs running (lane wb5 capture, `/d/tmp/wb5_baseline.txt`):

- `C:\msys64\clang64\bin\llc.exe --version` → rc=0, LLVM 23.1.8
- `D:/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin/clang.exe --version` → rc=0, clang 23.1.2

## Continuity notes

1. Do NOT clean `/d/wb` — attempt 4 reuses the phase3-a HIR/object cache.
2. PATH requirement from diagnosis_06 and `SIMPLE_LLVM_MINGW_ROOT` from
   diagnosis_05 stay in force for any bootstrap command on this host.
3. The `--phase=p3` invocation continues automatically into P3b, then P4a
   (debug CLI + dynlib sanity), then P4b (release CLI + Stage-5 tools) after
   a P3a PASS. PASS markers: `=== [P3a] PASS (...) ===`,
   `=== [P3b] PASS (...) ===`, `=== [P4a] PASS (G-P4A-DYN-SPY-SANITY) ===`,
   `=== [P4b] PASS ===`.
