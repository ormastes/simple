# Windows x86_64 self-hosted bootstrap run 6 — 2026-12-22 (lane wb6)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `88e8eba31d9` (`/d/wb` untouched —
phase3-a HIR/object caches retained and reused; admitted stage-2 binary
preserved under `/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/`).
Lane: poller/continuation lane wb6 (continuation of wb5; prior evidence in
`doc/08_tracking/evidence/win_bootstrap_2026-12-22d/` (wb5 attempt-4 poll,
healthy-in-progress), `win_bootstrap_2026-12-22c/` (attempt-3 failure
diagnosis), `win_bootstrap_2026-12-22b/` (wb3) and
`win_bootstrap_2026-12-22/` (wb2)). Branch `work/wb6-20261222`.
PR opened by this lane; merge by parent.

Run environment (unchanged from wb3/wb4/wb5):

- `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64` (wb2 diagnosis_05)
- `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH` (wb3 diagnosis_06)
- Build command: `scripts/bootstrap/build-phase3-phase4.shs --phase=p3 ...` (stage2-admitted producer), detached attempt 4 started 08:40 KST (nohup pid 1808 by lane wb4), transcript `/d/wb/build/phased-selfhost/logs/stage3-a.log` (confirmed still `[P3a] Building Stage 3 ... -> phase3-a/simple.exe` at 11:34).

## Verdict

**P3a attempt 4 is COMPILE-IN-PROGRESS and HEALTHY at lane budget expiry
(11:34 KST, ~2h54m into the run): 0 failed objects across every phase round,
zero `native-compile-failed` events, and zero llc/clang tool-probe events in
the whole 16.2 MB log** — the diagnosis_07 cascade has not repeated. The HIR
cache-hit watermark grew monotonically to **1357** (vs wb5's 756 at 10:05 and
attempt 3's 663 at failure), the log was being actively written at capture
(mtime 11:34), and 7 `simple.exe` producer processes were alive. P3a PASS not
yet reached; P3b/P4a/P4b not started (no stage3-b.log / phase4*.log exists;
`p4_run.log` banner still shows P3a). **No diagnosis_08 was written and no
restart was made** — wb6 used its one allowed observation window purely for
polling. `doc/10_metrics/bootstrap/windows_p4_binary_receipt.txt` NOT
produced; todo 929 stays **open** (verification_pending), todo 919 stays
**verification_pending**, todo 931 untouched.

**Continuation for the next lane:** poll
`grep '=== \[P3a\] PASS' /d/wb/build/phased-selfhost/logs/stage3-a.log`
then the P3b/P4a/P4b markers; do NOT clean `/d/wb`; keep the
diagnosis_05/06 env exports. The build tree is detached and survives session
end. At ~4.3 objects/min wall-clock overall (wb3 estimate) and 2h54m
elapsed, P3a PASS ETA is roughly 13:30–14:30 KST.

## Poll timeline — attempt 4 (all times Asia/Seoul, source: `/d/wb/build/phased-selfhost/logs/stage3-a.log`, snapshots: `/d/tmp/wb6/poll.log`; 5-min intervals 10:15–11:34)

| Time | phase (latest round) | done | cached | failed |
|---|---|---|---|---|
| 10:15 | hir | 261 | 925 | 0 |
| 10:24 | hir (new round) | 19 | 114 | 0 |
| 10:29 | hir | 291 | 990 | 0 |
| 10:34 | hir (new round) | 158 | 737 | 0 |
| 10:39 | hir (new round) | 141 | 664 | 0 |
| 10:44 | hir | 266 | 1213 | 0 |
| 10:49 | load_sources (new round) | 2419/2419 | 0 | 0 |
| 10:54 | hir (round start) | 40 | 280 | 0 |
| 10:59 | hir | 131 | 670 | 0 |
| 11:04 | hir | 214 | 969 | 0 |
| 11:09 | hir | 262 | 1221 | 0 |
| 11:14 | hir (new round) | 218 | 828 | 0 |
| 11:19 | hir | 222 | 830 | 0 |
| 11:24 | hir | 240 | 960 | 0 |
| 11:29 | hir | 275 | 1109 | 0 |
| 11:34 | hir (final) | 305 | 1218 | 0 |

Round counters reset per phase round (the producer cycles
load_sources → frontend → hir → mir → aop_weave → native_cache →
native_compile → native_staged over module groups). The cumulative HIR cache
watermark across the run reached 1357 hits in one round by 11:34. Aggregate
failure counters stayed 0 throughout; `grep -c 'native-compile-failed'` on
the full attempt-4 log = 0 at 11:34; `grep -ciE 'llc not found|tool-probe'`
= 0.

## Mid-window tool probes (11:36, calm host, no failure)

- `C:\msys64\clang64\bin\llc.exe --version` → rc=0, LLVM 23.1.8 (instant)
- `D:/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin/clang.exe --version` → rc=0, clang 23.1.2 (instant)

## Continuity notes

1. Do NOT clean `/d/wb` — attempt 4 reuses the phase3-a HIR/object cache.
2. PATH requirement from diagnosis_06 and `SIMPLE_LLVM_MINGW_ROOT` from
   diagnosis_05 stay in force for any bootstrap command on this host.
3. The `--phase=p3` invocation continues automatically into P3b, then P4a
   (debug CLI + dynlib sanity), then P4b (release CLI + Stage-5 tools) after
   a P3a PASS. PASS markers: `=== [P3a] PASS (...) ===`,
   `=== [P3b] PASS (...) ===`, `=== [P4a] PASS (G-P4A-DYN-SPY-SANITY) ===`,
   `=== [P4b] PASS ===`.
